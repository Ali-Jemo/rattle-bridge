//! Semantic Lowering, Type Resolution, Optimization, Monomorphization, Contract Synthesis & Cache Passes (`rb-lowering`) v0.5.0
//!
//! Operates purely on unified RBIR (`rb_ir::Module`):
//! 1. `TypeNormalizationPass`: Rust <-> Rattle Drop linearity & enum repr normalization.
//! 2. `PackedStructLoweringPass`: Converts `#[repr(packed)]` -> safe `[u8; N]` + LE `read_*` & `write_*`.
//! 3. `UnionLoweringPass`: Converts `union` -> safe `#[repr(C)] raw: [u8; MAX_SIZE]` + LE `read_*` & `write_*`.
//! 4. `StaticMutLoweringPass`: Converts `static mut` -> lock-free `Atomic*` / `rrcl::SyncCell`.
//! 5. `TryOperatorLoweringPass`: Converts `expr?` -> explicit `match`.
//! 6. `IfLetLoweringPass`: Converts `if let` -> `match` and `while let` -> `loop { match ... }`.
//! 7. `MonomorphizationPass`: Specializes generic `fn foo<T>` + turbofish `foo::<u64>(...)` into `fn foo_u64`.
//! 8. `IncludeBytesMaterializerPass`: Materializes `include_bytes!`/`include_str!` into consts.
//! 9. `ConstantFoldingPass`: Compile-time constant folding for arithmetic/bitwise expressions.
//! 10. `ContractSynthesisPass`: Synthesizes Rattle `requires` (e.g. non-zero divisors) & `#[total]`.
//! 11. `OverflowPolicyPass`, `OwnershipLoweringPass`, `DeadCodeEliminationPass`, `audit_module`, `ContentAddressedCache`.

use rb_core::{
    BridgeError, BridgeResult, CompatibilityReport, CompilerPass, Diagnostic, DiagnosticLevel,
    GeneratedFile, TargetCapabilities, TranslationStrategy,
};
use rb_ir::{
    lower_to_low_ir, BinaryOperator, ContractClause, Expr, FieldDef, Function, FunctionContracts,
    FunctionId, ImplBlock, Instruction, Literal, MatchArm, Module, Mutability, OverflowBehavior,
    OwnershipOp, Parameter, Pattern, ReceiverKind, ReprKind, Stmt, StructDef, Terminator, Type,
    ValueId, Visibility,
};
use std::collections::{HashMap, HashSet};
use std::fs;
use std::path::{Path, PathBuf};

// ============================================================================
// Shared LE Read/Write Method Synthesizer (for PackedStruct & Union lowering)
// ============================================================================

fn build_le_reader_method(
    fn_id: u32,
    fname: &str,
    fty: &Type,
    offset: usize,
    sz: usize,
) -> Option<Function> {
    if !matches!(fty, Type::Integer { signed: false, bits: 8 | 16 | 32 | 64 }) {
        return None;
    }
    let mut acc_expr: Option<Expr> = None;
    for byte_i in 0..sz {
        let byte_val = Expr::Cast {
            expr: Box::new(Expr::Index {
                base: Box::new(Expr::Field {
                    base: Box::new(Expr::Var("self".to_string())),
                    field: "raw".to_string(),
                }),
                index: Box::new(Expr::Literal(Literal::Unsigned((offset + byte_i) as u128))),
            }),
            ty: fty.clone(),
        };
        let shifted = if byte_i == 0 {
            byte_val
        } else {
            Expr::Binary {
                op: BinaryOperator::ShiftLeft,
                left: Box::new(byte_val),
                right: Box::new(Expr::Literal(Literal::Unsigned((byte_i * 8) as u128))),
                overflow: OverflowBehavior::Wrapping,
            }
        };
        acc_expr = Some(match acc_expr {
            None => shifted,
            Some(prev) => Expr::Binary {
                op: BinaryOperator::BitOr,
                left: Box::new(prev),
                right: Box::new(shifted),
                overflow: OverflowBehavior::Wrapping,
            },
        });
    }
    let mut func = Function {
        id: FunctionId(fn_id),
        visibility: Visibility::Public,
        name: format!("read_{fname}"),
        generics: Vec::new(),
        receiver: ReceiverKind::Ref,
        is_unsafe: false,
        is_const: false,
        is_extern_c: false,
        is_no_mangle: false,
        parameters: Vec::new(),
        return_type: fty.clone(),
        contracts: FunctionContracts::default(),
        body: vec![Stmt::TailExpr(acc_expr?)],
        low_ir: None,
    };
    func.low_ir = Some(lower_to_low_ir(&func));
    Some(func)
}

fn build_le_writer_method(
    fn_id: u32,
    fname: &str,
    fty: &Type,
    offset: usize,
    sz: usize,
) -> Option<Function> {
    if !matches!(fty, Type::Integer { signed: false, bits: 8 | 16 | 32 | 64 }) {
        return None;
    }
    let mut stmts = Vec::new();
    for byte_i in 0..sz {
        let shifted = if byte_i == 0 {
            Expr::Var("value".to_string())
        } else {
            Expr::Binary {
                op: BinaryOperator::ShiftRight,
                left: Box::new(Expr::Var("value".to_string())),
                right: Box::new(Expr::Literal(Literal::Unsigned((byte_i * 8) as u128))),
                overflow: OverflowBehavior::Wrapping,
            }
        };
        let masked = Expr::Cast {
            expr: Box::new(Expr::Binary {
                op: BinaryOperator::BitAnd,
                left: Box::new(shifted),
                right: Box::new(Expr::Literal(Literal::Unsigned(0xFF))),
                overflow: OverflowBehavior::Wrapping,
            }),
            ty: Type::u8(),
        };
        stmts.push(Stmt::Assign {
            target: Expr::Index {
                base: Box::new(Expr::Field {
                    base: Box::new(Expr::Var("self".to_string())),
                    field: "raw".to_string(),
                }),
                index: Box::new(Expr::Literal(Literal::Unsigned((offset + byte_i) as u128))),
            },
            value: masked,
        });
    }
    let mut func = Function {
        id: FunctionId(fn_id),
        visibility: Visibility::Public,
        name: format!("write_{fname}"),
        generics: Vec::new(),
        receiver: ReceiverKind::RefMut,
        is_unsafe: false,
        is_const: false,
        is_extern_c: false,
        is_no_mangle: false,
        parameters: vec![Parameter {
            id: ValueId(1),
            name: "value".to_string(),
            mutable: false,
            ty: fty.clone(),
        }],
        return_type: Type::Unit,
        contracts: FunctionContracts::default(),
        body: stmts,
        low_ir: None,
    };
    func.low_ir = Some(lower_to_low_ir(&func));
    Some(func)
}


// ============================================================================
// 0. Type Resolution Pass (v0.5.0 — Recursive Type Alias Canonicalization)
// ============================================================================

/// Resolves `type Alias = Target;` definitions recursively across all struct fields,
/// union fields, enum variants, constants, statics, traits, impl blocks, function
/// signatures, `let` annotations, casts, closures, and turbofish type arguments.
///
/// Running this pass before `PackedStructLoweringPass`, `UnionLoweringPass`,
/// `MonomorphizationPass`, and `rb-verifier` ensures byte-size calculations and
/// scalar/composite type checks operate on canonical underlying types.
pub struct TypeResolutionPass;

impl TypeResolutionPass {
    fn resolve_type(
        ty: &mut Type,
        aliases: &HashMap<String, Type>,
        depth: usize,
        resolved_count: &mut usize,
    ) {
        if depth > 16 {
            return;
        }
        match ty {
            Type::Named(name) => {
                if let Some(target) = aliases.get(name.as_str()) {
                    *ty = target.clone();
                    *resolved_count += 1;
                    Self::resolve_type(ty, aliases, depth + 1, resolved_count);
                }
            }
            Type::Array { element, .. } | Type::ConstGenericArray { element, .. } | Type::Slice { element } => {
                Self::resolve_type(element, aliases, depth + 1, resolved_count);
            }
            Type::Tuple(elems) => {
                for e in elems {
                    Self::resolve_type(e, aliases, depth + 1, resolved_count);
                }
            }
            Type::Reference { target, .. } | Type::Pointer { target, .. } => {
                Self::resolve_type(target, aliases, depth + 1, resolved_count);
            }
            _ => {}
        }
    }

    fn resolve_expr(expr: &mut Expr, aliases: &HashMap<String, Type>, count: &mut usize) {
        match expr {
            Expr::Binary { left, right, .. } => {
                Self::resolve_expr(left, aliases, count);
                Self::resolve_expr(right, aliases, count);
            }
            Expr::Unary { operand, .. } | Expr::Try(operand) => {
                Self::resolve_expr(operand, aliases, count);
            }
            Expr::Cast { expr, ty } => {
                Self::resolve_expr(expr, aliases, count);
                Self::resolve_type(ty, aliases, 0, count);
            }
            Expr::Range { start, end, .. } => {
                if let Some(s) = start { Self::resolve_expr(s, aliases, count); }
                if let Some(e) = end { Self::resolve_expr(e, aliases, count); }
            }
            Expr::Closure { params, body } => {
                for (_, pty) in params {
                    if let Some(t) = pty {
                        Self::resolve_type(t, aliases, 0, count);
                    }
                }
                Self::resolve_expr(body, aliases, count);
            }
            Expr::Call { type_args, args, .. } => {
                for ta in type_args {
                    Self::resolve_type(ta, aliases, 0, count);
                }
                for a in args {
                    Self::resolve_expr(a, aliases, count);
                }
            }
            Expr::MethodCall { receiver, args, .. } => {
                Self::resolve_expr(receiver, aliases, count);
                for a in args {
                    Self::resolve_expr(a, aliases, count);
                }
            }
            Expr::Field { base, .. } => Self::resolve_expr(base, aliases, count),
            Expr::Index { base, index } => {
                Self::resolve_expr(base, aliases, count);
                Self::resolve_expr(index, aliases, count);
            }
            Expr::StructInit { fields, .. } => {
                for (_, v) in fields {
                    Self::resolve_expr(v, aliases, count);
                }
            }
            Expr::ArrayInit(items) | Expr::Tuple(items) => {
                for i in items {
                    Self::resolve_expr(i, aliases, count);
                }
            }
            Expr::ArrayRepeat { value, .. } => Self::resolve_expr(value, aliases, count),
            Expr::If { condition, then_branch, else_branch } => {
                Self::resolve_expr(condition, aliases, count);
                Self::resolve_stmts(then_branch, aliases, count);
                if let Some(eb) = else_branch {
                    Self::resolve_stmts(eb, aliases, count);
                }
            }
            Expr::Match { scrutinee, arms } => {
                Self::resolve_expr(scrutinee, aliases, count);
                for arm in arms {
                    if let Some(g) = &mut arm.guard {
                        Self::resolve_expr(g, aliases, count);
                    }
                    Self::resolve_stmts(&mut arm.body, aliases, count);
                }
            }
            Expr::Block(stmts) | Expr::UnsafeBlock(stmts) => Self::resolve_stmts(stmts, aliases, count),
            _ => {}
        }
    }

    fn resolve_stmts(stmts: &mut [Stmt], aliases: &HashMap<String, Type>, count: &mut usize) {
        for s in stmts {
            match s {
                Stmt::Let { ty, value, .. } => {
                    if let Some(t) = ty {
                        Self::resolve_type(t, aliases, 0, count);
                    }
                    Self::resolve_expr(value, aliases, count);
                }
                Stmt::Assign { target, value } | Stmt::CompoundAssign { target, value, .. } => {
                    Self::resolve_expr(target, aliases, count);
                    Self::resolve_expr(value, aliases, count);
                }
                Stmt::Return(Some(e)) | Stmt::Expr(e) | Stmt::TailExpr(e) => {
                    Self::resolve_expr(e, aliases, count);
                }
                Stmt::If { condition, then_branch, else_branch } => {
                    Self::resolve_expr(condition, aliases, count);
                    Self::resolve_stmts(then_branch, aliases, count);
                    if let Some(eb) = else_branch {
                        Self::resolve_stmts(eb, aliases, count);
                    }
                }
                Stmt::IfLet { expr, then_branch, else_branch, .. } => {
                    Self::resolve_expr(expr, aliases, count);
                    Self::resolve_stmts(then_branch, aliases, count);
                    if let Some(eb) = else_branch {
                        Self::resolve_stmts(eb, aliases, count);
                    }
                }
                Stmt::Match { scrutinee, arms } => {
                    Self::resolve_expr(scrutinee, aliases, count);
                    for arm in arms {
                        if let Some(g) = &mut arm.guard {
                            Self::resolve_expr(g, aliases, count);
                        }
                        Self::resolve_stmts(&mut arm.body, aliases, count);
                    }
                }
                Stmt::While { condition, body } => {
                    Self::resolve_expr(condition, aliases, count);
                    Self::resolve_stmts(body, aliases, count);
                }
                Stmt::WhileLet { expr, body, .. } => {
                    Self::resolve_expr(expr, aliases, count);
                    Self::resolve_stmts(body, aliases, count);
                }
                Stmt::For { iter, body, .. } => {
                    Self::resolve_expr(iter, aliases, count);
                    Self::resolve_stmts(body, aliases, count);
                }
                Stmt::Loop { body } => Self::resolve_stmts(body, aliases, count),
                _ => {}
            }
        }
    }

    fn resolve_fn(func: &mut Function, aliases: &HashMap<String, Type>, count: &mut usize) {
        for p in &mut func.parameters {
            Self::resolve_type(&mut p.ty, aliases, 0, count);
        }
        Self::resolve_type(&mut func.return_type, aliases, 0, count);
        Self::resolve_stmts(&mut func.body, aliases, count);
    }
}

impl CompilerPass for TypeResolutionPass {
    fn name(&self) -> &str {
        "type-resolution"
    }

    fn run(&self, module: &mut Module) -> BridgeResult<Vec<Diagnostic>> {
        if module.type_aliases.is_empty() {
            return Ok(Vec::new());
        }
        let aliases: HashMap<String, Type> = module
            .type_aliases
            .iter()
            .map(|a| (a.name.clone(), a.target.clone()))
            .collect();

        let mut count = 0usize;

        for alias in &mut module.type_aliases {
            Self::resolve_type(&mut alias.target, &aliases, 0, &mut count);
        }
        for s in &mut module.structs {
            for f in &mut s.fields {
                Self::resolve_type(&mut f.ty, &aliases, 0, &mut count);
            }
        }
        for u in &mut module.unions {
            for f in &mut u.fields {
                Self::resolve_type(&mut f.ty, &aliases, 0, &mut count);
            }
        }
        for e in &mut module.enums {
            for v in &mut e.variants {
                for t in &mut v.fields {
                    Self::resolve_type(t, &aliases, 0, &mut count);
                }
            }
        }
        for c in &mut module.consts {
            Self::resolve_type(&mut c.ty, &aliases, 0, &mut count);
            Self::resolve_expr(&mut c.value, &aliases, &mut count);
        }
        for st in &mut module.statics {
            Self::resolve_type(&mut st.ty, &aliases, 0, &mut count);
            Self::resolve_expr(&mut st.value, &aliases, &mut count);
        }
        for tr in &mut module.traits {
            for m in &mut tr.methods {
                for p in &mut m.parameters {
                    Self::resolve_type(&mut p.ty, &aliases, 0, &mut count);
                }
                Self::resolve_type(&mut m.return_type, &aliases, 0, &mut count);
            }
        }
        for imp in &mut module.impls {
            for m in &mut imp.methods {
                Self::resolve_fn(m, &aliases, &mut count);
            }
        }
        for func in &mut module.functions {
            Self::resolve_fn(func, &aliases, &mut count);
        }

        let mut diags = Vec::new();
        if count > 0 {
            diags.push(Diagnostic {
                level: DiagnosticLevel::Info,
                feature: "type_alias_resolution".to_string(),
                strategy: TranslationStrategy::SemanticLowering,
                message: format!(
                    "resolved {count} type alias reference(s) across {} alias definition(s)",
                    module.type_aliases.len()
                ),
            });
        }
        Ok(diags)
    }
}

// ============================================================================
// 1. Type Normalization Pass
// ============================================================================

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum TargetKind {
    PlainRattle,
    RustDialectRattle,
    PureRustNoStd,
}

pub struct TypeNormalizationPass {
    pub target: TargetKind,
}

impl TypeNormalizationPass {
    pub fn new(target: TargetKind) -> Self {
        Self { target }
    }
}

impl CompilerPass for TypeNormalizationPass {
    fn name(&self) -> &str {
        "type-normalization"
    }

    fn run(&self, module: &mut Module) -> BridgeResult<Vec<Diagnostic>> {
        let mut diags = Vec::new();
        for s in &mut module.structs {
            match self.target {
                TargetKind::PlainRattle => {
                    let is_copy = s.derives.iter().any(|d| d == "Copy");
                    let has_drop = s.derives.iter().any(|d| d == "Drop");
                    if !is_copy && !has_drop {
                        s.derives.push("Drop".to_string());
                        diags.push(Diagnostic {
                            level: DiagnosticLevel::Info,
                            feature: "implicit_drop".to_string(),
                            strategy: TranslationStrategy::SemanticLowering,
                            message: format!(
                                "added #[derive(Drop)] to struct `{}` to preserve Rust affine semantics in plain Rattle",
                                s.name
                            ),
                        });
                    }
                }
                TargetKind::RustDialectRattle => {}
                TargetKind::PureRustNoStd => {
                    s.derives.retain(|d| d != "Drop");
                }
            }
        }
        for e in &mut module.enums {
            match self.target {
                TargetKind::PlainRattle | TargetKind::RustDialectRattle => {
                    if e.repr == ReprKind::C {
                        e.repr = ReprKind::Int(32, false);
                        diags.push(Diagnostic {
                            level: DiagnosticLevel::Info,
                            feature: "repr_c_enum".to_string(),
                            strategy: TranslationStrategy::SemanticLowering,
                            message: format!(
                                "enum `{}` lowered from #[repr(C)] to #[repr(u32)] (Rattle forbids repr(C) on enums)",
                                e.name
                            ),
                        });
                    }
                    if self.target == TargetKind::PlainRattle {
                        let is_copy = e.derives.iter().any(|d| d == "Copy");
                        let has_drop = e.derives.iter().any(|d| d == "Drop");
                        if !is_copy && !has_drop {
                            e.derives.push("Drop".to_string());
                        }
                    }
                }
                TargetKind::PureRustNoStd => {
                    e.derives.retain(|d| d != "Drop");
                }
            }
        }
        Ok(diags)
    }
}

// ============================================================================
// 2. Packed Struct Lowering Pass (LE readers + writers + use-site rewriting)
// ============================================================================

#[derive(Debug, Clone)]
struct PackedFieldLayout {
    name: String,
    ty: Type,
    offset: usize,
    width: usize,
    has_accessor: bool,
}

#[derive(Debug, Clone)]
struct PackedStructLayout {
    fields: Vec<PackedFieldLayout>,
    total_bytes: usize,
}

fn packed_field_has_le_accessors(ty: &Type, width: usize) -> bool {
    matches!(
        ty,
        Type::Integer { signed: false, bits: 8 | 16 | 32 | 64 }
    ) && ty.fixed_byte_size() == Some(width)
}

#[derive(Debug, Clone)]
struct PackedBinding {
    ty: Type,
    mutable: bool,
}

struct PackedUseRewriter {
    layouts: HashMap<String, PackedStructLayout>,
    all_struct_fields: HashMap<String, HashMap<String, Type>>,
    struct_names_by_id: HashMap<rb_ir::TypeId, String>,
    function_returns: HashMap<String, Type>,
    packed_field_names: HashSet<String>,
    scopes: Vec<HashMap<String, PackedBinding>>,
    context: String,
    current_self_type: Option<String>,
    next_temp: usize,
    const_context: bool,
}

impl PackedUseRewriter {
    fn new(
        layouts: HashMap<String, PackedStructLayout>,
        all_struct_fields: HashMap<String, HashMap<String, Type>>,
        struct_names_by_id: HashMap<rb_ir::TypeId, String>,
        function_returns: HashMap<String, Type>,
    ) -> Self {
        let packed_field_names = layouts
            .values()
            .flat_map(|layout| layout.fields.iter().map(|field| field.name.clone()))
            .collect();
        Self {
            layouts,
            all_struct_fields,
            struct_names_by_id,
            function_returns,
            packed_field_names,
            scopes: Vec::new(),
            context: String::new(),
            current_self_type: None,
            next_temp: 0,
            const_context: false,
        }
    }

    fn error(&self, message: impl Into<String>) -> BridgeError {
        BridgeError::new(format!("{} in {}", message.into(), self.context))
    }

    fn canonical_struct_name(&self, name: &str) -> Option<String> {
        let resolved_self;
        let name = if name == "Self" || name.ends_with("::Self") {
            resolved_self = self.current_self_type.as_deref()?;
            resolved_self
        } else {
            name
        };
        let short = name.rsplit("::").next().unwrap_or(name);
        let short_without_generics = short.split('<').next().unwrap_or(short);
        let name_without_generics = name.split('<').next().unwrap_or(name);
        for candidate in [
            name,
            name_without_generics,
            short,
            short_without_generics,
        ] {
            if self.layouts.contains_key(candidate)
                || self.all_struct_fields.contains_key(candidate)
            {
                return Some(candidate.to_string());
            }
        }
        None
    }

    fn struct_name_for_type(&self, ty: &Type) -> Option<String> {
        match ty {
            Type::Named(name) => self.canonical_struct_name(name),
            Type::Struct(id) => self.struct_names_by_id.get(id).cloned(),
            Type::Reference { target, .. } | Type::Pointer { target, .. } => {
                self.struct_name_for_type(target)
            }
            _ => None,
        }
    }

    fn lookup_binding(&self, name: &str) -> Option<&PackedBinding> {
        self.scopes
            .iter()
            .rev()
            .find_map(|scope| scope.get(name))
    }

    fn infer_expr_type(&self, expr: &Expr) -> Option<Type> {
        match expr {
            Expr::Var(name) => self.lookup_binding(name).map(|binding| binding.ty.clone()),
            Expr::StructInit { name, .. } => Some(Type::Named(
                self.canonical_struct_name(name).unwrap_or_else(|| name.clone()),
            )),
            Expr::Cast { ty, .. } => Some(ty.clone()),
            Expr::Unary { op, operand } => {
                let inner = self.infer_expr_type(operand)?;
                match op {
                    rb_ir::UnaryOperator::Ref => Some(Type::Reference {
                        target: Box::new(inner),
                        mutability: Mutability::Immutable,
                    }),
                    rb_ir::UnaryOperator::RefMut => Some(Type::Reference {
                        target: Box::new(inner),
                        mutability: Mutability::Mutable,
                    }),
                    rb_ir::UnaryOperator::Deref => match inner {
                        Type::Reference { target, .. } | Type::Pointer { target, .. } => {
                            Some(*target)
                        }
                        _ => None,
                    },
                    _ => None,
                }
            }
            Expr::Field { base, field } => {
                let base_ty = self.infer_expr_type(base)?;
                let struct_name = self.struct_name_for_type(&base_ty)?;
                self.all_struct_fields
                    .get(&struct_name)
                    .and_then(|fields| fields.get(field))
                    .cloned()
            }
            Expr::Index { base, .. } => match self.infer_expr_type(base)? {
                Type::Array { element, .. } | Type::Slice { element } => Some(*element),
                _ => None,
            },
            Expr::Call { callee, .. } => {
                if let Some(ty) = self.function_returns.get(callee) {
                    return Some(ty.clone());
                }
                let short = callee.rsplit("::").next().unwrap_or(callee);
                self.function_returns.get(short).cloned()
            }
            _ => None,
        }
    }

    fn expr_place_label(expr: &Expr) -> String {
        match expr {
            Expr::Var(name) => format!("`{name}`"),
            Expr::Field { base, field } => {
                format!("`{}.{}`", Self::expr_place_label(base), field)
            }
            _ => "a complex receiver".to_string(),
        }
    }

    fn packed_field(
        &self,
        base: &Expr,
        field: &str,
    ) -> BridgeResult<Option<(String, String)>> {
        let base_ty = match self.infer_expr_type(base) {
            Some(ty) => ty,
            None => {
                if self.packed_field_names.contains(field) {
                    return Err(self.error(format!(
                        "cannot resolve the base type for packed field `.{}` on {}; use a typed parameter, an explicitly typed local, or `--no-lower-packed`",
                        field,
                        Self::expr_place_label(base)
                    )));
                }
                return Ok(None);
            }
        };

        let struct_name = match self.struct_name_for_type(&base_ty) {
            Some(name) => name,
            None => {
                if self.packed_field_names.contains(field) {
                    return Err(self.error(format!(
                        "cannot resolve packed field `.{}` on {} of type `{}`; use a struct-typed receiver or `--no-lower-packed`",
                        field,
                        Self::expr_place_label(base),
                        base_ty.format_rust_like()
                    )));
                }
                return Ok(None);
            }
        };

        let Some(layout) = self.layouts.get(&struct_name) else {
            if !self.all_struct_fields.contains_key(&struct_name)
                && self.packed_field_names.contains(field)
            {
                return Err(self.error(format!(
                    "cannot resolve packed field `.{}` on {}: struct `{}` has no known field layout; use `--no-lower-packed` if this external type accesses a packed field",
                    field,
                    Self::expr_place_label(base),
                    struct_name
                )));
            }
            return Ok(None);
        };

        let Some(packed_field) = layout.fields.iter().find(|candidate| candidate.name == field)
        else {
            return Err(self.error(format!(
                "field `.{}` is not part of lowered packed struct `{}`; refusing to emit an access to a removed field",
                field, struct_name
            )));
        };
        if !packed_field.has_accessor {
            return Err(self.error(format!(
                "packed field `.{}` on `{}` has type `{}` without generated LE accessors (arrays and non-integer fields are not supported); use `--no-lower-packed` to keep the original layout",
                field,
                struct_name,
                packed_field.ty.format_rust_like()
            )));
        }

        if !matches!(base, Expr::Var(_)) {
            return Err(self.error(format!(
                "cannot lower packed field `.{}` on `{}`: nested or borrowed packed receivers are not supported; bind the value to a typed local or use `--no-lower-packed`",
                field, struct_name
            )));
        }

        Ok(Some((packed_field.name.clone(), struct_name)))
    }

    fn ensure_writable(&self, base: &Expr, field: &str) -> BridgeResult<()> {
        let Expr::Var(name) = base else {
            return Err(self.error(format!(
                "cannot lower write to packed field `.{}`: receiver must be a mutable variable",
                field
            )));
        };
        let Some(binding) = self.lookup_binding(name) else {
            return Err(self.error(format!(
                "cannot lower write to packed field `.{}`: binding `{}` has no known type",
                field, name
            )));
        };
        match &binding.ty {
            Type::Reference {
                mutability: Mutability::Mutable,
                ..
            } => Ok(()),
            Type::Reference { .. } => Err(self.error(format!(
                "cannot write packed field `.{}` through immutable receiver `{}`",
                field, name
            ))),
            Type::Pointer { .. } => Err(self.error(format!(
                "cannot lower write to packed field `.{}` through raw pointer receiver `{}`; use `--no-lower-packed`",
                field, name
            ))),
            _ if binding.mutable => Ok(()),
            _ => Err(self.error(format!(
                "cannot write packed field `.{}` through immutable binding `{}`; make it `mut` or use `--no-lower-packed`",
                field, name
            ))),
        }
    }

    fn rewrite_scoped_stmts(&mut self, stmts: &mut [Stmt]) -> BridgeResult<()> {
        self.scopes.push(HashMap::new());
        let result = self.rewrite_stmts(stmts);
        self.scopes.pop();
        result
    }

    fn rewrite_pattern(&self, pattern: &Pattern) -> BridgeResult<()> {
        match pattern {
            Pattern::StructVariant { path, fields, .. } => {
                if let Some(name) = path.last() {
                    if self.layouts.contains_key(name) {
                        return Err(self.error(format!(
                            "packed struct pattern `{}` cannot be lowered after fields are replaced by `raw`; use `--no-lower-packed`",
                            name
                        )));
                    }
                }
                for (_, field) in fields {
                    self.rewrite_pattern(field)?;
                }
                Ok(())
            }
            Pattern::TupleVariant { fields, .. } | Pattern::Tuple(fields) => {
                for field in fields {
                    self.rewrite_pattern(field)?;
                }
                Ok(())
            }
            Pattern::Or(patterns) => {
                for pattern in patterns {
                    self.rewrite_pattern(pattern)?;
                }
                Ok(())
            }
            _ => Ok(()),
        }
    }

    fn rewrite_struct_init(
        &mut self,
        expr_name: &str,
        fields: &mut Vec<(String, Expr)>,
    ) -> BridgeResult<Option<Expr>> {
        let Some(name) = self.canonical_struct_name(expr_name) else {
            return Ok(None);
        };
        let Some(layout) = self.layouts.get(&name).cloned() else {
            return Ok(None);
        };
        if self.const_context {
            return Err(self.error(format!(
                "packed struct literal `{}` cannot be lowered in a const/static initializer because constructor writes are not const-evaluable; use `--no-lower-packed`",
                name
            )));
        }

        let mut seen = HashSet::new();
        for (field, _) in fields.iter() {
            if !seen.insert(field.clone()) {
                return Err(self.error(format!(
                    "packed struct literal `{}` initializes field `{}` more than once",
                    name, field
                )));
            }
            if !layout.fields.iter().any(|candidate| candidate.name == *field) {
                return Err(self.error(format!(
                    "packed struct literal `{}` initializes unknown field `{}`",
                    name, field
                )));
            }
        }
        for field in &layout.fields {
            if !seen.contains(&field.name) {
                return Err(self.error(format!(
                    "packed struct literal `{}` is missing field `{}`; all fields are required for byte packing",
                    name, field.name
                )));
            }
            if !field.has_accessor {
                return Err(self.error(format!(
                    "packed struct literal `{}` initializes field `{}` of type `{}` without a generated LE writer; use `--no-lower-packed` or construct the raw bytes explicitly",
                    name,
                    field.name,
                    field.ty.format_rust_like()
                )));
            }
        }

        let mut rewritten_fields = std::mem::take(fields);
        for (_, value) in &mut rewritten_fields {
            self.rewrite_expr(value)?;
        }

        let temp = format!("__rb_packed_init_{}", self.next_temp);
        self.next_temp += 1;
        let mut stmts = vec![Stmt::Let {
            name: temp.clone(),
            mutable: true,
            ty: Some(Type::Named(name.clone())),
            value: Expr::StructInit {
                name: name.clone(),
                fields: vec![(
                    "raw".to_string(),
                    Expr::ArrayRepeat {
                        value: Box::new(Expr::Literal(Literal::Unsigned(0))),
                        count: layout.total_bytes,
                    },
                )],
            },
        }];
        for (field, value) in rewritten_fields {
            stmts.push(Stmt::Expr(Expr::MethodCall {
                receiver: Box::new(Expr::Var(temp.clone())),
                method: format!("write_{field}"),
                args: vec![value],
            }));
        }
        stmts.push(Stmt::TailExpr(Expr::Var(temp)));

        Ok(Some(Expr::Block(stmts)))
    }

    fn rewrite_expr(&mut self, expr: &mut Expr) -> BridgeResult<()> {
        match expr {
            Expr::Binary { left, right, .. } => {
                self.rewrite_expr(left)?;
                self.rewrite_expr(right)?;
            }
            Expr::Unary { operand, .. } | Expr::Try(operand) => {
                self.rewrite_expr(operand)?;
            }
            Expr::Cast { expr, .. } => self.rewrite_expr(expr)?,
            Expr::Range { start, end, .. } => {
                if let Some(start) = start {
                    self.rewrite_expr(start)?;
                }
                if let Some(end) = end {
                    self.rewrite_expr(end)?;
                }
            }
            Expr::Closure { params, body } => {
                self.scopes.push(HashMap::new());
                for (name, ty) in params {
                    if let Some(ty) = ty {
                        self.scopes.last_mut().unwrap().insert(
                            name.clone(),
                            PackedBinding {
                                ty: ty.clone(),
                                mutable: false,
                            },
                        );
                    }
                }
                let result = self.rewrite_expr(body);
                self.scopes.pop();
                result?;
            }
            Expr::Call { args, .. } => {
                for arg in args {
                    self.rewrite_expr(arg)?;
                }
            }
            Expr::MethodCall { receiver, args, .. } => {
                self.rewrite_expr(receiver)?;
                for arg in args {
                    self.rewrite_expr(arg)?;
                }
            }
            Expr::Field { base, field } => {
                self.rewrite_expr(base)?;
                if let Some((accessor_field, _)) = self.packed_field(base, field)? {
                    let receiver = std::mem::replace(
                        base,
                        Box::new(Expr::Literal(Literal::Unit)),
                    );
                    *expr = Expr::MethodCall {
                        receiver,
                        method: format!("read_{accessor_field}"),
                        args: Vec::new(),
                    };
                }
            }
            Expr::Index { base, index } => {
                self.rewrite_expr(base)?;
                self.rewrite_expr(index)?;
            }
            Expr::StructInit { name, fields } => {
                let replacement = self.rewrite_struct_init(name, fields)?;
                if let Some(replacement) = replacement {
                    *expr = replacement;
                }
            }
            Expr::ArrayInit(items) | Expr::Tuple(items) => {
                for item in items {
                    self.rewrite_expr(item)?;
                }
            }
            Expr::ArrayRepeat { value, .. } => self.rewrite_expr(value)?,
            Expr::If {
                condition,
                then_branch,
                else_branch,
            } => {
                self.rewrite_expr(condition)?;
                self.rewrite_scoped_stmts(then_branch)?;
                if let Some(else_branch) = else_branch {
                    self.rewrite_scoped_stmts(else_branch)?;
                }
            }
            Expr::Match { scrutinee, arms } => {
                self.rewrite_expr(scrutinee)?;
                for arm in arms {
                    self.rewrite_pattern(&arm.pattern)?;
                    if let Some(guard) = &mut arm.guard {
                        self.rewrite_expr(guard)?;
                    }
                    self.rewrite_scoped_stmts(&mut arm.body)?;
                }
            }
            Expr::Block(stmts) | Expr::UnsafeBlock(stmts) => {
                self.rewrite_scoped_stmts(stmts)?;
            }
            _ => {}
        }
        Ok(())
    }

    fn rewrite_stmts(&mut self, stmts: &mut [Stmt]) -> BridgeResult<()> {
        for stmt in stmts {
            match stmt {
                Stmt::Let {
                    name,
                    mutable,
                    ty,
                    value,
                } => {
                    let inferred = self.infer_expr_type(value);
                    self.rewrite_expr(value)?;
                    if let Some(binding_ty) = ty.clone().or(inferred) {
                        self.scopes.last_mut().unwrap().insert(
                            name.clone(),
                            PackedBinding {
                                ty: binding_ty,
                                mutable: *mutable,
                            },
                        );
                    }
                }
                Stmt::Assign { target, value } => {
                    let mut packed_write = None;
                    if let Expr::Field { base, field } = target {
                        if let Some((accessor_field, _)) = self.packed_field(base, field)? {
                            self.ensure_writable(base, field)?;
                            packed_write = Some((accessor_field, (**base).clone()));
                        }
                    }
                    if let Some((accessor_field, mut receiver)) = packed_write {
                        self.rewrite_expr(value)?;
                        self.rewrite_expr(&mut receiver)?;
                        *stmt = Stmt::Expr(Expr::MethodCall {
                            receiver: Box::new(receiver),
                            method: format!("write_{accessor_field}"),
                            args: vec![std::mem::replace(
                                value,
                                Expr::Literal(Literal::Unit),
                            )],
                        });
                    } else {
                        self.rewrite_expr(target)?;
                        self.rewrite_expr(value)?;
                    }
                }
                Stmt::CompoundAssign {
                    target,
                    op,
                    value,
                    ..
                } => {
                    if let Expr::Field { base, field } = target {
                        if self.packed_field(base, field)?.is_some() {
                            return Err(self.error(format!(
                                "compound assignment (`{:?}`) to packed field `.{}` is not supported by the generated `write_{}` accessor; rewrite it as an explicit read plus write or use `--no-lower-packed`",
                                op, field, field
                            )));
                        }
                    }
                    self.rewrite_expr(target)?;
                    self.rewrite_expr(value)?;
                }
                Stmt::Return(Some(expr)) | Stmt::Expr(expr) | Stmt::TailExpr(expr) => {
                    self.rewrite_expr(expr)?;
                }
                Stmt::If {
                    condition,
                    then_branch,
                    else_branch,
                } => {
                    self.rewrite_expr(condition)?;
                    self.rewrite_scoped_stmts(then_branch)?;
                    if let Some(else_branch) = else_branch {
                        self.rewrite_scoped_stmts(else_branch)?;
                    }
                }
                Stmt::IfLet {
                    pattern,
                    expr,
                    then_branch,
                    else_branch,
                } => {
                    self.rewrite_pattern(pattern)?;
                    self.rewrite_expr(expr)?;
                    self.rewrite_scoped_stmts(then_branch)?;
                    if let Some(else_branch) = else_branch {
                        self.rewrite_scoped_stmts(else_branch)?;
                    }
                }
                Stmt::Match { scrutinee, arms } => {
                    self.rewrite_expr(scrutinee)?;
                    for arm in arms {
                        self.rewrite_pattern(&arm.pattern)?;
                        if let Some(guard) = &mut arm.guard {
                            self.rewrite_expr(guard)?;
                        }
                        self.rewrite_scoped_stmts(&mut arm.body)?;
                    }
                }
                Stmt::While { condition, body } => {
                    self.rewrite_expr(condition)?;
                    self.rewrite_scoped_stmts(body)?;
                }
                Stmt::WhileLet {
                    pattern,
                    expr,
                    body,
                } => {
                    self.rewrite_pattern(pattern)?;
                    self.rewrite_expr(expr)?;
                    self.rewrite_scoped_stmts(body)?;
                }
                Stmt::For { var, iter, body } => {
                    let element_ty = match self.infer_expr_type(iter) {
                        Some(Type::Array { element, .. }) | Some(Type::Slice { element }) => {
                            Some(*element)
                        }
                        _ => None,
                    };
                    self.rewrite_expr(iter)?;
                    self.scopes.push(HashMap::new());
                    if let Some(ty) = element_ty {
                        self.scopes.last_mut().unwrap().insert(
                            var.clone(),
                            PackedBinding {
                                ty,
                                mutable: false,
                            },
                        );
                    }
                    let result = self.rewrite_stmts(body);
                    self.scopes.pop();
                    result?;
                }
                Stmt::Loop { body } => self.rewrite_scoped_stmts(body)?,
                Stmt::Break
                | Stmt::Continue
                | Stmt::Return(None)
                | Stmt::Prove(_) => {}
            }
        }
        Ok(())
    }

    fn rewrite_function(
        &mut self,
        func: &mut Function,
        self_type: Option<(&str, ReceiverKind)>,
        context: String,
    ) -> BridgeResult<()> {
        self.context = context;
        self.const_context = false;
        self.current_self_type = self_type.map(|(target, _)| target.to_string());
        self.scopes.clear();
        self.scopes.push(HashMap::new());

        if let Some((target, receiver)) = self_type {
            let mutable = matches!(receiver, ReceiverKind::MutValue | ReceiverKind::RefMut);
            self.scopes.last_mut().unwrap().insert(
                "self".to_string(),
                PackedBinding {
                    ty: Type::Named(target.to_string()),
                    mutable,
                },
            );
        }
        for parameter in &func.parameters {
            self.scopes.last_mut().unwrap().insert(
                parameter.name.clone(),
                PackedBinding {
                    ty: parameter.ty.clone(),
                    mutable: parameter.mutable,
                },
            );
        }

        self.rewrite_scoped_stmts(&mut func.body)?;
        self.scopes.clear();
        func.low_ir = Some(lower_to_low_ir(func));
        Ok(())
    }

    fn rewrite_const_expr(&mut self, expr: &mut Expr, context: String) -> BridgeResult<()> {
        self.context = context;
        self.const_context = true;
        self.current_self_type = None;
        self.scopes.clear();
        self.scopes.push(HashMap::new());
        let result = self.rewrite_expr(expr);
        self.const_context = false;
        result
    }
}

pub struct PackedStructLoweringPass;

impl CompilerPass for PackedStructLoweringPass {
    fn name(&self) -> &str {
        "packed-struct-lowering"
    }

    fn run(&self, module: &mut Module) -> BridgeResult<Vec<Diagnostic>> {
        let mut diags = Vec::new();
        let mut generated_impls = Vec::new();
        let mut next_fn_id = 10_000u32;

        let struct_names_by_id: HashMap<rb_ir::TypeId, String> = module
            .structs
            .iter()
            .map(|s| (s.id, s.name.clone()))
            .collect();
        let mut all_struct_fields: HashMap<String, HashMap<String, Type>> = module
            .structs
            .iter()
            .map(|s| {
                (
                    s.name.clone(),
                    s.fields
                        .iter()
                        .map(|field| (field.name.clone(), field.ty.clone()))
                        .collect(),
                )
            })
            .collect();
        let mut function_returns = HashMap::new();
        for function in &module.functions {
            function_returns.insert(function.name.clone(), function.return_type.clone());
        }
        for implementation in &module.impls {
            for method in &implementation.methods {
                function_returns
                    .entry(method.name.clone())
                    .or_insert_with(|| method.return_type.clone());
            }
        }

        let mut packed_layouts = HashMap::new();
        for s in &mut module.structs {
            if s.repr != ReprKind::Packed {
                continue;
            }
            let mut offset = 0usize;
            let mut field_layouts = Vec::new();
            let mut all_known = true;
            for f in &s.fields {
                if let Some(sz) = f.ty.fixed_byte_size() {
                    let has_accessor = packed_field_has_le_accessors(&f.ty, sz);
                    field_layouts.push(PackedFieldLayout {
                        name: f.name.clone(),
                        ty: f.ty.clone(),
                        offset,
                        width: sz,
                        has_accessor,
                    });
                    offset += sz;
                } else {
                    all_known = false;
                    break;
                }
            }

            let raw_name_collision = s.fields.iter().any(|field| field.name == "raw");
            if all_known && offset > 0 && !raw_name_collision {
                let total_bytes = offset;
                let layout = PackedStructLayout {
                    fields: field_layouts,
                    total_bytes,
                };
                s.repr = ReprKind::C;
                s.fields = vec![FieldDef {
                    visibility: Visibility::Public,
                    name: "raw".to_string(),
                    ty: Type::Array {
                        element: Box::new(Type::u8()),
                        length: total_bytes,
                    },
                }];

                let mut methods = Vec::new();
                for field in &layout.fields {
                    if let Some(reader) = build_le_reader_method(
                        next_fn_id,
                        &field.name,
                        &field.ty,
                        field.offset,
                        field.width,
                    ) {
                        next_fn_id += 1;
                        methods.push(reader);
                    }
                    if let Some(writer) = build_le_writer_method(
                        next_fn_id,
                        &field.name,
                        &field.ty,
                        field.offset,
                        field.width,
                    ) {
                        next_fn_id += 1;
                        methods.push(writer);
                    }
                }
                if !methods.is_empty() {
                    generated_impls.push(ImplBlock {
                        generics: s.generics.clone(),
                        trait_name: None,
                        target_type: s.name.clone(),
                        ghost_defs: Vec::new(),
                        methods,
                    });
                }
                all_struct_fields.insert(
                    s.name.clone(),
                    layout
                        .fields
                        .iter()
                        .map(|field| (field.name.clone(), field.ty.clone()))
                        .collect(),
                );
                packed_layouts.insert(s.name.clone(), layout);
                diags.push(Diagnostic {
                    level: DiagnosticLevel::Info,
                    feature: "repr_packed".to_string(),
                    strategy: TranslationStrategy::SemanticLowering,
                    message: format!(
                        "lowered #[repr(packed)] struct `{}` into safe #[repr(C)] `raw: [u8; {total_bytes}]` with LE read/write accessors",
                        s.name
                    ),
                });
            } else {
                s.repr = ReprKind::C;
                diags.push(Diagnostic {
                    level: DiagnosticLevel::Warning,
                    feature: "repr_packed".to_string(),
                    strategy: TranslationStrategy::SemanticLowering,
                    message: format!(
                        "#[repr(packed)] struct `{}` is preserved as #[repr(C)] because it has fields without fixed byte size or already defines a `raw` field",
                        s.name
                    ),
                });
            }
        }

        let mut rewriter = PackedUseRewriter::new(
            packed_layouts,
            all_struct_fields,
            struct_names_by_id,
            function_returns,
        );

        for constant in &mut module.consts {
            rewriter.rewrite_const_expr(
                &mut constant.value,
                format!("const `{}`", constant.name),
            )?;
        }
        for static_value in &mut module.statics {
            rewriter.rewrite_const_expr(
                &mut static_value.value,
                format!("static `{}`", static_value.name),
            )?;
        }
        for function in &mut module.functions {
            rewriter.rewrite_function(
                function,
                None,
                format!("function `{}`", function.name),
            )?;
        }
        for implementation in &mut module.impls {
            let target_type = implementation.target_type.clone();
            for method in &mut implementation.methods {
                rewriter.rewrite_function(
                    method,
                    Some((&target_type, method.receiver)),
                    format!("impl method `{}::{}`", target_type, method.name),
                )?;
            }
        }

        module.impls.extend(generated_impls);
        Ok(diags)
    }
}

// ============================================================================
// 3. Union Lowering Pass (`union` -> safe `#[repr(C)] raw: [u8; MAX_SIZE]` + LE accessors)
// ============================================================================

pub struct UnionLoweringPass;

impl CompilerPass for UnionLoweringPass {
    fn name(&self) -> &str {
        "union-lowering"
    }

    fn run(&self, module: &mut Module) -> BridgeResult<Vec<Diagnostic>> {
        let mut diags = Vec::new();
        let mut next_fn_id = 20_000u32;
        let drained_unions = std::mem::take(&mut module.unions);

        for u in drained_unions {
            let mut max_size = 0usize;
            for f in &u.fields {
                if let Some(sz) = f.ty.fixed_byte_size() {
                    if sz > max_size {
                        max_size = sz;
                    }
                }
            }
            if max_size == 0 {
                max_size = 8;
            }
            let mut derives = u.derives.clone();
            if !derives.iter().any(|d| d == "Copy") {
                derives.push("Copy".to_string());
            }
            if !derives.iter().any(|d| d == "Clone") {
                derives.push("Clone".to_string());
            }

            module.structs.push(StructDef {
                id: u.id,
                visibility: u.visibility,
                name: u.name.clone(),
                generics: u.generics.clone(),
                repr: ReprKind::C,
                derives,
                is_tuple: false,
                fields: vec![FieldDef {
                    visibility: Visibility::Public,
                    name: "raw".to_string(),
                    ty: Type::Array {
                        element: Box::new(Type::u8()),
                        length: max_size,
                    },
                }],
                ghost_fields: Vec::new(),
            });

            let mut methods = Vec::new();
            for f in &u.fields {
                if let Some(sz) = f.ty.fixed_byte_size() {
                    if let Some(rm) = build_le_reader_method(next_fn_id, &f.name, &f.ty, 0, sz) {
                        next_fn_id += 1;
                        methods.push(rm);
                    }
                    if let Some(wm) = build_le_writer_method(next_fn_id, &f.name, &f.ty, 0, sz) {
                        next_fn_id += 1;
                        methods.push(wm);
                    }
                }
            }
            if !methods.is_empty() {
                module.impls.push(ImplBlock {
                    generics: u.generics,
                    trait_name: None,
                    target_type: u.name.clone(),
                    ghost_defs: Vec::new(),
                    methods,
                });
            }
            diags.push(Diagnostic {
                level: DiagnosticLevel::Info,
                feature: "union_types".to_string(),
                strategy: TranslationStrategy::SemanticLowering,
                message: format!(
                    "lowered `union {}` into safe #[repr(C)] struct `raw: [u8; {max_size}]` with LE read/write overlays",
                    u.name
                ),
            });
        }

        Ok(diags)
    }
}

// ============================================================================
// 4. Static Mut Lowering Pass
// ============================================================================

pub struct StaticMutLoweringPass;

impl CompilerPass for StaticMutLoweringPass {
    fn name(&self) -> &str {
        "static-mut-lowering"
    }

    fn run(&self, module: &mut Module) -> BridgeResult<Vec<Diagnostic>> {
        let mut diags = Vec::new();
        for st in &mut module.statics {
            if st.mutability == Mutability::Mutable {
                let atomic_ty = match &st.ty {
                    Type::Integer { signed: false, bits: 64 } => Some("AtomicU64"),
                    Type::Integer { signed: false, bits: 32 } => Some("AtomicU32"),
                    Type::Usize => Some("AtomicUsize"),
                    Type::Bool => Some("AtomicBool"),
                    _ => None,
                };
                st.mutability = Mutability::Immutable;
                if let Some(atom) = atomic_ty {
                    let old_val = st.value.clone();
                    st.ty = Type::Named(format!("core::sync::atomic::{atom}"));
                    st.value = Expr::Call {
                        callee: format!("core::sync::atomic::{atom}::new"),
                        type_args: Vec::new(),
                        args: vec![old_val],
                    };
                    diags.push(Diagnostic {
                        level: DiagnosticLevel::Info,
                        feature: "static_mut".to_string(),
                        strategy: TranslationStrategy::SemanticLowering,
                        message: format!(
                            "lowered `static mut {}` into lock-free `static {}: {atom}`",
                            st.name, st.name
                        ),
                    });
                } else {
                    let inner = st.ty.format_rust_like();
                    let old_val = st.value.clone();
                    st.ty = Type::Named(format!("rrcl::SyncCell<{inner}>"));
                    st.value = Expr::Call {
                        callee: "rrcl::SyncCell::new".to_string(),
                        type_args: Vec::new(),
                        args: vec![old_val],
                    };
                    diags.push(Diagnostic {
                        level: DiagnosticLevel::Warning,
                        feature: "static_mut".to_string(),
                        strategy: TranslationStrategy::Polyfill,
                        message: format!(
                            "lowered `static mut {}` into `rrcl::SyncCell<{inner}>`",
                            st.name
                        ),
                    });
                }
            }
        }
        Ok(diags)
    }
}

// ============================================================================
// 5. Try (`?`) Operator Lowering Pass
// ============================================================================

pub struct TryOperatorLoweringPass;

impl TryOperatorLoweringPass {
    fn lower_expr(expr: &mut Expr, count: &mut usize) {
        match expr {
            Expr::Try(inner) => {
                Self::lower_expr(inner, count);
                *count += 1;
                let scrutinee = inner.clone();
                *expr = Expr::Match {
                    scrutinee,
                    arms: vec![
                        MatchArm {
                            pattern: Pattern::TupleVariant {
                                path: vec!["Ok".to_string()],
                                fields: vec![Pattern::Ident {
                                    name: "__rb_ok".to_string(),
                                    mutable: false,
                                }],
                            },
                            guard: None,
                            body: vec![Stmt::TailExpr(Expr::Var("__rb_ok".to_string()))],
                        },
                        MatchArm {
                            pattern: Pattern::TupleVariant {
                                path: vec!["Err".to_string()],
                                fields: vec![Pattern::Ident {
                                    name: "__rb_err".to_string(),
                                    mutable: false,
                                }],
                            },
                            guard: None,
                            body: vec![Stmt::Return(Some(Expr::Call {
                                callee: "Err".to_string(),
                                type_args: Vec::new(),
                                args: vec![Expr::Var("__rb_err".to_string())],
                            }))],
                        },
                    ],
                };
            }
            Expr::Binary { left, right, .. } => {
                Self::lower_expr(left, count);
                Self::lower_expr(right, count);
            }
            Expr::Unary { operand, .. } => Self::lower_expr(operand, count),
            Expr::Cast { expr, .. } => Self::lower_expr(expr, count),
            Expr::Range { start, end, .. } => {
                if let Some(s) = start { Self::lower_expr(s, count); }
                if let Some(e) = end { Self::lower_expr(e, count); }
            }
            Expr::Closure { body, .. } => Self::lower_expr(body, count),
            Expr::Call { args, .. } => {
                for a in args { Self::lower_expr(a, count); }
            }
            Expr::MethodCall { receiver, args, .. } => {
                Self::lower_expr(receiver, count);
                for a in args { Self::lower_expr(a, count); }
            }
            Expr::Field { base, .. } => Self::lower_expr(base, count),
            Expr::Index { base, index } => {
                Self::lower_expr(base, count);
                Self::lower_expr(index, count);
            }
            Expr::StructInit { fields, .. } => {
                for (_, e) in fields { Self::lower_expr(e, count); }
            }
            Expr::ArrayInit(items) | Expr::Tuple(items) => {
                for e in items { Self::lower_expr(e, count); }
            }
            Expr::ArrayRepeat { value, .. } => Self::lower_expr(value, count),
            Expr::If { condition, then_branch, else_branch } => {
                Self::lower_expr(condition, count);
                Self::lower_stmts(then_branch, count);
                if let Some(eb) = else_branch { Self::lower_stmts(eb, count); }
            }
            Expr::Match { scrutinee, arms } => {
                Self::lower_expr(scrutinee, count);
                for arm in arms {
                    if let Some(g) = &mut arm.guard { Self::lower_expr(g, count); }
                    Self::lower_stmts(&mut arm.body, count);
                }
            }
            Expr::Block(stmts) | Expr::UnsafeBlock(stmts) => Self::lower_stmts(stmts, count),
            Expr::Literal(_) | Expr::Var(_) | Expr::Path(_) | Expr::MacroCall { .. } => {}
        }
    }

    fn lower_stmts(stmts: &mut [Stmt], count: &mut usize) {
        for stmt in stmts {
            match stmt {
                Stmt::Let { value, .. } => Self::lower_expr(value, count),
                Stmt::Assign { target, value } | Stmt::CompoundAssign { target, value, .. } => {
                    Self::lower_expr(target, count);
                    Self::lower_expr(value, count);
                }
                Stmt::Return(Some(e)) | Stmt::Expr(e) | Stmt::TailExpr(e) => Self::lower_expr(e, count),
                Stmt::While { condition, body } => {
                    Self::lower_expr(condition, count);
                    Self::lower_stmts(body, count);
                }
                Stmt::WhileLet { expr, body, .. } => {
                    Self::lower_expr(expr, count);
                    Self::lower_stmts(body, count);
                }
                Stmt::For { iter, body, .. } => {
                    Self::lower_expr(iter, count);
                    Self::lower_stmts(body, count);
                }
                Stmt::Loop { body } => Self::lower_stmts(body, count),
                Stmt::If { condition, then_branch, else_branch } => {
                    Self::lower_expr(condition, count);
                    Self::lower_stmts(then_branch, count);
                    if let Some(eb) = else_branch { Self::lower_stmts(eb, count); }
                }
                Stmt::IfLet { expr, then_branch, else_branch, .. } => {
                    Self::lower_expr(expr, count);
                    Self::lower_stmts(then_branch, count);
                    if let Some(eb) = else_branch { Self::lower_stmts(eb, count); }
                }
                Stmt::Match { scrutinee, arms } => {
                    Self::lower_expr(scrutinee, count);
                    for arm in arms {
                        if let Some(g) = &mut arm.guard { Self::lower_expr(g, count); }
                        Self::lower_stmts(&mut arm.body, count);
                    }
                }
                Stmt::Return(None) | Stmt::Break | Stmt::Continue | Stmt::Prove(_) => {}
            }
        }
    }
}

impl CompilerPass for TryOperatorLoweringPass {
    fn name(&self) -> &str {
        "try-operator-lowering"
    }

    fn run(&self, module: &mut Module) -> BridgeResult<Vec<Diagnostic>> {
        let mut count = 0usize;
        for f in &mut module.functions {
            Self::lower_stmts(&mut f.body, &mut count);
            f.low_ir = Some(lower_to_low_ir(f));
        }
        for imp in &mut module.impls {
            for m in &mut imp.methods {
                Self::lower_stmts(&mut m.body, &mut count);
                m.low_ir = Some(lower_to_low_ir(m));
            }
        }
        let mut diags = Vec::new();
        if count > 0 {
            diags.push(Diagnostic {
                level: DiagnosticLevel::Info,
                feature: "try_operator".to_string(),
                strategy: TranslationStrategy::SemanticLowering,
                message: format!("lowered {count} `?` operator(s) into explicit `match` expressions"),
            });
        }
        Ok(diags)
    }
}

// ============================================================================
// 6. IfLet / WhileLet Canonicalization Pass (`if let` -> `match`, `while let` -> `loop { match }`)
// ============================================================================

pub struct IfLetLoweringPass;

impl IfLetLoweringPass {
    fn lower_expr(expr: &mut Expr, count: &mut usize) {
        match expr {
            Expr::Binary { left, right, .. } => {
                Self::lower_expr(left, count);
                Self::lower_expr(right, count);
            }
            Expr::Unary { operand, .. } => Self::lower_expr(operand, count),
            Expr::Cast { expr, .. } | Expr::Try(expr) => Self::lower_expr(expr, count),
            Expr::Range { start, end, .. } => {
                if let Some(s) = start { Self::lower_expr(s, count); }
                if let Some(e) = end { Self::lower_expr(e, count); }
            }
            Expr::Closure { body, .. } => Self::lower_expr(body, count),
            Expr::Call { args, .. } => {
                for a in args { Self::lower_expr(a, count); }
            }
            Expr::MethodCall { receiver, args, .. } => {
                Self::lower_expr(receiver, count);
                for a in args { Self::lower_expr(a, count); }
            }
            Expr::Field { base, .. } => Self::lower_expr(base, count),
            Expr::Index { base, index } => {
                Self::lower_expr(base, count);
                Self::lower_expr(index, count);
            }
            Expr::StructInit { fields, .. } => {
                for (_, e) in fields { Self::lower_expr(e, count); }
            }
            Expr::ArrayInit(items) | Expr::Tuple(items) => {
                for e in items { Self::lower_expr(e, count); }
            }
            Expr::ArrayRepeat { value, .. } => Self::lower_expr(value, count),
            Expr::If { condition, then_branch, else_branch } => {
                Self::lower_expr(condition, count);
                Self::lower_stmts(then_branch, count);
                if let Some(eb) = else_branch { Self::lower_stmts(eb, count); }
            }
            Expr::Match { scrutinee, arms } => {
                Self::lower_expr(scrutinee, count);
                for arm in arms {
                    if let Some(g) = &mut arm.guard { Self::lower_expr(g, count); }
                    Self::lower_stmts(&mut arm.body, count);
                }
            }
            Expr::Block(stmts) | Expr::UnsafeBlock(stmts) => Self::lower_stmts(stmts, count),
            Expr::Literal(_) | Expr::Var(_) | Expr::Path(_) | Expr::MacroCall { .. } => {}
        }
    }

    fn lower_stmts(stmts: &mut [Stmt], count: &mut usize) {
        for stmt in stmts {
            match stmt {
                Stmt::IfLet { pattern, expr, then_branch, else_branch } => {
                    Self::lower_expr(expr, count);
                    Self::lower_stmts(then_branch, count);
                    if let Some(eb) = else_branch {
                        Self::lower_stmts(eb, count);
                    }
                    let pat = pattern.clone();
                    let scrutinee = expr.clone();
                    let tb = then_branch.clone();
                    let eb = else_branch.clone().unwrap_or_default();
                    *stmt = Stmt::Match {
                        scrutinee,
                        arms: vec![
                            MatchArm { pattern: pat, guard: None, body: tb },
                            MatchArm { pattern: Pattern::Wildcard, guard: None, body: eb },
                        ],
                    };
                    *count += 1;
                }
                Stmt::WhileLet { pattern, expr, body } => {
                    Self::lower_expr(expr, count);
                    Self::lower_stmts(body, count);
                    let pat = pattern.clone();
                    let scrutinee = expr.clone();
                    let b = body.clone();
                    *stmt = Stmt::Loop {
                        body: vec![Stmt::Match {
                            scrutinee,
                            arms: vec![
                                MatchArm { pattern: pat, guard: None, body: b },
                                MatchArm {
                                    pattern: Pattern::Wildcard,
                                    guard: None,
                                    body: vec![Stmt::Break],
                                },
                            ],
                        }],
                    };
                    *count += 1;
                }
                Stmt::Let { value, .. } => Self::lower_expr(value, count),
                Stmt::Assign { target, value } | Stmt::CompoundAssign { target, value, .. } => {
                    Self::lower_expr(target, count);
                    Self::lower_expr(value, count);
                }
                Stmt::Return(Some(e)) | Stmt::Expr(e) | Stmt::TailExpr(e) => Self::lower_expr(e, count),
                Stmt::While { condition, body } => {
                    Self::lower_expr(condition, count);
                    Self::lower_stmts(body, count);
                }
                Stmt::For { iter, body, .. } => {
                    Self::lower_expr(iter, count);
                    Self::lower_stmts(body, count);
                }
                Stmt::Loop { body } => Self::lower_stmts(body, count),
                Stmt::If { condition, then_branch, else_branch } => {
                    Self::lower_expr(condition, count);
                    Self::lower_stmts(then_branch, count);
                    if let Some(eb) = else_branch { Self::lower_stmts(eb, count); }
                }
                Stmt::Match { scrutinee, arms } => {
                    Self::lower_expr(scrutinee, count);
                    for arm in arms {
                        if let Some(g) = &mut arm.guard { Self::lower_expr(g, count); }
                        Self::lower_stmts(&mut arm.body, count);
                    }
                }
                Stmt::Return(None) | Stmt::Break | Stmt::Continue | Stmt::Prove(_) => {}
            }
        }
    }
}

impl CompilerPass for IfLetLoweringPass {
    fn name(&self) -> &str {
        "if-let-lowering"
    }

    fn run(&self, module: &mut Module) -> BridgeResult<Vec<Diagnostic>> {
        let mut count = 0usize;
        for f in &mut module.functions {
            Self::lower_stmts(&mut f.body, &mut count);
            f.low_ir = Some(lower_to_low_ir(f));
        }
        for imp in &mut module.impls {
            for m in &mut imp.methods {
                Self::lower_stmts(&mut m.body, &mut count);
                m.low_ir = Some(lower_to_low_ir(m));
            }
        }
        let mut diags = Vec::new();
        if count > 0 {
            diags.push(Diagnostic {
                level: DiagnosticLevel::Info,
                feature: "if_let_lowering".to_string(),
                strategy: TranslationStrategy::SemanticLowering,
                message: format!(
                    "lowered {count} `if let`/`while let` statement(s) into canonical exhaustive `match`"
                ),
            });
        }
        Ok(diags)
    }
}

// ============================================================================
// 7. Generic Monomorphization Pass (`fn f<T>` + `f::<u64>(...)` -> `fn f_u64`)
// ============================================================================

pub struct MonomorphizationPass;

impl MonomorphizationPass {
    fn sanitize_type_suffix(ty: &Type) -> String {
        ty.format_rust_like()
            .chars()
            .map(|c| if c.is_ascii_alphanumeric() { c } else { '_' })
            .collect::<String>()
            .trim_matches('_')
            .to_string()
    }

    fn subst_type(ty: &Type, map: &HashMap<String, Type>) -> Type {
        match ty {
            Type::Named(n) | Type::Generic(n) => {
                if let Some(rep) = map.get(n) {
                    rep.clone()
                } else {
                    ty.clone()
                }
            }
            Type::Array { element, length } => Type::Array {
                element: Box::new(Self::subst_type(element, map)),
                length: *length,
            },
            Type::Slice { element } => Type::Slice {
                element: Box::new(Self::subst_type(element, map)),
            },
            Type::Tuple(elems) => Type::Tuple(elems.iter().map(|t| Self::subst_type(t, map)).collect()),
            Type::Reference { target, mutability } => Type::Reference {
                target: Box::new(Self::subst_type(target, map)),
                mutability: *mutability,
            },
            Type::Pointer { target, mutability } => Type::Pointer {
                target: Box::new(Self::subst_type(target, map)),
                mutability: *mutability,
            },
            _ => ty.clone(),
        }
    }

    fn subst_expr(expr: &mut Expr, map: &HashMap<String, Type>) {
        match expr {
            Expr::Cast { expr, ty } => {
                Self::subst_expr(expr, map);
                *ty = Self::subst_type(ty, map);
            }
            Expr::Binary { left, right, .. } => {
                Self::subst_expr(left, map);
                Self::subst_expr(right, map);
            }
            Expr::Unary { operand, .. } => Self::subst_expr(operand, map),
            Expr::Try(inner) => Self::subst_expr(inner, map),
            Expr::Range { start, end, .. } => {
                if let Some(s) = start { Self::subst_expr(s, map); }
                if let Some(e) = end { Self::subst_expr(e, map); }
            }
            Expr::Closure { params, body } => {
                for (_, ty) in params {
                    if let Some(t) = ty {
                        *t = Self::subst_type(t, map);
                    }
                }
                Self::subst_expr(body, map);
            }
            Expr::Call { type_args, args, .. } => {
                for t in type_args {
                    *t = Self::subst_type(t, map);
                }
                for a in args {
                    Self::subst_expr(a, map);
                }
            }
            Expr::MethodCall { receiver, args, .. } => {
                Self::subst_expr(receiver, map);
                for a in args { Self::subst_expr(a, map); }
            }
            Expr::Field { base, .. } => Self::subst_expr(base, map),
            Expr::Index { base, index } => {
                Self::subst_expr(base, map);
                Self::subst_expr(index, map);
            }
            Expr::StructInit { fields, .. } => {
                for (_, e) in fields { Self::subst_expr(e, map); }
            }
            Expr::ArrayInit(items) | Expr::Tuple(items) => {
                for e in items { Self::subst_expr(e, map); }
            }
            Expr::ArrayRepeat { value, .. } => Self::subst_expr(value, map),
            Expr::If { condition, then_branch, else_branch } => {
                Self::subst_expr(condition, map);
                Self::subst_stmts(then_branch, map);
                if let Some(eb) = else_branch { Self::subst_stmts(eb, map); }
            }
            Expr::Match { scrutinee, arms } => {
                Self::subst_expr(scrutinee, map);
                for arm in arms {
                    if let Some(g) = &mut arm.guard { Self::subst_expr(g, map); }
                    Self::subst_stmts(&mut arm.body, map);
                }
            }
            Expr::Block(stmts) | Expr::UnsafeBlock(stmts) => Self::subst_stmts(stmts, map),
            _ => {}
        }
    }

    fn subst_stmts(stmts: &mut [Stmt], map: &HashMap<String, Type>) {
        for stmt in stmts {
            match stmt {
                Stmt::Let { ty, value, .. } => {
                    if let Some(t) = ty {
                        *t = Self::subst_type(t, map);
                    }
                    Self::subst_expr(value, map);
                }
                Stmt::Assign { target, value } | Stmt::CompoundAssign { target, value, .. } => {
                    Self::subst_expr(target, map);
                    Self::subst_expr(value, map);
                }
                Stmt::Return(Some(e)) | Stmt::Expr(e) | Stmt::TailExpr(e) => Self::subst_expr(e, map),
                Stmt::While { condition, body } => {
                    Self::subst_expr(condition, map);
                    Self::subst_stmts(body, map);
                }
                Stmt::WhileLet { expr, body, .. } => {
                    Self::subst_expr(expr, map);
                    Self::subst_stmts(body, map);
                }
                Stmt::For { iter, body, .. } => {
                    Self::subst_expr(iter, map);
                    Self::subst_stmts(body, map);
                }
                Stmt::Loop { body } => Self::subst_stmts(body, map),
                Stmt::If { condition, then_branch, else_branch } => {
                    Self::subst_expr(condition, map);
                    Self::subst_stmts(then_branch, map);
                    if let Some(eb) = else_branch { Self::subst_stmts(eb, map); }
                }
                Stmt::IfLet { expr, then_branch, else_branch, .. } => {
                    Self::subst_expr(expr, map);
                    Self::subst_stmts(then_branch, map);
                    if let Some(eb) = else_branch { Self::subst_stmts(eb, map); }
                }
                Stmt::Match { scrutinee, arms } => {
                    Self::subst_expr(scrutinee, map);
                    for arm in arms {
                        if let Some(g) = &mut arm.guard { Self::subst_expr(g, map); }
                        Self::subst_stmts(&mut arm.body, map);
                    }
                }
                _ => {}
            }
        }
    }

    fn rewrite_calls_in_expr(
        expr: &mut Expr,
        generic_fns: &HashMap<String, Function>,
        specialized: &mut HashMap<String, Function>,
        next_fn_id: &mut u32,
    ) {
        match expr {
            Expr::Call { callee, type_args, args } => {
                for a in args.iter_mut() {
                    Self::rewrite_calls_in_expr(a, generic_fns, specialized, next_fn_id);
                }
                if !type_args.is_empty() {
                    if let Some(template) = generic_fns.get(callee.as_str()) {
                        if template.generics.len() == type_args.len() {
                            let suffixes: Vec<String> =
                                type_args.iter().map(Self::sanitize_type_suffix).collect();
                            let mangled = format!("{}_{}", template.name, suffixes.join("_"));
                            if !specialized.contains_key(&mangled) {
                                let mut map = HashMap::new();
                                for (gp, concrete) in template.generics.iter().zip(type_args.iter()) {
                                    map.insert(gp.name.clone(), concrete.clone());
                                }
                                let mut inst = template.clone();
                                inst.id = FunctionId(*next_fn_id);
                                *next_fn_id += 1;
                                inst.name = mangled.clone();
                                inst.generics.clear();
                                for p in &mut inst.parameters {
                                    p.ty = Self::subst_type(&p.ty, &map);
                                }
                                inst.return_type = Self::subst_type(&inst.return_type, &map);
                                Self::subst_stmts(&mut inst.body, &map);
                                inst.low_ir = Some(lower_to_low_ir(&inst));
                                specialized.insert(mangled.clone(), inst);
                            }
                            *callee = mangled;
                            type_args.clear();
                        }
                    }
                }
            }
            Expr::Binary { left, right, .. } => {
                Self::rewrite_calls_in_expr(left, generic_fns, specialized, next_fn_id);
                Self::rewrite_calls_in_expr(right, generic_fns, specialized, next_fn_id);
            }
            Expr::Unary { operand, .. } => {
                Self::rewrite_calls_in_expr(operand, generic_fns, specialized, next_fn_id);
            }
            Expr::Cast { expr, .. } | Expr::Try(expr) => {
                Self::rewrite_calls_in_expr(expr, generic_fns, specialized, next_fn_id);
            }
            Expr::Closure { body, .. } => {
                Self::rewrite_calls_in_expr(body, generic_fns, specialized, next_fn_id);
            }
            Expr::MethodCall { receiver, args, .. } => {
                Self::rewrite_calls_in_expr(receiver, generic_fns, specialized, next_fn_id);
                for a in args {
                    Self::rewrite_calls_in_expr(a, generic_fns, specialized, next_fn_id);
                }
            }
            Expr::If { condition, then_branch, else_branch } => {
                Self::rewrite_calls_in_expr(condition, generic_fns, specialized, next_fn_id);
                Self::rewrite_calls_in_stmts(then_branch, generic_fns, specialized, next_fn_id);
                if let Some(eb) = else_branch {
                    Self::rewrite_calls_in_stmts(eb, generic_fns, specialized, next_fn_id);
                }
            }
            Expr::Match { scrutinee, arms } => {
                Self::rewrite_calls_in_expr(scrutinee, generic_fns, specialized, next_fn_id);
                for arm in arms {
                    Self::rewrite_calls_in_stmts(&mut arm.body, generic_fns, specialized, next_fn_id);
                }
            }
            Expr::Block(stmts) | Expr::UnsafeBlock(stmts) => {
                Self::rewrite_calls_in_stmts(stmts, generic_fns, specialized, next_fn_id);
            }
            _ => {}
        }
    }

    fn rewrite_calls_in_stmts(
        stmts: &mut [Stmt],
        generic_fns: &HashMap<String, Function>,
        specialized: &mut HashMap<String, Function>,
        next_fn_id: &mut u32,
    ) {
        for stmt in stmts {
            match stmt {
                Stmt::Let { value, .. } => {
                    Self::rewrite_calls_in_expr(value, generic_fns, specialized, next_fn_id);
                }
                Stmt::Assign { target, value } | Stmt::CompoundAssign { target, value, .. } => {
                    Self::rewrite_calls_in_expr(target, generic_fns, specialized, next_fn_id);
                    Self::rewrite_calls_in_expr(value, generic_fns, specialized, next_fn_id);
                }
                Stmt::Return(Some(e)) | Stmt::Expr(e) | Stmt::TailExpr(e) => {
                    Self::rewrite_calls_in_expr(e, generic_fns, specialized, next_fn_id);
                }
                Stmt::While { condition, body } => {
                    Self::rewrite_calls_in_expr(condition, generic_fns, specialized, next_fn_id);
                    Self::rewrite_calls_in_stmts(body, generic_fns, specialized, next_fn_id);
                }
                Stmt::WhileLet { expr, body, .. } => {
                    Self::rewrite_calls_in_expr(expr, generic_fns, specialized, next_fn_id);
                    Self::rewrite_calls_in_stmts(body, generic_fns, specialized, next_fn_id);
                }
                Stmt::For { iter, body, .. } => {
                    Self::rewrite_calls_in_expr(iter, generic_fns, specialized, next_fn_id);
                    Self::rewrite_calls_in_stmts(body, generic_fns, specialized, next_fn_id);
                }
                Stmt::Loop { body } => {
                    Self::rewrite_calls_in_stmts(body, generic_fns, specialized, next_fn_id);
                }
                Stmt::If { condition, then_branch, else_branch } => {
                    Self::rewrite_calls_in_expr(condition, generic_fns, specialized, next_fn_id);
                    Self::rewrite_calls_in_stmts(then_branch, generic_fns, specialized, next_fn_id);
                    if let Some(eb) = else_branch {
                        Self::rewrite_calls_in_stmts(eb, generic_fns, specialized, next_fn_id);
                    }
                }
                Stmt::IfLet { expr, then_branch, else_branch, .. } => {
                    Self::rewrite_calls_in_expr(expr, generic_fns, specialized, next_fn_id);
                    Self::rewrite_calls_in_stmts(then_branch, generic_fns, specialized, next_fn_id);
                    if let Some(eb) = else_branch {
                        Self::rewrite_calls_in_stmts(eb, generic_fns, specialized, next_fn_id);
                    }
                }
                Stmt::Match { scrutinee, arms } => {
                    Self::rewrite_calls_in_expr(scrutinee, generic_fns, specialized, next_fn_id);
                    for arm in arms {
                        Self::rewrite_calls_in_stmts(&mut arm.body, generic_fns, specialized, next_fn_id);
                    }
                }
                _ => {}
            }
        }
    }
}

impl CompilerPass for MonomorphizationPass {
    fn name(&self) -> &str {
        "monomorphization"
    }

    fn run(&self, module: &mut Module) -> BridgeResult<Vec<Diagnostic>> {
        let mut generic_fns = HashMap::new();
        for f in &module.functions {
            if !f.generics.is_empty() {
                generic_fns.insert(f.name.clone(), f.clone());
            }
        }
        if generic_fns.is_empty() {
            return Ok(Vec::new());
        }

        let mut specialized: HashMap<String, Function> = HashMap::new();
        let mut next_fn_id = 30_000u32;

        for f in &mut module.functions {
            if f.generics.is_empty() {
                Self::rewrite_calls_in_stmts(&mut f.body, &generic_fns, &mut specialized, &mut next_fn_id);
                f.low_ir = Some(lower_to_low_ir(f));
            }
        }
        for imp in &mut module.impls {
            for m in &mut imp.methods {
                Self::rewrite_calls_in_stmts(&mut m.body, &generic_fns, &mut specialized, &mut next_fn_id);
                m.low_ir = Some(lower_to_low_ir(m));
            }
        }

        let mut diags = Vec::new();
        let mut names: Vec<String> = specialized.keys().cloned().collect();
        names.sort();
        for name in &names {
            if let Some(inst) = specialized.remove(name) {
                module.functions.push(inst);
            }
        }
        if !names.is_empty() {
            diags.push(Diagnostic {
                level: DiagnosticLevel::Info,
                feature: "monomorphization".to_string(),
                strategy: TranslationStrategy::SemanticLowering,
                message: format!(
                    "monomorphized {} generic specialization(s): {}",
                    names.len(),
                    names.join(", ")
                ),
            });
        }
        Ok(diags)
    }
}

// ============================================================================
// 8. IncludeBytes / IncludeStr Materializer Pass
// ============================================================================

pub struct IncludeBytesMaterializerPass {
    pub base_dir: PathBuf,
}

impl IncludeBytesMaterializerPass {
    pub fn new(base_dir: impl Into<PathBuf>) -> Self {
        Self { base_dir: base_dir.into() }
    }

    fn materialize_expr(&self, expr: &mut Expr, diags: &mut Vec<Diagnostic>) -> BridgeResult<()> {
        match expr {
            Expr::MacroCall { name, raw_args } if name == "include_bytes" || name == "include_str" => {
                let rel = raw_args.trim().trim_matches('"').to_string();
                let target = self.base_dir.join(&rel);
                if name == "include_bytes" {
                    let bytes = fs::read(&target).map_err(|e| {
                        BridgeError::new(format!("include_bytes! failed to read {}: {e}", target.display()))
                    })?;
                    let items: Vec<Expr> = bytes
                        .iter()
                        .map(|&b| Expr::Literal(Literal::Unsigned(b as u128)))
                        .collect();
                    let len = items.len();
                    *expr = Expr::ArrayInit(items);
                    diags.push(Diagnostic {
                        level: DiagnosticLevel::Info,
                        feature: "include_bytes".to_string(),
                        strategy: TranslationStrategy::SemanticLowering,
                        message: format!("materialized include_bytes!({rel:?}) into {len}-byte const array"),
                    });
                } else {
                    let text = fs::read_to_string(&target).map_err(|e| {
                        BridgeError::new(format!("include_str! failed to read {}: {e}", target.display()))
                    })?;
                    *expr = Expr::Literal(Literal::Str(text));
                    diags.push(Diagnostic {
                        level: DiagnosticLevel::Info,
                        feature: "include_bytes".to_string(),
                        strategy: TranslationStrategy::SemanticLowering,
                        message: format!("materialized include_str!({rel:?}) into string literal"),
                    });
                }
            }
            Expr::Binary { left, right, .. } => {
                self.materialize_expr(left, diags)?;
                self.materialize_expr(right, diags)?;
            }
            Expr::Unary { operand, .. } => self.materialize_expr(operand, diags)?,
            Expr::Cast { expr, .. } => self.materialize_expr(expr, diags)?,
            Expr::Call { args, .. } => {
                for a in args { self.materialize_expr(a, diags)?; }
            }
            Expr::ArrayInit(items) | Expr::Tuple(items) => {
                for e in items { self.materialize_expr(e, diags)?; }
            }
            _ => {}
        }
        Ok(())
    }
}

impl CompilerPass for IncludeBytesMaterializerPass {
    fn name(&self) -> &str {
        "include-bytes-materializer"
    }

    fn run(&self, module: &mut Module) -> BridgeResult<Vec<Diagnostic>> {
        let mut diags = Vec::new();
        for c in &mut module.consts {
            self.materialize_expr(&mut c.value, &mut diags)?;
        }
        for st in &mut module.statics {
            self.materialize_expr(&mut st.value, &mut diags)?;
        }
        Ok(diags)
    }
}

// ============================================================================
// 9. Constant Folding Pass (Compile-Time Evaluation)
// ============================================================================

pub struct ConstantFoldingPass;

impl ConstantFoldingPass {
    fn fold_expr(expr: &mut Expr, folded: &mut usize) {
        match expr {
            Expr::Binary { op, left, right, .. } => {
                Self::fold_expr(left, folded);
                Self::fold_expr(right, folded);
                if let (
                    Expr::Literal(Literal::Unsigned(a)),
                    Expr::Literal(Literal::Unsigned(b)),
                ) = (left.as_ref(), right.as_ref())
                {
                    let res = match op {
                        BinaryOperator::Add => a.checked_add(*b),
                        BinaryOperator::Subtract => a.checked_sub(*b),
                        BinaryOperator::Multiply => a.checked_mul(*b),
                        BinaryOperator::Divide if *b != 0 => a.checked_div(*b),
                        BinaryOperator::Remainder if *b != 0 => a.checked_rem(*b),
                        BinaryOperator::BitAnd => Some(a & b),
                        BinaryOperator::BitOr => Some(a | b),
                        BinaryOperator::BitXor => Some(a ^ b),
                        BinaryOperator::ShiftLeft if *b < 64 => Some(a << b),
                        BinaryOperator::ShiftRight if *b < 64 => Some(a >> b),
                        _ => None,
                    };
                    if let Some(val) = res {
                        *expr = Expr::Literal(Literal::Unsigned(val));
                        *folded += 1;
                    }
                }
            }
            Expr::Unary { operand, .. } => Self::fold_expr(operand, folded),
            Expr::Cast { expr, .. } | Expr::Try(expr) => Self::fold_expr(expr, folded),
            Expr::Call { args, .. } => {
                for a in args { Self::fold_expr(a, folded); }
            }
            Expr::MethodCall { receiver, args, .. } => {
                Self::fold_expr(receiver, folded);
                for a in args { Self::fold_expr(a, folded); }
            }
            Expr::If { condition, then_branch, else_branch } => {
                Self::fold_expr(condition, folded);
                Self::fold_stmts(then_branch, folded);
                if let Some(eb) = else_branch { Self::fold_stmts(eb, folded); }
            }
            Expr::Match { scrutinee, arms } => {
                Self::fold_expr(scrutinee, folded);
                for arm in arms { Self::fold_stmts(&mut arm.body, folded); }
            }
            Expr::Block(stmts) | Expr::UnsafeBlock(stmts) => Self::fold_stmts(stmts, folded),
            _ => {}
        }
    }

    fn fold_stmts(stmts: &mut [Stmt], folded: &mut usize) {
        for stmt in stmts {
            match stmt {
                Stmt::Let { value, .. } => Self::fold_expr(value, folded),
                Stmt::Assign { target, value } | Stmt::CompoundAssign { target, value, .. } => {
                    Self::fold_expr(target, folded);
                    Self::fold_expr(value, folded);
                }
                Stmt::Return(Some(e)) | Stmt::Expr(e) | Stmt::TailExpr(e) => Self::fold_expr(e, folded),
                Stmt::While { condition, body } => {
                    Self::fold_expr(condition, folded);
                    Self::fold_stmts(body, folded);
                }
                Stmt::WhileLet { expr, body, .. } => {
                    Self::fold_expr(expr, folded);
                    Self::fold_stmts(body, folded);
                }
                Stmt::For { iter, body, .. } => {
                    Self::fold_expr(iter, folded);
                    Self::fold_stmts(body, folded);
                }
                Stmt::Loop { body } => Self::fold_stmts(body, folded),
                Stmt::If { condition, then_branch, else_branch } => {
                    Self::fold_expr(condition, folded);
                    Self::fold_stmts(then_branch, folded);
                    if let Some(eb) = else_branch { Self::fold_stmts(eb, folded); }
                }
                Stmt::IfLet { expr, then_branch, else_branch, .. } => {
                    Self::fold_expr(expr, folded);
                    Self::fold_stmts(then_branch, folded);
                    if let Some(eb) = else_branch { Self::fold_stmts(eb, folded); }
                }
                Stmt::Match { scrutinee, arms } => {
                    Self::fold_expr(scrutinee, folded);
                    for arm in arms { Self::fold_stmts(&mut arm.body, folded); }
                }
                _ => {}
            }
        }
    }
}

impl CompilerPass for ConstantFoldingPass {
    fn name(&self) -> &str {
        "constant-folding"
    }

    fn run(&self, module: &mut Module) -> BridgeResult<Vec<Diagnostic>> {
        let mut folded = 0usize;
        for c in &mut module.consts {
            Self::fold_expr(&mut c.value, &mut folded);
        }
        for st in &mut module.statics {
            Self::fold_expr(&mut st.value, &mut folded);
        }
        for f in &mut module.functions {
            Self::fold_stmts(&mut f.body, &mut folded);
            f.low_ir = Some(lower_to_low_ir(f));
        }
        for imp in &mut module.impls {
            for m in &mut imp.methods {
                Self::fold_stmts(&mut m.body, &mut folded);
                m.low_ir = Some(lower_to_low_ir(m));
            }
        }
        let mut diags = Vec::new();
        if folded > 0 {
            diags.push(Diagnostic {
                level: DiagnosticLevel::Info,
                feature: "const_eval".to_string(),
                strategy: TranslationStrategy::Native,
                message: format!("folded {folded} compile-time constant expression(s) in RBIR"),
            });
        }
        Ok(diags)
    }
}

// ============================================================================
// 10. Automatic AnTT Contract Synthesis Pass (`requires` + `#[total]`)
// ============================================================================

pub struct ContractSynthesisPass;

impl ContractSynthesisPass {
    fn scan_expr(
        expr: &Expr,
        param_names: &HashSet<String>,
        array_lens: &HashMap<String, usize>,
        nonzero_params: &mut Vec<String>,
        shift_params: &mut Vec<String>,
        index_bounds: &mut Vec<(String, usize)>,
        has_loop: &mut bool,
    ) {
        match expr {
            Expr::Binary { op, left, right, .. } => {
                if matches!(op, BinaryOperator::Divide | BinaryOperator::Remainder) {
                    if let Expr::Var(ref name) = **right {
                        if param_names.contains(name) && !nonzero_params.contains(name) {
                            nonzero_params.push(name.clone());
                        }
                    }
                }
                if matches!(op, BinaryOperator::ShiftLeft | BinaryOperator::ShiftRight) {
                    if let Expr::Var(ref name) = **right {
                        if param_names.contains(name) && !shift_params.contains(name) {
                            shift_params.push(name.clone());
                        }
                    }
                }
                Self::scan_expr(left, param_names, array_lens, nonzero_params, shift_params, index_bounds, has_loop);
                Self::scan_expr(right, param_names, array_lens, nonzero_params, shift_params, index_bounds, has_loop);
            }
            Expr::Index { base, index } => {
                if let (Expr::Var(arr_name), Expr::Var(idx_name)) = (base.as_ref(), index.as_ref()) {
                    if param_names.contains(idx_name) {
                        if let Some(&len) = array_lens.get(arr_name) {
                            let pair = (idx_name.clone(), len);
                            if !index_bounds.contains(&pair) {
                                index_bounds.push(pair);
                            }
                        }
                    }
                }
                Self::scan_expr(base, param_names, array_lens, nonzero_params, shift_params, index_bounds, has_loop);
                Self::scan_expr(index, param_names, array_lens, nonzero_params, shift_params, index_bounds, has_loop);
            }
            Expr::Unary { operand, .. } => Self::scan_expr(operand, param_names, array_lens, nonzero_params, shift_params, index_bounds, has_loop),
            Expr::Cast { expr, .. } | Expr::Try(expr) => Self::scan_expr(expr, param_names, array_lens, nonzero_params, shift_params, index_bounds, has_loop),
            Expr::Call { args, .. } => {
                for a in args { Self::scan_expr(a, param_names, array_lens, nonzero_params, shift_params, index_bounds, has_loop); }
            }
            Expr::MethodCall { receiver, args, .. } => {
                Self::scan_expr(receiver, param_names, array_lens, nonzero_params, shift_params, index_bounds, has_loop);
                for a in args { Self::scan_expr(a, param_names, array_lens, nonzero_params, shift_params, index_bounds, has_loop); }
            }
            Expr::If { condition, then_branch, else_branch } => {
                Self::scan_expr(condition, param_names, array_lens, nonzero_params, shift_params, index_bounds, has_loop);
                Self::scan_stmts(then_branch, param_names, array_lens, nonzero_params, shift_params, index_bounds, has_loop);
                if let Some(eb) = else_branch {
                    Self::scan_stmts(eb, param_names, array_lens, nonzero_params, shift_params, index_bounds, has_loop);
                }
            }
            Expr::Match { scrutinee, arms } => {
                Self::scan_expr(scrutinee, param_names, array_lens, nonzero_params, shift_params, index_bounds, has_loop);
                for arm in arms {
                    Self::scan_stmts(&arm.body, param_names, array_lens, nonzero_params, shift_params, index_bounds, has_loop);
                }
            }
            Expr::Block(stmts) | Expr::UnsafeBlock(stmts) => Self::scan_stmts(stmts, param_names, array_lens, nonzero_params, shift_params, index_bounds, has_loop),
            _ => {}
        }
    }

    fn scan_stmts(
        stmts: &[Stmt],
        param_names: &HashSet<String>,
        array_lens: &HashMap<String, usize>,
        nonzero_params: &mut Vec<String>,
        shift_params: &mut Vec<String>,
        index_bounds: &mut Vec<(String, usize)>,
        has_loop: &mut bool,
    ) {
        for s in stmts {
            match s {
                Stmt::While { condition, body } => {
                    *has_loop = true;
                    Self::scan_expr(condition, param_names, array_lens, nonzero_params, shift_params, index_bounds, has_loop);
                    Self::scan_stmts(body, param_names, array_lens, nonzero_params, shift_params, index_bounds, has_loop);
                }
                Stmt::WhileLet { expr, body, .. } => {
                    *has_loop = true;
                    Self::scan_expr(expr, param_names, array_lens, nonzero_params, shift_params, index_bounds, has_loop);
                    Self::scan_stmts(body, param_names, array_lens, nonzero_params, shift_params, index_bounds, has_loop);
                }
                Stmt::Loop { body } => {
                    *has_loop = true;
                    Self::scan_stmts(body, param_names, array_lens, nonzero_params, shift_params, index_bounds, has_loop);
                }
                Stmt::For { iter, body, .. } => {
                    *has_loop = true;
                    Self::scan_expr(iter, param_names, array_lens, nonzero_params, shift_params, index_bounds, has_loop);
                    Self::scan_stmts(body, param_names, array_lens, nonzero_params, shift_params, index_bounds, has_loop);
                }
                Stmt::Let { value, .. } => Self::scan_expr(value, param_names, array_lens, nonzero_params, shift_params, index_bounds, has_loop),
                Stmt::Assign { target, value } | Stmt::CompoundAssign { target, value, .. } => {
                    Self::scan_expr(target, param_names, array_lens, nonzero_params, shift_params, index_bounds, has_loop);
                    Self::scan_expr(value, param_names, array_lens, nonzero_params, shift_params, index_bounds, has_loop);
                }
                Stmt::Return(Some(e)) | Stmt::Expr(e) | Stmt::TailExpr(e) => {
                    Self::scan_expr(e, param_names, array_lens, nonzero_params, shift_params, index_bounds, has_loop);
                }
                Stmt::If { condition, then_branch, else_branch } => {
                    Self::scan_expr(condition, param_names, array_lens, nonzero_params, shift_params, index_bounds, has_loop);
                    Self::scan_stmts(then_branch, param_names, array_lens, nonzero_params, shift_params, index_bounds, has_loop);
                    if let Some(eb) = else_branch {
                        Self::scan_stmts(eb, param_names, array_lens, nonzero_params, shift_params, index_bounds, has_loop);
                    }
                }
                Stmt::IfLet { expr, then_branch, else_branch, .. } => {
                    Self::scan_expr(expr, param_names, array_lens, nonzero_params, shift_params, index_bounds, has_loop);
                    Self::scan_stmts(then_branch, param_names, array_lens, nonzero_params, shift_params, index_bounds, has_loop);
                    if let Some(eb) = else_branch {
                        Self::scan_stmts(eb, param_names, array_lens, nonzero_params, shift_params, index_bounds, has_loop);
                    }
                }
                Stmt::Match { scrutinee, arms } => {
                    Self::scan_expr(scrutinee, param_names, array_lens, nonzero_params, shift_params, index_bounds, has_loop);
                    for arm in arms {
                        Self::scan_stmts(&arm.body, param_names, array_lens, nonzero_params, shift_params, index_bounds, has_loop);
                    }
                }
                _ => {}
            }
        }
    }

    fn synthesize_fn(func: &mut Function, synthesized: &mut usize) {
        let param_names: HashSet<String> = func.parameters.iter().map(|p| p.name.clone()).collect();
        let mut array_lens: HashMap<String, usize> = HashMap::new();
        for p in &func.parameters {
            match &p.ty {
                Type::Array { length, .. } => {
                    array_lens.insert(p.name.clone(), *length);
                }
                Type::Reference { target, .. } => {
                    if let Type::Array { length, .. } = target.as_ref() {
                        array_lens.insert(p.name.clone(), *length);
                    }
                }
                _ => {}
            }
        }
        for p in &func.parameters {
            if matches!(p.ty, Type::Pointer { .. }) {
                let clause = format!("{} ≢ null", p.name);
                if !func.contracts.requires.iter().any(|c| c.expression == clause) {
                    func.contracts.requires.push(ContractClause {
                        name: Some(format!("{}_nonnull", p.name)),
                        expression: clause,
                    });
                    *synthesized += 1;
                }
            }
        }
        let mut nonzero = Vec::new();
        let mut shift_params = Vec::new();
        let mut index_bounds = Vec::new();
        let mut has_loop = false;
        Self::scan_stmts(
            &func.body,
            &param_names,
            &array_lens,
            &mut nonzero,
            &mut shift_params,
            &mut index_bounds,
            &mut has_loop,
        );

        for s in shift_params {
            let clause = format!("{s} < 64");
            if !func.contracts.requires.iter().any(|c| c.expression == clause) {
                func.contracts.requires.push(ContractClause {
                    name: Some(format!("{s}_shift_bound")),
                    expression: clause,
                });
                *synthesized += 1;
            }
        }
        for (idx, len) in index_bounds {
            let clause = format!("{idx} < {len}");
            if !func.contracts.requires.iter().any(|c| c.expression == clause) {
                func.contracts.requires.push(ContractClause {
                    name: Some(format!("{idx}_in_bounds")),
                    expression: clause,
                });
                *synthesized += 1;
            }
        }
        for p in nonzero {
            let clause = format!("{p} ≢ 0");
            if !func.contracts.requires.iter().any(|c| c.expression == clause) {
                func.contracts.requires.push(ContractClause {
                    name: Some(format!("{p}_nonzero")),
                    expression: clause,
                });
                *synthesized += 1;
            }
        }
        if !has_loop && !func.is_unsafe && !func.contracts.unconfined && !func.contracts.is_total {
            func.contracts.is_total = true;
            *synthesized += 1;
        }
    }
}

impl CompilerPass for ContractSynthesisPass {
    fn name(&self) -> &str {
        "contract-synthesis"
    }

    fn run(&self, module: &mut Module) -> BridgeResult<Vec<Diagnostic>> {
        let mut synthesized = 0usize;
        for f in &mut module.functions {
            Self::synthesize_fn(f, &mut synthesized);
        }
        for imp in &mut module.impls {
            for m in &mut imp.methods {
                Self::synthesize_fn(m, &mut synthesized);
            }
        }
        let mut diags = Vec::new();
        if synthesized > 0 {
            diags.push(Diagnostic {
                level: DiagnosticLevel::Info,
                feature: "contracts_requires_ensures".to_string(),
                strategy: TranslationStrategy::Native,
                message: format!("synthesized {synthesized} Rattle contract obligation(s) / #[total] marker(s)"),
            });
        }
        Ok(diags)
    }
}

// ============================================================================
// 11. Overflow Policy Pass
// ============================================================================

pub struct OverflowPolicyPass {
    pub policy: OverflowBehavior,
}

impl OverflowPolicyPass {
    pub fn new(policy: OverflowBehavior) -> Self {
        Self { policy }
    }

    fn rewrite_expr(&self, expr: &mut Expr) {
        match expr {
            Expr::Binary { op, left, right, overflow } => {
                if op.is_overflow_sensitive() {
                    *overflow = self.policy;
                }
                self.rewrite_expr(left);
                self.rewrite_expr(right);
            }
            Expr::Unary { operand, .. } => self.rewrite_expr(operand),
            Expr::Cast { expr, .. } | Expr::Try(expr) => self.rewrite_expr(expr),
            Expr::Range { start, end, .. } => {
                if let Some(s) = start { self.rewrite_expr(s); }
                if let Some(e) = end { self.rewrite_expr(e); }
            }
            Expr::Closure { body, .. } => self.rewrite_expr(body),
            Expr::Call { args, .. } => {
                for a in args { self.rewrite_expr(a); }
            }
            Expr::MethodCall { receiver, args, .. } => {
                self.rewrite_expr(receiver);
                for a in args { self.rewrite_expr(a); }
            }
            Expr::Field { base, .. } => self.rewrite_expr(base),
            Expr::Index { base, index } => {
                self.rewrite_expr(base);
                self.rewrite_expr(index);
            }
            Expr::StructInit { fields, .. } => {
                for (_, e) in fields { self.rewrite_expr(e); }
            }
            Expr::ArrayInit(items) | Expr::Tuple(items) => {
                for e in items { self.rewrite_expr(e); }
            }
            Expr::ArrayRepeat { value, .. } => self.rewrite_expr(value),
            Expr::If { condition, then_branch, else_branch } => {
                self.rewrite_expr(condition);
                self.rewrite_stmts(then_branch);
                if let Some(eb) = else_branch { self.rewrite_stmts(eb); }
            }
            Expr::Match { scrutinee, arms } => {
                self.rewrite_expr(scrutinee);
                for arm in arms {
                    if let Some(g) = &mut arm.guard { self.rewrite_expr(g); }
                    self.rewrite_stmts(&mut arm.body);
                }
            }
            Expr::Block(stmts) | Expr::UnsafeBlock(stmts) => self.rewrite_stmts(stmts),
            Expr::Literal(_) | Expr::Var(_) | Expr::Path(_) | Expr::MacroCall { .. } => {}
        }
    }

    fn rewrite_stmts(&self, stmts: &mut [Stmt]) {
        for stmt in stmts {
            match stmt {
                Stmt::Let { value, .. } => self.rewrite_expr(value),
                Stmt::Assign { target, value } => {
                    self.rewrite_expr(target);
                    self.rewrite_expr(value);
                }
                Stmt::CompoundAssign { target, op, value, overflow } => {
                    if op.is_overflow_sensitive() {
                        *overflow = self.policy;
                    }
                    self.rewrite_expr(target);
                    self.rewrite_expr(value);
                }
                Stmt::Return(Some(e)) | Stmt::Expr(e) | Stmt::TailExpr(e) => self.rewrite_expr(e),
                Stmt::While { condition, body } => {
                    self.rewrite_expr(condition);
                    self.rewrite_stmts(body);
                }
                Stmt::WhileLet { expr, body, .. } => {
                    self.rewrite_expr(expr);
                    self.rewrite_stmts(body);
                }
                Stmt::For { iter, body, .. } => {
                    self.rewrite_expr(iter);
                    self.rewrite_stmts(body);
                }
                Stmt::Loop { body } => self.rewrite_stmts(body),
                Stmt::If { condition, then_branch, else_branch } => {
                    self.rewrite_expr(condition);
                    self.rewrite_stmts(then_branch);
                    if let Some(eb) = else_branch { self.rewrite_stmts(eb); }
                }
                Stmt::IfLet { expr, then_branch, else_branch, .. } => {
                    self.rewrite_expr(expr);
                    self.rewrite_stmts(then_branch);
                    if let Some(eb) = else_branch { self.rewrite_stmts(eb); }
                }
                Stmt::Match { scrutinee, arms } => {
                    self.rewrite_expr(scrutinee);
                    for arm in arms {
                        if let Some(g) = &mut arm.guard { self.rewrite_expr(g); }
                        self.rewrite_stmts(&mut arm.body);
                    }
                }
                Stmt::Return(None) | Stmt::Break | Stmt::Continue | Stmt::Prove(_) => {}
            }
        }
    }
}

impl CompilerPass for OverflowPolicyPass {
    fn name(&self) -> &str {
        "overflow-policy"
    }

    fn run(&self, module: &mut Module) -> BridgeResult<Vec<Diagnostic>> {
        for func in &mut module.functions {
            self.rewrite_stmts(&mut func.body);
            func.low_ir = Some(lower_to_low_ir(func));
        }
        for imp in &mut module.impls {
            for m in &mut imp.methods {
                self.rewrite_stmts(&mut m.body);
                m.low_ir = Some(lower_to_low_ir(m));
            }
        }
        Ok(Vec::new())
    }
}

// ============================================================================
// 12. Ownership Lowering Pass
// ============================================================================

pub struct OwnershipLoweringPass;

impl OwnershipLoweringPass {
    fn lower_fn(func: &mut Function, copy_types: &HashSet<String>) {
        let mut low = lower_to_low_ir(func);
        let droppable_params: Vec<_> = func
            .parameters
            .iter()
            .filter(|p| {
                if p.ty.is_copy_primitive() {
                    return false;
                }
                if let Type::Named(ref n) = p.ty {
                    if copy_types.contains(n) {
                        return false;
                    }
                }
                true
            })
            .map(|p| p.id)
            .collect();

        if !droppable_params.is_empty() {
            for bb in &mut low.blocks {
                if matches!(bb.terminator, Terminator::Return(_)) {
                    for &vid in droppable_params.iter().rev() {
                        bb.instructions.push(Instruction::Ownership(OwnershipOp::Drop {
                            value: vid,
                        }));
                    }
                }
            }
        }
        func.low_ir = Some(low);
    }
}

impl CompilerPass for OwnershipLoweringPass {
    fn name(&self) -> &str {
        "ownership-lowering"
    }

    fn run(&self, module: &mut Module) -> BridgeResult<Vec<Diagnostic>> {
        let mut copy_types: HashSet<String> = HashSet::new();
        for s in &module.structs {
            if s.derives.iter().any(|d| d == "Copy") {
                copy_types.insert(s.name.clone());
            }
        }
        for e in &module.enums {
            if e.derives.iter().any(|d| d == "Copy") {
                copy_types.insert(e.name.clone());
            }
        }

        for func in &mut module.functions {
            Self::lower_fn(func, &copy_types);
        }
        for imp in &mut module.impls {
            for m in &mut imp.methods {
                Self::lower_fn(m, &copy_types);
            }
        }
        Ok(Vec::new())
    }
}

// ============================================================================
// 13. Reachability & Dead Code Elimination Pass
// ============================================================================

pub struct DeadCodeEliminationPass;

fn collect_calls_in_expr(expr: &Expr, out: &mut HashSet<String>) {
    match expr {
        Expr::Call { callee, args, .. } => {
            out.insert(callee.clone());
            for a in args { collect_calls_in_expr(a, out); }
        }
        Expr::MethodCall { receiver, args, .. } => {
            collect_calls_in_expr(receiver, out);
            for a in args { collect_calls_in_expr(a, out); }
        }
        Expr::Binary { left, right, .. } => {
            collect_calls_in_expr(left, out);
            collect_calls_in_expr(right, out);
        }
        Expr::Unary { operand, .. } => collect_calls_in_expr(operand, out),
        Expr::Cast { expr, .. } | Expr::Try(expr) => collect_calls_in_expr(expr, out),
        Expr::Range { start, end, .. } => {
            if let Some(s) = start { collect_calls_in_expr(s, out); }
            if let Some(e) = end { collect_calls_in_expr(e, out); }
        }
        Expr::Closure { body, .. } => collect_calls_in_expr(body, out),
        Expr::Field { base, .. } => collect_calls_in_expr(base, out),
        Expr::Index { base, index } => {
            collect_calls_in_expr(base, out);
            collect_calls_in_expr(index, out);
        }
        Expr::StructInit { fields, .. } => {
            for (_, e) in fields { collect_calls_in_expr(e, out); }
        }
        Expr::ArrayInit(items) | Expr::Tuple(items) => {
            for e in items { collect_calls_in_expr(e, out); }
        }
        Expr::ArrayRepeat { value, .. } => collect_calls_in_expr(value, out),
        Expr::If { condition, then_branch, else_branch } => {
            collect_calls_in_expr(condition, out);
            collect_calls_in_stmts(then_branch, out);
            if let Some(eb) = else_branch { collect_calls_in_stmts(eb, out); }
        }
        Expr::Match { scrutinee, arms } => {
            collect_calls_in_expr(scrutinee, out);
            for arm in arms {
                if let Some(g) = &arm.guard { collect_calls_in_expr(g, out); }
                collect_calls_in_stmts(&arm.body, out);
            }
        }
        Expr::Block(stmts) | Expr::UnsafeBlock(stmts) => collect_calls_in_stmts(stmts, out),
        Expr::Literal(_) | Expr::Var(_) | Expr::Path(_) | Expr::MacroCall { .. } => {}
    }
}

fn collect_calls_in_stmts(stmts: &[Stmt], out: &mut HashSet<String>) {
    for stmt in stmts {
        match stmt {
            Stmt::Let { value, .. } => collect_calls_in_expr(value, out),
            Stmt::Assign { target, value } | Stmt::CompoundAssign { target, value, .. } => {
                collect_calls_in_expr(target, out);
                collect_calls_in_expr(value, out);
            }
            Stmt::Return(Some(e)) | Stmt::Expr(e) | Stmt::TailExpr(e) => {
                collect_calls_in_expr(e, out);
            }
            Stmt::While { condition, body } => {
                collect_calls_in_expr(condition, out);
                collect_calls_in_stmts(body, out);
            }
            Stmt::WhileLet { expr, body, .. } => {
                collect_calls_in_expr(expr, out);
                collect_calls_in_stmts(body, out);
            }
            Stmt::For { iter, body, .. } => {
                collect_calls_in_expr(iter, out);
                collect_calls_in_stmts(body, out);
            }
            Stmt::Loop { body } => collect_calls_in_stmts(body, out),
            Stmt::If { condition, then_branch, else_branch } => {
                collect_calls_in_expr(condition, out);
                collect_calls_in_stmts(then_branch, out);
                if let Some(eb) = else_branch { collect_calls_in_stmts(eb, out); }
            }
            Stmt::IfLet { expr, then_branch, else_branch, .. } => {
                collect_calls_in_expr(expr, out);
                collect_calls_in_stmts(then_branch, out);
                if let Some(eb) = else_branch { collect_calls_in_stmts(eb, out); }
            }
            Stmt::Match { scrutinee, arms } => {
                collect_calls_in_expr(scrutinee, out);
                for arm in arms {
                    if let Some(g) = &arm.guard { collect_calls_in_expr(g, out); }
                    collect_calls_in_stmts(&arm.body, out);
                }
            }
            Stmt::Return(None) | Stmt::Break | Stmt::Continue | Stmt::Prove(_) => {}
        }
    }
}

impl CompilerPass for DeadCodeEliminationPass {
    fn name(&self) -> &str {
        "dead-code-elimination"
    }

    fn run(&self, module: &mut Module) -> BridgeResult<Vec<Diagnostic>> {
        let mut call_graph: HashMap<String, HashSet<String>> = HashMap::new();
        let mut roots: Vec<String> = Vec::new();

        for func in &module.functions {
            let mut calls = HashSet::new();
            collect_calls_in_stmts(&func.body, &mut calls);
            call_graph.insert(func.name.clone(), calls);
            if func.visibility == Visibility::Public || func.name == "main" {
                roots.push(func.name.clone());
            }
        }
        for imp in &module.impls {
            for m in &imp.methods {
                let mut calls = HashSet::new();
                collect_calls_in_stmts(&m.body, &mut calls);
                for callee in calls {
                    roots.push(callee);
                }
            }
        }

        let mut reachable = HashSet::new();
        let mut stack = roots;
        while let Some(curr) = stack.pop() {
            if reachable.insert(curr.clone()) {
                if let Some(neighbors) = call_graph.get(&curr) {
                    for n in neighbors {
                        if !reachable.contains(n) {
                            stack.push(n.clone());
                        }
                    }
                }
            }
        }

        let before = module.functions.len();
        module.functions.retain(|f| reachable.contains(&f.name));
        let removed = before.saturating_sub(module.functions.len());

        let mut diags = Vec::new();
        if removed > 0 {
            diags.push(Diagnostic {
                level: DiagnosticLevel::Info,
                feature: "reachability".to_string(),
                strategy: TranslationStrategy::Native,
                message: format!("pruned {removed} unreachable private function(s)"),
            });
        }
        Ok(diags)
    }
}

// ============================================================================
// 14. Compatibility Auditor & Content-Addressed Translation Cache
// ============================================================================

pub fn audit_module(module: &Module, caps: &TargetCapabilities) -> CompatibilityReport {
    let impl_methods: usize = module.impls.iter().map(|i| i.methods.len()).sum();
    let mut report = CompatibilityReport {
        crate_name: module.name.clone(),
        total_functions: module.functions.len() + impl_methods,
        total_structs: module.structs.len() + module.unions.len(),
        total_enums: module.enums.len(),
        native_count: module.functions.len()
            + impl_methods
            + module.structs.len()
            + module.enums.len()
            + module.traits.len(),
        ..Default::default()
    };

    for usage in &module.feature_usages {
        let strat = caps.strategy_for(&usage.feature);
        let level = match strat {
            TranslationStrategy::Native => {
                report.native_count += 1;
                DiagnosticLevel::Info
            }
            TranslationStrategy::SemanticLowering | TranslationStrategy::Polyfill => {
                report.lowering_count += 1;
                DiagnosticLevel::Warning
            }
            TranslationStrategy::AotExpand => {
                report.aot_expand_count += 1;
                DiagnosticLevel::Warning
            }
            TranslationStrategy::Unsupported => {
                report.unsupported_count += 1;
                DiagnosticLevel::Error
            }
        };
        report.diagnostics.push(Diagnostic {
            level,
            feature: usage.feature.clone(),
            strategy: strat,
            message: format!("{} — {}", usage.location, usage.detail),
        });
    }
    report
}

pub struct ContentAddressedCache {
    root: PathBuf,
}

impl ContentAddressedCache {
    pub fn new(root: impl Into<PathBuf>) -> Self {
        Self { root: root.into() }
    }

    pub fn fingerprint(inputs: &[&str]) -> String {
        let mut hash: u64 = 0xcbf2_9ce4_8422_2325;
        for part in inputs {
            for &b in part.as_bytes() {
                hash ^= b as u64;
                hash = hash.wrapping_mul(0x0000_0100_0000_01b3);
            }
            hash ^= 0xff;
            hash = hash.wrapping_mul(0x0000_0100_0000_01b3);
        }
        format!("{hash:016x}")
    }

    pub fn lookup(&self, key: &str) -> Option<Vec<GeneratedFile>> {
        let entry_dir = self.root.join(key);
        let manifest = fs::read_to_string(entry_dir.join("manifest.txt")).ok()?;
        let mut files = Vec::new();
        for rel in manifest.lines() {
            if rel.trim().is_empty() {
                continue;
            }
            let content = fs::read_to_string(entry_dir.join("files").join(rel)).ok()?;
            files.push(GeneratedFile { path: rel.to_string(), content });
        }
        Some(files)
    }

    pub fn store(&self, key: &str, files: &[GeneratedFile]) -> BridgeResult<()> {
        let entry_dir = self.root.join(key);
        let files_dir = entry_dir.join("files");
        fs::create_dir_all(&files_dir)
            .map_err(|e| BridgeError::new(format!("cache mkdir failed: {e}")))?;
        let mut manifest = String::new();
        for f in files {
            let dst = files_dir.join(&f.path);
            if let Some(p) = dst.parent() {
                fs::create_dir_all(p)
                    .map_err(|e| BridgeError::new(format!("cache mkdir failed: {e}")))?;
            }
            fs::write(&dst, &f.content)
                .map_err(|e| BridgeError::new(format!("cache write failed: {e}")))?;
            manifest.push_str(&f.path);
            manifest.push('\n');
        }
        fs::write(entry_dir.join("manifest.txt"), manifest)
            .map_err(|e| BridgeError::new(format!("cache manifest write failed: {e}")))?;
        Ok(())
    }

    pub fn entry_count(&self) -> usize {
        if !Path::new(&self.root).exists() {
            return 0;
        }
        fs::read_dir(&self.root)
            .map(|rd| rd.filter_map(|e| e.ok()).filter(|e| e.path().is_dir()).count())
            .unwrap_or(0)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use rb_ir::{GenericParam, TypeId, UnionDef};

    #[test]
    fn lowers_union_into_safe_byte_array_with_readers_and_writers() {
        let mut module = Module { name: "regs".to_string(), ..Default::default() };
        module.unions.push(UnionDef {
            id: TypeId(0),
            visibility: Visibility::Public,
            name: "Reg64".to_string(),
            generics: vec![],
            repr: ReprKind::C,
            derives: vec![],
            fields: vec![
                FieldDef { visibility: Visibility::Public, name: "full".to_string(), ty: Type::u64() },
                FieldDef { visibility: Visibility::Public, name: "low32".to_string(), ty: Type::u32() },
            ],
        });
        let diags = UnionLoweringPass.run(&mut module).unwrap();
        assert_eq!(diags.len(), 1);
        assert!(module.unions.is_empty());
        assert_eq!(module.structs.len(), 1);
        assert_eq!(module.impls[0].methods.len(), 4);
    }

    #[test]
    fn folds_compile_time_constants_and_synthesizes_nonzero_divisor_contract() {
        let mut module = Module { name: "math".to_string(), ..Default::default() };
        module.consts.push(rb_ir::ConstDef {
            visibility: Visibility::Public,
            name: "PAGE_SIZE".to_string(),
            ty: Type::u64(),
            value: Expr::Binary {
                op: BinaryOperator::ShiftLeft,
                left: Box::new(Expr::Literal(Literal::Unsigned(1))),
                right: Box::new(Expr::Literal(Literal::Unsigned(12))),
                overflow: OverflowBehavior::Panic,
            },
        });
        module.functions.push(Function {
            id: FunctionId(0),
            visibility: Visibility::Public,
            name: "div_pages".to_string(),
            generics: vec![],
            receiver: ReceiverKind::None,
            is_unsafe: false,
            is_const: false,
            is_extern_c: false,
        is_no_mangle: false,
            parameters: vec![
                Parameter { id: ValueId(0), name: "n".to_string(), mutable: false, ty: Type::u64() },
                Parameter { id: ValueId(1), name: "d".to_string(), mutable: false, ty: Type::u64() },
            ],
            return_type: Type::u64(),
            contracts: FunctionContracts::default(),
            body: vec![Stmt::TailExpr(Expr::Binary {
                op: BinaryOperator::Divide,
                left: Box::new(Expr::Var("n".to_string())),
                right: Box::new(Expr::Var("d".to_string())),
                overflow: OverflowBehavior::ProofObligation,
            })],
            low_ir: None,
        });

        ConstantFoldingPass.run(&mut module).unwrap();
        assert_eq!(module.consts[0].value, Expr::Literal(Literal::Unsigned(4096)));

        ContractSynthesisPass.run(&mut module).unwrap();
        assert!(module.functions[0].contracts.is_total);
        assert_eq!(module.functions[0].contracts.requires[0].expression, "d ≢ 0");
    }

    #[test]
    fn monomorphizes_generic_turbofish_call_and_lowers_if_let() {
        let mut module = Module { name: "mono".to_string(), ..Default::default() };
        module.functions.push(Function {
            id: FunctionId(0),
            visibility: Visibility::Public,
            name: "id".to_string(),
            generics: vec![GenericParam { name: "T".to_string(), bounds: vec![] }],
            receiver: ReceiverKind::None,
            is_unsafe: false,
            is_const: false,
            is_extern_c: false,
        is_no_mangle: false,
            parameters: vec![Parameter {
                id: ValueId(0),
                name: "x".to_string(),
                mutable: false,
                ty: Type::Named("T".to_string()),
            }],
            return_type: Type::Named("T".to_string()),
            contracts: FunctionContracts::default(),
            body: vec![Stmt::TailExpr(Expr::Var("x".to_string()))],
            low_ir: None,
        });
        module.functions.push(Function {
            id: FunctionId(1),
            visibility: Visibility::Public,
            name: "caller".to_string(),
            generics: vec![],
            receiver: ReceiverKind::None,
            is_unsafe: false,
            is_const: false,
            is_extern_c: false,
        is_no_mangle: false,
            parameters: vec![Parameter {
                id: ValueId(0),
                name: "v".to_string(),
                mutable: false,
                ty: Type::u64(),
            }],
            return_type: Type::u64(),
            contracts: FunctionContracts::default(),
            body: vec![
                Stmt::IfLet {
                    pattern: Pattern::Ident { name: "y".to_string(), mutable: false },
                    expr: Expr::Var("v".to_string()),
                    then_branch: vec![Stmt::Return(Some(Expr::Call {
                        callee: "id".to_string(),
                        type_args: vec![Type::u64()],
                        args: vec![Expr::Var("y".to_string())],
                    }))],
                    else_branch: None,
                },
                Stmt::TailExpr(Expr::Literal(Literal::Unsigned(0))),
            ],
            low_ir: None,
        });

        IfLetLoweringPass.run(&mut module).unwrap();
        assert!(matches!(module.functions[1].body[0], Stmt::Match { .. }));

        let diags = MonomorphizationPass.run(&mut module).unwrap();
        assert_eq!(diags.len(), 1);
        assert!(module.functions.iter().any(|f| f.name == "id_u64" && f.return_type == Type::u64()));
    }

    #[test]
    fn resolves_chained_type_aliases_before_packed_struct_lowering() {
        use rb_ir::TypeAliasDef;
        let mut module = Module { name: "ziqa_aliases".to_string(), ..Default::default() };
        module.type_aliases.push(TypeAliasDef {
            visibility: Visibility::Public,
            name: "BlockNum".to_string(),
            generics: vec![],
            target: Type::u32(),
        });
        module.type_aliases.push(TypeAliasDef {
            visibility: Visibility::Public,
            name: "InodeBlock".to_string(),
            generics: vec![],
            target: Type::Named("BlockNum".to_string()),
        });
        module.structs.push(StructDef {
            id: TypeId(0),
            visibility: Visibility::Public,
            name: "PackedHeader".to_string(),
            generics: vec![],
            repr: ReprKind::Packed,
            derives: vec!["Copy".to_string()],
            is_tuple: false,
            fields: vec![
                FieldDef {
                    visibility: Visibility::Public,
                    name: "block".to_string(),
                    ty: Type::Named("InodeBlock".to_string()),
                },
                FieldDef {
                    visibility: Visibility::Public,
                    name: "flags".to_string(),
                    ty: Type::u16(),
                },
            ],
            ghost_fields: vec![],
        });
        module.functions.push(Function {
            id: FunctionId(0),
            visibility: Visibility::Public,
            name: "next_block".to_string(),
            generics: vec![],
            receiver: ReceiverKind::None,
            is_unsafe: false,
            is_const: false,
            is_extern_c: false,
        is_no_mangle: false,
            parameters: vec![Parameter {
                id: ValueId(0),
                name: "b".to_string(),
                mutable: false,
                ty: Type::Named("InodeBlock".to_string()),
            }],
            return_type: Type::Named("BlockNum".to_string()),
            contracts: FunctionContracts::default(),
            body: vec![Stmt::TailExpr(Expr::Var("b".to_string()))],
            low_ir: None,
        });

        let diags = TypeResolutionPass.run(&mut module).unwrap();
        assert_eq!(diags.len(), 1);
        assert_eq!(module.structs[0].fields[0].ty, Type::u32());
        assert_eq!(module.functions[0].parameters[0].ty, Type::u32());
        assert_eq!(module.functions[0].return_type, Type::u32());

        // Now PackedStructLoweringPass can compute exact 6-byte size (4 + 2)!
        PackedStructLoweringPass.run(&mut module).unwrap();
        assert_eq!(
            module.structs[0].fields[0].ty,
            Type::Array { element: Box::new(Type::u8()), length: 6 }
        );
    }

    fn packed_header_struct() -> StructDef {
        StructDef {
            id: TypeId(0),
            visibility: Visibility::Public,
            name: "IdtHeader".to_string(),
            generics: vec![],
            repr: ReprKind::Packed,
            derives: vec!["Copy".to_string(), "Clone".to_string()],
            is_tuple: false,
            fields: vec![
                FieldDef {
                    visibility: Visibility::Public,
                    name: "limit".to_string(),
                    ty: Type::u16(),
                },
                FieldDef {
                    visibility: Visibility::Public,
                    name: "base".to_string(),
                    ty: Type::u64(),
                },
            ],
            ghost_fields: vec![],
        }
    }

    fn test_function(
        name: &str,
        receiver: ReceiverKind,
        parameters: Vec<Parameter>,
        return_type: Type,
        body: Vec<Stmt>,
    ) -> Function {
        Function {
            id: FunctionId(0),
            visibility: Visibility::Public,
            name: name.to_string(),
            generics: vec![],
            receiver,
            is_unsafe: false,
            is_const: false,
            is_extern_c: false,
            is_no_mangle: false,
            parameters,
            return_type,
            contracts: FunctionContracts::default(),
            body,
            low_ir: None,
        }
    }

    fn header_parameter(name: &str, mutable: bool, ty: Type) -> Parameter {
        Parameter {
            id: ValueId(0),
            name: name.to_string(),
            mutable,
            ty,
        }
    }

    fn render_packed_test_expr(expr: &Expr) -> String {
        match expr {
            Expr::Literal(Literal::Unsigned(value)) => value.to_string(),
            Expr::Literal(Literal::Int(value)) => value.to_string(),
            Expr::Literal(Literal::Bool(value)) => value.to_string(),
            Expr::Literal(Literal::Unit) => "()".to_string(),
            Expr::Literal(Literal::Char(value)) => format!("'{value}'"),
            Expr::Literal(Literal::Str(value)) => format!("{value:?}"),
            Expr::Var(name) => name.clone(),
            Expr::Field { base, field } => {
                format!("{}.{}", render_packed_test_expr(base), field)
            }
            Expr::MethodCall {
                receiver,
                method,
                args,
            } => {
                let args: Vec<String> = args.iter().map(render_packed_test_expr).collect();
                format!(
                    "{}.{}({})",
                    render_packed_test_expr(receiver),
                    method,
                    args.join(", ")
                )
            }
            Expr::Call { callee, args, .. } => {
                let args: Vec<String> = args.iter().map(render_packed_test_expr).collect();
                format!("{callee}({})", args.join(", "))
            }
            Expr::Binary { op, left, right, .. } => format!(
                "({} {} {})",
                render_packed_test_expr(left),
                op.symbol(),
                render_packed_test_expr(right)
            ),
            Expr::StructInit { name, fields } => {
                let fields: Vec<String> = fields
                    .iter()
                    .map(|(field, value)| {
                        format!("{field}: {}", render_packed_test_expr(value))
                    })
                    .collect();
                format!("{name} {{ {} }}", fields.join(", "))
            }
            Expr::ArrayRepeat { value, count } => {
                format!("[{}; {count}]", render_packed_test_expr(value))
            }
            Expr::Block(stmts) => {
                let body: String = stmts.iter().map(render_packed_test_stmt).collect();
                format!("{{ {body}}}")
            }
            _ => "<expr>".to_string(),
        }
    }

    fn render_packed_test_stmt(stmt: &Stmt) -> String {
        match stmt {
            Stmt::Let {
                name,
                mutable,
                ty,
                value,
            } => format!(
                "let {}{}{} = {}; ",
                if *mutable { "mut " } else { "" },
                name,
                ty.as_ref()
                    .map(|ty| format!(": {}", ty.format_rust_like()))
                    .unwrap_or_default(),
                render_packed_test_expr(value)
            ),
            Stmt::Expr(expr) => format!("{}; ", render_packed_test_expr(expr)),
            Stmt::TailExpr(expr) => render_packed_test_expr(expr),
            Stmt::Return(Some(expr)) => format!("return {}; ", render_packed_test_expr(expr)),
            _ => "<stmt>; ".to_string(),
        }
    }

    #[test]
    fn rewrites_packed_field_reads_and_validates_low_ir() {
        let mut module = Module {
            name: "packed_read".to_string(),
            ..Default::default()
        };
        module.structs.push(packed_header_struct());
        module.functions.push(test_function(
            "read_limit",
            ReceiverKind::None,
            vec![header_parameter(
                "header",
                false,
                Type::Named("IdtHeader".to_string()),
            )],
            Type::u16(),
            vec![Stmt::TailExpr(Expr::Field {
                base: Box::new(Expr::Var("header".to_string())),
                field: "limit".to_string(),
            })],
        ));

        PackedStructLoweringPass.run(&mut module).unwrap();

        let rendered = render_packed_test_stmt(&module.functions[0].body[0]);
        assert_eq!(rendered, "header.read_limit()");
        assert!(!rendered.contains(".limit"));
        assert!(rb_ir::validate_module(&module).is_ok());
    }

    #[test]
    fn rewrites_packed_field_writes_and_validates_low_ir() {
        let mut module = Module {
            name: "packed_write".to_string(),
            ..Default::default()
        };
        module.structs.push(packed_header_struct());
        module.functions.push(test_function(
            "set_limit",
            ReceiverKind::None,
            vec![header_parameter(
                "header",
                true,
                Type::Named("IdtHeader".to_string()),
            )],
            Type::Unit,
            vec![Stmt::Assign {
                target: Expr::Field {
                    base: Box::new(Expr::Var("header".to_string())),
                    field: "limit".to_string(),
                },
                value: Expr::Literal(Literal::Unsigned(7)),
            }],
        ));

        PackedStructLoweringPass.run(&mut module).unwrap();

        let rendered = render_packed_test_stmt(&module.functions[0].body[0]);
        assert_eq!(rendered, "header.write_limit(7); ");
        assert!(!rendered.contains(".limit"));
        assert!(rb_ir::validate_module(&module).is_ok());
    }

    #[test]
    fn rewrites_packed_struct_literals_through_le_writers() {
        let mut module = Module {
            name: "packed_init".to_string(),
            ..Default::default()
        };
        module.structs.push(packed_header_struct());
        module.functions.push(test_function(
            "make_header",
            ReceiverKind::None,
            vec![],
            Type::Named("IdtHeader".to_string()),
            vec![Stmt::TailExpr(Expr::StructInit {
                name: "IdtHeader".to_string(),
                fields: vec![
                    ("limit".to_string(), Expr::Literal(Literal::Unsigned(0x20))),
                    (
                        "base".to_string(),
                        Expr::Literal(Literal::Unsigned(0x1122_3344_5566_7788)),
                    ),
                ],
            })],
        ));

        PackedStructLoweringPass.run(&mut module).unwrap();

        let rendered = render_packed_test_stmt(&module.functions[0].body[0]);
        assert!(rendered.contains("raw: [0; 10]"), "{rendered}");
        assert!(rendered.contains(".write_limit(32)"), "{rendered}");
        assert!(
            rendered.contains(".write_base(1234605616436508552)"),
            "{rendered}"
        );
        assert!(!rendered.contains(".limit"), "{rendered}");
        assert!(!rendered.contains(".base"), "{rendered}");
        assert!(rb_ir::validate_module(&module).is_ok());
    }

    #[test]
    fn rewrites_self_field_reads_and_writes_in_packed_impls() {
        let mut module = Module {
            name: "packed_impl".to_string(),
            ..Default::default()
        };
        module.structs.push(packed_header_struct());
        module.impls.push(ImplBlock {
            generics: vec![],
            trait_name: None,
            target_type: "IdtHeader".to_string(),
            ghost_defs: vec![],
            methods: vec![
                test_function(
                    "limit_plus_one",
                    ReceiverKind::Ref,
                    vec![],
                    Type::u16(),
                    vec![Stmt::TailExpr(Expr::Binary {
                        op: BinaryOperator::Add,
                        left: Box::new(Expr::Field {
                            base: Box::new(Expr::Var("self".to_string())),
                            field: "limit".to_string(),
                        }),
                        right: Box::new(Expr::Literal(Literal::Unsigned(1))),
                        overflow: OverflowBehavior::Wrapping,
                    })],
                ),
                test_function(
                    "set_limit",
                    ReceiverKind::RefMut,
                    vec![header_parameter("limit", false, Type::u16())],
                    Type::Unit,
                    vec![Stmt::Assign {
                        target: Expr::Field {
                            base: Box::new(Expr::Var("self".to_string())),
                            field: "limit".to_string(),
                        },
                        value: Expr::Var("limit".to_string()),
                    }],
                ),
            ],
        });

        PackedStructLoweringPass.run(&mut module).unwrap();

        let limit_plus_one = module.impls[0]
            .methods
            .iter()
            .find(|method| method.name == "limit_plus_one")
            .unwrap();
        let set_limit = module.impls[0]
            .methods
            .iter()
            .find(|method| method.name == "set_limit")
            .unwrap();
        let read_text = render_packed_test_stmt(&limit_plus_one.body[0]);
        let write_text = render_packed_test_stmt(&set_limit.body[0]);
        assert!(read_text.contains("self.read_limit()"), "{read_text}");
        assert_eq!(write_text, "self.write_limit(limit); ");
        assert!(!read_text.contains(".limit"));
        assert!(!write_text.contains(".limit"));
        assert!(rb_ir::validate_module(&module).is_ok());
    }

    #[test]
    fn rewrites_uses_of_locally_constructed_packed_binding() {
        let mut module = Module {
            name: "packed_local".to_string(),
            ..Default::default()
        };
        module.structs.push(packed_header_struct());
        module.functions.push(test_function(
            "local_header_base",
            ReceiverKind::None,
            vec![
                header_parameter("limit", false, Type::u16()),
                header_parameter("base", false, Type::u64()),
            ],
            Type::u64(),
            vec![
                Stmt::Let {
                    name: "header".to_string(),
                    mutable: true,
                    ty: None,
                    value: Expr::StructInit {
                        name: "IdtHeader".to_string(),
                        fields: vec![
                            ("limit".to_string(), Expr::Var("limit".to_string())),
                            ("base".to_string(), Expr::Var("base".to_string())),
                        ],
                    },
                },
                Stmt::Assign {
                    target: Expr::Field {
                        base: Box::new(Expr::Var("header".to_string())),
                        field: "limit".to_string(),
                    },
                    value: Expr::Literal(Literal::Unsigned(3)),
                },
                Stmt::TailExpr(Expr::Field {
                    base: Box::new(Expr::Var("header".to_string())),
                    field: "base".to_string(),
                }),
            ],
        ));

        PackedStructLoweringPass.run(&mut module).unwrap();

        let body: String = module.functions[0]
            .body
            .iter()
            .map(render_packed_test_stmt)
            .collect();
        assert!(body.contains("__rb_packed_init_0"), "{body}");
        assert!(body.contains(".write_limit(3)"), "{body}");
        assert!(body.contains("header.read_base()"), "{body}");
        assert!(!body.contains("header.limit"), "{body}");
        assert!(!body.contains("header.base"), "{body}");
        assert!(rb_ir::validate_module(&module).is_ok());
    }

    #[test]
    fn packed_use_rewrite_fails_closed_for_ambiguous_receiver_type() {
        let mut module = Module {
            name: "packed_ambiguous".to_string(),
            ..Default::default()
        };
        module.structs.push(packed_header_struct());
        module.functions.push(test_function(
            "peek_limit",
            ReceiverKind::None,
            vec![header_parameter(
                "thing",
                false,
                Type::Named("MysteryHeader".to_string()),
            )],
            Type::u16(),
            vec![Stmt::TailExpr(Expr::Field {
                base: Box::new(Expr::Var("thing".to_string())),
                field: "limit".to_string(),
            })],
        ));

        let error = PackedStructLoweringPass
            .run(&mut module)
            .expect_err("ambiguous packed access must fail closed");
        let message = error.to_string();
        assert!(message.contains("cannot resolve packed field `.limit`"), "{message}");
        assert!(message.contains("MysteryHeader"), "{message}");
        assert!(message.contains("function `peek_limit`"), "{message}");
        assert!(message.contains("--no-lower-packed"), "{message}");
    }
}
