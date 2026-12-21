//! Semantic Lowering, Normalization, Ownership, Tree-Shaking & Content-Addressed Cache (`rb-lowering`) v0.2.0
//!
//! Operates purely on unified RBIR (`rb_ir::Module`), independent of frontend syntax:
//! 1. `TypeNormalizationPass`: Rust <-> Rattle Drop linearity & enum repr normalization.
//! 2. `PackedStructLoweringPass`: Converts `#[repr(packed)]` structs into safe `[u8; N]`
//!    backing buffers + generated little-endian field readers/writers (zero UB!).
//! 3. `StaticMutLoweringPass`: Lowers `static mut` into `Atomic*` / `SyncCell` placeholders.
//! 4. `TryOperatorLoweringPass`: Lowers `expr?` into explicit `match` expressions.
//! 5. `IncludeBytesMaterializerPass`: Materializes `include_bytes!`/`include_str!` at compile time.
//! 6. `OverflowPolicyPass`, `OwnershipLoweringPass`, `DeadCodeEliminationPass`, `audit_module`.
//! 7. `ContentAddressedCache`: FNV-1a content-addressed disk cache for translated artifacts.

use rb_core::{
    BridgeError, BridgeResult, CompatibilityReport, CompilerPass, Diagnostic, DiagnosticLevel,
    GeneratedFile, TargetCapabilities, TranslationStrategy,
};
use rb_ir::{
    lower_to_low_ir, BinaryOperator, Expr, FieldDef, Function, FunctionContracts, FunctionId,
    ImplBlock, Instruction, Literal, MatchArm, Module, Mutability, OverflowBehavior, OwnershipOp,
    Parameter, Pattern, ReceiverKind, ReprKind, Stmt, Terminator, Type, ValueId, Visibility,
};
use std::collections::{HashMap, HashSet};
use std::fs;
use std::path::{Path, PathBuf};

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
// 2. Packed Struct Lowering Pass (`#[repr(packed)]` -> safe `[u8; N]` + accessors)
// ============================================================================

pub struct PackedStructLoweringPass;

impl CompilerPass for PackedStructLoweringPass {
    fn name(&self) -> &str {
        "packed-struct-lowering"
    }

    fn run(&self, module: &mut Module) -> BridgeResult<Vec<Diagnostic>> {
        let mut diags = Vec::new();
        let mut generated_impls = Vec::new();
        let mut next_fn_id = 10_000u32;

        for s in &mut module.structs {
            if s.repr != ReprKind::Packed {
                continue;
            }
            let mut offset = 0usize;
            let mut field_layouts = Vec::new();
            let mut all_known = true;
            for f in &s.fields {
                if let Some(sz) = f.ty.fixed_byte_size() {
                    field_layouts.push((f.name.clone(), f.ty.clone(), offset, sz));
                    offset += sz;
                } else {
                    all_known = false;
                    break;
                }
            }

            if all_known && offset > 0 {
                let total_bytes = offset;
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
                for (fname, fty, off, sz) in field_layouts {
                    // Generate `pub fn read_<field>(&self) -> <T>` for integer fields (1/2/4/8 bytes)
                    if matches!(fty, Type::Integer { signed: false, bits: 8 | 16 | 32 | 64 }) {
                        let mut acc_expr: Option<Expr> = None;
                        for byte_i in 0..sz {
                            let byte_val = Expr::Cast {
                                expr: Box::new(Expr::Index {
                                    base: Box::new(Expr::Field {
                                        base: Box::new(Expr::Var("self".to_string())),
                                        field: "raw".to_string(),
                                    }),
                                    index: Box::new(Expr::Literal(Literal::Unsigned((off + byte_i) as u128))),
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

                        if let Some(body_expr) = acc_expr {
                            let mut func = Function {
                                id: FunctionId(next_fn_id),
                                visibility: Visibility::Public,
                                name: format!("read_{fname}"),
                                generics: Vec::new(),
                                receiver: ReceiverKind::Ref,
                                is_unsafe: false,
                                is_const: false,
                                parameters: Vec::new(),
                                return_type: fty.clone(),
                                contracts: FunctionContracts::default(),
                                body: vec![Stmt::TailExpr(body_expr)],
                                low_ir: None,
                            };
                            next_fn_id += 1;
                            func.low_ir = Some(lower_to_low_ir(&func));
                            methods.push(func);
                        }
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

                diags.push(Diagnostic {
                    level: DiagnosticLevel::Info,
                    feature: "repr_packed".to_string(),
                    strategy: TranslationStrategy::SemanticLowering,
                    message: format!(
                        "lowered #[repr(packed)] struct `{}` into safe #[repr(C)] `raw: [u8; {total_bytes}]` with LE field readers",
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
                        "#[repr(packed)] struct `{}` has non-primitive fields; downgraded to #[repr(C)]",
                        s.name
                    ),
                });
            }
        }

        module.impls.extend(generated_impls);
        Ok(diags)
    }
}

// ============================================================================
// 3. Static Mut Lowering Pass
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
// 4. Try (`?`) Operator Lowering Pass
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
            Expr::Block(stmts) => Self::lower_stmts(stmts, count),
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
                Stmt::Return(Some(e)) | Stmt::Expr(e) | Stmt::TailExpr(e) => {
                    Self::lower_expr(e, count);
                }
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
// 5. IncludeBytes / IncludeStr Materializer Pass (Compile-Time File Inlining)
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
                let rel = raw_args.trim().trim_matches('"');
                let target = self.base_dir.join(rel);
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
// 6. Overflow Policy Pass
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
            Expr::Block(stmts) => self.rewrite_stmts(stmts),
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
// 7. Ownership Lowering Pass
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
// 8. Reachability & Dead Code Elimination Pass (Tree Shaking)
// ============================================================================

pub struct DeadCodeEliminationPass;

fn collect_calls_in_expr(expr: &Expr, out: &mut HashSet<String>) {
    match expr {
        Expr::Call { callee, args } => {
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
        Expr::Block(stmts) => collect_calls_in_stmts(stmts, out),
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
        // Methods in impl blocks can also call module-level private helpers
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
// 9. Compatibility Auditor & Content-Addressed Translation Cache
// ============================================================================

pub fn audit_module(module: &Module, caps: &TargetCapabilities) -> CompatibilityReport {
    let impl_methods: usize = module.impls.iter().map(|i| i.methods.len()).sum();
    let mut report = CompatibilityReport {
        crate_name: module.name.clone(),
        total_functions: module.functions.len() + impl_methods,
        total_structs: module.structs.len(),
        total_enums: module.enums.len(),
        native_count: module.functions.len() + impl_methods + module.structs.len() + module.enums.len() + module.traits.len(),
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

/// Deterministic zero-dependency FNV-1a 64-bit content-addressed translation cache.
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
        let manifest_path = entry_dir.join("manifest.txt");
        let manifest = fs::read_to_string(&manifest_path).ok()?;
        let mut files = Vec::new();
        for rel in manifest.lines() {
            if rel.trim().is_empty() {
                continue;
            }
            let content = fs::read_to_string(entry_dir.join("files").join(rel)).ok()?;
            files.push(GeneratedFile {
                path: rel.to_string(),
                content,
            });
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
    use rb_ir::{StructDef, TypeId};

    #[test]
    fn lowers_packed_struct_into_byte_array_with_le_readers() {
        let mut module = Module { name: "gdt".to_string(), ..Default::default() };
        module.structs.push(StructDef {
            id: TypeId(0),
            visibility: Visibility::Public,
            name: "GdtEntry".to_string(),
            generics: vec![],
            repr: ReprKind::Packed,
            derives: vec!["Copy".to_string(), "Clone".to_string()],
            fields: vec![
                FieldDef { visibility: Visibility::Public, name: "limit".to_string(), ty: Type::u16() },
                FieldDef { visibility: Visibility::Public, name: "base".to_string(), ty: Type::u64() },
            ],
            ghost_fields: vec![],
        });

        let pass = PackedStructLoweringPass;
        let diags = pass.run(&mut module).unwrap();
        assert_eq!(diags.len(), 1);
        assert_eq!(module.structs[0].repr, ReprKind::C);
        assert_eq!(module.structs[0].fields.len(), 1);
        assert_eq!(module.structs[0].fields[0].name, "raw");
        assert_eq!(module.impls.len(), 1);
        assert_eq!(module.impls[0].methods.len(), 2);
        assert_eq!(module.impls[0].methods[0].name, "read_limit");
        assert_eq!(module.impls[0].methods[1].name, "read_base");
    }

    #[test]
    fn lowers_try_operator_into_explicit_match() {
        let mut module = Module { name: "err".to_string(), ..Default::default() };
        module.functions.push(Function {
            id: FunctionId(0),
            visibility: Visibility::Public,
            name: "f".to_string(),
            generics: vec![],
            receiver: ReceiverKind::None,
            is_unsafe: false,
            is_const: false,
            parameters: vec![Parameter {
                id: ValueId(0),
                name: "x".to_string(),
                mutable: false,
                ty: Type::Named("Result<u64, u32>".to_string()),
            }],
            return_type: Type::Named("Result<u64, u32>".to_string()),
            contracts: FunctionContracts::default(),
            body: vec![
                Stmt::Let {
                    name: "v".to_string(),
                    mutable: false,
                    ty: None,
                    value: Expr::Try(Box::new(Expr::Var("x".to_string()))),
                },
                Stmt::TailExpr(Expr::Call {
                    callee: "Ok".to_string(),
                    args: vec![Expr::Var("v".to_string())],
                }),
            ],
            low_ir: None,
        });

        let diags = TryOperatorLoweringPass.run(&mut module).unwrap();
        assert_eq!(diags.len(), 1);
        assert!(matches!(
            module.functions[0].body[0],
            Stmt::Let { value: Expr::Match { .. }, .. }
        ));
    }

    #[test]
    fn deterministic_cache_fingerprint() {
        let k1 = ContentAddressedCache::fingerprint(&["fn a() {}", "rattle", "v0.2.0"]);
        let k2 = ContentAddressedCache::fingerprint(&["fn a() {}", "rattle", "v0.2.0"]);
        let k3 = ContentAddressedCache::fingerprint(&["fn b() {}", "rattle", "v0.2.0"]);
        assert_eq!(k1, k2);
        assert_ne!(k1, k3);
    }
}
