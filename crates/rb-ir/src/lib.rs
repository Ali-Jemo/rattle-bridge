//! RattleBridge Intermediate Representation (RBIR) v0.2.0
//!
//! Two-level unified IR designed to preserve both:
//! - **RBIR-H (High-Level Structured IR)**: Modules, generics, structs, enums, traits,
//!   impl blocks, functions, contracts (`requires`/`ensures`/`ghost`), `match`, `for`,
//!   ranges, closures, `?` try expressions, and structured control flow.
//! - **RBIR-L (Low-Level CFG / SSA IR)**: Explicit `BasicBlock`s, `Instruction`s,
//!   `OwnershipOp`s, `OverflowBehavior`, and `Terminator`s for semantic analysis,
//!   ownership lowering, reachability, and backend validation.

use std::collections::{HashMap, HashSet};
use std::fmt;

// ============================================================================
// Core Identifiers
// ============================================================================

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct ValueId(pub u32);

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct BlockId(pub u32);

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct FunctionId(pub u32);

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct TypeId(pub u32);

impl fmt::Display for ValueId {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "%v{}", self.0)
    }
}

impl fmt::Display for BlockId {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "bb{}", self.0)
    }
}

// ============================================================================
// Unified Type System & Generics
// ============================================================================

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum Mutability {
    Immutable,
    Mutable,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum Visibility {
    Private,
    Public,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum SourceLanguage {
    Rust,
    Rattle,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Default)]
pub enum ReprKind {
    #[default]
    Default,
    C,
    Packed,
    Transparent,
    Int(u16, bool), // bits, signed
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Default)]
pub enum ReceiverKind {
    #[default]
    None,
    Value,
    MutValue,
    Ref,
    RefMut,
    PinRefMut,
}

impl ReceiverKind {
    pub fn format_param(&self) -> Option<&'static str> {
        match self {
            ReceiverKind::None => None,
            ReceiverKind::Value => Some("self"),
            ReceiverKind::MutValue => Some("mut self"),
            ReceiverKind::Ref => Some("&self"),
            ReceiverKind::RefMut => Some("&mut self"),
            ReceiverKind::PinRefMut => Some("&pin mut self"),
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct GenericParam {
    pub name: String,
    pub bounds: Vec<String>,
}

impl GenericParam {
    pub fn format_rust_like(&self) -> String {
        if self.bounds.is_empty() {
            self.name.clone()
        } else {
            format!("{}: {}", self.name, self.bounds.join(" + "))
        }
    }
}

pub fn format_generics(params: &[GenericParam]) -> String {
    if params.is_empty() {
        String::new()
    } else {
        let rendered: Vec<String> = params.iter().map(|g| g.format_rust_like()).collect();
        format!("<{}>", rendered.join(", "))
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum Type {
    Unit,
    Never,
    Bool,
    Char,
    Integer { signed: bool, bits: u16 },
    Float { bits: u16 },
    Usize,
    Isize,
    Array { element: Box<Type>, length: usize },
    ConstGenericArray { element: Box<Type>, length_expr: String },
    Slice { element: Box<Type> },
    Tuple(Vec<Type>),
    Reference { target: Box<Type>, mutability: Mutability },
    Pointer { target: Box<Type>, mutability: Mutability },
    Named(String),
    Struct(TypeId),
    Enum(TypeId),
    Generic(String),
}

impl Type {
    pub fn u8() -> Self { Type::Integer { signed: false, bits: 8 } }
    pub fn u16() -> Self { Type::Integer { signed: false, bits: 16 } }
    pub fn u32() -> Self { Type::Integer { signed: false, bits: 32 } }
    pub fn u64() -> Self { Type::Integer { signed: false, bits: 64 } }
    pub fn u128() -> Self { Type::Integer { signed: false, bits: 128 } }
    pub fn i8() -> Self { Type::Integer { signed: true, bits: 8 } }
    pub fn i16() -> Self { Type::Integer { signed: true, bits: 16 } }
    pub fn i32() -> Self { Type::Integer { signed: true, bits: 32 } }
    pub fn i64() -> Self { Type::Integer { signed: true, bits: 64 } }
    pub fn i128() -> Self { Type::Integer { signed: true, bits: 128 } }

    pub fn fixed_byte_size(&self) -> Option<usize> {
        match self {
            Type::Unit => Some(0),
            Type::Bool => Some(1),
            Type::Char => Some(4),
            Type::Integer { bits, .. } | Type::Float { bits } => Some((*bits as usize) / 8),
            Type::Usize | Type::Isize | Type::Pointer { .. } => Some(8),
            Type::Array { element, length } => element.fixed_byte_size().map(|sz| sz * length),
            _ => None,
        }
    }

    pub fn is_copy_primitive(&self) -> bool {
        matches!(
            self,
            Type::Unit
                | Type::Never
                | Type::Bool
                | Type::Char
                | Type::Integer { .. }
                | Type::Float { .. }
                | Type::Usize
                | Type::Isize
                | Type::Pointer { .. }
                | Type::Reference { mutability: Mutability::Immutable, .. }
        )
    }

    pub fn format_rust_like(&self) -> String {
        match self {
            Type::Unit => "()".to_string(),
            Type::Never => "!".to_string(),
            Type::Bool => "bool".to_string(),
            Type::Char => "char".to_string(),
            Type::Integer { signed: false, bits } => format!("u{bits}"),
            Type::Integer { signed: true, bits } => format!("i{bits}"),
            Type::Float { bits } => format!("f{bits}"),
            Type::Usize => "usize".to_string(),
            Type::Isize => "isize".to_string(),
            Type::Array { element, length } => {
                format!("[{}; {}]", element.format_rust_like(), length)
            }
            Type::ConstGenericArray { element, length_expr } => {
                format!("[{}; {}]", element.format_rust_like(), length_expr)
            }
            Type::Slice { element } => format!("[{}]", element.format_rust_like()),
            Type::Tuple(elems) => {
                let parts: Vec<String> = elems.iter().map(|t| t.format_rust_like()).collect();
                format!("({})", parts.join(", "))
            }
            Type::Reference { target, mutability } => match mutability {
                Mutability::Immutable => format!("&{}", target.format_rust_like()),
                Mutability::Mutable => format!("&mut {}", target.format_rust_like()),
            },
            Type::Pointer { target, mutability } => match mutability {
                Mutability::Immutable => format!("*const {}", target.format_rust_like()),
                Mutability::Mutable => format!("*mut {}", target.format_rust_like()),
            },
            Type::Named(name) | Type::Generic(name) => name.clone(),
            Type::Struct(id) => format!("Struct#{}", id.0),
            Type::Enum(id) => format!("Enum#{}", id.0),
        }
    }
}

// ============================================================================
// Operators, Overflow, Patterns, and Contracts
// ============================================================================

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum BinaryOperator {
    Add,
    Subtract,
    Multiply,
    Divide,
    Remainder,
    Equal,
    NotEqual,
    Greater,
    Less,
    GreaterEqual,
    LessEqual,
    LogicalAnd,
    LogicalOr,
    BitAnd,
    BitOr,
    BitXor,
    ShiftLeft,
    ShiftRight,
}

impl BinaryOperator {
    pub fn symbol(&self) -> &'static str {
        match self {
            BinaryOperator::Add => "+",
            BinaryOperator::Subtract => "-",
            BinaryOperator::Multiply => "*",
            BinaryOperator::Divide => "/",
            BinaryOperator::Remainder => "%",
            BinaryOperator::Equal => "==",
            BinaryOperator::NotEqual => "!=",
            BinaryOperator::Greater => ">",
            BinaryOperator::Less => "<",
            BinaryOperator::GreaterEqual => ">=",
            BinaryOperator::LessEqual => "<=",
            BinaryOperator::LogicalAnd => "&&",
            BinaryOperator::LogicalOr => "||",
            BinaryOperator::BitAnd => "&",
            BinaryOperator::BitOr => "|",
            BinaryOperator::BitXor => "^",
            BinaryOperator::ShiftLeft => "<<",
            BinaryOperator::ShiftRight => ">>",
        }
    }

    pub fn is_overflow_sensitive(&self) -> bool {
        matches!(
            self,
            BinaryOperator::Add
                | BinaryOperator::Subtract
                | BinaryOperator::Multiply
                | BinaryOperator::Divide
                | BinaryOperator::Remainder
                | BinaryOperator::ShiftLeft
                | BinaryOperator::ShiftRight
        )
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum UnaryOperator {
    Negate,
    Not,
    Deref,
    Ref,
    RefMut,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum OverflowBehavior {
    Panic,
    Wrapping,
    Saturating,
    ProofObligation,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ContractClause {
    pub name: Option<String>,
    pub expression: String,
}

#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct FunctionContracts {
    pub is_total: bool,
    pub never_panics: bool,
    pub unconfined: bool,
    pub requires: Vec<ContractClause>,
    pub ensures: Vec<ContractClause>,
}

// ============================================================================
// RBIR-H: High-Level Declarations, Patterns, Statements & Expressions
// ============================================================================

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FieldDef {
    pub visibility: Visibility,
    pub name: String,
    pub ty: Type,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct GhostFieldDef {
    pub name: String,
    pub predicate: String,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct StructDef {
    pub id: TypeId,
    pub visibility: Visibility,
    pub name: String,
    pub generics: Vec<GenericParam>,
    pub repr: ReprKind,
    pub derives: Vec<String>,
    pub is_tuple: bool,
    pub fields: Vec<FieldDef>,
    pub ghost_fields: Vec<GhostFieldDef>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TypeAliasDef {
    pub visibility: Visibility,
    pub name: String,
    pub generics: Vec<GenericParam>,
    pub target: Type,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct UnionDef {
    pub id: TypeId,
    pub visibility: Visibility,
    pub name: String,
    pub generics: Vec<GenericParam>,
    pub repr: ReprKind,
    pub derives: Vec<String>,
    pub fields: Vec<FieldDef>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct EnumVariant {
    pub name: String,
    pub fields: Vec<Type>,
    pub discriminant: Option<i128>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct EnumDef {
    pub id: TypeId,
    pub visibility: Visibility,
    pub name: String,
    pub generics: Vec<GenericParam>,
    pub repr: ReprKind,
    pub derives: Vec<String>,
    pub variants: Vec<EnumVariant>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TraitMethodSig {
    pub name: String,
    pub receiver: ReceiverKind,
    pub parameters: Vec<Parameter>,
    pub return_type: Type,
    pub contracts: FunctionContracts,
    pub default_body: Option<Vec<Stmt>>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TraitDef {
    pub visibility: Visibility,
    pub name: String,
    pub generics: Vec<GenericParam>,
    pub supertraits: Vec<String>,
    pub ghost_members: Vec<GhostFieldDef>,
    pub methods: Vec<TraitMethodSig>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ImplBlock {
    pub generics: Vec<GenericParam>,
    pub trait_name: Option<String>,
    pub target_type: String,
    pub ghost_defs: Vec<(String, String)>,
    pub methods: Vec<Function>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ConstDef {
    pub visibility: Visibility,
    pub name: String,
    pub ty: Type,
    pub value: Expr,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct StaticDef {
    pub visibility: Visibility,
    pub name: String,
    pub mutability: Mutability,
    pub ty: Type,
    pub value: Expr,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Literal {
    Int(i128),
    Unsigned(u128),
    Bool(bool),
    Char(char),
    Str(String),
    Unit,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Pattern {
    Wildcard,
    Literal(Literal),
    Ident { name: String, mutable: bool },
    Path(Vec<String>),
    TupleVariant { path: Vec<String>, fields: Vec<Pattern> },
    StructVariant { path: Vec<String>, fields: Vec<(String, Pattern)>, rest: bool },
    Tuple(Vec<Pattern>),
    Or(Vec<Pattern>),
}

impl Pattern {
    pub fn format_rust_like(&self) -> String {
        match self {
            Pattern::Wildcard => "_".to_string(),
            Pattern::Literal(l) => match l {
                Literal::Int(v) => v.to_string(),
                Literal::Unsigned(v) => v.to_string(),
                Literal::Bool(b) => b.to_string(),
                Literal::Char(c) => format!("'{c}'"),
                Literal::Str(s) => format!("{s:?}"),
                Literal::Unit => "()".to_string(),
            },
            Pattern::Ident { name, mutable } => {
                if *mutable {
                    format!("mut {name}")
                } else {
                    name.clone()
                }
            }
            Pattern::Path(segs) => segs.join("::"),
            Pattern::TupleVariant { path, fields } => {
                let fs: Vec<String> = fields.iter().map(|p| p.format_rust_like()).collect();
                format!("{}({})", path.join("::"), fs.join(", "))
            }
            Pattern::StructVariant { path, fields, rest } => {
                let mut parts: Vec<String> = fields
                    .iter()
                    .map(|(k, p)| format!("{k}: {}", p.format_rust_like()))
                    .collect();
                if *rest {
                    parts.push("..".to_string());
                }
                format!("{} {{ {} }}", path.join("::"), parts.join(", "))
            }
            Pattern::Tuple(items) => {
                let ps: Vec<String> = items.iter().map(|p| p.format_rust_like()).collect();
                format!("({})", ps.join(", "))
            }
            Pattern::Or(pats) => {
                let ps: Vec<String> = pats.iter().map(|p| p.format_rust_like()).collect();
                ps.join(" | ")
            }
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MatchArm {
    pub pattern: Pattern,
    pub guard: Option<Expr>,
    pub body: Vec<Stmt>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Expr {
    Literal(Literal),
    Var(String),
    Path(Vec<String>),
    Binary {
        op: BinaryOperator,
        left: Box<Expr>,
        right: Box<Expr>,
        overflow: OverflowBehavior,
    },
    Unary {
        op: UnaryOperator,
        operand: Box<Expr>,
    },
    Cast {
        expr: Box<Expr>,
        ty: Type,
    },
    Try(Box<Expr>),
    Range {
        start: Option<Box<Expr>>,
        end: Option<Box<Expr>>,
        inclusive: bool,
    },
    Closure {
        params: Vec<(String, Option<Type>)>,
        body: Box<Expr>,
    },
    Call {
        callee: String,
        type_args: Vec<Type>,
        args: Vec<Expr>,
    },
    MacroCall {
        name: String,
        raw_args: String,
    },
    MethodCall {
        receiver: Box<Expr>,
        method: String,
        args: Vec<Expr>,
    },
    Field {
        base: Box<Expr>,
        field: String,
    },
    Index {
        base: Box<Expr>,
        index: Box<Expr>,
    },
    StructInit {
        name: String,
        fields: Vec<(String, Expr)>,
    },
    ArrayInit(Vec<Expr>),
    ArrayRepeat {
        value: Box<Expr>,
        count: usize,
    },
    Tuple(Vec<Expr>),
    If {
        condition: Box<Expr>,
        then_branch: Vec<Stmt>,
        else_branch: Option<Vec<Stmt>>,
    },
    Match {
        scrutinee: Box<Expr>,
        arms: Vec<MatchArm>,
    },
    Block(Vec<Stmt>),
    UnsafeBlock(Vec<Stmt>),
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Stmt {
    Let {
        name: String,
        mutable: bool,
        ty: Option<Type>,
        value: Expr,
    },
    Assign {
        target: Expr,
        value: Expr,
    },
    CompoundAssign {
        target: Expr,
        op: BinaryOperator,
        value: Expr,
        overflow: OverflowBehavior,
    },
    Return(Option<Expr>),
    While {
        condition: Expr,
        body: Vec<Stmt>,
    },
    WhileLet {
        pattern: Pattern,
        expr: Expr,
        body: Vec<Stmt>,
    },
    For {
        var: String,
        iter: Expr,
        body: Vec<Stmt>,
    },
    Loop {
        body: Vec<Stmt>,
    },
    Break,
    Continue,
    If {
        condition: Expr,
        then_branch: Vec<Stmt>,
        else_branch: Option<Vec<Stmt>>,
    },
    IfLet {
        pattern: Pattern,
        expr: Expr,
        then_branch: Vec<Stmt>,
        else_branch: Option<Vec<Stmt>>,
    },
    Match {
        scrutinee: Expr,
        arms: Vec<MatchArm>,
    },
    Prove(String),
    Expr(Expr),
    TailExpr(Expr),
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Parameter {
    pub id: ValueId,
    pub name: String,
    pub mutable: bool,
    pub ty: Type,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Function {
    pub id: FunctionId,
    pub visibility: Visibility,
    pub name: String,
    pub generics: Vec<GenericParam>,
    pub receiver: ReceiverKind,
    pub is_unsafe: bool,
    pub is_const: bool,
    pub is_extern_c: bool,
    pub is_no_mangle: bool,
    pub parameters: Vec<Parameter>,
    pub return_type: Type,
    pub contracts: FunctionContracts,
    pub body: Vec<Stmt>,
    pub low_ir: Option<LowFunction>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FeatureUsage {
    pub feature: String,
    pub location: String,
    pub detail: String,
}

#[derive(Debug, Clone, Default)]
pub struct Module {
    pub name: String,
    pub source_language: Option<SourceLanguage>,
    pub no_std: bool,
    pub is_binary: bool,
    pub submodules: Vec<(Visibility, String)>,
    pub imports: Vec<String>,
    pub type_aliases: Vec<TypeAliasDef>,
    pub structs: Vec<StructDef>,
    pub unions: Vec<UnionDef>,
    pub enums: Vec<EnumDef>,
    pub traits: Vec<TraitDef>,
    pub impls: Vec<ImplBlock>,
    pub consts: Vec<ConstDef>,
    pub statics: Vec<StaticDef>,
    pub functions: Vec<Function>,
    pub feature_usages: Vec<FeatureUsage>,
}

// ============================================================================
// RBIR-L: Low-Level CFG / SSA Representation & Explicit Ownership Ops
// ============================================================================

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Constant {
    Unsigned(u128),
    Signed(i128),
    Boolean(bool),
    Char(char),
    Bytes(Vec<u8>),
    Unit,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Operand {
    Value(ValueId),
    Constant(Constant),
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum OwnershipOp {
    Move { source: ValueId, destination: ValueId },
    Copy { source: ValueId, destination: ValueId },
    Borrow { source: ValueId, destination: ValueId, mutability: Mutability },
    Drop { value: ValueId },
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Instruction {
    Const {
        destination: ValueId,
        value: Constant,
    },
    Binary {
        destination: ValueId,
        operator: BinaryOperator,
        left: Operand,
        right: Operand,
        ty: Type,
        overflow: OverflowBehavior,
    },
    Unary {
        destination: ValueId,
        operator: UnaryOperator,
        operand: Operand,
    },
    Ownership(OwnershipOp),
    Load {
        destination: ValueId,
        address: ValueId,
    },
    Store {
        address: ValueId,
        value: Operand,
    },
    Call {
        destination: Option<ValueId>,
        callee: String,
        arguments: Vec<Operand>,
    },
    Prove {
        proposition: String,
    },
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Terminator {
    Return(Option<Operand>),
    Jump(BlockId),
    Branch {
        condition: Operand,
        then_block: BlockId,
        else_block: BlockId,
    },
    Switch {
        discriminant: Operand,
        targets: Vec<(String, BlockId)>,
        otherwise: BlockId,
    },
    Panic,
    Unreachable,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BasicBlock {
    pub id: BlockId,
    pub instructions: Vec<Instruction>,
    pub terminator: Terminator,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LowFunction {
    pub id: FunctionId,
    pub name: String,
    pub blocks: Vec<BasicBlock>,
    pub entry: BlockId,
    pub value_names: HashMap<ValueId, String>,
}

// ============================================================================
// RBIR-H -> RBIR-L Lowering Builder
// ============================================================================

struct LowBuilder {
    next_val: u32,
    next_block: u32,
    blocks: Vec<BasicBlock>,
    current_block: usize,
    env: HashMap<String, ValueId>,
    value_names: HashMap<ValueId, String>,
    loop_stack: Vec<(BlockId, BlockId)>,
}

impl LowBuilder {
    fn new(params: &[Parameter], has_self: bool) -> Self {
        let mut env = HashMap::new();
        let mut value_names = HashMap::new();
        let mut max_id = 0u32;
        if has_self {
            let self_id = ValueId(0);
            env.insert("self".to_string(), self_id);
            value_names.insert(self_id, "self".to_string());
            max_id = 1;
        }
        for p in params {
            let vid = ValueId(max_id);
            max_id += 1;
            env.insert(p.name.clone(), vid);
            value_names.insert(vid, p.name.clone());
        }
        let entry = BasicBlock {
            id: BlockId(0),
            instructions: Vec::new(),
            terminator: Terminator::Unreachable,
        };
        Self {
            next_val: max_id,
            next_block: 1,
            blocks: vec![entry],
            current_block: 0,
            env,
            value_names,
            loop_stack: Vec::new(),
        }
    }

    fn fresh_val(&mut self, hint: Option<&str>) -> ValueId {
        let id = ValueId(self.next_val);
        self.next_val += 1;
        if let Some(name) = hint {
            self.value_names.insert(id, name.to_string());
        }
        id
    }

    fn fresh_block(&mut self) -> BlockId {
        let id = BlockId(self.next_block);
        self.next_block += 1;
        self.blocks.push(BasicBlock {
            id,
            instructions: Vec::new(),
            terminator: Terminator::Unreachable,
        });
        id
    }

    fn switch_to(&mut self, block: BlockId) {
        self.current_block = block.0 as usize;
    }

    fn emit(&mut self, inst: Instruction) {
        self.blocks[self.current_block].instructions.push(inst);
    }

    fn terminate(&mut self, term: Terminator) {
        if matches!(self.blocks[self.current_block].terminator, Terminator::Unreachable) {
            self.blocks[self.current_block].terminator = term;
        }
    }

    fn is_terminated(&self) -> bool {
        !matches!(self.blocks[self.current_block].terminator, Terminator::Unreachable)
    }

    fn lower_expr(&mut self, expr: &Expr) -> Operand {
        match expr {
            Expr::Literal(lit) => match lit {
                Literal::Int(v) => Operand::Constant(Constant::Signed(*v)),
                Literal::Unsigned(v) => Operand::Constant(Constant::Unsigned(*v)),
                Literal::Bool(b) => Operand::Constant(Constant::Boolean(*b)),
                Literal::Char(c) => Operand::Constant(Constant::Char(*c)),
                Literal::Str(s) => Operand::Constant(Constant::Bytes(s.as_bytes().to_vec())),
                Literal::Unit => Operand::Constant(Constant::Unit),
            },
            Expr::Var(name) => {
                if let Some(&vid) = self.env.get(name) {
                    Operand::Value(vid)
                } else {
                    let vid = self.fresh_val(Some(name));
                    self.env.insert(name.clone(), vid);
                    Operand::Value(vid)
                }
            }
            Expr::Path(segs) => {
                let joined = segs.join("::");
                let vid = self.fresh_val(Some(&joined));
                Operand::Value(vid)
            }
            Expr::Binary { op, left, right, overflow } => {
                let l = self.lower_expr(left);
                let r = self.lower_expr(right);
                let dst = self.fresh_val(None);
                self.emit(Instruction::Binary {
                    destination: dst,
                    operator: *op,
                    left: l,
                    right: r,
                    ty: Type::Usize,
                    overflow: *overflow,
                });
                Operand::Value(dst)
            }
            Expr::Unary { op, operand } => {
                let inner = self.lower_expr(operand);
                let dst = self.fresh_val(None);
                match (op, &inner) {
                    (UnaryOperator::Ref, Operand::Value(src)) => {
                        self.emit(Instruction::Ownership(OwnershipOp::Borrow {
                            source: *src,
                            destination: dst,
                            mutability: Mutability::Immutable,
                        }));
                    }
                    (UnaryOperator::RefMut, Operand::Value(src)) => {
                        self.emit(Instruction::Ownership(OwnershipOp::Borrow {
                            source: *src,
                            destination: dst,
                            mutability: Mutability::Mutable,
                        }));
                    }
                    _ => {
                        self.emit(Instruction::Unary {
                            destination: dst,
                            operator: *op,
                            operand: inner,
                        });
                    }
                }
                Operand::Value(dst)
            }
            Expr::Cast { expr, .. } => self.lower_expr(expr),
            Expr::Try(inner) => {
                let val = self.lower_expr(inner);
                let ok_bb = self.fresh_block();
                let err_bb = self.fresh_block();
                let dst = self.fresh_val(Some("try_ok"));
                self.terminate(Terminator::Switch {
                    discriminant: val.clone(),
                    targets: vec![("Ok".to_string(), ok_bb)],
                    otherwise: err_bb,
                });
                self.switch_to(err_bb);
                self.terminate(Terminator::Return(Some(val)));
                self.switch_to(ok_bb);
                Operand::Value(dst)
            }
            Expr::Range { start, end, inclusive } => {
                let mut args = Vec::new();
                if let Some(s) = start {
                    args.push(self.lower_expr(s));
                }
                if let Some(e) = end {
                    args.push(self.lower_expr(e));
                }
                let dst = self.fresh_val(Some("range"));
                let name = if *inclusive { "core::range_inclusive" } else { "core::range" };
                self.emit(Instruction::Call {
                    destination: Some(dst),
                    callee: name.to_string(),
                    arguments: args,
                });
                Operand::Value(dst)
            }
            Expr::Closure { .. } => {
                let dst = self.fresh_val(Some("closure"));
                self.emit(Instruction::Call {
                    destination: Some(dst),
                    callee: "closure::make".to_string(),
                    arguments: vec![],
                });
                Operand::Value(dst)
            }
            Expr::Call { callee, args, .. } => {
                let lowered_args: Vec<Operand> = args.iter().map(|a| self.lower_expr(a)).collect();
                let dst = self.fresh_val(None);
                self.emit(Instruction::Call {
                    destination: Some(dst),
                    callee: callee.clone(),
                    arguments: lowered_args,
                });
                Operand::Value(dst)
            }
            Expr::MacroCall { name, raw_args } => {
                let dst = self.fresh_val(Some(name));
                self.emit(Instruction::Call {
                    destination: Some(dst),
                    callee: format!("{name}!"),
                    arguments: vec![Operand::Constant(Constant::Bytes(raw_args.as_bytes().to_vec()))],
                });
                Operand::Value(dst)
            }
            Expr::MethodCall { receiver, method, args } => {
                let mut lowered = vec![self.lower_expr(receiver)];
                for a in args {
                    lowered.push(self.lower_expr(a));
                }
                let dst = self.fresh_val(None);
                self.emit(Instruction::Call {
                    destination: Some(dst),
                    callee: format!(".{method}"),
                    arguments: lowered,
                });
                Operand::Value(dst)
            }
            Expr::Field { base, field } => {
                let b = self.lower_expr(base);
                let dst = self.fresh_val(Some(field));
                if let Operand::Value(addr) = b {
                    self.emit(Instruction::Load { destination: dst, address: addr });
                }
                Operand::Value(dst)
            }
            Expr::Index { base, index } => {
                let b = self.lower_expr(base);
                let idx = self.lower_expr(index);
                let dst = self.fresh_val(None);
                self.emit(Instruction::Call {
                    destination: Some(dst),
                    callee: "core::index".to_string(),
                    arguments: vec![b, idx],
                });
                Operand::Value(dst)
            }
            Expr::StructInit { name, fields } => {
                let args: Vec<Operand> = fields.iter().map(|(_, e)| self.lower_expr(e)).collect();
                let dst = self.fresh_val(Some(name));
                self.emit(Instruction::Call {
                    destination: Some(dst),
                    callee: format!("struct::{name}"),
                    arguments: args,
                });
                Operand::Value(dst)
            }
            Expr::ArrayInit(items) => {
                let args: Vec<Operand> = items.iter().map(|e| self.lower_expr(e)).collect();
                let dst = self.fresh_val(None);
                self.emit(Instruction::Call {
                    destination: Some(dst),
                    callee: "array::init".to_string(),
                    arguments: args,
                });
                Operand::Value(dst)
            }
            Expr::ArrayRepeat { value, count } => {
                let v = self.lower_expr(value);
                let dst = self.fresh_val(None);
                self.emit(Instruction::Call {
                    destination: Some(dst),
                    callee: "array::repeat".to_string(),
                    arguments: vec![v, Operand::Constant(Constant::Unsigned(*count as u128))],
                });
                Operand::Value(dst)
            }
            Expr::Tuple(items) => {
                let args: Vec<Operand> = items.iter().map(|e| self.lower_expr(e)).collect();
                let dst = self.fresh_val(None);
                self.emit(Instruction::Call {
                    destination: Some(dst),
                    callee: "tuple::init".to_string(),
                    arguments: args,
                });
                Operand::Value(dst)
            }
            Expr::If { condition, then_branch, else_branch } => {
                let cond = self.lower_expr(condition);
                let then_bb = self.fresh_block();
                let else_bb = self.fresh_block();
                let join_bb = self.fresh_block();
                let result_val = self.fresh_val(Some("if_res"));
                self.terminate(Terminator::Branch {
                    condition: cond,
                    then_block: then_bb,
                    else_block: else_bb,
                });

                self.switch_to(then_bb);
                if let Some(v) = self.lower_stmts(then_branch) {
                    self.emit(Instruction::Store { address: result_val, value: v });
                }
                if !self.is_terminated() {
                    self.terminate(Terminator::Jump(join_bb));
                }

                self.switch_to(else_bb);
                if let Some(eb) = else_branch {
                    if let Some(v) = self.lower_stmts(eb) {
                        self.emit(Instruction::Store { address: result_val, value: v });
                    }
                }
                if !self.is_terminated() {
                    self.terminate(Terminator::Jump(join_bb));
                }

                self.switch_to(join_bb);
                Operand::Value(result_val)
            }
            Expr::Match { scrutinee, arms } => {
                let disc = self.lower_expr(scrutinee);
                let join_bb = self.fresh_block();
                let result_val = self.fresh_val(Some("match_res"));
                let mut targets = Vec::new();
                let mut arm_blocks = Vec::new();
                for arm in arms {
                    let bb = self.fresh_block();
                    targets.push((arm.pattern.format_rust_like(), bb));
                    arm_blocks.push(bb);
                }
                let otherwise = *arm_blocks.last().unwrap_or(&join_bb);
                self.terminate(Terminator::Switch {
                    discriminant: disc,
                    targets,
                    otherwise,
                });
                for (arm, bb) in arms.iter().zip(arm_blocks) {
                    self.switch_to(bb);
                    if let Some(v) = self.lower_stmts(&arm.body) {
                        self.emit(Instruction::Store { address: result_val, value: v });
                    }
                    if !self.is_terminated() {
                        self.terminate(Terminator::Jump(join_bb));
                    }
                }
                self.switch_to(join_bb);
                Operand::Value(result_val)
            }
            Expr::Block(stmts) | Expr::UnsafeBlock(stmts) => self
                .lower_stmts(stmts)
                .unwrap_or(Operand::Constant(Constant::Unit)),
        }
    }

    fn lower_stmts(&mut self, stmts: &[Stmt]) -> Option<Operand> {
        let mut tail = None;
        for stmt in stmts {
            if self.is_terminated() {
                break;
            }
            match stmt {
                Stmt::Let { name, value, .. } => {
                    let val = self.lower_expr(value);
                    let dst = self.fresh_val(Some(name));
                    match val {
                        Operand::Value(src) => {
                            self.emit(Instruction::Ownership(OwnershipOp::Move {
                                source: src,
                                destination: dst,
                            }));
                        }
                        Operand::Constant(c) => {
                            self.emit(Instruction::Const { destination: dst, value: c });
                        }
                    }
                    self.env.insert(name.clone(), dst);
                }
                Stmt::Assign { target, value } => {
                    let rhs = self.lower_expr(value);
                    let lhs = self.lower_expr(target);
                    if let Operand::Value(addr) = lhs {
                        self.emit(Instruction::Store { address: addr, value: rhs });
                    }
                }
                Stmt::CompoundAssign { target, op, value, overflow } => {
                    let lhs = self.lower_expr(target);
                    let rhs = self.lower_expr(value);
                    let tmp = self.fresh_val(None);
                    self.emit(Instruction::Binary {
                        destination: tmp,
                        operator: *op,
                        left: lhs.clone(),
                        right: rhs,
                        ty: Type::Usize,
                        overflow: *overflow,
                    });
                    if let Operand::Value(addr) = lhs {
                        self.emit(Instruction::Store {
                            address: addr,
                            value: Operand::Value(tmp),
                        });
                    }
                }
                Stmt::Return(opt) => {
                    let ret = opt.as_ref().map(|e| self.lower_expr(e));
                    self.terminate(Terminator::Return(ret));
                }
                Stmt::While { condition, body } => {
                    let cond_bb = self.fresh_block();
                    let body_bb = self.fresh_block();
                    let exit_bb = self.fresh_block();
                    self.terminate(Terminator::Jump(cond_bb));

                    self.switch_to(cond_bb);
                    let cond_op = self.lower_expr(condition);
                    self.terminate(Terminator::Branch {
                        condition: cond_op,
                        then_block: body_bb,
                        else_block: exit_bb,
                    });

                    self.loop_stack.push((cond_bb, exit_bb));
                    self.switch_to(body_bb);
                    self.lower_stmts(body);
                    if !self.is_terminated() {
                        self.terminate(Terminator::Jump(cond_bb));
                    }
                    self.loop_stack.pop();
                    self.switch_to(exit_bb);
                }
                Stmt::WhileLet { pattern, expr, body } => {
                    let cond_bb = self.fresh_block();
                    let body_bb = self.fresh_block();
                    let exit_bb = self.fresh_block();
                    self.terminate(Terminator::Jump(cond_bb));
                    self.switch_to(cond_bb);
                    let disc = self.lower_expr(expr);
                    self.terminate(Terminator::Switch {
                        discriminant: disc,
                        targets: vec![(pattern.format_rust_like(), body_bb)],
                        otherwise: exit_bb,
                    });
                    self.loop_stack.push((cond_bb, exit_bb));
                    self.switch_to(body_bb);
                    self.lower_stmts(body);
                    if !self.is_terminated() {
                        self.terminate(Terminator::Jump(cond_bb));
                    }
                    self.loop_stack.pop();
                    self.switch_to(exit_bb);
                }
                Stmt::For { var, iter, body } => {
                    let iter_op = self.lower_expr(iter);
                    let header_bb = self.fresh_block();
                    let body_bb = self.fresh_block();
                    let exit_bb = self.fresh_block();
                    self.terminate(Terminator::Jump(header_bb));

                    self.switch_to(header_bb);
                    let next_val = self.fresh_val(Some(var));
                    self.emit(Instruction::Call {
                        destination: Some(next_val),
                        callee: "iter::next".to_string(),
                        arguments: vec![iter_op],
                    });
                    self.env.insert(var.clone(), next_val);
                    self.terminate(Terminator::Branch {
                        condition: Operand::Value(next_val),
                        then_block: body_bb,
                        else_block: exit_bb,
                    });

                    self.loop_stack.push((header_bb, exit_bb));
                    self.switch_to(body_bb);
                    self.lower_stmts(body);
                    if !self.is_terminated() {
                        self.terminate(Terminator::Jump(header_bb));
                    }
                    self.loop_stack.pop();
                    self.switch_to(exit_bb);
                }
                Stmt::Loop { body } => {
                    let body_bb = self.fresh_block();
                    let exit_bb = self.fresh_block();
                    self.terminate(Terminator::Jump(body_bb));

                    self.loop_stack.push((body_bb, exit_bb));
                    self.switch_to(body_bb);
                    self.lower_stmts(body);
                    if !self.is_terminated() {
                        self.terminate(Terminator::Jump(body_bb));
                    }
                    self.loop_stack.pop();
                    self.switch_to(exit_bb);
                }
                Stmt::Break => {
                    if let Some(&(_, break_bb)) = self.loop_stack.last() {
                        self.terminate(Terminator::Jump(break_bb));
                    }
                }
                Stmt::Continue => {
                    if let Some(&(cont_bb, _)) = self.loop_stack.last() {
                        self.terminate(Terminator::Jump(cont_bb));
                    }
                }
                Stmt::If { condition, then_branch, else_branch } => {
                    let cond = self.lower_expr(condition);
                    let then_bb = self.fresh_block();
                    let else_bb = self.fresh_block();
                    let join_bb = self.fresh_block();
                    self.terminate(Terminator::Branch {
                        condition: cond,
                        then_block: then_bb,
                        else_block: else_bb,
                    });

                    self.switch_to(then_bb);
                    self.lower_stmts(then_branch);
                    if !self.is_terminated() {
                        self.terminate(Terminator::Jump(join_bb));
                    }

                    self.switch_to(else_bb);
                    if let Some(eb) = else_branch {
                        self.lower_stmts(eb);
                    }
                    if !self.is_terminated() {
                        self.terminate(Terminator::Jump(join_bb));
                    }

                    self.switch_to(join_bb);
                }
                Stmt::IfLet { pattern, expr, then_branch, else_branch } => {
                    let disc = self.lower_expr(expr);
                    let then_bb = self.fresh_block();
                    let else_bb = self.fresh_block();
                    let join_bb = self.fresh_block();
                    self.terminate(Terminator::Switch {
                        discriminant: disc,
                        targets: vec![(pattern.format_rust_like(), then_bb)],
                        otherwise: else_bb,
                    });
                    self.switch_to(then_bb);
                    self.lower_stmts(then_branch);
                    if !self.is_terminated() {
                        self.terminate(Terminator::Jump(join_bb));
                    }
                    self.switch_to(else_bb);
                    if let Some(eb) = else_branch {
                        self.lower_stmts(eb);
                    }
                    if !self.is_terminated() {
                        self.terminate(Terminator::Jump(join_bb));
                    }
                    self.switch_to(join_bb);
                }
                Stmt::Match { scrutinee, arms } => {
                    let _ = self.lower_expr(&Expr::Match {
                        scrutinee: Box::new(scrutinee.clone()),
                        arms: arms.clone(),
                    });
                }
                Stmt::Prove(prop) => {
                    self.emit(Instruction::Prove { proposition: prop.clone() });
                }
                Stmt::Expr(e) => {
                    let _ = self.lower_expr(e);
                }
                Stmt::TailExpr(e) => {
                    tail = Some(self.lower_expr(e));
                }
            }
        }
        tail
    }
}

pub fn lower_to_low_ir(func: &Function) -> LowFunction {
    let mut builder = LowBuilder::new(&func.parameters, func.receiver != ReceiverKind::None);
    let tail = builder.lower_stmts(&func.body);
    if !builder.is_terminated() {
        builder.terminate(Terminator::Return(tail));
    }
    LowFunction {
        id: func.id,
        name: func.name.clone(),
        blocks: builder.blocks,
        entry: BlockId(0),
        value_names: builder.value_names,
    }
}

// ============================================================================
// Validator & Pretty-Printer
// ============================================================================

fn validate_low_fn(name: &str, low: &LowFunction, errors: &mut Vec<String>) {
    let valid_blocks: HashSet<BlockId> = low.blocks.iter().map(|b| b.id).collect();
    if !valid_blocks.contains(&low.entry) {
        errors.push(format!("function `{name}` has invalid entry block"));
    }
    for bb in &low.blocks {
        match &bb.terminator {
            Terminator::Jump(t) => {
                if !valid_blocks.contains(t) {
                    errors.push(format!("function `{name}` {}: jump to missing {}", bb.id, t));
                }
            }
            Terminator::Branch { then_block, else_block, .. } => {
                if !valid_blocks.contains(then_block) {
                    errors.push(format!("function `{name}` {}: branch to missing {}", bb.id, then_block));
                }
                if !valid_blocks.contains(else_block) {
                    errors.push(format!("function `{name}` {}: branch to missing {}", bb.id, else_block));
                }
            }
            Terminator::Switch { targets, otherwise, .. } => {
                for (_, tb) in targets {
                    if !valid_blocks.contains(tb) {
                        errors.push(format!("function `{name}` {}: switch target missing {}", bb.id, tb));
                    }
                }
                if !valid_blocks.contains(otherwise) {
                    errors.push(format!("function `{name}` {}: switch otherwise missing {}", bb.id, otherwise));
                }
            }
            _ => {}
        }
    }
}

pub fn validate_module(module: &Module) -> Result<(), Vec<String>> {
    let mut errors = Vec::new();
    let mut seen_fns = HashSet::new();

    for func in &module.functions {
        if !seen_fns.insert(func.name.clone()) {
            errors.push(format!("duplicate function name: `{}`", func.name));
        }
        if let Some(low) = &func.low_ir {
            validate_low_fn(&func.name, low, &mut errors);
        }
    }
    for imp in &module.impls {
        for m in &imp.methods {
            if let Some(low) = &m.low_ir {
                let qname = format!("{}::{}", imp.target_type, m.name);
                validate_low_fn(&qname, low, &mut errors);
            }
        }
    }

    if errors.is_empty() {
        Ok(())
    } else {
        Err(errors)
    }
}

pub fn format_module_ir(module: &Module) -> String {
    let mut out = String::new();
    out.push_str(&format!(
        "module @{} (no_std={}, type_aliases={}, structs={}, enums={}, traits={}, impls={}, functions={})\n",
        module.name,
        module.no_std,
        module.type_aliases.len(),
        module.structs.len(),
        module.enums.len(),
        module.traits.len(),
        module.impls.len(),
        module.functions.len()
    ));

    for ta in &module.type_aliases {
        out.push_str(&format!(
            "  type @{}{} = {}\n",
            ta.name,
            format_generics(&ta.generics),
            ta.target.format_rust_like()
        ));
    }

    for s in &module.structs {
        out.push_str(&format!(
            "  struct @{}{} [repr={:?}, tuple={}] {{\n",
            s.name,
            format_generics(&s.generics),
            s.repr,
            s.is_tuple
        ));
        for f in &s.fields {
            out.push_str(&format!("    {}: {}\n", f.name, f.ty.format_rust_like()));
        }
        for g in &s.ghost_fields {
            out.push_str(&format!("    ghost {}: {{ {} }}\n", g.name, g.predicate));
        }
        out.push_str("  }\n");
    }

    for tr in &module.traits {
        out.push_str(&format!(
            "  trait @{}{} ({} method(s))\n",
            tr.name,
            format_generics(&tr.generics),
            tr.methods.len()
        ));
    }

    let format_fn = |out: &mut String, prefix: &str, func: &Function| {
        let mut params = Vec::new();
        if let Some(recv) = func.receiver.format_param() {
            params.push(recv.to_string());
        }
        for p in &func.parameters {
            params.push(format!("{}({}): {}", p.id, p.name, p.ty.format_rust_like()));
        }
        out.push_str(&format!(
            "\n  function @{}{}{}({}) -> {} {{\n",
            prefix,
            func.name,
            format_generics(&func.generics),
            params.join(", "),
            func.return_type.format_rust_like()
        ));
        for req in &func.contracts.requires {
            out.push_str(&format!("    requires {{ {} }}\n", req.expression));
        }
        for ens in &func.contracts.ensures {
            out.push_str(&format!("    ensures {{ {} }}\n", ens.expression));
        }
        let low = func.low_ir.clone().unwrap_or_else(|| lower_to_low_ir(func));
        for bb in &low.blocks {
            out.push_str(&format!("    {}:\n", bb.id));
            for inst in &bb.instructions {
                out.push_str(&format!("      {:?}\n", inst));
            }
            out.push_str(&format!("      term {:?}\n", bb.terminator));
        }
        out.push_str("  }\n");
    };

    for func in &module.functions {
        format_fn(&mut out, "", func);
    }
    for imp in &module.impls {
        let prefix = match &imp.trait_name {
            Some(t) => format!("<{} as {}>::", imp.target_type, t),
            None => format!("{}::", imp.target_type),
        };
        for m in &imp.methods {
            format_fn(&mut out, &prefix, m);
        }
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn lowers_match_and_for_to_valid_cfg() {
        let func = Function {
            id: FunctionId(0),
            visibility: Visibility::Public,
            name: "classify".to_string(),
            generics: vec![],
            receiver: ReceiverKind::None,
            is_unsafe: false,
            is_const: false,
            is_extern_c: false,
            is_no_mangle: false,
            parameters: vec![Parameter {
                id: ValueId(0),
                name: "x".to_string(),
                mutable: false,
                ty: Type::u64(),
            }],
            return_type: Type::u64(),
            contracts: FunctionContracts::default(),
            body: vec![
                Stmt::For {
                    var: "i".to_string(),
                    iter: Expr::Range {
                        start: Some(Box::new(Expr::Literal(Literal::Unsigned(0)))),
                        end: Some(Box::new(Expr::Var("x".to_string()))),
                        inclusive: false,
                    },
                    body: vec![Stmt::Continue],
                },
                Stmt::TailExpr(Expr::Match {
                    scrutinee: Box::new(Expr::Var("x".to_string())),
                    arms: vec![
                        MatchArm {
                            pattern: Pattern::Literal(Literal::Unsigned(0)),
                            guard: None,
                            body: vec![Stmt::TailExpr(Expr::Literal(Literal::Unsigned(1)))],
                        },
                        MatchArm {
                            pattern: Pattern::Wildcard,
                            guard: None,
                            body: vec![Stmt::TailExpr(Expr::Var("x".to_string()))],
                        },
                    ],
                }),
            ],
            low_ir: None,
        };
        let low = lower_to_low_ir(&func);
        assert!(low.blocks.len() >= 5);
        let mut module = Module { name: "demo".to_string(), ..Default::default() };
        let mut f = func;
        f.low_ir = Some(low);
        module.functions.push(f);
        assert!(validate_module(&module).is_ok());
    }
}
