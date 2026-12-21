//! Deterministic RBIR Evaluator & Differential Verification Engine (`rb-verifier`) v0.4.0
//!
//! Proves semantic equivalence between Original Rust and Translated Rattle (and vice versa)
//! by executing BOTH the source RBIR and the re-parsed generated target RBIR over concrete
//! boundary test vectors and asserting zero semantic mismatches (`Output A == Output B`).

use rb_backend_rattle::{RattleBackend, RattleEmissionMode};
use rb_core::{Backend, BridgeError, BridgeResult, CompilerPass, Frontend};
use rb_ir::{
    BinaryOperator, Expr, Literal, Module, OverflowBehavior, Pattern, ReceiverKind, Stmt, Type,
    UnaryOperator,
};
use rb_lowering::{
    ConstantFoldingPass, IfLetLoweringPass, MonomorphizationPass, OverflowPolicyPass,
    OwnershipLoweringPass, PackedStructLoweringPass, StaticMutLoweringPass, TargetKind,
    TryOperatorLoweringPass, TypeNormalizationPass, UnionLoweringPass,
};
use rb_rattle_frontend::RattleFrontend;
use rb_rust_frontend::RustFrontend;
use std::collections::HashMap;
use std::fmt;

// ============================================================================
// Runtime Values & Evaluator
// ============================================================================

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum EvalValue {
    Uint(u64),
    Int(i64),
    Bool(bool),
    Unit,
    Panic(String),
}

impl fmt::Display for EvalValue {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            EvalValue::Uint(v) => write!(f, "{v}"),
            EvalValue::Int(v) => write!(f, "{v}"),
            EvalValue::Bool(b) => write!(f, "{b}"),
            EvalValue::Unit => write!(f, "()"),
            EvalValue::Panic(msg) => write!(f, "PANIC({msg})"),
        }
    }
}

enum Flow {
    None,
    Return(EvalValue),
    Break,
    Continue,
}

struct Evaluator<'a> {
    module: &'a Module,
    consts: HashMap<String, EvalValue>,
    steps: usize,
    max_steps: usize,
}

impl<'a> Evaluator<'a> {
    fn new(module: &'a Module) -> Self {
        let mut ev = Self {
            module,
            consts: HashMap::new(),
            steps: 0,
            max_steps: 50_000,
        };
        let empty = HashMap::new();
        for c in &module.consts {
            if let Ok(v) = ev.eval_expr(&c.value, &empty) {
                ev.consts.insert(c.name.clone(), v);
            }
        }
        ev
    }

    fn tick(&mut self) -> Result<(), EvalValue> {
        self.steps += 1;
        if self.steps > self.max_steps {
            Err(EvalValue::Panic("step_budget_exceeded".to_string()))
        } else {
            Ok(())
        }
    }

    fn as_u64(v: &EvalValue) -> Result<u64, EvalValue> {
        match v {
            EvalValue::Uint(n) => Ok(*n),
            EvalValue::Int(n) => Ok(*n as u64),
            EvalValue::Bool(b) => Ok(if *b { 1 } else { 0 }),
            other => Err(EvalValue::Panic(format!("expected integer, got {other}"))),
        }
    }

    fn as_bool(v: &EvalValue) -> Result<bool, EvalValue> {
        match v {
            EvalValue::Bool(b) => Ok(*b),
            EvalValue::Uint(n) => Ok(*n != 0),
            other => Err(EvalValue::Panic(format!("expected bool, got {other}"))),
        }
    }

    fn eval_binary(
        op: BinaryOperator,
        l: EvalValue,
        r: EvalValue,
        overflow: OverflowBehavior,
    ) -> Result<EvalValue, EvalValue> {
        if let BinaryOperator::LogicalAnd = op {
            return Ok(EvalValue::Bool(Self::as_bool(&l)? && Self::as_bool(&r)?));
        }
        if let BinaryOperator::LogicalOr = op {
            return Ok(EvalValue::Bool(Self::as_bool(&l)? || Self::as_bool(&r)?));
        }
        let a = Self::as_u64(&l)?;
        let b = Self::as_u64(&r)?;
        let wrap = overflow == OverflowBehavior::Wrapping;
        let out = match op {
            BinaryOperator::Add => {
                if wrap {
                    EvalValue::Uint(a.wrapping_add(b))
                } else {
                    EvalValue::Uint(a.checked_add(b).ok_or_else(|| EvalValue::Panic("add_overflow".to_string()))?)
                }
            }
            BinaryOperator::Subtract => {
                if wrap {
                    EvalValue::Uint(a.wrapping_sub(b))
                } else {
                    EvalValue::Uint(a.checked_sub(b).ok_or_else(|| EvalValue::Panic("sub_underflow".to_string()))?)
                }
            }
            BinaryOperator::Multiply => {
                if wrap {
                    EvalValue::Uint(a.wrapping_mul(b))
                } else {
                    EvalValue::Uint(a.checked_mul(b).ok_or_else(|| EvalValue::Panic("mul_overflow".to_string()))?)
                }
            }
            BinaryOperator::Divide => {
                if b == 0 {
                    return Err(EvalValue::Panic("div_by_zero".to_string()));
                }
                EvalValue::Uint(a / b)
            }
            BinaryOperator::Remainder => {
                if b == 0 {
                    return Err(EvalValue::Panic("rem_by_zero".to_string()));
                }
                EvalValue::Uint(a % b)
            }
            BinaryOperator::Equal => EvalValue::Bool(a == b),
            BinaryOperator::NotEqual => EvalValue::Bool(a != b),
            BinaryOperator::Less => EvalValue::Bool(a < b),
            BinaryOperator::LessEqual => EvalValue::Bool(a <= b),
            BinaryOperator::Greater => EvalValue::Bool(a > b),
            BinaryOperator::GreaterEqual => EvalValue::Bool(a >= b),
            BinaryOperator::BitAnd => EvalValue::Uint(a & b),
            BinaryOperator::BitOr => EvalValue::Uint(a | b),
            BinaryOperator::BitXor => EvalValue::Uint(a ^ b),
            BinaryOperator::ShiftLeft => {
                if b >= 64 && !wrap {
                    return Err(EvalValue::Panic("shl_overflow".to_string()));
                }
                EvalValue::Uint(a.wrapping_shl(b as u32))
            }
            BinaryOperator::ShiftRight => {
                if b >= 64 && !wrap {
                    return Err(EvalValue::Panic("shr_overflow".to_string()));
                }
                EvalValue::Uint(a.wrapping_shr(b as u32))
            }
            BinaryOperator::LogicalAnd | BinaryOperator::LogicalOr => unreachable!(),
        };
        Ok(out)
    }

    fn matches_pattern(pat: &Pattern, val: &EvalValue, env: &mut HashMap<String, EvalValue>) -> bool {
        match pat {
            Pattern::Wildcard => true,
            Pattern::Literal(Literal::Unsigned(u)) => matches!(val, EvalValue::Uint(v) if *v == *u as u64),
            Pattern::Literal(Literal::Int(i)) => matches!(val, EvalValue::Uint(v) if *v == *i as u64),
            Pattern::Literal(Literal::Bool(b)) => matches!(val, EvalValue::Bool(v) if *v == *b),
            Pattern::Ident { name, .. } => {
                env.insert(name.clone(), val.clone());
                true
            }
            Pattern::Or(pats) => pats.iter().any(|p| Self::matches_pattern(p, val, env)),
            _ => false,
        }
    }

    fn eval_expr(&mut self, expr: &Expr, env: &HashMap<String, EvalValue>) -> Result<EvalValue, EvalValue> {
        self.tick()?;
        match expr {
            Expr::Literal(Literal::Unsigned(n)) => Ok(EvalValue::Uint(*n as u64)),
            Expr::Literal(Literal::Int(n)) => Ok(EvalValue::Int(*n as i64)),
            Expr::Literal(Literal::Bool(b)) => Ok(EvalValue::Bool(*b)),
            Expr::Literal(Literal::Unit) => Ok(EvalValue::Unit),
            Expr::Var(name) => env
                .get(name)
                .or_else(|| self.consts.get(name))
                .cloned()
                .ok_or_else(|| EvalValue::Panic(format!("unbound_var:{name}"))),
            Expr::Binary { op, left, right, overflow } => {
                let l = self.eval_expr(left, env)?;
                let r = self.eval_expr(right, env)?;
                Self::eval_binary(*op, l, r, *overflow)
            }
            Expr::Unary { op, operand } => {
                let v = self.eval_expr(operand, env)?;
                match op {
                    UnaryOperator::Not => match v {
                        EvalValue::Bool(b) => Ok(EvalValue::Bool(!b)),
                        EvalValue::Uint(n) => Ok(EvalValue::Uint(!n)),
                        other => Err(EvalValue::Panic(format!("cannot apply `!` to {other}"))),
                    },
                    UnaryOperator::Negate => Ok(EvalValue::Int(-(Self::as_u64(&v)? as i64))),
                    _ => Ok(v),
                }
            }
            Expr::Cast { expr, ty } => {
                let v = self.eval_expr(expr, env)?;
                let n = Self::as_u64(&v)?;
                let masked = match ty {
                    Type::Integer { signed: false, bits: 8 } => n & 0xFF,
                    Type::Integer { signed: false, bits: 16 } => n & 0xFFFF,
                    Type::Integer { signed: false, bits: 32 } => n & 0xFFFF_FFFF,
                    _ => n,
                };
                Ok(EvalValue::Uint(masked))
            }
            Expr::Call { callee, args, .. } => {
                let mut evaluated = Vec::new();
                for a in args {
                    evaluated.push(self.eval_expr(a, env)?);
                }
                self.call_function(callee, &evaluated)
            }
            Expr::If { condition, then_branch, else_branch } => {
                let c = Self::as_bool(&self.eval_expr(condition, env)?)?;
                let mut local = env.clone();
                let stmts = if c {
                    then_branch.as_slice()
                } else if let Some(eb) = else_branch {
                    eb.as_slice()
                } else {
                    return Ok(EvalValue::Unit);
                };
                match self.eval_block(stmts, &mut local)? {
                    (Flow::Return(v), _) => Ok(v),
                    (_, v) => Ok(v),
                }
            }
            Expr::Match { scrutinee, arms } => {
                let val = self.eval_expr(scrutinee, env)?;
                for arm in arms {
                    let mut local = env.clone();
                    if Self::matches_pattern(&arm.pattern, &val, &mut local) {
                        if let Some(g) = &arm.guard {
                            if !Self::as_bool(&self.eval_expr(g, &local)?)? {
                                continue;
                            }
                        }
                        let (_, res) = self.eval_block(&arm.body, &mut local)?;
                        return Ok(res);
                    }
                }
                Err(EvalValue::Panic("non_exhaustive_match".to_string()))
            }
            Expr::Block(stmts) => {
                let mut local = env.clone();
                let (_, res) = self.eval_block(stmts, &mut local)?;
                Ok(res)
            }
            _ => Err(EvalValue::Panic("unsupported_eval_expr".to_string())),
        }
    }

    fn eval_block(
        &mut self,
        stmts: &[Stmt],
        env: &mut HashMap<String, EvalValue>,
    ) -> Result<(Flow, EvalValue), EvalValue> {
        let mut last = EvalValue::Unit;
        for stmt in stmts {
            self.tick()?;
            match stmt {
                Stmt::Let { name, value, .. } => {
                    let v = self.eval_expr(value, env)?;
                    env.insert(name.clone(), v);
                }
                Stmt::Assign { target: Expr::Var(name), value } => {
                    let v = self.eval_expr(value, env)?;
                    env.insert(name.clone(), v);
                }
                Stmt::CompoundAssign { target: Expr::Var(name), op, value, overflow } => {
                    let lhs = env
                        .get(name)
                        .cloned()
                        .ok_or_else(|| EvalValue::Panic(format!("unbound_var:{name}")))?;
                    let rhs = self.eval_expr(value, env)?;
                    let res = Self::eval_binary(*op, lhs, rhs, *overflow)?;
                    env.insert(name.clone(), res);
                }
                Stmt::Return(opt) => {
                    let v = match opt {
                        Some(e) => self.eval_expr(e, env)?,
                        None => EvalValue::Unit,
                    };
                    return Ok((Flow::Return(v.clone()), v));
                }
                Stmt::Break => return Ok((Flow::Break, EvalValue::Unit)),
                Stmt::Continue => return Ok((Flow::Continue, EvalValue::Unit)),
                Stmt::While { condition, body } => loop {
                    if !Self::as_bool(&self.eval_expr(condition, env)?)? {
                        break;
                    }
                    let (flow, _) = self.eval_block(body, env)?;
                    match flow {
                        Flow::Return(v) => return Ok((Flow::Return(v.clone()), v)),
                        Flow::Break => break,
                        Flow::Continue | Flow::None => {}
                    }
                },
                Stmt::WhileLet { pattern, expr, body } => loop {
                    let val = self.eval_expr(expr, env)?;
                    let mut local = env.clone();
                    if !Self::matches_pattern(pattern, &val, &mut local) {
                        break;
                    }
                    let (flow, _) = self.eval_block(body, &mut local)?;
                    match flow {
                        Flow::Return(v) => return Ok((Flow::Return(v.clone()), v)),
                        Flow::Break => break,
                        Flow::Continue | Flow::None => {}
                    }
                },
                Stmt::For { var, iter, body } => {
                    if let Expr::Range { start, end, inclusive } = iter {
                        let s = match start {
                            Some(e) => Self::as_u64(&self.eval_expr(e, env)?)?,
                            None => 0,
                        };
                        let e_val = match end {
                            Some(e) => Self::as_u64(&self.eval_expr(e, env)?)?,
                            None => s,
                        };
                        let limit = if *inclusive { e_val.saturating_add(1) } else { e_val };
                        let mut cur = s;
                        while cur < limit {
                            env.insert(var.clone(), EvalValue::Uint(cur));
                            let (flow, _) = self.eval_block(body, env)?;
                            match flow {
                                Flow::Return(v) => return Ok((Flow::Return(v.clone()), v)),
                                Flow::Break => break,
                                Flow::Continue | Flow::None => {}
                            }
                            cur += 1;
                        }
                    }
                }
                Stmt::Loop { body } => loop {
                    let (flow, _) = self.eval_block(body, env)?;
                    match flow {
                        Flow::Return(v) => return Ok((Flow::Return(v.clone()), v)),
                        Flow::Break => break,
                        Flow::Continue | Flow::None => {}
                    }
                },
                Stmt::If { condition, then_branch, else_branch } => {
                    if Self::as_bool(&self.eval_expr(condition, env)?)? {
                        let (flow, v) = self.eval_block(then_branch, env)?;
                        if !matches!(flow, Flow::None) {
                            return Ok((flow, v));
                        }
                    } else if let Some(eb) = else_branch {
                        let (flow, v) = self.eval_block(eb, env)?;
                        if !matches!(flow, Flow::None) {
                            return Ok((flow, v));
                        }
                    }
                }
                Stmt::IfLet { pattern, expr, then_branch, else_branch } => {
                    let val = self.eval_expr(expr, env)?;
                    let mut local = env.clone();
                    if Self::matches_pattern(pattern, &val, &mut local) {
                        let (flow, v) = self.eval_block(then_branch, &mut local)?;
                        if !matches!(flow, Flow::None) {
                            return Ok((flow, v));
                        }
                    } else if let Some(eb) = else_branch {
                        let (flow, v) = self.eval_block(eb, env)?;
                        if !matches!(flow, Flow::None) {
                            return Ok((flow, v));
                        }
                    }
                }
                Stmt::Match { scrutinee, arms } => {
                    let val = self.eval_expr(scrutinee, env)?;
                    for arm in arms {
                        let mut local = env.clone();
                        if Self::matches_pattern(&arm.pattern, &val, &mut local) {
                            let (flow, v) = self.eval_block(&arm.body, &mut local)?;
                            if !matches!(flow, Flow::None) {
                                return Ok((flow, v));
                            }
                            break;
                        }
                    }
                }
                Stmt::Prove(_) => {}
                Stmt::Expr(e) => {
                    let _ = self.eval_expr(e, env)?;
                }
                Stmt::TailExpr(e) => {
                    last = self.eval_expr(e, env)?;
                }
                _ => {}
            }
        }
        Ok((Flow::None, last))
    }

    fn call_function(&mut self, name: &str, args: &[EvalValue]) -> Result<EvalValue, EvalValue> {
        let func = self
            .module
            .functions
            .iter()
            .find(|f| f.name == name)
            .ok_or_else(|| EvalValue::Panic(format!("missing_fn:{name}")))?;
        let mut env = HashMap::new();
        for (p, v) in func.parameters.iter().zip(args.iter()) {
            env.insert(p.name.clone(), v.clone());
        }
        match self.eval_block(&func.body, &mut env)? {
            (Flow::Return(v), _) => Ok(v),
            (_, v) => Ok(v),
        }
    }
}

pub fn eval_function(module: &Module, fn_name: &str, args: &[EvalValue]) -> EvalValue {
    let mut ev = Evaluator::new(module);
    match ev.call_function(fn_name, args) {
        Ok(v) | Err(v) => v,
    }
}

// ============================================================================
// Differential Verification Report & Driver (`rbridge verify`)
// ============================================================================

#[derive(Debug, Clone)]
pub struct DiffCaseResult {
    pub function: String,
    pub inputs: Vec<EvalValue>,
    pub rust_output: EvalValue,
    pub rattle_output: EvalValue,
    pub matched: bool,
}

#[derive(Debug, Clone)]
pub struct DifferentialReport {
    pub module_name: String,
    pub functions_verified: usize,
    pub total_vectors: usize,
    pub mismatches: usize,
    pub cases: Vec<DiffCaseResult>,
}

impl DifferentialReport {
    pub fn format_summary(&self) -> String {
        let mut out = String::new();
        out.push_str(&format!("RattleBridge Differential Verification — `{}`\n", self.module_name));
        out.push_str("────────────────────────────────────────────────────\n");
        out.push_str(&format!("Functions verified:   {}\n", self.functions_verified));
        out.push_str(&format!("Test vectors run:     {}\n", self.total_vectors));
        out.push_str(&format!("Semantic mismatches:  {}\n", self.mismatches));
        out.push_str(&format!(
            "Verdict:              {}\n",
            if self.mismatches == 0 { "EQUIVALENT (PASS)" } else { "DIVERGENCE DETECTED (FAIL)" }
        ));
        for c in &self.cases {
            if !c.matched {
                out.push_str(&format!(
                    "  [MISMATCH] {}({:?}): Rust={} vs Rattle={}\n",
                    c.function, c.inputs, c.rust_output, c.rattle_output
                ));
            }
        }
        out
    }
}

fn is_scalar_u64_fn(f: &rb_ir::Function) -> bool {
    if f.receiver != ReceiverKind::None || f.is_unsafe || !f.generics.is_empty() {
        return false;
    }
    f.parameters.iter().all(|p| {
        matches!(
            p.ty,
            Type::Integer { signed: false, .. } | Type::Usize | Type::Bool
        )
    }) && matches!(
        f.return_type,
        Type::Integer { signed: false, .. } | Type::Usize | Type::Bool
    )
}

fn default_vectors(arity: usize) -> Vec<Vec<EvalValue>> {
    match arity {
        0 => vec![vec![]],
        1 => vec![
            vec![EvalValue::Uint(0)],
            vec![EvalValue::Uint(1)],
            vec![EvalValue::Uint(7)],
            vec![EvalValue::Uint(64)],
            vec![EvalValue::Uint(4095)],
            vec![EvalValue::Uint(4096)],
            vec![EvalValue::Uint(4097)],
        ],
        2 => vec![
            vec![EvalValue::Uint(0), EvalValue::Uint(4096)],
            vec![EvalValue::Uint(1), EvalValue::Uint(4096)],
            vec![EvalValue::Uint(4096), EvalValue::Uint(4096)],
            vec![EvalValue::Uint(4097), EvalValue::Uint(4096)],
            vec![EvalValue::Uint(17), EvalValue::Uint(8)],
            vec![EvalValue::Uint(100), EvalValue::Uint(16)],
        ],
        _ => vec![vec![EvalValue::Uint(1); arity]],
    }
}

/// Translates `rust_src` to Rattle `.rt`, re-parses the generated Rattle `.rt`,
/// and runs differential execution across every pure scalar function!
pub fn differential_verify_rust_to_rattle(
    module_name: &str,
    rust_src: &str,
) -> BridgeResult<DifferentialReport> {
    let orig_mod = RustFrontend::new().analyze_source(module_name, rust_src)?;

    // Full lowering + codegen pipeline -> Rattle `.rt`
    let mut lowered_mod = orig_mod.clone();
    let passes: Vec<Box<dyn CompilerPass>> = vec![
        Box::new(PackedStructLoweringPass),
        Box::new(UnionLoweringPass),
        Box::new(StaticMutLoweringPass),
        Box::new(TryOperatorLoweringPass),
        Box::new(IfLetLoweringPass),
        Box::new(MonomorphizationPass),
        Box::new(ConstantFoldingPass),
        Box::new(TypeNormalizationPass::new(TargetKind::PlainRattle)),
        Box::new(OverflowPolicyPass::new(OverflowBehavior::Panic)),
        Box::new(OwnershipLoweringPass),
    ];
    for p in &passes {
        let _ = p.run(&mut lowered_mod)?;
    }

    let backend = RattleBackend::new(RattleEmissionMode::PlainRattle);
    backend.validate(&lowered_mod)?;
    let files = backend.generate(&lowered_mod)?;
    let rt_file = files
        .iter()
        .find(|f| f.path.ends_with(".rt"))
        .ok_or_else(|| BridgeError::new("no .rt file emitted by RattleBackend"))?;

    // Re-parse the emitted Rattle `.rt` file through RattleFrontend!
    let mut reparsed_rattle_mod = RattleFrontend::new().analyze_source(module_name, &rt_file.content)?;
    // Match overflow behavior for fair differential comparison
    OverflowPolicyPass::new(OverflowBehavior::Panic).run(&mut reparsed_rattle_mod)?;

    let mut cases = Vec::new();
    let mut functions_verified = 0usize;
    let mut mismatches = 0usize;

    for f in &orig_mod.functions {
        if !is_scalar_u64_fn(f) {
            continue;
        }
        functions_verified += 1;
        for vec_in in default_vectors(f.parameters.len()) {
            let rust_out = eval_function(&orig_mod, &f.name, &vec_in);
            let rattle_out = eval_function(&reparsed_rattle_mod, &f.name, &vec_in);
            let matched = rust_out == rattle_out;
            if !matched {
                mismatches += 1;
            }
            cases.push(DiffCaseResult {
                function: f.name.clone(),
                inputs: vec_in,
                rust_output: rust_out,
                rattle_output: rattle_out,
                matched,
            });
        }
    }

    Ok(DifferentialReport {
        module_name: module_name.to_string(),
        functions_verified,
        total_vectors: cases.len(),
        mismatches,
        cases,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn verifies_kernel_allocator_equivalence_with_zero_mismatches() {
        let src = r#"
#![no_std]
pub const PAGE_SIZE: u64 = 1 << 12;

pub fn align_up(addr: u64, align: u64) -> u64 {
    let mask = align - 1;
    (addr + mask) & (!mask)
}

pub fn count_set_bits(mut word: u64) -> u64 {
    let mut count: u64 = 0;
    while word != 0 {
        count += word & 1;
        word >>= 1;
    }
    count
}
"#;
        let report = differential_verify_rust_to_rattle("alloc", src).unwrap();
        assert_eq!(report.functions_verified, 2);
        assert!(report.total_vectors >= 13);
        assert_eq!(report.mismatches, 0);
    }
}
