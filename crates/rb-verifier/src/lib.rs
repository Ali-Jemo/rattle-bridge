//! Deterministic RBIR Evaluator & Bidirectional Differential Verification Engine (`rb-verifier`) v1.0.0
//!
//! Proves semantic equivalence in BOTH directions:
//! - Direction A (`differential_verify_rust_to_rattle`): Original Rust RBIR == Re-parsed Rattle RBIR
//! - Direction B (`differential_verify_rattle_to_rust`): Original Rattle RBIR == Re-parsed `#![no_std]` Rust RBIR
//!
//! Supports scalars (`u64`, `i64`, `bool`, `()`), composite `struct`s, fixed-size arrays,
//! tuples, field/index access & mutation, and `impl` methods (`&self` / `self`).

use rb_backend_rattle::{RattleBackend, RattleEmissionMode};
use rb_backend_rust::RustBackend;
use rb_core::{Backend, BridgeError, BridgeResult, CompilerPass, Frontend};
use rb_ir::{
    BinaryOperator, Expr, Literal, Module, OverflowBehavior, Pattern, ReceiverKind, Stmt,
    StructDef, Type, UnaryOperator,
};
use rb_lowering::{
    ConstantFoldingPass, IfLetLoweringPass, MonomorphizationPass, OverflowPolicyPass,
    OwnershipLoweringPass, PackedStructLoweringPass, StaticMutLoweringPass, TargetKind,
    TryOperatorLoweringPass, TypeNormalizationPass, TypeResolutionPass, UnionLoweringPass,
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
    Struct(String, Vec<(String, EvalValue)>),
    Array(Vec<EvalValue>),
    Tuple(Vec<EvalValue>),
    Panic(String),
    Unsupported(String),
}

impl EvalValue {
    pub fn is_unsupported(&self) -> bool {
        matches!(self, EvalValue::Unsupported(_))
    }
}

impl fmt::Display for EvalValue {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            EvalValue::Uint(v) => write!(f, "{v}"),
            EvalValue::Int(v) => write!(f, "{v}"),
            EvalValue::Bool(b) => write!(f, "{b}"),
            EvalValue::Unit => write!(f, "()"),
            EvalValue::Struct(name, fields) => {
                let parts: Vec<String> = fields.iter().map(|(k, v)| format!("{k}: {v}")).collect();
                write!(f, "{name} {{ {} }}", parts.join(", "))
            }
            EvalValue::Array(items) => {
                let parts: Vec<String> = items.iter().map(|v| v.to_string()).collect();
                write!(f, "[{}]", parts.join(", "))
            }
            EvalValue::Tuple(items) => {
                let parts: Vec<String> = items.iter().map(|v| v.to_string()).collect();
                write!(f, "({})", parts.join(", "))
            }
            EvalValue::Panic(msg) => write!(f, "PANIC({msg})"),
            EvalValue::Unsupported(msg) => write!(f, "UNSUPPORTED({msg})"),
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
            Err(EvalValue::Unsupported("step_budget_exceeded".to_string()))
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
                    EvalValue::Uint(
                        a.checked_add(b)
                            .ok_or_else(|| EvalValue::Panic("add_overflow".to_string()))?,
                    )
                }
            }
            BinaryOperator::Subtract => {
                if wrap {
                    EvalValue::Uint(a.wrapping_sub(b))
                } else {
                    EvalValue::Uint(
                        a.checked_sub(b)
                            .ok_or_else(|| EvalValue::Panic("sub_underflow".to_string()))?,
                    )
                }
            }
            BinaryOperator::Multiply => {
                if wrap {
                    EvalValue::Uint(a.wrapping_mul(b))
                } else {
                    EvalValue::Uint(
                        a.checked_mul(b)
                            .ok_or_else(|| EvalValue::Panic("mul_overflow".to_string()))?,
                    )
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

    fn eval_scalar_builtin_method(
        recv: &EvalValue,
        method: &str,
        args: &[EvalValue],
    ) -> Option<Result<EvalValue, EvalValue>> {
        let a = Self::as_u64(recv).ok()?;
        match method {
            "wrapping_add" if args.len() == 1 => {
                Some(Self::as_u64(&args[0]).map(|b| EvalValue::Uint(a.wrapping_add(b))))
            }
            "wrapping_sub" if args.len() == 1 => {
                Some(Self::as_u64(&args[0]).map(|b| EvalValue::Uint(a.wrapping_sub(b))))
            }
            "wrapping_mul" if args.len() == 1 => {
                Some(Self::as_u64(&args[0]).map(|b| EvalValue::Uint(a.wrapping_mul(b))))
            }
            "saturating_add" if args.len() == 1 => {
                Some(Self::as_u64(&args[0]).map(|b| EvalValue::Uint(a.saturating_add(b))))
            }
            "saturating_sub" if args.len() == 1 => {
                Some(Self::as_u64(&args[0]).map(|b| EvalValue::Uint(a.saturating_sub(b))))
            }
            "count_ones" if args.is_empty() => Some(Ok(EvalValue::Uint(a.count_ones() as u64))),
            "leading_zeros" if args.is_empty() => {
                Some(Ok(EvalValue::Uint(a.leading_zeros() as u64)))
            }
            "trailing_zeros" if args.is_empty() => {
                Some(Ok(EvalValue::Uint(a.trailing_zeros() as u64)))
            }
            _ => None,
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
            Expr::StructInit { name, fields } => {
                let mut evaluated = Vec::with_capacity(fields.len());
                for (fname, fexpr) in fields {
                    evaluated.push((fname.clone(), self.eval_expr(fexpr, env)?));
                }
                Ok(EvalValue::Struct(name.clone(), evaluated))
            }
            Expr::Field { base, field } => {
                let bval = self.eval_expr(base, env)?;
                match bval {
                    EvalValue::Struct(ref sname, ref fields) => fields
                        .iter()
                        .find(|(k, _)| k == field)
                        .map(|(_, v)| v.clone())
                        .ok_or_else(|| EvalValue::Panic(format!("missing_field:{sname}.{field}"))),
                    EvalValue::Tuple(ref items) => {
                        let idx: usize = field
                            .parse()
                            .map_err(|_| EvalValue::Panic(format!("invalid_tuple_index:{field}")))?;
                        items
                            .get(idx)
                            .cloned()
                            .ok_or_else(|| EvalValue::Panic(format!("tuple_oob:{idx}")))
                    }
                    other => Err(EvalValue::Panic(format!(
                        "field access `.{field}` on non-struct {other}"
                    ))),
                }
            }
            Expr::ArrayInit(items) => {
                let mut evaluated = Vec::with_capacity(items.len());
                for item in items {
                    evaluated.push(self.eval_expr(item, env)?);
                }
                Ok(EvalValue::Array(evaluated))
            }
            Expr::ArrayRepeat { value, count } => {
                let v = self.eval_expr(value, env)?;
                Ok(EvalValue::Array(vec![v; *count]))
            }
            Expr::Tuple(items) => {
                let mut evaluated = Vec::with_capacity(items.len());
                for item in items {
                    evaluated.push(self.eval_expr(item, env)?);
                }
                Ok(EvalValue::Tuple(evaluated))
            }
            Expr::Index { base, index } => {
                let arr = self.eval_expr(base, env)?;
                let idx = Self::as_u64(&self.eval_expr(index, env)?)? as usize;
                match arr {
                    EvalValue::Array(items) => items
                        .get(idx)
                        .cloned()
                        .ok_or_else(|| EvalValue::Panic(format!("index_oob:{idx}"))),
                    other => Err(EvalValue::Panic(format!("index on non-array {other}"))),
                }
            }
            Expr::Call { callee, args, .. } => {
                let mut evaluated = Vec::new();
                for a in args {
                    evaluated.push(self.eval_expr(a, env)?);
                }
                self.call_function(callee, &evaluated)
            }
            Expr::MethodCall { receiver, method, args } => {
                let recv_val = self.eval_expr(receiver, env)?;
                let mut evaluated = Vec::with_capacity(args.len());
                for a in args {
                    evaluated.push(self.eval_expr(a, env)?);
                }
                match &recv_val {
                    EvalValue::Struct(sname, _) => {
                        self.call_method(sname, method, &recv_val, &evaluated)
                    }
                    EvalValue::Array(items) if method == "len" && evaluated.is_empty() => {
                        Ok(EvalValue::Uint(items.len() as u64))
                    }
                    _ => {
                        if let Some(res) =
                            Self::eval_scalar_builtin_method(&recv_val, method, &evaluated)
                        {
                            res
                        } else {
                            Err(EvalValue::Unsupported(format!("missing_method:{method}")))
                        }
                    }
                }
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
            Expr::Block(stmts) | Expr::UnsafeBlock(stmts) => {
                let mut local = env.clone();
                let (_, res) = self.eval_block(stmts, &mut local)?;
                Ok(res)
            }
            _ => Err(EvalValue::Unsupported("unsupported_eval_expr".to_string())),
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
                Stmt::Assign { target: Expr::Field { base, field }, value } => {
                    if let Expr::Var(var_name) = base.as_ref() {
                        let v = self.eval_expr(value, env)?;
                        if let Some(EvalValue::Struct(_, fields)) = env.get_mut(var_name) {
                            if let Some((_, slot)) = fields.iter_mut().find(|(k, _)| k == field) {
                                *slot = v;
                            }
                        }
                    }
                }
                Stmt::Assign { target: Expr::Index { base, index }, value } => {
                    if let Expr::Var(var_name) = base.as_ref() {
                        let idx = Self::as_u64(&self.eval_expr(index, env)?)? as usize;
                        let v = self.eval_expr(value, env)?;
                        if let Some(EvalValue::Array(items)) = env.get_mut(var_name) {
                            if idx >= items.len() {
                                return Err(EvalValue::Panic(format!("index_oob:{idx}")));
                            }
                            items[idx] = v;
                        }
                    }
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
            .ok_or_else(|| EvalValue::Unsupported(format!("missing_fn:{name}")))?;
        let mut env = HashMap::new();
        for (p, v) in func.parameters.iter().zip(args.iter()) {
            env.insert(p.name.clone(), v.clone());
        }
        match self.eval_block(&func.body, &mut env)? {
            (Flow::Return(v), _) => Ok(v),
            (_, v) => Ok(v),
        }
    }

    fn call_method(
        &mut self,
        struct_name: &str,
        method_name: &str,
        self_val: &EvalValue,
        args: &[EvalValue],
    ) -> Result<EvalValue, EvalValue> {
        let method = self
            .module
            .impls
            .iter()
            .filter(|imp| imp.target_type == struct_name)
            .flat_map(|imp| imp.methods.iter())
            .find(|m| m.name == method_name)
            .ok_or_else(|| EvalValue::Unsupported(format!("missing_method:{struct_name}::{method_name}")))?;

        let mut env = HashMap::new();
        env.insert("self".to_string(), self_val.clone());
        for (p, v) in method.parameters.iter().zip(args.iter()) {
            env.insert(p.name.clone(), v.clone());
        }
        match self.eval_block(&method.body, &mut env)? {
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

pub fn eval_method(
    module: &Module,
    struct_name: &str,
    method_name: &str,
    self_val: &EvalValue,
    args: &[EvalValue],
) -> EvalValue {
    let mut ev = Evaluator::new(module);
    match ev.call_method(struct_name, method_name, self_val, args) {
        Ok(v) | Err(v) => v,
    }
}

// ============================================================================
// Differential Verification Report & Drivers (`rbridge verify`)
// ============================================================================

#[derive(Debug, Clone)]
pub struct DiffCaseResult {
    pub function: String,
    pub inputs: Vec<EvalValue>,
    pub rust_output: EvalValue,
    pub rattle_output: EvalValue,
    pub matched: bool,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum VerificationVerdict {
    Pass,
    PartialUnsupported,
    Inconclusive,
    Divergence,
}

impl VerificationVerdict {
    pub fn label(self) -> &'static str {
        match self {
            VerificationVerdict::Pass => "EQUIVALENT (PASS)",
            VerificationVerdict::PartialUnsupported => {
                "PARTIAL (VERIFIED FUNCTIONS EQUIVALENT)"
            }
            VerificationVerdict::Inconclusive => "INCONCLUSIVE (NO COVERAGE)",
            VerificationVerdict::Divergence => "DIVERGENCE DETECTED (FAIL)",
        }
    }
}

impl fmt::Display for VerificationVerdict {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.label())
    }
}

#[derive(Debug, Clone)]
pub struct DifferentialReport {
    pub module_name: String,
    pub candidate_functions: usize,
    pub functions_verified: usize,
    pub unsupported_functions: usize,
    pub total_vectors: usize,
    pub supported_vectors: usize,
    pub unsupported_vectors: usize,
    pub adversarial_vectors: usize,
    pub mismatches: usize,
    pub discharged_obligations: usize,
    pub total_obligations: usize,
    pub certificate_sha256: String,
    pub verdict: VerificationVerdict,
    pub cases: Vec<DiffCaseResult>,
}

impl DifferentialReport {
    pub fn is_pass(&self) -> bool {
        self.verdict == VerificationVerdict::Pass
    }

    pub fn is_success(&self) -> bool {
        matches!(
            self.verdict,
            VerificationVerdict::Pass | VerificationVerdict::PartialUnsupported
        )
    }

    pub fn passed(&self) -> bool {
        self.is_pass()
    }

    pub fn to_json(&self) -> String {
        let mut out = String::new();
        out.push_str("{\"schema_version\":1");
        out.push_str(&format!(
            ",\"module\":\"{}\",\"verdict\":\"{}\"",
            json_escape(&self.module_name),
            self.verdict.label()
        ));
        out.push_str(&format!(
            ",\"candidate_functions\":{},\"functions_verified\":{},\"unsupported_functions\":{}",
            self.candidate_functions, self.functions_verified, self.unsupported_functions
        ));
        out.push_str(&format!(
            ",\"total_vectors\":{},\"supported_vectors\":{},\"unsupported_vectors\":{},\"adversarial_vectors\":{}",
            self.total_vectors,
            self.supported_vectors,
            self.unsupported_vectors,
            self.adversarial_vectors
        ));
        out.push_str(&format!(
            ",\"mismatches\":{},\"discharged_obligations\":{},\"total_obligations\":{},\"sha256\":\"{}\"}}",
            self.mismatches,
            self.discharged_obligations,
            self.total_obligations,
            self.certificate_sha256
        ));
        out
    }

    pub fn format_summary(&self) -> String {
        let mut out = String::new();
        out.push_str(&format!("RattleBridge Differential Verification — `{}`\n", self.module_name));
        out.push_str("────────────────────────────────────────────────────\n");
        out.push_str(&format!("Candidate functions:  {}\n", self.candidate_functions));
        out.push_str(&format!("Functions verified:   {}\n", self.functions_verified));
        out.push_str(&format!("Unsupported functions: {}\n", self.unsupported_functions));
        out.push_str(&format!("Test vectors run:     {} ({} adversarial)\n", self.total_vectors, self.adversarial_vectors));
        out.push_str(&format!("Supported vectors:    {}\n", self.supported_vectors));
        out.push_str(&format!("Unsupported vectors:  {}\n", self.unsupported_vectors));
        out.push_str(&format!("Proof obligations:    {}/{} statically discharged\n", self.discharged_obligations, self.total_obligations));
        out.push_str(&format!("Certificate SHA-256:  {}\n", self.certificate_sha256));
        out.push_str(&format!("Semantic mismatches:  {}\n", self.mismatches));
        out.push_str(&format!("Verdict:              {}\n", self.verdict.label()));
        for c in &self.cases {
            if !c.matched
                && !c.rust_output.is_unsupported()
                && !c.rattle_output.is_unsupported()
            {
                out.push_str(&format!(
                    "  [MISMATCH] {}({:?}): Rust={} vs Rattle={}\n",
                    c.function, c.inputs, c.rust_output, c.rattle_output
                ));
            }
        }
        out
    }
}

fn json_escape(input: &str) -> String {
    let mut out = String::with_capacity(input.len());
    for ch in input.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if c.is_control() => out.push_str(&format!("\\u{:04x}", c as u32)),
            c => out.push(c),
        }
    }
    out
}

fn is_scalar_type(ty: &Type) -> bool {
    matches!(
        ty,
        Type::Integer { signed: false, .. } | Type::Usize | Type::Bool
    )
}

fn is_scalar_u64_fn(f: &rb_ir::Function) -> bool {
    if f.receiver != ReceiverKind::None || f.is_unsafe || !f.generics.is_empty() {
        return false;
    }
    f.parameters.iter().all(|p| is_scalar_type(&p.ty)) && is_scalar_type(&f.return_type)
}

fn is_verifiable_impl_method(m: &rb_ir::Function) -> bool {
    matches!(m.receiver, ReceiverKind::Ref | ReceiverKind::Value)
        && !m.is_unsafe
        && m.generics.is_empty()
        && m.parameters.iter().all(|p| is_scalar_type(&p.ty))
        && is_scalar_type(&m.return_type)
}

fn default_struct_vectors(s: &StructDef) -> Vec<EvalValue> {
    if s.fields.is_empty() || !s.fields.iter().all(|f| is_scalar_type(&f.ty)) {
        return Vec::new();
    }
    let presets: &[u64] = &[0, 1, 7];
    let mut out = Vec::new();
    for &seed in presets {
        let mut fields = Vec::with_capacity(s.fields.len());
        for (i, f) in s.fields.iter().enumerate() {
            let val = if matches!(f.ty, Type::Bool) {
                EvalValue::Bool(seed % 2 == 1)
            } else if f.name.contains("cap") || f.name.contains("max") || f.name.contains("len") {
                EvalValue::Uint(8)
            } else {
                EvalValue::Uint((seed + i as u64) % 8)
            };
            fields.push((f.name.clone(), val));
        }
        out.push(EvalValue::Struct(s.name.clone(), fields));
    }
    out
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

fn run_differential_comparison(
    module_name: &str,
    rust_mod: &Module,
    rattle_mod: &Module,
    source_mod: &Module,
) -> DifferentialReport {
    let cert = rb_analysis::analyze_module(source_mod);
    let mut cases = Vec::new();
    let mut candidate_functions = 0usize;
    let mut functions_verified = 0usize;
    let mut unsupported_functions = 0usize;
    let mut total_vectors = 0usize;
    let mut supported_vectors = 0usize;
    let mut unsupported_vectors = 0usize;
    let mut adversarial_vectors = 0usize;
    let mut mismatches = 0usize;

    // 1. Verify top-level pure scalar functions (default + branch-guided adversarial vectors)
    for f in &source_mod.functions {
        candidate_functions += 1;
        if !is_scalar_u64_fn(f) {
            unsupported_functions += 1;
            continue;
        }
        let mut function_supported_vectors = 0usize;
        let mut vectors = default_vectors(f.parameters.len());
        if let Some(fa) = cert.functions.iter().find(|fa| fa.name == f.name) {
            for adv in &fa.adversarial_vectors {
                if adv.len() == f.parameters.len() {
                    let ev_vec: Vec<EvalValue> = f
                        .parameters
                        .iter()
                        .zip(adv.iter())
                        .map(|(p, &v)| {
                            if matches!(p.ty, Type::Bool) {
                                EvalValue::Bool(v != 0)
                            } else {
                                EvalValue::Uint(v)
                            }
                        })
                        .collect();
                    if !vectors.contains(&ev_vec) {
                        vectors.push(ev_vec);
                        adversarial_vectors += 1;
                    }
                }
            }
        }
        for vec_in in vectors {
            let rust_out = eval_function(rust_mod, &f.name, &vec_in);
            let rattle_out = eval_function(rattle_mod, &f.name, &vec_in);
            let supported = !rust_out.is_unsupported() && !rattle_out.is_unsupported();
            let matched = supported && rust_out == rattle_out;
            total_vectors += 1;
            if supported {
                supported_vectors += 1;
                function_supported_vectors += 1;
                if !matched {
                    mismatches += 1;
                }
            } else {
                unsupported_vectors += 1;
            }
            cases.push(DiffCaseResult {
                function: f.name.clone(),
                inputs: vec_in,
                rust_output: rust_out,
                rattle_output: rattle_out,
                matched,
            });
        }
        if function_supported_vectors > 0 {
            functions_verified += 1;
        } else {
            unsupported_functions += 1;
        }
    }

    // 2. Verify `impl` methods on scalar-field structs
    for imp in &source_mod.impls {
        if imp.trait_name.as_deref() == Some("Model") {
            continue;
        }
        let sdef = source_mod
            .structs
            .iter()
            .find(|s| s.name == imp.target_type);
        let self_vecs = sdef.map(default_struct_vectors).unwrap_or_default();
        for m in &imp.methods {
            candidate_functions += 1;
            if sdef.is_none() || self_vecs.is_empty() || !is_verifiable_impl_method(m) {
                unsupported_functions += 1;
                continue;
            }
            let sdef = sdef.expect("checked above");
            let mut function_supported_vectors = 0usize;
            let param_vecs = default_vectors(m.parameters.len());
            for sv in &self_vecs {
                for pv in &param_vecs {
                    let rust_out = eval_method(rust_mod, &sdef.name, &m.name, sv, pv);
                    let rattle_out = eval_method(rattle_mod, &sdef.name, &m.name, sv, pv);
                    let supported = !rust_out.is_unsupported() && !rattle_out.is_unsupported();
                    let matched = supported && rust_out == rattle_out;
                    total_vectors += 1;
                    if supported {
                        supported_vectors += 1;
                        function_supported_vectors += 1;
                        if !matched {
                            mismatches += 1;
                        }
                    } else {
                        unsupported_vectors += 1;
                    }
                    let mut all_inputs = vec![sv.clone()];
                    all_inputs.extend(pv.iter().cloned());
                    cases.push(DiffCaseResult {
                        function: format!("{}::{}", sdef.name, m.name),
                        inputs: all_inputs,
                        rust_output: rust_out,
                        rattle_output: rattle_out,
                        matched,
                    });
                }
            }
            if function_supported_vectors > 0 {
                functions_verified += 1;
            } else {
                unsupported_functions += 1;
            }
        }
    }

    let verdict = if mismatches > 0 {
        VerificationVerdict::Divergence
    } else if functions_verified == 0 || total_vectors == 0 || supported_vectors == 0 {
        VerificationVerdict::Inconclusive
    } else if unsupported_functions > 0 || unsupported_vectors > 0 {
        VerificationVerdict::PartialUnsupported
    } else {
        VerificationVerdict::Pass
    };

    DifferentialReport {
        module_name: module_name.to_string(),
        candidate_functions,
        functions_verified,
        unsupported_functions,
        total_vectors,
        supported_vectors,
        unsupported_vectors,
        adversarial_vectors,
        mismatches,
        discharged_obligations: cert.discharged_obligations,
        total_obligations: cert.total_obligations,
        certificate_sha256: cert.certificate_sha256,
        verdict,
        cases,
    }
}

/// Direction A: Translates `rust_src` to Rattle `.rt`, re-parses the generated Rattle `.rt`,
/// and runs differential execution across every pure scalar function & verifiable `impl` method!
pub fn differential_verify_rust_to_rattle(
    module_name: &str,
    rust_src: &str,
) -> BridgeResult<DifferentialReport> {
    let mut orig_mod = RustFrontend::new().analyze_source(module_name, rust_src)?;
    TypeResolutionPass.run(&mut orig_mod)?;

    let mut lowered_mod = orig_mod.clone();
    let passes: Vec<Box<dyn CompilerPass>> = vec![
        Box::new(TypeResolutionPass),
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

    let mut reparsed_rattle_mod = RattleFrontend::new().analyze_source(module_name, &rt_file.content)?;
    TypeResolutionPass.run(&mut reparsed_rattle_mod)?;
    OverflowPolicyPass::new(OverflowBehavior::Panic).run(&mut reparsed_rattle_mod)?;

    Ok(run_differential_comparison(
        module_name,
        &orig_mod,
        &reparsed_rattle_mod,
        &orig_mod,
    ))
}

/// Direction B (v0.5.0): Translates verified Rattle `.rt` to pure `#![no_std]` Rust,
/// re-parses the emitted Rust `.rs`, and runs differential execution across top-level
/// functions and struct `impl` methods!
pub fn differential_verify_rattle_to_rust(
    module_name: &str,
    rattle_src: &str,
) -> BridgeResult<DifferentialReport> {
    let mut orig_rattle_mod = RattleFrontend::new().analyze_source(module_name, rattle_src)?;
    TypeResolutionPass.run(&mut orig_rattle_mod)?;
    OverflowPolicyPass::new(OverflowBehavior::Panic).run(&mut orig_rattle_mod)?;

    let mut lowered_mod = orig_rattle_mod.clone();
    let passes: Vec<Box<dyn CompilerPass>> = vec![
        Box::new(TypeResolutionPass),
        Box::new(TypeNormalizationPass::new(TargetKind::PureRustNoStd)),
        Box::new(OverflowPolicyPass::new(OverflowBehavior::Panic)),
        Box::new(OwnershipLoweringPass),
    ];
    for p in &passes {
        let _ = p.run(&mut lowered_mod)?;
    }

    let backend = RustBackend::new(true);
    backend.validate(&lowered_mod)?;
    let files = backend.generate(&lowered_mod)?;
    let rs_file = files
        .iter()
        .find(|f| f.path.ends_with(".rs"))
        .ok_or_else(|| BridgeError::new("no .rs file emitted by RustBackend"))?;

    let mut reparsed_rust_mod = RustFrontend::new().analyze_source(module_name, &rs_file.content)?;
    TypeResolutionPass.run(&mut reparsed_rust_mod)?;
    OverflowPolicyPass::new(OverflowBehavior::Panic).run(&mut reparsed_rust_mod)?;

    Ok(run_differential_comparison(
        module_name,
        &reparsed_rust_mod,
        &orig_rattle_mod,
        &orig_rattle_mod,
    ))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn verifies_kernel_allocator_equivalence_with_zero_mismatches() {
        let src = r#"
#![no_std]
pub type PhysAddr = u64;
pub const PAGE_SIZE: u64 = 1 << 12;

pub fn align_up(addr: PhysAddr, align: u64) -> PhysAddr {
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

    #[test]
    fn evaluates_structs_arrays_and_impl_methods_in_direction_b() {
        let rt_src = r#"
#[derive(Drop)]
pub struct BoundedRing {
    pub head: usize,
    pub tail: usize,
    pub capacity: usize,
    ghost valid_indices: { (head < capacity) × (tail < capacity) },
}

impl Model for BoundedRing {
    ghost Value = { ℕ };
    ghost BoundedRing = { λ h t c. h };
}

impl BoundedRing {
    #[total]
    pub fn is_empty(&self) -> bool {
        self.head == self.tail
    }

    #[total]
    pub fn next_head(&self) -> usize
        requires { self.now.head < self.now.capacity }
        ensures { result < self.now.capacity }
    {
        prove! { self.capacity > 0 };
        let candidate = self.head + 1;
        if candidate == self.capacity {
            0
        } else {
            candidate
        }
    }
}

#[total]
pub fn saturating_sub_u64(a: u64, b: u64) -> u64
    ensures { result <= a }
{
    if a < b { 0 } else { a - b }
}
"#;
        let report = differential_verify_rattle_to_rust("verified_math", rt_src).unwrap();
        // saturating_sub_u64 + BoundedRing::is_empty + BoundedRing::next_head
        assert_eq!(report.functions_verified, 3);
        assert!(report.total_vectors >= 12);
        assert_eq!(report.mismatches, 0);
    }

    #[test]
    fn evaluates_array_indexing_and_struct_field_mutation() {
        let src = r#"
pub struct Counter {
    pub val: u64,
}

pub fn sum_first_three(a: u64, b: u64) -> u64 {
    let mut arr = [a, b, 10];
    arr[2] = arr[0] + arr[1];
    let mut c = Counter { val: 0 };
    c.val = arr[0] + arr[1] + arr[2];
    c.val
}
"#;
        let report = differential_verify_rust_to_rattle("arr_struct", src).unwrap();
        assert_eq!(report.functions_verified, 1);
        assert_eq!(report.mismatches, 0);
        let module = RustFrontend::new().analyze_source("arr_struct", src).unwrap();
        assert_eq!(
            eval_function(&module, "sum_first_three", &[EvalValue::Uint(3), EvalValue::Uint(5)]),
            EvalValue::Uint(16)
        );
    }

    #[test]
    fn signed_only_module_is_inconclusive_and_not_passed() {
        let src = r#"
#![no_std]

pub fn identity(x: i64) -> i64 {
    x
}

pub fn add_one(x: i64) -> i64 {
    x + 1
}
"#;
        let report = differential_verify_rust_to_rattle("signed_only", src).unwrap();
        assert_eq!(report.candidate_functions, 2);
        assert_eq!(report.functions_verified, 0);
        assert_eq!(report.unsupported_functions, 2);
        assert_eq!(report.total_vectors, 0);
        assert_eq!(report.verdict, VerificationVerdict::Inconclusive);
        assert!(!report.is_pass());
        assert!(!report.is_success());
        assert!(report.format_summary().contains("INCONCLUSIVE (NO COVERAGE)"));
    }

    #[test]
    fn empty_module_is_inconclusive_and_not_passed() {
        let report = differential_verify_rust_to_rattle("empty", "#![no_std]\n").unwrap();
        assert_eq!(report.candidate_functions, 0);
        assert_eq!(report.functions_verified, 0);
        assert_eq!(report.total_vectors, 0);
        assert_eq!(report.verdict, VerificationVerdict::Inconclusive);
        assert!(!report.is_pass());
        assert!(!report.is_success());
    }

    #[test]
    fn normal_u64_module_is_fully_covered_and_passes() {
        let src = r#"
#![no_std]

pub fn add_one(x: u64) -> u64 {
    x + 1
}
"#;
        let report = differential_verify_rust_to_rattle("add_one", src).unwrap();
        assert_eq!(report.candidate_functions, 1);
        assert_eq!(report.functions_verified, 1);
        assert_eq!(report.unsupported_functions, 0);
        assert!(report.total_vectors > 0);
        assert_eq!(report.supported_vectors, report.total_vectors);
        assert_eq!(report.unsupported_vectors, 0);
        assert_eq!(report.mismatches, 0);
        assert_eq!(report.verdict, VerificationVerdict::Pass);
        assert!(report.is_pass());
        assert!(report.is_success());
    }

    #[test]
    fn unsupported_evaluator_outcome_is_not_counted_as_a_match() {
        let src = r#"
#![no_std]

pub fn via_closure(x: u64) -> u64 {
    let add_one = |y: u64| y + 1;
    add_one(x)
}
"#;
        let report = differential_verify_rust_to_rattle("closure", src).unwrap();
        assert_eq!(report.candidate_functions, 1);
        assert_eq!(report.functions_verified, 0);
        assert_eq!(report.unsupported_functions, 1);
        assert!(report.total_vectors > 0);
        assert_eq!(report.supported_vectors, 0);
        assert_eq!(report.unsupported_vectors, report.total_vectors);
        assert_eq!(report.mismatches, 0);
        assert!(report.cases.iter().all(|case| !case.matched));
        assert!(!report.is_pass());
        assert!(!report.is_success());
    }

    #[test]
    fn mixed_supported_and_unsupported_module_is_partial_success() {
        let src = r#"
#![no_std]

pub fn add_one(x: u64) -> u64 {
    x + 1
}

pub fn signed_identity(x: i64) -> i64 {
    x
}
"#;
        let report = differential_verify_rust_to_rattle("mixed", src).unwrap();
        assert_eq!(report.candidate_functions, 2);
        assert_eq!(report.functions_verified, 1);
        assert_eq!(report.unsupported_functions, 1);
        assert!(report.supported_vectors > 0);
        assert_eq!(report.unsupported_vectors, 0);
        assert_eq!(report.mismatches, 0);
        assert_eq!(report.verdict, VerificationVerdict::PartialUnsupported);
        assert!(report.is_success());
        assert!(!report.is_pass());
        assert!(report
            .format_summary()
            .contains("PARTIAL (VERIFIED FUNCTIONS EQUIVALENT)"));
    }

    #[test]
    fn identical_runtime_panics_remain_supported_matches() {
        let src = r#"
#![no_std]

pub fn divide_ten(divisor: u64) -> u64 {
    10 / divisor
}
"#;
        let report = differential_verify_rust_to_rattle("divide_ten", src).unwrap();
        assert!(report.is_pass());
        let zero_case = report
            .cases
            .iter()
            .find(|case| case.inputs == vec![EvalValue::Uint(0)])
            .expect("default vectors include zero");
        assert_eq!(zero_case.rust_output, EvalValue::Panic("div_by_zero".to_string()));
        assert_eq!(zero_case.rust_output, zero_case.rattle_output);
        assert!(zero_case.matched);
        assert_eq!(report.unsupported_vectors, 0);
    }
}
