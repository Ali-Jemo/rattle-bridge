//! Native Rattle Backend (`rb-backend-rattle`) v1.3.0
//!
//! Generates real, build-ready Anthropic Rattle projects (`BUILD.bazel`, `src/lib.rt` or
//! `src/main.rt`, plus `specs/Lib.antt` and `proofs/Lib.antt`) from unified RBIR,
//! supporting generics, traits, impl blocks, match/patterns, for/ranges, closures, and `?`.

use rb_core::{Backend, BridgeError, BridgeResult, GeneratedFile};
use rb_ir::{
    format_generics, BinaryOperator, Expr, Function, Literal, MatchArm, Module, Mutability,
    OverflowBehavior, ReprKind, Stmt, UnaryOperator, Visibility,
};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum RattleEmissionMode {
    RustDialect,
    PlainRattle,
}

pub struct RattleBackend {
    pub mode: RattleEmissionMode,
}

impl RattleBackend {
    pub fn new(mode: RattleEmissionMode) -> Self {
        Self { mode }
    }

    fn emit_repr(repr: ReprKind) -> Option<String> {
        match repr {
            ReprKind::Default => None,
            ReprKind::C => Some("#[repr(C)]".to_string()),
            ReprKind::Packed => Some("#[repr(C)] // lowered from packed".to_string()),
            ReprKind::Transparent => Some("#[repr(transparent)]".to_string()),
            ReprKind::Int(bits, false) => Some(format!("#[repr(u{bits})]")),
            ReprKind::Int(bits, true) => Some(format!("#[repr(i{bits})]")),
        }
    }

    fn emit_match_arm(&self, arm: &MatchArm, indent: usize) -> String {
        let pad = "    ".repeat(indent);
        let guard = arm
            .guard
            .as_ref()
            .map(|g| format!(" if {}", self.emit_expr(g)))
            .unwrap_or_default();
        if arm.body.len() == 1 {
            if let Stmt::TailExpr(e) = &arm.body[0] {
                return format!(
                    "{pad}{}{guard} => {},\n",
                    arm.pattern.format_rust_like(),
                    self.emit_expr(e)
                );
            }
        }
        let mut out = format!("{pad}{}{guard} => {{\n", arm.pattern.format_rust_like());
        for s in &arm.body {
            out.push_str(&self.emit_stmt(s, indent + 1));
        }
        out.push_str(&format!("{pad}}},\n"));
        out
    }

    fn emit_expr(&self, expr: &Expr) -> String {
        match expr {
            Expr::Literal(lit) => match lit {
                Literal::Int(v) => v.to_string(),
                Literal::Unsigned(v) => v.to_string(),
                Literal::Bool(b) => b.to_string(),
                Literal::Char(c) => format!("'{c}'"),
                Literal::Str(s) => format!("{s:?}"),
                Literal::Unit => "()".to_string(),
            },
            Expr::Var(v) => v.clone(),
            Expr::Path(segs) => segs.join("::"),
            Expr::Binary { op, left, right, overflow } => {
                let l = self.emit_expr(left);
                let r = self.emit_expr(right);
                if *overflow == OverflowBehavior::Wrapping && op.is_overflow_sensitive() {
                    let method = match op {
                        BinaryOperator::Add => Some("wrapping_add"),
                        BinaryOperator::Subtract => Some("wrapping_sub"),
                        BinaryOperator::Multiply => Some("wrapping_mul"),
                        _ => None,
                    };
                    if let Some(m) = method {
                        return format!("({l}).{m}({r})");
                    }
                }
                format!("({l} {} {r})", op.symbol())
            }
            Expr::Unary { op, operand } => {
                let inner = self.emit_expr(operand);
                match op {
                    UnaryOperator::Negate => format!("(-{inner})"),
                    UnaryOperator::Not => format!("(!{inner})"),
                    UnaryOperator::Deref => format!("(*{inner})"),
                    UnaryOperator::Ref => format!("(&{inner})"),
                    UnaryOperator::RefMut => format!("(&mut {inner})"),
                }
            }
            Expr::Cast { expr, ty } => {
                format!("({} as {})", self.emit_expr(expr), ty.format_rust_like())
            }
            Expr::Try(inner) => format!("{}?", self.emit_expr(inner)),
            Expr::Range { start, end, inclusive } => {
                let s = start.as_ref().map(|e| self.emit_expr(e)).unwrap_or_default();
                let e = end.as_ref().map(|e| self.emit_expr(e)).unwrap_or_default();
                let op = if *inclusive { "..=" } else { ".." };
                format!("{s}{op}{e}")
            }
            Expr::Closure { params, body } => {
                let ps: Vec<String> = params
                    .iter()
                    .map(|(n, ty)| match ty {
                        Some(t) => format!("{n}: {}", t.format_rust_like()),
                        None => n.clone(),
                    })
                    .collect();
                format!("|{}| {}", ps.join(", "), self.emit_expr(body))
            }
            Expr::Call { callee, type_args, args } => {
                let rendered: Vec<String> = args.iter().map(|a| self.emit_expr(a)).collect();
                if type_args.is_empty() {
                    format!("{callee}({})", rendered.join(", "))
                } else {
                    let targs: Vec<String> = type_args.iter().map(|t| t.format_rust_like()).collect();
                    format!("{callee}::<{}>({})", targs.join(", "), rendered.join(", "))
                }
            }
            Expr::MacroCall { name, raw_args } => format!("{name}!({raw_args})"),
            Expr::MethodCall { receiver, method, args } => {
                let rendered: Vec<String> = args.iter().map(|a| self.emit_expr(a)).collect();
                format!("{}.{method}({})", self.emit_expr(receiver), rendered.join(", "))
            }
            Expr::Field { base, field } => format!("{}.{field}", self.emit_expr(base)),
            Expr::Index { base, index } => {
                format!("{}[{}]", self.emit_expr(base), self.emit_expr(index))
            }
            Expr::StructInit { name, fields } => {
                let rendered: Vec<String> = fields
                    .iter()
                    .map(|(k, v)| format!("{k}: {}", self.emit_expr(v)))
                    .collect();
                format!("{name} {{ {} }}", rendered.join(", "))
            }
            Expr::ArrayInit(items) => {
                let rendered: Vec<String> = items.iter().map(|e| self.emit_expr(e)).collect();
                format!("[{}]", rendered.join(", "))
            }
            Expr::ArrayRepeat { value, count } => {
                format!("[{}; {}]", self.emit_expr(value), count)
            }
            Expr::Tuple(items) => {
                let rendered: Vec<String> = items.iter().map(|e| self.emit_expr(e)).collect();
                format!("({})", rendered.join(", "))
            }
            Expr::If { condition, then_branch, else_branch } => {
                let mut out = format!("if {} {{\n", self.emit_expr(condition));
                for s in then_branch {
                    out.push_str(&self.emit_stmt(s, 2));
                }
                out.push_str("    }");
                if let Some(eb) = else_branch {
                    out.push_str(" else {\n");
                    for s in eb {
                        out.push_str(&self.emit_stmt(s, 2));
                    }
                    out.push_str("    }");
                }
                out
            }
            Expr::Match { scrutinee, arms } => {
                let mut out = format!("match {} {{\n", self.emit_expr(scrutinee));
                for arm in arms {
                    out.push_str(&self.emit_match_arm(arm, 2));
                }
                out.push_str("    }");
                out
            }
            Expr::Block(stmts) => {
                let mut out = String::from("{\n");
                for s in stmts {
                    out.push_str(&self.emit_stmt(s, 2));
                }
                out.push_str("    }");
                out
            }
            Expr::UnsafeBlock(stmts) => {
                let mut out = String::from("unsafe {\n");
                for s in stmts {
                    out.push_str(&self.emit_stmt(s, 2));
                }
                out.push_str("    }");
                out
            }
        }
    }

    fn emit_stmt(&self, stmt: &Stmt, indent: usize) -> String {
        let pad = "    ".repeat(indent);
        match stmt {
            Stmt::Let { name, mutable, ty, value } => {
                let m = if *mutable { "mut " } else { "" };
                let t = ty
                    .as_ref()
                    .map(|t| format!(": {}", t.format_rust_like()))
                    .unwrap_or_default();
                format!("{pad}let {m}{name}{t} = {};\n", self.emit_expr(value))
            }
            Stmt::Assign { target, value } => {
                format!("{pad}{} = {};\n", self.emit_expr(target), self.emit_expr(value))
            }
            Stmt::CompoundAssign { target, op, value, overflow } => {
                if *overflow == OverflowBehavior::Wrapping
                    && matches!(
                        op,
                        BinaryOperator::Add | BinaryOperator::Subtract | BinaryOperator::Multiply
                    )
                {
                    let lhs = self.emit_expr(target);
                    let rhs = self.emit_expr(value);
                    let m = match op {
                        BinaryOperator::Add => "wrapping_add",
                        BinaryOperator::Subtract => "wrapping_sub",
                        _ => "wrapping_mul",
                    };
                    format!("{pad}{lhs} = ({lhs}).{m}({rhs});\n")
                } else {
                    format!(
                        "{pad}{} {}= {};\n",
                        self.emit_expr(target),
                        op.symbol(),
                        self.emit_expr(value)
                    )
                }
            }
            Stmt::Return(Some(e)) => format!("{pad}return {};\n", self.emit_expr(e)),
            Stmt::Return(None) => format!("{pad}return;\n"),
            Stmt::While { condition, body } => {
                let mut out = format!("{pad}while {} {{\n", self.emit_expr(condition));
                for s in body {
                    out.push_str(&self.emit_stmt(s, indent + 1));
                }
                out.push_str(&format!("{pad}}}\n"));
                out
            }
            Stmt::WhileLet { pattern, expr, body } => {
                let mut out = format!(
                    "{pad}while let {} = {} {{\n",
                    pattern.format_rust_like(),
                    self.emit_expr(expr)
                );
                for s in body {
                    out.push_str(&self.emit_stmt(s, indent + 1));
                }
                out.push_str(&format!("{pad}}}\n"));
                out
            }
            Stmt::For { var, iter, body } => {
                let mut out = format!("{pad}for {var} in {} {{\n", self.emit_expr(iter));
                for s in body {
                    out.push_str(&self.emit_stmt(s, indent + 1));
                }
                out.push_str(&format!("{pad}}}\n"));
                out
            }
            Stmt::Loop { body } => {
                let mut out = format!("{pad}loop {{\n");
                for s in body {
                    out.push_str(&self.emit_stmt(s, indent + 1));
                }
                out.push_str(&format!("{pad}}}\n"));
                out
            }
            Stmt::Break => format!("{pad}break;\n"),
            Stmt::Continue => format!("{pad}continue;\n"),
            Stmt::If { condition, then_branch, else_branch } => {
                let mut out = format!("{pad}if {} {{\n", self.emit_expr(condition));
                for s in then_branch {
                    out.push_str(&self.emit_stmt(s, indent + 1));
                }
                out.push_str(&format!("{pad}}}"));
                if let Some(eb) = else_branch {
                    out.push_str(" else {\n");
                    for s in eb {
                        out.push_str(&self.emit_stmt(s, indent + 1));
                    }
                    out.push_str(&format!("{pad}}}"));
                }
                out.push('\n');
                out
            }
            Stmt::IfLet { pattern, expr, then_branch, else_branch } => {
                let mut out = format!(
                    "{pad}if let {} = {} {{\n",
                    pattern.format_rust_like(),
                    self.emit_expr(expr)
                );
                for s in then_branch {
                    out.push_str(&self.emit_stmt(s, indent + 1));
                }
                out.push_str(&format!("{pad}}}"));
                if let Some(eb) = else_branch {
                    out.push_str(" else {\n");
                    for s in eb {
                        out.push_str(&self.emit_stmt(s, indent + 1));
                    }
                    out.push_str(&format!("{pad}}}"));
                }
                out.push('\n');
                out
            }
            Stmt::Match { scrutinee, arms } => {
                let mut out = format!("{pad}match {} {{\n", self.emit_expr(scrutinee));
                for arm in arms {
                    out.push_str(&self.emit_match_arm(arm, indent + 1));
                }
                out.push_str(&format!("{pad}}}\n"));
                out
            }
            Stmt::Prove(prop) => {
                if self.mode == RattleEmissionMode::PlainRattle {
                    format!("{pad}prove! {{ {prop} }};\n")
                } else {
                    format!("{pad}// [rbridge] prove! {{ {prop} }}\n")
                }
            }
            Stmt::Expr(e) => format!("{pad}{};\n", self.emit_expr(e)),
            Stmt::TailExpr(e) => format!("{pad}{}\n", self.emit_expr(e)),
        }
    }

    fn emit_function(&self, func: &Function, indent: usize, proven_ensures: &[String]) -> String {
        let pad = "    ".repeat(indent);
        let mut out = String::new();
        if self.mode == RattleEmissionMode::PlainRattle {
            if func.contracts.is_total {
                out.push_str(&format!("{pad}#[total]\n"));
            } else if func.contracts.never_panics {
                out.push_str(&format!("{pad}#[never_panics]\n"));
            }
            if func.contracts.unconfined {
                out.push_str(&format!("{pad}#[unconfined]\n"));
            }
        }
        if func.is_no_mangle {
            out.push_str(&format!("{pad}#[no_mangle]\n"));
        }
        let vis = if func.visibility == Visibility::Public { "pub " } else { "" };
        let ckw = if func.is_const { "const " } else { "" };
        let ukw = if func.is_unsafe { "unsafe " } else { "" };
        let ekw = if func.is_extern_c { "extern \"C\" " } else { "" };
        let mut params = Vec::new();
        if let Some(recv) = func.receiver.format_param() {
            params.push(recv.to_string());
        }
        for p in &func.parameters {
            let m = if p.mutable { "mut " } else { "" };
            params.push(format!("{m}{}: {}", p.name, p.ty.format_rust_like()));
        }
        let ret = if func.return_type == rb_ir::Type::Unit {
            String::new()
        } else {
            format!(" -> {}", func.return_type.format_rust_like())
        };
        out.push_str(&format!(
            "{pad}{vis}{ckw}{ukw}{ekw}fn {}{}({}){ret}",
            func.name,
            format_generics(&func.generics),
            params.join(", ")
        ));

        let auto_ensures: Vec<&String> = if self.mode == RattleEmissionMode::PlainRattle {
            proven_ensures
                .iter()
                .filter(|pe| !func.contracts.ensures.iter().any(|e| e.expression.trim() == pe.trim()))
                .collect()
        } else {
            Vec::new()
        };
        if self.mode == RattleEmissionMode::PlainRattle
            && (!func.contracts.requires.is_empty()
                || !func.contracts.ensures.is_empty()
                || !auto_ensures.is_empty())
        {
            for req in &func.contracts.requires {
                match &req.name {
                    Some(n) => out.push_str(&format!("\n{pad}    requires {n} {{ {} }}", req.expression)),
                    None => out.push_str(&format!("\n{pad}    requires {{ {} }}", req.expression)),
                }
            }
            for ens in &func.contracts.ensures {
                match &ens.name {
                    Some(n) => out.push_str(&format!("\n{pad}    ensures {n} {{ {} }}", ens.expression)),
                    None => out.push_str(&format!("\n{pad}    ensures {{ {} }}", ens.expression)),
                }
            }
            for (idx, pe) in auto_ensures.iter().enumerate() {
                out.push_str(&format!("\n{pad}    ensures rb_proved_{idx} {{ {pe} }}"));
            }
            out.push_str(&format!("\n{pad}{{\n"));
        } else {
            out.push_str(" {\n");
        }

        for stmt in &func.body {
            out.push_str(&self.emit_stmt(stmt, indent + 1));
        }
        out.push_str(&format!("{pad}}}\n\n"));
        out
    }

    pub fn emit_source(&self, module: &Module) -> String {
        let cert = if self.mode == RattleEmissionMode::PlainRattle {
            Some(rb_analysis::analyze_module(module))
        } else {
            None
        };
        self.emit_source_with_cert(module, cert.as_ref())
    }

    pub fn emit_source_with_cert(
        &self,
        module: &Module,
        proven_cert: Option<&rb_analysis::VerificationCertificate>,
    ) -> String {
        let lookup_ensures = |key: &str| -> Vec<String> {
            proven_cert
                .and_then(|c| c.functions.iter().find(|f| f.name == key))
                .map(|f| f.synthesized_ensures.clone())
                .unwrap_or_default()
        };
        let mut out = String::new();
        out.push_str("// Generated by RattleBridge (rbridge) v1.3.0\n");
        out.push_str("// Target: Anthropic Rattle (anthropics/rattle)\n\n");

        if self.mode == RattleEmissionMode::RustDialect {
            out.push_str("#![dialect(Rust)]\n\n");
        }

        for (vis, sub) in &module.submodules {
            let v = if *vis == Visibility::Public { "pub " } else { "" };
            out.push_str(&format!("{v}mod {sub};\n"));
        }
        if !module.submodules.is_empty() {
            out.push('\n');
        }

        for imp in &module.imports {
            if !imp.contains("core::arch") {
                out.push_str(&format!("use {imp};\n"));
            }
        }
        if !module.imports.is_empty() {
            out.push('\n');
        }

        for ta in &module.type_aliases {
            let vis = if ta.visibility == Visibility::Public { "pub " } else { "" };
            out.push_str(&format!(
                "{vis}type {}{} = {};\n",
                ta.name,
                format_generics(&ta.generics),
                ta.target.format_rust_like()
            ));
        }
        if !module.type_aliases.is_empty() {
            out.push('\n');
        }

        for c in &module.consts {
            let vis = if c.visibility == Visibility::Public { "pub " } else { "" };
            out.push_str(&format!(
                "{vis}const {}: {} = {};\n",
                c.name,
                c.ty.format_rust_like(),
                self.emit_expr(&c.value)
            ));
        }
        for st in &module.statics {
            let vis = if st.visibility == Visibility::Public { "pub " } else { "" };
            if st.mutability == Mutability::Mutable {
                out.push_str("// [rbridge] WARNING: `static mut` lowered/placeholder\n");
            }
            out.push_str(&format!(
                "{vis}static {}: {} = {};\n",
                st.name,
                st.ty.format_rust_like(),
                self.emit_expr(&st.value)
            ));
        }
        if !module.consts.is_empty() || !module.statics.is_empty() {
            out.push('\n');
        }

        for s in &module.structs {
            if let Some(r) = Self::emit_repr(s.repr) {
                out.push_str(&format!("{r}\n"));
            }
            if !s.derives.is_empty() {
                out.push_str(&format!("#[derive({})]\n", s.derives.join(", ")));
            }
            let vis = if s.visibility == Visibility::Public { "pub " } else { "" };
            if s.is_tuple {
                let elems: Vec<String> = s
                    .fields
                    .iter()
                    .map(|f| {
                        let fv = if f.visibility == Visibility::Public { "pub " } else { "" };
                        format!("{fv}{}", f.ty.format_rust_like())
                    })
                    .collect();
                out.push_str(&format!(
                    "{vis}struct {}{}({});\n\n",
                    s.name,
                    format_generics(&s.generics),
                    elems.join(", ")
                ));
            } else {
                out.push_str(&format!(
                    "{vis}struct {}{} {{\n",
                    s.name,
                    format_generics(&s.generics)
                ));
                for f in &s.fields {
                    let fvis = if f.visibility == Visibility::Public { "pub " } else { "" };
                    out.push_str(&format!("    {fvis}{}: {},\n", f.name, f.ty.format_rust_like()));
                }
                if self.mode == RattleEmissionMode::PlainRattle {
                    for g in &s.ghost_fields {
                        out.push_str(&format!("    ghost {}: {{ {} }},\n", g.name, g.predicate));
                    }
                }
                out.push_str("}\n\n");
            }
        }

        for e in &module.enums {
            if let Some(r) = Self::emit_repr(e.repr) {
                out.push_str(&format!("{r}\n"));
            }
            if !e.derives.is_empty() {
                out.push_str(&format!("#[derive({})]\n", e.derives.join(", ")));
            }
            let vis = if e.visibility == Visibility::Public { "pub " } else { "" };
            out.push_str(&format!(
                "{vis}enum {}{} {{\n",
                e.name,
                format_generics(&e.generics)
            ));
            for v in &e.variants {
                if !v.fields.is_empty() {
                    let tys: Vec<String> = v.fields.iter().map(|t| t.format_rust_like()).collect();
                    out.push_str(&format!("    {}({}),\n", v.name, tys.join(", ")));
                } else if let Some(d) = v.discriminant {
                    out.push_str(&format!("    {} = {d},\n", v.name));
                } else {
                    out.push_str(&format!("    {},\n", v.name));
                }
            }
            out.push_str("}\n\n");
        }

        for tr in &module.traits {
            let vis = if tr.visibility == Visibility::Public { "pub " } else { "" };
            let sup = if tr.supertraits.is_empty() {
                String::new()
            } else {
                format!(": {}", tr.supertraits.join(" + "))
            };
            out.push_str(&format!(
                "{vis}trait {}{}{sup} {{\n",
                tr.name,
                format_generics(&tr.generics)
            ));
            if self.mode == RattleEmissionMode::PlainRattle {
                for g in &tr.ghost_members {
                    out.push_str(&format!("    ghost {}: {{ {} }};\n", g.name, g.predicate));
                }
            }
            for m in &tr.methods {
                let mut params = Vec::new();
                if let Some(r) = m.receiver.format_param() {
                    params.push(r.to_string());
                }
                for p in &m.parameters {
                    params.push(format!("{}: {}", p.name, p.ty.format_rust_like()));
                }
                let ret = if m.return_type == rb_ir::Type::Unit {
                    String::new()
                } else {
                    format!(" -> {}", m.return_type.format_rust_like())
                };
                out.push_str(&format!("    fn {}({}){ret}", m.name, params.join(", ")));
                if let Some(body) = &m.default_body {
                    out.push_str(" {\n");
                    for s in body {
                        out.push_str(&self.emit_stmt(s, 2));
                    }
                    out.push_str("    }\n");
                } else {
                    out.push_str(";\n");
                }
            }
            out.push_str("}\n\n");
        }

        for imp in &module.impls {
            let gen = format_generics(&imp.generics);
            match &imp.trait_name {
                Some(t) => out.push_str(&format!("impl{gen} {t} for {} {{\n", imp.target_type)),
                None => out.push_str(&format!("impl{gen} {} {{\n", imp.target_type)),
            }
            if self.mode == RattleEmissionMode::PlainRattle {
                for (gname, gval) in &imp.ghost_defs {
                    out.push_str(&format!("    ghost {gname} = {{ {gval} }};\n"));
                }
            }
            for m in &imp.methods {
                let mkey = format!("{}::{}", imp.target_type, m.name);
                out.push_str(&self.emit_function(m, 1, &lookup_ensures(&mkey)));
            }
            out.push_str("}\n\n");
        }

        for func in &module.functions {
            out.push_str(&self.emit_function(func, 0, &lookup_ensures(&func.name)));
        }

        out
    }

    pub fn emit_build_bazel(&self, module: &Module) -> String {
        let rule = if module.is_binary {
            "rattle_binary"
        } else {
            "rattle_library"
        };
        let dep = if module.no_std {
            "\"@rattle//library/core\""
        } else {
            "\"@rattle//library/std\""
        };
        format!(
            "# Generated by RattleBridge (rbridge) v1.3.0\n\
             load(\"@rattle//bazel:rules.bzl\", \"{rule}\")\n\n\
             {rule}(\n\
             \x20   name = \"{name}\",\n\
             \x20   deps = [{dep}],\n\
             )\n",
            name = module.name.replace('-', "_"),
        )
    }

    pub fn emit_module_bazel(&self, module: &Module) -> String {
        format!(
            "# Generated by RattleBridge (rbridge) v1.3.0\n\
             module(name = \"{}\", version = \"0.1.0\")\n",
            module.name.replace('-', "_")
        )
    }

    pub fn emit_specs_lib_antt(&self, module: &Module) -> String {
        format!(
            "-- Generated by RattleBridge (rbridge) v1.3.0\n\
             -- AnTT specification definitions for `{}`\n\
             from RattleGenerated.Prelude use ℕ, List, length, ◌≡◌, ◌≢◌, ◌≤◌, ◌<◌\n",
            module.name
        )
    }

    pub fn emit_proofs_lib_antt(&self, module: &Module) -> String {
        let cert = rb_analysis::analyze_module(module);
        self.emit_proofs_lib_antt_with_cert(module, &cert)
    }

    pub fn emit_proofs_lib_antt_with_cert(
        &self,
        module: &Module,
        cert: &rb_analysis::VerificationCertificate,
    ) -> String {
        let crate_name = module.name.replace('-', "_");
        let mut out = format!(
            "-- Generated by RattleBridge (rbridge) v1.3.0\n\
             -- Formal Certificate SHA-256: {sha}\n\
             -- Statically discharged safety obligations: {dis}/{tot}\n\
             from RattleGenerated.Prelude use ThisTarget\n\
             mod proofs ⦃this_target : ThisTarget⦄ where\n\n\
             pub from Rattle.core.specs.Lemmas.Auto use auto as default_tactic\n\
             use Rattle.{crate_name}.crate.needs as needs\n",
            sha = cert.certificate_sha256,
            dis = cert.discharged_obligations,
            tot = cert.total_obligations,
        );
        let mut emitted = std::collections::HashSet::new();
        for f in &module.functions {
            let fa = cert.functions.iter().find(|x| x.name == f.name);
            let has_declared_contracts =
                !f.contracts.requires.is_empty() || !f.contracts.ensures.is_empty() || f.contracts.is_total;
            if !has_declared_contracts && fa.is_none() {
                continue;
            }
            if !emitted.insert(f.name.clone()) {
                continue;
            }
            let tactic = fa
                .map(|x| x.recommended_tactic.as_str())
                .unwrap_or("grind_qf");
            out.push_str(&format!("\n-- Proof obligation for `{}`\n", f.name));
            for req in &f.contracts.requires {
                out.push_str(&format!("--   requires: {}\n", req.expression));
            }
            for ens in &f.contracts.ensures {
                out.push_str(&format!("--   ensures:  {}\n", ens.expression));
            }
            if let Some(a) = fa {
                if !a.obligations.is_empty() {
                    out.push_str(&format!(
                        "--   discharged: {}/{} obligations\n",
                        a.discharged_count(),
                        a.obligations.len()
                    ));
                }
                for s_ens in &a.synthesized_ensures {
                    out.push_str(&format!("--   proved:   {s_ens}\n"));
                }
            }
            out.push_str(&format!(
                "pub {name} {{𝓁}} : needs.{name}-needs {{𝓁}}\n{name} = record {{\n  returns = λ known. {tactic}\n}}\n",
                name = f.name,
                tactic = tactic,
            ));
        }
        out
    }

    pub fn emit_invariants_antt(&self, module: &Module) -> Option<String> {
        let cert = rb_analysis::analyze_module(module);
        self.emit_invariants_antt_with_cert(module, &cert)
    }

    pub fn emit_invariants_antt_with_cert(
        &self,
        module: &Module,
        cert: &rb_analysis::VerificationCertificate,
    ) -> Option<String> {
        let mut loop_fns = Vec::new();
        for f in &module.functions {
            let has_loop = f
                .body
                .iter()
                .any(|s| matches!(s, Stmt::While { .. } | Stmt::WhileLet { .. } | Stmt::For { .. } | Stmt::Loop { .. }));
            if has_loop {
                loop_fns.push(f.name.clone());
            }
        }
        if loop_fns.is_empty() {
            return None;
        }
        let crate_name = module.name.replace('-', "_");
        let mut out = format!(
            "-- Generated by RattleBridge (rbridge) v1.3.0\n\
             -- Synthesized loop invariants & termination measures for `{crate_name}`\n\
             -- Formal Certificate SHA-256: {sha}\n\
             from RattleGenerated.Prelude use ThisTarget\n\
             mod invariants ⦃this_target : ThisTarget⦄ where\n\n",
            sha = cert.certificate_sha256,
        );
        for name in loop_fns {
            let synth = cert
                .functions
                .iter()
                .find(|x| x.name == name)
                .map(|x| x.loop_invariants.as_slice())
                .unwrap_or(&[]);
            if !synth.is_empty() {
                out.push_str(&format!(
                    "from Rattle.{crate_name}.crate.given use {name}-given\n\
                     abbrev pub {name} {{𝓁}} : {name}-given {{𝓁, _}}\n\
                     {name} = record {{\n"
                ));
                for li in synth {
                    out.push_str(&format!(
                        "  loop-{v} = λ now. {inv};\n  loop-{v}-measure = λ now. {meas};\n",
                        v = li.induction_var,
                        inv = li.invariant_clause,
                        meas = li.measure_expr,
                    ));
                }
                out.push_str("}

");
            } else {
                out.push_str(&format!(
                    "-- from Rattle.{crate_name}.crate.given use {name}-given\n\
                     -- abbrev pub {name} {{𝓁}} : {name}-given {{𝓁, _}}\n\
                     -- {name} = record {{\n\
                     --   loop-i = λ now. ...;\n\
                     --   loop-i-measure = λ now. ...;\n\
                     -- }}\n\n"
                ));
            }
        }
        Some(out)
    }
}

impl Backend for RattleBackend {
    fn name(&self) -> &str {
        "rattle-native-backend"
    }

    fn validate(&self, module: &Module) -> BridgeResult<()> {
        for u in &module.feature_usages {
            if u.feature == "asm_macro" {
                return Err(BridgeError::new(format!(
                    "cannot emit native Rattle: unsupported `asm!` at {}",
                    u.location
                )));
            }
        }
        Ok(())
    }

    fn generate(&self, module: &Module) -> BridgeResult<Vec<GeneratedFile>> {
        let root_file = if module.is_binary {
            "src/main.rt"
        } else {
            "src/lib.rt"
        };
        let shared_cert = if self.mode == RattleEmissionMode::PlainRattle {
            Some(rb_analysis::analyze_module(module))
        } else {
            None
        };
        let mut files = vec![
            GeneratedFile {
                path: "BUILD.bazel".to_string(),
                content: self.emit_build_bazel(module),
            },
            GeneratedFile {
                path: root_file.to_string(),
                content: self.emit_source_with_cert(module, shared_cert.as_ref()),
            },
        ];

        if let Some(cert) = &shared_cert {
            files.push(GeneratedFile {
                path: "specs/Lib.antt".to_string(),
                content: self.emit_specs_lib_antt(module),
            });
            files.push(GeneratedFile {
                path: "proofs/Lib.antt".to_string(),
                content: self.emit_proofs_lib_antt_with_cert(module, cert),
            });
            if let Some(inv) = self.emit_invariants_antt_with_cert(module, cert) {
                files.push(GeneratedFile {
                    path: "proofs/Invariants.antt".to_string(),
                    content: inv,
                });
            }
        }
        files.push(GeneratedFile {
            path: "MODULE.bazel".to_string(),
            content: self.emit_module_bazel(module),
        });
        Ok(files)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use rb_ir::{FunctionContracts, FunctionId, Parameter, ReceiverKind, Type, ValueId};

    #[test]
    fn generates_rattle_bazel_and_rt_source() {
        let mut module = Module {
            name: "allocator".to_string(),
            no_std: true,
            ..Default::default()
        };
        module.functions.push(Function {
            id: FunctionId(0),
            visibility: Visibility::Public,
            name: "align_up".to_string(),
            generics: vec![],
            receiver: ReceiverKind::None,
            is_unsafe: false,
            is_const: false,
            is_extern_c: false,
            is_no_mangle: false,
            parameters: vec![
                Parameter { id: ValueId(0), name: "addr".to_string(), mutable: false, ty: Type::u64() },
                Parameter { id: ValueId(1), name: "align".to_string(), mutable: false, ty: Type::u64() },
            ],
            return_type: Type::u64(),
            contracts: FunctionContracts::default(),
            body: vec![Stmt::TailExpr(Expr::Binary {
                op: BinaryOperator::Add,
                left: Box::new(Expr::Var("addr".to_string())),
                right: Box::new(Expr::Var("align".to_string())),
                overflow: OverflowBehavior::Wrapping,
            })],
            low_ir: None,
        });

        let backend = RattleBackend::new(RattleEmissionMode::PlainRattle);
        let files = backend.generate(&module).unwrap();
        assert_eq!(files.len(), 5);
        assert!(files[0].content.contains("rattle_library"));
        assert!(files[1].content.contains("wrapping_add"));
        assert!(files.iter().any(|f| f.path == "MODULE.bazel"
            && f.content.contains("module(name = \"allocator\"")));
    }

    #[test]
    fn emits_authentic_antt_record_proof_syntax_without_colon_eq() {
        let mut module = Module {
            name: "safe_math".to_string(),
            no_std: true,
            ..Default::default()
        };
        let mut contracts = FunctionContracts::default();
        contracts.is_total = true;
        contracts.ensures.push(rb_ir::ContractClause {
            name: Some("bounded".to_string()),
            expression: "result ≤ a".to_string(),
        });
        module.functions.push(Function {
            id: FunctionId(0),
            visibility: Visibility::Public,
            name: "sat_sub".to_string(),
            generics: vec![],
            receiver: ReceiverKind::None,
            is_unsafe: false,
            is_const: false,
            is_extern_c: false,
            is_no_mangle: false,
            parameters: vec![
                Parameter { id: ValueId(0), name: "a".to_string(), mutable: false, ty: Type::u64() },
                Parameter { id: ValueId(1), name: "b".to_string(), mutable: false, ty: Type::u64() },
            ],
            return_type: Type::u64(),
            contracts,
            body: vec![Stmt::TailExpr(Expr::Var("a".to_string()))],
            low_ir: None,
        });

        let backend = RattleBackend::new(RattleEmissionMode::PlainRattle);
        let proofs = backend.emit_proofs_lib_antt(&module);
        assert!(proofs.contains("pub sat_sub {𝓁} : needs.sat_sub-needs {𝓁}"));
        assert!(proofs.contains("sat_sub = record {"));
        assert!(proofs.contains("returns = λ known. omega") || proofs.contains("returns = λ known. grind_qf"));
        assert!(!proofs.contains(":="), "AnTT does not use := syntax");
    }
}
