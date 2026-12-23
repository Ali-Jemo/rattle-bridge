//! Native `no_std` Rust Backend (`rb-backend-rust`) v0.2.0
//!
//! Reverse direction (`Rattle .rt -> RBIR -> Pure #![no_std] Rust`):
//! - Erases `ghost` struct fields, `ghost` trait members, `impl Model for ...` blocks,
//!   `prove!` statements, and `#[derive(Drop)]`
//! - Emits structured `@rattle_requires` / `@rattle_ensures` / `@rattle_invariant` doc comments
//! - Generates clean, zero-dependency `#![no_std]` Rust ready for Ring-0 OS kernels!

use rb_core::{Backend, BridgeResult, GeneratedFile};
use rb_ir::{
    format_generics, BinaryOperator, Expr, Function, Literal, MatchArm, Module, Mutability,
    OverflowBehavior, ReprKind, Stmt, UnaryOperator, Visibility,
};

pub struct RustBackend {
    pub force_no_std: bool,
}

impl RustBackend {
    pub fn new(force_no_std: bool) -> Self {
        Self { force_no_std }
    }

    fn emit_repr(repr: ReprKind) -> Option<String> {
        match repr {
            ReprKind::Default => None,
            ReprKind::C => Some("#[repr(C)]".to_string()),
            ReprKind::Packed => Some("#[repr(packed)]".to_string()),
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
                let mut out = format!("if {} {{\n", self.emit_expr_top(condition));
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

    fn emit_expr_top(&self, expr: &Expr) -> String {
        let s = self.emit_expr(expr);
        if matches!(expr, Expr::Binary { .. } | Expr::Unary { .. } | Expr::Cast { .. })
            && s.starts_with('(')
            && s.ends_with(')')
        {
            // Strip only a single matching outer pair of parentheses
            let mut depth = 0i32;
            let bytes = s.as_bytes();
            let mut wraps_whole = true;
            for (i, &b) in bytes.iter().enumerate() {
                if b == b'(' { depth += 1; }
                else if b == b')' {
                    depth -= 1;
                    if depth == 0 && i + 1 < bytes.len() {
                        wraps_whole = false;
                        break;
                    }
                }
            }
            if wraps_whole {
                return s[1..s.len() - 1].to_string();
            }
        }
        s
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
                format!("{pad}let {m}{name}{t} = {};\n", self.emit_expr_top(value))
            }
            Stmt::Assign { target, value } => {
                format!("{pad}{} = {};\n", self.emit_expr(target), self.emit_expr_top(value))
            }
            Stmt::CompoundAssign { target, op, value, .. } => {
                format!(
                    "{pad}{} {}= {};\n",
                    self.emit_expr(target),
                    op.symbol(),
                    self.emit_expr_top(value)
                )
            }
            Stmt::Return(Some(e)) => format!("{pad}return {};\n", self.emit_expr_top(e)),
            Stmt::Return(None) => format!("{pad}return;\n"),
            Stmt::While { condition, body } => {
                let mut out = format!("{pad}while {} {{\n", self.emit_expr_top(condition));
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
                let mut out = format!("{pad}if {} {{\n", self.emit_expr_top(condition));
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
            Stmt::Prove(prop) => format!("{pad}// [rattle-erased prove!] {prop}\n"),
            Stmt::Expr(e) => format!("{pad}{};\n", self.emit_expr_top(e)),
            Stmt::TailExpr(e) => format!("{pad}{}\n", self.emit_expr_top(e)),
        }
    }

    fn emit_function(&self, func: &Function, indent: usize) -> String {
        let pad = "    ".repeat(indent);
        let mut out = String::new();
        if func.contracts.is_total {
            out.push_str(&format!(
                "{pad}/// @rattle_property: #[total] (termination + panic-freedom proved in Rattle)\n"
            ));
        } else if func.contracts.never_panics {
            out.push_str(&format!("{pad}/// @rattle_property: #[never_panics]\n"));
        }
        for req in &func.contracts.requires {
            out.push_str(&format!("{pad}/// @rattle_requires: `{}`\n", req.expression));
        }
        for ens in &func.contracts.ensures {
            out.push_str(&format!("{pad}/// @rattle_ensures: `{}`\n", ens.expression));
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
            // Translate Rattle's `&pin mut self` to standard Rust `self: core::pin::Pin<&mut Self>`
            if recv == "&pin mut self" {
                params.push("self: core::pin::Pin<&mut Self>".to_string());
            } else {
                params.push(recv.to_string());
            }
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
            "{pad}{vis}{ckw}{ukw}{ekw}fn {}{}({}){ret} {{\n",
            func.name,
            format_generics(&func.generics),
            params.join(", ")
        ));
        for stmt in &func.body {
            out.push_str(&self.emit_stmt(stmt, indent + 1));
        }
        out.push_str(&format!("{pad}}}\n\n"));
        out
    }

    pub fn emit_source(&self, module: &Module) -> String {
        let mut out = String::new();
        out.push_str("// Generated by RattleBridge (rbridge) v1.3.0\n");
        out.push_str("// Erased from verified Rattle (.rt) -> Pure #![no_std] Rust (Ring-0 kernel ready)\n\n");

        if self.force_no_std || module.no_std {
            out.push_str("#![no_std]\n\n");
        }

        for (vis, sub) in &module.submodules {
            let v = if *vis == Visibility::Public { "pub " } else { "" };
            out.push_str(&format!("{v}mod {sub};\n"));
        }
        if !module.submodules.is_empty() {
            out.push('\n');
        }

        for imp in &module.imports {
            if imp.contains("std::slot") {
                out.push_str("use rattle_core_rs::Slot;\n");
            } else if imp.contains("std::cell::Seen") {
                out.push_str("use rattle_core_rs::Seen;\n");
            } else if imp.contains("std::marker::Model") {
                // Erased ghost marker trait
            } else {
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
            let m = if st.mutability == Mutability::Mutable { "mut " } else { "" };
            out.push_str(&format!(
                "{vis}static {m}{}: {} = {};\n",
                st.name,
                st.ty.format_rust_like(),
                self.emit_expr(&st.value)
            ));
        }
        if !module.consts.is_empty() || !module.statics.is_empty() {
            out.push('\n');
        }

        for s in &module.structs {
            for g in &s.ghost_fields {
                out.push_str(&format!("/// @rattle_invariant `{}`: `{}`\n", g.name, g.predicate));
            }
            if let Some(r) = Self::emit_repr(s.repr) {
                out.push_str(&format!("{r}\n"));
            }
            let rust_derives: Vec<&str> = s
                .derives
                .iter()
                .filter(|d| d.as_str() != "Drop")
                .map(|d| d.as_str())
                .collect();
            if !rust_derives.is_empty() {
                out.push_str(&format!("#[derive({})]\n", rust_derives.join(", ")));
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
                out.push_str("}\n\n");
            }
        }

        for e in &module.enums {
            if let Some(r) = Self::emit_repr(e.repr) {
                out.push_str(&format!("{r}\n"));
            }
            let rust_derives: Vec<&str> = e
                .derives
                .iter()
                .filter(|d| d.as_str() != "Drop")
                .map(|d| d.as_str())
                .collect();
            if !rust_derives.is_empty() {
                out.push_str(&format!("#[derive({})]\n", rust_derives.join(", ")));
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
            for g in &tr.ghost_members {
                out.push_str(&format!("/// @rattle_ghost_member `{}`: `{}`\n", g.name, g.predicate));
            }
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
            // Erase Rattle's ghost `impl Model for ...` completely into comments!
            if imp.trait_name.as_deref() == Some("Model") {
                out.push_str(&format!("// [rattle-erased impl Model for {}]\n", imp.target_type));
                for (gname, gval) in &imp.ghost_defs {
                    out.push_str(&format!("//   ghost {gname} = {{ {gval} }}\n"));
                }
                out.push('\n');
                continue;
            }
            let gen = format_generics(&imp.generics);
            match &imp.trait_name {
                Some(t) => out.push_str(&format!("impl{gen} {t} for {} {{\n", imp.target_type)),
                None => out.push_str(&format!("impl{gen} {} {{\n", imp.target_type)),
            }
            for m in &imp.methods {
                out.push_str(&self.emit_function(m, 1));
            }
            out.push_str("}\n\n");
        }

        for func in &module.functions {
            out.push_str(&self.emit_function(func, 0));
        }

        out
    }

    pub fn emit_cargo_toml(&self, module: &Module) -> String {
        format!(
            "[package]\n\
             name = \"{name}\"\n\
             version = \"0.1.0\"\n\
             edition = \"2021\"\n\n\
             [dependencies]\n\
             # Uncomment if your Rattle module uses Slot<T> or Seen<T>:\n\
             # rattle-core-rs = {{ path = \"../crates/rattle-core-rs\" }}\n",
            name = module.name.replace('_', "-")
        )
    }
}

impl Backend for RustBackend {
    fn name(&self) -> &str {
        "rust-no_std-backend"
    }

    fn validate(&self, _module: &Module) -> BridgeResult<()> {
        Ok(())
    }

    fn generate(&self, module: &Module) -> BridgeResult<Vec<GeneratedFile>> {
        let root_file = if module.is_binary {
            "src/main.rs"
        } else {
            "src/lib.rs"
        };
        Ok(vec![
            GeneratedFile {
                path: "Cargo.toml".to_string(),
                content: self.emit_cargo_toml(module),
            },
            GeneratedFile {
                path: root_file.to_string(),
                content: self.emit_source(module),
            },
        ])
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use rb_ir::{
        ContractClause, FunctionContracts, FunctionId, GhostFieldDef, ImplBlock, ReceiverKind,
        StructDef, Type, TypeId,
    };

    #[test]
    fn erases_ghost_fields_impl_model_and_derive_drop() {
        let mut module = Module {
            name: "verified_ring".to_string(),
            no_std: true,
            ..Default::default()
        };
        module.structs.push(StructDef {
            id: TypeId(0),
            visibility: Visibility::Public,
            name: "Ring".to_string(),
            generics: vec![],
            repr: ReprKind::C,
            derives: vec!["Drop".to_string(), "Debug".to_string()],
            is_tuple: false,
            fields: vec![],
            ghost_fields: vec![GhostFieldDef {
                name: "inv".to_string(),
                predicate: "len <= cap".to_string(),
            }],
        });
        module.impls.push(ImplBlock {
            generics: vec![],
            trait_name: Some("Model".to_string()),
            target_type: "Ring".to_string(),
            ghost_defs: vec![("Value".to_string(), "List ℕ".to_string())],
            methods: vec![],
        });
        module.functions.push(Function {
            id: FunctionId(0),
            visibility: Visibility::Public,
            name: "zero".to_string(),
            generics: vec![],
            receiver: ReceiverKind::None,
            is_unsafe: false,
            is_const: false,
            is_extern_c: false,
            is_no_mangle: false,
            parameters: vec![],
            return_type: Type::u64(),
            contracts: FunctionContracts {
                is_total: true,
                requires: vec![ContractClause { name: None, expression: "true".to_string() }],
                ensures: vec![],
                ..Default::default()
            },
            body: vec![
                Stmt::Prove("0 == 0".to_string()),
                Stmt::TailExpr(Expr::Literal(Literal::Unsigned(0))),
            ],
            low_ir: None,
        });

        let backend = RustBackend::new(true);
        let files = backend.generate(&module).unwrap();
        let src = &files[1].content;
        assert!(src.contains("#![no_std]"));
        assert!(src.contains("#[derive(Debug)]"));
        assert!(!src.contains("#[derive(Drop"));
        assert!(!src.contains("impl Model for Ring {"));
        assert!(src.contains("[rattle-erased impl Model for Ring]"));
    }
}
