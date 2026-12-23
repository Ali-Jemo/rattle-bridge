//! Rust Frontend for RattleBridge (`rb-rust-frontend`) v0.4.0
//!
//! Full recursive-descent lexer + parser into unified RBIR (`rb_ir::Module`), supporting:
//! - `#![no_std]`, `mod foo;`, `use ...;`, `type Alias<T> = ...;`, `const`, `static` / `static mut`
//! - Generics `<T: Copy + Drop>` on structs, enums, traits, impl blocks, type aliases, and functions
//! - Braced/tuple/unit `struct`, `union`, `enum`, `trait` (incl. Rattle `ghost`), `impl` & `impl Trait for Type`
//! - `extern "C" fn`, `const fn`, `unsafe fn`, method receivers (`&self`, `&mut self`, `&pin mut self`)
//! - `let`/`let mut`, `if`/`if let`, `while`/`while let`, `for &x in iter`, `loop`, `match`, scoped `{ ... }` blocks
//! - Ranges (`..`, `..=`), `?` try-operator, closures (`|x| ...`), turbofish `::<T>`, path macros (`crate::println!`)
//! - Automatic detection of Rattle-incompatible features for downstream lowering & auditing.

use rb_core::{BridgeError, BridgeResult, Frontend};
use rb_ir::{
    lower_to_low_ir, BinaryOperator, ConstDef, ContractClause, EnumDef, EnumVariant, Expr,
    FeatureUsage, FieldDef, Function, FunctionContracts, FunctionId, GenericParam, GhostFieldDef,
    ImplBlock, Literal, MatchArm, Module, Mutability, OverflowBehavior, Parameter, Pattern,
    ReceiverKind, ReprKind, SourceLanguage, StaticDef, Stmt, StructDef, TraitDef, TraitMethodSig,
    Type, TypeAliasDef, TypeId, UnaryOperator, UnionDef, ValueId, Visibility,
};

// ============================================================================
// Lexer
// ============================================================================

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum TokenKind {
    Ident(String),
    Int(u128),
    Str(String),
    Char(char),

    LParen,
    RParen,
    LBrace,
    RBrace,
    LBracket,
    RBracket,
    Semi,
    Comma,
    Colon,
    ColonColon,
    Dot,
    DotDot,
    DotDotEq,
    Arrow,
    FatArrow,
    Hash,
    Bang,
    Question,

    Plus,
    Minus,
    Star,
    Slash,
    Percent,
    Eq,
    EqEq,
    BangEq,
    Lt,
    LtEq,
    Gt,
    GtEq,
    And,
    AndAnd,
    Or,
    OrOr,
    Caret,
    Shl,
    Shr,
    PlusEq,
    MinusEq,
    StarEq,
    SlashEq,
    PercentEq,
    AndEq,
    OrEq,
    CaretEq,
    ShlEq,
    ShrEq,

    Eof,
}

#[derive(Debug, Clone)]
pub struct Token {
    pub kind: TokenKind,
    pub line: usize,
    pub start: usize,
    pub end: usize,
}

pub fn tokenize(src: &str) -> BridgeResult<Vec<Token>> {
    let bytes = src.as_bytes();
    let len = bytes.len();
    let mut i = 0usize;
    let mut line = 1usize;
    let mut tokens = Vec::new();

    while i < len {
        let b = bytes[i];

        if b.is_ascii_whitespace() {
            if b == b'\n' {
                line += 1;
            }
            i += 1;
            continue;
        }

        if b == b'/' && i + 1 < len && bytes[i + 1] == b'/' {
            i += 2;
            while i < len && bytes[i] != b'\n' {
                i += 1;
            }
            continue;
        }

        if b == b'/' && i + 1 < len && bytes[i + 1] == b'*' {
            i += 2;
            let mut depth = 1usize;
            while i < len && depth > 0 {
                if bytes[i] == b'\n' {
                    line += 1;
                }
                if bytes[i] == b'/' && i + 1 < len && bytes[i + 1] == b'*' {
                    depth += 1;
                    i += 2;
                } else if bytes[i] == b'*' && i + 1 < len && bytes[i + 1] == b'/' {
                    depth -= 1;
                    i += 2;
                } else {
                    i += 1;
                }
            }
            continue;
        }

        let start = i;

        if b == b'"' {
            i += 1;
            let mut s = String::new();
            while i < len && bytes[i] != b'"' {
                if bytes[i] == b'\\' && i + 1 < len {
                    i += 1;
                    let esc = match bytes[i] {
                        b'n' => '\n',
                        b'r' => '\r',
                        b't' => '\t',
                        b'\\' => '\\',
                        b'"' => '"',
                        b'0' => '\0',
                        other => other as char,
                    };
                    s.push(esc);
                    i += 1;
                } else {
                    if bytes[i] == b'\n' {
                        line += 1;
                    }
                    s.push(bytes[i] as char);
                    i += 1;
                }
            }
            if i >= len {
                return Err(BridgeError::new(format!("line {line}: unterminated string literal")));
            }
            i += 1;
            tokens.push(Token { kind: TokenKind::Str(s), line, start, end: i });
            continue;
        }

        if b == b'\'' {
            if i + 2 < len && bytes[i + 2] == b'\'' && bytes[i + 1] != b'\\' {
                let ch = bytes[i + 1] as char;
                i += 3;
                tokens.push(Token { kind: TokenKind::Char(ch), line, start, end: i });
                continue;
            }
            if i + 3 < len && bytes[i + 1] == b'\\' && bytes[i + 3] == b'\'' {
                let ch = match bytes[i + 2] {
                    b'n' => '\n',
                    b't' => '\t',
                    b'r' => '\r',
                    b'0' => '\0',
                    other => other as char,
                };
                i += 4;
                tokens.push(Token { kind: TokenKind::Char(ch), line, start, end: i });
                continue;
            }
            // Skip lifetime token like `'a` or `'_`
            i += 1;
            while i < len && (bytes[i].is_ascii_alphanumeric() || bytes[i] == b'_') {
                i += 1;
            }
            continue;
        }

        if b.is_ascii_digit() {
            let mut radix = 10u32;
            if b == b'0' && i + 1 < len {
                match bytes[i + 1] {
                    b'x' | b'X' => { radix = 16; i += 2; }
                    b'b' | b'B' => { radix = 2; i += 2; }
                    b'o' | b'O' => { radix = 8; i += 2; }
                    _ => {}
                }
            }
            let mut digits = String::new();
            while i < len {
                let c = bytes[i] as char;
                if c == '_' {
                    i += 1;
                    continue;
                }
                if c.is_digit(radix) {
                    digits.push(c);
                    i += 1;
                } else {
                    break;
                }
            }
            if i < len && (bytes[i] == b'u' || bytes[i] == b'i') {
                while i < len && (bytes[i].is_ascii_alphanumeric() || bytes[i] == b'_') {
                    i += 1;
                }
            }
            let val = u128::from_str_radix(&digits, radix).map_err(|e| {
                BridgeError::new(format!("line {line}: invalid integer literal `{digits}`: {e}"))
            })?;
            tokens.push(Token { kind: TokenKind::Int(val), line, start, end: i });
            continue;
        }

        if b.is_ascii_alphabetic() || b == b'_' {
            while i < len && (bytes[i].is_ascii_alphanumeric() || bytes[i] == b'_') {
                i += 1;
            }
            let ident = src[start..i].to_string();
            tokens.push(Token { kind: TokenKind::Ident(ident), line, start, end: i });
            continue;
        }

        let rem = &src[i..];
        let (kind, adv) = if rem.starts_with("..=") {
            (TokenKind::DotDotEq, 3)
        } else if rem.starts_with("<<=") {
            (TokenKind::ShlEq, 3)
        } else if rem.starts_with(">>=") {
            (TokenKind::ShrEq, 3)
        } else if rem.starts_with("..") {
            (TokenKind::DotDot, 2)
        } else if rem.starts_with("::") {
            (TokenKind::ColonColon, 2)
        } else if rem.starts_with("->") {
            (TokenKind::Arrow, 2)
        } else if rem.starts_with("=>") {
            (TokenKind::FatArrow, 2)
        } else if rem.starts_with("==") {
            (TokenKind::EqEq, 2)
        } else if rem.starts_with("!=") {
            (TokenKind::BangEq, 2)
        } else if rem.starts_with("<=") {
            (TokenKind::LtEq, 2)
        } else if rem.starts_with(">=") {
            (TokenKind::GtEq, 2)
        } else if rem.starts_with("&&") {
            (TokenKind::AndAnd, 2)
        } else if rem.starts_with("||") {
            (TokenKind::OrOr, 2)
        } else if rem.starts_with("<<") {
            (TokenKind::Shl, 2)
        } else if rem.starts_with(">>") {
            (TokenKind::Shr, 2)
        } else if rem.starts_with("+=") {
            (TokenKind::PlusEq, 2)
        } else if rem.starts_with("-=") {
            (TokenKind::MinusEq, 2)
        } else if rem.starts_with("*=") {
            (TokenKind::StarEq, 2)
        } else if rem.starts_with("/=") {
            (TokenKind::SlashEq, 2)
        } else if rem.starts_with("%=") {
            (TokenKind::PercentEq, 2)
        } else if rem.starts_with("&=") {
            (TokenKind::AndEq, 2)
        } else if rem.starts_with("|=") {
            (TokenKind::OrEq, 2)
        } else if rem.starts_with("^=") {
            (TokenKind::CaretEq, 2)
        } else {
            let single = match b {
                b'(' => TokenKind::LParen,
                b')' => TokenKind::RParen,
                b'{' => TokenKind::LBrace,
                b'}' => TokenKind::RBrace,
                b'[' => TokenKind::LBracket,
                b']' => TokenKind::RBracket,
                b';' => TokenKind::Semi,
                b',' => TokenKind::Comma,
                b':' => TokenKind::Colon,
                b'.' => TokenKind::Dot,
                b'#' => TokenKind::Hash,
                b'!' => TokenKind::Bang,
                b'?' => TokenKind::Question,
                b'+' => TokenKind::Plus,
                b'-' => TokenKind::Minus,
                b'*' => TokenKind::Star,
                b'/' => TokenKind::Slash,
                b'%' => TokenKind::Percent,
                b'=' => TokenKind::Eq,
                b'<' => TokenKind::Lt,
                b'>' => TokenKind::Gt,
                b'&' => TokenKind::And,
                b'|' => TokenKind::Or,
                b'^' => TokenKind::Caret,
                _ => {
                    let ch = rem.chars().next().unwrap_or('?');
                    i += ch.len_utf8();
                    continue;
                }
            };
            (single, 1)
        };
        i += adv;
        tokens.push(Token { kind, line, start, end: i });
    }

    tokens.push(Token { kind: TokenKind::Eof, line, start: len, end: len });
    Ok(tokens)
}

// ============================================================================
// Shared Rust / Rattle Parser v0.2.0
// ============================================================================

#[derive(Debug, Clone, Default)]
struct ParsedAttrs {
    repr: ReprKind,
    derives: Vec<String>,
    is_total: bool,
    never_panics: bool,
    unconfined: bool,
    is_no_mangle: bool,
}

pub struct Parser<'a> {
    src: &'a str,
    tokens: Vec<Token>,
    pos: usize,
    rattle_mode: bool,
    default_overflow: OverflowBehavior,
    next_type_id: u32,
    next_fn_id: u32,
    features: Vec<FeatureUsage>,
}

impl<'a> Parser<'a> {
    pub fn new(src: &'a str, rattle_mode: bool) -> BridgeResult<Self> {
        let tokens = tokenize(src)?;
        Ok(Self {
            src,
            tokens,
            pos: 0,
            rattle_mode,
            default_overflow: if rattle_mode {
                OverflowBehavior::ProofObligation
            } else {
                OverflowBehavior::Panic
            },
            next_type_id: 0,
            next_fn_id: 0,
            features: Vec::new(),
        })
    }

    fn peek(&self) -> &Token {
        &self.tokens[self.pos.min(self.tokens.len() - 1)]
    }

    fn peek_n(&self, offset: usize) -> &Token {
        &self.tokens[(self.pos + offset).min(self.tokens.len() - 1)]
    }

    fn advance(&mut self) -> Token {
        let tok = self.peek().clone();
        if self.pos + 1 < self.tokens.len() {
            self.pos += 1;
        }
        tok
    }

    fn at_eof(&self) -> bool {
        matches!(self.peek().kind, TokenKind::Eof)
    }

    fn check(&self, kind: &TokenKind) -> bool {
        &self.peek().kind == kind
    }

    fn check_kw(&self, kw: &str) -> bool {
        matches!(&self.peek().kind, TokenKind::Ident(s) if s == kw)
    }

    fn eat(&mut self, kind: &TokenKind) -> bool {
        if self.check(kind) {
            self.advance();
            true
        } else {
            false
        }
    }

    fn eat_kw(&mut self, kw: &str) -> bool {
        if self.check_kw(kw) {
            self.advance();
            true
        } else {
            false
        }
    }

    fn expect(&mut self, kind: &TokenKind) -> BridgeResult<Token> {
        if self.check(kind) {
            Ok(self.advance())
        } else {
            let tok = self.peek();
            Err(BridgeError::new(format!(
                "line {}: expected {:?}, found {:?}",
                tok.line, kind, tok.kind
            )))
        }
    }

    fn expect_kw(&mut self, kw: &str) -> BridgeResult<()> {
        if self.eat_kw(kw) {
            Ok(())
        } else {
            let tok = self.peek();
            Err(BridgeError::new(format!(
                "line {}: expected keyword `{kw}`, found {:?}",
                tok.line, tok.kind
            )))
        }
    }

    fn expect_ident(&mut self) -> BridgeResult<String> {
        let tok = self.advance();
        match tok.kind {
            TokenKind::Ident(s) => Ok(s),
            other => Err(BridgeError::new(format!(
                "line {}: expected identifier, found {:?}",
                tok.line, other
            ))),
        }
    }

    fn capture_raw_braced(&mut self) -> BridgeResult<String> {
        let open = self.expect(&TokenKind::LBrace)?;
        let content_start = open.end;
        let mut depth = 1usize;
        let mut content_end = content_start;
        while !self.at_eof() && depth > 0 {
            let tok = self.advance();
            match tok.kind {
                TokenKind::LBrace => depth += 1,
                TokenKind::RBrace => {
                    depth -= 1;
                    if depth == 0 {
                        content_end = tok.start;
                    }
                }
                _ => {}
            }
        }
        if depth != 0 {
            return Err(BridgeError::new(format!("line {}: unclosed brace block", open.line)));
        }
        Ok(self.src[content_start..content_end].trim().to_string())
    }

    fn capture_raw_paren(&mut self) -> BridgeResult<String> {
        let open = self.expect(&TokenKind::LParen)?;
        let content_start = open.end;
        let mut depth = 1usize;
        let mut content_end = content_start;
        while !self.at_eof() && depth > 0 {
            let tok = self.advance();
            match tok.kind {
                TokenKind::LParen => depth += 1,
                TokenKind::RParen => {
                    depth -= 1;
                    if depth == 0 {
                        content_end = tok.start;
                    }
                }
                _ => {}
            }
        }
        Ok(self.src[content_start..content_end].trim().to_string())
    }

    fn capture_raw_bracketed(&mut self) -> BridgeResult<String> {
        let open = self.expect(&TokenKind::LBracket)?;
        let content_start = open.end;
        let mut depth = 1usize;
        let mut content_end = content_start;
        while !self.at_eof() && depth > 0 {
            let tok = self.advance();
            match tok.kind {
                TokenKind::LBracket => depth += 1,
                TokenKind::RBracket => {
                    depth -= 1;
                    if depth == 0 {
                        content_end = tok.start;
                    }
                }
                _ => {}
            }
        }
        Ok(self.src[content_start..content_end].trim().to_string())
    }

    fn parse_visibility(&mut self) -> Visibility {
        if self.eat_kw("pub") {
            if self.check(&TokenKind::LParen) {
                let _ = self.capture_raw_paren();
            }
            Visibility::Public
        } else {
            Visibility::Private
        }
    }

    fn parse_generics(&mut self) -> BridgeResult<Vec<GenericParam>> {
        if !self.eat(&TokenKind::Lt) {
            return Ok(Vec::new());
        }
        let mut params = Vec::new();
        while !self.check(&TokenKind::Gt) && !self.at_eof() {
            // Skip `const N: usize` gracefully as generic param name
            if self.eat_kw("const") {
                let cname = self.expect_ident()?;
                let mut bounds = Vec::new();
                if self.eat(&TokenKind::Colon) {
                    let ty = self.parse_type()?;
                    bounds.push(ty.format_rust_like());
                }
                params.push(GenericParam { name: format!("const {cname}"), bounds });
                if !self.eat(&TokenKind::Comma) {
                    break;
                }
                continue;
            }
            let name = self.expect_ident()?;
            let mut bounds = Vec::new();
            if self.eat(&TokenKind::Colon) {
                loop {
                    let mut bound = String::new();
                    if self.eat(&TokenKind::Question) {
                        bound.push('?');
                    }
                    bound.push_str(&self.expect_ident()?);
                    while self.eat(&TokenKind::ColonColon) {
                        bound.push_str("::");
                        bound.push_str(&self.expect_ident()?);
                    }
                    if self.check(&TokenKind::Lt) {
                        let start = self.peek().start;
                        let mut depth = 0usize;
                        while !self.at_eof() {
                            if self.check(&TokenKind::Shr) {
                                if depth >= 2 {
                                    let t = self.advance();
                                    depth -= 2;
                                    if depth == 0 {
                                        bound.push_str(&self.src[start..t.end]);
                                        break;
                                    }
                                } else {
                                    let end_one = self.tokens[self.pos].start + 1;
                                    self.tokens[self.pos].kind = TokenKind::Gt;
                                    self.tokens[self.pos].start = end_one;
                                    depth = depth.saturating_sub(1);
                                    if depth == 0 {
                                        bound.push_str(&self.src[start..end_one]);
                                        break;
                                    }
                                }
                                continue;
                            }
                            let t = self.advance();
                            if t.kind == TokenKind::Lt {
                                depth += 1;
                            } else if t.kind == TokenKind::Gt {
                                depth -= 1;
                                if depth == 0 {
                                    bound.push_str(&self.src[start..t.end]);
                                    break;
                                }
                            }
                        }
                    }
                    bounds.push(bound);
                    if !self.eat(&TokenKind::Plus) {
                        break;
                    }
                }
            }
            params.push(GenericParam { name, bounds });
            if !self.eat(&TokenKind::Comma) {
                break;
            }
        }
        if self.check(&TokenKind::Shr) {
            self.tokens[self.pos].kind = TokenKind::Gt;
            self.tokens[self.pos].start += 1;
        } else {
            self.expect(&TokenKind::Gt)?;
        }
        Ok(params)
    }

    fn skip_where_clause(&mut self) {
        if self.eat_kw("where") {
            while !self.at_eof()
                && !self.check(&TokenKind::LBrace)
                && !self.check(&TokenKind::Semi)
                && !self.check_kw("requires")
                && !self.check_kw("ensures")
            {
                self.advance();
            }
        }
    }

    pub fn parse_module(&mut self, module_name: &str) -> BridgeResult<Module> {
        let mut module = Module {
            name: module_name.to_string(),
            source_language: Some(if self.rattle_mode {
                SourceLanguage::Rattle
            } else {
                SourceLanguage::Rust
            }),
            ..Default::default()
        };

        while !self.at_eof() {
            if self.check(&TokenKind::Hash) && matches!(self.peek_n(1).kind, TokenKind::Bang) {
                self.advance();
                self.advance();
                let raw = self.capture_raw_bracketed()?;
                if raw == "no_std" {
                    module.no_std = true;
                } else if raw.starts_with("dialect(Rust)") {
                    self.default_overflow = OverflowBehavior::Panic;
                } else if raw.starts_with("dialect(Rattle)") {
                    self.default_overflow = OverflowBehavior::ProofObligation;
                }
                continue;
            }

            let attrs = self.parse_outer_attrs()?;
            let vis = self.parse_visibility();

            if self.eat_kw("mod") {
                let sub = self.expect_ident()?;
                if self.check(&TokenKind::LBrace) {
                    // Inline module: skip braces in v0.2.0 or parse later
                    let _ = self.capture_raw_braced()?;
                } else {
                    self.expect(&TokenKind::Semi)?;
                    module.submodules.push((vis, sub));
                }
            } else if self.eat_kw("use") {
                let start = self.peek().start;
                while !self.at_eof() && !self.check(&TokenKind::Semi) {
                    self.advance();
                }
                let end = self.peek().start;
                self.eat(&TokenKind::Semi);
                let path = self.src[start..end].trim().to_string();
                if path.contains("core::arch") {
                    self.features.push(FeatureUsage {
                        feature: "core_arch".to_string(),
                        location: format!("use {path}"),
                        detail: "core::arch import requires portable fallback or Simd<T,N>".to_string(),
                    });
                }
                module.imports.push(path);
            } else if self.check_kw("type") {
                module.type_aliases.push(self.parse_type_alias(vis)?);
            } else if self.check_kw("struct") {
                module.structs.push(self.parse_struct(vis, attrs)?);
            } else if self.check_kw("enum") {
                module.enums.push(self.parse_enum(vis, attrs)?);
            } else if self.check_kw("trait") {
                module.traits.push(self.parse_trait(vis)?);
            } else if self.check_kw("impl") {
                module.impls.push(self.parse_impl()?);
            } else if self.check_kw("union") {
                module.unions.push(self.parse_union(vis, attrs)?);
            } else if self.check_kw("const") && !self.is_const_fn() {
                module.consts.push(self.parse_const(vis)?);
            } else if self.check_kw("static") {
                module.statics.push(self.parse_static(vis)?);
            } else if self.check_kw("fn")
                || self.check_kw("unsafe")
                || self.check_kw("extern")
                || self.is_const_fn()
            {
                let f = self.parse_function(vis, attrs)?;
                if f.name == "main" {
                    module.is_binary = true;
                }
                module.functions.push(f);
            } else if self.check_kw("ghost") && self.rattle_mode {
                self.advance();
                let _ = self.capture_raw_braced()?;
                self.eat(&TokenKind::Semi);
            } else {
                let tok = self.peek();
                return Err(BridgeError::new(format!(
                    "line {}: unexpected top-level token {:?}",
                    tok.line, tok.kind
                )));
            }
        }

        module.feature_usages = std::mem::take(&mut self.features);
        Ok(module)
    }

    fn is_const_fn(&self) -> bool {
        self.check_kw("const")
            && (matches!(&self.peek_n(1).kind, TokenKind::Ident(s) if s == "fn" || s == "unsafe" || s == "extern"))
    }

    fn parse_type_alias(&mut self, visibility: Visibility) -> BridgeResult<TypeAliasDef> {
        self.expect_kw("type")?;
        let name = self.expect_ident()?;
        let generics = self.parse_generics()?;
        self.expect(&TokenKind::Eq)?;
        let target = self.parse_type()?;
        self.expect(&TokenKind::Semi)?;
        Ok(TypeAliasDef {
            visibility,
            name,
            generics,
            target,
        })
    }

    fn parse_outer_attrs(&mut self) -> BridgeResult<ParsedAttrs> {
        let mut attrs = ParsedAttrs::default();
        while self.check(&TokenKind::Hash) && matches!(self.peek_n(1).kind, TokenKind::LBracket) {
            let line = self.peek().line;
            self.advance();
            let raw = self.capture_raw_bracketed()?;
            if raw == "total" {
                attrs.is_total = true;
            } else if raw == "never_panics" {
                attrs.never_panics = true;
            } else if raw == "unconfined" {
                attrs.unconfined = true;
            } else if raw == "no_mangle" {
                attrs.is_no_mangle = true;
            } else if let Some(inner) = raw.strip_prefix("derive(").and_then(|s| s.strip_suffix(')')) {
                for item in inner.split(',') {
                    let trimmed = item.trim();
                    if !trimmed.is_empty() {
                        attrs.derives.push(trimmed.to_string());
                        if !matches!(
                            trimmed,
                            "Copy" | "Clone" | "Debug" | "PartialEq" | "Eq" | "PartialOrd" | "Ord" | "Hash" | "Default" | "Drop"
                        ) {
                            self.features.push(FeatureUsage {
                                feature: "proc_macros".to_string(),
                                location: format!("line {line}: #[derive({trimmed})]"),
                                detail: "Custom derive requires AOT macro expansion before Rattle compilation".to_string(),
                            });
                        }
                    }
                }
            } else if let Some(inner) = raw.strip_prefix("repr(").and_then(|s| s.strip_suffix(')')) {
                for item in inner.split(',') {
                    match item.trim() {
                        "C" => attrs.repr = ReprKind::C,
                        "packed" => {
                            attrs.repr = ReprKind::Packed;
                            self.features.push(FeatureUsage {
                                feature: "repr_packed".to_string(),
                                location: format!("line {line}: #[repr(packed)]"),
                                detail: "Rattle lacks #[repr(packed)]; lowered to safe byte-array struct".to_string(),
                            });
                        }
                        "transparent" => attrs.repr = ReprKind::Transparent,
                        "u8" => attrs.repr = ReprKind::Int(8, false),
                        "u16" => attrs.repr = ReprKind::Int(16, false),
                        "u32" => attrs.repr = ReprKind::Int(32, false),
                        "u64" => attrs.repr = ReprKind::Int(64, false),
                        "i32" => attrs.repr = ReprKind::Int(32, true),
                        _ => {}
                    }
                }
            }
        }
        Ok(attrs)
    }

    fn parse_struct(&mut self, visibility: Visibility, attrs: ParsedAttrs) -> BridgeResult<StructDef> {
        self.expect_kw("struct")?;
        let name = self.expect_ident()?;
        let generics = self.parse_generics()?;
        self.skip_where_clause();

        if self.eat(&TokenKind::LParen) {
            let mut fields = Vec::new();
            let mut idx = 0usize;
            while !self.check(&TokenKind::RParen) && !self.at_eof() {
                let fvis = self.parse_visibility();
                let fty = self.parse_type()?;
                fields.push(FieldDef {
                    visibility: fvis,
                    name: idx.to_string(),
                    ty: fty,
                });
                idx += 1;
                if !self.eat(&TokenKind::Comma) {
                    break;
                }
            }
            self.expect(&TokenKind::RParen)?;
            self.expect(&TokenKind::Semi)?;
            let id = TypeId(self.next_type_id);
            self.next_type_id += 1;
            return Ok(StructDef {
                id,
                visibility,
                name,
                generics,
                repr: attrs.repr,
                derives: attrs.derives,
                is_tuple: true,
                fields,
                ghost_fields: Vec::new(),
            });
        }

        if self.eat(&TokenKind::Semi) {
            let id = TypeId(self.next_type_id);
            self.next_type_id += 1;
            return Ok(StructDef {
                id,
                visibility,
                name,
                generics,
                repr: attrs.repr,
                derives: attrs.derives,
                is_tuple: false,
                fields: Vec::new(),
                ghost_fields: Vec::new(),
            });
        }

        self.expect(&TokenKind::LBrace)?;
        let mut fields = Vec::new();
        let mut ghost_fields = Vec::new();

        while !self.check(&TokenKind::RBrace) && !self.at_eof() {
            if self.rattle_mode && self.eat_kw("ghost") {
                let gname = self.expect_ident()?;
                self.expect(&TokenKind::Colon)?;
                let pred = self.capture_raw_braced()?;
                ghost_fields.push(GhostFieldDef { name: gname, predicate: pred });
                self.eat(&TokenKind::Comma);
                continue;
            }
            let fvis = self.parse_visibility();
            let fname = self.expect_ident()?;
            self.expect(&TokenKind::Colon)?;
            let fty = self.parse_type()?;
            fields.push(FieldDef { visibility: fvis, name: fname, ty: fty });
            self.eat(&TokenKind::Comma);
        }
        self.expect(&TokenKind::RBrace)?;

        let id = TypeId(self.next_type_id);
        self.next_type_id += 1;
        Ok(StructDef {
            id,
            visibility,
            name,
            generics,
            repr: attrs.repr,
            derives: attrs.derives,
            is_tuple: false,
            fields,
            ghost_fields,
        })
    }

    fn parse_union(&mut self, visibility: Visibility, attrs: ParsedAttrs) -> BridgeResult<UnionDef> {
        let line = self.peek().line;
        self.expect_kw("union")?;
        let name = self.expect_ident()?;
        let generics = self.parse_generics()?;
        self.skip_where_clause();
        self.features.push(FeatureUsage {
            feature: "union_types".to_string(),
            location: format!("line {line}: union {name}"),
            detail: "Rattle lacks `union`; lowered to safe byte-array struct + LE readers/writers".to_string(),
        });
        self.expect(&TokenKind::LBrace)?;
        let mut fields = Vec::new();
        while !self.check(&TokenKind::RBrace) && !self.at_eof() {
            let fvis = self.parse_visibility();
            let fname = self.expect_ident()?;
            self.expect(&TokenKind::Colon)?;
            let fty = self.parse_type()?;
            fields.push(FieldDef { visibility: fvis, name: fname, ty: fty });
            self.eat(&TokenKind::Comma);
        }
        self.expect(&TokenKind::RBrace)?;
        let id = TypeId(self.next_type_id);
        self.next_type_id += 1;
        Ok(UnionDef {
            id,
            visibility,
            name,
            generics,
            repr: attrs.repr,
            derives: attrs.derives,
            fields,
        })
    }

    fn parse_enum(&mut self, visibility: Visibility, attrs: ParsedAttrs) -> BridgeResult<EnumDef> {
        let line = self.peek().line;
        self.expect_kw("enum")?;
        let name = self.expect_ident()?;
        let generics = self.parse_generics()?;
        self.skip_where_clause();
        if attrs.repr == ReprKind::C {
            self.features.push(FeatureUsage {
                feature: "repr_c_enum".to_string(),
                location: format!("line {line}: enum {name}"),
                detail: "Rattle lacks #[repr(C)] on enums; lowered to #[repr(u32)]".to_string(),
            });
        }
        self.expect(&TokenKind::LBrace)?;
        let mut variants = Vec::new();
        while !self.check(&TokenKind::RBrace) && !self.at_eof() {
            let vname = self.expect_ident()?;
            let mut fields = Vec::new();
            let mut discriminant = None;
            if self.eat(&TokenKind::LParen) {
                while !self.check(&TokenKind::RParen) && !self.at_eof() {
                    fields.push(self.parse_type()?);
                    if !self.eat(&TokenKind::Comma) {
                        break;
                    }
                }
                self.expect(&TokenKind::RParen)?;
            } else if self.eat(&TokenKind::Eq) {
                let neg = self.eat(&TokenKind::Minus);
                let tok = self.advance();
                if let TokenKind::Int(v) = tok.kind {
                    let signed = v as i128;
                    discriminant = Some(if neg { -signed } else { signed });
                }
            }
            variants.push(EnumVariant { name: vname, fields, discriminant });
            self.eat(&TokenKind::Comma);
        }
        self.expect(&TokenKind::RBrace)?;

        let id = TypeId(self.next_type_id);
        self.next_type_id += 1;
        Ok(EnumDef {
            id,
            visibility,
            name,
            generics,
            repr: attrs.repr,
            derives: attrs.derives,
            variants,
        })
    }

    fn parse_trait(&mut self, visibility: Visibility) -> BridgeResult<TraitDef> {
        self.expect_kw("trait")?;
        let name = self.expect_ident()?;
        let generics = self.parse_generics()?;
        let mut supertraits = Vec::new();
        if self.eat(&TokenKind::Colon) {
            loop {
                supertraits.push(self.expect_ident()?);
                if !self.eat(&TokenKind::Plus) {
                    break;
                }
            }
        }
        self.skip_where_clause();
        self.expect(&TokenKind::LBrace)?;
        let mut ghost_members = Vec::new();
        let mut methods = Vec::new();

        while !self.check(&TokenKind::RBrace) && !self.at_eof() {
            let attrs = self.parse_outer_attrs()?;
            if self.rattle_mode && self.eat_kw("ghost") {
                let gname = self.expect_ident()?;
                self.expect(&TokenKind::Colon)?;
                let pred = self.capture_raw_braced()?;
                self.eat(&TokenKind::Semi);
                ghost_members.push(GhostFieldDef { name: gname, predicate: pred });
                continue;
            }
            let _ = self.eat_kw("unsafe");
            self.expect_kw("fn")?;
            let mname = self.expect_ident()?;
            let _mgenerics = self.parse_generics()?;
            let (receiver, parameters) = self.parse_param_list()?;
            let return_type = if self.eat(&TokenKind::Arrow) {
                self.parse_type()?
            } else {
                Type::Unit
            };
            self.skip_where_clause();
            let contracts = self.parse_contracts(attrs)?;
            let default_body = if self.check(&TokenKind::LBrace) {
                Some(self.parse_block()?)
            } else {
                self.expect(&TokenKind::Semi)?;
                None
            };
            methods.push(TraitMethodSig {
                name: mname,
                receiver,
                parameters,
                return_type,
                contracts,
                default_body,
            });
        }
        self.expect(&TokenKind::RBrace)?;
        Ok(TraitDef {
            visibility,
            name,
            generics,
            supertraits,
            ghost_members,
            methods,
        })
    }

    fn parse_impl(&mut self) -> BridgeResult<ImplBlock> {
        self.expect_kw("impl")?;
        let generics = self.parse_generics()?;
        let first_ty = self.parse_type()?.format_rust_like();
        let (trait_name, target_type) = if self.eat_kw("for") {
            let target = self.parse_type()?.format_rust_like();
            (Some(first_ty), target)
        } else {
            (None, first_ty)
        };
        self.skip_where_clause();
        self.expect(&TokenKind::LBrace)?;
        let mut ghost_defs = Vec::new();
        let mut methods = Vec::new();

        while !self.check(&TokenKind::RBrace) && !self.at_eof() {
            let attrs = self.parse_outer_attrs()?;
            if self.rattle_mode && self.eat_kw("ghost") {
                let gname = self.expect_ident()?;
                self.expect(&TokenKind::Eq)?;
                let val = self.capture_raw_braced()?;
                self.eat(&TokenKind::Semi);
                ghost_defs.push((gname, val));
                continue;
            }
            let vis = self.parse_visibility();
            let func = self.parse_function(vis, attrs)?;
            methods.push(func);
        }
        self.expect(&TokenKind::RBrace)?;
        Ok(ImplBlock {
            generics,
            trait_name,
            target_type,
            ghost_defs,
            methods,
        })
    }

    fn parse_const(&mut self, visibility: Visibility) -> BridgeResult<ConstDef> {
        self.expect_kw("const")?;
        let name = self.expect_ident()?;
        self.expect(&TokenKind::Colon)?;
        let ty = self.parse_type()?;
        self.expect(&TokenKind::Eq)?;
        let value = self.parse_expr()?;
        self.expect(&TokenKind::Semi)?;
        Ok(ConstDef { visibility, name, ty, value })
    }

    fn parse_static(&mut self, visibility: Visibility) -> BridgeResult<StaticDef> {
        let line = self.peek().line;
        self.expect_kw("static")?;
        let mutability = if self.eat_kw("mut") {
            Mutability::Mutable
        } else {
            Mutability::Immutable
        };
        let name = self.expect_ident()?;
        if mutability == Mutability::Mutable {
            self.features.push(FeatureUsage {
                feature: "static_mut".to_string(),
                location: format!("line {line}: static mut {name}"),
                detail: "Rattle lacks `static mut`; lowered to Atomic/SyncCell".to_string(),
            });
        }
        self.expect(&TokenKind::Colon)?;
        let ty = self.parse_type()?;
        self.expect(&TokenKind::Eq)?;
        let value = self.parse_expr()?;
        self.expect(&TokenKind::Semi)?;
        Ok(StaticDef { visibility, name, mutability, ty, value })
    }

    fn parse_param_list(&mut self) -> BridgeResult<(ReceiverKind, Vec<Parameter>)> {
        self.expect(&TokenKind::LParen)?;
        let mut receiver = ReceiverKind::None;
        let mut parameters = Vec::new();
        let mut next_val = 0u32;

        // Detect optional receiver: `&self`, `&mut self`, `&pin mut self`, `self`, `mut self`
        if self.check(&TokenKind::And) {
            if matches!(&self.peek_n(1).kind, TokenKind::Ident(s) if s == "self") {
                self.advance();
                self.advance();
                receiver = ReceiverKind::Ref;
                self.eat(&TokenKind::Comma);
            } else if matches!(&self.peek_n(1).kind, TokenKind::Ident(s) if s == "mut")
                && matches!(&self.peek_n(2).kind, TokenKind::Ident(s) if s == "self")
            {
                self.advance();
                self.advance();
                self.advance();
                receiver = ReceiverKind::RefMut;
                self.eat(&TokenKind::Comma);
            } else if matches!(&self.peek_n(1).kind, TokenKind::Ident(s) if s == "pin")
                && matches!(&self.peek_n(2).kind, TokenKind::Ident(s) if s == "mut")
                && matches!(&self.peek_n(3).kind, TokenKind::Ident(s) if s == "self")
            {
                self.advance();
                self.advance();
                self.advance();
                self.advance();
                receiver = ReceiverKind::PinRefMut;
                self.eat(&TokenKind::Comma);
            }
        } else if self.check_kw("self") {
            self.advance();
            receiver = ReceiverKind::Value;
            self.eat(&TokenKind::Comma);
        } else if self.check_kw("mut")
            && matches!(&self.peek_n(1).kind, TokenKind::Ident(s) if s == "self")
        {
            self.advance();
            self.advance();
            receiver = ReceiverKind::MutValue;
            self.eat(&TokenKind::Comma);
        }

        while !self.check(&TokenKind::RParen) && !self.at_eof() {
            let mutable = self.eat_kw("mut");
            let pname = self.expect_ident()?;
            self.expect(&TokenKind::Colon)?;
            let pty = self.parse_type()?;
            parameters.push(Parameter {
                id: ValueId(next_val),
                name: pname,
                mutable,
                ty: pty,
            });
            next_val += 1;
            if !self.eat(&TokenKind::Comma) {
                break;
            }
        }
        self.expect(&TokenKind::RParen)?;
        Ok((receiver, parameters))
    }

    fn parse_contracts(&mut self, attrs: ParsedAttrs) -> BridgeResult<FunctionContracts> {
        let mut contracts = FunctionContracts {
            is_total: attrs.is_total,
            never_panics: attrs.never_panics,
            unconfined: attrs.unconfined,
            requires: Vec::new(),
            ensures: Vec::new(),
        };
        if self.rattle_mode {
            loop {
                if self.eat_kw("requires") {
                    let cname = if !self.check(&TokenKind::LBrace) {
                        Some(self.expect_ident()?)
                    } else {
                        None
                    };
                    let expr = self.capture_raw_braced()?;
                    contracts.requires.push(ContractClause { name: cname, expression: expr });
                } else if self.eat_kw("ensures") {
                    let cname = if !self.check(&TokenKind::LBrace) {
                        Some(self.expect_ident()?)
                    } else {
                        None
                    };
                    let expr = self.capture_raw_braced()?;
                    contracts.ensures.push(ContractClause { name: cname, expression: expr });
                } else {
                    break;
                }
            }
        }
        Ok(contracts)
    }

    fn parse_function(&mut self, visibility: Visibility, attrs: ParsedAttrs) -> BridgeResult<Function> {
        let is_const = self.eat_kw("const");
        let is_unsafe = self.eat_kw("unsafe");
        let mut is_extern_c = false;
        if self.eat_kw("extern") {
            is_extern_c = true;
            if matches!(self.peek().kind, TokenKind::Str(_)) {
                self.advance();
            }
        }
        self.expect_kw("fn")?;
        let name = self.expect_ident()?;
        let generics = self.parse_generics()?;
        let (receiver, parameters) = self.parse_param_list()?;

        let return_type = if self.eat(&TokenKind::Arrow) {
            self.parse_type()?
        } else {
            Type::Unit
        };

        self.skip_where_clause();
        let is_no_mangle = attrs.is_no_mangle;
        let contracts = self.parse_contracts(attrs)?;
        let body = self.parse_block()?;
        let id = FunctionId(self.next_fn_id);
        self.next_fn_id += 1;

        let mut func = Function {
            id,
            visibility,
            name,
            generics,
            receiver,
            is_unsafe,
            is_const,
            is_extern_c,
            is_no_mangle,
            parameters,
            return_type,
            contracts,
            body,
            low_ir: None,
        };
        func.low_ir = Some(lower_to_low_ir(&func));
        Ok(func)
    }

    fn parse_type_args(&mut self) -> BridgeResult<Vec<Type>> {
        self.expect(&TokenKind::Lt)?;
        let mut args = Vec::new();
        while !self.check(&TokenKind::Gt) && !self.check(&TokenKind::Shr) && !self.at_eof() {
            args.push(self.parse_type()?);
            if !self.eat(&TokenKind::Comma) {
                break;
            }
        }
        if self.check(&TokenKind::Shr) {
            self.tokens[self.pos].kind = TokenKind::Gt;
            self.tokens[self.pos].start += 1;
        } else {
            self.expect(&TokenKind::Gt)?;
        }
        Ok(args)
    }

    fn parse_type(&mut self) -> BridgeResult<Type> {
        if self.eat(&TokenKind::And) {
            let mutability = if self.eat_kw("mut") {
                Mutability::Mutable
            } else {
                Mutability::Immutable
            };
            let target = self.parse_type()?;
            return Ok(Type::Reference {
                target: Box::new(target),
                mutability,
            });
        }
        if self.eat(&TokenKind::Star) {
            let mutability = if self.eat_kw("mut") {
                Mutability::Mutable
            } else {
                let _ = self.eat_kw("const");
                Mutability::Immutable
            };
            let target = self.parse_type()?;
            return Ok(Type::Pointer {
                target: Box::new(target),
                mutability,
            });
        }
        if self.eat(&TokenKind::Bang) {
            return Ok(Type::Never);
        }
        if self.eat(&TokenKind::LParen) {
            if self.eat(&TokenKind::RParen) {
                return Ok(Type::Unit);
            }
            let mut elems = Vec::new();
            while !self.check(&TokenKind::RParen) && !self.at_eof() {
                elems.push(self.parse_type()?);
                if !self.eat(&TokenKind::Comma) {
                    break;
                }
            }
            self.expect(&TokenKind::RParen)?;
            return Ok(Type::Tuple(elems));
        }
        if self.eat(&TokenKind::LBracket) {
            let elem = self.parse_type()?;
            if self.eat(&TokenKind::Semi) {
                let tok = self.advance();
                match tok.kind {
                    TokenKind::Int(n) => {
                        self.expect(&TokenKind::RBracket)?;
                        return Ok(Type::Array {
                            element: Box::new(elem),
                            length: n as usize,
                        });
                    }
                    TokenKind::Ident(ident) => {
                        self.expect(&TokenKind::RBracket)?;
                        return Ok(Type::ConstGenericArray {
                            element: Box::new(elem),
                            length_expr: ident,
                        });
                    }
                    other => {
                        return Err(BridgeError::new(format!(
                            "line {}: expected array length integer or const generic ident, found {:?}",
                            tok.line, other
                        )));
                    }
                }
            }
            self.expect(&TokenKind::RBracket)?;
            return Ok(Type::Slice {
                element: Box::new(elem),
            });
        }

        let name = self.expect_ident()?;
        let mut full = name.clone();
        while self.eat(&TokenKind::ColonColon) {
            let seg = self.expect_ident()?;
            full.push_str("::");
            full.push_str(&seg);
        }
        if self.check(&TokenKind::Lt) {
            let start = self.peek().start;
            let mut depth = 0usize;
            while !self.at_eof() {
                if self.check(&TokenKind::Shr) {
                    if depth >= 2 {
                        let t = self.advance();
                        depth -= 2;
                        if depth == 0 {
                            full.push_str(&self.src[start..t.end]);
                            break;
                        }
                    } else {
                        let end_one = self.tokens[self.pos].start + 1;
                        self.tokens[self.pos].kind = TokenKind::Gt;
                        self.tokens[self.pos].start = end_one;
                        depth = depth.saturating_sub(1);
                        if depth == 0 {
                            full.push_str(&self.src[start..end_one]);
                            break;
                        }
                    }
                    continue;
                }
                let t = self.advance();
                if t.kind == TokenKind::Lt {
                    depth += 1;
                } else if t.kind == TokenKind::Gt {
                    depth -= 1;
                    if depth == 0 {
                        full.push_str(&self.src[start..t.end]);
                        break;
                    }
                }
            }
            return Ok(Type::Named(full));
        }

        Ok(match full.as_str() {
            "bool" => Type::Bool,
            "char" => Type::Char,
            "u8" => Type::u8(),
            "u16" => Type::u16(),
            "u32" => Type::u32(),
            "u64" => Type::u64(),
            "u128" => Type::u128(),
            "i8" => Type::i8(),
            "i16" => Type::i16(),
            "i32" => Type::i32(),
            "i64" => Type::i64(),
            "i128" => Type::i128(),
            "usize" => Type::Usize,
            "isize" => Type::Isize,
            "f32" => Type::Float { bits: 32 },
            "f64" => Type::Float { bits: 64 },
            _ => Type::Named(full),
        })
    }

    fn parse_block(&mut self) -> BridgeResult<Vec<Stmt>> {
        self.expect(&TokenKind::LBrace)?;
        let mut stmts = Vec::new();
        while !self.check(&TokenKind::RBrace) && !self.at_eof() {
            if self.eat(&TokenKind::Semi) {
                continue;
            }
            stmts.push(self.parse_stmt()?);
        }
        self.expect(&TokenKind::RBrace)?;
        Ok(stmts)
    }

    fn parse_stmt(&mut self) -> BridgeResult<Stmt> {
        if self.eat_kw("let") {
            let mutable = self.eat_kw("mut");
            let name = self.expect_ident()?;
            let ty = if self.eat(&TokenKind::Colon) {
                Some(self.parse_type()?)
            } else {
                None
            };
            self.expect(&TokenKind::Eq)?;
            let value = self.parse_expr()?;
            self.expect(&TokenKind::Semi)?;
            return Ok(Stmt::Let { name, mutable, ty, value });
        }
        if self.eat_kw("return") {
            if self.eat(&TokenKind::Semi) {
                return Ok(Stmt::Return(None));
            }
            let val = self.parse_expr()?;
            self.eat(&TokenKind::Semi);
            return Ok(Stmt::Return(Some(val)));
        }
        if self.eat_kw("while") {
            if self.eat_kw("let") {
                let pattern = self.parse_pattern()?;
                self.expect(&TokenKind::Eq)?;
                let expr = self.parse_expr_no_struct()?;
                let body = self.parse_block()?;
                return Ok(Stmt::WhileLet { pattern, expr, body });
            }
            let condition = self.parse_expr_no_struct()?;
            let body = self.parse_block()?;
            return Ok(Stmt::While { condition, body });
        }
        if self.eat_kw("for") {
            let mut prefix = String::new();
            if self.eat(&TokenKind::And) {
                prefix.push('&');
                if self.eat_kw("mut") {
                    prefix.push_str("mut ");
                }
            }
            let var = format!("{prefix}{}", self.expect_ident()?);
            self.expect_kw("in")?;
            let iter = self.parse_expr_no_struct()?;
            let body = self.parse_block()?;
            return Ok(Stmt::For { var, iter, body });
        }
        if self.eat_kw("loop") {
            let body = self.parse_block()?;
            return Ok(Stmt::Loop { body });
        }
        if self.eat_kw("break") {
            self.eat(&TokenKind::Semi);
            return Ok(Stmt::Break);
        }
        if self.eat_kw("continue") {
            self.eat(&TokenKind::Semi);
            return Ok(Stmt::Continue);
        }
        if self.check_kw("if") {
            return self.parse_if_stmt();
        }
        if self.check_kw("match") {
            let m = self.parse_match_expr()?;
            if self.eat(&TokenKind::Semi) {
                if let Expr::Match { scrutinee, arms } = m {
                    return Ok(Stmt::Match { scrutinee: *scrutinee, arms });
                }
            } else if self.check(&TokenKind::RBrace) {
                return Ok(Stmt::TailExpr(m));
            } else if let Expr::Match { scrutinee, arms } = m {
                return Ok(Stmt::Match { scrutinee: *scrutinee, arms });
            }
        }
        if self.rattle_mode && self.check_kw("prove") && matches!(self.peek_n(1).kind, TokenKind::Bang) {
            self.advance();
            self.advance();
            let prop = self.capture_raw_braced()?;
            self.eat(&TokenKind::Semi);
            return Ok(Stmt::Prove(prop));
        }

        let expr = self.parse_expr()?;

        if self.eat(&TokenKind::Eq) {
            let rhs = self.parse_expr()?;
            self.expect(&TokenKind::Semi)?;
            return Ok(Stmt::Assign { target: expr, value: rhs });
        }
        if let Some(op) = self.eat_compound_assign_op() {
            let rhs = self.parse_expr()?;
            self.expect(&TokenKind::Semi)?;
            return Ok(Stmt::CompoundAssign {
                target: expr,
                op,
                value: rhs,
                overflow: self.default_overflow,
            });
        }

        if self.eat(&TokenKind::Semi) {
            Ok(Stmt::Expr(expr))
        } else if matches!(expr, Expr::Block(_)) && !self.check(&TokenKind::RBrace) {
            Ok(Stmt::Expr(expr))
        } else {
            Ok(Stmt::TailExpr(expr))
        }
    }

    fn eat_compound_assign_op(&mut self) -> Option<BinaryOperator> {
        let op = match self.peek().kind {
            TokenKind::PlusEq => BinaryOperator::Add,
            TokenKind::MinusEq => BinaryOperator::Subtract,
            TokenKind::StarEq => BinaryOperator::Multiply,
            TokenKind::SlashEq => BinaryOperator::Divide,
            TokenKind::PercentEq => BinaryOperator::Remainder,
            TokenKind::AndEq => BinaryOperator::BitAnd,
            TokenKind::OrEq => BinaryOperator::BitOr,
            TokenKind::CaretEq => BinaryOperator::BitXor,
            TokenKind::ShlEq => BinaryOperator::ShiftLeft,
            TokenKind::ShrEq => BinaryOperator::ShiftRight,
            _ => return None,
        };
        self.advance();
        Some(op)
    }

    fn parse_if_stmt(&mut self) -> BridgeResult<Stmt> {
        self.expect_kw("if")?;
        if self.eat_kw("let") {
            let pattern = self.parse_pattern()?;
            self.expect(&TokenKind::Eq)?;
            let expr = self.parse_expr_no_struct()?;
            let then_branch = self.parse_block()?;
            let else_branch = if self.eat_kw("else") {
                if self.check_kw("if") {
                    Some(vec![self.parse_if_stmt()?])
                } else {
                    Some(self.parse_block()?)
                }
            } else {
                None
            };
            self.eat(&TokenKind::Semi);
            return Ok(Stmt::IfLet {
                pattern,
                expr,
                then_branch,
                else_branch,
            });
        }
        let condition = self.parse_expr_no_struct()?;
        let then_branch = self.parse_block()?;
        let else_branch = if self.eat_kw("else") {
            if self.check_kw("if") {
                Some(vec![self.parse_if_stmt()?])
            } else {
                Some(self.parse_block()?)
            }
        } else {
            None
        };
        if !self.check(&TokenKind::Semi) && self.check(&TokenKind::RBrace) && else_branch.is_some() {
            return Ok(Stmt::TailExpr(Expr::If {
                condition: Box::new(condition),
                then_branch,
                else_branch,
            }));
        }
        self.eat(&TokenKind::Semi);
        Ok(Stmt::If { condition, then_branch, else_branch })
    }

    fn parse_match_expr(&mut self) -> BridgeResult<Expr> {
        self.expect_kw("match")?;
        let scrutinee = self.parse_expr_no_struct()?;
        self.expect(&TokenKind::LBrace)?;
        let mut arms = Vec::new();
        while !self.check(&TokenKind::RBrace) && !self.at_eof() {
            let pattern = self.parse_pattern()?;
            let guard = if self.eat_kw("if") {
                Some(self.parse_expr()?)
            } else {
                None
            };
            self.expect(&TokenKind::FatArrow)?;
            let body = if self.check(&TokenKind::LBrace) {
                self.parse_block()?
            } else {
                vec![Stmt::TailExpr(self.parse_expr()?)]
            };
            self.eat(&TokenKind::Comma);
            arms.push(MatchArm { pattern, guard, body });
        }
        self.expect(&TokenKind::RBrace)?;
        Ok(Expr::Match {
            scrutinee: Box::new(scrutinee),
            arms,
        })
    }

    fn parse_pattern(&mut self) -> BridgeResult<Pattern> {
        let mut first = self.parse_single_pattern()?;
        if self.check(&TokenKind::Or) {
            let mut alts = vec![first];
            while self.eat(&TokenKind::Or) {
                alts.push(self.parse_single_pattern()?);
            }
            first = Pattern::Or(alts);
        }
        Ok(first)
    }

    fn parse_single_pattern(&mut self) -> BridgeResult<Pattern> {
        let tok = self.peek().clone();
        match tok.kind {
            TokenKind::And => {
                self.advance();
                let _ = self.eat_kw("mut");
                self.parse_single_pattern()
            }
            TokenKind::Int(v) => {
                self.advance();
                Ok(Pattern::Literal(Literal::Unsigned(v)))
            }
            TokenKind::Minus => {
                self.advance();
                let next = self.advance();
                if let TokenKind::Int(v) = next.kind {
                    Ok(Pattern::Literal(Literal::Int(-(v as i128))))
                } else {
                    Err(BridgeError::new(format!("line {}: expected int after `-` in pattern", next.line)))
                }
            }
            TokenKind::Char(c) => {
                self.advance();
                Ok(Pattern::Literal(Literal::Char(c)))
            }
            TokenKind::Str(s) => {
                self.advance();
                Ok(Pattern::Literal(Literal::Str(s)))
            }
            TokenKind::LParen => {
                self.advance();
                if self.eat(&TokenKind::RParen) {
                    return Ok(Pattern::Literal(Literal::Unit));
                }
                let mut items = Vec::new();
                while !self.check(&TokenKind::RParen) && !self.at_eof() {
                    items.push(self.parse_pattern()?);
                    if !self.eat(&TokenKind::Comma) {
                        break;
                    }
                }
                self.expect(&TokenKind::RParen)?;
                Ok(Pattern::Tuple(items))
            }
            TokenKind::Ident(ref s) if s == "_" => {
                self.advance();
                Ok(Pattern::Wildcard)
            }
            TokenKind::Ident(ref s) if s == "true" => {
                self.advance();
                Ok(Pattern::Literal(Literal::Bool(true)))
            }
            TokenKind::Ident(ref s) if s == "false" => {
                self.advance();
                Ok(Pattern::Literal(Literal::Bool(false)))
            }
            TokenKind::Ident(ref s) if s == "mut" => {
                self.advance();
                let name = self.expect_ident()?;
                Ok(Pattern::Ident { name, mutable: true })
            }
            TokenKind::Ident(name) => {
                self.advance();
                let mut path = vec![name.clone()];
                while self.eat(&TokenKind::ColonColon) {
                    path.push(self.expect_ident()?);
                }
                if self.eat(&TokenKind::LParen) {
                    let mut fields = Vec::new();
                    while !self.check(&TokenKind::RParen) && !self.at_eof() {
                        fields.push(self.parse_pattern()?);
                        if !self.eat(&TokenKind::Comma) {
                            break;
                        }
                    }
                    self.expect(&TokenKind::RParen)?;
                    Ok(Pattern::TupleVariant { path, fields })
                } else if self.eat(&TokenKind::LBrace) {
                    let mut fields = Vec::new();
                    let mut rest = false;
                    while !self.check(&TokenKind::RBrace) && !self.at_eof() {
                        if self.eat(&TokenKind::DotDot) {
                            rest = true;
                            break;
                        }
                        let fname = self.expect_ident()?;
                        let pat = if self.eat(&TokenKind::Colon) {
                            self.parse_pattern()?
                        } else {
                            Pattern::Ident { name: fname.clone(), mutable: false }
                        };
                        fields.push((fname, pat));
                        if !self.eat(&TokenKind::Comma) {
                            break;
                        }
                    }
                    self.expect(&TokenKind::RBrace)?;
                    Ok(Pattern::StructVariant { path, fields, rest })
                } else if path.len() > 1 || name.starts_with(|c: char| c.is_ascii_uppercase()) {
                    Ok(Pattern::Path(path))
                } else {
                    Ok(Pattern::Ident { name, mutable: false })
                }
            }
            other => Err(BridgeError::new(format!(
                "line {}: unexpected token in pattern: {:?}",
                tok.line, other
            ))),
        }
    }

    // ========================================================================
    // Expressions
    // ========================================================================

    fn parse_expr(&mut self) -> BridgeResult<Expr> {
        self.parse_range(true)
    }

    fn parse_expr_no_struct(&mut self) -> BridgeResult<Expr> {
        self.parse_range(false)
    }

    fn parse_range(&mut self, allow_struct: bool) -> BridgeResult<Expr> {
        let left = self.parse_binary(0, allow_struct)?;
        if self.eat(&TokenKind::DotDotEq) {
            let right = self.parse_binary(0, allow_struct)?;
            return Ok(Expr::Range {
                start: Some(Box::new(left)),
                end: Some(Box::new(right)),
                inclusive: true,
            });
        }
        if self.eat(&TokenKind::DotDot) {
            let end = if self.check(&TokenKind::LBrace)
                || self.check(&TokenKind::RBracket)
                || self.check(&TokenKind::RParen)
                || self.check(&TokenKind::Semi)
                || self.check(&TokenKind::Comma)
            {
                None
            } else {
                Some(Box::new(self.parse_binary(0, allow_struct)?))
            };
            return Ok(Expr::Range {
                start: Some(Box::new(left)),
                end,
                inclusive: false,
            });
        }
        Ok(left)
    }

    fn binary_prec(kind: &TokenKind) -> Option<(u8, BinaryOperator)> {
        match kind {
            TokenKind::OrOr => Some((1, BinaryOperator::LogicalOr)),
            TokenKind::AndAnd => Some((2, BinaryOperator::LogicalAnd)),
            TokenKind::EqEq => Some((3, BinaryOperator::Equal)),
            TokenKind::BangEq => Some((3, BinaryOperator::NotEqual)),
            TokenKind::Lt => Some((3, BinaryOperator::Less)),
            TokenKind::LtEq => Some((3, BinaryOperator::LessEqual)),
            TokenKind::Gt => Some((3, BinaryOperator::Greater)),
            TokenKind::GtEq => Some((3, BinaryOperator::GreaterEqual)),
            TokenKind::Or => Some((4, BinaryOperator::BitOr)),
            TokenKind::Caret => Some((5, BinaryOperator::BitXor)),
            TokenKind::And => Some((6, BinaryOperator::BitAnd)),
            TokenKind::Shl => Some((7, BinaryOperator::ShiftLeft)),
            TokenKind::Shr => Some((7, BinaryOperator::ShiftRight)),
            TokenKind::Plus => Some((8, BinaryOperator::Add)),
            TokenKind::Minus => Some((8, BinaryOperator::Subtract)),
            TokenKind::Star => Some((9, BinaryOperator::Multiply)),
            TokenKind::Slash => Some((9, BinaryOperator::Divide)),
            TokenKind::Percent => Some((9, BinaryOperator::Remainder)),
            _ => None,
        }
    }

    fn parse_binary(&mut self, min_prec: u8, allow_struct: bool) -> BridgeResult<Expr> {
        let mut left = self.parse_cast(allow_struct)?;
        while let Some((prec, op)) = Self::binary_prec(&self.peek().kind) {
            if prec < min_prec {
                break;
            }
            self.advance();
            let right = self.parse_binary(prec + 1, allow_struct)?;
            left = Expr::Binary {
                op,
                left: Box::new(left),
                right: Box::new(right),
                overflow: self.default_overflow,
            };
        }
        Ok(left)
    }

    fn parse_cast(&mut self, allow_struct: bool) -> BridgeResult<Expr> {
        let mut expr = self.parse_unary(allow_struct)?;
        while self.eat_kw("as") {
            let ty = self.parse_type()?;
            expr = Expr::Cast { expr: Box::new(expr), ty };
        }
        Ok(expr)
    }

    fn parse_unary(&mut self, allow_struct: bool) -> BridgeResult<Expr> {
        if self.eat(&TokenKind::Minus) {
            let op = self.parse_unary(allow_struct)?;
            return Ok(Expr::Unary { op: UnaryOperator::Negate, operand: Box::new(op) });
        }
        if self.eat(&TokenKind::Bang) {
            let op = self.parse_unary(allow_struct)?;
            return Ok(Expr::Unary { op: UnaryOperator::Not, operand: Box::new(op) });
        }
        if self.eat(&TokenKind::Star) {
            let op = self.parse_unary(allow_struct)?;
            return Ok(Expr::Unary { op: UnaryOperator::Deref, operand: Box::new(op) });
        }
        if self.eat(&TokenKind::And) {
            let op_kind = if self.eat_kw("mut") {
                UnaryOperator::RefMut
            } else {
                UnaryOperator::Ref
            };
            let op = self.parse_unary(allow_struct)?;
            return Ok(Expr::Unary { op: op_kind, operand: Box::new(op) });
        }
        self.parse_postfix(allow_struct)
    }

    fn parse_postfix(&mut self, allow_struct: bool) -> BridgeResult<Expr> {
        let mut expr = self.parse_primary(allow_struct)?;
        loop {
            if self.eat(&TokenKind::Dot) {
                // Support tuple field index like `.0` or identifier `.field`
                let member = match self.peek().kind.clone() {
                    TokenKind::Int(idx) => {
                        self.advance();
                        idx.to_string()
                    }
                    _ => self.expect_ident()?,
                };
                if self.check(&TokenKind::ColonColon) && matches!(self.peek_n(1).kind, TokenKind::Lt) {
                    self.advance();
                    let _ = self.parse_type_args()?;
                }
                if self.eat(&TokenKind::LParen) {
                    let args = self.parse_arg_list()?;
                    expr = Expr::MethodCall {
                        receiver: Box::new(expr),
                        method: member,
                        args,
                    };
                } else {
                    expr = Expr::Field {
                        base: Box::new(expr),
                        field: member,
                    };
                }
            } else if self.eat(&TokenKind::LBracket) {
                let idx = self.parse_expr()?;
                self.expect(&TokenKind::RBracket)?;
                expr = Expr::Index {
                    base: Box::new(expr),
                    index: Box::new(idx),
                };
            } else if self.eat(&TokenKind::Question) {
                expr = Expr::Try(Box::new(expr));
            } else {
                break;
            }
        }
        Ok(expr)
    }

    fn parse_arg_list(&mut self) -> BridgeResult<Vec<Expr>> {
        let mut args = Vec::new();
        while !self.check(&TokenKind::RParen) && !self.at_eof() {
            args.push(self.parse_expr()?);
            if !self.eat(&TokenKind::Comma) {
                break;
            }
        }
        self.expect(&TokenKind::RParen)?;
        Ok(args)
    }

    fn parse_primary(&mut self, allow_struct: bool) -> BridgeResult<Expr> {
        let tok = self.peek().clone();
        match tok.kind {
            TokenKind::Int(v) => {
                self.advance();
                Ok(Expr::Literal(Literal::Unsigned(v)))
            }
            TokenKind::Str(s) => {
                self.advance();
                Ok(Expr::Literal(Literal::Str(s)))
            }
            TokenKind::Char(c) => {
                self.advance();
                Ok(Expr::Literal(Literal::Char(c)))
            }
            TokenKind::OrOr => {
                // Zero-arg closure `|| expr`
                self.advance();
                let body = self.parse_expr()?;
                Ok(Expr::Closure { params: Vec::new(), body: Box::new(body) })
            }
            TokenKind::Or => {
                // Closure `|x, y: u64| expr`
                self.advance();
                let mut params = Vec::new();
                while !self.check(&TokenKind::Or) && !self.at_eof() {
                    let pname = self.expect_ident()?;
                    let pty = if self.eat(&TokenKind::Colon) {
                        Some(self.parse_type()?)
                    } else {
                        None
                    };
                    params.push((pname, pty));
                    if !self.eat(&TokenKind::Comma) {
                        break;
                    }
                }
                self.expect(&TokenKind::Or)?;
                if self.eat(&TokenKind::Arrow) {
                    let _ = self.parse_type()?;
                }
                let body = self.parse_expr()?;
                Ok(Expr::Closure { params, body: Box::new(body) })
            }
            TokenKind::LParen => {
                self.advance();
                if self.eat(&TokenKind::RParen) {
                    return Ok(Expr::Literal(Literal::Unit));
                }
                let first = self.parse_expr()?;
                if self.eat(&TokenKind::Comma) {
                    let mut items = vec![first];
                    while !self.check(&TokenKind::RParen) && !self.at_eof() {
                        items.push(self.parse_expr()?);
                        if !self.eat(&TokenKind::Comma) {
                            break;
                        }
                    }
                    self.expect(&TokenKind::RParen)?;
                    Ok(Expr::Tuple(items))
                } else {
                    self.expect(&TokenKind::RParen)?;
                    Ok(first)
                }
            }
            TokenKind::LBracket => {
                self.advance();
                if self.eat(&TokenKind::RBracket) {
                    return Ok(Expr::ArrayInit(Vec::new()));
                }
                let first = self.parse_expr()?;
                if self.eat(&TokenKind::Semi) {
                    let count_tok = self.advance();
                    let count = match count_tok.kind {
                        TokenKind::Int(n) => n as usize,
                        other => {
                            return Err(BridgeError::new(format!(
                                "line {}: expected array repeat count, found {:?}",
                                count_tok.line, other
                            )));
                        }
                    };
                    self.expect(&TokenKind::RBracket)?;
                    Ok(Expr::ArrayRepeat { value: Box::new(first), count })
                } else {
                    let mut items = vec![first];
                    while self.eat(&TokenKind::Comma) {
                        if self.check(&TokenKind::RBracket) {
                            break;
                        }
                        items.push(self.parse_expr()?);
                    }
                    self.expect(&TokenKind::RBracket)?;
                    Ok(Expr::ArrayInit(items))
                }
            }
            TokenKind::LBrace => {
                let stmts = self.parse_block()?;
                Ok(Expr::Block(stmts))
            }
            TokenKind::Ident(ref name) if name == "unsafe" && matches!(self.peek_n(1).kind, TokenKind::LBrace) => {
                let line = tok.line;
                self.advance();
                let stmts = self.parse_block()?;
                self.features.push(FeatureUsage {
                    feature: "unsafe_block".to_string(),
                    location: format!("line {line}"),
                    detail: "unsafe { ... } block (manual proof obligation in Rattle)".to_string(),
                });
                Ok(Expr::UnsafeBlock(stmts))
            }
            TokenKind::Ident(ref name) if name == "true" => {
                self.advance();
                Ok(Expr::Literal(Literal::Bool(true)))
            }
            TokenKind::Ident(ref name) if name == "false" => {
                self.advance();
                Ok(Expr::Literal(Literal::Bool(false)))
            }
            TokenKind::Ident(ref name) if name == "match" => self.parse_match_expr(),
            TokenKind::Ident(ref name) if name == "if" => {
                self.advance();
                let cond = self.parse_expr_no_struct()?;
                let then_b = self.parse_block()?;
                let else_b = if self.eat_kw("else") {
                    if self.check_kw("if") {
                        Some(vec![Stmt::TailExpr(self.parse_primary(allow_struct)?)])
                    } else {
                        Some(self.parse_block()?)
                    }
                } else {
                    None
                };
                Ok(Expr::If {
                    condition: Box::new(cond),
                    then_branch: then_b,
                    else_branch: else_b,
                })
            }
            TokenKind::Ident(name) => {
                self.advance();
                let mut segs = vec![name.clone()];
                let mut type_args = Vec::new();
                while self.eat(&TokenKind::ColonColon) {
                    if self.check(&TokenKind::Lt) {
                        type_args = self.parse_type_args()?;
                    } else {
                        segs.push(self.expect_ident()?);
                    }
                }
                let full_name = segs.join("::");

                if self.eat(&TokenKind::Bang) {
                    let base_macro = segs.last().map(|s| s.as_str()).unwrap_or("");
                    if base_macro == "asm" {
                        self.features.push(FeatureUsage {
                            feature: "asm_macro".to_string(),
                            location: format!("line {}: {full_name}!(...)", tok.line),
                            detail: "Rattle does not support Rust's `asm!` macro; use `asm fn`".to_string(),
                        });
                    } else if base_macro == "include_bytes" || base_macro == "include_str" {
                        self.features.push(FeatureUsage {
                            feature: "include_bytes".to_string(),
                            location: format!("line {}: {full_name}!(...)", tok.line),
                            detail: "Rattle lacks include_bytes!/include_str!; materialize into const array".to_string(),
                        });
                    }
                    let raw_args = if self.check(&TokenKind::LParen) {
                        self.capture_raw_paren()?
                    } else if self.check(&TokenKind::LBrace) {
                        self.capture_raw_braced()?
                    } else if self.check(&TokenKind::LBracket) {
                        self.capture_raw_bracketed()?
                    } else {
                        String::new()
                    };
                    return Ok(Expr::MacroCall { name: full_name, raw_args });
                }

                if self.eat(&TokenKind::LParen) {
                    let args = self.parse_arg_list()?;
                    return Ok(Expr::Call { callee: full_name, type_args, args });
                }

                if allow_struct && self.check(&TokenKind::LBrace) {
                    self.advance();
                    let mut fields = Vec::new();
                    while !self.check(&TokenKind::RBrace) && !self.at_eof() {
                        let fname = self.expect_ident()?;
                        let fval = if self.eat(&TokenKind::Colon) {
                            self.parse_expr()?
                        } else {
                            Expr::Var(fname.clone())
                        };
                        fields.push((fname, fval));
                        if !self.eat(&TokenKind::Comma) {
                            break;
                        }
                    }
                    self.expect(&TokenKind::RBrace)?;
                    return Ok(Expr::StructInit { name: full_name, fields });
                }

                if segs.len() == 1 {
                    Ok(Expr::Var(name))
                } else {
                    Ok(Expr::Path(segs))
                }
            }
            other => Err(BridgeError::new(format!(
                "line {}: unexpected token in expression: {:?}",
                tok.line, other
            ))),
        }
    }
}

// ============================================================================
// RustFrontend Implementation
// ============================================================================

#[derive(Debug, Default)]
pub struct RustFrontend;

impl RustFrontend {
    pub fn new() -> Self {
        Self
    }
}

impl Frontend for RustFrontend {
    fn name(&self) -> &str {
        "rust-no_std-frontend"
    }

    fn analyze_source(&self, module_name: &str, source: &str) -> BridgeResult<Module> {
        let mut parser = Parser::new(source, false)?;
        parser.parse_module(module_name)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn parses_traits_impls_match_for_ranges_and_try() {
        let src = r#"
#![no_std]

pub trait Allocator {
    fn alloc(&mut self, pages: u64) -> Result<u64, u32>;
}

pub struct BumpAlloc<T: Copy> {
    pub next: u64,
    pub limit: u64,
    pub tag: T,
}

impl<T: Copy> BumpAlloc<T> {
    pub fn remaining(&self) -> u64 {
        let mut sum: u64 = 0;
        for i in 0..4 {
            sum += i;
        }
        match self.next {
            0 => self.limit,
            n => self.limit - n + sum,
        }
    }

    pub fn try_step(&mut self, x: Result<u64, u32>) -> Result<u64, u32> {
        let v = x?;
        Ok(v + 1)
    }
}
"#;
        let frontend = RustFrontend::new();
        let module = frontend.analyze_source("bump", src).unwrap();
        assert_eq!(module.traits.len(), 1);
        assert_eq!(module.structs.len(), 1);
        assert_eq!(module.structs[0].generics.len(), 1);
        assert_eq!(module.impls.len(), 1);
        assert_eq!(module.impls[0].methods.len(), 2);
    }
}
