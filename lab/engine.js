// RattleBridge Interactive Lab — Real Deterministic Compiler Engine (v0.2.0)
// Zero-dependency JS port mirroring the Rust workspace:
// rb-rust-frontend, rb-rattle-frontend, rb-ir (RBIR-H + RBIR-L), rb-lowering,
// rb-backend-rattle, and rb-backend-rust.

(function (globalScope) {
  "use strict";

  // ==========================================================================
  // 1. Official Anthropic Rattle Capabilities (from targets/rattle/capabilities.toml)
  // ==========================================================================
  const RATTLE_CAPABILITIES = {
    generics: "native",
    traits: "native",
    enums: "native",
    closures: "native",
    references: "native",
    pattern_matching: "native",
    async_await: "native",
    simd: "native",
    rust_dialect: "native",
    contracts_requires_ensures: "native",
    ghost_fields: "native",
    inline_asm_fn: "native",
    static_mut: "lowering",
    union_types: "lowering",
    repr_packed: "lowering",
    repr_c_enum: "lowering",
    core_arch: "lowering",
    include_bytes: "lowering",
    proc_macros: "aot_expand",
    build_scripts: "aot_expand",
    asm_macro: "unsupported",
    custom_dst_unsized: "unsupported",
  };

  // ==========================================================================
  // 2. Lexer
  // ==========================================================================
  const MULTI_OPS = [
    ["..=", "DotDotEq"],
    ["<<=", "ShlEq"],
    [">>=", "ShrEq"],
    ["..", "DotDot"],
    ["::", "ColonColon"],
    ["->", "Arrow"],
    ["=>", "FatArrow"],
    ["==", "EqEq"],
    ["!=", "BangEq"],
    ["<=", "LtEq"],
    [">=", "GtEq"],
    ["&&", "AndAnd"],
    ["||", "OrOr"],
    ["<<", "Shl"],
    [">>", "Shr"],
    ["+=", "PlusEq"],
    ["-=", "MinusEq"],
    ["*=", "StarEq"],
    ["/=", "SlashEq"],
    ["%=", "PercentEq"],
    ["&=", "AndEq"],
    ["|=", "OrEq"],
    ["^=", "CaretEq"],
  ];

  const SINGLE_OPS = {
    "(": "LParen",
    ")": "RParen",
    "{": "LBrace",
    "}": "RBrace",
    "[": "LBracket",
    "]": "RBracket",
    ";": "Semi",
    ",": "Comma",
    ":": "Colon",
    ".": "Dot",
    "#": "Hash",
    "!": "Bang",
    "?": "Question",
    "+": "Plus",
    "-": "Minus",
    "*": "Star",
    "/": "Slash",
    "%": "Percent",
    "=": "Eq",
    "<": "Lt",
    ">": "Gt",
    "&": "And",
    "|": "Or",
    "^": "Caret",
  };

  function tokenize(src) {
    const tokens = [];
    let i = 0;
    let line = 1;
    const len = src.length;

    while (i < len) {
      const ch = src[i];
      if (/\s/.test(ch)) {
        if (ch === "\n") line++;
        i++;
        continue;
      }
      if (ch === "/" && src[i + 1] === "/") {
        i += 2;
        while (i < len && src[i] !== "\n") i++;
        continue;
      }
      if (ch === "/" && src[i + 1] === "*") {
        i += 2;
        let depth = 1;
        while (i < len && depth > 0) {
          if (src[i] === "\n") line++;
          if (src[i] === "/" && src[i + 1] === "*") {
            depth++;
            i += 2;
          } else if (src[i] === "*" && src[i + 1] === "/") {
            depth--;
            i += 2;
          } else {
            i++;
          }
        }
        continue;
      }

      const start = i;

      if (ch === '"') {
        i++;
        let val = "";
        while (i < len && src[i] !== '"') {
          if (src[i] === "\\" && i + 1 < len) {
            i++;
            const map = { n: "\n", r: "\r", t: "\t", "\\": "\\", '"': '"', "0": "\0" };
            val += map[src[i]] !== undefined ? map[src[i]] : src[i];
            i++;
          } else {
            if (src[i] === "\n") line++;
            val += src[i++];
          }
        }
        if (i >= len) throw new Error(`line ${line}: unterminated string literal`);
        i++;
        tokens.push({ kind: "Str", value: val, line, start, end: i });
        continue;
      }

      if (ch === "'") {
        if (i + 2 < len && src[i + 2] === "'" && src[i + 1] !== "\\") {
          tokens.push({ kind: "Char", value: src[i + 1], line, start, end: i + 3 });
          i += 3;
          continue;
        }
        if (i + 3 < len && src[i + 1] === "\\" && src[i + 3] === "'") {
          tokens.push({ kind: "Char", value: src[i + 2], line, start, end: i + 4 });
          i += 4;
          continue;
        }
        i++;
        while (i < len && /[A-Za-z0-9_]/.test(src[i])) i++;
        continue;
      }

      if (/[0-9]/.test(ch)) {
        let radix = 10;
        if (ch === "0" && /[xXbBoO]/.test(src[i + 1] || "")) {
          const tag = src[i + 1].toLowerCase();
          radix = tag === "x" ? 16 : tag === "b" ? 2 : 8;
          i += 2;
        }
        let digits = "";
        while (i < len) {
          if (src[i] === "_") {
            i++;
            continue;
          }
          const d = parseInt(src[i], radix);
          if (!Number.isNaN(d)) {
            digits += src[i++];
          } else {
            break;
          }
        }
        if (i < len && (src[i] === "u" || src[i] === "i")) {
          while (i < len && /[A-Za-z0-9_]/.test(src[i])) i++;
        }
        tokens.push({ kind: "Int", value: parseInt(digits || "0", radix), line, start, end: i });
        continue;
      }

      if (/[A-Za-z_]/.test(ch)) {
        while (i < len && /[A-Za-z0-9_]/.test(src[i])) i++;
        tokens.push({ kind: "Ident", value: src.slice(start, i), line, start, end: i });
        continue;
      }

      let matched = false;
      for (const [op, kind] of MULTI_OPS) {
        if (src.startsWith(op, i)) {
          tokens.push({ kind, value: op, line, start, end: i + op.length });
          i += op.length;
          matched = true;
          break;
        }
      }
      if (matched) continue;

      if (SINGLE_OPS[ch]) {
        tokens.push({ kind: SINGLE_OPS[ch], value: ch, line, start, end: i + 1 });
        i++;
        continue;
      }

      // Skip Unicode math tokens outside raw capture (AnTT symbols inside { ... } are sliced from src)
      i++;
    }

    tokens.push({ kind: "Eof", value: "", line, start: len, end: len });
    return tokens;
  }

  // ==========================================================================
  // 3. Recursive-Descent Parser (Rust no_std & Rattle .rt -> RBIR-H)
  // ==========================================================================
  const BINARY_PREC = {
    OrOr: [1, "||"],
    AndAnd: [2, "&&"],
    EqEq: [3, "=="],
    BangEq: [3, "!="],
    Lt: [3, "<"],
    LtEq: [3, "<="],
    Gt: [3, ">"],
    GtEq: [3, ">="],
    Or: [4, "|"],
    Caret: [5, "^"],
    And: [6, "&"],
    Shl: [7, "<<"],
    Shr: [7, ">>"],
    Plus: [8, "+"],
    Minus: [8, "-"],
    Star: [9, "*"],
    Slash: [9, "/"],
    Percent: [9, "%"],
  };

  const COMPOUND_OPS = {
    PlusEq: "+",
    MinusEq: "-",
    StarEq: "*",
    SlashEq: "/",
    PercentEq: "%",
    AndEq: "&",
    OrEq: "|",
    CaretEq: "^",
    ShlEq: "<<",
    ShrEq: ">>",
  };

  function fixedByteSize(tyStr) {
    const map = {
      "()": 0,
      bool: 1,
      char: 4,
      u8: 1,
      i8: 1,
      u16: 2,
      i16: 2,
      u32: 4,
      i32: 4,
      f32: 4,
      u64: 8,
      i64: 8,
      f64: 8,
      u128: 16,
      i128: 16,
      usize: 8,
      isize: 8,
    };
    if (map[tyStr] !== undefined) return map[tyStr];
    const arrMatch = tyStr.match(/^\[(.+);\s*(\d+)\]$/);
    if (arrMatch) {
      const inner = fixedByteSize(arrMatch[1].trim());
      return inner !== null ? inner * parseInt(arrMatch[2], 10) : null;
    }
    return null;
  }

  function isOverflowSensitive(op) {
    return ["+", "-", "*", "/", "%", "<<", ">>"].includes(op);
  }

  function isCopyPrimitive(tyStr) {
    return (
      [
        "()", "!", "bool", "char",
        "u8", "u16", "u32", "u64", "u128",
        "i8", "i16", "i32", "i64", "i128",
        "usize", "isize", "f32", "f64",
      ].includes(tyStr) ||
      tyStr.startsWith("*const ") ||
      tyStr.startsWith("*mut ") ||
      (tyStr.startsWith("&") && !tyStr.startsWith("&mut "))
    );
  }

  class Parser {
    constructor(src, rattleMode) {
      this.src = src;
      this.tokens = tokenize(src);
      this.pos = 0;
      this.rattleMode = rattleMode;
      this.defaultOverflow = rattleMode ? "ProofObligation" : "Panic";
      this.features = [];
    }

    peek(offset = 0) {
      return this.tokens[Math.min(this.pos + offset, this.tokens.length - 1)];
    }

    advance() {
      const t = this.peek();
      if (this.pos + 1 < this.tokens.length) this.pos++;
      return t;
    }

    atEof() {
      return this.peek().kind === "Eof";
    }

    check(kind) {
      return this.peek().kind === kind;
    }

    checkKw(kw) {
      return this.peek().kind === "Ident" && this.peek().value === kw;
    }

    eat(kind) {
      if (this.check(kind)) {
        this.advance();
        return true;
      }
      return false;
    }

    eatKw(kw) {
      if (this.checkKw(kw)) {
        this.advance();
        return true;
      }
      return false;
    }

    expect(kind) {
      if (this.check(kind)) return this.advance();
      const t = this.peek();
      throw new Error(`line ${t.line}: expected ${kind}, found ${t.kind} (${t.value})`);
    }

    expectKw(kw) {
      if (this.eatKw(kw)) return;
      const t = this.peek();
      throw new Error(`line ${t.line}: expected keyword \`${kw}\`, found ${t.kind} (${t.value})`);
    }

    expectIdent() {
      const t = this.advance();
      if (t.kind !== "Ident") {
        throw new Error(`line ${t.line}: expected identifier, found ${t.kind} (${t.value})`);
      }
      return t.value;
    }

    captureDelimited(openKind, closeKind) {
      const open = this.expect(openKind);
      let depth = 1;
      let end = open.end;
      while (!this.atEof() && depth > 0) {
        const t = this.advance();
        if (t.kind === openKind) depth++;
        else if (t.kind === closeKind) {
          depth--;
          if (depth === 0) end = t.start;
        }
      }
      if (depth !== 0) throw new Error(`line ${open.line}: unclosed ${openKind}`);
      return this.src.slice(open.end, end).trim();
    }

    parseVisibility() {
      if (this.eatKw("pub")) {
        if (this.check("LParen")) this.captureDelimited("LParen", "RParen");
        return "pub";
      }
      return "priv";
    }

    parseGenerics() {
      if (!this.eat("Lt")) return [];
      const params = [];
      while (!this.check("Gt") && !this.check("Shr") && !this.atEof()) {
        if (this.eatKw("const")) {
          const name = this.expectIdent();
          const bounds = [];
          if (this.eat("Colon")) bounds.push(this.parseType());
          params.push({ name: `const ${name}`, bounds });
          if (!this.eat("Comma")) break;
          continue;
        }
        const name = this.expectIdent();
        const bounds = [];
        if (this.eat("Colon")) {
          while (true) {
            let b = this.eat("Question") ? "?" : "";
            b += this.expectIdent();
            while (this.eat("ColonColon")) b += "::" + this.expectIdent();
            if (this.check("Lt")) {
              const s = this.peek().start;
              let depth = 0;
              while (!this.atEof()) {
                if (this.check("Shr")) {
                  if (depth >= 2) {
                    const t = this.advance();
                    depth -= 2;
                    if (depth === 0) { b += this.src.slice(s, t.end); break; }
                  } else {
                    const endOne = this.tokens[this.pos].start + 1;
                    this.tokens[this.pos] = { ...this.tokens[this.pos], kind: "Gt", value: ">", start: endOne };
                    depth = Math.max(0, depth - 1);
                    if (depth === 0) { b += this.src.slice(s, endOne); break; }
                  }
                  continue;
                }
                const t = this.advance();
                if (t.kind === "Lt") depth++;
                else if (t.kind === "Gt") {
                  depth--;
                  if (depth === 0) {
                    b += this.src.slice(s, t.end);
                    break;
                  }
                }
              }
            }
            bounds.push(b);
            if (!this.eat("Plus")) break;
          }
        }
        params.push({ name, bounds });
        if (!this.eat("Comma")) break;
      }
      if (this.check("Shr")) {
        const cur = this.tokens[this.pos];
        this.tokens[this.pos] = { ...cur, kind: "Gt", value: ">", start: cur.start + 1 };
      } else {
        this.expect("Gt");
      }
      return params;
    }

    skipWhereClause() {
      if (this.eatKw("where")) {
        while (
          !this.atEof() &&
          !this.check("LBrace") &&
          !this.check("Semi") &&
          !this.checkKw("requires") &&
          !this.checkKw("ensures")
        ) {
          this.advance();
        }
      }
    }

    parseOuterAttrs() {
      const attrs = {
        repr: "Default",
        derives: [],
        isTotal: false,
        neverPanics: false,
        unconfined: false,
      };
      while (this.check("Hash") && this.peek(1).kind === "LBracket") {
        const line = this.peek().line;
        this.advance();
        const raw = this.captureDelimited("LBracket", "RBracket");
        if (raw === "total") attrs.isTotal = true;
        else if (raw === "never_panics") attrs.neverPanics = true;
        else if (raw === "unconfined") attrs.unconfined = true;
        else if (raw.startsWith("derive(") && raw.endsWith(")")) {
          const items = raw.slice(7, -1).split(",").map((s) => s.trim()).filter(Boolean);
          for (const it of items) {
            attrs.derives.push(it);
            if (!["Copy", "Clone", "Debug", "PartialEq", "Eq", "PartialOrd", "Ord", "Hash", "Default", "Drop"].includes(it)) {
              this.features.push({
                feature: "proc_macros",
                location: `line ${line}: #[derive(${it})]`,
                detail: "Custom derive requires AOT macro expansion before Rattle compilation",
              });
            }
          }
        } else if (raw.startsWith("repr(") && raw.endsWith(")")) {
          for (const it of raw.slice(5, -1).split(",").map((s) => s.trim())) {
            if (it === "C") attrs.repr = "C";
            else if (it === "packed") {
              attrs.repr = "Packed";
              this.features.push({
                feature: "repr_packed",
                location: `line ${line}: #[repr(packed)]`,
                detail: "Rattle lacks #[repr(packed)]; lowered to safe byte-array struct",
              });
            } else if (it === "transparent") attrs.repr = "Transparent";
            else if (/^[ui](8|16|32|64)$/.test(it)) attrs.repr = it;
          }
        }
      }
      return attrs;
    }

    parseModule(name) {
      const mod = {
        name,
        sourceLanguage: this.rattleMode ? "rattle" : "rust",
        noStd: false,
        isBinary: false,
        submodules: [],
        imports: [],
        typeAliases: [],
        consts: [],
        statics: [],
        structs: [],
        unions: [],
        enums: [],
        traits: [],
        impls: [],
        functions: [],
        featureUsages: [],
      };

      while (!this.atEof()) {
        if (this.check("Hash") && this.peek(1).kind === "Bang") {
          this.advance();
          this.advance();
          const raw = this.captureDelimited("LBracket", "RBracket");
          if (raw === "no_std") mod.noStd = true;
          else if (raw.startsWith("dialect(Rust)")) this.defaultOverflow = "Panic";
          else if (raw.startsWith("dialect(Rattle)")) this.defaultOverflow = "ProofObligation";
          continue;
        }

        const attrs = this.parseOuterAttrs();
        const vis = this.parseVisibility();

        if (this.eatKw("mod")) {
          const sub = this.expectIdent();
          if (this.check("LBrace")) this.captureDelimited("LBrace", "RBrace");
          else {
            this.expect("Semi");
            mod.submodules.push({ vis, name: sub });
          }
        } else if (this.eatKw("use")) {
          const start = this.peek().start;
          while (!this.atEof() && !this.check("Semi")) this.advance();
          const end = this.peek().start;
          this.eat("Semi");
          const path = this.src.slice(start, end).trim();
          if (path.includes("core::arch")) {
            this.features.push({
              feature: "core_arch",
              location: `use ${path}`,
              detail: "core::arch requires portable fallback or Rattle Simd<T, N>",
            });
          }
          mod.imports.push(path);
        } else if (this.checkKw("type")) {
          mod.typeAliases.push(this.parseTypeAlias(vis));
        } else if (this.checkKw("struct")) {
          mod.structs.push(this.parseStruct(vis, attrs));
        } else if (this.checkKw("enum")) {
          mod.enums.push(this.parseEnum(vis, attrs));
        } else if (this.checkKw("trait")) {
          mod.traits.push(this.parseTrait(vis));
        } else if (this.checkKw("impl")) {
          mod.impls.push(this.parseImpl());
        } else if (this.checkKw("union")) {
          mod.unions.push(this.parseUnion(vis, attrs));
        } else if (this.checkKw("const") && !this.isConstFn()) {
          mod.consts.push(this.parseConst(vis));
        } else if (this.checkKw("static")) {
          mod.statics.push(this.parseStatic(vis));
        } else if (this.checkKw("fn") || this.checkKw("unsafe") || this.checkKw("extern") || this.isConstFn()) {
          const fn = this.parseFunction(vis, attrs);
          if (fn.name === "main") mod.isBinary = true;
          mod.functions.push(fn);
        } else if (this.rattleMode && this.checkKw("ghost")) {
          this.advance();
          this.captureDelimited("LBrace", "RBrace");
          this.eat("Semi");
        } else {
          const t = this.peek();
          throw new Error(`line ${t.line}: unexpected top-level token ${t.kind} (${t.value})`);
        }
      }

      mod.featureUsages = this.features.slice();
      return mod;
    }

    isConstFn() {
      return (
        this.checkKw("const") &&
        this.peek(1).kind === "Ident" &&
        (this.peek(1).value === "fn" || this.peek(1).value === "unsafe" || this.peek(1).value === "extern")
      );
    }

    parseTypeAlias(vis) {
      this.expectKw("type");
      const name = this.expectIdent();
      const generics = this.parseGenerics();
      this.expect("Eq");
      const target = this.parseType();
      this.expect("Semi");
      return { vis, name, generics, target };
    }

    parseStruct(vis, attrs) {
      this.expectKw("struct");
      const name = this.expectIdent();
      const generics = this.parseGenerics();
      this.skipWhereClause();
      if (this.eat("LParen")) {
        const fields = [];
        let idx = 0;
        while (!this.check("RParen") && !this.atEof()) {
          const fvis = this.parseVisibility();
          const fty = this.parseType();
          fields.push({ vis: fvis, name: String(idx++), ty: fty });
          if (!this.eat("Comma")) break;
        }
        this.expect("RParen");
        this.expect("Semi");
        return { vis, name, generics, repr: attrs.repr, derives: attrs.derives, isTuple: true, fields, ghostFields: [] };
      }
      if (this.eat("Semi")) {
        return { vis, name, generics, repr: attrs.repr, derives: attrs.derives, isTuple: false, fields: [], ghostFields: [] };
      }
      this.expect("LBrace");
      const fields = [];
      const ghostFields = [];
      while (!this.check("RBrace") && !this.atEof()) {
        if (this.rattleMode && this.eatKw("ghost")) {
          const gname = this.expectIdent();
          this.expect("Colon");
          const pred = this.captureDelimited("LBrace", "RBrace");
          ghostFields.push({ name: gname, predicate: pred });
          this.eat("Comma");
          continue;
        }
        const fvis = this.parseVisibility();
        const fname = this.expectIdent();
        this.expect("Colon");
        const fty = this.parseType();
        fields.push({ vis: fvis, name: fname, ty: fty });
        this.eat("Comma");
      }
      this.expect("RBrace");
      return { vis, name, generics, repr: attrs.repr, derives: attrs.derives, isTuple: false, fields, ghostFields };
    }

    parseUnion(vis, attrs) {
      const line = this.peek().line;
      this.expectKw("union");
      const name = this.expectIdent();
      const generics = this.parseGenerics();
      this.skipWhereClause();
      this.features.push({
        feature: "union_types",
        location: `line ${line}: union ${name}`,
        detail: "Rattle lacks `union`; lowered to safe byte-array struct + LE readers/writers",
      });
      this.expect("LBrace");
      const fields = [];
      while (!this.check("RBrace") && !this.atEof()) {
        const fvis = this.parseVisibility();
        const fname = this.expectIdent();
        this.expect("Colon");
        const fty = this.parseType();
        fields.push({ vis: fvis, name: fname, ty: fty });
        this.eat("Comma");
      }
      this.expect("RBrace");
      return { vis, name, generics, repr: attrs.repr, derives: attrs.derives, fields };
    }

    parseEnum(vis, attrs) {
      const line = this.peek().line;
      this.expectKw("enum");
      const name = this.expectIdent();
      const generics = this.parseGenerics();
      this.skipWhereClause();
      if (attrs.repr === "C") {
        this.features.push({
          feature: "repr_c_enum",
          location: `line ${line}: enum ${name}`,
          detail: "Rattle forbids #[repr(C)] on enums; lowered to #[repr(u32)]",
        });
      }
      this.expect("LBrace");
      const variants = [];
      while (!this.check("RBrace") && !this.atEof()) {
        const vname = this.expectIdent();
        const fields = [];
        let discriminant = null;
        if (this.eat("LParen")) {
          while (!this.check("RParen") && !this.atEof()) {
            fields.push(this.parseType());
            if (!this.eat("Comma")) break;
          }
          this.expect("RParen");
        } else if (this.eat("Eq")) {
          const neg = this.eat("Minus");
          const t = this.advance();
          if (t.kind === "Int") discriminant = neg ? -t.value : t.value;
        }
        variants.push({ name: vname, fields, discriminant });
        this.eat("Comma");
      }
      this.expect("RBrace");
      return { vis, name, generics, repr: attrs.repr, derives: attrs.derives, variants };
    }

    parseTrait(vis) {
      this.expectKw("trait");
      const name = this.expectIdent();
      const generics = this.parseGenerics();
      const supertraits = [];
      if (this.eat("Colon")) {
        while (true) {
          supertraits.push(this.expectIdent());
          if (!this.eat("Plus")) break;
        }
      }
      this.skipWhereClause();
      this.expect("LBrace");
      const ghostMembers = [];
      const methods = [];
      while (!this.check("RBrace") && !this.atEof()) {
        const attrs = this.parseOuterAttrs();
        if (this.rattleMode && this.eatKw("ghost")) {
          const gname = this.expectIdent();
          this.expect("Colon");
          const pred = this.captureDelimited("LBrace", "RBrace");
          this.eat("Semi");
          ghostMembers.push({ name: gname, predicate: pred });
          continue;
        }
        this.eatKw("unsafe");
        this.expectKw("fn");
        const mname = this.expectIdent();
        this.parseGenerics();
        const { receiver, params } = this.parseParamList();
        const ret = this.eat("Arrow") ? this.parseType() : "()";
        this.skipWhereClause();
        const contracts = this.parseContracts(attrs);
        const defaultBody = this.check("LBrace") ? this.parseBlock() : (this.expect("Semi"), null);
        methods.push({ name: mname, receiver, params, returnType: ret, contracts, defaultBody });
      }
      this.expect("RBrace");
      return { vis, name, generics, supertraits, ghostMembers, methods };
    }

    parseImpl() {
      this.expectKw("impl");
      const generics = this.parseGenerics();
      const first = this.parseType();
      let traitName = null;
      let targetType = first;
      if (this.eatKw("for")) {
        traitName = first;
        targetType = this.parseType();
      }
      this.skipWhereClause();
      this.expect("LBrace");
      const ghostDefs = [];
      const methods = [];
      while (!this.check("RBrace") && !this.atEof()) {
        const attrs = this.parseOuterAttrs();
        if (this.rattleMode && this.eatKw("ghost")) {
          const gname = this.expectIdent();
          this.expect("Eq");
          const val = this.captureDelimited("LBrace", "RBrace");
          this.eat("Semi");
          ghostDefs.push([gname, val]);
          continue;
        }
        const vis = this.parseVisibility();
        methods.push(this.parseFunction(vis, attrs));
      }
      this.expect("RBrace");
      return { generics, traitName, targetType, ghostDefs, methods };
    }

    parseConst(vis) {
      this.expectKw("const");
      const name = this.expectIdent();
      this.expect("Colon");
      const ty = this.parseType();
      this.expect("Eq");
      const value = this.parseExpr();
      this.expect("Semi");
      return { vis, name, ty, value };
    }

    parseStatic(vis) {
      const line = this.peek().line;
      this.expectKw("static");
      const mutable = this.eatKw("mut");
      const name = this.expectIdent();
      if (mutable) {
        this.features.push({
          feature: "static_mut",
          location: `line ${line}: static mut ${name}`,
          detail: "Rattle lacks `static mut`; lowered to Atomic* / rrcl::SyncCell",
        });
      }
      this.expect("Colon");
      const ty = this.parseType();
      this.expect("Eq");
      const value = this.parseExpr();
      this.expect("Semi");
      return { vis, name, mutable, ty, value };
    }

    parseParamList() {
      this.expect("LParen");
      let receiver = null;
      const params = [];

      if (this.check("And") && this.peek(1).value === "self") {
        this.advance(); this.advance(); receiver = "&self"; this.eat("Comma");
      } else if (this.check("And") && this.peek(1).value === "mut" && this.peek(2).value === "self") {
        this.advance(); this.advance(); this.advance(); receiver = "&mut self"; this.eat("Comma");
      } else if (this.check("And") && this.peek(1).value === "pin" && this.peek(2).value === "mut" && this.peek(3).value === "self") {
        this.advance(); this.advance(); this.advance(); this.advance(); receiver = "&pin mut self"; this.eat("Comma");
      } else if (this.checkKw("self")) {
        this.advance(); receiver = "self"; this.eat("Comma");
      } else if (this.checkKw("mut") && this.peek(1).value === "self") {
        this.advance(); this.advance(); receiver = "mut self"; this.eat("Comma");
      }

      while (!this.check("RParen") && !this.atEof()) {
        const mutable = this.eatKw("mut");
        const name = this.expectIdent();
        this.expect("Colon");
        const ty = this.parseType();
        params.push({ name, mutable, ty });
        if (!this.eat("Comma")) break;
      }
      this.expect("RParen");
      return { receiver, params };
    }

    parseContracts(attrs) {
      const contracts = {
        isTotal: attrs.isTotal,
        neverPanics: attrs.neverPanics,
        unconfined: attrs.unconfined,
        requires: [],
        ensures: [],
      };
      if (this.rattleMode) {
        while (true) {
          if (this.eatKw("requires")) {
            const name = !this.check("LBrace") ? this.expectIdent() : null;
            const expression = this.captureDelimited("LBrace", "RBrace");
            contracts.requires.push({ name, expression });
          } else if (this.eatKw("ensures")) {
            const name = !this.check("LBrace") ? this.expectIdent() : null;
            const expression = this.captureDelimited("LBrace", "RBrace");
            contracts.ensures.push({ name, expression });
          } else break;
        }
      }
      return contracts;
    }

    parseFunction(vis, attrs) {
      const isConst = this.eatKw("const");
      const isUnsafe = this.eatKw("unsafe");
      let isExternC = false;
      if (this.eatKw("extern")) {
        isExternC = true;
        if (this.check("Str")) this.advance();
      }
      this.expectKw("fn");
      const name = this.expectIdent();
      const generics = this.parseGenerics();
      const { receiver, params } = this.parseParamList();
      const returnType = this.eat("Arrow") ? this.parseType() : "()";
      this.skipWhereClause();
      const contracts = this.parseContracts(attrs);
      const body = this.parseBlock();
      const fn = { vis, name, generics, receiver, isUnsafe, isConst, isExternC, params, returnType, contracts, body, lowIR: null };
      fn.lowIR = lowerToLowIR(fn);
      return fn;
    }

    parseTypeArgs() {
      this.expect("Lt");
      const args = [];
      while (!this.check("Gt") && !this.check("Shr") && !this.atEof()) {
        args.push(this.parseType());
        if (!this.eat("Comma")) break;
      }
      if (this.check("Shr")) {
        const cur = this.tokens[this.pos];
        this.tokens[this.pos] = { ...cur, kind: "Gt", value: ">", start: cur.start + 1 };
      } else {
        this.expect("Gt");
      }
      return args;
    }

    parseType() {
      if (this.eat("And")) {
        const m = this.eatKw("mut") ? "mut " : "";
        return `&${m}${this.parseType()}`;
      }
      if (this.eat("Star")) {
        const m = this.eatKw("mut") ? "mut " : (this.eatKw("const"), "const ");
        return `*${m}${this.parseType()}`;
      }
      if (this.eat("Bang")) return "!";
      if (this.eat("LParen")) {
        if (this.eat("RParen")) return "()";
        const elems = [];
        while (!this.check("RParen") && !this.atEof()) {
          elems.push(this.parseType());
          if (!this.eat("Comma")) break;
        }
        this.expect("RParen");
        return `(${elems.join(", ")})`;
      }
      if (this.eat("LBracket")) {
        const elem = this.parseType();
        if (this.eat("Semi")) {
          const n = this.expect("Int").value;
          this.expect("RBracket");
          return `[${elem}; ${n}]`;
        }
        this.expect("RBracket");
        return `[${elem}]`;
      }
      let full = this.expectIdent();
      while (this.eat("ColonColon")) full += "::" + this.expectIdent();
      if (this.check("Lt")) {
        const start = this.peek().start;
        let depth = 0;
        while (!this.atEof()) {
          if (this.check("Shr")) {
            if (depth >= 2) {
              const t = this.advance();
              depth -= 2;
              if (depth === 0) { full += this.src.slice(start, t.end); break; }
            } else {
              const endOne = this.tokens[this.pos].start + 1;
              this.tokens[this.pos] = { ...this.tokens[this.pos], kind: "Gt", value: ">", start: endOne };
              depth = Math.max(0, depth - 1);
              if (depth === 0) { full += this.src.slice(start, endOne); break; }
            }
            continue;
          }
          const t = this.advance();
          if (t.kind === "Lt") depth++;
          else if (t.kind === "Gt") {
            depth--;
            if (depth === 0) {
              full += this.src.slice(start, t.end);
              break;
            }
          }
        }
      }
      return full;
    }

    parseBlock() {
      this.expect("LBrace");
      const stmts = [];
      while (!this.check("RBrace") && !this.atEof()) {
        if (this.eat("Semi")) continue;
        stmts.push(this.parseStmt());
      }
      this.expect("RBrace");
      return stmts;
    }

    parseStmt() {
      if (this.eatKw("let")) {
        const mutable = this.eatKw("mut");
        const name = this.expectIdent();
        const ty = this.eat("Colon") ? this.parseType() : null;
        this.expect("Eq");
        const value = this.parseExpr();
        this.expect("Semi");
        return { kind: "Let", name, mutable, ty, value };
      }
      if (this.eatKw("return")) {
        if (this.eat("Semi")) return { kind: "Return", value: null };
        const value = this.parseExpr();
        this.eat("Semi");
        return { kind: "Return", value };
      }
      if (this.eatKw("while")) {
        if (this.eatKw("let")) {
          const pattern = this.parsePattern();
          this.expect("Eq");
          const expr = this.parseExpr(false);
          const body = this.parseBlock();
          return { kind: "WhileLet", pattern, expr, body };
        }
        const condition = this.parseExpr(false);
        const body = this.parseBlock();
        return { kind: "While", condition, body };
      }
      if (this.eatKw("for")) {
        let prefix = "";
        if (this.eat("And")) {
          prefix += "&";
          if (this.eatKw("mut")) prefix += "mut ";
        }
        const variable = prefix + this.expectIdent();
        this.expectKw("in");
        const iter = this.parseExpr(false);
        const body = this.parseBlock();
        return { kind: "For", variable, iter, body };
      }
      if (this.eatKw("loop")) {
        return { kind: "Loop", body: this.parseBlock() };
      }
      if (this.eatKw("break")) {
        this.eat("Semi");
        return { kind: "Break" };
      }
      if (this.eatKw("continue")) {
        this.eat("Semi");
        return { kind: "Continue" };
      }
      if (this.checkKw("if")) return this.parseIfStmt();
      if (this.checkKw("match")) {
        const m = this.parseMatchExpr();
        if (this.eat("Semi")) return { kind: "Match", scrutinee: m.scrutinee, arms: m.arms };
        if (this.check("RBrace")) return { kind: "TailExpr", expr: m };
        return { kind: "Match", scrutinee: m.scrutinee, arms: m.arms };
      }
      if (this.rattleMode && this.checkKw("prove") && this.peek(1).kind === "Bang") {
        this.advance(); this.advance();
        const prop = this.captureDelimited("LBrace", "RBrace");
        this.eat("Semi");
        return { kind: "Prove", proposition: prop };
      }

      const expr = this.parseExpr(true);
      if (this.eat("Eq")) {
        const value = this.parseExpr(true);
        this.expect("Semi");
        return { kind: "Assign", target: expr, value };
      }
      if (COMPOUND_OPS[this.peek().kind]) {
        const op = COMPOUND_OPS[this.advance().kind];
        const value = this.parseExpr(true);
        this.expect("Semi");
        return { kind: "CompoundAssign", target: expr, op, value, overflow: this.defaultOverflow };
      }
      if (this.eat("Semi")) return { kind: "Expr", expr };
      if (expr.kind === "Block" && !this.check("RBrace")) return { kind: "Expr", expr };
      return { kind: "TailExpr", expr };
    }

    parseIfStmt() {
      this.expectKw("if");
      if (this.eatKw("let")) {
        const pattern = this.parsePattern();
        this.expect("Eq");
        const expr = this.parseExpr(false);
        const thenBranch = this.parseBlock();
        let elseBranch = null;
        if (this.eatKw("else")) {
          elseBranch = this.checkKw("if") ? [this.parseIfStmt()] : this.parseBlock();
        }
        this.eat("Semi");
        return { kind: "IfLet", pattern, expr, thenBranch, elseBranch };
      }
      const condition = this.parseExpr(false);
      const thenBranch = this.parseBlock();
      let elseBranch = null;
      if (this.eatKw("else")) {
        elseBranch = this.checkKw("if") ? [this.parseIfStmt()] : this.parseBlock();
      }
      if (!this.check("Semi") && this.check("RBrace") && elseBranch !== null) {
        return { kind: "TailExpr", expr: { kind: "If", condition, thenBranch, elseBranch } };
      }
      this.eat("Semi");
      return { kind: "If", condition, thenBranch, elseBranch };
    }

    parseMatchExpr() {
      this.expectKw("match");
      const scrutinee = this.parseExpr(false);
      this.expect("LBrace");
      const arms = [];
      while (!this.check("RBrace") && !this.atEof()) {
        const pattern = this.parsePattern();
        const guard = this.eatKw("if") ? this.parseExpr(true) : null;
        this.expect("FatArrow");
        const body = this.check("LBrace") ? this.parseBlock() : [{ kind: "TailExpr", expr: this.parseExpr(true) }];
        this.eat("Comma");
        arms.push({ pattern, guard, body });
      }
      this.expect("RBrace");
      return { kind: "Match", scrutinee, arms };
    }

    parsePattern() {
      const parts = [this.parseSinglePattern()];
      while (this.eat("Or")) parts.push(this.parseSinglePattern());
      return parts.join(" | ");
    }

    parseSinglePattern() {
      const t = this.peek();
      if (t.kind === "And") {
        this.advance();
        const m = this.eatKw("mut") ? "mut " : "";
        return `&${m}${this.parseSinglePattern()}`;
      }
      if (t.kind === "Int") { this.advance(); return String(t.value); }
      if (t.kind === "Minus") { this.advance(); return "-" + this.expect("Int").value; }
      if (t.kind === "Char") { this.advance(); return `'${t.value}'`; }
      if (t.kind === "Str") { this.advance(); return JSON.stringify(t.value); }
      if (t.kind === "LParen") {
        this.advance();
        if (this.eat("RParen")) return "()";
        const items = [];
        while (!this.check("RParen") && !this.atEof()) {
          items.push(this.parsePattern());
          if (!this.eat("Comma")) break;
        }
        this.expect("RParen");
        return `(${items.join(", ")})`;
      }
      if (t.kind === "Ident") {
        this.advance();
        if (t.value === "mut") return `mut ${this.expectIdent()}`;
        let p = t.value;
        while (this.eat("ColonColon")) p += "::" + this.expectIdent();
        if (this.eat("LParen")) {
          const fs = [];
          while (!this.check("RParen") && !this.atEof()) {
            fs.push(this.parsePattern());
            if (!this.eat("Comma")) break;
          }
          this.expect("RParen");
          return `${p}(${fs.join(", ")})`;
        }
        if (this.eat("LBrace")) {
          const fs = [];
          while (!this.check("RBrace") && !this.atEof()) {
            if (this.eat("DotDot")) { fs.push(".."); break; }
            const fn = this.expectIdent();
            fs.push(this.eat("Colon") ? `${fn}: ${this.parsePattern()}` : fn);
            if (!this.eat("Comma")) break;
          }
          this.expect("RBrace");
          return `${p} { ${fs.join(", ")} }`;
        }
        return p;
      }
      throw new Error(`line ${t.line}: unexpected token in pattern: ${t.kind}`);
    }

    parseExpr(allowStruct = true) {
      const left = this.parseBinary(0, allowStruct);
      if (this.eat("DotDotEq")) {
        return { kind: "Range", start: left, end: this.parseBinary(0, allowStruct), inclusive: true };
      }
      if (this.eat("DotDot")) {
        const stop = ["LBrace", "RBracket", "RParen", "Semi", "Comma"].includes(this.peek().kind);
        return { kind: "Range", start: left, end: stop ? null : this.parseBinary(0, allowStruct), inclusive: false };
      }
      return left;
    }

    parseBinary(minPrec, allowStruct) {
      let left = this.parseCast(allowStruct);
      while (BINARY_PREC[this.peek().kind]) {
        const [prec, op] = BINARY_PREC[this.peek().kind];
        if (prec < minPrec) break;
        this.advance();
        const right = this.parseBinary(prec + 1, allowStruct);
        left = { kind: "Binary", op, left, right, overflow: this.defaultOverflow };
      }
      return left;
    }

    parseCast(allowStruct) {
      let expr = this.parseUnary(allowStruct);
      while (this.eatKw("as")) {
        expr = { kind: "Cast", expr, ty: this.parseType() };
      }
      return expr;
    }

    parseUnary(allowStruct) {
      if (this.eat("Minus")) return { kind: "Unary", op: "-", operand: this.parseUnary(allowStruct) };
      if (this.eat("Bang")) return { kind: "Unary", op: "!", operand: this.parseUnary(allowStruct) };
      if (this.eat("Star")) return { kind: "Unary", op: "*", operand: this.parseUnary(allowStruct) };
      if (this.eat("And")) {
        const op = this.eatKw("mut") ? "&mut " : "&";
        return { kind: "Unary", op, operand: this.parseUnary(allowStruct) };
      }
      return this.parsePostfix(allowStruct);
    }

    parsePostfix(allowStruct) {
      let expr = this.parsePrimary(allowStruct);
      while (true) {
        if (this.eat("Dot")) {
          const member = this.check("Int") ? String(this.advance().value) : this.expectIdent();
          if (this.check("ColonColon") && this.peek(1).kind === "Lt") {
            this.advance();
            this.parseTypeArgs();
          }
          if (this.eat("LParen")) {
            expr = { kind: "MethodCall", receiver: expr, method: member, args: this.parseArgList() };
          } else {
            expr = { kind: "Field", base: expr, field: member };
          }
        } else if (this.eat("LBracket")) {
          const index = this.parseExpr(true);
          this.expect("RBracket");
          expr = { kind: "Index", base: expr, index };
        } else if (this.eat("Question")) {
          expr = { kind: "Try", inner: expr };
        } else break;
      }
      return expr;
    }

    parseArgList() {
      const args = [];
      while (!this.check("RParen") && !this.atEof()) {
        args.push(this.parseExpr(true));
        if (!this.eat("Comma")) break;
      }
      this.expect("RParen");
      return args;
    }

    parsePrimary(allowStruct) {
      const t = this.peek();
      if (t.kind === "Int") { this.advance(); return { kind: "Literal", lit: "Int", value: t.value }; }
      if (t.kind === "Str") { this.advance(); return { kind: "Literal", lit: "Str", value: t.value }; }
      if (t.kind === "Char") { this.advance(); return { kind: "Literal", lit: "Char", value: t.value }; }
      if (t.kind === "OrOr") {
        this.advance();
        return { kind: "Closure", params: [], body: this.parseExpr(true) };
      }
      if (t.kind === "Or") {
        this.advance();
        const params = [];
        while (!this.check("Or") && !this.atEof()) {
          const pn = this.expectIdent();
          const pt = this.eat("Colon") ? this.parseType() : null;
          params.push([pn, pt]);
          if (!this.eat("Comma")) break;
        }
        this.expect("Or");
        if (this.eat("Arrow")) this.parseType();
        return { kind: "Closure", params, body: this.parseExpr(true) };
      }
      if (t.kind === "LParen") {
        this.advance();
        if (this.eat("RParen")) return { kind: "Literal", lit: "Unit", value: "()" };
        const first = this.parseExpr(true);
        if (this.eat("Comma")) {
          const items = [first];
          while (!this.check("RParen") && !this.atEof()) {
            items.push(this.parseExpr(true));
            if (!this.eat("Comma")) break;
          }
          this.expect("RParen");
          return { kind: "Tuple", items };
        }
        this.expect("RParen");
        return first;
      }
      if (t.kind === "LBracket") {
        this.advance();
        if (this.eat("RBracket")) return { kind: "ArrayInit", items: [] };
        const first = this.parseExpr(true);
        if (this.eat("Semi")) {
          const count = this.expect("Int").value;
          this.expect("RBracket");
          return { kind: "ArrayRepeat", value: first, count };
        }
        const items = [first];
        while (this.eat("Comma")) {
          if (this.check("RBracket")) break;
          items.push(this.parseExpr(true));
        }
        this.expect("RBracket");
        return { kind: "ArrayInit", items };
      }
      if (t.kind === "LBrace") return { kind: "Block", stmts: this.parseBlock() };
      if (t.kind === "Ident" && (t.value === "true" || t.value === "false")) {
        this.advance();
        return { kind: "Literal", lit: "Bool", value: t.value === "true" };
      }
      if (t.kind === "Ident" && t.value === "match") return this.parseMatchExpr();
      if (t.kind === "Ident" && t.value === "if") {
        this.advance();
        const condition = this.parseExpr(false);
        const thenBranch = this.parseBlock();
        let elseBranch = null;
        if (this.eatKw("else")) {
          elseBranch = this.checkKw("if")
            ? [{ kind: "TailExpr", expr: this.parsePrimary(allowStruct) }]
            : this.parseBlock();
        }
        return { kind: "If", condition, thenBranch, elseBranch };
      }
      if (t.kind === "Ident") {
        const name = this.advance().value;
        const segs = [name];
        let typeArgs = [];
        while (this.eat("ColonColon")) {
          if (this.check("Lt")) {
            typeArgs = this.parseTypeArgs();
          } else {
            segs.push(this.expectIdent());
          }
        }
        const full = segs.join("::");
        if (this.eat("Bang")) {
          const baseMacro = segs[segs.length - 1];
          if (baseMacro === "asm") {
            this.features.push({
              feature: "asm_macro",
              location: `line ${t.line}: ${full}!(...)`,
              detail: "Rattle does not support Rust's `asm!` macro; use verified `asm fn`",
            });
          } else if (baseMacro === "include_bytes" || baseMacro === "include_str") {
            this.features.push({
              feature: "include_bytes",
              location: `line ${t.line}: ${full}!(...)`,
              detail: "Rattle lacks include_bytes!/include_str!; materialize into const array",
            });
          }
          let rawArgs = "";
          if (this.check("LParen")) rawArgs = this.captureDelimited("LParen", "RParen");
          else if (this.check("LBrace")) rawArgs = this.captureDelimited("LBrace", "RBrace");
          else if (this.check("LBracket")) rawArgs = this.captureDelimited("LBracket", "RBracket");
          return { kind: "MacroCall", name: full, rawArgs };
        }
        if (this.eat("LParen")) return { kind: "Call", callee: full, typeArgs, args: this.parseArgList() };
        if (allowStruct && this.check("LBrace")) {
          this.advance();
          const fields = [];
          while (!this.check("RBrace") && !this.atEof()) {
            const fn = this.expectIdent();
            const fv = this.eat("Colon") ? this.parseExpr(true) : { kind: "Var", name: fn };
            fields.push([fn, fv]);
            if (!this.eat("Comma")) break;
          }
          this.expect("RBrace");
          return { kind: "StructInit", name: full, fields };
        }
        return segs.length === 1 ? { kind: "Var", name } : { kind: "Path", segs };
      }
      throw new Error(`line ${t.line}: unexpected token in expression: ${t.kind} (${t.value})`);
    }
  }

  // ==========================================================================
  // 4. RBIR-L (CFG / SSA BasicBlocks Builder & Validator)
  // ==========================================================================
  function lowerToLowIR(fn) {
    let nextVal = 0;
    const blocks = [{ id: 0, instructions: [], terminator: { kind: "Unreachable" } }];
    let cur = 0;
    const env = new Map();
    const loopStack = [];

    if (fn.receiver) env.set("self", `%v${nextVal++}`);
    for (const p of fn.params) env.set(p.name, `%v${nextVal++}`);

    const freshVal = () => `%v${nextVal++}`;
    const freshBlock = () => {
      const id = blocks.length;
      blocks.push({ id, instructions: [], terminator: { kind: "Unreachable" } });
      return id;
    };
    const emit = (inst) => blocks[cur].instructions.push(inst);
    const term = (t) => {
      if (blocks[cur].terminator.kind === "Unreachable") blocks[cur].terminator = t;
    };
    const isTerm = () => blocks[cur].terminator.kind !== "Unreachable";

    function lowerExpr(e) {
      switch (e.kind) {
        case "Literal": return `${e.value}`;
        case "Var": return env.get(e.name) || `@${e.name}`;
        case "Path": return `@${e.segs.join("::")}`;
        case "Binary": {
          const l = lowerExpr(e.left), r = lowerExpr(e.right), d = freshVal();
          emit(`${d} = bin(${e.op}, ${l}, ${r}) [overflow=${e.overflow}]`);
          return d;
        }
        case "Unary": {
          const x = lowerExpr(e.operand), d = freshVal();
          if (e.op === "&" || e.op === "&mut ") {
            emit(`${d} = ownership.borrow(${e.op === "&mut " ? "mut" : "imm"}, ${x})`);
          } else {
            emit(`${d} = unary(${e.op}, ${x})`);
          }
          return d;
        }
        case "Cast": return lowerExpr(e.expr);
        case "Try": {
          const v = lowerExpr(e.inner);
          const okBB = freshBlock(), errBB = freshBlock(), d = freshVal();
          term({ kind: "Switch", disc: v, targets: [["Ok", okBB]], otherwise: errBB });
          cur = errBB; term({ kind: "Return", value: v });
          cur = okBB; return d;
        }
        case "Call": {
          const args = e.args.map(lowerExpr), d = freshVal();
          emit(`${d} = call @${e.callee}(${args.join(", ")})`);
          return d;
        }
        case "MethodCall": {
          const args = [lowerExpr(e.receiver), ...e.args.map(lowerExpr)], d = freshVal();
          emit(`${d} = call .${e.method}(${args.join(", ")})`);
          return d;
        }
        case "Field": {
          const b = lowerExpr(e.base), d = freshVal();
          emit(`${d} = load ${b}.${e.field}`);
          return d;
        }
        case "Index": {
          const b = lowerExpr(e.base), idx = lowerExpr(e.index), d = freshVal();
          emit(`${d} = call @core::index(${b}, ${idx})`);
          return d;
        }
        case "Match": {
          const disc = lowerExpr(e.scrutinee), joinBB = freshBlock(), res = freshVal();
          const targets = [], armBBs = [];
          for (const arm of e.arms) {
            const bb = freshBlock();
            targets.push([arm.pattern, bb]);
            armBBs.push(bb);
          }
          term({ kind: "Switch", disc, targets, otherwise: armBBs[armBBs.length - 1] ?? joinBB });
          e.arms.forEach((arm, idx) => {
            cur = armBBs[idx];
            const v = lowerStmts(arm.body);
            if (v !== null) emit(`store ${res} = ${v}`);
            if (!isTerm()) term({ kind: "Jump", target: joinBB });
          });
          cur = joinBB; return res;
        }
        case "If": {
          const c = lowerExpr(e.condition);
          const tBB = freshBlock(), eBB = freshBlock(), jBB = freshBlock(), res = freshVal();
          term({ kind: "Branch", cond: c, thenBB: tBB, elseBB: eBB });
          cur = tBB; const tv = lowerStmts(e.thenBranch);
          if (tv !== null) emit(`store ${res} = ${tv}`);
          if (!isTerm()) term({ kind: "Jump", target: jBB });
          cur = eBB;
          if (e.elseBranch) {
            const ev = lowerStmts(e.elseBranch);
            if (ev !== null) emit(`store ${res} = ${ev}`);
          }
          if (!isTerm()) term({ kind: "Jump", target: jBB });
          cur = jBB; return res;
        }
        default: {
          const d = freshVal();
          emit(`${d} = ${e.kind.toLowerCase()}()`);
          return d;
        }
      }
    }

    function lowerStmts(stmts) {
      let tail = null;
      for (const s of stmts) {
        if (isTerm()) break;
        switch (s.kind) {
          case "Let": {
            const v = lowerExpr(s.value), d = freshVal();
            emit(`${d} = ownership.move(${v}) ; let ${s.name}`);
            env.set(s.name, d);
            break;
          }
          case "Assign": {
            const rhs = lowerExpr(s.value), lhs = lowerExpr(s.target);
            emit(`store ${lhs} = ${rhs}`);
            break;
          }
          case "CompoundAssign": {
            const lhs = lowerExpr(s.target), rhs = lowerExpr(s.value), tmp = freshVal();
            emit(`${tmp} = bin(${s.op}, ${lhs}, ${rhs}) [overflow=${s.overflow}]`);
            emit(`store ${lhs} = ${tmp}`);
            break;
          }
          case "Return":
            term({ kind: "Return", value: s.value ? lowerExpr(s.value) : null });
            break;
          case "While": {
            const cBB = freshBlock(), bBB = freshBlock(), xBB = freshBlock();
            term({ kind: "Jump", target: cBB });
            cur = cBB;
            term({ kind: "Branch", cond: lowerExpr(s.condition), thenBB: bBB, elseBB: xBB });
            loopStack.push([cBB, xBB]);
            cur = bBB; lowerStmts(s.body);
            if (!isTerm()) term({ kind: "Jump", target: cBB });
            loopStack.pop();
            cur = xBB;
            break;
          }
          case "WhileLet": {
            const cBB = freshBlock(), bBB = freshBlock(), xBB = freshBlock();
            term({ kind: "Jump", target: cBB });
            cur = cBB;
            const disc = lowerExpr(s.expr);
            term({ kind: "Switch", disc, targets: [[s.pattern, bBB]], otherwise: xBB });
            loopStack.push([cBB, xBB]);
            cur = bBB; lowerStmts(s.body);
            if (!isTerm()) term({ kind: "Jump", target: cBB });
            loopStack.pop();
            cur = xBB;
            break;
          }
          case "For": {
            const it = lowerExpr(s.iter);
            const hBB = freshBlock(), bBB = freshBlock(), xBB = freshBlock();
            term({ kind: "Jump", target: hBB });
            cur = hBB;
            const nv = freshVal();
            emit(`${nv} = call @iter::next(${it}) ; for ${s.variable}`);
            env.set(s.variable, nv);
            term({ kind: "Branch", cond: nv, thenBB: bBB, elseBB: xBB });
            loopStack.push([hBB, xBB]);
            cur = bBB; lowerStmts(s.body);
            if (!isTerm()) term({ kind: "Jump", target: hBB });
            loopStack.pop();
            cur = xBB;
            break;
          }
          case "Loop": {
            const bBB = freshBlock(), xBB = freshBlock();
            term({ kind: "Jump", target: bBB });
            loopStack.push([bBB, xBB]);
            cur = bBB; lowerStmts(s.body);
            if (!isTerm()) term({ kind: "Jump", target: bBB });
            loopStack.pop();
            cur = xBB;
            break;
          }
          case "Break":
            if (loopStack.length) term({ kind: "Jump", target: loopStack[loopStack.length - 1][1] });
            break;
          case "Continue":
            if (loopStack.length) term({ kind: "Jump", target: loopStack[loopStack.length - 1][0] });
            break;
          case "If":
            lowerExpr({ kind: "If", condition: s.condition, thenBranch: s.thenBranch, elseBranch: s.elseBranch });
            break;
          case "IfLet":
            lowerExpr({
              kind: "Match",
              scrutinee: s.expr,
              arms: [
                { pattern: s.pattern, guard: null, body: s.thenBranch },
                { pattern: "_", guard: null, body: s.elseBranch || [] },
              ],
            });
            break;
          case "Match":
            lowerExpr({ kind: "Match", scrutinee: s.scrutinee, arms: s.arms });
            break;
          case "Prove":
            emit(`prove! { ${s.proposition} }`);
            break;
          case "Expr":
            lowerExpr(s.expr);
            break;
          case "TailExpr":
            tail = lowerExpr(s.expr);
            break;
        }
      }
      return tail;
    }

    const tail = lowerStmts(fn.body);
    if (!isTerm()) term({ kind: "Return", value: tail });
    return { name: fn.name, entry: 0, blocks };
  }

  function validateModule(mod) {
    const errors = [];
    const seen = new Set();
    const checkLow = (qname, low) => {
      const ids = new Set(low.blocks.map((b) => b.id));
      for (const bb of low.blocks) {
        const t = bb.terminator;
        if (t.kind === "Jump" && !ids.has(t.target)) errors.push(`${qname} bb${bb.id}: bad jump bb${t.target}`);
        if (t.kind === "Branch" && (!ids.has(t.thenBB) || !ids.has(t.elseBB))) errors.push(`${qname} bb${bb.id}: bad branch`);
        if (t.kind === "Switch") {
          for (const [, tb] of t.targets) if (!ids.has(tb)) errors.push(`${qname} bb${bb.id}: bad switch target`);
          if (!ids.has(t.otherwise)) errors.push(`${qname} bb${bb.id}: bad switch otherwise`);
        }
      }
    };
    for (const f of mod.functions) {
      if (seen.has(f.name)) errors.push(`duplicate function \`${f.name}\``);
      seen.add(f.name);
      if (f.lowIR) checkLow(f.name, f.lowIR);
    }
    for (const imp of mod.impls) {
      for (const m of imp.methods) if (m.lowIR) checkLow(`${imp.targetType}::${m.name}`, m.lowIR);
    }
    return errors;
  }

  // ==========================================================================
  // 5. Semantic Lowering Passes
  // ==========================================================================
  function makeLeReader(fname, fty, offset, sz) {
    if (!["u8", "u16", "u32", "u64"].includes(fty)) return null;
    let acc = null;
    for (let b = 0; b < sz; b++) {
      const byteCast = {
        kind: "Cast",
        expr: {
          kind: "Index",
          base: { kind: "Field", base: { kind: "Var", name: "self" }, field: "raw" },
          index: { kind: "Literal", lit: "Int", value: offset + b },
        },
        ty: fty,
      };
      const shifted = b === 0 ? byteCast : {
        kind: "Binary",
        op: "<<",
        left: byteCast,
        right: { kind: "Literal", lit: "Int", value: b * 8 },
        overflow: "Wrapping",
      };
      acc = acc === null ? shifted : { kind: "Binary", op: "|", left: acc, right: shifted, overflow: "Wrapping" };
    }
    const m = {
      vis: "pub",
      name: `read_${fname}`,
      generics: [],
      receiver: "&self",
      isUnsafe: false,
      isConst: false,
      isExternC: false,
      params: [],
      returnType: fty,
      contracts: { isTotal: false, neverPanics: false, unconfined: false, requires: [], ensures: [] },
      body: [{ kind: "TailExpr", expr: acc }],
      lowIR: null,
    };
    m.lowIR = lowerToLowIR(m);
    return m;
  }

  function makeLeWriter(fname, fty, offset, sz) {
    if (!["u8", "u16", "u32", "u64"].includes(fty)) return null;
    const stmts = [];
    for (let b = 0; b < sz; b++) {
      const shifted = b === 0
        ? { kind: "Var", name: "value" }
        : { kind: "Binary", op: ">>", left: { kind: "Var", name: "value" }, right: { kind: "Literal", lit: "Int", value: b * 8 }, overflow: "Wrapping" };
      const masked = {
        kind: "Cast",
        expr: { kind: "Binary", op: "&", left: shifted, right: { kind: "Literal", lit: "Int", value: 255 }, overflow: "Wrapping" },
        ty: "u8",
      };
      stmts.push({
        kind: "Assign",
        target: {
          kind: "Index",
          base: { kind: "Field", base: { kind: "Var", name: "self" }, field: "raw" },
          index: { kind: "Literal", lit: "Int", value: offset + b },
        },
        value: masked,
      });
    }
    const m = {
      vis: "pub",
      name: `write_${fname}`,
      generics: [],
      receiver: "&mut self",
      isUnsafe: false,
      isConst: false,
      isExternC: false,
      params: [{ name: "value", mutable: false, ty: fty }],
      returnType: "()",
      contracts: { isTotal: false, neverPanics: false, unconfined: false, requires: [], ensures: [] },
      body: stmts,
      lowIR: null,
    };
    m.lowIR = lowerToLowIR(m);
    return m;
  }

  function runPackedStructLowering(mod) {
    const diags = [];
    const newImpls = [];
    for (const s of mod.structs) {
      if (s.repr !== "Packed") continue;
      let offset = 0;
      const layouts = [];
      let allKnown = true;
      for (const f of s.fields) {
        const sz = fixedByteSize(f.ty);
        if (sz === null) { allKnown = false; break; }
        layouts.push({ name: f.name, ty: f.ty, offset, sz });
        offset += sz;
      }
      if (allKnown && offset > 0) {
        s.repr = "C";
        s.fields = [{ vis: "pub", name: "raw", ty: `[u8; ${offset}]` }];
        const methods = [];
        for (const fl of layouts) {
          const rm = makeLeReader(fl.name, fl.ty, fl.offset, fl.sz);
          const wm = makeLeWriter(fl.name, fl.ty, fl.offset, fl.sz);
          if (rm) methods.push(rm);
          if (wm) methods.push(wm);
        }
        if (methods.length) {
          newImpls.push({ generics: s.generics.slice(), traitName: null, targetType: s.name, ghostDefs: [], methods });
        }
        diags.push({
          level: "Info",
          feature: "repr_packed",
          strategy: "lowering",
          message: `Lowered #[repr(packed)] struct \`${s.name}\` -> #[repr(C)] \`raw: [u8; ${offset}]\` + ${methods.length} safe LE read/write method(s)`,
        });
      }
    }
    mod.impls.push(...newImpls);
    return diags;
  }

  function runUnionLowering(mod) {
    const diags = [];
    const unions = mod.unions.splice(0, mod.unions.length);
    for (const u of unions) {
      let maxSz = 0;
      for (const f of u.fields) {
        const sz = fixedByteSize(f.ty);
        if (sz && sz > maxSz) maxSz = sz;
      }
      if (maxSz === 0) maxSz = 8;
      const derives = u.derives.slice();
      if (!derives.includes("Copy")) derives.push("Copy");
      if (!derives.includes("Clone")) derives.push("Clone");
      mod.structs.push({
        vis: u.vis,
        name: u.name,
        generics: u.generics.slice(),
        repr: "C",
        derives,
        isTuple: false,
        fields: [{ vis: "pub", name: "raw", ty: `[u8; ${maxSz}]` }],
        ghostFields: [],
      });
      const methods = [];
      for (const f of u.fields) {
        const sz = fixedByteSize(f.ty);
        if (sz) {
          const rm = makeLeReader(f.name, f.ty, 0, sz);
          const wm = makeLeWriter(f.name, f.ty, 0, sz);
          if (rm) methods.push(rm);
          if (wm) methods.push(wm);
        }
      }
      if (methods.length) {
        mod.impls.push({ generics: u.generics.slice(), traitName: null, targetType: u.name, ghostDefs: [], methods });
      }
      diags.push({
        level: "Info",
        feature: "union_types",
        strategy: "lowering",
        message: `Lowered \`union ${u.name}\` -> #[repr(C)] \`raw: [u8; ${maxSz}]\` + ${methods.length} LE overlay method(s)`,
      });
    }
    return diags;
  }

  function runIfLetLowering(mod) {
    let count = 0;
    const walkExpr = (e) => {
      if (!e || typeof e !== "object") return;
      if (e.left) walkExpr(e.left);
      if (e.right) walkExpr(e.right);
      if (e.operand) walkExpr(e.operand);
      if (e.expr) walkExpr(e.expr);
      if (e.inner) walkExpr(e.inner);
      if (e.receiver) walkExpr(e.receiver);
      if (e.base) walkExpr(e.base);
      if (e.index) walkExpr(e.index);
      if (e.body) walkExpr(e.body);
      if (e.args) e.args.forEach(walkExpr);
      if (e.items) e.items.forEach(walkExpr);
      if (e.condition) walkExpr(e.condition);
      if (e.thenBranch) walkStmts(e.thenBranch);
      if (e.elseBranch) walkStmts(e.elseBranch);
      if (e.scrutinee) walkExpr(e.scrutinee);
      if (e.arms) e.arms.forEach((a) => walkStmts(a.body));
      if (e.stmts) walkStmts(e.stmts);
    };
    const walkStmts = (stmts) => {
      for (let i = 0; i < stmts.length; i++) {
        const s = stmts[i];
        if (s.kind === "IfLet") {
          walkExpr(s.expr);
          walkStmts(s.thenBranch);
          if (s.elseBranch) walkStmts(s.elseBranch);
          stmts[i] = {
            kind: "Match",
            scrutinee: s.expr,
            arms: [
              { pattern: s.pattern, guard: null, body: s.thenBranch },
              { pattern: "_", guard: null, body: s.elseBranch || [] },
            ],
          };
          count++;
          continue;
        }
        if (s.kind === "WhileLet") {
          walkExpr(s.expr);
          walkStmts(s.body);
          stmts[i] = {
            kind: "Loop",
            body: [
              {
                kind: "Match",
                scrutinee: s.expr,
                arms: [
                  { pattern: s.pattern, guard: null, body: s.body },
                  { pattern: "_", guard: null, body: [{ kind: "Break" }] },
                ],
              },
            ],
          };
          count++;
          continue;
        }
        if (s.value) walkExpr(s.value);
        if (s.target) walkExpr(s.target);
        if (s.expr) walkExpr(s.expr);
        if (s.condition) walkExpr(s.condition);
        if (s.iter) walkExpr(s.iter);
        if (s.body) walkStmts(s.body);
        if (s.thenBranch) walkStmts(s.thenBranch);
        if (s.elseBranch) walkStmts(s.elseBranch);
        if (s.scrutinee) walkExpr(s.scrutinee);
        if (s.arms) s.arms.forEach((a) => walkStmts(a.body));
      }
    };
    for (const f of mod.functions) { walkStmts(f.body); f.lowIR = lowerToLowIR(f); }
    for (const imp of mod.impls) for (const m of imp.methods) { walkStmts(m.body); m.lowIR = lowerToLowIR(m); }
    return count > 0
      ? [{ level: "Info", feature: "if_let_lowering", strategy: "lowering", message: `Lowered ${count} \`if let\`/\`while let\` statement(s) into canonical exhaustive \`match\`` }]
      : [];
  }

  function runMonomorphization(mod) {
    const genericFns = new Map();
    for (const f of mod.functions) {
      if (f.generics && f.generics.length > 0) genericFns.set(f.name, f);
    }
    if (!genericFns.size) return [];

    const specialized = new Map();
    const sanitize = (ty) => ty.replace(/[^A-Za-z0-9]+/g, "_").replace(/^_+|_+$/g, "");
    const substType = (ty, map) => {
      if (map.has(ty)) return map.get(ty);
      let out = ty;
      for (const [k, v] of map.entries()) {
        out = out.replace(new RegExp(`\\b${k}\\b`, "g"), v);
      }
      return out;
    };
    const deepClone = (obj) => JSON.parse(JSON.stringify(obj));

    const substExpr = (e, map) => {
      if (!e || typeof e !== "object") return;
      if (e.kind === "Cast") e.ty = substType(e.ty, map);
      if (e.kind === "Call" && e.typeArgs) e.typeArgs = e.typeArgs.map((t) => substType(t, map));
      if (e.kind === "Closure") e.params = e.params.map(([n, t]) => [n, t ? substType(t, map) : null]);
      if (e.left) substExpr(e.left, map);
      if (e.right) substExpr(e.right, map);
      if (e.operand) substExpr(e.operand, map);
      if (e.expr) substExpr(e.expr, map);
      if (e.inner) substExpr(e.inner, map);
      if (e.receiver) substExpr(e.receiver, map);
      if (e.base) substExpr(e.base, map);
      if (e.index) substExpr(e.index, map);
      if (e.body) substExpr(e.body, map);
      if (e.args) e.args.forEach((a) => substExpr(a, map));
      if (e.items) e.items.forEach((a) => substExpr(a, map));
      if (e.condition) substExpr(e.condition, map);
      if (e.thenBranch) substStmts(e.thenBranch, map);
      if (e.elseBranch) substStmts(e.elseBranch, map);
      if (e.scrutinee) substExpr(e.scrutinee, map);
      if (e.arms) e.arms.forEach((a) => substStmts(a.body, map));
      if (e.stmts) substStmts(e.stmts, map);
    };
    const substStmts = (stmts, map) => {
      for (const s of stmts) {
        if (s.kind === "Let" && s.ty) s.ty = substType(s.ty, map);
        if (s.value) substExpr(s.value, map);
        if (s.target) substExpr(s.target, map);
        if (s.expr) substExpr(s.expr, map);
        if (s.condition) substExpr(s.condition, map);
        if (s.iter) substExpr(s.iter, map);
        if (s.body) substStmts(s.body, map);
        if (s.thenBranch) substStmts(s.thenBranch, map);
        if (s.elseBranch) substStmts(s.elseBranch, map);
        if (s.scrutinee) substExpr(s.scrutinee, map);
        if (s.arms) s.arms.forEach((a) => substStmts(a.body, map));
      }
    };

    const rewriteExpr = (e) => {
      if (!e || typeof e !== "object") return;
      if (e.kind === "Call") {
        e.args.forEach(rewriteExpr);
        if (e.typeArgs && e.typeArgs.length > 0 && genericFns.has(e.callee)) {
          const tmpl = genericFns.get(e.callee);
          if (tmpl.generics.length === e.typeArgs.length) {
            const mangled = `${tmpl.name}_${e.typeArgs.map(sanitize).join("_")}`;
            if (!specialized.has(mangled)) {
              const map = new Map();
              tmpl.generics.forEach((gp, idx) => map.set(gp.name, e.typeArgs[idx]));
              const inst = deepClone(tmpl);
              inst.name = mangled;
              inst.generics = [];
              inst.params = inst.params.map((p) => ({ ...p, ty: substType(p.ty, map) }));
              inst.returnType = substType(inst.returnType, map);
              substStmts(inst.body, map);
              inst.lowIR = lowerToLowIR(inst);
              specialized.set(mangled, inst);
            }
            e.callee = mangled;
            e.typeArgs = [];
          }
        }
        return;
      }
      if (e.left) rewriteExpr(e.left);
      if (e.right) rewriteExpr(e.right);
      if (e.operand) rewriteExpr(e.operand);
      if (e.expr) rewriteExpr(e.expr);
      if (e.inner) rewriteExpr(e.inner);
      if (e.receiver) rewriteExpr(e.receiver);
      if (e.base) rewriteExpr(e.base);
      if (e.index) rewriteExpr(e.index);
      if (e.body) rewriteExpr(e.body);
      if (e.args) e.args.forEach(rewriteExpr);
      if (e.items) e.items.forEach(rewriteExpr);
      if (e.condition) rewriteExpr(e.condition);
      if (e.thenBranch) rewriteStmts(e.thenBranch);
      if (e.elseBranch) rewriteStmts(e.elseBranch);
      if (e.scrutinee) rewriteExpr(e.scrutinee);
      if (e.arms) e.arms.forEach((a) => rewriteStmts(a.body));
      if (e.stmts) rewriteStmts(e.stmts);
    };
    const rewriteStmts = (stmts) => {
      for (const s of stmts) {
        if (s.value) rewriteExpr(s.value);
        if (s.target) rewriteExpr(s.target);
        if (s.expr) rewriteExpr(s.expr);
        if (s.condition) rewriteExpr(s.condition);
        if (s.iter) rewriteExpr(s.iter);
        if (s.body) rewriteStmts(s.body);
        if (s.thenBranch) rewriteStmts(s.thenBranch);
        if (s.elseBranch) rewriteStmts(s.elseBranch);
        if (s.scrutinee) rewriteExpr(s.scrutinee);
        if (s.arms) s.arms.forEach((a) => rewriteStmts(a.body));
      }
    };

    for (const f of mod.functions) {
      if (!f.generics || !f.generics.length) {
        rewriteStmts(f.body);
        f.lowIR = lowerToLowIR(f);
      }
    }
    for (const imp of mod.impls) {
      for (const m of imp.methods) {
        rewriteStmts(m.body);
        m.lowIR = lowerToLowIR(m);
      }
    }

    const names = [...specialized.keys()].sort();
    for (const n of names) mod.functions.push(specialized.get(n));
    return names.length
      ? [{ level: "Info", feature: "monomorphization", strategy: "lowering", message: `Monomorphized ${names.length} generic specialization(s): ${names.join(", ")}` }]
      : [];
  }

  function runConstantFolding(mod) {
    let folded = 0;
    const foldExpr = (e) => {
      if (!e || typeof e !== "object") return e;
      if (e.kind === "Binary") {
        e.left = foldExpr(e.left);
        e.right = foldExpr(e.right);
        if (e.left.kind === "Literal" && e.left.lit === "Int" && e.right.kind === "Literal" && e.right.lit === "Int") {
          const a = BigInt(e.left.value), b = BigInt(e.right.value);
          let val = null;
          if (e.op === "+") val = a + b;
          else if (e.op === "-" && a >= b) val = a - b;
          else if (e.op === "*") val = a * b;
          else if (e.op === "/" && b !== 0n) val = a / b;
          else if (e.op === "%" && b !== 0n) val = a % b;
          else if (e.op === "&") val = a & b;
          else if (e.op === "|") val = a | b;
          else if (e.op === "^") val = a ^ b;
          else if (e.op === "<<" && b < 53n) val = a << b;
          else if (e.op === ">>" && b < 53n) val = a >> b;
          if (val !== null && val <= BigInt(Number.MAX_SAFE_INTEGER)) {
            folded++;
            return { kind: "Literal", lit: "Int", value: Number(val) };
          }
        }
      }
      if (e.operand) e.operand = foldExpr(e.operand);
      if (e.expr) e.expr = foldExpr(e.expr);
      if (e.args) e.args = e.args.map(foldExpr);
      if (e.condition) e.condition = foldExpr(e.condition);
      if (e.thenBranch) foldStmts(e.thenBranch);
      if (e.elseBranch) foldStmts(e.elseBranch);
      if (e.scrutinee) e.scrutinee = foldExpr(e.scrutinee);
      if (e.arms) e.arms.forEach((a) => foldStmts(a.body));
      return e;
    };
    const foldStmts = (stmts) => {
      for (const s of stmts) {
        if (s.value) s.value = foldExpr(s.value);
        if (s.expr) s.expr = foldExpr(s.expr);
        if (s.condition) s.condition = foldExpr(s.condition);
        if (s.body) foldStmts(s.body);
        if (s.thenBranch) foldStmts(s.thenBranch);
        if (s.elseBranch) foldStmts(s.elseBranch);
      }
    };
    mod.consts.forEach((c) => { c.value = foldExpr(c.value); });
    mod.statics.forEach((st) => { st.value = foldExpr(st.value); });
    mod.functions.forEach((f) => { foldStmts(f.body); f.lowIR = lowerToLowIR(f); });
    mod.impls.forEach((imp) => imp.methods.forEach((m) => { foldStmts(m.body); m.lowIR = lowerToLowIR(m); }));
    return folded > 0
      ? [{ level: "Info", feature: "const_eval", strategy: "native", message: `Folded ${folded} compile-time constant expression(s) in RBIR` }]
      : [];
  }

  function runContractSynthesis(mod) {
    let count = 0;
    const synthFn = (fn) => {
      const pnames = new Set(fn.params.map((p) => p.name));
      const nonzero = new Set();
      let hasLoop = false;
      const scanE = (e) => {
        if (!e || typeof e !== "object") return;
        if (e.kind === "Binary" && (e.op === "/" || e.op === "%") && e.right.kind === "Var" && pnames.has(e.right.name)) {
          nonzero.add(e.right.name);
        }
        if (e.left) scanE(e.left);
        if (e.right) scanE(e.right);
        if (e.operand) scanE(e.operand);
        if (e.expr) scanE(e.expr);
        if (e.args) e.args.forEach(scanE);
        if (e.condition) scanE(e.condition);
        if (e.thenBranch) scanS(e.thenBranch);
        if (e.elseBranch) scanS(e.elseBranch);
        if (e.arms) e.arms.forEach((a) => scanS(a.body));
      };
      const scanS = (stmts) => {
        for (const s of stmts) {
          if (s.kind === "While" || s.kind === "WhileLet" || s.kind === "For" || s.kind === "Loop") hasLoop = true;
          if (s.value) scanE(s.value);
          if (s.expr) scanE(s.expr);
          if (s.condition) scanE(s.condition);
          if (s.body) scanS(s.body);
          if (s.thenBranch) scanS(s.thenBranch);
          if (s.elseBranch) scanS(s.elseBranch);
        }
      };
      scanS(fn.body);
      for (const p of nonzero) {
        const expr = `${p} ≢ 0`;
        if (!fn.contracts.requires.some((r) => r.expression === expr)) {
          fn.contracts.requires.push({ name: `${p}_nonzero`, expression: expr });
          count++;
        }
      }
      if (!hasLoop && !fn.isUnsafe && !fn.contracts.unconfined && !fn.contracts.isTotal) {
        fn.contracts.isTotal = true;
        count++;
      }
    };
    mod.functions.forEach(synthFn);
    mod.impls.forEach((imp) => imp.methods.forEach(synthFn));
    return count > 0
      ? [{ level: "Info", feature: "contracts_requires_ensures", strategy: "native", message: `Synthesized ${count} Rattle contract obligation(s) / #[total] marker(s)` }]
      : [];
  }

  // ==========================================================================
  // 8. Deterministic RBIR Evaluator & Differential Verification Engine
  // ==========================================================================
  const MASK64 = (1n << 64n) - 1n;

  function evalFunction(mod, fnName, rawArgs) {
    let steps = 0;
    const MAX_STEPS = 50000;
    const consts = new Map();

    const tick = () => {
      if (++steps > MAX_STEPS) throw { panic: "step_budget_exceeded" };
    };
    const asBig = (v) => {
      if (typeof v === "bigint") return v;
      if (typeof v === "boolean") return v ? 1n : 0n;
      throw { panic: `expected int, got ${v}` };
    };
    const asBool = (v) => (typeof v === "boolean" ? v : asBig(v) !== 0n);

    function evalBin(op, l, r) {
      if (op === "&&") return asBool(l) && asBool(r);
      if (op === "||") return asBool(l) || asBool(r);
      const a = asBig(l), b = asBig(r);
      switch (op) {
        case "+": { const s = a + b; if (s > MASK64) throw { panic: "add_overflow" }; return s; }
        case "-": { if (a < b) throw { panic: "sub_underflow" }; return a - b; }
        case "*": { const p = a * b; if (p > MASK64) throw { panic: "mul_overflow" }; return p; }
        case "/": { if (b === 0n) throw { panic: "div_by_zero" }; return a / b; }
        case "%": { if (b === 0n) throw { panic: "rem_by_zero" }; return a % b; }
        case "==": return a === b;
        case "!=": return a !== b;
        case "<": return a < b;
        case "<=": return a <= b;
        case ">": return a > b;
        case ">=": return a >= b;
        case "&": return a & b;
        case "|": return a | b;
        case "^": return a ^ b;
        case "<<": { if (b >= 64n) throw { panic: "shl_overflow" }; return (a << b) & MASK64; }
        case ">>": { if (b >= 64n) throw { panic: "shr_overflow" }; return a >> b; }
        default: throw { panic: `unsupported_op:${op}` };
      }
    }

    function matchPat(pat, val, env) {
      if (pat.includes(" | ")) return pat.split(" | ").some((p) => matchPat(p.trim(), val, env));
      if (pat === "_") return true;
      if (/^\d+$/.test(pat)) return typeof val === "bigint" && val === BigInt(pat);
      if (pat === "true" || pat === "false") return val === (pat === "true");
      if (/^[a-z_][A-Za-z0-9_]*$/.test(pat)) { env.set(pat, val); return true; }
      return false;
    }

    function evalExpr(e, env) {
      tick();
      switch (e.kind) {
        case "Literal":
          if (e.lit === "Int") return BigInt(e.value);
          if (e.lit === "Bool") return Boolean(e.value);
          return null;
        case "Var":
          if (env.has(e.name)) return env.get(e.name);
          if (consts.has(e.name)) return consts.get(e.name);
          throw { panic: `unbound_var:${e.name}` };
        case "Binary":
          return evalBin(e.op, evalExpr(e.left, env), evalExpr(e.right, env));
        case "Unary": {
          const v = evalExpr(e.operand, env);
          if (e.op === "!") return typeof v === "boolean" ? !v : (~asBig(v)) & MASK64;
          if (e.op === "-") return (-asBig(v)) & MASK64;
          return v;
        }
        case "Cast": {
          const n = asBig(evalExpr(e.expr, env));
          if (e.ty === "u8") return n & 0xffn;
          if (e.ty === "u16") return n & 0xffffn;
          if (e.ty === "u32") return n & 0xffffffffn;
          return n & MASK64;
        }
        case "Call":
          return callFn(e.callee, e.args.map((a) => evalExpr(a, env)));
        case "If": {
          const c = asBool(evalExpr(e.condition, env));
          const local = new Map(env);
          const branch = c ? e.thenBranch : e.elseBranch;
          if (!branch) return null;
          const res = evalBlock(branch, local);
          return res.flow === "return" ? res.value : res.value;
        }
        case "Match": {
          const val = evalExpr(e.scrutinee, env);
          for (const arm of e.arms) {
            const local = new Map(env);
            if (matchPat(arm.pattern, val, local)) {
              if (arm.guard && !asBool(evalExpr(arm.guard, local))) continue;
              return evalBlock(arm.body, local).value;
            }
          }
          throw { panic: "non_exhaustive_match" };
        }
        case "Block":
          return evalBlock(e.stmts, new Map(env)).value;
        default:
          throw { panic: `unsupported_expr:${e.kind}` };
      }
    }

    function evalBlock(stmts, env) {
      let last = null;
      for (const s of stmts) {
        tick();
        if (s.kind === "Let") {
          env.set(s.name, evalExpr(s.value, env));
        } else if (s.kind === "Assign" && s.target.kind === "Var") {
          env.set(s.target.name, evalExpr(s.value, env));
        } else if (s.kind === "CompoundAssign" && s.target.kind === "Var") {
          const cur = env.get(s.target.name);
          env.set(s.target.name, evalBin(s.op, cur, evalExpr(s.value, env)));
        } else if (s.kind === "Return") {
          return { flow: "return", value: s.value ? evalExpr(s.value, env) : null };
        } else if (s.kind === "Break") {
          return { flow: "break", value: null };
        } else if (s.kind === "Continue") {
          return { flow: "continue", value: null };
        } else if (s.kind === "While") {
          while (asBool(evalExpr(s.condition, env))) {
            const r = evalBlock(s.body, env);
            if (r.flow === "return") return r;
            if (r.flow === "break") break;
          }
        } else if (s.kind === "WhileLet") {
          while (true) {
            const val = evalExpr(s.expr, env);
            const local = new Map(env);
            if (!matchPat(s.pattern, val, local)) break;
            const r = evalBlock(s.body, local);
            if (r.flow === "return") return r;
            if (r.flow === "break") break;
          }
        } else if (s.kind === "For" && s.iter.kind === "Range") {
          const start = s.iter.start ? evalExpr(s.iter.start, env) : 0n;
          const end = s.iter.end ? evalExpr(s.iter.end, env) : start;
          const lim = s.iter.inclusive ? end + 1n : end;
          for (let cur = start; cur < lim; cur++) {
            env.set(s.variable, cur);
            const r = evalBlock(s.body, env);
            if (r.flow === "return") return r;
            if (r.flow === "break") break;
          }
        } else if (s.kind === "Loop") {
          while (true) {
            const r = evalBlock(s.body, env);
            if (r.flow === "return") return r;
            if (r.flow === "break") break;
          }
        } else if (s.kind === "If") {
          const c = asBool(evalExpr(s.condition, env));
          const br = c ? s.thenBranch : s.elseBranch;
          if (br) {
            const r = evalBlock(br, env);
            if (r.flow !== "none") return r;
          }
        } else if (s.kind === "IfLet") {
          const val = evalExpr(s.expr, env);
          const local = new Map(env);
          if (matchPat(s.pattern, val, local)) {
            const r = evalBlock(s.thenBranch, local);
            if (r.flow !== "none") return r;
          } else if (s.elseBranch) {
            const r = evalBlock(s.elseBranch, env);
            if (r.flow !== "none") return r;
          }
        } else if (s.kind === "Match") {
          const val = evalExpr(s.scrutinee, env);
          for (const arm of s.arms) {
            const local = new Map(env);
            if (matchPat(arm.pattern, val, local)) {
              const r = evalBlock(arm.body, local);
              if (r.flow !== "none") return r;
              break;
            }
          }
        } else if (s.kind === "Expr") {
          evalExpr(s.expr, env);
        } else if (s.kind === "TailExpr") {
          last = evalExpr(s.expr, env);
        }
      }
      return { flow: "none", value: last };
    }

    function callFn(name, args) {
      const fn = mod.functions.find((f) => f.name === name);
      if (!fn) throw { panic: `missing_fn:${name}` };
      const env = new Map();
      fn.params.forEach((p, i) => env.set(p.name, args[i]));
      const r = evalBlock(fn.body, env);
      return r.value;
    }

    try {
      const empty = new Map();
      for (const c of mod.consts) {
        try { consts.set(c.name, evalExpr(c.value, empty)); } catch (_) {}
      }
      const val = callFn(fnName, rawArgs.map((x) => (typeof x === "boolean" ? x : BigInt(x))));
      return { ok: true, repr: val === null ? "()" : String(val) };
    } catch (err) {
      return { ok: false, repr: `PANIC(${err.panic || err.message || "err"})` };
    }
  }

  function differentialVerify(source, options = {}) {
    const direction = options.direction || "rust-to-rattle-plain";
    const rattleInput = direction === "rattle-to-rust";
    const modName = options.moduleName || "diff_mod";
    const origMod = new Parser(source, rattleInput).parseModule(modName);
    const compiled = compile(source, options);
    if (!compiled.ok) {
      return { ok: false, error: compiled.error, functionsVerified: 0, totalVectors: 0, mismatches: 0, cases: [] };
    }
    const targetExt = rattleInput ? ".rs" : ".rt";
    const genFile = compiled.files.find((f) => f.path.endsWith(targetExt));
    const targetMod = new Parser(genFile.content, !rattleInput).parseModule(modName);

    const scalarTypes = new Set(["u8", "u16", "u32", "u64", "usize", "bool"]);
    const cases = [];
    let functionsVerified = 0;
    let mismatches = 0;

    for (const fn of origMod.functions) {
      if (fn.receiver || fn.isUnsafe || (fn.generics && fn.generics.length > 0)) continue;
      if (!fn.params.every((p) => scalarTypes.has(p.ty)) || !scalarTypes.has(fn.returnType)) continue;
      functionsVerified++;
      const vectors =
        fn.params.length === 0
          ? [[]]
          : fn.params.length === 1
            ? [[0], [1], [7], [64], [4095], [4096], [4097]]
            : fn.params.length === 2
              ? [[0, 4096], [1, 4096], [4096, 4096], [4097, 4096], [17, 8], [15, 7]]
              : [fn.params.map(() => 1)];
      for (const vec of vectors) {
        const a = evalFunction(origMod, fn.name, vec);
        const b = evalFunction(targetMod, fn.name, vec);
        const matched = a.repr === b.repr;
        if (!matched) mismatches++;
        cases.push({ fn: fn.name, inputs: vec, sourceOut: a.repr, targetOut: b.repr, matched });
      }
    }

    return {
      ok: mismatches === 0,
      error: null,
      functionsVerified,
      totalVectors: cases.length,
      mismatches,
      cases,
    };
  }

  function runStaticMutLowering(mod) {
    const diags = [];
    const atomics = { u64: "AtomicU64", u32: "AtomicU32", usize: "AtomicUsize", bool: "AtomicBool" };
    for (const st of mod.statics) {
      if (!st.mutable) continue;
      st.mutable = false;
      const oldVal = st.value;
      if (atomics[st.ty]) {
        const atom = atomics[st.ty];
        st.ty = `core::sync::atomic::${atom}`;
        st.value = { kind: "Call", callee: `core::sync::atomic::${atom}::new`, typeArgs: [], args: [oldVal] };
        diags.push({
          level: "Info",
          feature: "static_mut",
          strategy: "lowering",
          message: `Lowered \`static mut ${st.name}\` -> lock-free \`${atom}\``,
        });
      } else {
        const inner = st.ty;
        st.ty = `rrcl::SyncCell<${inner}>`;
        st.value = { kind: "Call", callee: "rrcl::SyncCell::new", typeArgs: [], args: [oldVal] };
        diags.push({
          level: "Warning",
          feature: "static_mut",
          strategy: "polyfill",
          message: `Lowered \`static mut ${st.name}\` -> \`rrcl::SyncCell<${inner}>\``,
        });
      }
    }
    return diags;
  }

  function runTryOperatorLowering(mod) {
    let count = 0;
    const walkExpr = (e) => {
      if (!e || typeof e !== "object") return e;
      if (e.kind === "Try") {
        count++;
        const inner = walkExpr(e.inner);
        return {
          kind: "Match",
          scrutinee: inner,
          arms: [
            { pattern: "Ok(__rb_ok)", guard: null, body: [{ kind: "TailExpr", expr: { kind: "Var", name: "__rb_ok" } }] },
            { pattern: "Err(__rb_err)", guard: null, body: [{ kind: "Return", value: { kind: "Call", callee: "Err", typeArgs: [], args: [{ kind: "Var", name: "__rb_err" }] } }] },
          ],
        };
      }
      if (e.left) e.left = walkExpr(e.left);
      if (e.right) e.right = walkExpr(e.right);
      if (e.operand) e.operand = walkExpr(e.operand);
      if (e.expr) e.expr = walkExpr(e.expr);
      if (e.receiver) e.receiver = walkExpr(e.receiver);
      if (e.base) e.base = walkExpr(e.base);
      if (e.index) e.index = walkExpr(e.index);
      if (e.args) e.args = e.args.map(walkExpr);
      if (e.items) e.items = e.items.map(walkExpr);
      if (e.condition) e.condition = walkExpr(e.condition);
      if (e.thenBranch) walkStmts(e.thenBranch);
      if (e.elseBranch) walkStmts(e.elseBranch);
      if (e.scrutinee) e.scrutinee = walkExpr(e.scrutinee);
      if (e.arms) e.arms.forEach((a) => walkStmts(a.body));
      if (e.stmts) walkStmts(e.stmts);
      return e;
    };
    const walkStmts = (stmts) => {
      for (const s of stmts) {
        if (s.value) s.value = walkExpr(s.value);
        if (s.target) s.target = walkExpr(s.target);
        if (s.expr) s.expr = walkExpr(s.expr);
        if (s.condition) s.condition = walkExpr(s.condition);
        if (s.iter) s.iter = walkExpr(s.iter);
        if (s.body) walkStmts(s.body);
        if (s.thenBranch) walkStmts(s.thenBranch);
        if (s.elseBranch) walkStmts(s.elseBranch);
        if (s.scrutinee) s.scrutinee = walkExpr(s.scrutinee);
        if (s.arms) s.arms.forEach((a) => walkStmts(a.body));
      }
    };
    for (const f of mod.functions) { walkStmts(f.body); f.lowIR = lowerToLowIR(f); }
    for (const imp of mod.impls) for (const m of imp.methods) { walkStmts(m.body); m.lowIR = lowerToLowIR(m); }
    return count > 0
      ? [{ level: "Info", feature: "try_operator", strategy: "lowering", message: `Lowered ${count} \`?\` operator(s) into explicit \`match\`` }]
      : [];
  }

  function runTypeNormalization(mod, targetKind) {
    const diags = [];
    for (const s of mod.structs) {
      if (targetKind === "PlainRattle") {
        if (!s.derives.includes("Copy") && !s.derives.includes("Drop")) {
          s.derives.push("Drop");
          diags.push({
            level: "Info",
            feature: "implicit_drop",
            strategy: "lowering",
            message: `Added #[derive(Drop)] to struct \`${s.name}\` (plain Rattle types are linear by default)`,
          });
        }
      } else if (targetKind === "PureRustNoStd") {
        s.derives = s.derives.filter((d) => d !== "Drop");
      }
    }
    for (const e of mod.enums) {
      if (targetKind !== "PureRustNoStd") {
        if (e.repr === "C") {
          e.repr = "u32";
          diags.push({
            level: "Info",
            feature: "repr_c_enum",
            strategy: "lowering",
            message: `Lowered enum \`${e.name}\` from #[repr(C)] -> #[repr(u32)]`,
          });
        }
        if (targetKind === "PlainRattle" && !e.derives.includes("Copy") && !e.derives.includes("Drop")) {
          e.derives.push("Drop");
        }
      } else {
        e.derives = e.derives.filter((d) => d !== "Drop");
      }
    }
    return diags;
  }

  function runOwnershipLowering(mod) {
    const copyTypes = new Set();
    for (const s of mod.structs) if (s.derives.includes("Copy")) copyTypes.add(s.name);
    for (const e of mod.enums) if (e.derives.includes("Copy")) copyTypes.add(e.name);

    const processFn = (fn) => {
      const low = lowerToLowIR(fn);
      const dropIds = [];
      let idx = fn.receiver ? 1 : 0;
      for (const p of fn.params) {
        if (!isCopyPrimitive(p.ty) && !copyTypes.has(p.ty)) dropIds.push(`%v${idx}`);
        idx++;
      }
      if (dropIds.length) {
        for (const bb of low.blocks) {
          if (bb.terminator.kind === "Return") {
            for (const vid of [...dropIds].reverse()) bb.instructions.push(`ownership.drop(${vid})`);
          }
        }
      }
      fn.lowIR = low;
    };
    mod.functions.forEach(processFn);
    mod.impls.forEach((imp) => imp.methods.forEach(processFn));
    return [];
  }

  function runDeadCodeElimination(mod) {
    const calls = new Map();
    const roots = [];
    const scanExpr = (e, out) => {
      if (!e || typeof e !== "object") return;
      if (e.kind === "Call") { out.add(e.callee); e.args.forEach((a) => scanExpr(a, out)); }
      if (e.kind === "MethodCall") { scanExpr(e.receiver, out); e.args.forEach((a) => scanExpr(a, out)); }
      if (e.left) scanExpr(e.left, out);
      if (e.right) scanExpr(e.right, out);
      if (e.operand) scanExpr(e.operand, out);
      if (e.expr) scanExpr(e.expr, out);
      if (e.inner) scanExpr(e.inner, out);
      if (e.condition) scanExpr(e.condition, out);
      if (e.thenBranch) scanStmts(e.thenBranch, out);
      if (e.elseBranch) scanStmts(e.elseBranch, out);
      if (e.scrutinee) scanExpr(e.scrutinee, out);
      if (e.arms) e.arms.forEach((a) => scanStmts(a.body, out));
      if (e.stmts) scanStmts(e.stmts, out);
    };
    const scanStmts = (stmts, out) => {
      for (const s of stmts) {
        if (s.value) scanExpr(s.value, out);
        if (s.target) scanExpr(s.target, out);
        if (s.expr) scanExpr(s.expr, out);
        if (s.condition) scanExpr(s.condition, out);
        if (s.iter) scanExpr(s.iter, out);
        if (s.body) scanStmts(s.body, out);
        if (s.thenBranch) scanStmts(s.thenBranch, out);
        if (s.elseBranch) scanStmts(s.elseBranch, out);
        if (s.scrutinee) scanExpr(s.scrutinee, out);
        if (s.arms) s.arms.forEach((a) => scanStmts(a.body, out));
      }
    };
    for (const f of mod.functions) {
      const c = new Set();
      scanStmts(f.body, c);
      calls.set(f.name, c);
      if (f.vis === "pub" || f.name === "main") roots.push(f.name);
    }
    for (const imp of mod.impls) {
      for (const m of imp.methods) {
        const c = new Set();
        scanStmts(m.body, c);
        c.forEach((x) => roots.push(x));
      }
    }
    const reachable = new Set();
    while (roots.length) {
      const cur = roots.pop();
      if (!reachable.has(cur)) {
        reachable.add(cur);
        const nb = calls.get(cur);
        if (nb) nb.forEach((n) => { if (!reachable.has(n)) roots.push(n); });
      }
    }
    const before = mod.functions.length;
    mod.functions = mod.functions.filter((f) => reachable.has(f.name));
    const pruned = before - mod.functions.length;
    return pruned > 0
      ? [{ level: "Info", feature: "reachability", strategy: "native", message: `Pruned ${pruned} unreachable private function(s) via tree-shaking` }]
      : [];
  }

  function auditModule(mod) {
    const implMethods = mod.impls.reduce((a, i) => a + i.methods.length, 0);
    const report = {
      crateName: mod.name,
      totalFunctions: mod.functions.length + implMethods,
      totalStructs: mod.structs.length,
      totalEnums: mod.enums.length,
      totalTraits: mod.traits.length,
      nativeCount: mod.functions.length + implMethods + mod.structs.length + mod.enums.length + mod.traits.length,
      loweringCount: 0,
      aotExpandCount: 0,
      unsupportedCount: 0,
      diagnostics: [],
    };
    for (const u of mod.featureUsages) {
      const strat = RATTLE_CAPABILITIES[u.feature] || "unsupported";
      let level = "Info";
      if (strat === "lowering" || strat === "polyfill") { report.loweringCount++; level = "Warning"; }
      else if (strat === "aot_expand") { report.aotExpandCount++; level = "Warning"; }
      else if (strat === "unsupported") { report.unsupportedCount++; level = "Error"; }
      else { report.nativeCount++; }
      report.diagnostics.push({ level, feature: u.feature, strategy: strat, message: `${u.location} — ${u.detail}` });
    }
    report.status = report.unsupportedCount > 0
      ? "PARTIAL"
      : (report.loweringCount > 0 || report.aotExpandCount > 0)
        ? "COMPATIBLE_WITH_LOWERING"
        : "FULL_NATIVE";
    return report;
  }

  // ==========================================================================
  // 6. Code Generators (Rattle Backend & Pure #![no_std] Rust Backend)
  // ==========================================================================
  function fmtGenerics(gs) {
    if (!gs || !gs.length) return "";
    return "<" + gs.map((g) => (g.bounds.length ? `${g.name}: ${g.bounds.join(" + ")}` : g.name)).join(", ") + ">";
  }

  function fmtRepr(r) {
    if (r === "Default") return null;
    if (r === "C") return "#[repr(C)]";
    if (r === "Packed") return "#[repr(packed)]";
    if (r === "Transparent") return "#[repr(transparent)]";
    return `#[repr(${r})]`;
  }

  function makeEmitter(mode) {
    // mode: "rattle-plain" | "rattle-rust-dialect" | "rust-nostd"
    const isRust = mode === "rust-nostd";
    const isPlainRattle = mode === "rattle-plain";

    function emitExpr(e) {
      switch (e.kind) {
        case "Literal":
          if (e.lit === "Str") return JSON.stringify(e.value);
          if (e.lit === "Char") return `'${e.value}'`;
          return String(e.value);
        case "Var": return e.name;
        case "Path": return e.segs.join("::");
        case "Binary": {
          const l = emitExpr(e.left), r = emitExpr(e.right);
          return `(${l} ${e.op} ${r})`;
        }
        case "Unary": return `(${e.op}${emitExpr(e.operand)})`;
        case "Cast": return `(${emitExpr(e.expr)} as ${e.ty})`;
        case "Try": return `${emitExpr(e.inner)}?`;
        case "Range": return `${e.start ? emitExpr(e.start) : ""}${e.inclusive ? "..=" : ".."}${e.end ? emitExpr(e.end) : ""}`;
        case "Closure": {
          const ps = e.params.map(([n, t]) => (t ? `${n}: ${t}` : n)).join(", ");
          return `|${ps}| ${emitExpr(e.body)}`;
        }
        case "Call": {
          const targs = e.typeArgs && e.typeArgs.length ? `::<${e.typeArgs.join(", ")}>` : "";
          return `${e.callee}${targs}(${e.args.map(emitExpr).join(", ")})`;
        }
        case "MacroCall": return `${e.name}!(${e.rawArgs})`;
        case "MethodCall": return `${emitExpr(e.receiver)}.${e.method}(${e.args.map(emitExpr).join(", ")})`;
        case "Field": return `${emitExpr(e.base)}.${e.field}`;
        case "Index": return `${emitExpr(e.base)}[${emitExpr(e.index)}]`;
        case "StructInit": return `${e.name} { ${e.fields.map(([k, v]) => `${k}: ${emitExpr(v)}`).join(", ")} }`;
        case "ArrayInit": return `[${e.items.map(emitExpr).join(", ")}]`;
        case "ArrayRepeat": return `[${emitExpr(e.value)}; ${e.count}]`;
        case "Tuple": return `(${e.items.map(emitExpr).join(", ")})`;
        case "If": {
          let o = `if ${emitExpr(e.condition)} {\n${e.thenBranch.map((s) => emitStmt(s, 2)).join("")}    }`;
          if (e.elseBranch) o += ` else {\n${e.elseBranch.map((s) => emitStmt(s, 2)).join("")}    }`;
          return o;
        }
        case "Match": {
          let o = `match ${emitExpr(e.scrutinee)} {\n`;
          for (const arm of e.arms) o += emitArm(arm, 2);
          return o + "    }";
        }
        case "Block": return `{\n${e.stmts.map((s) => emitStmt(s, 2)).join("")}    }`;
        default: return "()";
      }
    }

    function emitArm(arm, indent) {
      const pad = "    ".repeat(indent);
      const guard = arm.guard ? ` if ${emitExpr(arm.guard)}` : "";
      if (arm.body.length === 1 && arm.body[0].kind === "TailExpr") {
        return `${pad}${arm.pattern}${guard} => ${emitExpr(arm.body[0].expr)},\n`;
      }
      return `${pad}${arm.pattern}${guard} => {\n${arm.body.map((s) => emitStmt(s, indent + 1)).join("")}${pad}},\n`;
    }

    function emitStmt(s, indent) {
      const pad = "    ".repeat(indent);
      switch (s.kind) {
        case "Let":
          return `${pad}let ${s.mutable ? "mut " : ""}${s.name}${s.ty ? `: ${s.ty}` : ""} = ${emitExpr(s.value)};\n`;
        case "Assign":
          return `${pad}${emitExpr(s.target)} = ${emitExpr(s.value)};\n`;
        case "CompoundAssign":
          return `${pad}${emitExpr(s.target)} ${s.op}= ${emitExpr(s.value)};\n`;
        case "Return":
          return s.value ? `${pad}return ${emitExpr(s.value)};\n` : `${pad}return;\n`;
        case "While":
          return `${pad}while ${emitExpr(s.condition)} {\n${s.body.map((x) => emitStmt(x, indent + 1)).join("")}${pad}}\n`;
        case "WhileLet":
          return `${pad}while let ${s.pattern} = ${emitExpr(s.expr)} {\n${s.body.map((x) => emitStmt(x, indent + 1)).join("")}${pad}}\n`;
        case "For":
          return `${pad}for ${s.variable} in ${emitExpr(s.iter)} {\n${s.body.map((x) => emitStmt(x, indent + 1)).join("")}${pad}}\n`;
        case "Loop":
          return `${pad}loop {\n${s.body.map((x) => emitStmt(x, indent + 1)).join("")}${pad}}\n`;
        case "Break": return `${pad}break;\n`;
        case "Continue": return `${pad}continue;\n`;
        case "If": {
          let o = `${pad}if ${emitExpr(s.condition)} {\n${s.thenBranch.map((x) => emitStmt(x, indent + 1)).join("")}${pad}}`;
          if (s.elseBranch) o += ` else {\n${s.elseBranch.map((x) => emitStmt(x, indent + 1)).join("")}${pad}}`;
          return o + "\n";
        }
        case "IfLet": {
          let o = `${pad}if let ${s.pattern} = ${emitExpr(s.expr)} {\n${s.thenBranch.map((x) => emitStmt(x, indent + 1)).join("")}${pad}}`;
          if (s.elseBranch) o += ` else {\n${s.elseBranch.map((x) => emitStmt(x, indent + 1)).join("")}${pad}}`;
          return o + "\n";
        }
        case "Match":
          return `${pad}match ${emitExpr(s.scrutinee)} {\n${s.arms.map((a) => emitArm(a, indent + 1)).join("")}${pad}}\n`;
        case "Prove":
          if (isPlainRattle) return `${pad}prove! { ${s.proposition} };\n`;
          if (isRust) return `${pad}// [rattle-erased prove!] ${s.proposition}\n`;
          return `${pad}// [rbridge] prove! { ${s.proposition} }\n`;
        case "Expr": return `${pad}${emitExpr(s.expr)};\n`;
        case "TailExpr": return `${pad}${emitExpr(s.expr)}\n`;
        default: return "";
      }
    }

    function emitFn(fn, indent) {
      const pad = "    ".repeat(indent);
      let o = "";
      if (isPlainRattle) {
        if (fn.contracts.isTotal) o += `${pad}#[total]\n`;
        else if (fn.contracts.neverPanics) o += `${pad}#[never_panics]\n`;
        if (fn.contracts.unconfined) o += `${pad}#[unconfined]\n`;
      } else if (isRust) {
        if (fn.contracts.isTotal) o += `${pad}/// @rattle_property: #[total] (termination + panic-freedom proved in Rattle)\n`;
        for (const r of fn.contracts.requires) o += `${pad}/// @rattle_requires: \`${r.expression}\`\n`;
        for (const e of fn.contracts.ensures) o += `${pad}/// @rattle_ensures: \`${e.expression}\`\n`;
      }
      const vis = fn.vis === "pub" ? "pub " : "";
      const ckw = fn.isConst ? "const " : "";
      const ukw = fn.isUnsafe ? "unsafe " : "";
      const ekw = fn.isExternC ? 'extern "C" ' : "";
      const ps = [];
      if (fn.receiver) ps.push(isRust && fn.receiver === "&pin mut self" ? "self: core::pin::Pin<&mut Self>" : fn.receiver);
      for (const p of fn.params) ps.push(`${p.mutable ? "mut " : ""}${p.name}: ${p.ty}`);
      const ret = fn.returnType === "()" ? "" : ` -> ${fn.returnType}`;
      o += `${pad}${vis}${ckw}${ukw}${ekw}fn ${fn.name}${fmtGenerics(fn.generics)}(${ps.join(", ")})${ret}`;
      if (isPlainRattle && (fn.contracts.requires.length || fn.contracts.ensures.length)) {
        for (const r of fn.contracts.requires) o += `\n${pad}    requires${r.name ? " " + r.name : ""} { ${r.expression} }`;
        for (const e of fn.contracts.ensures) o += `\n${pad}    ensures${e.name ? " " + e.name : ""} { ${e.expression} }`;
        o += `\n${pad}{\n`;
      } else {
        o += " {\n";
      }
      for (const s of fn.body) o += emitStmt(s, indent + 1);
      return o + `${pad}}\n\n`;
    }

    function emitModule(mod) {
      let o = `// Generated by RattleBridge Lab (rbridge) v0.4.0\n`;
      o += isRust
        ? "// Target: Pure #![no_std] Rust (Ring-0 kernel ready)\n\n#![no_std]\n\n"
        : "// Target: Anthropic Rattle (anthropics/rattle)\n\n";
      if (mode === "rattle-rust-dialect") o += "#![dialect(Rust)]\n\n";

      for (const sub of mod.submodules) o += `${sub.vis === "pub" ? "pub " : ""}mod ${sub.name};\n`;
      if (mod.submodules.length) o += "\n";

      for (const imp of mod.imports) {
        if (isRust && imp.includes("std::marker::Model")) continue;
        if (isRust && imp.includes("std::slot")) o += "use rattle_core_rs::Slot;\n";
        else if (!imp.includes("core::arch")) o += `use ${imp};\n`;
      }
      if (mod.imports.length) o += "\n";

      for (const ta of (mod.typeAliases || [])) {
        o += `${ta.vis === "pub" ? "pub " : ""}type ${ta.name}${fmtGenerics(ta.generics)} = ${ta.target};\n`;
      }
      if (mod.typeAliases && mod.typeAliases.length) o += "\n";

      for (const c of mod.consts) o += `${c.vis === "pub" ? "pub " : ""}const ${c.name}: ${c.ty} = ${emitExpr(c.value)};\n`;
      for (const st of mod.statics) o += `${st.vis === "pub" ? "pub " : ""}static ${st.mutable ? "mut " : ""}${st.name}: ${st.ty} = ${emitExpr(st.value)};\n`;
      if (mod.consts.length || mod.statics.length) o += "\n";

      for (const s of mod.structs) {
        if (isRust) for (const g of s.ghostFields) o += `/// @rattle_invariant \`${g.name}\`: \`${g.predicate}\`\n`;
        const repr = fmtRepr(s.repr);
        if (repr) o += `${repr}\n`;
        const derives = isRust ? s.derives.filter((d) => d !== "Drop") : s.derives;
        if (derives.length) o += `#[derive(${derives.join(", ")})]\n`;
        if (s.isTuple) {
          const elems = s.fields.map((f) => `${f.vis === "pub" ? "pub " : ""}${f.ty}`).join(", ");
          o += `${s.vis === "pub" ? "pub " : ""}struct ${s.name}${fmtGenerics(s.generics)}(${elems});\n\n`;
        } else {
          o += `${s.vis === "pub" ? "pub " : ""}struct ${s.name}${fmtGenerics(s.generics)} {\n`;
          for (const f of s.fields) o += `    ${f.vis === "pub" ? "pub " : ""}${f.name}: ${f.ty},\n`;
          if (isPlainRattle) for (const g of s.ghostFields) o += `    ghost ${g.name}: { ${g.predicate} },\n`;
          o += "}\n\n";
        }
      }

      for (const e of mod.enums) {
        const repr = fmtRepr(e.repr);
        if (repr) o += `${repr}\n`;
        const derives = isRust ? e.derives.filter((d) => d !== "Drop") : e.derives;
        if (derives.length) o += `#[derive(${derives.join(", ")})]\n`;
        o += `${e.vis === "pub" ? "pub " : ""}enum ${e.name}${fmtGenerics(e.generics)} {\n`;
        for (const v of e.variants) {
          if (v.fields.length) o += `    ${v.name}(${v.fields.join(", ")}),\n`;
          else if (v.discriminant !== null) o += `    ${v.name} = ${v.discriminant},\n`;
          else o += `    ${v.name},\n`;
        }
        o += "}\n\n";
      }

      for (const tr of mod.traits) {
        if (isRust) for (const g of tr.ghostMembers) o += `/// @rattle_ghost_member \`${g.name}\`: \`${g.predicate}\`\n`;
        const sup = tr.supertraits.length ? `: ${tr.supertraits.join(" + ")}` : "";
        o += `${tr.vis === "pub" ? "pub " : ""}trait ${tr.name}${fmtGenerics(tr.generics)}${sup} {\n`;
        if (isPlainRattle) for (const g of tr.ghostMembers) o += `    ghost ${g.name}: { ${g.predicate} };\n`;
        for (const m of tr.methods) {
          const ps = [];
          if (m.receiver) ps.push(m.receiver);
          for (const p of m.params) ps.push(`${p.name}: ${p.ty}`);
          const ret = m.returnType === "()" ? "" : ` -> ${m.returnType}`;
          o += `    fn ${m.name}(${ps.join(", ")})${ret}${m.defaultBody ? ` {\n${m.defaultBody.map((x) => emitStmt(x, 2)).join("")}    }\n` : ";\n"}`;
        }
        o += "}\n\n";
      }

      for (const imp of mod.impls) {
        if (isRust && imp.traitName === "Model") {
          o += `// [rattle-erased impl Model for ${imp.targetType}]\n`;
          for (const [gn, gv] of imp.ghostDefs) o += `//   ghost ${gn} = { ${gv} }\n`;
          o += "\n";
          continue;
        }
        const g = fmtGenerics(imp.generics);
        o += imp.traitName ? `impl${g} ${imp.traitName} for ${imp.targetType} {\n` : `impl${g} ${imp.targetType} {\n`;
        if (isPlainRattle) for (const [gn, gv] of imp.ghostDefs) o += `    ghost ${gn} = { ${gv} };\n`;
        for (const m of imp.methods) o += emitFn(m, 1);
        o += "}\n\n";
      }

      for (const fn of mod.functions) o += emitFn(fn, 0);
      return o;
    }

    return { emitModule };
  }

  function formatLowIR(mod) {
    const lines = [
      `module @${mod.name} (no_std=${mod.noStd}, type_aliases=${(mod.typeAliases || []).length}, structs=${mod.structs.length}, enums=${mod.enums.length}, traits=${mod.traits.length}, impls=${mod.impls.length}, fns=${mod.functions.length})`,
    ];
    const dumpFn = (prefix, fn) => {
      lines.push(`\n  function @${prefix}${fn.name}${fmtGenerics(fn.generics)}() -> ${fn.returnType} {`);
      for (const r of fn.contracts.requires) lines.push(`    requires { ${r.expression} }`);
      for (const e of fn.contracts.ensures) lines.push(`    ensures { ${e.expression} }`);
      const low = fn.lowIR || lowerToLowIR(fn);
      for (const bb of low.blocks) {
        lines.push(`    bb${bb.id}:`);
        for (const inst of bb.instructions) lines.push(`      ${inst}`);
        lines.push(`      term ${JSON.stringify(bb.terminator)}`);
      }
      lines.push("  }");
    };
    mod.functions.forEach((f) => dumpFn("", f));
    mod.impls.forEach((imp) => imp.methods.forEach((m) => dumpFn(`${imp.targetType}::`, m)));
    return lines.join("\n");
  }

  // ==========================================================================
  // 7. End-to-End Compile Pipeline API
  // ==========================================================================
  function compile(source, options = {}) {
    const direction = options.direction || "rust-to-rattle-plain";
    const rattleInput = direction === "rattle-to-rust";
    const modName = options.moduleName || "lab_module";
    const tokens = tokenize(source);
    const parser = new Parser(source, rattleInput);
    const module = parser.parseModule(modName);
    const audit = auditModule(module);
    const diagnostics = [];

    if (!rattleInput) {
      if (options.lowerPacked !== false) diagnostics.push(...runPackedStructLowering(module));
      if (options.lowerUnions !== false) diagnostics.push(...runUnionLowering(module));
      if (options.lowerStaticMut !== false) diagnostics.push(...runStaticMutLowering(module));
    }
    if (options.lowerTry) diagnostics.push(...runTryOperatorLowering(module));
    if (options.lowerIfLet !== false) diagnostics.push(...runIfLetLowering(module));
    if (options.monomorphize) diagnostics.push(...runMonomorphization(module));
    if (options.foldConsts !== false) diagnostics.push(...runConstantFolding(module));
    if (!rattleInput && options.synthContracts) diagnostics.push(...runContractSynthesis(module));

    const targetKind =
      direction === "rattle-to-rust"
        ? "PureRustNoStd"
        : direction === "rust-to-rattle-plain"
          ? "PlainRattle"
          : "RustDialectRattle";

    if (options.normalizeTypes !== false) diagnostics.push(...runTypeNormalization(module, targetKind));
    runOwnershipLowering(module);
    if (options.enableDce) diagnostics.push(...runDeadCodeElimination(module));

    const irErrors = validateModule(module);
    if (irErrors.length) throw new Error(`RBIR validation failed: ${irErrors.join("; ")}`);

    if (!rattleInput) {
      const asmUsage = module.featureUsages.find((u) => u.feature === "asm_macro");
      if (asmUsage) {
        return {
          ok: false,
          error: `Backend rejected unsupported \`asm!\` at ${asmUsage.location} — Rattle requires verified \`asm fn\` instead of Rust \`asm!\`.`,
          tokens,
          module,
          audit,
          diagnostics,
          lowIRText: formatLowIR(module),
          files: [],
        };
      }
    }

    const emitMode =
      direction === "rattle-to-rust"
        ? "rust-nostd"
        : direction === "rust-to-rattle-plain"
          ? "rattle-plain"
          : "rattle-rust-dialect";
    const emitter = makeEmitter(emitMode);
    const mainCode = emitter.emitModule(module);
    const files = [];

    if (rattleInput) {
      files.push({
        path: "Cargo.toml",
        content: `[package]\nname = "${modName}"\nversion = "0.1.0"\nedition = "2021"\n\n[dependencies]\n# rattle-core-rs = { path = "../crates/rattle-core-rs" }\n`,
      });
      files.push({ path: module.isBinary ? "src/main.rs" : "src/lib.rs", content: mainCode });
    } else {
      const rule = module.isBinary ? "rattle_binary" : "rattle_library";
      const dep = module.noStd ? '"@rattle//library/core"' : '"@rattle//library/std"';
      files.push({
        path: "BUILD.bazel",
        content: `# Generated by RattleBridge Lab v0.4.0\nload("@rattle//bazel:rules.bzl", "${rule}")\n\n${rule}(\n    name = "${modName}",\n    deps = [${dep}],\n)\n`,
      });
      files.push({ path: module.isBinary ? "src/main.rt" : "src/lib.rt", content: mainCode });
      if (emitMode === "rattle-plain") {
        files.push({
          path: "specs/Lib.antt",
          content: `-- AnTT specifications for ${modName}\nfrom RattleGenerated.Prelude use ℕ, List, length, ◌≡◌, ◌≢◌, ◌≤◌, ◌<◌\n`,
        });
        const proofLines = [
          `from RattleGenerated.Prelude use ThisTarget`,
          `mod proofs ⦃this_target : ThisTarget⦄ where`,
          ``,
          `pub from Rattle.core.specs.Lemmas.Auto use auto as default_tactic`,
          `use Rattle.${modName}.crate.needs as needs`,
        ];
        for (const f of module.functions) {
          if (f.contracts.ensures.length) {
            proofLines.push(`\n-- Proof obligation skeleton for \`${f.name}\`\n-- pub ${f.name} {𝓁} : needs.${f.name}-needs {𝓁}`);
          }
        }
        files.push({ path: "proofs/Lib.antt", content: proofLines.join("\n") + "\n" });

        const loopFns = module.functions.filter((f) => f.body.some((s) => ["While", "WhileLet", "For", "Loop"].includes(s.kind)));
        if (loopFns.length) {
          const invLines = [
            `-- Loop invariant & termination measure templates for \`${modName}\``,
            `from RattleGenerated.Prelude use ThisTarget`,
            `mod invariants ⦃this_target : ThisTarget⦄ where`,
            ``,
          ];
          for (const lf of loopFns) {
            invLines.push(`-- from Rattle.${modName}.crate.given use ${lf.name}-given`);
            invLines.push(`-- abbrev pub ${lf.name} {𝓁} : ${lf.name}-given {𝓁, _}\n`);
          }
          files.push({ path: "proofs/Invariants.antt", content: invLines.join("\n") });
        }
      }
    }

    return {
      ok: true,
      error: null,
      tokens,
      module,
      audit,
      diagnostics,
      lowIRText: formatLowIR(module),
      files,
    };
  }

  const RattleBridgeEngine = {
    VERSION: "0.4.0",
    RATTLE_CAPABILITIES,
    tokenize,
    compile,
    evalFunction,
    differentialVerify,
  };

  if (typeof module !== "undefined" && module.exports) {
    module.exports = RattleBridgeEngine;
  } else {
    globalScope.RattleBridgeEngine = RattleBridgeEngine;
  }
})(typeof globalThis !== "undefined" ? globalThis : this);
