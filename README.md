<div align="center">

# RattleBridge

**Bidirectional Rust ⇄ Rattle compiler infrastructure with formal analysis and differential verification.**

[![CI](https://github.com/Ali-Jemo/rattle-bridge/actions/workflows/ci.yml/badge.svg)](https://github.com/Ali-Jemo/rattle-bridge/actions/workflows/ci.yml)
[![Rust](https://img.shields.io/badge/rust-stable%201.97%2B-orange)](https://www.rust-lang.org)
[![License](https://img.shields.io/badge/license-Apache--2.0-blue)](LICENSE)
[![Dependencies](https://img.shields.io/badge/dependencies-0-brightgreen)](Cargo.toml)
[![Tests](https://img.shields.io/badge/tests-74%20Rust%20%C2%B7%2024%20Lab%20%C2%B7%2010%20WASM-success)](#verification-status)

[Quick start](#quick-start) · [How it works](#how-it-works) · [CLI reference](#cli-reference) · [Verification](#verification-status) · [Architecture](docs/ARCHITECTURE.md) · [Limitations](#scope--limitations)

</div>

RattleBridge (`rbridge`) is a compile-time, two-level IR compiler for `#![no_std]` Rust kernel code and
Anthropic's [Rattle](https://github.com/anthropics/rattle). It converts in both directions, emits
Rattle/Bazel crates with AnTT proof artifacts, compiles verified Rattle back to warning-free bare-metal
Rust, and ships with an abstract-interpretation prover, a differential verifier, and a browser-based
WebAssembly lab.

The workspace has **13 crates and zero external dependencies**. Generated code has no runtime
interpreter, FFI shim, or host-runtime dependency.

| At a glance | |
|---|---|
| **Directions** | Rust → Rattle · Rattle → Rust |
| **Inputs** | `#![no_std]` Rust files, Cargo projects, `.rt` Rattle |
| **Outputs** | Rattle + Bazel + AnTT, pure `#![no_std]` Rust |
| **Analysis** | Abstract interpretation, contract synthesis, SHA-256 certificates |
| **Verification** | Boundary + adversarial differential execution |
| **Toolchain** | Stable Rust 1.97+, Node.js 18+ (Lab) |
| **License** | Apache-2.0 |

---

## Table of contents

- [How it works](#how-it-works)
- [Quick start](#quick-start)
- [CLI reference](#cli-reference)
- [Direction A: Rust → Rattle](#direction-a-rust--rattle)
- [Direction B: Rattle → Rust](#direction-b-rattle--rust)
- [Prover and verifier](#prover-and-verifier)
- [Workspace layout](#workspace-layout)
- [Verification status](#verification-status)
- [Performance](#performance)
- [Building from source](#building-from-source)
- [Scope & limitations](#scope--limitations)
- [License](#license)

---

## How it works

```mermaid
flowchart LR
    A["Rust<br/>#![no_std] / Cargo"] -->|convert · convert-project| IR["RBIR<br/>typed two-level IR"]
    B["Rattle<br/>.rt"] -->|convert| IR
    IR -->|rb-analysis| P["Proof obligations<br/>+ SHA-256 certificate"]
    IR -->|rb-backend-rattle| C["Rattle crate<br/>BUILD.bazel · .rt · AnTT"]
    IR -->|rb-backend-rust| D["Pure Rust<br/>#![no_std] · Ring 0"]
    C -->|verify| V["Differential verification<br/>0 mismatches"]
    D -->|verify| V
    P --> V
```

**Highlights**

- **One IR, two directions** — parse and lower Rust or Rattle into RBIR, then emit the other language.
- **Proofs that stay attached** — contracts, loop invariants, and synthesized postconditions flow into
  `.rt`, AnTT specs/proofs, and audit-friendly Rust doc comments.
- **Tests beyond happy paths** — `rbridge verify` compares both sides on boundary values and adversarial
  inputs harvested from symbolic path environments.
- **Runs everywhere** — native CLI, `wasm32-unknown-unknown` engine, and an interactive browser Lab.

---

## Quick start

**Prerequisites:** stable Rust 1.97 or newer. Node.js 18+ is required only for the Lab/WASM suites.
Bare-metal checks additionally need the `x86_64-unknown-none` target.

```bash
git clone https://github.com/Ali-Jemo/rattle-bridge.git
cd rattle-bridge
```

```bash
# 74 Rust unit/E2E tests across 13 crates (zero warnings)
cargo test --workspace --all-targets

# WebAssembly engine + interactive Lab suites
node lab/test_wasm.js    # 10/10
node lab/test_suite.js   # 24/24
```

Generate and verify a proof certificate:

```bash
cargo run --bin rbridge -- prove examples/kernel-allocator/src/lib.rs
cargo run --bin rbridge -- prove examples/mmio-driver/src/lib.rs --json
```

Run differential verification:

```bash
cargo run --bin rbridge -- verify examples/ziqa-kernel-patterns/src/lib.rs
cargo run --bin rbridge -- verify examples/verified-math/src/lib.rt
```

Convert Rust to Rattle:

```bash
cargo run --bin rbridge -- convert examples/ziqa-kernel-patterns/src/lib.rs \
  --to rattle --dialect plain --lower-if-let --monomorphize \
  --fold-consts --synth-contracts --out ./out-ziqa-rattle
```

Convert a multi-file Cargo project to a Bazel/Rattle workspace:

```bash
cargo run --bin rbridge -- convert-project examples/kernel-subsystem \
  --to rattle --dialect plain --lower-try --lower-if-let --out ./out-rattle-proj
```

Compile verified Rattle back to bare-metal Rust:

```bash
cargo run --bin rbridge -- convert examples/verified-math/src/lib.rt \
  --to rust --out ./out-kernel-rust
```

> **Tip:** build once with `cargo build --release` and use `target/release/rbridge` for repeated runs.

---

## CLI reference

| Command | Purpose |
|---|---|
| `rbridge convert <file>` | Convert a single Rust or Rattle file. |
| `rbridge convert-project <dir>` | Convert a multi-file Cargo project and resolve its `mod` tree. |
| `rbridge prove <file>` | Run abstract interpretation and emit a SHA-256 certificate (`--json` supported). |
| `rbridge verify <file>` | Run boundary + adversarial differential verification. |
| `rbridge audit <file>` | Check feature usage against a target capability file (`--caps`). |
| `rbridge inspect <file>` | Print the parsed RBIR. |
| `rbridge bench` | Benchmark the prover and verifier across all examples. |
| `rbridge init <dir>` | Scaffold a mixed Rust/Rattle project. |
| `rbridge cache-stats [dir]` | Show content-addressed cache entries. |

Run `rbridge <command> --help` for the exact usage of any command. Unknown flags and missing values
are rejected with a non-zero exit code.

### Common conversion flags

| Flag | Effect |
|---|---|
| `--to rattle\|rust` | Select the output language. |
| `--dialect rust\|rattle` | Select the Rust-dialect or plain Rattle emitter. |
| `--out <dir>` | Write generated files to a directory. |
| `--cache <dir>` | Enable the content-addressed conversion cache. |
| `--dce` | Remove dead code. |
| `--lower-try` | Lower `?` into explicit control flow. |
| `--lower-if-let`, `--no-lower-if-let` | Enable or disable `if let` / `while let` lowering. |
| `--monomorphize` | Monomorphize generic specializations. |
| `--fold-consts`, `--no-fold-consts` | Enable or disable constant folding. |
| `--synth-contracts` | Synthesize `requires` / `ensures` obligations. |
| `--no-lower-packed`, `--no-lower-unions`, `--no-lower-static-mut` | Opt out of the corresponding lowering pass. |

`convert-project` supports the subset `--to`, `--dialect`, `--out`, `--dce`, `--lower-try`,
`--lower-if-let`, `--monomorphize`, and the `--no-lower-*` switches.

---

## Direction A: Rust → Rattle

`rbridge convert` and `rbridge convert-project` parse `#![no_std]` Rust into RBIR, run the lowering
pipeline, and emit a Rattle crate:

| Output | Contents |
|---|---|
| `BUILD.bazel` | `rattle_library` / `rattle_binary` target |
| `MODULE.bazel` | Bazel module declaration |
| `src/*.rt` | Rattle source, one file per module |
| `specs/Lib.antt` | AnTT specification definitions |
| `proofs/Lib.antt` | Per-function obligations and `record { returns = λ known. <tactic> }` proofs |
| `proofs/Invariants.antt` | Synthesized loop invariants and termination measures (when loops exist) |

Supported constructs include const-generic arrays, `unsafe` blocks and raw pointers, tuple structs,
`type` aliases, `extern "C" fn`, `#[no_mangle]`, `if let` / `while let`, `for &x`, turbofish,
packed structs (reads, writes, and construction rewritten to LE accessors), unions, `static mut`,
`#[repr(C)]` enums, `include_bytes!`, and `?`.

> Union and `static mut` lowering currently rewrites definitions but not every use site. For
> access-heavy code, prefer `--no-lower-unions` / `--no-lower-static-mut` until use-site rewriting
> lands.

---

## Direction B: Rattle → Rust

`rbridge convert file.rt --to rust` erases Rattle's proof layer and emits auditable, dependency-free
Rust:

- `ghost` invariants, `impl Model`, `prove!`, and AnTT contracts become doc comments
  (`@rattle_requires`, `@rattle_ensures`, `@rattle_invariant`).
- `#[no_mangle]` and `extern "C"` signatures survive the round trip.
- Output compiles with `rustc --target x86_64-unknown-none -D warnings` with zero warnings.

---

## Prover and verifier

**Prover (`rbridge prove`, `rb-analysis`, WASM `rb_prove`)**

- Relational reduced product: `IntervalU × IntervalS × TNum × RelationalOrder`.
- Delayed widening, two-pass narrowing, path-sensitive guard refinement, and interprocedural
  alignment propagation.
- Discharges overflow, underflow, division-by-zero, shift, array-bounds, and alignment obligations.
- Synthesizes `ensures` postconditions and loop invariants; injects proven postconditions into `.rt`.
- Checks callee `requires` clauses at call sites against argument ranges and emits counterexamples
  when they may be violated.
- Reports concrete counterexamples for unproven obligations.
- Emits deterministic SHA-256 certificates whose digest covers function tactics, obligations,
  counterexamples, synthesized postconditions, and loop invariants.

**Verifier (`rbridge verify`, `rb-verifier`)**

- Evaluates original and translated RBIR side by side.
- Combines boundary vectors with adversarial inputs from symbolic path environments.
- Reports candidate/verified/unsupported function counts and supported/unsupported vector counts.
- Current examples verify with **0 semantic mismatches**.

Verdicts are coverage-aware:

| Verdict | Meaning | Exit |
|---|---|---|
| `EQUIVALENT (PASS)` | All functions/vectors covered, zero mismatches | 0 |
| `PARTIAL (VERIFIED FUNCTIONS EQUIVALENT)` | Verified functions match; some unsupported coverage | 0 |
| `INCONCLUSIVE (NO COVERAGE)` | Nothing supported was executed | 1 |
| `DIVERGENCE DETECTED (FAIL)` | At least one semantic mismatch | 1 |

Unsupported evaluation outcomes never count as matches. Signed-only modules currently report
`INCONCLUSIVE` rather than a false pass; see the [architecture notes](docs/ARCHITECTURE.md#signed-code-policy).

> **Note:** Direction A produces Bazel/AnTT artifacts aligned with Rattle's format. Full
> kernel-checked compilation requires an external Rattle + AnTT toolchain; the repository validates
> file structure and content, not the external checker itself.

---

## Workspace layout

| Crate | Responsibility |
|---|---|
| `rb-ir` | Two-level typed IR (RBIR-H + RBIR-L CFG/SSA), validator, printer |
| `rb-core` | Frontend/backend traits, pipeline, diagnostics, capability parser |
| `rb-rust-frontend` | `#![no_std]` Rust lexer and recursive-descent parser |
| `rb-rattle-frontend` | Rattle parser (`#[total]`, contracts, ghosts, `impl Model`, `prove!`) |
| `rb-lowering` | Packed/union/static-mut lowering, monomorphization, folding, DCE, caching |
| `rb-analysis` | Reduced-product abstract interpreter, obligation discharge, certificates |
| `rb-backend-rattle` | Rattle, Bazel, specs, proofs, and invariant emission |
| `rb-backend-rust` | Warning-free `#![no_std]` Rust emission |
| `rb-cargo` | Cargo project and recursive module-tree conversion |
| `rb-verifier` | Bidirectional RBIR interpreter and differential verification |
| `rattle-core-rs` | Zero-cost `#![no_std]` runtime (`Slot`, `Seen`, `MaybeNan`, `Simd`) |
| `rb-cli` | `rbridge` command-line interface |
| `rb-wasm` | Zero-dependency WASM engine exposing compiler, prover, and verifier |

Additional assets:

- `lab/` — browser Lab, WASM bridge, prebuilt engine, 24-test Lab suite, 10-test WASM suite.
- `compatibility/rrcl/` — Rattle Rust compatibility library (`BUILD.bazel`, `src/lib.rt`).
- `examples/` — kernel allocator, capability kernel, MMIO driver, page table, ring buffer, math,
  and ZiqaKernel-style patterns.
- `targets/rattle/capabilities.toml` — target capability profile used by `rbridge audit`.

```
.
├── crates/            # 13 workspace crates
├── examples/          # Rust and Rattle fixtures
├── lab/               # Browser Lab + WASM suites
├── compatibility/     # Rattle compatibility library
├── targets/           # Capability profiles
├── docs/              # Architecture and design notes
└── .github/workflows/ # CI + GitHub Pages
```

---

## Verification status

Tested on a 4-core Linux container with stable Rust 1.97, nightly Rust 1.98, and Node.js 26.

| Suite | Command | Result |
|---|---|---|
| Rust workspace | `cargo test --workspace --all-targets` | **74/74 pass**, 0 warnings |
| CLI matrix + parser fuzz | `crates/*/tests/` | 15 integration/fuzz tests |
| Interactive Lab | `node lab/test_suite.js` | **24/24 pass** |
| WASM engine | `node lab/test_wasm.js` | **10/10 pass** |
| Example proofs | `rbridge prove` on all 7 examples | PASS |
| Differential checks | `rbridge verify` on all examples | **0 mismatches** |
| Bare-metal output | `rustc --target x86_64-unknown-none -D warnings` | PASS, 0 warnings |
| Determinism | repeated cached/uncached conversions | byte-identical |
| Round-trip | Rust → Rattle → Rust | compiles clean; `#[no_mangle]` preserved |

The shipped `lab/rattle_bridge.wasm` is rebuilt from the current sources and exposes the same
compiler, prover, and verifier entry points used by the Node.js suite.

---

## Performance

Release profile with fat LTO, measured on the environment above:

| Metric | Measured |
|---|---|
| Turbo warm pass (7 examples) | 2.4–4.9 ms · ~90K–147K lines/sec |
| Cold full pipeline (361 vectors) | 15–56 ms |
| Native CLI binary | 1.4 MB |
| WASM engine | 760 KB |

Numbers vary with CPU, cache state, and input size. Reproduce with:

```bash
cargo build --release
./target/release/rbridge bench
```

The bench reports per-module discharge counts, counterexample counts, vector counts, and cold/turbo
totals.

---

## Building from source

```bash
# Native CLI
cargo build --release

# Bare-metal target check
rustup target add x86_64-unknown-none
cargo check -p rattle-core-rs --target x86_64-unknown-none

# WASM engine (then copy the artifact into lab/)
rustup target add wasm32-unknown-unknown
cargo build -p rb-wasm --target wasm32-unknown-unknown --release
cp target/wasm32-unknown-unknown/release/rb_wasm.wasm lab/rattle_bridge.wasm
```

CI runs the full Rust test suite, the Lab suite, both prover/verifier smoke sets, Direction A/B
conversion checks, bare-metal compilation, and cache hit/miss verification. GitHub Pages publishes
the browser Lab from `lab/`.

---

## Scope & limitations

- **Rust subset, not `rustc_hir`.** The frontend targets clean kernel-style code. Complex lifetime
  elision, procedural macros, and arbitrary trait-solver inference are out of scope.
- **External AnTT validation.** Proof files are structurally validated in-repo; kernel-checked
  compilation depends on the external Rattle + AnTT toolchain.
- **Static analysis is conservative.** Unproven obligations are reported with counterexamples and
  complement, rather than replace, differential testing.
- **Signed arithmetic uses signed intervals.** `IntervalS` drives add/sub/mul/div/rem/neg
  obligations and signed postconditions. Signed fields, method calls, or shifts that cannot be
  typed remain fail-closed with a `signed_arithmetic_unsupported` obligation. Unsupported
  functions produce `PARTIAL` or `INCONCLUSIVE`, never a false `PASS`.
- **Some control flow is fail-closed.** `loop` and `while let` bodies are guarded with an
  `unsupported_control_flow` obligation; their postconditions are not synthesized.
- **Prebuilt WASM.** Rebuild `lab/rattle_bridge.wasm` after changing compiler crates; the browser
  Lab does not compile Rust on demand.
- **Performance is hardware-dependent.** Use `rbridge bench` on your target rather than relying on
  the reference numbers.

---

## License

Licensed under the [Apache License, Version 2.0](LICENSE).
