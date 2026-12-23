# RattleBridge Architecture

**Version:** 1.3.0

**Scope:** how source becomes RBIR, how RBIR becomes Rust/Rattle, and where verification
guarantees begin and end.

---

## Design goals

1. **Bidirectional by construction.** Rust and Rattle share one typed IR, shared parsing
   infrastructure, and symmetric emitters.
2. **Zero external dependencies.** Every crate builds with the Rust standard library only;
   the WASM engine uses `alloc`/`core`.
3. **Compile-time output.** Generated Rust/Rattle has no runtime interpreter, FFI shim, or
   host-runtime contract.
4. **Fail closed.** A verification result may claim equivalence only for functions and vectors
   it actually exercised. Unsupported inputs are reported, not silently passed.
5. **Deterministic artifacts.** The same source and pass plan produce byte-identical output and
   stable certificate hashes.

---

## System map

```mermaid
flowchart TB
    subgraph Frontends
        RF[rb-rust-frontend]
        TF[rb-rattle-frontend]
    end

    IR[rb-ir<br/>RBIR-H + RBIR-L]
    CORE[rb-core<br/>pipeline · diagnostics]
    LOWER[rb-lowering<br/>passes · cache]
    AN[rb-analysis<br/>abstract interpreter]
    VER[rb-verifier<br/>differential engine]
    BR[rb-backend-rattle]
    BU[rb-backend-rust]
    CARGO[rb-cargo]
    CLI[rb-cli]
    WASM[rb-wasm]

    RF --> IR
    TF --> IR
    IR --> LOWER
    LOWER --> AN
    LOWER --> BR
    LOWER --> BU
    AN --> VER
    BR --> VER
    BU --> VER
    CORE --- RF
    CORE --- TF
    CORE --- BR
    CORE --- BU
    CARGO --> CLI
    VER --> CLI
    VER --> WASM
    BR --> WASM
    BU --> WASM
```

`rb-ir` has no dependencies. `rb-core` depends only on `rb-ir`. Frontends, lowering, analysis,
and backends depend on those layers; `rb-cargo`, `rb-verifier`, `rb-wasm`, and `rb-cli` compose
them. The shared parser lives in `rb-rust-frontend`; `rb-rattle-frontend` reuses it in
Rattle mode.

---

## Compilation pipeline

1. **Parse** — source becomes `rb_ir::Module` (RBIR-H). The IR stores typed declarations,
   statements, expressions, contracts, and a CFG/SSA sidecar (`Function::low_ir`).
2. **Lower** — ordered `CompilerPass` implementations rewrite representations, resolve types,
   fold constants, normalize overflow policy, and optionally remove dead code.
3. **Validate** — `rb_ir::validate_module` checks structural invariants; backends perform target
   validation.
4. **Emit** — `rb-backend-rattle` produces `.rt`, Bazel, specs, and AnTT proofs;
   `rb-backend-rust` produces audit-friendly `#![no_std]` Rust.

Pipeline assembly is currently repeated in the CLI, `rb-cargo`, `rb-verifier`, and `rb-wasm`.
Unifying it behind a `PipelineSpec` is a roadmap item.

### Representation-lowering caveat

Packed-struct, union, and `static mut` passes rewrite definitions (for example, a packed struct
becomes a `raw` byte array plus accessors). Use-site rewriting is not complete. Until it is,
prefer the `--no-lower-packed`, `--no-lower-unions`, and `--no-lower-static-mut` escape hatches
for code that accesses those items. This is tracked as the top roadmap item after signed
analysis.

---

## Verification model

### Static analysis (`rb-analysis`)

The prover evaluates functions over a reduced product of:

- unsigned intervals (`IntervalU`),
- signed intervals (`IntervalS`),
- tristate bitmasks (`TNum`),
- relational ordering constraints.

It emits obligations for overflow, underflow, division/remainder by zero, shift bounds, array
bounds, alignment, and signed-arithmetic support. Obligations are `Discharged` or
`Unproven { reason }`; unproven cases carry counterexamples where available. The certificate
digest covers function tactics, obligations and statuses, counterexamples, synthesized ensures,
and loop invariants.

**Signed-code policy.** Signed interval refinement is not implemented across the evaluator.
Functions involving signed integers therefore fail closed:

- arithmetic obligations are never reported as discharged under the unsigned model,
- one `signed_arithmetic_unsupported` obligation is added per signed function,
- unsigned-derived `ensures` are suppressed for those functions.

This trades precision for soundness. Implementing signed transfer functions and signed guard
refinement is a roadmap item.

### Differential verification (`rb-verifier`)

The verifier evaluates the original and translated IR side by side over boundary vectors and
adversarial vectors harvested by the prover. Evaluation outcomes are typed:

- `Value` — supported result,
- `Panic` — supported runtime failure,
- `Unsupported` — evaluator could not model the construct.

Verdicts are coverage-aware:

| Verdict | Condition | CLI exit |
|---|---|---|
| `EQUIVALENT (PASS)` | ≥1 function verified, ≥1 supported vector, zero mismatches, zero unsupported coverage | 0 |
| `PARTIAL (VERIFIED FUNCTIONS EQUIVALENT)` | ≥1 function/vector verified, zero mismatches, some unsupported functions/vectors | 0 |
| `INCONCLUSIVE (NO COVERAGE)` | zero verified functions or zero supported vectors | 1 |
| `DIVERGENCE DETECTED (FAIL)` | any semantic mismatch | 1 |

Identical runtime panics on both sides count as equivalent behavior. Unsupported outcomes never
count as matches. The report prints candidate, verified, and unsupported function counts plus
supported and unsupported vector counts.

---

## Extension points

### Add a language construct

1. Add IR types/statements/expressions in `crates/rb-ir/src/lib.rs`.
2. Parse it in `crates/rb-rust-frontend/src/lib.rs` (shared by both frontends).
3. Lower it in `crates/rb-lowering/src/lib.rs` if the backends cannot emit it directly.
4. Emit it from both backends under `crates/rb-backend-*/`.
5. Teach `rb-analysis` and `rb-verifier` its semantics, or classify it as unsupported.
6. Add parser, round-trip, and differential tests.

### Add an obligation

1. Extend `ObligationKind` and `Display`.
2. Generate it in `Analyzer::eval_expr`/`eval_stmt`.
3. Add counterexample harvesting where useful.
4. Add a regression proving discharged and unproven outcomes.

### Add a pass

Implement `rb_core::CompilerPass`, insert it in the appropriate pipeline builders, and test it
before and after `validate_module`. Destructive passes must rewrite all uses or fail with a
diagnostic.

---

## Testing strategy

| Layer | Location | Current coverage |
|---|---|---|
| Unit / crate invariants | `#[cfg(test)]` modules | 58 workspace tests |
| CLI integration matrix | `crates/rb-cli/tests/cli_matrix.rs` | proofs, conversions, determinism, round-trip, errors |
| Parser robustness | `crates/rb-rust-frontend/tests/fuzz_smoke.rs` | 2,000 token-soup + 512 structured mutations per frontend |
| Differential verification | `rb-verifier` unit tests + CLI | 7 examples, 0 mismatches |
| Bare-metal output | CI + `rustc --target x86_64-unknown-none` | zero warnings |
| Browser engine | `node lab/test_wasm.js` | 10/10 |
| Interactive Lab | `node lab/test_suite.js` | 24/24 |

Tests must not depend on the network. Use unique temporary directories for generated output.

---

## Known gaps and roadmap

Ordered by correctness impact:

1. **Signed interval semantics.** Replace the fail-closed guard with signed-valued transfer
   functions and signed guard refinement.
2. **Use-site-aware representation lowering.** Rewrite field/static reads, writes, and
   initializers for packed structs, unions, and `static mut`; otherwise reject with a precise
   diagnostic.
3. **Call-site precondition checking.** Callee `requires` clauses are currently assumed. Check
   them against argument abstract values or propagate callee obligations.
4. **Local/aggregate coverage.** Extend array-bound, alignment, and pointer-safety reasoning to
   aggregates beyond the current scalar/local cases.
5. **Unified pipeline and artifact-bound certificates.** Share one pass plan across CLI, Cargo,
   WASM, and verification; bind certificates to source, IR, pass plan, and emitted artifacts.
6. **Attribute fidelity.** `#[link_section]`, `#[used]`, `#[repr(align(N))]`, and `#[inline]`
   are parsed but not preserved; kernel code should either retain them or receive a clear
   diagnostic.
7. **Cache-key completeness.** Analysis and conversion caches should include constants,
   included-file contents, signatures, and module context.

---

## Repository map

```
crates/
  rb-ir/               typed IR, validator, printer
  rb-core/             traits, pipeline, diagnostics
  rb-rust-frontend/    lexer/parser, shared Rattle mode
  rb-rattle-frontend/  Rattle frontend wrapper
  rb-lowering/         lowering passes + content cache
  rb-analysis/         abstract interpreter + certificates
  rb-backend-rattle/   Rattle/Bazel/AnTT emission
  rb-backend-rust/     no_std Rust emission
  rb-cargo/            multi-file Cargo conversion
  rb-verifier/         differential verification
  rattle-core-rs/      no_std runtime primitives
  rb-cli/              rbridge CLI
  rb-wasm/             WASM engine
lab/                   browser Lab + WASM suites
compatibility/rrcl/    Rattle compatibility library
examples/              Rust/Rattle fixtures
targets/               capability profiles
docs/                  architecture and design notes
```
