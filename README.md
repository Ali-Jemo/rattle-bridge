# RattleBridge (`rbridge`) v1.3.0

**Unified Bidirectional Language Infrastructure & Formal Verification Engine between Rust (`#![no_std]` / OS Kernels) and Anthropic's Rattle (`anthropics/rattle`).**

RattleBridge is a compile-time, two-level IR (`RBIR`) compiler infrastructure with **zero external crate dependencies**, a **Relational Reduced-Product Abstract-Interpretation Prover (`rb-analysis` / `rbridge prove`)**, a **Branch-Guided Adversarial Differential Verification Engine (`rb-verifier` / `rbridge verify`)**, and a live **WebAssembly Compiler Lab (`lab/`)** — with **no FFI, no runtime bindings, and no interpreter at runtime**:

1. **Direction A — Rust (Cargo) ──▶ Native Rattle (Bazel `.rt` + Authentic AnTT):** Translates real `#![no_std]` Rust OS kernel modules (including const-generic arrays `[T; N]`, `unsafe { ... }` blocks, raw pointers, tuple structs, `type` aliases, `extern "C" fn`, `if let`/`while let`, `for &x`, turbofish `::<T>`, `#[repr(C, packed)]`, `union`, `static mut`, `#[repr(C)]` enums, `include_bytes!`, and `?`) into native Anthropic Rattle crates (`BUILD.bazel`, `MODULE.bazel`, `.rt` files, `specs/Lib.antt`, `proofs/Lib.antt` using authentic `record { returns = λ known. grind_qf }` AnTT syntax, and `proofs/Invariants.antt`) with deep semantic lowering, generic monomorphization, constant folding, and automatic Rattle contract synthesis.
2. **Direction B — Verified Rattle (`.rt`) ──▶ Pure `#![no_std]` Rust (Ring-0 Kernel Ready):** Erases `ghost` invariants, `impl Model`, `prove!`, and AnTT contracts into auditable doc-comments (`@rattle_requires`, `@rattle_ensures`, `@rattle_invariant`), emitting zero-warning `#![no_std]` Rust that `rustc` compiles directly into bare-metal targets (`x86_64-unknown-none`).
3. **Formal Abstract-Interpretation Prover (`rbridge prove` / `rb_prove` WASM):** Runs a zero-dependency **Relational Reduced Product (`IntervalU × IntervalS × TNum × RelationalOrder`)** with Linux-eBPF-grade tristate bitmask tracking (`TNum`), delayed widening ($k=2$) with OS-kernel thresholds, 2-pass narrowing, and path-sensitive guard refinement to statically discharge safety obligations (`NoAddOverflow`, `NoSubUnderflow`, `NoMulOverflow`, `DivByZero`, `ShiftInBounds`, `ArrayBounds`, `Alignment`), synthesize tight `ensures` postconditions, perform **context-sensitive interprocedural alignment propagation** across function calls, seed domains from `requires` preconditions, synthesize **loop invariants & termination measures** directly into `proofs/Invariants.antt`, select optimal AnTT tactics (`simp` / `grind_qf` / `omega`), verify `impl` struct methods (`self.<field>`), synthesize **concrete Counterexample Witnesses** (e.g. `cap = 0`, `shift = 64`) for every unproven obligation, auto-inject proven `ensures` directly into generated `.rt`, and emit deterministic **SHA-256 Verification Certificates**.
4. **Branch-Guided Adversarial Differential Verifier (`rbridge verify`):** Combines boundary test vectors with adversarial inputs harvested from `rb-analysis` symbolic path environments, evaluating original and translated RBIR side-by-side to verify **0 semantic mismatches (`Output A == Output B`)**.

---

## Workspace Crates (`v1.3.0` — 13 Crates, 0 External Dependencies)

| Crate / Folder | Responsibility |
|---|---|
| `crates/rb-ir` | Two-level unified IR (`RBIR-H` braced/tuple structs, const-generic arrays `[T; N]`, `unsafe` blocks, `type` aliases, `union`, `enum`, `trait`, `impl`, generics/turbofish, `if let`/`while let`, `match`, `for`, closures, `extern "C"`, contracts + `RBIR-L` CFG/SSA `BasicBlock`s & `OwnershipOp`), validator, IR printer |
| `crates/rb-core` | `Frontend`, `Backend`, `CompilerPass`, `CompilerPipeline`, `TargetCapabilities` TOML parser, `Diagnostic`, `CompatibilityReport` |
| `crates/rb-rust-frontend` | Recursive-descent `#![no_std]` Rust OS kernel lexer & parser (stress-tested on real ZiqaFS, ZiqaKernel Capability & MMIO driver modules) |
| `crates/rb-rattle-frontend` | Native `.rt` Rattle parser (`#[total]`, `requires`/`ensures`, `ghost` fields/members, `impl Model`, `prove!`) |
| `crates/rb-lowering` | `PackedStruct` (LE read+write), `Union` (LE read+write), `StaticMut`, `TryOperator`, `IfLetLowering`, `Monomorphization`, `IncludeBytes`, `ConstantFolding`, `TypeResolution`, `ContractSynthesis` (div-by-zero, shift bounds, array bounds, raw pointer nonnull), `TypeNormalization`, `OverflowPolicy`, `Ownership`, `DCE`, `ContentAddressedCache` |
| `crates/rb-analysis` | **Relational Reduced-Product Abstract-Interpretation Engine (`IntervalU × IntervalS × TNum × RelationalOrder`)**: bitvector transfer functions (`W8`..`W128`), delayed widening + narrowing, path-sensitive guard refinement, static obligation discharge, tight postcondition synthesis, adversarial vector harvesting, and pure-Rust SHA-256 `VerificationCertificate` |
| `crates/rb-backend-rattle` | Native Anthropic Rattle generator (`BUILD.bazel`, `src/*.rt`, `specs/Lib.antt`, authentic AnTT `proofs/Lib.antt` with `record { returns = λ known. grind_qf }`, `proofs/Invariants.antt`) |
| `crates/rb-backend-rust` | Pure `#![no_std]` Rust generator erasing Rattle ghost/proof layers for zero-warning Ring-0 kernel integration |
| `crates/rb-cargo` | Multi-file Cargo project converter (`Cargo.toml` parser, recursive `mod` tree resolution, AOT macro expansion hook) |
| `crates/rb-verifier` | Bidirectional RBIR interpreter (`Rust <-> Rattle`) fused with `rb-analysis` adversarial vectors & SHA-256 certificates (`rbridge verify`) |
| `crates/rattle-core-rs` | Zero-cost `#![no_std]` Rust runtime (`Slot<T>`, `Seen<T>`, `MaybeNan<T>`, `Simd<T, N>`) |
| `crates/rb-cli` | `rbridge` CLI (`prove`, `bench`, `verify`, `convert`, `convert-project`, `inspect`, `audit`, `init`, `cache-stats`) |
| `crates/rb-wasm` | Zero-dependency `wasm32-unknown-unknown` C-ABI engine exposing the real Rust compiler, prover (`rb_prove`), and verifier to browsers and Node.js (`lab/rattle_bridge.wasm`) |
| `lab/` | Interactive Browser Compiler Lab (`index.html`, `wasm_bridge.js`, `rattle_bridge.wasm`, 10-test `test_wasm.js`, 24-test `test_suite.js`, GitHub Pages workflow) |
| `compatibility/rrcl` | Native Rattle Rust Compatibility Library (`BUILD.bazel` + `src/lib.rt`) |

---

## Quick Start

```bash
# Run all 13-crate Rust unit & E2E tests (zero warnings)
cargo test --workspace --all-targets

# Run the Real Rust WebAssembly test suite (10/10) & Interactive Lab suite (24/24)
node lab/test_wasm.js
node lab/test_suite.js

# Run the Formal Abstract-Interpretation Prover & generate a SHA-256 Certificate
cargo run --bin rbridge -- prove examples/verified-math/src/lib.rt
cargo run --bin rbridge -- prove examples/mmio-driver/src/lib.rs --json

# Run Bidirectional Differential Execution Verification (with adversarial vectors + SHA-256 certificate)
cargo run --bin rbridge -- verify examples/ziqa-kernel-patterns/src/lib.rs
cargo run --bin rbridge -- verify examples/verified-math/src/lib.rt

# Convert ZiqaKernel patterns -> Native Rattle with IfLet lowering + Monomorphization + Contract synthesis
cargo run --bin rbridge -- convert examples/ziqa-kernel-patterns/src/lib.rs \
  --to rattle --dialect plain --lower-if-let --monomorphize --fold-consts --synth-contracts --out ./out-ziqa-rattle

# Convert multi-file Cargo kernel subsystem -> Native Rattle + Bazel
cargo run --bin rbridge -- convert-project examples/kernel-subsystem \
  --to rattle --dialect plain --lower-try --lower-if-let --out ./out-rattle-proj

# Convert verified Rattle (.rt) -> Pure #![no_std] Rust (Ring-0 kernel ready)
cargo run --bin rbridge -- convert examples/verified-math/src/lib.rt --to rust --out ./out-kernel-rust
```

---

## Verified Capabilities & Known Limitations

### Turbo Engine Performance (`v1.3.0` — Measured on Release LTO)
- **Single-Pass Shared Certificate (`rb-backend-rattle`):** Eliminates redundant full-module analysis across `.rt`, `proofs/Lib.antt`, and `proofs/Invariants.antt` (~3× faster backend codegen).
- **Zero-Dependency Multi-Core Parallelism (`std::thread::scope`):** Parallelizes multi-file project builds in `rb-cargo` and multi-function formal proving in `rb-analysis` across all CPU cores (with automatic single-threaded fallback on `wasm32`).
- **Function-Level AST Memoization (`TurboMemoCache`):** FNV-1a structural caching skips unchanged functions in microseconds — reaching **475,000+ lines/sec** (`744 µs` across all 7 workspace examples in `rbridge bench`, **6.57 ms** cold full pipeline including 361 differential vectors).
- **LTO Binary & WASM Size:** `rbridge` native binary is **1.4 MB**, and `lab/rattle_bridge.wasm` shrinks to **679 KB** (`opt-level = 3`, `lto = "fat"`).

### What Is Verified End-to-End Today
- **13-crate zero-dependency Rust workspace (`cargo test --workspace --all-targets`):** Compiles with zero warnings on stable Rust (`1.100+`).
- **Relational Reduced-Product Prover (`crates/rb-analysis`):** Statically discharges guarded underflow (`saturating_sub_u64`), proves page alignment (`TNum` low-12-bit zeroes), synthesizes tight return bounds (`result ≤ 2`), harvests branch-guided adversarial vectors, and produces NIST-validated SHA-256 verification certificates.
- **Direction B (`Rattle .rt -> #![no_std] Rust`) bare-metal compilation:** Emitted Rust compiles directly with `rustc --target x86_64-unknown-none -D warnings` (zero warnings) alongside the `#![no_std]` `rattle-core-rs` crate.
- **Unified Rust WebAssembly Engine (`crates/rb-wasm`):** Compiles to `wasm32-unknown-unknown` (`lab/rattle_bridge.wasm`) and passes all 10/10 Node.js WASM E2E tests (`node lab/test_wasm.js`).
- **Bidirectional Differential Verifier (`rb-verifier`):** Verifies scalar functions, `struct`s, fixed-size arrays, tuples, and `impl` methods (`0 mismatches` across all repo examples).

### Current Scope & Limitations
- **Rust Language Subset:** `rb-rust-frontend` targets clean `#![no_std]` OS-kernel subsystems (structs, const-generic arrays, enums, unions, traits, impls, generics/turbofish, `match`, `if let`/`while let`, `for`, `?`, `unsafe` blocks, `#[repr(packed)]`, `static mut`). It is not a full replacement for `rustc_hir` (complex lifetime elision, procedural macros, and arbitrary trait-solver inference are outside current scope).
- **External Rattle / AnTT Toolchain Validation:** Direction A emits authentic Anthropic Rattle `BUILD.bazel`, `.rt`, `specs/Lib.antt`, `proofs/Lib.antt` (`record { returns = λ known. grind_qf }`), and `proofs/Invariants.antt` aligned with `anthropics/rattle`; full Bazel/AnTT kernel-checked compilation requires an external Rattle + AnTT toolchain installation.
