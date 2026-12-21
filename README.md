# RattleBridge (`rbridge`) v0.6.1

**Unified Bidirectional Language Infrastructure between Rust (`#![no_std]` / OS Kernels) and Anthropic's Rattle (`anthropics/rattle`).**

RattleBridge is a compile-time, two-level IR (`RBIR`) compiler infrastructure with **zero external crate dependencies**, an automated **Differential Execution Verification Engine (`rbridge verify`)**, and a live **Interactive Compiler Lab (`lab/`)** — with **no FFI, no runtime bindings, and no interpreter at runtime**:

1. **Direction A — Rust (Cargo) ──▶ Native Rattle (Bazel `.rt` + AnTT):** Translates real `#![no_std]` Rust OS kernel modules (including tuple structs, `type` aliases, `extern "C" fn`, `if let`/`while let`, `for &x`, turbofish `::<T>`, path-qualified macros, `#[repr(C, packed)]`, `union`, `static mut`, `#[repr(C)]` enums, `include_bytes!`, and `?`) into native Anthropic Rattle crates (`BUILD.bazel`, `MODULE.bazel`, `.rt` files, `specs/Lib.antt`, `proofs/Lib.antt`, `proofs/Invariants.antt`) with deep semantic lowering, generic monomorphization, constant folding, and automatic Rattle contract synthesis.
2. **Direction B — Verified Rattle (`.rt`) ──▶ Pure `#![no_std]` Rust (Ring-0 Kernel Ready):** Erases `ghost` invariants, `impl Model`, `prove!`, and AnTT contracts into auditable doc-comments (`@rattle_requires`, `@rattle_ensures`, `@rattle_invariant`), emitting pure `#![no_std]` Rust that `rustc` compiles directly into bare-metal targets (`x86_64-unknown-none`).
3. **Differential Equivalence Verifier (`rbridge verify`):** Evaluates the original Rust RBIR and the translated & re-parsed Rattle RBIR side-by-side on boundary test vectors to verify **0 semantic mismatches (`Output A == Output B`)**.

---

## Workspace Crates (`v0.6.1` — 12 Crates, 0 External Dependencies)

| Crate / Folder | Responsibility |
|---|---|
| `crates/rb-ir` | Two-level unified IR (`RBIR-H` braced/tuple structs, `type` aliases, `union`, `enum`, `trait`, `impl`, generics/turbofish, `if let`/`while let`, `match`, `for`, closures, `extern "C"`, contracts + `RBIR-L` CFG/SSA `BasicBlock`s & `OwnershipOp`), validator, IR printer |
| `crates/rb-core` | `Frontend`, `Backend`, `CompilerPass`, `CompilerPipeline`, `TargetCapabilities` TOML parser, `Diagnostic`, `CompatibilityReport` |
| `crates/rb-rust-frontend` | Recursive-descent `#![no_std]` Rust OS kernel lexer & parser (stress-tested on real ZiqaFS & ZiqaKernel Capability modules) |
| `crates/rb-rattle-frontend` | Native `.rt` Rattle parser (`#[total]`, `requires`/`ensures`, `ghost` fields/members, `impl Model`, `prove!`) |
| `crates/rb-lowering` | `PackedStruct` (LE read+write), `Union` (LE read+write), `StaticMut`, `TryOperator`, `IfLetLowering`, `Monomorphization`, `IncludeBytes`, `ConstantFolding`, `TypeResolution`, `ContractSynthesis`, `TypeNormalization`, `OverflowPolicy`, `Ownership`, `DCE`, `ContentAddressedCache` |
| `crates/rb-backend-rattle` | Native Anthropic Rattle generator (`BUILD.bazel`, `src/*.rt`, `specs/Lib.antt`, `proofs/Lib.antt`, `proofs/Invariants.antt`) |
| `crates/rb-backend-rust` | Pure `#![no_std]` Rust generator erasing Rattle ghost/proof layers for Ring-0 kernel integration |
| `crates/rb-cargo` | Multi-file Cargo project converter (`Cargo.toml` parser, recursive `mod` tree resolution, AOT macro expansion hook) |
| `crates/rb-verifier` | Bidirectional RBIR interpreter (`Rust <-> Rattle`) supporting scalars, structs, arrays, tuples & `impl` methods (`rbridge verify`) |
| `crates/rattle-core-rs` | Zero-cost `#![no_std]` Rust runtime (`Slot<T>`, `Seen<T>`, `MaybeNan<T>`, `Simd<T, N>`) |
| `crates/rb-cli` | `rbridge` CLI (`convert`, `convert-project`, `verify`, `inspect`, `audit`, `init`, `cache-stats`) |
| `crates/rb-wasm` | Zero-dependency `wasm32-unknown-unknown` C-ABI engine exposing the real Rust compiler & verifier to browsers and Node.js (`lab/rattle_bridge.wasm`) |
| `lab/` | Interactive Browser Compiler Lab (`index.html`, `engine.js`, 24-test `test_suite.js`, GitHub Pages workflow) |
| `compatibility/rrcl` | Native Rattle Rust Compatibility Library (`BUILD.bazel` + `src/lib.rt`) |

---

## Quick Start

```bash
# Run all 12-crate Rust unit & E2E tests
cargo test --workspace

# Run the 24-test Lab verification & differential suite (Node.js)
node lab/test_suite.js

# Run Bidirectional Differential Execution Equivalence Verification (Rust -> Rattle & Rattle -> Rust)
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

### What Is Verified End-to-End Today
- **12-crate zero-dependency Rust workspace (`cargo test --workspace`):** Compiles with zero warnings on stable Rust (`1.100+`).
- **Direction B (`Rattle .rt -> #![no_std] Rust`) bare-metal compilation:** Emitted Rust compiles directly with `rustc --target x86_64-unknown-none -D warnings` (zero warnings) alongside the `#![no_std]` `rattle-core-rs` crate.
- **Unified Rust WebAssembly Engine (`crates/rb-wasm`):** Compiles to `wasm32-unknown-unknown` (`lab/rattle_bridge.wasm`, ~630 KB) and passes Node.js E2E tests (`node lab/test_wasm.js`).
- **Bidirectional Differential Verifier (`rb-verifier`):** Verifies scalar functions, `struct`s, fixed-size arrays, tuples, and `impl` methods (`0 mismatches` across all repo examples).

### Current Scope & Limitations
- **Rust Language Subset:** `rb-rust-frontend` targets clean `#![no_std]` OS-kernel subsystems (structs, enums, unions, traits, impls, generics/turbofish, `match`, `if let`/`while let`, `for`, `?`, `#[repr(packed)]`, `static mut`). It is not a full replacement for `rustc_hir` (complex lifetime elision, procedural macros, and arbitrary `unsafe` pointer arithmetic are outside current scope).
- **External Rattle / AnTT Toolchain Validation:** Direction A (`.rt` + `BUILD.bazel` + `.antt`) is currently validated by re-parsing with `rb-rattle-frontend` and differential execution in `rb-verifier`; generated `specs/Lib.antt` and `proofs/Lib.antt` files are proof obligation skeletons rather than automatically discharged AnTT proofs.
