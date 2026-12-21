# RattleBridge (`rbridge`) v0.2.0

**Unified Bidirectional Language Infrastructure between Rust and Anthropic's Rattle (`anthropics/rattle`).**

RattleBridge is a compile-time, two-level IR (`RBIR`) compiler infrastructure with **zero external crate dependencies**, designed so Rust and Rattle act as native input/output languages of one unified compilation pipeline — **no FFI, no runtime bindings, no interpreter**:

1. **Direction A — Rust (Cargo) ──▶ Native Rattle (Bazel `.rt`):** Translates `#![no_std]` Rust modules and multi-file Cargo projects into native Anthropic Rattle crates (`BUILD.bazel`, `MODULE.bazel`, `.rt` files, `specs/Lib.antt`, `proofs/Lib.antt`) with semantic lowering passes for features Rattle omits (`#[repr(packed)]`, `static mut`, `#[repr(C)]` enums, `include_bytes!`, `?` try-operator).
2. **Direction B — Verified Rattle (`.rt`) ──▶ Pure `#![no_std]` Rust (Ring-0 Kernel Ready):** Erases `ghost` invariants, `impl Model`, `prove!`, and AnTT contracts while preserving them as auditable doc-comments (`@rattle_requires`, `@rattle_ensures`, `@rattle_invariant`), emitting pure `#![no_std]` Rust that `rustc` compiles directly into bare-metal targets such as an OS kernel (`x86_64-unknown-none`).

---

## Architecture

```text
  Rust (.rs / Cargo) ──▶ rb-rust-frontend   ──┐
                                              ├──▶ Unified RBIR (RBIR-H + RBIR-L CFG/SSA)
  Rattle (.rt)       ──▶ rb-rattle-frontend ──┘              │
                                                             ▼
                                                rb-lowering (Semantic Passes)
                                                • IncludeBytesMaterializerPass
                                                • PackedStructLoweringPass (#[repr(packed)] -> [u8; N] + LE readers)
                                                • StaticMutLoweringPass (static mut -> Atomic* / SyncCell)
                                                • TryOperatorLoweringPass (? -> explicit match)
                                                • TypeNormalizationPass (Drop linearity, repr(C) enum -> repr(u32))
                                                • OverflowPolicyPass & OwnershipLoweringPass
                                                • DeadCodeEliminationPass (Reachability Tree Shaking)
                                                • ContentAddressedCache (FNV-1a disk cache)
                                                             │
                                        ┌────────────────────┴────────────────────┐
                                        ▼                                         ▼
                              rb-backend-rattle                          rb-backend-rust
                         (BUILD.bazel + .rt + AnTT)             (Cargo.toml + Pure #![no_std] .rs)
```

---

## Workspace Crates (`v0.2.0`)

| Crate / Folder | Responsibility |
|---|---|
| `crates/rb-ir` | Two-level unified IR (`RBIR-H` structs/enums/traits/impls/generics/match/for/closures/contracts + `RBIR-L` CFG/SSA `BasicBlock`s & `OwnershipOp`), validator, and IR printer |
| `crates/rb-core` | `Frontend`, `Backend`, `CompilerPass`, `CompilerPipeline`, `TargetCapabilities` TOML parser, `Diagnostic`, and `CompatibilityReport` |
| `crates/rb-rust-frontend` | Recursive-descent `#![no_std]` Rust lexer & parser into RBIR with compatibility feature detection |
| `crates/rb-rattle-frontend` | Native `.rt` Rattle parser supporting `#[total]`, `requires`/`ensures`, `ghost` fields/members, `impl Model`, and `prove!` |
| `crates/rb-lowering` | Semantic lowering passes (`PackedStruct`, `StaticMut`, `TryOperator`, `IncludeBytes`, `TypeNormalization`, `OverflowPolicy`, `Ownership`, `DCE`) + `ContentAddressedCache` |
| `crates/rb-backend-rattle` | Native Anthropic Rattle generator (`BUILD.bazel`, `src/*.rt`, `specs/Lib.antt`, `proofs/Lib.antt`) supporting both `#![dialect(Rust)]` and plain `.rt` |
| `crates/rb-backend-rust` | Pure `#![no_std]` Rust generator erasing Rattle ghost/proof layers for bare-metal Ring-0 kernel integration |
| `crates/rb-cargo` | Multi-file Cargo project converter (`Cargo.toml` parser, recursive `mod` tree resolution, optional AOT `rustc -Zunpretty=expanded` hook) |
| `crates/rattle-core-rs` | Zero-cost `#![no_std]` Rust runtime providing `Slot<T>` (`MaybeUninit<T>`), `Seen<T>` (ZST), `MaybeNan<T>`, and `Simd<T, N>` |
| `crates/rb-cli` | `rbridge` CLI binary (`convert`, `convert-project`, `inspect`, `audit`, `init`, `cache-stats`) |
| `compatibility/rrcl` | Native Rattle Rust Compatibility Library (`BUILD.bazel` + `src/lib.rt`) |
| `targets/rattle/capabilities.toml` | Verified capability matrix grounded in official `anthropics/rattle` documentation |

---

## Quick Start

```bash
# Run all workspace unit & bidirectional end-to-end tests
cargo test --workspace

# 1. Inspect RBIR-H & RBIR-L (CFG/SSA) of a Rust #![no_std] kernel module
cargo run --bin rbridge -- inspect examples/kernel-allocator/src/lib.rs

# 2. Audit compatibility against official Anthropic Rattle capabilities
cargo run --bin rbridge -- audit examples/kernel-subsystem/src/gdt.rs --caps targets/rattle/capabilities.toml

# 3. Convert an entire multi-file Cargo kernel subsystem -> Native Rattle + Bazel
cargo run --bin rbridge -- convert-project examples/kernel-subsystem --to rattle --dialect plain --lower-try --out ./out-rattle-proj

# 4. Convert a verified Rattle (.rt) module -> Pure #![no_std] Rust (Ring-0 kernel ready)
cargo run --bin rbridge -- convert examples/verified-math/src/lib.rt --to rust --out ./out-kernel-rust

# 5. Convert with content-addressed caching & dead-code elimination
cargo run --bin rbridge -- convert examples/kernel-allocator/src/lib.rs --to rattle --dce --cache ./.rbridge-cache --out ./out-cached
cargo run --bin rbridge -- cache-stats ./.rbridge-cache
```

---

## Roadmap

- **v0.1.0** — Core two-level RBIR, single-file bidirectional Rust ↔ Rattle conversion, `rattle-core-rs` `no_std` runtime.
- **v0.2.0** (current) — Generics, `trait`, `impl` (`&self`/`&mut self`), `match`/patterns, `for`/ranges, closures, `?` lowering, `#[repr(packed)]` byte-array lowering, `static mut` lowering, `include_bytes!` materializer, `rb-cargo` multi-file project converter, `rrcl` compatibility library, content-addressed cache, and GitHub Actions CI.
- **v0.3.0** — `rustc_private` MIR importer (`rb-rust-mir`) for full monomorphization & trait resolution + automated `rbridge verify` differential test runner.
