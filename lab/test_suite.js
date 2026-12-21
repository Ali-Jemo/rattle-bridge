// RattleBridge Interactive Lab — Automated Deterministic Test Suite (12 tests)
// Runnable both in Node.js (`node lab/test_suite.js`) AND inside the browser Lab UI.

(function (globalScope) {
  "use strict";

  const Engine =
    typeof module !== "undefined" && module.exports
      ? require("./engine.js")
      : globalScope.RattleBridgeEngine;

  function assert(cond, msg) {
    if (!cond) throw new Error(msg);
  }

  function buildTests(fsExamples) {
    const tests = [
      {
        name: "01. #[repr(packed)] GdtPointer -> #[repr(C)] raw: [u8; 10] + safe LE readers",
        run() {
          const src = `
#![no_std]
#[repr(packed)]
#[derive(Copy, Clone)]
pub struct GdtPointer {
    pub limit: u16,
    pub base: u64,
}
`;
          const res = Engine.compile(src, { direction: "rust-to-rattle-plain", lowerPacked: true });
          assert(res.ok, "compile failed: " + res.error);
          const rt = res.files.find((f) => f.path === "src/lib.rt").content;
          assert(rt.includes("#[repr(C)]"), "missing #[repr(C)]");
          assert(rt.includes("pub raw: [u8; 10]"), "expected exact 10-byte packed layout");
          assert(rt.includes("pub fn read_limit(&self) -> u16"), "missing read_limit reader");
          assert(rt.includes("pub fn read_base(&self) -> u64"), "missing read_base reader");
          assert(rt.includes("<< 56"), "expected 8th byte LE shift (<< 56) for u64 base");
        },
      },
      {
        name: "02. static mut -> lock-free AtomicU64 & rrcl::SyncCell lowering",
        run() {
          const src = `
static mut TICK_COUNT: u64 = 0;
static mut BOOT_MAGIC: u16 = 0xAA55;
`;
          const res = Engine.compile(src, { direction: "rust-to-rattle-plain", lowerStaticMut: true });
          assert(res.ok, "compile failed");
          const rt = res.files.find((f) => f.path === "src/lib.rt").content;
          assert(rt.includes("static TICK_COUNT: core::sync::atomic::AtomicU64 = core::sync::atomic::AtomicU64::new(0);"), "missing AtomicU64 lowering");
          assert(rt.includes("static BOOT_MAGIC: rrcl::SyncCell<u16> = rrcl::SyncCell::new(43605);"), "missing SyncCell lowering");
        },
      },
      {
        name: "03. #[repr(C)] enum -> #[repr(u32)] + #[derive(Drop)] linearity normalization",
        run() {
          const src = `
#[repr(C)]
pub enum PrivilegeLevel {
    Ring0 = 0,
    Ring3 = 3,
}
pub struct LinearGuard {
    pub id: u64,
}
`;
          const res = Engine.compile(src, { direction: "rust-to-rattle-plain" });
          assert(res.ok, "compile failed");
          const rt = res.files.find((f) => f.path === "src/lib.rt").content;
          assert(rt.includes("#[repr(u32)]"), "enum repr(C) not lowered to repr(u32)");
          assert(rt.includes("#[derive(Drop)]\npub struct LinearGuard"), "missing #[derive(Drop)] on non-Copy struct");
        },
      },
      {
        name: "04. Try (`?`) operator -> explicit `match` lowering",
        run() {
          const src = `
pub fn step(x: Result<u64, u32>) -> Result<u64, u32> {
    let v = x?;
    Ok(v + 1)
}
`;
          const res = Engine.compile(src, { direction: "rust-to-rattle-plain", lowerTry: true });
          assert(res.ok, "compile failed");
          const rt = res.files.find((f) => f.path === "src/lib.rt").content;
          assert(!rt.includes("x?"), "`?` was not lowered");
          assert(rt.includes("match x {"), "missing lowered match");
          assert(rt.includes("Ok(__rb_ok) => __rb_ok"), "missing Ok arm");
          assert(rt.includes("return Err(__rb_err);"), "missing Err return arm");
        },
      },
      {
        name: "05. Traits, Generics, impl blocks, for 0..64, match patterns round-trip",
        run() {
          const src = `
#![no_std]
pub trait Allocator {
    fn free_count(&self) -> u64;
}
pub struct Bitmap<T: Copy> {
    pub bits: u64,
    pub tag: T,
}
impl<T: Copy> Allocator for Bitmap<T> {
    fn free_count(&self) -> u64 {
        let mut c: u64 = 0;
        for i in 0..64 {
            if ((self.bits >> i) & 1) == 0 {
                c += 1;
            }
        }
        match c {
            0 => 0,
            n => n,
        }
    }
}
`;
          const res = Engine.compile(src, { direction: "rust-to-rattle-dialect" });
          assert(res.ok, "compile failed");
          const rt = res.files.find((f) => f.path === "src/lib.rt").content;
          assert(rt.includes("#![dialect(Rust)]"), "missing Rust dialect header");
          assert(rt.includes("pub struct Bitmap<T: Copy>"), "generics lost");
          assert(rt.includes("impl<T: Copy> Allocator for Bitmap<T>"), "trait impl lost");
          assert(rt.includes("for i in 0..64"), "for range loop lost");
          assert(rt.includes("match c {"), "match expression lost");
        },
      },
      {
        name: "06. Reachability Tree-Shaking (DCE) prunes dead private functions, keeps transitive helpers",
        run() {
          const src = `
pub fn entry(x: u64) -> u64 {
    used_helper(x)
}
fn used_helper(x: u64) -> u64 {
    x + 1
}
fn dead_helper(x: u64) -> u64 {
    x * 2
}
`;
          const res = Engine.compile(src, { direction: "rust-to-rattle-plain", enableDce: true });
          assert(res.ok, "compile failed");
          const rt = res.files.find((f) => f.path === "src/lib.rt").content;
          assert(rt.includes("fn used_helper"), "used_helper was wrongly pruned");
          assert(!rt.includes("fn dead_helper"), "dead_helper was not pruned");
        },
      },
      {
        name: "07. Direction B (Rattle .rt -> Pure #![no_std] Rust): erases ghost, impl Model, Drop, prove!",
        run() {
          const src = `
#[derive(Drop)]
pub struct BoundedRing {
    pub head: usize,
    pub cap: usize,
    ghost valid: { head < cap },
}
impl Model for BoundedRing {
    ghost Value = { ℕ };
    ghost BoundedRing = { λ h c. h };
}
impl BoundedRing {
    #[total]
    pub fn next(&self) -> usize
        requires { self.now.head < self.now.cap }
        ensures { result < self.now.cap }
    {
        prove! { self.cap > 0 };
        let c = self.head + 1;
        if c == self.cap { 0 } else { c }
    }
}
`;
          const res = Engine.compile(src, { direction: "rattle-to-rust" });
          assert(res.ok, "compile failed");
          const rs = res.files.find((f) => f.path === "src/lib.rs").content;
          assert(rs.includes("#![no_std]"), "missing #![no_std]");
          assert(!rs.includes("ghost valid:"), "ghost field leaked into Rust");
          assert(!rs.includes("#[derive(Drop)]"), "Rattle #[derive(Drop)] leaked into Rust");
          assert(!rs.includes("impl Model for BoundedRing {"), "impl Model leaked into Rust");
          assert(rs.includes("[rattle-erased impl Model for BoundedRing]"), "missing erasure audit trail");
          assert(rs.includes("/// @rattle_requires:"), "missing @rattle_requires doc comment");
          assert(rs.includes("// [rattle-erased prove!]"), "prove! was not erased");
        },
      },
      {
        name: "08. RBIR-L CFG/SSA lowers while/match/if and inserts explicit OwnershipOp::Drop",
        run() {
          const src = `
pub struct OwnedBuf {
    pub len: u64,
}
pub fn consume(buf: OwnedBuf, n: u64) -> u64 {
    let mut i: u64 = 0;
    while i < n {
        i += 1;
    }
    buf.len + i
}
`;
          const res = Engine.compile(src, { direction: "rust-to-rattle-plain" });
          assert(res.ok, "compile failed");
          assert(res.lowIRText.includes("bb0:") && res.lowIRText.includes("bb1:"), "missing CFG basic blocks");
          assert(res.lowIRText.includes("ownership.drop(%v0)"), "missing explicit Drop for non-Copy OwnedBuf");
        },
      },
      {
        name: "09. Strict Safety Guard: rejects unsupported `asm!` cleanly instead of silent corruption",
        run() {
          const src = `
pub unsafe fn halt_cpu() {
    asm!("hlt");
}
`;
          const res = Engine.compile(src, { direction: "rust-to-rattle-plain" });
          assert(!res.ok, "should have rejected unsupported asm! macro");
          assert(res.audit.status === "PARTIAL", "audit should report PARTIAL");
          assert(res.audit.unsupportedCount === 1, "expected 1 unsupported feature");
        },
      },
      {
        name: "10. Generates authentic Anthropic Rattle BUILD.bazel + specs/Lib.antt + proofs/Lib.antt",
        run() {
          const src = `#![no_std]\npub fn add(a: u64, b: u64) -> u64 { a + b }`;
          const res = Engine.compile(src, { direction: "rust-to-rattle-plain", moduleName: "kernel_math" });
          assert(res.ok, "compile failed");
          const paths = res.files.map((f) => f.path);
          assert(paths.includes("BUILD.bazel"), "missing BUILD.bazel");
          assert(paths.includes("specs/Lib.antt"), "missing specs/Lib.antt");
          assert(paths.includes("proofs/Lib.antt"), "missing proofs/Lib.antt");
          const bazel = res.files.find((f) => f.path === "BUILD.bazel").content;
          assert(bazel.includes('load("@rattle//bazel:rules.bzl", "rattle_library")'), "invalid Bazel rule");
          assert(bazel.includes('"@rattle//library/core"'), "no_std should link @rattle//library/core");
        },
      },
    ];

    if (fsExamples) {
      tests.push({
        name: "11. Real Repo Example: examples/kernel-subsystem/{bitmap.rs, gdt.rs} -> Native Rattle",
        run() {
          const r1 = Engine.compile(fsExamples.bitmap, { direction: "rust-to-rattle-plain", lowerTry: true, moduleName: "bitmap" });
          assert(r1.ok, "bitmap.rs failed: " + r1.error);
          const r2 = Engine.compile(fsExamples.gdt, { direction: "rust-to-rattle-plain", lowerPacked: true, lowerStaticMut: true, moduleName: "gdt" });
          assert(r2.ok, "gdt.rs failed: " + r2.error);
          const gdtRt = r2.files.find((f) => f.path === "src/lib.rt").content;
          assert(gdtRt.includes("raw: [u8; 10]") && gdtRt.includes("AtomicU64") && gdtRt.includes("#[repr(u32)]"), "gdt.rs lowering incomplete");
        },
      });
      tests.push({
        name: "12. Real Repo Example: examples/verified-math/src/lib.rt -> Pure #![no_std] Rust",
        run() {
          const res = Engine.compile(fsExamples.verifiedMath, { direction: "rattle-to-rust", moduleName: "verified_math" });
          assert(res.ok, "verified-math failed: " + res.error);
          const rs = res.files.find((f) => f.path === "src/lib.rs").content;
          assert(rs.includes("#![no_std]") && rs.includes("pub fn next_head(&self) -> usize") && !rs.includes("ghost valid_indices"), "verified-math erasure failed");
        },
      });
    }
    return tests;
  }

  function runAllTests(fsExamples) {
    const tests = buildTests(fsExamples);
    const results = [];
    let passed = 0;
    for (const t of tests) {
      const t0 = Date.now();
      try {
        t.run();
        passed++;
        results.push({ name: t.name, ok: true, ms: Date.now() - t0, error: null });
      } catch (err) {
        results.push({ name: t.name, ok: false, ms: Date.now() - t0, error: err.message });
      }
    }
    return { total: tests.length, passed, failed: tests.length - passed, results };
  }

  if (typeof module !== "undefined" && module.exports) {
    if (require.main === module) {
      const fs = require("fs");
      const path = require("path");
      const root = path.resolve(__dirname, "..");
      const fsExamples = {
        bitmap: fs.readFileSync(path.join(root, "examples/kernel-subsystem/src/bitmap.rs"), "utf8"),
        gdt: fs.readFileSync(path.join(root, "examples/kernel-subsystem/src/gdt.rs"), "utf8"),
        verifiedMath: fs.readFileSync(path.join(root, "examples/verified-math/src/lib.rt"), "utf8"),
      };
      const summary = runAllTests(fsExamples);
      for (const r of summary.results) {
        console.log(`${r.ok ? "[PASS]" : "[FAIL]"} ${r.name} (${r.ms}ms)${r.error ? " -> " + r.error : ""}`);
      }
      console.log(`\nRattleBridge Lab Suite: ${summary.passed}/${summary.total} PASSED`);
      process.exit(summary.failed === 0 ? 0 : 1);
    }
    module.exports = { runAllTests };
  } else {
    globalScope.RattleBridgeTests = { runAllTests };
  }
})(typeof globalThis !== "undefined" ? globalThis : this);
