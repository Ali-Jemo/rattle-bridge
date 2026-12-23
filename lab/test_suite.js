// RattleBridge Interactive Lab — Automated Deterministic & Differential Verification Suite (24 tests)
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
        name: "01. #[repr(packed)] GdtPointer -> #[repr(C)] raw: [u8; 10] + LE read & write methods",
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
          assert(rt.includes("pub raw: [u8; 10]"), "expected exact 10-byte packed layout");
          assert(rt.includes("pub fn read_limit(&self) -> u16"), "missing read_limit");
          assert(rt.includes("pub fn write_limit(&mut self, value: u16)"), "missing write_limit");
          assert(rt.includes("pub fn read_base(&self) -> u64"), "missing read_base");
          assert(rt.includes("pub fn write_base(&mut self, value: u64)"), "missing write_base");
        },
      },
      {
        name: "02. `union` CapWord -> safe #[repr(C)] raw: [u8; 8] + LE overlay readers & writers",
        run() {
          const src = `
pub union CapWord {
    pub full: u64,
    pub rights_lo: u32,
}
`;
          const res = Engine.compile(src, { direction: "rust-to-rattle-plain", lowerUnions: true });
          assert(res.ok, "compile failed: " + res.error);
          const rt = res.files.find((f) => f.path === "src/lib.rt").content;
          assert(rt.includes("pub struct CapWord"), "union was not lowered to struct");
          assert(rt.includes("pub raw: [u8; 8]"), "expected 8-byte max union size");
          assert(rt.includes("pub fn read_full(&self) -> u64"), "missing read_full");
          assert(rt.includes("pub fn write_rights_lo(&mut self, value: u32)"), "missing write_rights_lo");
        },
      },
      {
        name: "03. static mut -> lock-free AtomicU64 & rrcl::SyncCell lowering",
        run() {
          const src = `
static mut TICK_COUNT: u64 = 0;
static mut BOOT_MAGIC: u16 = 0xAA55;
`;
          const res = Engine.compile(src, { direction: "rust-to-rattle-plain", lowerStaticMut: true });
          assert(res.ok, "compile failed");
          const rt = res.files.find((f) => f.path === "src/lib.rt").content;
          assert(rt.includes("static TICK_COUNT: core::sync::atomic::AtomicU64 = core::sync::atomic::AtomicU64::new(0);"), "missing AtomicU64");
          assert(rt.includes("static BOOT_MAGIC: rrcl::SyncCell<u16> = rrcl::SyncCell::new(43605);"), "missing SyncCell");
        },
      },
      {
        name: "04. #[repr(C)] enum -> #[repr(u32)] + #[derive(Drop)] linearity normalization",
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
          assert(rt.includes("#[repr(u32)]"), "enum repr(C) not lowered");
          assert(rt.includes("#[derive(Drop)]\npub struct LinearGuard"), "missing #[derive(Drop)]");
        },
      },
      {
        name: "05. Try (`?`) operator -> explicit `match` lowering",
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
          assert(!rt.includes("x?") && rt.includes("match x {"), "`?` was not lowered to match");
        },
      },
      {
        name: "06. Compile-time Constant Folding Pass (`1 << 12` -> `4096`, `10 * 20` -> `200`)",
        run() {
          const src = `
pub const PAGE_SIZE: u64 = 1 << 12;
pub const SLOTS: u64 = 10 * 20;
`;
          const res = Engine.compile(src, { direction: "rust-to-rattle-plain", foldConsts: true });
          assert(res.ok, "compile failed");
          const rt = res.files.find((f) => f.path === "src/lib.rt").content;
          assert(rt.includes("pub const PAGE_SIZE: u64 = 4096;"), "PAGE_SIZE not folded");
          assert(rt.includes("pub const SLOTS: u64 = 200;"), "SLOTS not folded");
        },
      },
      {
        name: "07. Automatic Rattle Contract Synthesis (`requires { d ≢ 0 }` + `#[total]`) + `proofs/Invariants.antt`",
        run() {
          const src = `
pub fn safe_div(n: u64, d: u64) -> u64 {
    n / d
}
pub fn sum_to(n: u64) -> u64 {
    let mut s: u64 = 0;
    let mut i: u64 = 0;
    while i < n { s += i; i += 1; }
    s
}
`;
          const res = Engine.compile(src, { direction: "rust-to-rattle-plain", synthContracts: true, moduleName: "math_mod" });
          assert(res.ok, "compile failed");
          const rt = res.files.find((f) => f.path === "src/lib.rt").content;
          assert(rt.includes("#[total]\npub fn safe_div"), "safe_div should be marked #[total]");
          assert(rt.includes("requires d_nonzero { d ≢ 0 }"), "missing synthesized non-zero divisor contract");
          const inv = res.files.find((f) => f.path === "proofs/Invariants.antt");
          assert(inv && inv.content.includes("sum_to-given"), "missing proofs/Invariants.antt template for loop fn");
        },
      },
      {
        name: "08. Traits, Generics, impl blocks, for 0..64, match patterns round-trip",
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
            if ((self.bits >> i) & 1) == 0 { c += 1; }
        }
        match c { 0 => 0, n => n }
    }
}
`;
          const res = Engine.compile(src, { direction: "rust-to-rattle-dialect" });
          assert(res.ok, "compile failed");
          const rt = res.files.find((f) => f.path === "src/lib.rt").content;
          assert(rt.includes("#![dialect(Rust)]") && rt.includes("impl<T: Copy> Allocator for Bitmap<T>"), "trait impl round-trip failed");
        },
      },
      {
        name: "09. Reachability Tree-Shaking (DCE) prunes unreachable private helpers",
        run() {
          const src = `
pub fn entry(x: u64) -> u64 { used_helper(x) }
fn used_helper(x: u64) -> u64 { x + 1 }
fn dead_helper(x: u64) -> u64 { x * 2 }
`;
          const res = Engine.compile(src, { direction: "rust-to-rattle-plain", enableDce: true });
          assert(res.ok, "compile failed");
          const rt = res.files.find((f) => f.path === "src/lib.rt").content;
          assert(rt.includes("fn used_helper") && !rt.includes("fn dead_helper"), "DCE failed");
        },
      },
      {
        name: "10. Direction B (Rattle .rt -> Pure #![no_std] Rust): erases ghost, impl Model, Drop, prove!",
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
          assert(rs.includes("#![no_std]") && !rs.includes("ghost valid:") && !rs.includes("#[derive(Drop)]"), "erasure failed");
          assert(rs.includes("[rattle-erased impl Model for BoundedRing]"), "missing Model erasure comment");
        },
      },
      {
        name: "11. RBIR-L CFG/SSA lowers while/match/if and inserts explicit OwnershipOp::Drop",
        run() {
          const src = `
pub struct OwnedBuf { pub len: u64 }
pub fn consume(buf: OwnedBuf, n: u64) -> u64 {
    let mut i: u64 = 0;
    while i < n { i += 1; }
    buf.len + i
}
`;
          const res = Engine.compile(src, { direction: "rust-to-rattle-plain" });
          assert(res.ok && res.lowIRText.includes("bb1:") && res.lowIRText.includes("ownership.drop(%v0)"), "RBIR-L drop missing");
        },
      },
      {
        name: "12. Strict Safety Guard: rejects unsupported `asm!` cleanly",
        run() {
          const src = `pub unsafe fn halt_cpu() { asm!("hlt"); }`;
          const res = Engine.compile(src, { direction: "rust-to-rattle-plain" });
          assert(!res.ok && res.audit.status === "PARTIAL" && res.audit.unsupportedCount === 1, "asm guard failed");
        },
      },
      {
        name: "13. Differential Execution Proof (Rust -> Rattle): align_up & count_set_bits (13 vectors, 0 mismatches)",
        run() {
          const src = `
#![no_std]
pub const PAGE_SIZE: u64 = 1 << 12;
pub fn align_up(addr: u64, align: u64) -> u64 {
    let mask = align - 1;
    (addr + mask) & (!mask)
}
pub fn count_set_bits(mut word: u64) -> u64 {
    let mut count: u64 = 0;
    while word != 0 {
        count += word & 1;
        word >>= 1;
    }
    count
}
`;
          const diff = Engine.differentialVerify(src, { direction: "rust-to-rattle-plain", foldConsts: true });
          assert(diff.ok, `differential failure: ${diff.mismatches} mismatches`);
          assert(diff.functionsVerified === 2 && diff.totalVectors >= 13, "too few vectors");
          const c = diff.cases.find((x) => x.fn === "align_up" && x.inputs[0] === 4097);
          assert(c && c.sourceOut === "8192" && c.targetOut === "8192", "wrong align_up(4097, 4096) result");
        },
      },
      {
        name: "14. Differential Execution Proof (Rattle .rt -> #![no_std] Rust): saturating_sub_u64 & classify_status",
        run() {
          const src = `
#[total]
pub fn saturating_sub_u64(a: u64, b: u64) -> u64
    ensures { result <= a }
{
    if a < b { 0 } else { a - b }
}
#[total]
pub fn classify_status(code: u32) -> u32
    ensures { result <= 2 }
{
    match code {
        0 => 0,
        1 | 2 => 1,
        _ => 2,
    }
}
`;
          const diff = Engine.differentialVerify(src, { direction: "rattle-to-rust" });
          assert(diff.ok && diff.functionsVerified === 2 && diff.mismatches === 0, "reverse differential failed");
        },
      },
      {
        name: "15. Authentic Anthropic Rattle BUILD.bazel + specs/Lib.antt + proofs/Lib.antt generation",
        run() {
          const src = `#![no_std]\npub fn add(a: u64, b: u64) -> u64 { a + b }`;
          const res = Engine.compile(src, { direction: "rust-to-rattle-plain", moduleName: "kernel_math" });
          assert(res.ok, "compile failed");
          const bazel = res.files.find((f) => f.path === "BUILD.bazel").content;
          assert(bazel.includes('load("@rattle//bazel:rules.bzl", "rattle_library")') && bazel.includes('"@rattle//library/core"'), "invalid BUILD.bazel");
        },
      },
      {
        name: "16. v1.3.0 Tuple Structs (`CapabilityId(pub u64)`), `type` Aliases & `extern \"C\" fn`",
        run() {
          const src = `
#![no_std]
pub type PhysAddr = u64;
#[derive(Copy, Clone, PartialEq, Eq)]
pub struct CapabilityId(pub u64);

#[no_mangle]
pub extern "C" fn kernel_entry(addr: PhysAddr) -> u64 {
    addr
}
`;
          const res = Engine.compile(src, { direction: "rust-to-rattle-plain" });
          assert(res.ok, "compile failed: " + res.error);
          const rt = res.files.find((f) => f.path === "src/lib.rt").content;
          assert(rt.includes("pub type PhysAddr = u64;"), "missing type alias");
          assert(rt.includes("pub struct CapabilityId(pub u64);"), "missing tuple struct");
          assert(rt.includes('pub extern "C" fn kernel_entry(addr: PhysAddr) -> u64'), "missing extern C fn");
        },
      },
      {
        name: "17. v1.3.0 IfLetLoweringPass (`if let` -> `match`, `while let` -> `loop { match ... }`)",
        run() {
          const src = `
pub fn process(opt: Option<u64>) -> u64 {
    if let Some(pid) = opt {
        return pid;
    }
    while let Some(next) = opt {
        return next;
    }
    0
}
`;
          const res = Engine.compile(src, { direction: "rust-to-rattle-plain", lowerIfLet: true });
          assert(res.ok, "compile failed");
          const rt = res.files.find((f) => f.path === "src/lib.rt").content;
          assert(!rt.includes("if let ") && !rt.includes("while let "), "if let / while let not lowered");
          assert(rt.includes("match opt {") && rt.includes("Some(pid) =>") && rt.includes("loop {"), "canonical match/loop missing");
        },
      },
      {
        name: "18. v1.3.0 Generic MonomorphizationPass (`clamp::<u64>` -> `clamp_u64`) + Differential Proof",
        run() {
          const src = `
#![no_std]
pub fn clamp<T>(val: T, max: T) -> T {
    if val > max { max } else { val }
}
pub fn clamp_page(off: u64, lim: u64) -> u64 {
    clamp::<u64>(off, lim)
}
`;
          const res = Engine.compile(src, { direction: "rust-to-rattle-plain", monomorphize: true });
          assert(res.ok, "compile failed: " + res.error);
          const rt = res.files.find((f) => f.path === "src/lib.rt").content;
          assert(rt.includes("pub fn clamp_u64(val: u64, max: u64) -> u64"), "missing monomorphized clamp_u64");
          assert(rt.includes("clamp_u64(off, lim)"), "call site not rewritten to clamp_u64");
          const diff = Engine.differentialVerify(src, { direction: "rust-to-rattle-plain", monomorphize: true });
          assert(diff.ok && diff.functionsVerified === 1 && diff.totalVectors >= 6 && diff.mismatches === 0, "monomorphized differential failed");
        },
      },
      {
        name: "19. v1.3.0 Bidirectional ZiqaKernel Capability Check (`if let` -> `match`) Differential Proof",
        run() {
          const src = `
#![no_std]
#[no_mangle]
pub extern "C" fn ziqa_cap_check(held: u64, required: u64) -> bool {
    if let 0 = required {
        return true;
    }
    (held & required) == required
}
`;
          const diff = Engine.differentialVerify(src, { direction: "rust-to-rattle-plain", lowerIfLet: true });
          assert(diff.ok && diff.functionsVerified === 1 && diff.totalVectors >= 6 && diff.mismatches === 0, "ziqa_cap_check differential failed");
          const res = Engine.compile(src, { direction: "rust-to-rattle-plain", lowerIfLet: true });
          const rt = res.files.find((f) => f.path === "src/lib.rt").content;
          const rev = Engine.compile(rt, { direction: "rattle-to-rust" });
          assert(rev.ok && rev.files.find((f) => f.path === "src/lib.rs").content.includes('extern "C" fn ziqa_cap_check'), "reverse round-trip failed");
        },
      },
    ];

    if (fsExamples) {
      tests.push({
        name: "20. Real Repo Example: examples/kernel-subsystem/{bitmap.rs, gdt.rs} -> Native Rattle",
        run() {
          const r1 = Engine.compile(fsExamples.bitmap, { direction: "rust-to-rattle-plain", lowerTry: true, moduleName: "bitmap" });
          assert(r1.ok, "bitmap.rs failed: " + r1.error);
          const r2 = Engine.compile(fsExamples.gdt, { direction: "rust-to-rattle-plain", lowerPacked: true, lowerStaticMut: true, moduleName: "gdt" });
          assert(r2.ok, "gdt.rs failed: " + r2.error);
          const gdtRt = r2.files.find((f) => f.path === "src/lib.rt").content;
          assert(gdtRt.includes("raw: [u8; 10]") && gdtRt.includes("write_base") && gdtRt.includes("AtomicU64"), "gdt.rs lowering incomplete");
        },
      });
      tests.push({
        name: "21. Real Repo Example: examples/verified-math/src/lib.rt -> Pure #![no_std] Rust + Differential Proof",
        run() {
          const res = Engine.compile(fsExamples.verifiedMath, { direction: "rattle-to-rust", moduleName: "verified_math" });
          assert(res.ok, "verified-math failed: " + res.error);
          const diff = Engine.differentialVerify(fsExamples.verifiedMath, { direction: "rattle-to-rust", moduleName: "verified_math" });
          assert(diff.ok && diff.mismatches === 0 && diff.functionsVerified >= 2, "verified-math differential failed");
        },
      });
      tests.push({
        name: "22. Real Repo Example: examples/capability-kernel/src/lib.rs (Union + Packed IDT + 25-Vector Differential Proof)",
        run() {
          const res = Engine.compile(fsExamples.capKernel, {
            direction: "rust-to-rattle-plain",
            lowerPacked: true,
            lowerUnions: true,
            foldConsts: true,
            synthContracts: true,
            moduleName: "capability_kernel",
          });
          assert(res.ok, "capability-kernel failed: " + res.error);
          const rt = res.files.find((f) => f.path === "src/lib.rt").content;
          assert(rt.includes("pub const PAGE_SIZE: u64 = 4096;"), "const folding failed");
          assert(rt.includes("pub struct CapWord"), "union lowering failed");
          assert(rt.includes("requires unit_nonzero { unit ≢ 0 }"), "contract synthesis failed");
          const diff = Engine.differentialVerify(fsExamples.capKernel, {
            direction: "rust-to-rattle-plain",
            lowerPacked: true,
            lowerUnions: true,
            foldConsts: true,
            synthContracts: true,
            moduleName: "capability_kernel",
          });
          assert(diff.ok && diff.functionsVerified === 4 && diff.totalVectors >= 25 && diff.mismatches === 0, "capability-kernel differential failed");
        },
      });
      tests.push({
        name: "23. REAL ZiqaKernel Stress Test: ziqafs/types.rs (`#[repr(C, packed)]` 136-byte Inode + BlockHeader + const assert)",
        run() {
          const src = fsExamples.ziqaFsTypes || fsExamples.ziqaPatterns;
          const res = Engine.compile(src, { direction: "rust-to-rattle-plain", lowerPacked: true, moduleName: "ziqafs_types" });
          assert(res.ok, "ziqafs types.rs failed: " + res.error);
          const rt = res.files.find((f) => f.path === "src/lib.rt").content;
          assert(rt.includes("pub raw: [u8; 136]"), "expected exact 136-byte packed Inode layout");
          assert(rt.includes("pub fn read_checksum(&self) -> u32") && rt.includes("pub fn write_size(&mut self, value: u32)"), "missing Inode LE accessors");
          assert(rt.includes("#[repr(u8)]") && rt.includes("pub enum JournalOp"), "missing #[repr(u8)] JournalOp");
          if (fsExamples.ziqaFsTypes) {
            assert(rt.includes("pub raw: [u8; 4]"), "missing 4-byte BlockHeader lowering");
          }
        },
      });
      tests.push({
        name: "24. REAL ZiqaKernel Stress Test: capability/mod.rs + examples/ziqa-kernel-patterns (Tuple Struct, if let, for &x, Monomorphization + Diff Verify)",
        run() {
          if (fsExamples.ziqaCapMod) {
            const capRes = Engine.compile(fsExamples.ziqaCapMod, {
              direction: "rust-to-rattle-plain",
              lowerIfLet: true,
              moduleName: "ziqa_capability",
            });
            assert(capRes.ok, "ziqa capability/mod.rs failed: " + capRes.error);
            const capRt = capRes.files.find((f) => f.path === "src/lib.rt").content;
            assert(capRt.includes("pub struct CapabilityId(pub u64);"), "missing CapabilityId tuple struct");
            assert(!capRt.includes("if let "), "if let should be lowered to canonical match in capability/mod.rs");
            assert(capRt.includes("for &target_id in (&descendants)"), "missing for &target_id loop");
            assert(capRt.includes("crate::println!("), "missing path-qualified crate::println! macro");
          }
          const patRes = Engine.compile(fsExamples.ziqaPatterns, {
            direction: "rust-to-rattle-plain",
            lowerPacked: true,
            lowerIfLet: true,
            monomorphize: true,
            synthContracts: true,
            moduleName: "ziqa_patterns",
          });
          assert(patRes.ok, "ziqa-kernel-patterns failed: " + patRes.error);
          const patRt = patRes.files.find((f) => f.path === "src/lib.rt").content;
          assert(patRt.includes("pub raw: [u8; 136]") && patRt.includes("pub fn clamp_val_u64"), "ziqa patterns lowering incomplete");
          const diff = Engine.differentialVerify(fsExamples.ziqaPatterns, {
            direction: "rust-to-rattle-plain",
            lowerPacked: true,
            lowerIfLet: true,
            monomorphize: true,
            moduleName: "ziqa_patterns",
          });
          assert(diff.ok && diff.functionsVerified === 2 && diff.totalVectors >= 12 && diff.mismatches === 0, "ziqa-kernel-patterns differential failed");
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
      const readIfExists = (p) => (fs.existsSync(p) ? fs.readFileSync(p, "utf8") : null);
      const ziqaTypesPath =
        process.env.RATTLE_ZIQA_TYPES || "/gcs/workspace/connectors/github/types.rs";
      const ziqaCapModPath =
        process.env.RATTLE_ZIQA_CAP_MOD || "/gcs/workspace/connectors/github/mod.rs";
      const fsExamples = {
        bitmap: fs.readFileSync(path.join(root, "examples/kernel-subsystem/src/bitmap.rs"), "utf8"),
        gdt: fs.readFileSync(path.join(root, "examples/kernel-subsystem/src/gdt.rs"), "utf8"),
        verifiedMath: fs.readFileSync(path.join(root, "examples/verified-math/src/lib.rt"), "utf8"),
        capKernel: fs.readFileSync(path.join(root, "examples/capability-kernel/src/lib.rs"), "utf8"),
        ziqaPatterns: fs.readFileSync(path.join(root, "examples/ziqa-kernel-patterns/src/lib.rs"), "utf8"),
        ziqaFsTypes: readIfExists(ziqaTypesPath),
        ziqaCapMod: readIfExists(ziqaCapModPath),
      };
      if (!fsExamples.ziqaCapMod) {
        console.log(
          `[SKIP] External ZiqaKernel fixture not found: ${ziqaCapModPath}. ` +
            "Set RATTLE_ZIQA_CAP_MOD to enable the capability/mod.rs assertions in test 24."
        );
      }
      const summary = runAllTests(fsExamples);
      for (const r of summary.results) {
        console.log(`${r.ok ? "[PASS]" : "[FAIL]"} ${r.name} (${r.ms}ms)${r.error ? " -> " + r.error : ""}`);
      }
      console.log(`\nRattleBridge Lab Suite v1.3.0: ${summary.passed}/${summary.total} PASSED`);
      process.exit(summary.failed === 0 ? 0 : 1);
    }
    module.exports = { runAllTests };
  } else {
    globalScope.RattleBridgeTests = { runAllTests };
  }
})(typeof globalThis !== "undefined" ? globalThis : this);
