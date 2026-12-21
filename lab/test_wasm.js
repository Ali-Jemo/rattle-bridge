#!/usr/bin/env node
"use strict";

const fs = require("fs");
const path = require("path");
const assert = require("assert");
const { loadRattleBridgeWasm } = require("./wasm_bridge.js");

async function main() {
  const wasmPath = path.join(__dirname, "rattle_bridge.wasm");
  if (!fs.existsSync(wasmPath)) {
    throw new Error(`Missing compiled WASM binary at ${wasmPath}`);
  }
  const bytes = fs.readFileSync(wasmPath);
  const rb = await loadRattleBridgeWasm(bytes);

  let passed = 0;
  function check(name, fn) {
    const t0 = Date.now();
    fn();
    passed++;
    console.log(`[PASS] ${name} (${Date.now() - t0}ms)`);
  }

  check("01. WASM version is 0.7.0", () => {
    assert.strictEqual(rb.version(), "0.7.0");
  });

  check("02. WASM Rust -> Rattle (ZiqaKernel patterns + TypeResolution + Monomorphization + PackedStruct)", () => {
    const src = fs.readFileSync(
      path.join(__dirname, "../examples/ziqa-kernel-patterns/src/lib.rs"),
      "utf8"
    );
    const res = rb.convertRustToRattle(src);
    assert.strictEqual(res.ok, true, res.error);
    const rt = res.files.find((f) => f.path.endsWith(".rt"));
    assert(rt, "expected .rt file");
    assert(rt.content.includes("pub raw: [u8; 136]"), "expected 136-byte lowered ZiqaInode");
    assert(rt.content.includes("pub fn clamp_val_u64"), "expected monomorphized clamp_val_u64");
  });

  check("03. WASM Shift-Bound & Array-Index Contract Synthesis (v0.7.0)", () => {
    const src = `
#![no_std]
pub fn read_slot(table: [u64; 16], idx: usize, shift: u64) -> u64 {
    table[idx] >> shift
}
`;
    const res = rb.convertRustToRattle(src);
    assert.strictEqual(res.ok, true, res.error);
    const rt = res.files.find((f) => f.path.endsWith(".rt")).content;
    assert(rt.includes("idx < 16"), `expected idx < 16 in:\n${rt}`);
    assert(rt.includes("shift < 64"), `expected shift < 64 in:\n${rt}`);
  });

  check("04. WASM Direction B (Verified Rattle .rt -> Zero-Warning #![no_std] Rust)", () => {
    const rtSrc = fs.readFileSync(
      path.join(__dirname, "../examples/verified-math/src/lib.rt"),
      "utf8"
    );
    const res = rb.convertRattleToRust(rtSrc);
    assert.strictEqual(res.ok, true, res.error);
    const rs = res.files.find((f) => f.path.endsWith(".rs")).content;
    assert(rs.includes("#![no_std]"));
    assert(!rs.includes("if (a < b)"), "expected clean top-level condition without redundant parens");
  });

  check("05. WASM Bidirectional Differential Verification (Rust -> Rattle & Rattle -> Rust)", () => {
    const allocSrc = fs.readFileSync(
      path.join(__dirname, "../examples/kernel-allocator/src/lib.rs"),
      "utf8"
    );
    const repA = rb.verify(allocSrc, false);
    assert.strictEqual(repA.ok, true, repA.error);
    assert.strictEqual(repA.mismatches, 0);
    assert(repA.total_vectors >= 30);

    const rtSrc = fs.readFileSync(
      path.join(__dirname, "../examples/verified-math/src/lib.rt"),
      "utf8"
    );
    const repB = rb.verify(rtSrc, true);
    assert.strictEqual(repB.ok, true, repB.error);
    assert.strictEqual(repB.mismatches, 0);
    assert.strictEqual(repB.functions_verified, 4);
  });

  check("06. WASM Compatibility Audit", () => {
    const src = fs.readFileSync(
      path.join(__dirname, "../examples/capability-kernel/src/lib.rs"),
      "utf8"
    );
    const rep = rb.audit(src);
    assert.strictEqual(rep.ok, true, rep.error);
    assert(rep.summary.length > 20);
  });


  check("07. WASM MMIO Driver (const generics + unsafe block + raw ptr nonnull contract + structured AnTT)", () => {
    const src = fs.readFileSync(
      path.join(__dirname, "../examples/mmio-driver/src/lib.rs"),
      "utf8"
    );
    const res = rb.convertRustToRattle(src);
    assert.strictEqual(res.ok, true, res.error);
    const rt = res.files.find((f) => f.path.endsWith(".rt")).content;
    const proofs = res.files.find((f) => f.path === "proofs/Lib.antt").content;
    assert(rt.includes("pub raw: [u8; 16]"), "expected 16-byte lowered DmaDescriptor via PhysAddr alias");
    assert(rt.includes("reg ≢ null"), `expected raw pointer nonnull contract in:\n${rt}`);
    assert(rt.includes("shift < 64"), `expected shift < 64 contract in:\n${rt}`);
    assert(proofs.includes(":= default_tactic"), "expected structured AnTT proof obligation");
  });

  console.log(`\nRattleBridge WASM Suite v0.7.0: ${passed}/7 PASSED`);
}

main().catch((err) => {
  console.error(err);
  process.exit(1);
});
