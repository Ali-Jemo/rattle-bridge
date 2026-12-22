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

  check("01. WASM version is 1.2.0", () => {
    assert.strictEqual(rb.version(), "1.2.0");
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

  check("03. WASM Shift-Bound & Array-Index Contract Synthesis", () => {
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

  check("05. WASM Bidirectional Differential Verification + Adversarial Vectors + SHA-256 Certificate", () => {
    const allocSrc = fs.readFileSync(
      path.join(__dirname, "../examples/kernel-allocator/src/lib.rs"),
      "utf8"
    );
    const repA = rb.verify(allocSrc, false);
    assert.strictEqual(repA.ok, true, repA.error);
    assert.strictEqual(repA.mismatches, 0);
    assert(repA.total_vectors >= 30);
    assert.strictEqual(repA.certificate_sha256.length, 64);

    const rtSrc = fs.readFileSync(
      path.join(__dirname, "../examples/verified-math/src/lib.rt"),
      "utf8"
    );
    const repB = rb.verify(rtSrc, true);
    assert.strictEqual(repB.ok, true, repB.error);
    assert.strictEqual(repB.mismatches, 0);
    assert.strictEqual(repB.functions_verified, 4);
    assert.strictEqual(repB.certificate_sha256.length, 64);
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

  check("07. WASM MMIO Driver (const generics + unsafe block + raw ptr nonnull + authentic AnTT record syntax)", () => {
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
    assert(proofs.includes("= record {"), "expected authentic AnTT record proof definition");
    assert(proofs.includes("returns = λ known. grind_qf") || proofs.includes("returns = λ known. omega"), "expected authentic AnTT tactic");
    assert(!proofs.includes(":="), "AnTT must not emit invalid := syntax");
  });

  check("08. WASM Abstract-Interpretation Prover (Interval × TNum × RelationalOrder + SHA-256 Certificate)", () => {
    const rtSrc = fs.readFileSync(
      path.join(__dirname, "../examples/verified-math/src/lib.rt"),
      "utf8"
    );
    const res = rb.prove(rtSrc, true);
    assert.strictEqual(res.ok, true, res.error);
    assert.strictEqual(res.certificate.sha256.length, 64);
    assert(res.certificate.discharged >= 1, `expected >= 1 discharged obligation, got ${res.certificate.discharged}`);
    const pageSrc = `
#![no_std]
pub fn page_align_down(addr: u64) -> u64 {
    addr & 0xFFFFFFFFFFFFF000
}
pub fn classify(x: u64) -> u64 {
    match x {
        0 => 0,
        1 => 1,
        _ => 2,
    }
}
`;
    const res2 = rb.prove(pageSrc, false);
    assert.strictEqual(res2.ok, true, res2.error);
    const alignFn = res2.certificate.functions.find((f) => f.name === "page_align_down");
    assert(alignFn && alignFn.ensures.some((e) => e.includes("4095")), `expected page alignment ensures in ${JSON.stringify(alignFn)}`);
    const clsFn = res2.certificate.functions.find((f) => f.name === "classify");
    assert(clsFn && clsFn.ensures.some((e) => e.includes("result ≤ 2") || e.includes("result <= 2")), `expected result <= 2 in ${JSON.stringify(clsFn)}`);
  });

  check("09. WASM v1.2.0 Interprocedural TNum Alignment + Loop Invariant Synthesis (verified-page-table)", () => {
    const ptSrc = fs.readFileSync(
      path.join(__dirname, "../examples/verified-page-table/src/lib.rs"),
      "utf8"
    );
    const proof = rb.prove(ptSrc, false);
    assert.strictEqual(proof.ok, true, proof.error);
    assert.strictEqual(proof.certificate.sha256.length, 64);
    assert.strictEqual(proof.certificate.discharged, 2);
    assert.strictEqual(proof.certificate.unproven, 0);
    const hdr = proof.certificate.functions.find((f) => f.name === "frame_header_addr");
    assert(hdr && hdr.ensures.some((e) => e.includes("(result & 7) ≡ 0")), `expected interprocedural alignment in ${JSON.stringify(hdr)}`);
    const pml4 = proof.certificate.functions.find((f) => f.name === "pml4_index");
    assert(pml4 && pml4.ensures.some((e) => e.includes("result <= 511")), `expected result <= 511 in ${JSON.stringify(pml4)}`);
    const cnt = proof.certificate.functions.find((f) => f.name === "count_mapped_pages");
    assert(cnt && cnt.loop_invariants.length === 1 && cnt.loop_invariants[0].measure === "64 - now.i", `expected synthesized loop invariant in ${JSON.stringify(cnt)}`);

    const conv = rb.convertRustToRattle(ptSrc);
    assert.strictEqual(conv.ok, true, conv.error);
    const invFile = conv.files.find((f) => f.path === "proofs/Invariants.antt");
    assert(invFile && invFile.content.includes("loop-i = λ now. 0 ≤ now.i ∧ now.i ≤ 64;"), "expected synthesized Invariants.antt");
    assert(invFile.content.includes("loop-i-measure = λ now. 64 - now.i;"), "expected synthesized termination measure");
  });

  check("10. WASM v1.2.0 impl-Method Proving + Concrete Counterexample Witness + Auto-Injected ensures (verified-ringbuf)", () => {
    const rbSrc = fs.readFileSync(
      path.join(__dirname, "../examples/verified-ringbuf/src/lib.rs"),
      "utf8"
    );
    const proof = rb.prove(rbSrc, false);
    assert.strictEqual(proof.ok, true, proof.error);
    const avail = proof.certificate.functions.find((f) => f.name === "RingBuf::available");
    assert(avail && avail.discharged === 1 && avail.unproven === 0, `expected RingBuf::available discharged, got ${JSON.stringify(avail)}`);
    const maskFn = proof.certificate.functions.find((f) => f.name === "RingBuf::mask_index");
    assert(maskFn && maskFn.ensures.some((e) => e.includes("result <= 63")), `expected result <= 63 in ${JSON.stringify(maskFn)}`);
    const ratioFn = proof.certificate.functions.find((f) => f.name === "fill_ratio_percent");
    assert(ratioFn && ratioFn.counterexamples.some((c) => c.obligation === "div_by_zero" && c.assignments.includes("cap=0")), `expected cap=0 counterexample in ${JSON.stringify(ratioFn)}`);

    const conv = rb.convertRustToRattle(rbSrc);
    assert.strictEqual(conv.ok, true, conv.error);
    const rt = conv.files.find((f) => f.path.endsWith(".rt")).content;
    assert(rt.includes("ensures rb_proved_0 { result <= 63 }"), `expected auto-injected ensures in:
${rt}`);
  });

  console.log(`\nRattleBridge WASM Suite v1.2.0: ${passed}/10 PASSED`);
}

main().catch((err) => {
  console.error(err);
  process.exit(1);
});
