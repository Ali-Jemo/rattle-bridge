//! Zero-Dependency WebAssembly Engine (`rb-wasm`) v1.3.0
//!
//! Exposes the real Rust RattleBridge compiler & differential verifier directly
//! to browsers and Node.js via a minimal C-ABI linear-memory interface (no `wasm-bindgen`
//! or external crates required).

use rb_backend_rattle::{RattleBackend, RattleEmissionMode};
use rb_backend_rust::RustBackend;
use rb_core::{Backend, CompilerPipeline, Frontend, TargetCapabilities};
use rb_ir::OverflowBehavior;
use rb_lowering::{
    audit_module, ConstantFoldingPass, ContractSynthesisPass, IfLetLoweringPass,
    MonomorphizationPass, OverflowPolicyPass, OwnershipLoweringPass, PackedStructLoweringPass,
    StaticMutLoweringPass, TargetKind, TryOperatorLoweringPass, TypeNormalizationPass,
    TypeResolutionPass, UnionLoweringPass,
};
use rb_rattle_frontend::RattleFrontend;
use rb_rust_frontend::RustFrontend;
use rb_verifier::{differential_verify_rattle_to_rust, differential_verify_rust_to_rattle};
use std::alloc::{alloc, dealloc, Layout};
use std::cell::RefCell;

const RB_WASM_VERSION: &str = "1.3.0";

thread_local! {
    static LAST_RESULT: RefCell<Vec<u8>> = const { RefCell::new(Vec::new()) };
}

fn store_result(json: String) -> *const u8 {
    LAST_RESULT.with(|cell| {
        let mut buf = cell.borrow_mut();
        *buf = json.into_bytes();
        buf.as_ptr()
    })
}

fn json_escape(s: &str) -> String {
    let mut out = String::with_capacity(s.len() + 8);
    for ch in s.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if (c as u32) < 0x20 => out.push_str(&format!("\\u{:04x}", c as u32)),
            c => out.push(c),
        }
    }
    out
}

fn json_err(msg: &str) -> String {
    format!("{{\"ok\":false,\"error\":\"{}\"}}", json_escape(msg))
}

unsafe fn read_utf8<'a>(ptr: *const u8, len: usize) -> Result<&'a str, String> {
    if ptr.is_null() && len > 0 {
        return Err("null pointer with non-zero length".to_string());
    }
    let slice = if len == 0 {
        &[]
    } else {
        std::slice::from_raw_parts(ptr, len)
    };
    std::str::from_utf8(slice).map_err(|e| format!("invalid UTF-8 input: {e}"))
}

// ============================================================================
// Pure Rust API (testable natively with `cargo test -p rb-wasm`)
// ============================================================================

pub fn convert_rust_to_rattle_json(source: &str) -> String {
    let frontend = Box::new(RustFrontend::new()) as Box<dyn Frontend>;
    let backend = Box::new(RattleBackend::new(RattleEmissionMode::PlainRattle)) as Box<dyn Backend>;
    let mut pipeline = CompilerPipeline::new(frontend, backend);
    pipeline.add_pass(Box::new(TypeResolutionPass));
    pipeline.add_pass(Box::new(PackedStructLoweringPass));
    pipeline.add_pass(Box::new(UnionLoweringPass));
    pipeline.add_pass(Box::new(StaticMutLoweringPass));
    pipeline.add_pass(Box::new(TryOperatorLoweringPass));
    pipeline.add_pass(Box::new(IfLetLoweringPass));
    pipeline.add_pass(Box::new(MonomorphizationPass));
    pipeline.add_pass(Box::new(ConstantFoldingPass));
    pipeline.add_pass(Box::new(ContractSynthesisPass));
    pipeline.add_pass(Box::new(TypeNormalizationPass::new(TargetKind::PlainRattle)));
    pipeline.add_pass(Box::new(OverflowPolicyPass::new(OverflowBehavior::ProofObligation)));
    pipeline.add_pass(Box::new(OwnershipLoweringPass));

    match pipeline.compile_source("wasm_module", source) {
        Ok(out) => {
            let files: Vec<String> = out
                .files
                .iter()
                .map(|f| {
                    format!(
                        "{{\"path\":\"{}\",\"content\":\"{}\"}}",
                        json_escape(&f.path),
                        json_escape(&f.content)
                    )
                })
                .collect();
            let diags: Vec<String> = out
                .diagnostics
                .iter()
                .map(|d| {
                    format!(
                        "{{\"feature\":\"{}\",\"message\":\"{}\"}}",
                        json_escape(&d.feature),
                        json_escape(&d.message)
                    )
                })
                .collect();
            format!(
                "{{\"ok\":true,\"version\":\"{}\",\"files\":[{}],\"diagnostics\":[{}]}}",
                RB_WASM_VERSION,
                files.join(","),
                diags.join(",")
            )
        }
        Err(e) => json_err(&e.message),
    }
}

pub fn convert_rattle_to_rust_json(source: &str) -> String {
    let frontend = Box::new(RattleFrontend::new()) as Box<dyn Frontend>;
    let backend = Box::new(RustBackend::new(true)) as Box<dyn Backend>;
    let mut pipeline = CompilerPipeline::new(frontend, backend);
    pipeline.add_pass(Box::new(TypeResolutionPass));
    pipeline.add_pass(Box::new(TypeNormalizationPass::new(TargetKind::PureRustNoStd)));
    pipeline.add_pass(Box::new(OverflowPolicyPass::new(OverflowBehavior::Panic)));
    pipeline.add_pass(Box::new(OwnershipLoweringPass));

    match pipeline.compile_source("wasm_module", source) {
        Ok(out) => {
            let files: Vec<String> = out
                .files
                .iter()
                .map(|f| {
                    format!(
                        "{{\"path\":\"{}\",\"content\":\"{}\"}}",
                        json_escape(&f.path),
                        json_escape(&f.content)
                    )
                })
                .collect();
            let diags: Vec<String> = out
                .diagnostics
                .iter()
                .map(|d| {
                    format!(
                        "{{\"feature\":\"{}\",\"message\":\"{}\"}}",
                        json_escape(&d.feature),
                        json_escape(&d.message)
                    )
                })
                .collect();
            format!(
                "{{\"ok\":true,\"version\":\"{}\",\"files\":[{}],\"diagnostics\":[{}]}}",
                RB_WASM_VERSION,
                files.join(","),
                diags.join(",")
            )
        }
        Err(e) => json_err(&e.message),
    }
}

pub fn verify_json(source: &str, is_rattle: bool) -> String {
    let res = if is_rattle {
        differential_verify_rattle_to_rust("wasm_module", source)
    } else {
        differential_verify_rust_to_rattle("wasm_module", source)
    };
    match res {
        Ok(rep) => format!(
            "{{\"ok\":true,\"functions_verified\":{},\"total_vectors\":{},\"adversarial_vectors\":{},\"mismatches\":{},\"discharged_obligations\":{},\"total_obligations\":{},\"certificate_sha256\":\"{}\",\"summary\":\"{}\"}}",
            rep.functions_verified,
            rep.total_vectors,
            rep.adversarial_vectors,
            rep.mismatches,
            rep.discharged_obligations,
            rep.total_obligations,
            json_escape(&rep.certificate_sha256),
            json_escape(&rep.format_summary())
        ),
        Err(e) => json_err(&e.message),
    }
}

pub fn prove_json(source: &str, is_rattle: bool) -> String {
    let parsed = if is_rattle {
        RattleFrontend::new().analyze_source("wasm_module", source)
    } else {
        RustFrontend::new().analyze_source("wasm_module", source)
    };
    match parsed {
        Ok(mut module) => {
            let _ = rb_core::CompilerPass::run(&TypeResolutionPass, &mut module);
            let _ = rb_core::CompilerPass::run(&ConstantFoldingPass, &mut module);
            let cert = rb_analysis::analyze_module(&module);
            format!("{{\"ok\":true,\"version\":\"{}\",\"summary\":\"{}\",\"certificate\":{}}}", RB_WASM_VERSION, json_escape(&cert.format_summary()), cert.to_json())
        }
        Err(e) => json_err(&e.message),
    }
}

pub fn audit_json(source: &str) -> String {
    let frontend = RustFrontend::new();
    match frontend.analyze_source("wasm_module", source) {
        Ok(module) => {
            let caps = TargetCapabilities::default_rattle();
            let report = audit_module(&module, &caps);
            format!(
                "{{\"ok\":true,\"summary\":\"{}\"}}",
                json_escape(&report.format_summary())
            )
        }
        Err(e) => json_err(&e.message),
    }
}

// ============================================================================
// C-ABI WASM Exports
// ============================================================================

#[no_mangle]
pub extern "C" fn rb_alloc(len: usize) -> *mut u8 {
    if len == 0 {
        return std::ptr::null_mut();
    }
    let layout = Layout::from_size_align(len, 1).expect("valid layout");
    unsafe { alloc(layout) }
}

#[no_mangle]
pub extern "C" fn rb_free(ptr: *mut u8, len: usize) {
    if ptr.is_null() || len == 0 {
        return;
    }
    let layout = Layout::from_size_align(len, 1).expect("valid layout");
    unsafe { dealloc(ptr, layout) };
}

#[no_mangle]
pub extern "C" fn rb_last_len() -> usize {
    LAST_RESULT.with(|cell| cell.borrow().len())
}

#[no_mangle]
pub extern "C" fn rb_version() -> *const u8 {
    store_result(RB_WASM_VERSION.to_string())
}

#[no_mangle]
pub extern "C" fn rb_convert_rust_to_rattle(ptr: *const u8, len: usize) -> *const u8 {
    let json = match unsafe { read_utf8(ptr, len) } {
        Ok(src) => convert_rust_to_rattle_json(src),
        Err(e) => json_err(&e),
    };
    store_result(json)
}

#[no_mangle]
pub extern "C" fn rb_convert_rattle_to_rust(ptr: *const u8, len: usize) -> *const u8 {
    let json = match unsafe { read_utf8(ptr, len) } {
        Ok(src) => convert_rattle_to_rust_json(src),
        Err(e) => json_err(&e),
    };
    store_result(json)
}

#[no_mangle]
pub extern "C" fn rb_verify(ptr: *const u8, len: usize, is_rattle: u32) -> *const u8 {
    let json = match unsafe { read_utf8(ptr, len) } {
        Ok(src) => verify_json(src, is_rattle != 0),
        Err(e) => json_err(&e),
    };
    store_result(json)
}

#[no_mangle]
pub extern "C" fn rb_prove(ptr: *const u8, len: usize, is_rattle: u32) -> *const u8 {
    let json = match unsafe { read_utf8(ptr, len) } {
        Ok(src) => prove_json(src, is_rattle != 0),
        Err(e) => json_err(&e),
    };
    store_result(json)
}

#[no_mangle]
pub extern "C" fn rb_audit(ptr: *const u8, len: usize) -> *const u8 {
    let json = match unsafe { read_utf8(ptr, len) } {
        Ok(src) => audit_json(src),
        Err(e) => json_err(&e),
    };
    store_result(json)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn wasm_api_converts_and_verifies_both_directions() {
        let rust_src = r#"
#![no_std]
pub type Shift = u64;
pub fn shl_mask(x: u64, s: Shift) -> u64 {
    x << s
}
"#;
        let conv = convert_rust_to_rattle_json(rust_src);
        assert!(conv.contains("\"ok\":true"));
        assert!(conv.contains("s < 64"));

        let ver = verify_json(rust_src, false);
        assert!(ver.contains("\"ok\":true"));
        assert!(ver.contains("\"mismatches\":0"));

        let rt_src = r#"
#[total]
pub fn saturating_sub_u64(a: u64, b: u64) -> u64
    ensures { result <= a }
{
    if a < b { 0 } else { a - b }
}
"#;
        let conv_b = convert_rattle_to_rust_json(rt_src);
        assert!(conv_b.contains("\"ok\":true"));
        assert!(conv_b.contains("#![no_std]"));

        let ver_b = verify_json(rt_src, true);
        assert!(ver_b.contains("\"ok\":true"));
        assert!(ver_b.contains("\"mismatches\":0"));

        let proof = prove_json(rt_src, true);
        assert!(proof.contains("\"ok\":true"));
        assert!(proof.contains("\"sha256\":"));
        assert!(proof.contains("\"discharged\":1"));
    }
}
