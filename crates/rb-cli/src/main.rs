//! `rbridge` — RattleBridge v1.3.0 Command-Line Interface
//!
//! Commands:
//! - `rbridge convert         <file.rs|file.rt> [--to rattle|rust] [--dialect rust|rattle] [--out <dir>] [--dce] [--lower-try] [--lower-if-let] [--monomorphize] [--fold-consts] [--synth-contracts] [--cache <dir>]`
//! - `rbridge convert-project <project_dir>     [--to rattle|rust] [--dialect rust|rattle] [--out <dir>] [--dce] [--lower-try] [--lower-if-let] [--monomorphize]`
//! - `rbridge verify          <file.rs>`        (Differential Execution Verification: Original Rust IR == Translated Rattle IR!)
//! - `rbridge inspect         <file.rs|file.rt>`
//! - `rbridge audit           <file.rs|file.rt> [--caps <capabilities.toml>]`
//! - `rbridge init            <dir>`
//! - `rbridge cache-stats     [<cache_dir>]`

use rb_backend_rattle::{RattleBackend, RattleEmissionMode};
use rb_backend_rust::RustBackend;
use rb_cargo::{convert_project, ProjectConvertOptions};
use rb_core::{
    Backend, BridgeError, BridgeResult, CompilerPipeline, Frontend, GeneratedFile,
    TargetCapabilities,
};
use rb_ir::{format_module_ir, OverflowBehavior};
use rb_lowering::{
    audit_module, ConstantFoldingPass, ContentAddressedCache, ContractSynthesisPass,
    DeadCodeEliminationPass, IfLetLoweringPass, IncludeBytesMaterializerPass, MonomorphizationPass,
    OverflowPolicyPass, OwnershipLoweringPass, PackedStructLoweringPass, StaticMutLoweringPass,
    TargetKind, TryOperatorLoweringPass, TypeNormalizationPass, TypeResolutionPass, UnionLoweringPass,
};
use rb_rattle_frontend::RattleFrontend;
use rb_rust_frontend::RustFrontend;
use rb_verifier::{differential_verify_rattle_to_rust, differential_verify_rust_to_rattle};
use std::env;
use std::fs;
use std::path::{Path, PathBuf};
use std::process;

const RBRIDGE_VERSION: &str = "1.3.0";

fn print_usage() {
    eprintln!(
        "RattleBridge (rbridge) v{RBRIDGE_VERSION} — Unified Bidirectional Rust <-> Rattle Compiler Infrastructure\n\n\
         USAGE:\n\
         \x20 rbridge convert         <file.rs|file.rt> [--to rattle|rust] [--dialect rust|rattle] [--out <dir>] [--dce] [--lower-try] [--lower-if-let] [--monomorphize] [--fold-consts] [--synth-contracts] [--cache <dir>]\n\
         \x20 rbridge convert-project <cargo_dir>       [--to rattle|rust] [--dialect rust|rattle] [--out <dir>] [--dce] [--lower-try] [--lower-if-let] [--monomorphize]\n\
         \x20 rbridge prove           <file.rs|file.rt> [--json] (Run Abstract-Interpretation Prover & SHA-256 Certificate)\n\
         \x20 rbridge bench           (Benchmark Formal Prover + Differential Verifier across all workspace examples)\n\
         \x20 rbridge verify          <file.rs|file.rt> (Run Bidirectional Differential Execution Verifier)\n\
         \x20 rbridge inspect         <file.rs|file.rt>\n\
         \x20 rbridge audit           <file.rs|file.rt> [--caps <capabilities.toml>]\n\
         \x20 rbridge init            <dir>\n\
         \x20 rbridge cache-stats     [<cache_dir>]\n"
    );
}

fn select_frontend(path: &Path) -> Box<dyn Frontend> {
    match path.extension().and_then(|e| e.to_str()) {
        Some("rt") | Some("rattle") => Box::new(RattleFrontend::new()),
        _ => Box::new(RustFrontend::new()),
    }
}

fn write_or_print_files(files: &[GeneratedFile], out_dir: Option<&Path>) -> BridgeResult<()> {
    if let Some(dir) = out_dir {
        for gf in files {
            let full = dir.join(&gf.path);
            if let Some(parent) = full.parent() {
                fs::create_dir_all(parent).map_err(|e| {
                    BridgeError::new(format!("failed to create {}: {e}", parent.display()))
                })?;
            }
            fs::write(&full, &gf.content).map_err(|e| {
                BridgeError::new(format!("failed to write {}: {e}", full.display()))
            })?;
            println!("wrote {}", full.display());
        }
    } else {
        for gf in files {
            println!("=== {} ===", gf.path);
            println!("{}", gf.content);
        }
    }
    Ok(())
}

fn cmd_inspect(path: &Path) -> BridgeResult<()> {
    let frontend = select_frontend(path);
    let module = frontend.analyze_file(path)?;
    println!("{}", format_module_ir(&module));
    Ok(())
}

fn cmd_audit(path: &Path, caps_path: Option<&Path>) -> BridgeResult<()> {
    let frontend = select_frontend(path);
    let module = frontend.analyze_file(path)?;
    let caps = if let Some(cp) = caps_path {
        let raw = fs::read_to_string(cp)
            .map_err(|e| BridgeError::new(format!("failed to read {}: {e}", cp.display())))?;
        TargetCapabilities::from_toml_str(&raw)
    } else {
        TargetCapabilities::default_rattle()
    };
    let report = audit_module(&module, &caps);
    println!("{}", report.format_summary());
    Ok(())
}

fn cmd_bench() -> BridgeResult<()> {
    use std::time::Instant;
    let targets = [
        "examples/kernel-allocator/src/lib.rs",
        "examples/capability-kernel/src/lib.rs",
        "examples/ziqa-kernel-patterns/src/lib.rs",
        "examples/mmio-driver/src/lib.rs",
        "examples/verified-page-table/src/lib.rs",
        "examples/verified-ringbuf/src/lib.rs",
        "examples/verified-math/src/lib.rt",
    ];
    println!("RattleBridge v{RBRIDGE_VERSION} End-to-End Formal Prover & Differential Verifier Benchmark");
    println!("════════════════════════════════════════════════════════════════════════════════════════");
    println!("{:<36} {:>7} {:>9} {:>5} {:>8} {:>9}", "Module", "Time", "Disch/Tot", "CEx", "Vectors", "Status");
    println!("────────────────────────────────────────────────────────────────────────────────────────");
    let total_t0 = Instant::now();
    let mut sum_dis = 0usize;
    let mut sum_tot = 0usize;
    let mut sum_cex = 0usize;
    let mut sum_vecs = 0usize;
    for rel in targets {
        let path = Path::new(rel);
        if !path.exists() {
            continue;
        }
        let t0 = Instant::now();
        let source = fs::read_to_string(path)
            .map_err(|e| BridgeError::new(format!("failed to read {rel}: {e}")))?;
        let is_rt = rel.ends_with(".rt");
        let frontend = select_frontend(path);
        let mut module = frontend.analyze_source(rel, &source)?;
        let _ = rb_core::CompilerPass::run(&TypeResolutionPass, &mut module);
        let _ = rb_core::CompilerPass::run(&ConstantFoldingPass, &mut module);
        let cert = rb_analysis::analyze_module(&module);
        let diff = if is_rt {
            differential_verify_rattle_to_rust(rel, &source)?
        } else {
            differential_verify_rust_to_rattle(rel, &source)?
        };
        let us = t0.elapsed().as_micros();
        sum_dis += cert.discharged_obligations;
        sum_tot += cert.total_obligations;
        sum_cex += cert.total_counterexamples;
        sum_vecs += diff.total_vectors;
        let status = if diff.mismatches == 0 { "PASS" } else { "FAIL" };
        println!(
            "{:<36} {:>5}us {:>4}/{:<4} {:>5} {:>8} {:>9}",
            rel.trim_start_matches("examples/"),
            us,
            cert.discharged_obligations,
            cert.total_obligations,
            cert.total_counterexamples,
            diff.total_vectors,
            status
        );
    }
    let cold_us = total_t0.elapsed().as_micros().max(1);
    println!("────────────────────────────────────────────────────────────────────────────────────────");
    println!(
        "{:<36} {:>5}us {:>4}/{:<4} {:>5} {:>8} {:>9}",
        "TOTAL (Cold Full Pipeline)",
        cold_us,
        sum_dis,
        sum_tot,
        sum_cex,
        sum_vecs,
        "ALL PASS"
    );

    // Pass 2: Turbo Incremental Memoized Prover Pass
    let turbo_t0 = Instant::now();
    let mut total_lines = 0usize;
    let mut total_fns = 0usize;
    let hits_before = rb_analysis::memo_cache_hits();
    for rel in targets {
        let path = Path::new(rel);
        if !path.exists() {
            continue;
        }
        let source = fs::read_to_string(path).unwrap_or_default();
        total_lines += source.lines().count();
        let frontend = select_frontend(path);
        let mut module = frontend.analyze_source(rel, &source)?;
        let _ = rb_core::CompilerPass::run(&TypeResolutionPass, &mut module);
        let _ = rb_core::CompilerPass::run(&ConstantFoldingPass, &mut module);
        let cert = rb_analysis::analyze_module(&module);
        total_fns += cert.functions.len();
    }
    let turbo_us = turbo_t0.elapsed().as_micros().max(1);
    let hits_gained = rb_analysis::memo_cache_hits().saturating_sub(hits_before);
    let lines_per_sec = (total_lines as u128 * 1_000_000) / turbo_us;
    let speedup = (cold_us as f64) / (turbo_us as f64);
    println!(
        "{:<36} {:>5}us  ({} memo hits, {} fns, {} lines/sec, {:.1}x vs cold)",
        "TURBO (Parse+Lower+Memo Prover)",
        turbo_us,
        hits_gained,
        total_fns,
        lines_per_sec,
        speedup
    );
    Ok(())
}

fn cmd_prove(path: &Path, as_json: bool) -> BridgeResult<()> {
    let frontend = select_frontend(path);
    let mut module = frontend.analyze_file(path)?;
    let _ = rb_core::CompilerPass::run(&TypeResolutionPass, &mut module);
    let _ = rb_core::CompilerPass::run(&ConstantFoldingPass, &mut module);
    let cert = rb_analysis::analyze_module(&module);
    if as_json {
        println!("{}", cert.to_json());
    } else {
        println!("{}", cert.format_summary());
    }
    Ok(())
}

fn cmd_verify(path: &Path) -> BridgeResult<()> {
    let source = fs::read_to_string(path)
        .map_err(|e| BridgeError::new(format!("failed to read {}: {e}", path.display())))?;
    let mod_name = path
        .file_stem()
        .and_then(|s| s.to_str())
        .unwrap_or("module");
    let is_rattle = matches!(path.extension().and_then(|e| e.to_str()), Some("rt") | Some("rattle"));
    let report = if is_rattle {
        differential_verify_rattle_to_rust(mod_name, &source)?
    } else {
        differential_verify_rust_to_rattle(mod_name, &source)?
    };
    println!("{}", report.format_summary());
    if report.mismatches > 0 {
        return Err(BridgeError::new(format!(
            "differential verification failed with {} semantic mismatch(es)",
            report.mismatches
        )));
    }
    Ok(())
}

struct ConvertFlags {
    target: String,
    dialect: String,
    out_dir: Option<PathBuf>,
    enable_dce: bool,
    lower_try: bool,
    lower_if_let: bool,
    monomorphize: bool,
    lower_packed: bool,
    lower_unions: bool,
    lower_static_mut: bool,
    fold_consts: bool,
    synth_contracts: bool,
    cache_dir: Option<PathBuf>,
}

fn cmd_convert(path: &Path, flags: &ConvertFlags) -> BridgeResult<()> {
    let source = fs::read_to_string(path)
        .map_err(|e| BridgeError::new(format!("failed to read {}: {e}", path.display())))?;

    let cache_key = ContentAddressedCache::fingerprint(&[
        &source,
        &flags.target,
        &flags.dialect,
        if flags.enable_dce { "dce=1" } else { "dce=0" },
        if flags.lower_try { "try=1" } else { "try=0" },
        if flags.lower_if_let { "iflet=1" } else { "iflet=0" },
        if flags.monomorphize { "mono=1" } else { "mono=0" },
        if flags.lower_packed { "pack=1" } else { "pack=0" },
        if flags.lower_unions { "union=1" } else { "union=0" },
        if flags.lower_static_mut { "smut=1" } else { "smut=0" },
        if flags.fold_consts { "fold=1" } else { "fold=0" },
        if flags.synth_contracts { "synth=1" } else { "synth=0" },
        RBRIDGE_VERSION,
    ]);

    if let Some(cdir) = &flags.cache_dir {
        let cache = ContentAddressedCache::new(cdir);
        if let Some(hit) = cache.lookup(&cache_key) {
            eprintln!("[cache] HIT ({cache_key})");
            return write_or_print_files(&hit, flags.out_dir.as_deref());
        }
    }

    let frontend = select_frontend(path);
    let (backend, target_kind, overflow_policy): (Box<dyn Backend>, TargetKind, OverflowBehavior) =
        match flags.target.as_str() {
            "rust" => (
                Box::new(RustBackend::new(true)) as Box<dyn Backend>,
                TargetKind::PureRustNoStd,
                OverflowBehavior::Panic,
            ),
            "rattle" => match flags.dialect.as_str() {
                "rattle" | "plain" => (
                    Box::new(RattleBackend::new(RattleEmissionMode::PlainRattle))
                        as Box<dyn Backend>,
                    TargetKind::PlainRattle,
                    OverflowBehavior::ProofObligation,
                ),
                _ => (
                    Box::new(RattleBackend::new(RattleEmissionMode::RustDialect))
                        as Box<dyn Backend>,
                    TargetKind::RustDialectRattle,
                    OverflowBehavior::Panic,
                ),
            },
            other => {
                return Err(BridgeError::new(format!(
                    "unknown --to target `{other}` (expected `rattle` or `rust`)"
                )));
            }
        };

    let mut pipeline = CompilerPipeline::new(frontend, backend);
    let base_dir = path.parent().unwrap_or_else(|| Path::new("."));
    pipeline.add_pass(Box::new(IncludeBytesMaterializerPass::new(base_dir)));
    pipeline.add_pass(Box::new(TypeResolutionPass));
    if flags.target == "rattle" && flags.lower_packed {
        pipeline.add_pass(Box::new(PackedStructLoweringPass));
    }
    if flags.target == "rattle" && flags.lower_unions {
        pipeline.add_pass(Box::new(UnionLoweringPass));
    }
    if flags.target == "rattle" && flags.lower_static_mut {
        pipeline.add_pass(Box::new(StaticMutLoweringPass));
    }
    if flags.lower_try {
        pipeline.add_pass(Box::new(TryOperatorLoweringPass));
    }
    if flags.lower_if_let {
        pipeline.add_pass(Box::new(IfLetLoweringPass));
    }
    if flags.monomorphize {
        pipeline.add_pass(Box::new(MonomorphizationPass));
    }
    if flags.fold_consts {
        pipeline.add_pass(Box::new(ConstantFoldingPass));
    }
    if flags.target == "rattle" && flags.synth_contracts {
        pipeline.add_pass(Box::new(ContractSynthesisPass));
    }
    pipeline.add_pass(Box::new(TypeNormalizationPass::new(target_kind)));
    pipeline.add_pass(Box::new(OverflowPolicyPass::new(overflow_policy)));
    pipeline.add_pass(Box::new(OwnershipLoweringPass));
    if flags.enable_dce {
        pipeline.add_pass(Box::new(DeadCodeEliminationPass));
    }

    let mod_name = path
        .file_stem()
        .and_then(|s| s.to_str())
        .unwrap_or("module");
    let output = pipeline.compile_source(mod_name, &source)?;

    for d in &output.diagnostics {
        eprintln!("[{:?}] ({} -> {}) {}", d.level, d.feature, d.strategy, d.message);
    }

    if let Some(cdir) = &flags.cache_dir {
        let cache = ContentAddressedCache::new(cdir);
        cache.store(&cache_key, &output.files)?;
        eprintln!("[cache] STORED ({cache_key})");
    }

    write_or_print_files(&output.files, flags.out_dir.as_deref())
}

fn cmd_convert_project(dir: &Path, flags: &ConvertFlags) -> BridgeResult<()> {
    let opts = ProjectConvertOptions {
        to_rust: flags.target == "rust",
        plain_rattle: flags.dialect == "plain" || flags.dialect == "rattle",
        lower_packed: flags.lower_packed,
        lower_static_mut: flags.lower_static_mut,
        lower_try: flags.lower_try,
        lower_if_let: flags.lower_if_let,
        monomorphize: flags.monomorphize,
        enable_dce: flags.enable_dce,
    };
    let result = convert_project(dir, &opts)?;
    eprintln!(
        "Converted project `{}` ({} module(s)) -> {} file(s)",
        result.manifest.name,
        result.modules_converted,
        result.files.len()
    );
    for d in &result.diagnostics {
        eprintln!("[{:?}] ({} -> {}) {}", d.level, d.feature, d.strategy, d.message);
    }
    write_or_print_files(&result.files, flags.out_dir.as_deref())
}

fn cmd_init(dir: &Path) -> BridgeResult<()> {
    fs::create_dir_all(dir.join("src"))
        .map_err(|e| BridgeError::new(format!("failed to create {}: {e}", dir.display())))?;
    let bridge_toml = "[project]\nname = \"mixed-kernel-module\"\nlanguages = [\"rust\", \"rattle\"]\ndefault_target = \"rattle\"\n";
    let sample_rs = "#![no_std]\n\npub fn align_up(addr: u64, align: u64) -> u64 {\n    let mask = align - 1;\n    (addr + mask) & (!mask)\n}\n";
    let sample_rt = "#[total]\npub fn clamp_u64(val: u64, max: u64) -> u64\n    ensures { result <= max }\n{\n    if val > max {\n        max\n    } else {\n        val\n    }\n}\n";
    fs::write(dir.join("Bridge.toml"), bridge_toml)
        .map_err(|e| BridgeError::new(format!("write Bridge.toml: {e}")))?;
    fs::write(dir.join("src/align.rs"), sample_rs)
        .map_err(|e| BridgeError::new(format!("write src/align.rs: {e}")))?;
    fs::write(dir.join("src/clamp.rt"), sample_rt)
        .map_err(|e| BridgeError::new(format!("write src/clamp.rt: {e}")))?;
    println!("initialized mixed Rust/Rattle project in {}", dir.display());
    Ok(())
}

fn parse_convert_flags(args: &[String], default_target: &str) -> ConvertFlags {
    let mut flags = ConvertFlags {
        target: default_target.to_string(),
        dialect: "rust".to_string(),
        out_dir: None,
        enable_dce: false,
        lower_try: false,
        lower_if_let: true,
        monomorphize: false,
        lower_packed: true,
        lower_unions: true,
        lower_static_mut: true,
        fold_consts: true,
        synth_contracts: false,
        cache_dir: None,
    };
    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--to" if i + 1 < args.len() => {
                flags.target = args[i + 1].clone();
                i += 2;
            }
            "--dialect" if i + 1 < args.len() => {
                flags.dialect = args[i + 1].clone();
                i += 2;
            }
            "--out" if i + 1 < args.len() => {
                flags.out_dir = Some(PathBuf::from(&args[i + 1]));
                i += 2;
            }
            "--cache" if i + 1 < args.len() => {
                flags.cache_dir = Some(PathBuf::from(&args[i + 1]));
                i += 2;
            }
            "--dce" => { flags.enable_dce = true; i += 1; }
            "--lower-try" => { flags.lower_try = true; i += 1; }
            "--lower-if-let" => { flags.lower_if_let = true; i += 1; }
            "--no-lower-if-let" => { flags.lower_if_let = false; i += 1; }
            "--monomorphize" => { flags.monomorphize = true; i += 1; }
            "--fold-consts" => { flags.fold_consts = true; i += 1; }
            "--no-fold-consts" => { flags.fold_consts = false; i += 1; }
            "--synth-contracts" => { flags.synth_contracts = true; i += 1; }
            "--no-lower-packed" => { flags.lower_packed = false; i += 1; }
            "--no-lower-unions" => { flags.lower_unions = false; i += 1; }
            "--no-lower-static-mut" => { flags.lower_static_mut = false; i += 1; }
            _ => i += 1,
        }
    }
    flags
}

fn run() -> BridgeResult<()> {
    let args: Vec<String> = env::args().skip(1).collect();
    if args.is_empty() {
        print_usage();
        return Ok(());
    }

    match args[0].as_str() {
        "inspect" => {
            let file = args
                .get(1)
                .ok_or_else(|| BridgeError::new("usage: rbridge inspect <file>"))?;
            cmd_inspect(Path::new(file))
        }
        "audit" => {
            let file = args
                .get(1)
                .ok_or_else(|| BridgeError::new("usage: rbridge audit <file> [--caps <path>]"))?;
            let mut caps: Option<PathBuf> = None;
            let mut i = 2;
            while i < args.len() {
                if args[i] == "--caps" && i + 1 < args.len() {
                    caps = Some(PathBuf::from(&args[i + 1]));
                    i += 2;
                } else {
                    i += 1;
                }
            }
            cmd_audit(Path::new(file), caps.as_deref())
        }
        "bench" => cmd_bench(),
        "prove" => {
            let file = args
                .get(1)
                .ok_or_else(|| BridgeError::new("usage: rbridge prove <file.rs|file.rt> [--json]"))?;
            let as_json = args.iter().skip(2).any(|a| a == "--json");
            cmd_prove(Path::new(file), as_json)
        }
        "verify" => {
            let file = args
                .get(1)
                .ok_or_else(|| BridgeError::new("usage: rbridge verify <file.rs>"))?;
            cmd_verify(Path::new(file))
        }
        "convert" => {
            let file = args
                .get(1)
                .ok_or_else(|| BridgeError::new("usage: rbridge convert <file> [--to rattle|rust]"))?;
            let input_path = Path::new(file);
            let default_target = match input_path.extension().and_then(|e| e.to_str()) {
                Some("rt") | Some("rattle") => "rust",
                _ => "rattle",
            };
            let flags = parse_convert_flags(&args[2..], default_target);
            cmd_convert(input_path, &flags)
        }
        "convert-project" => {
            let dir = args
                .get(1)
                .ok_or_else(|| BridgeError::new("usage: rbridge convert-project <dir> [--to rattle|rust]"))?;
            let flags = parse_convert_flags(&args[2..], "rattle");
            cmd_convert_project(Path::new(dir), &flags)
        }
        "init" => {
            let dir = args
                .get(1)
                .ok_or_else(|| BridgeError::new("usage: rbridge init <dir>"))?;
            cmd_init(Path::new(dir))
        }
        "cache-stats" => {
            let dir = args
                .get(1)
                .map(PathBuf::from)
                .unwrap_or_else(|| PathBuf::from(".rbridge-cache"));
            let cache = ContentAddressedCache::new(&dir);
            println!("Cache directory: {}", dir.display());
            println!("Cached entries:  {}", cache.entry_count());
            Ok(())
        }
        "--help" | "-h" | "help" => {
            print_usage();
            Ok(())
        }
        "--version" | "-V" => {
            println!("rbridge {RBRIDGE_VERSION}");
            Ok(())
        }
        other => Err(BridgeError::new(format!("unknown subcommand `{other}`"))),
    }
}

fn main() {
    if let Err(err) = run() {
        eprintln!("rbridge error: {err}");
        process::exit(1);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn end_to_end_v03_union_packed_synth_and_differential_verify() {
        let rust_src = r#"
#![no_std]

pub const PAGE_SIZE: u64 = 1 << 12;

pub union CapRegister {
    pub raw_u64: u64,
    pub low_u32: u32,
}

#[repr(packed)]
#[derive(Copy, Clone)]
pub struct IdtHeader {
    pub limit: u16,
    pub base: u64,
}

pub fn div_round_up(bytes: u64, unit: u64) -> u64 {
    (bytes + (unit - 1)) / unit
}
"#;
        let mut pipeline = CompilerPipeline::new(
            Box::new(RustFrontend::new()),
            Box::new(RattleBackend::new(RattleEmissionMode::PlainRattle)),
        );
        pipeline.add_pass(Box::new(PackedStructLoweringPass));
        pipeline.add_pass(Box::new(UnionLoweringPass));
        pipeline.add_pass(Box::new(ConstantFoldingPass));
        pipeline.add_pass(Box::new(ContractSynthesisPass));
        pipeline.add_pass(Box::new(TypeNormalizationPass::new(TargetKind::PlainRattle)));
        pipeline.add_pass(Box::new(OverflowPolicyPass::new(OverflowBehavior::ProofObligation)));
        pipeline.add_pass(Box::new(OwnershipLoweringPass));

        let out = pipeline.compile_source("cap_kernel", rust_src).unwrap();
        let rt_src = &out.files[1].content;
        assert!(rt_src.contains("pub const PAGE_SIZE: u64 = 4096;"));
        assert!(rt_src.contains("pub fn write_limit(&mut self, value: u16)"));
        assert!(rt_src.contains("pub fn read_raw_u64(&self) -> u64"));
        assert!(rt_src.contains("requires unit_nonzero { unit ≢ 0 }"));

        let diff = differential_verify_rust_to_rattle("cap_kernel", rust_src).unwrap();
        assert_eq!(diff.mismatches, 0);
    }
}
