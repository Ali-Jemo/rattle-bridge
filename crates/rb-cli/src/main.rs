//! `rbridge` — RattleBridge v0.2.0 Command-Line Interface
//!
//! Commands:
//! - `rbridge convert         <file.rs|file.rt> [--to rattle|rust] [--dialect rust|rattle] [--out <dir>] [--dce] [--lower-try] [--lower-packed] [--lower-static-mut] [--cache <dir>]`
//! - `rbridge convert-project <project_dir>     [--to rattle|rust] [--dialect rust|rattle] [--out <dir>] [--dce] [--lower-try]`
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
    audit_module, ContentAddressedCache, DeadCodeEliminationPass, IncludeBytesMaterializerPass,
    OverflowPolicyPass, OwnershipLoweringPass, PackedStructLoweringPass, StaticMutLoweringPass,
    TargetKind, TryOperatorLoweringPass, TypeNormalizationPass,
};
use rb_rattle_frontend::RattleFrontend;
use rb_rust_frontend::RustFrontend;
use std::env;
use std::fs;
use std::path::{Path, PathBuf};
use std::process;

const RBRIDGE_VERSION: &str = "0.2.0";

fn print_usage() {
    eprintln!(
        "RattleBridge (rbridge) v{RBRIDGE_VERSION} — Unified Bidirectional Rust <-> Rattle Compiler Infrastructure\n\n\
         USAGE:\n\
         \x20 rbridge convert         <file.rs|file.rt> [--to rattle|rust] [--dialect rust|rattle] [--out <dir>] [--dce] [--lower-try] [--lower-packed] [--lower-static-mut] [--cache <dir>]\n\
         \x20 rbridge convert-project <cargo_dir>       [--to rattle|rust] [--dialect rust|rattle] [--out <dir>] [--dce] [--lower-try]\n\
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

struct ConvertFlags {
    target: String,
    dialect: String,
    out_dir: Option<PathBuf>,
    enable_dce: bool,
    lower_try: bool,
    lower_packed: bool,
    lower_static_mut: bool,
    cache_dir: Option<PathBuf>,
}

fn cmd_convert(path: &Path, flags: &ConvertFlags) -> BridgeResult<()> {
    let source = fs::read_to_string(path)
        .map_err(|e| BridgeError::new(format!("failed to read {}: {e}", path.display())))?;

    // Check content-addressed cache if enabled
    let cache_key = ContentAddressedCache::fingerprint(&[
        &source,
        &flags.target,
        &flags.dialect,
        if flags.enable_dce { "dce=1" } else { "dce=0" },
        if flags.lower_try { "try=1" } else { "try=0" },
        if flags.lower_packed { "pack=1" } else { "pack=0" },
        if flags.lower_static_mut { "smut=1" } else { "smut=0" },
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
    if flags.target == "rattle" && flags.lower_packed {
        pipeline.add_pass(Box::new(PackedStructLoweringPass));
    }
    if flags.target == "rattle" && flags.lower_static_mut {
        pipeline.add_pass(Box::new(StaticMutLoweringPass));
    }
    if flags.lower_try {
        pipeline.add_pass(Box::new(TryOperatorLoweringPass));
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
        lower_packed: true,
        lower_static_mut: true,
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
            "--dce" => {
                flags.enable_dce = true;
                i += 1;
            }
            "--lower-try" => {
                flags.lower_try = true;
                i += 1;
            }
            "--no-lower-packed" => {
                flags.lower_packed = false;
                i += 1;
            }
            "--no-lower-static-mut" => {
                flags.lower_static_mut = false;
                i += 1;
            }
            "--lower-packed" => {
                flags.lower_packed = true;
                i += 1;
            }
            "--lower-static-mut" => {
                flags.lower_static_mut = true;
                i += 1;
            }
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
    fn end_to_end_rust_to_rattle_with_packed_match_impl_and_try_lowering() {
        let rust_src = r#"
#![no_std]

#[repr(packed)]
#[derive(Copy, Clone)]
pub struct IdtHeader {
    pub limit: u16,
    pub base: u64,
}

#[repr(C)]
pub enum FrameState {
    Free = 0,
    Used = 1,
}

pub struct FramePool {
    pub free_count: u64,
}

impl FramePool {
    pub fn allocate_one(&mut self, check: Result<u64, u32>) -> Result<u64, u32> {
        let idx = check?;
        match self.free_count {
            0 => Err(1),
            n => {
                self.free_count = n - 1;
                Ok(idx)
            }
        }
    }
}
"#;
        let mut pipeline = CompilerPipeline::new(
            Box::new(RustFrontend::new()),
            Box::new(RattleBackend::new(RattleEmissionMode::PlainRattle)),
        );
        pipeline.add_pass(Box::new(PackedStructLoweringPass));
        pipeline.add_pass(Box::new(TryOperatorLoweringPass));
        pipeline.add_pass(Box::new(TypeNormalizationPass::new(TargetKind::PlainRattle)));
        pipeline.add_pass(Box::new(OverflowPolicyPass::new(OverflowBehavior::ProofObligation)));
        pipeline.add_pass(Box::new(OwnershipLoweringPass));

        let out = pipeline.compile_source("idt_pool", rust_src).unwrap();
        assert_eq!(out.files.len(), 4);
        let rt_src = &out.files[1].content;
        assert!(rt_src.contains("raw: [u8; 10]"));
        assert!(rt_src.contains("pub fn read_limit(&self) -> u16"));
        assert!(rt_src.contains("pub fn read_base(&self) -> u64"));
        assert!(rt_src.contains("#[repr(u32)]"));
        assert!(rt_src.contains("match check"));
    }

    #[test]
    fn end_to_end_rattle_to_no_std_rust_erasing_model_and_ghosts() {
        let rattle_src = r#"
#[derive(Drop)]
pub struct RingCursor {
    pub head: usize,
    pub cap: usize,
    ghost bounded: { head < cap },
}

impl Model for RingCursor {
    ghost Value = { ℕ };
    ghost RingCursor = { λ h c. h };
}

impl RingCursor {
    #[total]
    pub fn next(&self) -> usize
        requires { self.now.head < self.now.cap }
        ensures { result < self.now.cap }
    {
        prove! { self.cap > 0 };
        let candidate = self.head + 1;
        if candidate == self.cap {
            0
        } else {
            candidate
        }
    }
}
"#;
        let mut pipeline = CompilerPipeline::new(
            Box::new(RattleFrontend::new()),
            Box::new(RustBackend::new(true)),
        );
        pipeline.add_pass(Box::new(TypeNormalizationPass::new(TargetKind::PureRustNoStd)));
        pipeline.add_pass(Box::new(OwnershipLoweringPass));

        let out = pipeline.compile_source("ring_cursor", rattle_src).unwrap();
        assert_eq!(out.files.len(), 2);
        let rs_src = &out.files[1].content;
        assert!(rs_src.contains("#![no_std]"));
        assert!(!rs_src.contains("ghost bounded"));
        assert!(!rs_src.contains("#[derive(Drop)]"));
        assert!(rs_src.contains("[rattle-erased impl Model for RingCursor]"));
        assert!(rs_src.contains("pub fn next(&self) -> usize"));
    }
}
