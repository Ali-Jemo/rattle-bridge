//! Multi-File Cargo Project & Mixed-Language Workspace Converter (`rb-cargo`) v1.3.0
//!
//! - Parses `Cargo.toml` manifests (zero external crates)
//! - Recursively resolves module trees (`src/lib.rs` / `src/main.rs` + `mod foo;` -> `src/foo.rs` or `src/foo/mod.rs`)
//! - Converts entire multi-file Cargo projects into multi-file Bazel/Rattle workspaces (or vice versa)
//! - Provides optional host-side AOT macro expansion hook (`rustc -Zunpretty=expanded` / `cargo metadata`)

use rb_backend_rattle::{RattleBackend, RattleEmissionMode};
use rb_backend_rust::RustBackend;
use rb_core::{
    BridgeError, BridgeResult, CompilerPass, Diagnostic, Frontend, GeneratedFile,
};
use rb_ir::OverflowBehavior;
use rb_lowering::{
    ConstantFoldingPass, DeadCodeEliminationPass, IfLetLoweringPass, IncludeBytesMaterializerPass,
    MonomorphizationPass, OverflowPolicyPass, OwnershipLoweringPass, PackedStructLoweringPass,
    StaticMutLoweringPass, TargetKind, TryOperatorLoweringPass, TypeNormalizationPass, TypeResolutionPass,
    UnionLoweringPass,
};
use rb_rattle_frontend::RattleFrontend;
use rb_rust_frontend::RustFrontend;
use std::collections::BTreeMap;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

// ============================================================================
// Minimal Zero-Dependency Cargo.toml Parser
// ============================================================================

#[derive(Debug, Clone, Default)]
pub struct CargoManifest {
    pub name: String,
    pub version: String,
    pub edition: String,
    pub dependencies: BTreeMap<String, String>,
    pub features: Vec<String>,
}

impl CargoManifest {
    pub fn parse_str(input: &str) -> Self {
        let mut m = Self {
            name: "unnamed".to_string(),
            version: "0.1.0".to_string(),
            edition: "2021".to_string(),
            ..Default::default()
        };
        let mut section = String::new();
        for raw_line in input.lines() {
            let line = raw_line.split('#').next().unwrap_or("").trim();
            if line.is_empty() {
                continue;
            }
            if line.starts_with('[') && line.ends_with(']') {
                section = line[1..line.len() - 1].trim().to_string();
                continue;
            }
            if let Some((k, v)) = line.split_once('=') {
                let key = k.trim().to_string();
                let val = v.trim().trim_matches('"').to_string();
                match section.as_str() {
                    "package" => match key.as_str() {
                        "name" => m.name = val,
                        "version" => m.version = val,
                        "edition" => m.edition = val,
                        _ => {}
                    },
                    "dependencies" => {
                        m.dependencies.insert(key, val);
                    }
                    "features" => {
                        m.features.push(key);
                    }
                    _ => {}
                }
            }
        }
        m
    }

    pub fn from_dir(project_dir: &Path) -> BridgeResult<Self> {
        let toml_path = project_dir.join("Cargo.toml");
        if toml_path.exists() {
            let raw = fs::read_to_string(&toml_path)
                .map_err(|e| BridgeError::new(format!("read {}: {e}", toml_path.display())))?;
            Ok(Self::parse_str(&raw))
        } else {
            let fallback = project_dir
                .file_name()
                .and_then(|s| s.to_str())
                .unwrap_or("rattle_crate")
                .to_string();
            Ok(Self {
                name: fallback,
                version: "0.1.0".to_string(),
                edition: "2021".to_string(),
                ..Default::default()
            })
        }
    }
}

// ============================================================================
// Multi-File Project Conversion Options & Engine
// ============================================================================

#[derive(Debug, Clone)]
pub struct ProjectConvertOptions {
    pub to_rust: bool,
    pub plain_rattle: bool,
    pub lower_packed: bool,
    pub lower_static_mut: bool,
    pub lower_try: bool,
    pub lower_if_let: bool,
    pub monomorphize: bool,
    pub enable_dce: bool,
}

impl Default for ProjectConvertOptions {
    fn default() -> Self {
        Self {
            to_rust: false,
            plain_rattle: false,
            lower_packed: true,
            lower_static_mut: true,
            lower_try: false,
            lower_if_let: true,
            monomorphize: false,
            enable_dce: false,
        }
    }
}

pub struct ProjectConvertResult {
    pub manifest: CargoManifest,
    pub modules_converted: usize,
    pub diagnostics: Vec<Diagnostic>,
    pub files: Vec<GeneratedFile>,
}

fn find_submodule_file(src_dir: &Path, sub: &str) -> Option<PathBuf> {
    for candidate in [
        src_dir.join(format!("{sub}.rs")),
        src_dir.join(format!("{sub}.rt")),
        src_dir.join(sub).join("mod.rs"),
        src_dir.join(sub).join("mod.rt"),
    ] {
        if candidate.exists() {
            return Some(candidate);
        }
    }
    None
}

fn analyze_any_file(path: &Path, mod_name: &str) -> BridgeResult<rb_ir::Module> {
    let raw = fs::read_to_string(path)
        .map_err(|e| BridgeError::new(format!("read {}: {e}", path.display())))?;
    match path.extension().and_then(|e| e.to_str()) {
        Some("rt") | Some("rattle") => RattleFrontend::new().analyze_source(mod_name, &raw),
        _ => RustFrontend::new().analyze_source(mod_name, &raw),
    }
}

pub fn convert_project(
    project_dir: &Path,
    opts: &ProjectConvertOptions,
) -> BridgeResult<ProjectConvertResult> {
    let manifest = CargoManifest::from_dir(project_dir)?;
    let src_dir = project_dir.join("src");
    let root_path = [
        src_dir.join("lib.rs"),
        src_dir.join("main.rs"),
        src_dir.join("lib.rt"),
        src_dir.join("main.rt"),
    ]
    .into_iter()
    .find(|p| p.exists())
    .ok_or_else(|| {
        BridgeError::new(format!(
            "no src/lib.rs, src/main.rs, src/lib.rt, or src/main.rt found in {}",
            project_dir.display()
        ))
    })?;
    let root_source = fs::read_to_string(&root_path)
        .map_err(|e| BridgeError::new(format!("read {}: {e}", root_path.display())))?;
    if root_source.trim().is_empty() {
        return Err(BridgeError::new(format!(
            "input file is empty: {}",
            root_path.display()
        )));
    }

    let is_binary = root_path
        .file_stem()
        .and_then(|s| s.to_str())
        .map(|s| s == "main")
        .unwrap_or(false);

    // Queue of (relative_output_stem, source_path)
    let mut queue: Vec<(String, PathBuf)> = vec![(
        if is_binary { "main".to_string() } else { "lib".to_string() },
        root_path,
    )];
    let mut visited = std::collections::HashSet::new();
    let mut all_diagnostics = Vec::new();
    let mut generated_files = Vec::new();
    let mut modules_converted = 0usize;
    let mut root_no_std = false;

    let target_kind = if opts.to_rust {
        TargetKind::PureRustNoStd
    } else if opts.plain_rattle {
        TargetKind::PlainRattle
    } else {
        TargetKind::RustDialectRattle
    };

    let overflow_policy = if !opts.to_rust && opts.plain_rattle {
        OverflowBehavior::ProofObligation
    } else {
        OverflowBehavior::Panic
    };

    let rattle_mode = if opts.plain_rattle {
        RattleEmissionMode::PlainRattle
    } else {
        RattleEmissionMode::RustDialect
    };
    let rattle_backend = RattleBackend::new(rattle_mode);
    let rust_backend = RustBackend::new(true);

    // Phase 1: Discover all modules in the crate tree
    let mut discovered: Vec<(String, PathBuf, rb_ir::Module)> = Vec::new();
    while let Some((stem, path)) = queue.pop() {
        if !visited.insert(path.clone()) {
            continue;
        }
        let module = analyze_any_file(&path, &manifest.name)?;
        if stem == "lib" || stem == "main" {
            root_no_std = module.no_std;
        }
        let parent_dir = path.parent().unwrap_or(&src_dir);
        for (_, sub_name) in &module.submodules {
            if let Some(sub_path) = find_submodule_file(parent_dir, sub_name) {
                let sub_stem = if stem == "lib" || stem == "main" {
                    sub_name.clone()
                } else {
                    format!("{stem}/{sub_name}")
                };
                queue.push((sub_stem, sub_path));
            }
        }
        discovered.push((stem, path, module));
    }

    // Phase 2: Parallel multi-core lowering, validation & codegen via std::thread::scope!
    let compile_one = |(stem, path, mut module): (String, PathBuf, rb_ir::Module)| -> BridgeResult<(Vec<Diagnostic>, GeneratedFile, rb_ir::Module)> {
        let parent_dir = path.parent().unwrap_or(&src_dir);
        let mut passes: Vec<Box<dyn CompilerPass>> = Vec::new();
        passes.push(Box::new(IncludeBytesMaterializerPass::new(parent_dir)));
        passes.push(Box::new(TypeResolutionPass));
        if !opts.to_rust && opts.lower_packed {
            passes.push(Box::new(PackedStructLoweringPass));
            passes.push(Box::new(UnionLoweringPass));
        }
        if !opts.to_rust && opts.lower_static_mut {
            passes.push(Box::new(StaticMutLoweringPass));
        }
        if opts.lower_try {
            passes.push(Box::new(TryOperatorLoweringPass));
        }
        if opts.lower_if_let {
            passes.push(Box::new(IfLetLoweringPass));
        }
        if opts.monomorphize {
            passes.push(Box::new(MonomorphizationPass));
        }
        passes.push(Box::new(ConstantFoldingPass));
        passes.push(Box::new(TypeNormalizationPass::new(target_kind)));
        passes.push(Box::new(OverflowPolicyPass::new(overflow_policy)));
        passes.push(Box::new(OwnershipLoweringPass));
        if opts.enable_dce {
            passes.push(Box::new(DeadCodeEliminationPass));
        }

        let mut local_diags = Vec::new();
        for pass in &passes {
            let mut diags = pass.run(&mut module)?;
            local_diags.append(&mut diags);
        }

        rb_ir::validate_module(&module)
            .map_err(|errs| BridgeError::new(format!("RBIR error in {}: {}", path.display(), errs.join("; "))))?;

        let rb_local = RattleBackend::new(rattle_mode);
        let rs_local = RustBackend::new(true);
        let (ext, code) = if opts.to_rust {
            ("rs", rs_local.emit_source(&module))
        } else {
            ("rt", rb_local.emit_source(&module))
        };

        Ok((
            local_diags,
            GeneratedFile {
                path: format!("src/{stem}.{ext}"),
                content: code,
            },
            module,
        ))
    };

    let compiled_results: Vec<BridgeResult<(Vec<Diagnostic>, GeneratedFile, rb_ir::Module)>> = if discovered.len() > 1 {
        std::thread::scope(|s| {
            let handles: Vec<_> = discovered
                .into_iter()
                .map(|item| s.spawn(|| compile_one(item)))
                .collect();
            handles
                .into_iter()
                .map(|h| h.join().unwrap_or_else(|_| Err(BridgeError::new("worker thread panicked"))))
                .collect()
        })
    } else {
        discovered.into_iter().map(compile_one).collect()
    };

    let mut lowered_modules = Vec::new();
    for res in compiled_results {
        let (mut diags, file, module) = res?;
        all_diagnostics.append(&mut diags);
        generated_files.push(file);
        lowered_modules.push(module);
        modules_converted += 1;
    }

    // Emit project build manifest (BUILD.bazel + AnTT proofs for Rattle, or Cargo.toml for Rust)
    let mut project_mod = rb_ir::Module {
        name: manifest.name.clone(),
        no_std: root_no_std,
        is_binary,
        ..Default::default()
    };
    for module in &lowered_modules {
        project_mod.functions.extend(module.functions.iter().cloned());
    }
    if opts.to_rust {
        generated_files.push(GeneratedFile {
            path: "Cargo.toml".to_string(),
            content: rust_backend.emit_cargo_toml(&project_mod),
        });
    } else {
        let mut bazel = rattle_backend.emit_build_bazel(&project_mod);
        if !manifest.features.is_empty() {
            bazel.push_str(&format!(
                "# Detected Cargo features: {}\n",
                manifest.features.join(", ")
            ));
        }
        generated_files.push(GeneratedFile {
            path: "BUILD.bazel".to_string(),
            content: bazel,
        });
        generated_files.push(GeneratedFile {
            path: "MODULE.bazel".to_string(),
            content: format!(
                "# Generated by RattleBridge (rbridge) v1.3.0\n\
                 module(name = \"{}\", version = \"{}\")\n",
                manifest.name.replace('-', "_"),
                manifest.version
            ),
        });
        if opts.plain_rattle {
            generated_files.push(GeneratedFile {
                path: "specs/Lib.antt".to_string(),
                content: rattle_backend.emit_specs_lib_antt(&project_mod),
            });
            generated_files.push(GeneratedFile {
                path: "proofs/Lib.antt".to_string(),
                content: rattle_backend.emit_proofs_lib_antt(&project_mod),
            });
            if let Some(inv) = rattle_backend.emit_invariants_antt(&project_mod) {
                generated_files.push(GeneratedFile {
                    path: "proofs/Invariants.antt".to_string(),
                    content: inv,
                });
            }
        }
    }

    Ok(ProjectConvertResult {
        manifest,
        modules_converted,
        diagnostics: all_diagnostics,
        files: generated_files,
    })
}

/// Optional host-side AOT macro expander using `rustc -Zunpretty=expanded` when nightly rustc is installed.
pub fn try_aot_expand_file(rs_path: &Path) -> BridgeResult<String> {
    let output = Command::new("rustc")
        .arg("+nightly")
        .arg("-Zunpretty=expanded")
        .arg(rs_path)
        .output()
        .map_err(|e| BridgeError::new(format!("failed to invoke nightly rustc for AOT expansion: {e}")))?;

    if !output.status.success() {
        let stderr = String::from_utf8_lossy(&output.stderr);
        return Err(BridgeError::new(format!("AOT macro expansion failed: {stderr}")));
    }
    String::from_utf8(output.stdout)
        .map_err(|e| BridgeError::new(format!("invalid UTF-8 from rustc expansion: {e}")))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn parses_cargo_toml_manifest() {
        let toml = r#"
[package]
name = "my-kernel-mm"
version = "0.2.0"
edition = "2021"

[features]
default = []
page_4k = []

[dependencies]
bitflags = "2.6"
"#;
        let m = CargoManifest::parse_str(toml);
        assert_eq!(m.name, "my-kernel-mm");
        assert_eq!(m.edition, "2021");
        assert_eq!(m.features.len(), 2);
        assert!(m.dependencies.contains_key("bitflags"));
    }

    #[test]
    fn emits_project_antt_proofs_and_module_manifest() {
        let dir = std::env::temp_dir().join(format!(
            "rb-project-test-{}-{}",
            std::process::id(),
            std::time::SystemTime::now()
                .duration_since(std::time::UNIX_EPOCH)
                .unwrap()
                .as_nanos()
        ));
        let src = dir.join("src");
        fs::create_dir_all(&src).unwrap();
        fs::write(
            dir.join("Cargo.toml"),
            "[package]\nname = \"proof-proj\"\nversion = \"0.3.0\"\nedition = \"2021\"\n",
        )
        .unwrap();
        fs::write(
            src.join("lib.rs"),
            "#![no_std]\n\npub fn add(a: u64, b: u64) -> u64 {\n    a + b\n}\n",
        )
        .unwrap();

        let opts = ProjectConvertOptions {
            plain_rattle: true,
            ..Default::default()
        };
        let result = convert_project(&dir, &opts).unwrap();
        let proof = result
            .files
            .iter()
            .find(|f| f.path == "proofs/Lib.antt")
            .expect("project proofs/Lib.antt missing");
        assert!(proof.content.contains("returns = λ known."));
        assert!(proof.content.contains("pub add"));
        let module_bazel = result
            .files
            .iter()
            .find(|f| f.path == "MODULE.bazel")
            .expect("project MODULE.bazel missing");
        assert!(module_bazel.content.contains("version = \"0.3.0\""));
    }
}
