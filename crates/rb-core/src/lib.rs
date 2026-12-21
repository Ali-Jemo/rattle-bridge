//! Core traits, capability profiles, diagnostics, and extensible compiler pipeline
//! for RattleBridge (`rbridge`).

use rb_ir::Module;
use std::collections::BTreeMap;
use std::fmt;
use std::path::Path;

// ============================================================================
// Errors & Diagnostics
// ============================================================================

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum DiagnosticLevel {
    Info,
    Warning,
    Error,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum TranslationStrategy {
    Native,
    SemanticLowering,
    Polyfill,
    AotExpand,
    Unsupported,
}

impl fmt::Display for TranslationStrategy {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            TranslationStrategy::Native => write!(f, "native"),
            TranslationStrategy::SemanticLowering => write!(f, "lowering"),
            TranslationStrategy::Polyfill => write!(f, "polyfill"),
            TranslationStrategy::AotExpand => write!(f, "aot_expand"),
            TranslationStrategy::Unsupported => write!(f, "unsupported"),
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Diagnostic {
    pub level: DiagnosticLevel,
    pub feature: String,
    pub strategy: TranslationStrategy,
    pub message: String,
}

#[derive(Debug, Clone)]
pub struct BridgeError {
    pub message: String,
}

impl BridgeError {
    pub fn new(msg: impl Into<String>) -> Self {
        Self { message: msg.into() }
    }
}

impl fmt::Display for BridgeError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}", self.message)
    }
}

impl std::error::Error for BridgeError {}

pub type BridgeResult<T> = Result<T, BridgeError>;

// ============================================================================
// Target Capabilities (parsed from targets/rattle/capabilities.toml)
// ============================================================================

#[derive(Debug, Clone)]
pub struct TargetCapabilities {
    pub language_name: String,
    pub target_platform: String,
    pub features: BTreeMap<String, TranslationStrategy>,
}

impl TargetCapabilities {
    /// Default verified capabilities for Anthropic's Rattle (`anthropics/rattle`).
    pub fn default_rattle() -> Self {
        let mut features = BTreeMap::new();
        for native in [
            "generics",
            "traits",
            "enums",
            "closures",
            "references",
            "pattern_matching",
            "async_await",
            "simd",
            "rust_dialect",
            "contracts_requires_ensures",
            "ghost_fields",
            "inline_asm_fn",
        ] {
            features.insert(native.to_string(), TranslationStrategy::Native);
        }
        for lowering in [
            "static_mut",
            "union_types",
            "repr_packed",
            "repr_c_enum",
            "core_arch",
            "include_bytes",
        ] {
            features.insert(lowering.to_string(), TranslationStrategy::SemanticLowering);
        }
        for aot in ["proc_macros", "build_scripts"] {
            features.insert(aot.to_string(), TranslationStrategy::AotExpand);
        }
        for unsup in ["asm_macro", "custom_dst_unsized"] {
            features.insert(unsup.to_string(), TranslationStrategy::Unsupported);
        }
        Self {
            language_name: "rattle".to_string(),
            target_platform: "x86_64-linux".to_string(),
            features,
        }
    }

    /// Minimal zero-dependency TOML parser for `[language]`, `[platform]`, and `[features]`.
    pub fn from_toml_str(input: &str) -> Self {
        let mut caps = Self::default_rattle();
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
                    "language" if key == "name" => caps.language_name = val,
                    "platform" if key == "target" => caps.target_platform = val,
                    "features" => {
                        let strat = match val.as_str() {
                            "native" => TranslationStrategy::Native,
                            "lowering" => TranslationStrategy::SemanticLowering,
                            "polyfill" => TranslationStrategy::Polyfill,
                            "aot_expand" => TranslationStrategy::AotExpand,
                            _ => TranslationStrategy::Unsupported,
                        };
                        caps.features.insert(key, strat);
                    }
                    _ => {}
                }
            }
        }
        caps
    }

    pub fn strategy_for(&self, feature: &str) -> TranslationStrategy {
        self.features
            .get(feature)
            .copied()
            .unwrap_or(TranslationStrategy::Unsupported)
    }
}

// ============================================================================
// Compatibility Audit Report
// ============================================================================

#[derive(Debug, Clone, Default)]
pub struct CompatibilityReport {
    pub crate_name: String,
    pub total_functions: usize,
    pub total_structs: usize,
    pub total_enums: usize,
    pub native_count: usize,
    pub lowering_count: usize,
    pub aot_expand_count: usize,
    pub unsupported_count: usize,
    pub diagnostics: Vec<Diagnostic>,
}

impl CompatibilityReport {
    pub fn status(&self) -> &'static str {
        if self.unsupported_count == 0 && self.lowering_count == 0 && self.aot_expand_count == 0 {
            "FULL_NATIVE"
        } else if self.unsupported_count == 0 {
            "COMPATIBLE_WITH_LOWERING"
        } else {
            "PARTIAL"
        }
    }

    pub fn format_summary(&self) -> String {
        let mut out = String::new();
        out.push_str(&format!("Crate: {}\n", self.crate_name));
        out.push_str("─────────────────────────────\n");
        out.push_str(&format!("Functions:           {}\n", self.total_functions));
        out.push_str(&format!("Structs / Enums:     {} / {}\n", self.total_structs, self.total_enums));
        out.push_str(&format!("Native items:        {}\n", self.native_count));
        out.push_str(&format!("Semantic lowering:   {}\n", self.lowering_count));
        out.push_str(&format!("AOT macro expand:    {}\n", self.aot_expand_count));
        out.push_str(&format!("Unsupported:         {}\n", self.unsupported_count));
        out.push_str(&format!("Status:              {}\n", self.status()));
        if !self.diagnostics.is_empty() {
            out.push_str("\nDiagnostics:\n");
            for d in &self.diagnostics {
                out.push_str(&format!(
                    "  [{:?}] ({} -> {}) {}\n",
                    d.level, d.feature, d.strategy, d.message
                ));
            }
        }
        out
    }
}

// ============================================================================
// Core Compiler Pipeline Traits
// ============================================================================

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct GeneratedFile {
    pub path: String,
    pub content: String,
}

pub trait Frontend {
    fn name(&self) -> &str;
    fn analyze_source(&self, module_name: &str, source: &str) -> BridgeResult<Module>;
    fn analyze_file(&self, path: &Path) -> BridgeResult<Module> {
        let source = std::fs::read_to_string(path)
            .map_err(|e| BridgeError::new(format!("failed to read {}: {e}", path.display())))?;
        let mod_name = path
            .file_stem()
            .and_then(|s| s.to_str())
            .unwrap_or("module");
        self.analyze_source(mod_name, &source)
    }
}

pub trait CompilerPass {
    fn name(&self) -> &str;
    fn run(&self, module: &mut Module) -> BridgeResult<Vec<Diagnostic>>;
}

pub trait Backend {
    fn name(&self) -> &str;
    fn validate(&self, module: &Module) -> BridgeResult<()>;
    fn generate(&self, module: &Module) -> BridgeResult<Vec<GeneratedFile>>;
}

pub struct CompileOutput {
    pub module: Module,
    pub diagnostics: Vec<Diagnostic>,
    pub files: Vec<GeneratedFile>,
}

pub struct CompilerPipeline {
    frontend: Box<dyn Frontend>,
    backend: Box<dyn Backend>,
    passes: Vec<Box<dyn CompilerPass>>,
}

impl CompilerPipeline {
    pub fn new(frontend: Box<dyn Frontend>, backend: Box<dyn Backend>) -> Self {
        Self {
            frontend,
            backend,
            passes: Vec::new(),
        }
    }

    pub fn add_pass(&mut self, pass: Box<dyn CompilerPass>) {
        self.passes.push(pass);
    }

    pub fn compile_source(&self, module_name: &str, source: &str) -> BridgeResult<CompileOutput> {
        let mut module = self.frontend.analyze_source(module_name, source)?;
        let mut diagnostics = Vec::new();
        for pass in &self.passes {
            let mut pass_diags = pass.run(&mut module)?;
            diagnostics.append(&mut pass_diags);
        }
        rb_ir::validate_module(&module)
            .map_err(|errs| BridgeError::new(format!("RBIR validation failed: {}", errs.join("; "))))?;
        self.backend.validate(&module)?;
        let files = self.backend.generate(&module)?;
        Ok(CompileOutput {
            module,
            diagnostics,
            files,
        })
    }

    pub fn compile_file(&self, path: &Path) -> BridgeResult<CompileOutput> {
        let source = std::fs::read_to_string(path)
            .map_err(|e| BridgeError::new(format!("failed to read {}: {e}", path.display())))?;
        let mod_name = path
            .file_stem()
            .and_then(|s| s.to_str())
            .unwrap_or("module");
        self.compile_source(mod_name, &source)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn parses_capabilities_toml() {
        let toml = r#"
[language]
name = "rattle"

[platform]
target = "x86_64-linux"

[features]
generics = "native"
repr_packed = "lowering"
asm_macro = "unsupported"
"#;
        let caps = TargetCapabilities::from_toml_str(toml);
        assert_eq!(caps.language_name, "rattle");
        assert_eq!(caps.strategy_for("generics"), TranslationStrategy::Native);
        assert_eq!(caps.strategy_for("repr_packed"), TranslationStrategy::SemanticLowering);
        assert_eq!(caps.strategy_for("asm_macro"), TranslationStrategy::Unsupported);
    }
}
