//! Rattle Frontend for RattleBridge (`rb-rattle-frontend`) v0.2.0
//!
//! Parses Anthropic's Rattle (`.rt`) source files — including generics, traits with `ghost`
//! members, `impl Model for Type`, `#[total]`, `#[never_panics]`, `#[unconfined]`,
//! `requires { ... }`, `ensures { ... }`, `ghost` struct invariants, `prove! { ... };`,
//! `match`, and `for` loops — into unified RBIR (`rb_ir::Module`).

use rb_core::{BridgeResult, Frontend};
use rb_ir::Module;
use rb_rust_frontend::Parser;

#[derive(Debug, Default)]
pub struct RattleFrontend;

impl RattleFrontend {
    pub fn new() -> Self {
        Self
    }
}

impl Frontend for RattleFrontend {
    fn name(&self) -> &str {
        "rattle-rt-frontend"
    }

    fn analyze_source(&self, module_name: &str, source: &str) -> BridgeResult<Module> {
        let mut parser = Parser::new(source, true)?;
        parser.parse_module(module_name)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use rb_ir::OverflowBehavior;

    #[test]
    fn parses_rattle_contracts_ghost_fields_and_impl_model() {
        let src = r#"
#[derive(Drop)]
pub struct BoundedCounter {
    pub value: u64,
    pub max: u64,
    ghost within: { value <= max },
}

impl Model for BoundedCounter {
    ghost Value = { ℕ };
    ghost BoundedCounter = { λ v m. v };
}

impl BoundedCounter {
    #[total]
    pub fn get(&self) -> u64
        ensures { result <= self.now.max }
    {
        self.value
    }
}

#[total]
pub fn safe_add(a: u64, b: u64) -> u64
    requires { a + b < 1000 }
    ensures sum_ok { result ≡ a + b }
{
    prove! { a <= 1000 };
    a + b
}
"#;
        let frontend = RattleFrontend::new();
        let module = frontend.analyze_source("verified_math", src).unwrap();
        assert_eq!(module.structs.len(), 1);
        assert_eq!(module.structs[0].ghost_fields.len(), 1);
        assert_eq!(module.impls.len(), 2);
        assert_eq!(module.impls[0].trait_name.as_deref(), Some("Model"));
        assert_eq!(module.impls[0].ghost_defs.len(), 2);

        let f = &module.functions[0];
        assert!(f.contracts.is_total);
        assert_eq!(f.contracts.requires.len(), 1);
        assert_eq!(f.contracts.ensures.len(), 1);
        assert!(matches!(
            f.body.last(),
            Some(rb_ir::Stmt::TailExpr(rb_ir::Expr::Binary {
                overflow: OverflowBehavior::ProofObligation,
                ..
            }))
        ));
    }
}
