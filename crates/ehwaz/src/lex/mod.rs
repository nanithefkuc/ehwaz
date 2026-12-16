pub mod dfa;

use crate::diagnostic::Diagnostics;
use crate::hir::Hir;
use crate::plan::LexPlan;

/// Compile all terminals in `hir` into a unified anchored maximal-munch [`LexPlan`].
pub fn compile_lex_plan(hir: &Hir) -> Result<LexPlan, Diagnostics> {
    dfa::compile(hir)
}
