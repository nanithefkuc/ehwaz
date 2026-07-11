//! LALR(1) parser construction.
//!
//! This module mirrors the role of [`crate::analyze`] but for LR-family
//! grammars. Given a canonicalized [`IrDocument`] whose
//! `parser_type.family == ParserFamily::Lalr`, it:
//!
//! 1. Flattens the EBNF `Expr` trees into a flat BNF production list
//!    ([`bnf`]).
//! 2. Computes LR(1) item sets via closure/goto ([`items`]).
//! 3. Merges LR(1) states sharing an LR(0) core into LALR(1) states
//!    ([`lalr`]).
//! 4. Builds action/goto tables and reports unresolved conflicts
//!    ([`table`]).
//! 5. Emits an [`LrTable`] attached to `IrDocument.lr`.
//!
//! See `.plans/10-lalr-parser-backend.md` for the design.
//!
//! The module is target-agnostic: it produces IR tables, not language-
//! specific code. The Rust/Kotlin backends consume `LrTable` directly.

pub mod bnf;
pub mod items;
pub mod lalr;
pub mod precedence;
pub mod table;

use crate::canonical::ir::{IrDocument, LrTable, ParserFamily};

/// A symbol in a flattened BNF production.
///
/// `Nonterminal` ids are full rule ids (`rule:Grammar.name`, including helper
/// nonterminals introduced by flattening like `rule:Grammar.x.__h0`).
/// `Terminal` ids are full terminal ids (`term:Grammar.NAME`). `Eof` is the
/// end-of-input marker used in the augmented start's lookahead set.
#[derive(Debug, Clone, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum LrSymbol {
    Nonterminal { id: String },
    Terminal { id: String },
    Eof,
}

impl LrSymbol {
    pub fn nonterminal(id: impl Into<String>) -> Self {
        LrSymbol::Nonterminal { id: id.into() }
    }

    pub fn terminal(id: impl Into<String>) -> Self {
        LrSymbol::Terminal { id: id.into() }
    }

    pub fn is_nonterminal(&self) -> bool {
        matches!(self, LrSymbol::Nonterminal { .. })
    }

    pub fn is_terminal(&self) -> bool {
        matches!(self, LrSymbol::Terminal { .. })
    }

    pub fn is_eof(&self) -> bool {
        matches!(self, LrSymbol::Eof)
    }
}

/// Construct LALR(1) tables for `ir`.
///
/// Returns the populated [`LrTable`] plus any diagnostics (conflicts that
/// could not be resolved by `%op` precedence). Callers (the analyzer) attach
/// the table to `ir.lr` and merge the diagnostics into `ir.analysis`.
///
/// This is a no-op (returns `None`) for non-LALR grammars; the analyzer
/// guards the call site, but the check here keeps the function self-contained
/// for unit testing.
pub fn build(ir: &IrDocument) -> Option<BuildResult> {
    if ir.grammar.parser_type.family != ParserFamily::Lalr {
        return None;
    }

    let grammar_name = ir.grammar.name.clone();
    let start_rule = ir.grammar.start_rule.clone()?;

    // 1. EBNF -> BNF.
    let bnf = bnf::flatten(ir, &start_rule);

    // 2. LR(1) item-set construction.
    let item_sets = items::build(&bnf);

    // 3. Merge to LALR(1).
    let merged = lalr::merge(item_sets);

    // 4. Build precedence table from %op groups (for conflict resolution).
    let prec_table = precedence::PrecedenceTable::from_ir(ir);

    // 5. Build action/goto tables; detect and resolve conflicts.
    let table = table::build(&bnf, &merged, &grammar_name, &prec_table);

    Some(BuildResult {
        table: table.table,
        conflicts: table.conflicts,
    })
}

/// Output of LALR construction: tables + unresolved conflict diagnostics.
pub struct BuildResult {
    pub table: LrTable,
    pub conflicts: Vec<crate::canonical::ir::Diagnostic>,
}
