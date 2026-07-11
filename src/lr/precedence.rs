//! Yacc-style precedence resolution for LALR conflicts.
//!
//! Precedence data comes from `%op` groups (see plan 09): each operator
//! terminal has a binding power and associativity. Classic yacc rules:
//!
//! - A production's precedence is that of its **rightmost terminal** in the
//!   RHS. Productions with no terminal in their RHS have no precedence.
//! - On a shift/reduce conflict between a shift on terminal `t` and a reduce
//!   by production `p`:
//!   - If `p` has no precedence → unresolved (error).
//!   - If `t` has no precedence → unresolved (error).
//!   - If `prec(p) > prec(t)` → reduce.
//!   - If `prec(p) < prec(t)` → shift.
//!   - If equal: left-assoc → reduce, right-assoc → shift, nonassoc → error.
//! - Reduce/reduce conflicts are never resolved by precedence.
//!
//! Operator terminals are identified by **spelling**: `%op` maps token
//! spellings (e.g. `"+"`) to operator entries. The BNF grammar stores
//! terminals by id (`term:Grammar._lit_plus`); the canonical IR's
//! `TerminalDef` carries the spelling in `terminal.value` (for anonymous
//! literal terminals) or `terminal.name` (for named terminals).

use super::LrSymbol;
use super::bnf::{BnfGrammar, Production};
use crate::canonical::ir::{IrDocument, LrAction, TerminalDef};
use std::collections::BTreeMap;

/// A resolved precedence entry: binding power + associativity.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Precedence {
    pub binding_power: u32,
    pub associativity: Associativity,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Associativity {
    Left,
    Right,
    Nonassoc,
}

/// A precedence table built from `%op` groups. Maps terminal ids to their
/// precedence, and provides production-precedence lookup.
#[derive(Debug, Clone, Default)]
pub struct PrecedenceTable {
    /// Terminal id → precedence.
    terminal_prec: BTreeMap<String, Precedence>,
}

impl PrecedenceTable {
    /// Build a precedence table from the IR's `%op` groups and terminal
    /// definitions. Returns an empty table if there are no `%op` groups.
    pub fn from_ir(ir: &IrDocument) -> Self {
        let mut spelling_prec: BTreeMap<String, Precedence> = BTreeMap::new();
        for group in &ir.ast.op_groups {
            for (spelling, mapping) in &group.mappings {
                let bp = mapping.binding_power.unwrap_or(group.binding_power);
                let assoc_str = mapping
                    .associativity
                    .as_deref()
                    .unwrap_or(&group.associativity);
                let assoc = match assoc_str {
                    "left" => Associativity::Left,
                    "right" => Associativity::Right,
                    "none" => Associativity::Nonassoc,
                    _ => Associativity::Left,
                };
                spelling_prec.insert(
                    spelling.clone(),
                    Precedence {
                        binding_power: bp,
                        associativity: assoc,
                    },
                );
            }
        }

        // Resolve spellings to terminal ids.
        let mut terminal_prec: BTreeMap<String, Precedence> = BTreeMap::new();
        for terminal in &ir.lexicon.terminals {
            let spelling = terminal_spelling(terminal);
            if let Some(prec) = spelling_prec.get(&spelling) {
                terminal_prec.insert(terminal.id.clone(), *prec);
            }
        }

        PrecedenceTable { terminal_prec }
    }

    /// Look up the precedence of a terminal (by id).
    pub fn terminal(&self, terminal_id: &str) -> Option<Precedence> {
        self.terminal_prec.get(terminal_id).copied()
    }

    /// Look up the precedence of a terminal (by the LrSymbol).
    pub fn symbol(&self, symbol: &LrSymbol) -> Option<Precedence> {
        match symbol {
            LrSymbol::Terminal { id } => self.terminal(id),
            _ => None,
        }
    }

    /// Resolve the precedence of a production: the precedence of its rightmost
    /// terminal symbol. Returns `None` if the production has no terminal in
    /// its RHS (no precedence).
    pub fn production(&self, grammar: &BnfGrammar, prod_idx: usize) -> Option<Precedence> {
        let prod: &Production = grammar.productions.get(prod_idx)?;
        // Walk the RHS right-to-left, return the first terminal's precedence.
        for sym in prod.rhs.iter().rev() {
            if let Some(prec) = self.symbol(sym) {
                return Some(prec);
            }
        }
        None
    }

    /// Attempt to resolve a shift/reduce conflict.
    ///
    /// Returns `Some(action)` if precedence resolves the conflict (the winning
    /// action), or `None` if it cannot be resolved (unresolved → error).
    pub fn resolve_shift_reduce(
        &self,
        shift: LrAction,
        reduce: LrAction,
        grammar: &BnfGrammar,
        reduce_prod: usize,
        shift_terminal: &LrSymbol,
    ) -> Option<LrAction> {
        let term_prec = self.symbol(shift_terminal)?;
        let prod_prec = self.production(grammar, reduce_prod)?;

        match prod_prec.binding_power.cmp(&term_prec.binding_power) {
            std::cmp::Ordering::Greater => Some(reduce),
            std::cmp::Ordering::Less => Some(shift),
            std::cmp::Ordering::Equal => match term_prec.associativity {
                Associativity::Left => Some(reduce),
                Associativity::Right => Some(shift),
                Associativity::Nonassoc => None,
            },
        }
    }

    /// True if there are no precedence entries.
    pub fn is_empty(&self) -> bool {
        self.terminal_prec.is_empty()
    }
}

/// Extract the "spelling" of a terminal for `%op` matching.
///
/// Anonymous literal terminals (e.g. `"+"`) store the literal in `value`.
/// Named terminals use their `name`. This is the string that `%op` entries
/// map from.
fn terminal_spelling(terminal: &TerminalDef) -> String {
    terminal
        .value
        .clone()
        .or_else(|| terminal.name.clone())
        .unwrap_or_default()
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::canonical::ir::{OpGroup, OpMapping, TerminalDef};

    fn make_terminal(id: &str, value: &str) -> TerminalDef {
        TerminalDef {
            id: id.to_string(),
            value: Some(value.to_string()),
            ..Default::default()
        }
    }

    fn make_op_group(bp: u32, assoc: &str) -> OpGroup {
        OpGroup {
            id: format!("op-group:Test.infix.{bp}"),
            name: "infix".to_string(),
            mappings: BTreeMap::new(),
            binding_power: bp,
            associativity: assoc.to_string(),
            fixity: "infix".to_string(),
        }
    }

    #[test]
    fn precedence_table_resolves_terminal_spelling() {
        let mut ir = IrDocument::new("Test");
        ir.lexicon
            .terminals
            .push(make_terminal("term:Test.plus", "+"));
        ir.lexicon
            .terminals
            .push(make_terminal("term:Test.star", "*"));

        let mut group = make_op_group(1, "left");
        group.mappings.insert(
            "+".to_string(),
            OpMapping {
                op_name: "Add".to_string(),
                binding_power: None,
                associativity: None,
            },
        );
        group.mappings.insert(
            "*".to_string(),
            OpMapping {
                op_name: "Mul".to_string(),
                binding_power: Some(2),
                associativity: None,
            },
        );
        ir.ast.op_groups.push(group);

        let table = PrecedenceTable::from_ir(&ir);
        let plus = table.terminal("term:Test.plus").unwrap();
        let star = table.terminal("term:Test.star").unwrap();
        assert_eq!(plus.binding_power, 1);
        assert_eq!(star.binding_power, 2);
        assert_eq!(plus.associativity, Associativity::Left);
    }

    #[test]
    fn resolve_left_assoc_conflict_prefers_reduce() {
        // "+" is left-assoc with bp=1. Conflict on "+" between shift and
        // reduce by a production whose rightmost terminal is "+". Equal bp,
        // left-assoc → reduce.
        let mut ir = IrDocument::new("Test");
        ir.lexicon
            .terminals
            .push(make_terminal("term:Test.plus", "+"));
        let mut group = make_op_group(1, "left");
        group.mappings.insert("+".to_string(), OpMapping::default());
        ir.ast.op_groups.push(group);

        let table = PrecedenceTable::from_ir(&ir);
        let shift = LrAction::Shift { state: 5 };
        let reduce = LrAction::Reduce { production: 3 };
        let terminal = LrSymbol::terminal("term:Test.plus");

        // Need a production whose rightmost terminal is "+".
        let mut grammar = super::super::bnf::BnfGrammar::default();
        grammar.productions.push(super::super::bnf::Production {
            lhs: "rule:Test.expr".to_string(),
            rhs: vec![
                LrSymbol::nonterminal("rule:Test.x"),
                LrSymbol::terminal("term:Test.plus"),
            ],
            origin: None,
        });
        grammar.terminals.push("term:Test.plus".to_string());

        let resolved =
            table.resolve_shift_reduce(shift.clone(), reduce.clone(), &grammar, 0, &terminal);
        assert_eq!(resolved, Some(reduce));
    }

    #[test]
    fn resolve_higher_bp_shift_wins() {
        // Production has bp=1 (rightmost terminal "+"), shift terminal "*"
        // has bp=2. Shift wins.
        let mut ir = IrDocument::new("Test");
        ir.lexicon
            .terminals
            .push(make_terminal("term:Test.plus", "+"));
        ir.lexicon
            .terminals
            .push(make_terminal("term:Test.star", "*"));
        let mut group = make_op_group(1, "left");
        group.mappings.insert("+".to_string(), OpMapping::default());
        group.mappings.insert(
            "*".to_string(),
            OpMapping {
                binding_power: Some(2),
                ..Default::default()
            },
        );
        ir.ast.op_groups.push(group);

        let table = PrecedenceTable::from_ir(&ir);
        let shift = LrAction::Shift { state: 5 };
        let reduce = LrAction::Reduce { production: 3 };
        let star_terminal = LrSymbol::terminal("term:Test.star");

        let mut grammar = super::super::bnf::BnfGrammar::default();
        grammar.productions.push(super::super::bnf::Production {
            lhs: "rule:Test.expr".to_string(),
            rhs: vec![
                LrSymbol::nonterminal("rule:Test.x"),
                LrSymbol::terminal("term:Test.plus"),
            ],
            origin: None,
        });
        grammar.terminals.push("term:Test.plus".to_string());
        grammar.terminals.push("term:Test.star".to_string());

        let resolved =
            table.resolve_shift_reduce(shift.clone(), reduce.clone(), &grammar, 0, &star_terminal);
        assert_eq!(resolved, Some(shift));
    }

    #[test]
    fn resolve_no_precedence_returns_none() {
        // No %op groups → no resolution.
        let ir = IrDocument::new("Test");
        let table = PrecedenceTable::from_ir(&ir);
        let shift = LrAction::Shift { state: 5 };
        let reduce = LrAction::Reduce { production: 3 };
        let terminal = LrSymbol::terminal("term:Test.plus");

        let grammar = super::super::bnf::BnfGrammar::default();
        let resolved = table.resolve_shift_reduce(shift, reduce, &grammar, 0, &terminal);
        assert_eq!(resolved, None);
    }
}
