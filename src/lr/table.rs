//! Action/goto table construction and conflict detection.
//!
//! Consumes a [`super::bnf::BnfGrammar`] and its LALR-merged states
//! ([`super::lalr::MergedStates`]), and produces:
//!
//! - An [`LrTable`] with `ACTION[state][terminal]` and `GOTO[state][nonterminal]`
//!   entries, plus a flat production list with CST-construction origin
//!   metadata.
//! - A list of unresolved conflict [`Diagnostic`]s (shift/reduce and
//!   reduce/reduce) that could not be resolved by `%op` precedence.
//!
//! Conflict resolution (yacc-style via `%op` binding power + associativity) is
//! layered on top of this in Stage 5; for now, conflicts are detected and
//! reported but precedence resolution is a no-op (unresolved conflicts become
//! errors).

use super::LrSymbol;
use super::bnf::{BnfGrammar, Origin};
use super::lalr::MergedStates;
use super::precedence::PrecedenceTable;
use crate::canonical::ir::{Diagnostic, LrAction, LrProduction, LrTable};
use std::collections::BTreeSet;

/// Output of table construction.
pub struct TableResult {
    pub table: LrTable,
    pub conflicts: Vec<Diagnostic>,
}

/// Build the LALR(1) action/goto tables.
///
/// Conflicts are resolved using yacc-style precedence from `%op` groups (via
/// [`PrecedenceTable`]). Unresolved conflicts become error diagnostics.
pub fn build(
    grammar: &BnfGrammar,
    states: &MergedStates,
    grammar_name: &str,
    prec_table: &PrecedenceTable,
) -> TableResult {
    let n_term = grammar.terminals.len() + 1; // +1 for EOF
    let n_nonterm = grammar.nonterminals.len();

    let mut action: Vec<Vec<LrAction>> = vec![vec![LrAction::Error; n_term]; states.states.len()];
    let mut goto: Vec<Vec<Option<u32>>> = vec![vec![None; n_nonterm]; states.states.len()];
    let mut conflicts: Vec<Diagnostic> = Vec::new();

    // 1. Fill GOTO table from the merged transitions.
    for ((src, sym), dst) in &states.goto {
        match sym {
            LrSymbol::Nonterminal { id } => {
                if let Some(col) = grammar.nonterminal_index(id) {
                    goto[*src][col] = Some(*dst as u32);
                }
            }
            LrSymbol::Terminal { id } => {
                // Terminal transitions become SHIFT actions.
                if let Some(col) = grammar.terminal_index(id) {
                    set_action(
                        &mut action,
                        &mut conflicts,
                        grammar_name,
                        grammar,
                        prec_table,
                        *src,
                        col,
                        LrAction::Shift { state: *dst as u32 },
                        sym,
                    );
                }
            }
            LrSymbol::Eof => {}
        }
    }

    // 2. Fill ACTION table from reduce items. For each state, for each
    //    (production, dot-at-end, lookahead) tuple, place a REDUCE.
    for (state_idx, state) in states.states.iter().enumerate() {
        for ((prod_idx, dot), lookaheads) in &state.items {
            let prod = match grammar.productions.get(*prod_idx) {
                Some(p) => p,
                None => continue,
            };
            let is_reduce = *dot >= prod.rhs.len();
            if !is_reduce {
                continue;
            }

            for la in lookaheads {
                let col = match la {
                    LrSymbol::Terminal { id } => grammar.terminal_index(id),
                    LrSymbol::Eof => Some(grammar.terminals.len()),
                    LrSymbol::Nonterminal { id: _ } => None,
                };
                let Some(col) = col else { continue };

                // Augmented start reduction (S' -> start ·, $) = ACCEPT.
                if *prod_idx == 0 {
                    set_action(
                        &mut action,
                        &mut conflicts,
                        grammar_name,
                        grammar,
                        prec_table,
                        state_idx,
                        col,
                        LrAction::Accept,
                        la,
                    );
                } else {
                    set_action(
                        &mut action,
                        &mut conflicts,
                        grammar_name,
                        grammar,
                        prec_table,
                        state_idx,
                        col,
                        LrAction::Reduce {
                            production: *prod_idx as u32,
                        },
                        la,
                    );
                }
            }
        }
    }

    // 3. Build the flat production list with origin metadata for CST
    //    construction. The augmented start (production 0) gets an empty
    //    origin (no CST node).
    let productions: Vec<LrProduction> = grammar
        .productions
        .iter()
        .map(|p| LrProduction {
            lhs: p.lhs.clone(),
            rhs_len: p.rhs.len() as u32,
            node: production_node_kind(p.origin.as_ref(), &p.lhs),
        })
        .collect();

    let state_contexts = states
        .states
        .iter()
        .map(|state| {
            state
                .items
                .keys()
                .filter_map(|(production, _)| grammar.productions.get(*production))
                .filter_map(|production| match &production.origin {
                    Some(Origin::Rule { rule_name, .. })
                    | Some(Origin::Labeled { rule_name, .. }) => Some(rule_name.clone()),
                    Some(Origin::Synthetic) | None => None,
                })
                .collect::<BTreeSet<_>>()
                .into_iter()
                .collect()
        })
        .collect();

    TableResult {
        table: LrTable {
            productions,
            terminals: grammar.terminals.clone(),
            nonterminals: grammar.nonterminals.clone(),
            action,
            goto,
            state_contexts,
        },
        conflicts,
    }
}

/// Resolve the CST node kind to emit on reduce for a production, given its
/// flattening origin. Synthetic helpers (introduced by EBNF flattening for
/// repeats/alternatives) get a node kind derived from their lhs rule so they
/// produce a value on the CST stack — this keeps the value-stack discipline
/// simple (every reduce pushes exactly one value). The extra nodes can be
/// filtered by the AST layer if needed.
fn production_node_kind(origin: Option<&Origin>, lhs: &str) -> Option<String> {
    match origin? {
        Origin::Rule { node, .. } | Origin::Labeled { node, .. } => node.clone(),
        Origin::Synthetic => {
            // Derive a node kind from the lhs rule id's last segment.
            // E.g. `rule:Test.expr.__h0` → `expr.__h0` (the CST node kind
            // map may not have this; the backend falls back to the raw name).
            lhs.rsplit_once(':')
                .map(|(_, rest)| rest.to_string())
                .unwrap_or_else(|| lhs.to_string())
                .into()
        }
    }
}

/// Set an action entry, detecting and resolving conflicts.
///
/// On a conflict, the function first attempts yacc-style precedence
/// resolution via `%op` groups. If precedence resolves the conflict (e.g.
/// shift vs. reduce where one has higher binding power), the winning action
/// is placed and no diagnostic is emitted. Unresolved conflicts (no
/// precedence data, or equal binding power with nonassoc) become error
/// diagnostics.
#[allow(clippy::too_many_arguments)]
fn set_action(
    action: &mut [Vec<LrAction>],
    conflicts: &mut Vec<Diagnostic>,
    grammar_name: &str,
    grammar: &BnfGrammar,
    prec_table: &PrecedenceTable,
    state: usize,
    col: usize,
    new: LrAction,
    trigger_symbol: &LrSymbol,
) {
    let existing_action = action[state][col].clone();
    match &existing_action {
        LrAction::Error => {
            action[state][col] = new;
        }
        existing if *existing == new => {
            // Duplicate (e.g. from LALR merging the same lookahead). No-op.
        }
        existing => {
            // Conflict. Attempt precedence resolution for shift/reduce.
            let resolved =
                try_resolve_conflict(existing, &new, grammar, prec_table, trigger_symbol);

            match resolved {
                Some(winning) => {
                    // Precedence resolved the conflict; use the winning action.
                    action[state][col] = winning;
                }
                None => {
                    // Unresolved: record the conflict and keep the existing
                    // action (deterministic tie-break so tests are stable).
                    conflicts.push(conflict_diagnostic(
                        grammar_name,
                        state,
                        col,
                        existing_action.clone(),
                        new,
                    ));
                }
            }
        }
    }
}

/// Attempt to resolve a shift/reduce conflict using `%op` precedence.
///
/// Returns `Some(action)` if resolved, `None` if unresolved. Reduce/reduce
/// conflicts are never resolved by precedence.
fn try_resolve_conflict(
    existing: &LrAction,
    new: &LrAction,
    grammar: &BnfGrammar,
    prec_table: &PrecedenceTable,
    trigger_symbol: &LrSymbol,
) -> Option<LrAction> {
    // Identify which is shift and which is reduce.
    let (shift, reduce) = match (existing, new) {
        (LrAction::Shift { .. }, LrAction::Reduce { production: _ }) => {
            (existing.clone(), new.clone())
        }
        (LrAction::Reduce { production: _ }, LrAction::Shift { .. }) => {
            (new.clone(), existing.clone())
        }
        // Reduce/reduce or accept conflicts are not resolved by precedence.
        _ => return None,
    };

    // Extract the production index from the reduce action.
    let reduce_prod = match &reduce {
        LrAction::Reduce { production } => *production as usize,
        _ => return None,
    };

    prec_table.resolve_shift_reduce(shift, reduce, grammar, reduce_prod, trigger_symbol)
}

fn conflict_diagnostic(
    grammar_name: &str,
    state: usize,
    col: usize,
    a: LrAction,
    b: LrAction,
) -> Diagnostic {
    let kind = conflict_kind(&a, &b);
    let (a_desc, b_desc) = describe(&a, &b);
    let counter = conflicts_so_far();
    let message = format!(
        "{kind}: state {state} on terminal index {col} has conflicting {a_desc} and {b_desc}"
    );
    let conflicting_arms = vec![a_desc, b_desc];
    Diagnostic {
        id: format!("diag:{grammar_name}.lr_conflict.{counter}"),
        uid: None,
        kind: kind.to_string(),
        severity: "error".to_string(),
        decision: Some(format!("state:{state}")),
        lookahead_k: Some(1),
        conflicting_arms,
        witness: vec![format!("state:{state} terminal_index:{col}")],
        message,
        suggestions: Vec::new(),
        span: None,
    }
}

fn conflict_kind(a: &LrAction, b: &LrAction) -> &'static str {
    let has_shift = matches!(a, LrAction::Shift { .. }) || matches!(b, LrAction::Shift { .. });
    let has_reduce = matches!(a, LrAction::Reduce { .. }) || matches!(b, LrAction::Reduce { .. });
    if has_shift && has_reduce {
        "lr_shift_reduce_conflict"
    } else {
        "lr_reduce_reduce_conflict"
    }
}

fn describe(a: &LrAction, b: &LrAction) -> (String, String) {
    (describe_action(a), describe_action(b))
}

fn describe_action(a: &LrAction) -> String {
    match a {
        LrAction::Error => "error".to_string(),
        LrAction::Shift { state } => format!("shift({state})"),
        LrAction::Reduce { production } => format!("reduce({production})"),
        LrAction::Accept => "accept".to_string(),
    }
}

// Simple monotonic counter for conflict diagnostic ids within a single
// `build` call. We thread `grammar_name` for the id prefix but keep a
// process-local counter for simplicity (conflicts are diagnostic-only;
// determinism across runs is via the stable `state`/`col` witness).
use std::sync::atomic::{AtomicUsize, Ordering};
static CONFLICT_COUNTER: AtomicUsize = AtomicUsize::new(0);
fn conflicts_so_far() -> usize {
    CONFLICT_COUNTER.fetch_add(1, Ordering::Relaxed)
}

#[cfg(test)]
mod tests {
    use super::super::bnf::test_support::{alt, flatten_one_rule, term};
    use super::super::{items, lalr};
    use super::*;
    use crate::canonical::ir::Expr;

    fn build_table(expr: Expr) -> TableResult {
        let g = flatten_one_rule("A", expr);
        let lr1 = items::build(&g);
        let merged = lalr::merge(lr1);
        let prec = PrecedenceTable::default();
        build(&g, &merged, "Test", &prec)
    }

    #[test]
    fn single_terminal_grammar_has_accept_and_reduce() {
        // A -> x   →  one REDUCE on x in state 0, one ACCEPT on $ after goto.
        let r = build_table(term("term:Test.x"));
        assert!(r.conflicts.is_empty(), "no conflicts expected");
        assert!(r.table.productions.len() >= 2);
        // The action table is non-empty.
        assert!(!r.table.action.is_empty());
        assert!(!r.table.goto.is_empty());
        assert_eq!(r.table.state_contexts.len(), r.table.action.len());
        assert!(
            r.table
                .state_contexts
                .iter()
                .any(|rules| rules.iter().any(|rule| rule == "A")),
            "at least one state should retain its source-rule context"
        );
    }

    #[test]
    fn alternative_grammar_has_no_conflicts() {
        // A -> x | y   (unambiguous, no conflict)
        let r = build_table(alt(vec![term("term:Test.x"), term("term:Test.y")]));
        assert!(
            r.conflicts.is_empty(),
            "expected no conflicts, got {:?}",
            r.conflicts
        );
    }

    #[test]
    fn classic_dangling_else_is_conflict() {
        // S -> if E then S | if E then S else S | x
        // E -> e
        // (Dangling-else ambiguity produces a shift/reduce conflict.)
        let s = "rule:Test.S".to_string();
        let e = "rule:Test.E".to_string();
        let then = term("term:Test.then");
        let else_t = term("term:Test.else");
        let if_t = term("term:Test.if");
        let x = term("term:Test.x");
        let s_ref = Expr::rule("expr:r.s", s.clone());
        let e_ref = Expr::rule("expr:r.e", e.clone());

        let expr = alt(vec![
            Expr::sequence(
                "expr:s1",
                vec![if_t.clone(), e_ref.clone(), then.clone(), s_ref.clone()],
            ),
            Expr::sequence(
                "expr:s2",
                vec![if_t, e_ref, then, s_ref.clone(), else_t, s_ref],
            ),
            x,
        ]);

        // Need two rules: build grammar manually.
        let mut g = flatten_one_rule("S", expr);
        g.productions.push(super::super::bnf::Production {
            lhs: e,
            rhs: vec![LrSymbol::terminal("term:Test.e")],
            origin: Some(super::super::bnf::Origin::Rule {
                rule_id: "rule:Test.E".to_string(),
                rule_name: "E".to_string(),
                node: Some("E".to_string()),
            }),
        });
        g.nonterminals.push("rule:Test.E".to_string());
        g.terminals.extend([
            "term:Test.then".to_string(),
            "term:Test.else".to_string(),
            "term:Test.if".to_string(),
            "term:Test.x".to_string(),
            "term:Test.e".to_string(),
        ]);

        let lr1 = items::build(&g);
        let merged = lalr::merge(lr1);
        let prec = PrecedenceTable::default();
        let r = build(&g, &merged, "Test", &prec);
        assert!(
            !r.conflicts.is_empty(),
            "dangling-else should produce at least one conflict"
        );
        assert!(
            r.conflicts
                .iter()
                .any(|c| c.kind == "lr_shift_reduce_conflict")
        );
    }

    #[test]
    fn productions_carry_node_kind_from_origin() {
        // A -> x   →  production 1 has node = Some("A")
        let r = build_table(term("term:Test.x"));
        let aug = &r.table.productions[0];
        assert_eq!(aug.lhs, "rule:Test.__start");
        assert!(aug.node.is_none(), "augmented start has no node");
        let a = &r.table.productions[1];
        assert_eq!(a.lhs, "rule:Test.A");
        assert_eq!(a.node.as_deref(), Some("A"));
    }
}
