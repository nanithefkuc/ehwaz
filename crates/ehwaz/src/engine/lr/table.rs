use std::cmp::Reverse;
use std::collections::BinaryHeap;

use crate::arena::{Idx, RuleId, TermId};
use crate::diagnostic::{Diagnostic, Diagnostics};
use crate::hir::Hir;
use crate::plan::{
    ACTION_ERROR, ACTION_PAYLOAD_MASK, LrAction, LrKind, LrPlan, LrProduction, encode_action,
};
use crate::schema::TreePlan;

use super::bnf::{BnfGrammar, Sym};
use super::lalr::LrAutomaton;

#[derive(Debug, Clone)]
enum ConflictKind {
    ShiftReduce {
        shift_state: u32,
        reduce_prods: Vec<u32>,
    },
    ReduceReduce {
        reduce_prods: Vec<u32>,
    },
}

#[derive(Debug, Clone)]
struct ConflictEntry {
    state: u32,
    col: u16,
    kind: ConflictKind,
}

#[derive(Debug, Clone, Copy)]
enum WitnessPart {
    Term(u32),
    UnproductiveNonTerm(u32),
}

/// Encode `LrAutomaton` into flat bit-tagged `LrPlan` ACTION/GOTO tables, or
/// emit `E_LR_CONFLICT` diagnostics with shortest BFS witness counterexamples.
pub(super) fn build_lr_table(
    hir: &Hir,
    trees: &TreePlan,
    grammar: &BnfGrammar,
    automaton: &LrAutomaton,
    kind: LrKind,
    lr0_states: u32,
) -> Result<LrPlan, Diagnostics> {
    let num_states =
        u32::try_from(automaton.states.len()).map_err(|_| capacity_err("LR states"))?;
    let num_terminals = grammar.num_terminals;
    let num_nonterminals =
        u32::try_from(grammar.nonterminals.len()).map_err(|_| capacity_err("LR nonterminals"))?;

    if num_states > ACTION_PAYLOAD_MASK {
        return Err(capacity_err("LR states exceed 30-bit action payload"));
    }
    if grammar.productions.len() > ACTION_PAYLOAD_MASK as usize {
        return Err(capacity_err("LR productions exceed 30-bit action payload"));
    }

    let action_len = (num_states as usize)
        .checked_mul(num_terminals as usize)
        .ok_or_else(|| capacity_err("ACTION table size overflows usize"))?;
    let goto_len = (num_states as usize)
        .checked_mul(num_nonterminals as usize)
        .ok_or_else(|| capacity_err("GOTO table size overflows usize"))?;

    let mut action = vec![ACTION_ERROR; action_len];
    let mut goto = vec![u32::MAX; goto_len];
    let mut state_contexts = Vec::with_capacity(automaton.states.len());
    let mut conflicts = Vec::new();

    for (state_idx, state) in automaton.states.iter().enumerate() {
        let row_action = state_idx * num_terminals as usize;
        let row_goto = state_idx * num_nonterminals as usize;
        state_contexts.push(state.context_rules.clone());

        for &(nt, target) in &state.nt_gotos {
            goto[row_goto + nt as usize] = target;
        }

        for &(term, target) in &state.term_shifts {
            action[row_action + term as usize] = encode_action(LrAction::Shift(target));
        }

        let mut idx = 0;
        while idx < state.reductions.len() {
            let col = state.reductions[idx].0;
            let start = idx;
            while idx < state.reductions.len() && state.reductions[idx].0 == col {
                idx += 1;
            }
            let prods: Vec<u32> = state.reductions[start..idx]
                .iter()
                .map(|&(_, p)| p)
                .collect();

            let cell_idx = row_action + col as usize;
            let existing = crate::plan::decode_action(action[cell_idx]);
            match existing {
                LrAction::Shift(shift_state) => {
                    conflicts.push(ConflictEntry {
                        state: state_idx as u32,
                        col,
                        kind: ConflictKind::ShiftReduce {
                            shift_state,
                            reduce_prods: prods,
                        },
                    });
                }
                LrAction::Error => {
                    if prods.len() > 1 {
                        conflicts.push(ConflictEntry {
                            state: state_idx as u32,
                            col,
                            kind: ConflictKind::ReduceReduce {
                                reduce_prods: prods,
                            },
                        });
                    } else {
                        let prod_id = prods[0];
                        let act = if prod_id == 0 && u32::from(col) == grammar.eof_col {
                            LrAction::Accept
                        } else {
                            LrAction::Reduce(prod_id)
                        };
                        action[cell_idx] = encode_action(act);
                    }
                }
                LrAction::Reduce(_) | LrAction::Accept => {}
            }
        }
    }

    if !conflicts.is_empty() {
        return Err(build_conflict_diagnostics(
            hir, grammar, automaton, &conflicts,
        ));
    }

    let productions = grammar
        .productions
        .iter()
        .map(|p| LrProduction {
            lhs: p.lhs,
            rhs_len: u16::try_from(p.rhs.len()).expect("RHS length checked in BNF lowering"),
            recipe: p.recipe.clone(),
        })
        .collect();

    Ok(LrPlan {
        kind,
        lr0_states,
        start_rule: hir.start_rule,
        start_node_kind: trees.rule_node_kind(hir.start_rule),
        productions,
        num_states,
        num_terminals,
        num_nonterminals,
        action,
        goto,
        state_contexts,
    })
}

fn capacity_err(what: &str) -> Diagnostics {
    let mut diags = Diagnostics::new();
    diags.push(Diagnostic::error(
        "E_LR_CAPACITY",
        format!("LR table capacity exceeded: {what}"),
    ));
    diags
}

fn build_conflict_diagnostics(
    hir: &Hir,
    grammar: &BnfGrammar,
    automaton: &LrAutomaton,
    conflicts: &[ConflictEntry],
) -> Diagnostics {
    let shortest_yield = compute_shortest_yields(grammar);
    let parents = compute_witness_tree(automaton, &shortest_yield);

    let mut diags = Diagnostics::new();
    for conflict in conflicts {
        let term_desc = format_term_col(hir, grammar, conflict.col);
        let witness = reconstruct_witness(conflict.state, &parents, &shortest_yield);
        let witness_str = format_witness(hir, grammar, &witness);

        let (kind_str, detail, rule_ids): (&str, String, Vec<RuleId>) = match &conflict.kind {
            ConflictKind::ShiftReduce {
                shift_state,
                reduce_prods,
            } => {
                let prod_strs: Vec<String> = reduce_prods
                    .iter()
                    .map(|&p| format!("`{}`", format_production(hir, grammar, p)))
                    .collect();
                let rules = collect_conflict_rules(grammar, reduce_prods);
                (
                    "shift/reduce",
                    format!(
                        "shift to state {shift_state} vs reduce {}",
                        prod_strs.join(" / ")
                    ),
                    rules,
                )
            }
            ConflictKind::ReduceReduce { reduce_prods } => {
                let prod_strs: Vec<String> = reduce_prods
                    .iter()
                    .map(|&p| format!("`{}`", format_production(hir, grammar, p)))
                    .collect();
                let rules = collect_conflict_rules(grammar, reduce_prods);
                (
                    "reduce/reduce",
                    format!("reduce {}", prod_strs.join(" vs reduce ")),
                    rules,
                )
            }
        };

        let mut diag = Diagnostic::error(
            "E_LR_CONFLICT",
            format!(
                "{kind_str} conflict in state {} on {term_desc}: {detail} (witness: {witness_str})",
                conflict.state
            ),
        );

        for (i, &rid) in rule_ids.iter().enumerate() {
            if let Some(rule) = hir.rules.get(rid)
                && !rule.span.is_dummy()
            {
                let msg = format!("conflict involves rule `{}`", rule.name);
                if i == 0 {
                    diag = diag.with_label(rule.span, msg);
                } else {
                    diag = diag.with_secondary(rule.span, msg);
                }
            }
        }

        diag = diag.with_note(format!(
            "shortest witness terminal prefix: {witness_str} (lookahead: {term_desc})"
        ));
        if !rule_ids.is_empty() {
            let names: Vec<&str> = rule_ids
                .iter()
                .filter_map(|&rid| hir.rules.get(rid).map(|r| r.name.as_str()))
                .collect();
            if !names.is_empty() {
                diag = diag.with_note(format!("conflicting rule(s): {}", names.join(", ")));
            }
        }

        diags.push(diag);
    }

    diags
}

fn collect_conflict_rules(grammar: &BnfGrammar, prods: &[u32]) -> Vec<RuleId> {
    let mut rules = Vec::new();
    for &p in prods {
        if let Some(rid) = grammar.productions[p as usize].source_rule
            && !rules.contains(&rid)
        {
            rules.push(rid);
        }
    }
    rules
}

fn compute_shortest_yields(grammar: &BnfGrammar) -> Vec<Option<Vec<u32>>> {
    let num_nt = grammar.nonterminals.len();
    let mut yields: Vec<Option<Vec<u32>>> = vec![None; num_nt];

    loop {
        let mut changed = false;
        for prod in &grammar.productions {
            let mut total_len = 0usize;
            let mut possible = true;
            for &sym in &prod.rhs {
                match sym {
                    Sym::Term(_) => total_len = total_len.saturating_add(1),
                    Sym::NonTerm(b) => {
                        if let Some(sub) = &yields[b as usize] {
                            total_len = total_len.saturating_add(sub.len());
                        } else {
                            possible = false;
                            break;
                        }
                    }
                }
            }
            if !possible {
                continue;
            }
            let lhs = prod.lhs as usize;
            let should_update = match &yields[lhs] {
                None => true,
                Some(cur) => total_len < cur.len(),
            };
            if should_update {
                let mut cand = Vec::with_capacity(total_len);
                for &sym in &prod.rhs {
                    match sym {
                        Sym::Term(t) => cand.push(t),
                        Sym::NonTerm(b) => {
                            if let Some(sub) = &yields[b as usize] {
                                cand.extend_from_slice(sub);
                            }
                        }
                    }
                }
                yields[lhs] = Some(cand);
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }

    yields
}

type WitnessCost = (usize, usize, usize);

fn compute_witness_tree(
    automaton: &LrAutomaton,
    shortest_yield: &[Option<Vec<u32>>],
) -> Vec<Option<(u32, Sym)>> {
    let n = automaton.states.len();
    let mut best: Vec<WitnessCost> = vec![(usize::MAX, usize::MAX, usize::MAX); n];
    let mut parents: Vec<Option<(u32, Sym)>> = vec![None; n];
    let mut heap: BinaryHeap<Reverse<(WitnessCost, u32)>> = BinaryHeap::new();

    best[0] = (0, 0, 0);
    heap.push(Reverse(((0, 0, 0), 0)));

    while let Some(Reverse((cost, state))) = heap.pop() {
        let u = state as usize;
        if cost > best[u] {
            continue;
        }

        for &(t, target) in &automaton.states[u].term_shifts {
            let next_cost = (cost.0, cost.1.saturating_add(1), cost.2.saturating_add(1));
            let v = target as usize;
            if next_cost < best[v] {
                best[v] = next_cost;
                parents[v] = Some((state, Sym::Term(t)));
                heap.push(Reverse((next_cost, target)));
            }
        }

        for &(nt, target) in &automaton.states[u].nt_gotos {
            let edge_cost = match &shortest_yield[nt as usize] {
                Some(terms) => (0usize, terms.len(), 1usize),
                None => (1usize, 0usize, 1usize),
            };
            let next_cost = (
                cost.0.saturating_add(edge_cost.0),
                cost.1.saturating_add(edge_cost.1),
                cost.2.saturating_add(edge_cost.2),
            );
            let v = target as usize;
            if next_cost < best[v] {
                best[v] = next_cost;
                parents[v] = Some((state, Sym::NonTerm(nt)));
                heap.push(Reverse((next_cost, target)));
            }
        }
    }

    parents
}

fn reconstruct_witness(
    conflict_state: u32,
    parents: &[Option<(u32, Sym)>],
    shortest_yield: &[Option<Vec<u32>>],
) -> Vec<WitnessPart> {
    let mut edges = Vec::new();
    let mut cur = conflict_state;
    while let Some((prev, sym)) = parents[cur as usize] {
        edges.push(sym);
        cur = prev;
    }
    edges.reverse();

    let mut out = Vec::new();
    for sym in edges {
        match sym {
            Sym::Term(t) => out.push(WitnessPart::Term(t)),
            Sym::NonTerm(nt) => {
                if let Some(terms) = &shortest_yield[nt as usize] {
                    for &t in terms {
                        out.push(WitnessPart::Term(t));
                    }
                } else {
                    out.push(WitnessPart::UnproductiveNonTerm(nt));
                }
            }
        }
    }
    out
}

fn format_term_id(hir: &Hir, term_id: u32) -> String {
    let tid = TermId::from_index(term_id as usize);
    if let Some(term) = hir.terminals.get(tid) {
        if !term.display.is_empty() {
            term.display.clone()
        } else {
            term.name.clone()
        }
    } else {
        format!("term#{term_id}")
    }
}

fn format_term_col(hir: &Hir, grammar: &BnfGrammar, col: u16) -> String {
    if u32::from(col) == grammar.eof_col {
        "<EOF>".to_string()
    } else {
        format_term_id(hir, u32::from(col))
    }
}

fn format_witness(hir: &Hir, grammar: &BnfGrammar, witness: &[WitnessPart]) -> String {
    if witness.is_empty() {
        return "<empty>".to_string();
    }
    let parts: Vec<String> = witness
        .iter()
        .map(|part| match *part {
            WitnessPart::Term(t) => format_term_id(hir, t),
            WitnessPart::UnproductiveNonTerm(nt) => {
                format!("<{}>", grammar.nonterminals[nt as usize].name)
            }
        })
        .collect();
    parts.join(" ")
}

fn format_production(hir: &Hir, grammar: &BnfGrammar, prod_id: u32) -> String {
    let prod = &grammar.productions[prod_id as usize];
    let lhs_name = &grammar.nonterminals[prod.lhs as usize].name;
    if prod.rhs.is_empty() {
        return format!("{lhs_name} -> ε");
    }
    let rhs_parts: Vec<String> = prod
        .rhs
        .iter()
        .map(|&sym| match sym {
            Sym::Term(t) => format_term_id(hir, t),
            Sym::NonTerm(nt) => grammar.nonterminals[nt as usize].name.clone(),
        })
        .collect();
    format!("{lhs_name} -> {}", rhs_parts.join(" "))
}
