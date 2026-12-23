use fixedbitset::FixedBitSet;
use rustc_hash::FxHashMap;

use crate::arena::RuleId;
use crate::diagnostic::{Diagnostic, Diagnostics};
use crate::hir::Hir;
use crate::plan::{
    GLR_ACTION_ERROR, GLR_ACTION_PAYLOAD_MASK, GlrAction, GlrEpsFamily, GlrEpsNode,
    GlrEpsResolution, GlrPlan, GlrProdExtent, GlrRnReduction, LrProduction, encode_glr_action,
};
use crate::schema::TreePlan;

use super::bnf::{BnfGrammar, Sym};
use super::ielr::build_ielr_automaton;
use super::lalr::compute_lookaheads_for_states;
use super::lr0::{ClosureWorkspace, compute_nullable_and_first1};

struct EpsTables {
    nt_to_eps: Vec<u32>,
    eps_nodes: Vec<GlrEpsNode>,
    eps_families: Vec<GlrEpsFamily>,
    eps_child_pool: Vec<u32>,
}

/// Build an RNGLR ([`GlrPlan`]) table over the IELR(1) automaton for `grammar`.
pub(super) fn build_glr_plan_from_bnf(
    hir: &Hir,
    trees: &TreePlan,
    grammar: &BnfGrammar,
) -> Result<GlrPlan, Diagnostics> {
    let (ielr_auto, lr0_states) = build_ielr_automaton(grammar);
    let width = grammar.num_terminals as usize;
    let (nullable, first1) = compute_nullable_and_first1(grammar, width);
    let (offsets, kernel_la) =
        compute_lookaheads_for_states(grammar, &nullable, &first1, &ielr_auto.states);

    let num_states = u32::try_from(ielr_auto.states.len())
        .map_err(|_| capacity_err("GLR state count exceeds u32"))?;
    if num_states > GLR_ACTION_PAYLOAD_MASK {
        return Err(capacity_err(
            "GLR state count exceeds 29-bit action payload",
        ));
    }

    let num_terminals = grammar.num_terminals;
    if num_terminals == 0 || num_terminals - 1 > u32::from(u16::MAX) {
        return Err(capacity_err("GLR terminal count exceeds u16 column range"));
    }

    let num_nonterminals = u32::try_from(grammar.nonterminals.len())
        .map_err(|_| capacity_err("GLR nonterminal count exceeds u32"))?;

    let action_len = (num_states as usize)
        .checked_mul(num_terminals as usize)
        .ok_or_else(|| capacity_err("GLR ACTION table size overflows usize"))?;
    let goto_len = (num_states as usize)
        .checked_mul(num_nonterminals as usize)
        .ok_or_else(|| capacity_err("GLR GOTO table size overflows usize"))?;

    let eps = build_eps_tables(grammar)?;

    let mut action = vec![GLR_ACTION_ERROR; action_len];
    let mut goto = vec![u32::MAX; goto_len];
    let mut state_contexts = Vec::with_capacity(ielr_auto.states.len());

    let mut rn_reductions: Vec<GlrRnReduction> = Vec::new();
    let mut rn_map: FxHashMap<(u32, u16), u32> = FxHashMap::default();
    let mut eps_tail_pool: Vec<u32> = Vec::new();
    let mut conflict_ranges: Vec<(u32, u16)> = Vec::new();
    let mut conflict_actions: Vec<u32> = Vec::new();

    let mut ws = ClosureWorkspace::new(width);
    let mut col_actions: Vec<Vec<u32>> = vec![Vec::new(); width];
    let eof_col = grammar.eof_col as usize;

    for (state_idx, state) in ielr_auto.states.iter().enumerate() {
        let row_action = state_idx * width;
        let row_goto = state_idx * num_nonterminals as usize;
        state_contexts.push(state.context_rules.clone());

        for &(nt, target) in &state.nt_gotos {
            goto[row_goto + nt as usize] = target;
        }

        for acts in &mut col_actions {
            acts.clear();
        }

        for &(term, target) in &state.term_shifts {
            let shift_raw = encode_glr_action(GlrAction::Shift(target));
            col_actions[term as usize].push(shift_raw);
        }

        ws.reset();
        let base_k = offsets[state_idx];
        for (k_offset, &item) in state.kernel.iter().enumerate() {
            ws.add_bits(item, &kernel_la[base_k + k_offset]);
        }
        ws.run_closure_rn(grammar, &nullable, &first1);

        for (item_idx, &(prod_id, dot)) in ws.keys.iter().enumerate() {
            let rhs = &grammar.productions[prod_id as usize].rhs;
            let tail = &rhs[dot as usize..];
            if !is_all_nullable(tail, &nullable) {
                continue;
            }

            if prod_id == 0 {
                if dot as usize == rhs.len() && ws.sets[item_idx].contains(eof_col) {
                    col_actions[eof_col].push(encode_glr_action(GlrAction::Accept));
                }
                continue;
            }

            let rn_id = intern_rn_reduction(
                grammar,
                &eps.nt_to_eps,
                prod_id,
                dot,
                &mut rn_map,
                &mut rn_reductions,
                &mut eps_tail_pool,
            )?;
            let reduce_raw = encode_glr_action(GlrAction::Reduce(rn_id));
            for bit in ws.sets[item_idx].ones() {
                col_actions[bit].push(reduce_raw);
            }
        }

        for (col, acts) in col_actions.iter_mut().enumerate() {
            if acts.is_empty() {
                continue;
            }
            acts.sort_unstable();
            acts.dedup();

            if acts.len() == 1 {
                action[row_action + col] = acts[0];
            } else {
                let range_idx = u32::try_from(conflict_ranges.len())
                    .map_err(|_| capacity_err("GLR conflict range count exceeds u32"))?;
                if range_idx > GLR_ACTION_PAYLOAD_MASK {
                    return Err(capacity_err(
                        "GLR conflict range count exceeds 29-bit action payload",
                    ));
                }
                let start = u32::try_from(conflict_actions.len())
                    .map_err(|_| capacity_err("GLR conflict action pool exceeds u32"))?;
                let len = u16::try_from(acts.len())
                    .map_err(|_| capacity_err("GLR cell conflict count exceeds u16"))?;
                conflict_actions.extend_from_slice(acts);
                conflict_ranges.push((start, len));
                action[row_action + col] = encode_glr_action(GlrAction::Multi(range_idx));
            }
        }
    }

    let nt_names = grammar
        .nonterminals
        .iter()
        .map(|nt| nt.name.clone())
        .collect();
    let nt_rules: Vec<Option<RuleId>> = grammar
        .nonterminals
        .iter()
        .map(|nt| {
            nt.prods
                .first()
                .and_then(|&pid| grammar.productions.get(pid as usize))
                .and_then(|p| p.source_rule)
        })
        .collect();

    let productions = grammar
        .productions
        .iter()
        .map(|p| LrProduction {
            lhs: p.lhs,
            rhs_len: u16::try_from(p.rhs.len()).expect("RHS length checked in BNF lowering"),
            recipe: p.recipe.clone(),
        })
        .collect();

    let prod_rank: Vec<i8> = grammar.productions.iter().map(|p| p.rank).collect();
    let prod_extent: Vec<Option<GlrProdExtent>> = grammar
        .productions
        .iter()
        .map(|p| {
            p.extent
                .map(|(slot, dir, field)| GlrProdExtent { slot, dir, field })
        })
        .collect();
    let has_disambig = prod_rank.iter().any(|&r| r != 0) || prod_extent.iter().any(Option::is_some);
    let (eps_resolution, eps_recovery_choice) = resolve_eps_tables(
        &eps.eps_nodes,
        &eps.eps_families,
        &eps.eps_child_pool,
        &prod_rank,
    );
    let has_unresolved_eps = eps_resolution
        .iter()
        .any(|r| matches!(r, GlrEpsResolution::Ambiguous));

    Ok(GlrPlan {
        start_rule: hir.start_rule,
        start_node_kind: trees.rule_node_kind(hir.start_rule),
        lr0_states,
        num_states,
        num_terminals,
        num_nonterminals,
        nt_rules,
        nt_names,
        productions,
        prod_rank,
        prod_extent,
        rn_reductions,
        action,
        conflict_ranges,
        conflict_actions,
        goto,
        nt_to_eps: eps.nt_to_eps,
        eps_nodes: eps.eps_nodes,
        eps_families: eps.eps_families,
        eps_child_pool: eps.eps_child_pool,
        eps_resolution,
        eps_recovery_choice,
        has_disambig,
        has_unresolved_eps,
        eps_tail_pool,
        state_contexts,
    })
}

/// Precompute static strict epsilon resolution (with visiting/visited cycle detection)
/// and preference-aware finite recovery family indices for every nullable nonterminal.
fn resolve_eps_tables(
    eps_nodes: &[GlrEpsNode],
    eps_families: &[GlrEpsFamily],
    eps_child_pool: &[u32],
    prod_rank: &[i8],
) -> (Vec<GlrEpsResolution>, Vec<u16>) {
    let n = eps_nodes.len();
    let mut local_winner: Vec<Option<u16>> = vec![None; n];
    let mut max_ranks: Vec<i8> = vec![i8::MIN; n];

    for (e_idx, node) in eps_nodes.iter().enumerate() {
        let len = node.families_len as usize;
        if len == 0 {
            continue;
        }
        let start = node.families_start as usize;
        let mut best_r = i8::MIN;
        for rel in 0..len {
            let r = prod_rank[eps_families[start + rel].prod_id as usize];
            if r > best_r {
                best_r = r;
            }
        }
        max_ranks[e_idx] = best_r;
        let mut winner = None;
        let mut count = 0usize;
        for rel in 0..len {
            let r = prod_rank[eps_families[start + rel].prod_id as usize];
            if r == best_r {
                winner = Some(rel as u16);
                count += 1;
            }
        }
        if count == 1 {
            local_winner[e_idx] = winner;
        }
    }

    // DFS with visiting/visited cycle detection on the selected epsilon graph.
    // state: 0 = unvisited, 1 = visiting, 2 = resolved unique acyclic, 3 = ambiguous/cyclic.
    let mut state = vec![0u8; n];
    fn dfs_eps(
        e: usize,
        eps_nodes: &[GlrEpsNode],
        eps_families: &[GlrEpsFamily],
        eps_child_pool: &[u32],
        local_winner: &[Option<u16>],
        state: &mut [u8],
    ) -> bool {
        match state[e] {
            2 => return true,
            1 | 3 => return false,
            _ => {}
        }
        let Some(rel) = local_winner[e] else {
            state[e] = 3;
            return false;
        };
        state[e] = 1;
        let fam = &eps_families[eps_nodes[e].families_start as usize + rel as usize];
        let cs = fam.children_start as usize;
        let ce = cs + fam.children_len as usize;
        for &child_eps in &eps_child_pool[cs..ce] {
            if !dfs_eps(
                child_eps as usize,
                eps_nodes,
                eps_families,
                eps_child_pool,
                local_winner,
                state,
            ) {
                state[e] = 3;
                return false;
            }
        }
        state[e] = 2;
        true
    }

    let mut eps_resolution = Vec::with_capacity(n);
    for e in 0..n {
        if dfs_eps(
            e,
            eps_nodes,
            eps_families,
            eps_child_pool,
            &local_winner,
            &mut state,
        ) {
            eps_resolution.push(GlrEpsResolution::Unique(
                local_winner[e].expect("resolved epsilon node has winner"),
            ));
        } else {
            eps_resolution.push(GlrEpsResolution::Ambiguous);
        }
    }

    // Preference-aware finite recovery choice for `materialize_eps`:
    // Pass 1 relaxes only max-rank families; Pass 2 falls back to all families for nodes
    // whose preferred families are all cyclic.
    let mut best: Vec<Option<(u32, u32, u16)>> = vec![None; n];
    for pass in 0..2 {
        loop {
            let mut changed = false;
            for (e_idx, node) in eps_nodes.iter().enumerate() {
                if pass == 1 && best[e_idx].is_some() {
                    continue;
                }
                let start = node.families_start as usize;
                let len = node.families_len as usize;
                for rel in 0..len {
                    let fam = &eps_families[start + rel];
                    if pass == 0 && prod_rank[fam.prod_id as usize] != max_ranks[e_idx] {
                        continue;
                    }
                    let cs = fam.children_start as usize;
                    let ce = cs + fam.children_len as usize;
                    let mut max_ch = 0u32;
                    let mut ready = true;
                    for &c in &eps_child_pool[cs..ce] {
                        if let Some((ch, _, _)) = best[c as usize] {
                            max_ch = max_ch.max(ch);
                        } else {
                            ready = false;
                            break;
                        }
                    }
                    if !ready {
                        continue;
                    }
                    let cand = (max_ch.saturating_add(1), fam.prod_id, rel as u16);
                    let better = match best[e_idx] {
                        None => true,
                        Some((cur_h, cur_p, _)) => {
                            cand.0 < cur_h || (cand.0 == cur_h && cand.1 < cur_p)
                        }
                    };
                    if better {
                        best[e_idx] = Some(cand);
                        changed = true;
                    }
                }
            }
            if !changed {
                break;
            }
        }
    }

    let eps_recovery_choice: Vec<u16> = best
        .into_iter()
        .enumerate()
        .map(|(i, b)| match eps_resolution[i] {
            GlrEpsResolution::Unique(rel) => rel,
            GlrEpsResolution::Ambiguous => b.map_or(0, |(_, _, rel)| rel),
        })
        .collect();

    (eps_resolution, eps_recovery_choice)
}

fn is_all_nullable(syms: &[Sym], nullable: &FixedBitSet) -> bool {
    syms.iter()
        .all(|sym| matches!(sym, Sym::NonTerm(b) if nullable.contains(*b as usize)))
}

fn all_nullable_max_depth(rhs: &[Sym], eps_depth: &[Option<u32>]) -> Option<u32> {
    let mut max_child = 0u32;
    for &sym in rhs {
        match sym {
            Sym::NonTerm(b) => {
                max_child = max_child.max(eps_depth[b as usize]?);
            }
            Sym::Term(_) => return None,
        }
    }
    Some(max_child)
}

fn build_eps_tables(grammar: &BnfGrammar) -> Result<EpsTables, Diagnostics> {
    let num_nt = grammar.nonterminals.len();
    let mut eps_depth: Vec<Option<u32>> = vec![None; num_nt];

    loop {
        let mut changed = false;
        for prod in &grammar.productions {
            let lhs = prod.lhs as usize;
            let Some(max_child) = all_nullable_max_depth(&prod.rhs, &eps_depth) else {
                continue;
            };
            let cand_depth = max_child.saturating_add(1);
            if eps_depth[lhs].is_none_or(|cur| cand_depth < cur) {
                eps_depth[lhs] = Some(cand_depth);
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }

    let mut nt_to_eps = vec![u32::MAX; num_nt];
    let mut nullable_nts = Vec::new();
    for (nt, depth_opt) in eps_depth.iter().enumerate() {
        if depth_opt.is_some() {
            let eps_id = u32::try_from(nullable_nts.len())
                .map_err(|_| capacity_err("GLR epsilon node count exceeds u32"))?;
            nt_to_eps[nt] = eps_id;
            nullable_nts.push(nt);
        }
    }

    let mut eps_nodes = Vec::with_capacity(nullable_nts.len());
    let mut eps_families = Vec::new();
    let mut eps_child_pool = Vec::new();

    for nt in nullable_nts {
        let my_depth = eps_depth[nt].expect("nullable nonterminal must have eps_depth");
        let mut fam_candidates: Vec<(bool, u32, u32)> = Vec::new();

        for &prod_id in &grammar.nonterminals[nt].prods {
            let rhs = &grammar.productions[prod_id as usize].rhs;
            let Some(max_child) = all_nullable_max_depth(rhs, &eps_depth) else {
                continue;
            };
            let strictly_decreasing = rhs
                .iter()
                .all(|sym| matches!(sym, Sym::NonTerm(b) if eps_depth[*b as usize].is_some_and(|d| d < my_depth)));
            let depth = max_child.saturating_add(1);
            fam_candidates.push((!strictly_decreasing, depth, prod_id));
        }

        // Sort so `families[0]` is strictly decreasing in `eps_depth` and therefore acyclic.
        fam_candidates.sort_unstable();

        let families_start = u32::try_from(eps_families.len())
            .map_err(|_| capacity_err("GLR epsilon family count exceeds u32"))?;
        let families_len = u16::try_from(fam_candidates.len())
            .map_err(|_| capacity_err("GLR epsilon families per node exceed u16"))?;

        for (_, _, prod_id) in fam_candidates {
            let rhs = &grammar.productions[prod_id as usize].rhs;
            let children_start = u32::try_from(eps_child_pool.len())
                .map_err(|_| capacity_err("GLR epsilon child pool exceeds u32"))?;
            let children_len = u16::try_from(rhs.len())
                .map_err(|_| capacity_err("GLR epsilon family child count exceeds u16"))?;

            for &sym in rhs {
                let Sym::NonTerm(b) = sym else {
                    unreachable!("all-nullable production contains only nonterminals");
                };
                let child_eps_id = nt_to_eps[b as usize];
                debug_assert_ne!(child_eps_id, u32::MAX);
                eps_child_pool.push(child_eps_id);
            }

            eps_families.push(GlrEpsFamily {
                prod_id,
                children_start,
                children_len,
            });
        }

        eps_nodes.push(GlrEpsNode {
            nt: nt as u32,
            families_start,
            families_len,
        });
    }

    Ok(EpsTables {
        nt_to_eps,
        eps_nodes,
        eps_families,
        eps_child_pool,
    })
}

fn intern_rn_reduction(
    grammar: &BnfGrammar,
    nt_to_eps: &[u32],
    prod_id: u32,
    dot: u16,
    rn_map: &mut FxHashMap<(u32, u16), u32>,
    rn_reductions: &mut Vec<GlrRnReduction>,
    eps_tail_pool: &mut Vec<u32>,
) -> Result<u32, Diagnostics> {
    if let Some(&existing) = rn_map.get(&(prod_id, dot)) {
        return Ok(existing);
    }

    let id = u32::try_from(rn_reductions.len())
        .map_err(|_| capacity_err("GLR reduction count exceeds u32"))?;
    if id > GLR_ACTION_PAYLOAD_MASK {
        return Err(capacity_err(
            "GLR reduction count exceeds 29-bit action payload",
        ));
    }

    let prod = &grammar.productions[prod_id as usize];
    let tail = &prod.rhs[dot as usize..];
    let eps_tail_start = u32::try_from(eps_tail_pool.len())
        .map_err(|_| capacity_err("GLR eps_tail_pool exceeds u32"))?;
    let eps_tail_len =
        u16::try_from(tail.len()).map_err(|_| capacity_err("GLR eps_tail_len exceeds u16"))?;

    for &sym in tail {
        let Sym::NonTerm(b) = sym else {
            unreachable!("right-nulled tail contains only nullable nonterminals");
        };
        let eps_id = nt_to_eps[b as usize];
        debug_assert_ne!(eps_id, u32::MAX);
        eps_tail_pool.push(eps_id);
    }

    rn_reductions.push(GlrRnReduction {
        prod_id,
        lhs: prod.lhs,
        pop_len: dot,
        eps_tail_start,
        eps_tail_len,
    });
    rn_map.insert((prod_id, dot), id);
    Ok(id)
}

fn capacity_err(what: &str) -> Diagnostics {
    let mut diags = Diagnostics::new();
    diags.push(Diagnostic::error(
        "E_GLR_CAPACITY",
        format!("GLR table capacity exceeded: {what}"),
    ));
    diags
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::plan::{EngineKind, EnginePlan, GlrAction, decode_glr_action};
    use crate::span::MemorySourceProvider;

    fn compile_glr(src: &str) -> GlrPlan {
        let compiled = crate::compile_source(
            "test",
            "test.ehwaz",
            src,
            EngineKind::Glr,
            &MemorySourceProvider::new(),
        )
        .unwrap_or_else(|(sm, d)| panic!("GLR compile failed:\n{}", d.render_human(&sm, false)));
        match compiled.engine {
            EnginePlan::Glr(plan) => *plan,
            _ => unreachable!(),
        }
    }

    #[test]
    fn builds_hidden_left_recursion_with_multi_actions() {
        let plan = compile_glr(
            r#"
            use std.ws.WHITESPACE
            skip WHITESPACE
            start s = a s "b" | "x" ;
            a = ;
            "#,
        );
        assert!(plan.num_states > 0);
        assert!(plan.conflict_cell_count() > 0);
        assert!(plan.max_cell_actions() >= 2);
        assert!(!plan.eps_nodes.is_empty());
        assert_eq!(plan.nt_names.len(), plan.num_nonterminals as usize);
        assert_eq!(plan.nt_rules.len(), plan.num_nonterminals as usize);
        assert!(plan.nt_rules.iter().all(Option::is_some));
    }

    #[test]
    fn builds_cyclic_nullable_with_acyclic_primary_family() {
        let plan = compile_glr(
            r#"
            start s = a ;
            a = b ;
            b = a | () ;
            "#,
        );
        // Find eps nodes for `a` and `b`:
        let a_nt = plan.nt_names.iter().position(|n| n == "a").expect("nt `a`");
        let b_nt = plan.nt_names.iter().position(|n| n == "b").expect("nt `b`");
        let eps_a = plan.nt_to_eps[a_nt];
        let eps_b = plan.nt_to_eps[b_nt];
        assert_ne!(eps_a, u32::MAX);
        assert_ne!(eps_b, u32::MAX);

        let node_b = &plan.eps_nodes[eps_b as usize];
        assert_eq!(node_b.families_len, 2);
        // `families[0]` for `b` must be the empty production `b -> ε` (children_len == 0).
        let fam0_b = &plan.eps_families[node_b.families_start as usize];
        assert_eq!(fam0_b.children_len, 0);

        let node_a = &plan.eps_nodes[eps_a as usize];
        assert_eq!(node_a.families_len, 1);
        let fam0_a = &plan.eps_families[node_a.families_start as usize];
        assert_eq!(fam0_a.children_len, 1);
        assert_eq!(plan.eps_child_pool[fam0_a.children_start as usize], eps_b);
    }

    #[test]
    fn builds_right_nulled_chain_reductions() {
        let plan = compile_glr(
            r#"
            start x = "a" b c ;
            b = ;
            c = ;
            "#,
        );
        let x_nt = plan.nt_names.iter().position(|n| n == "x").expect("nt `x`") as u32;
        let b_nt = plan.nt_names.iter().position(|n| n == "b").expect("nt `b`") as u32;
        let c_nt = plan.nt_names.iter().position(|n| n == "c").expect("nt `c`") as u32;
        let eps_b = plan.nt_to_eps[b_nt as usize];
        let eps_c = plan.nt_to_eps[c_nt as usize];

        let x_reds: Vec<&GlrRnReduction> = plan
            .rn_reductions
            .iter()
            .filter(|r| r.lhs == x_nt)
            .collect();
        // Expect reductions for pop_len=1 (tail [b, c]), pop_len=2 (tail [c]), pop_len=3 (tail []).
        let pop1 = x_reds
            .iter()
            .find(|r| r.pop_len == 1)
            .expect("right-nulled pop_len=1");
        assert_eq!(pop1.eps_tail_len, 2);
        let tail1 =
            &plan.eps_tail_pool[pop1.eps_tail_start as usize..pop1.eps_tail_start as usize + 2];
        assert_eq!(tail1, &[eps_b, eps_c]);

        let pop2 = x_reds
            .iter()
            .find(|r| r.pop_len == 2)
            .expect("right-nulled pop_len=2");
        assert_eq!(pop2.eps_tail_len, 1);
        assert_eq!(plan.eps_tail_pool[pop2.eps_tail_start as usize], eps_c);

        let pop3 = x_reds
            .iter()
            .find(|r| r.pop_len == 3)
            .expect("complete pop_len=3");
        assert_eq!(pop3.eps_tail_len, 0);
    }

    #[test]
    fn preserves_ielr_splitting_on_lr1_non_lalr_grammar() {
        let plan = compile_glr(
            r#"
            start s = "a" a "d" | "b" b "d" | "a" b "e" | "b" a "e" ;
            a = "c" ;
            b = "c" ;
            "#,
        );
        assert!(
            plan.num_states > plan.lr0_states,
            "IELR(1) should split LR(0) states"
        );
        assert_eq!(
            plan.conflict_cell_count(),
            0,
            "LR(1) grammar should have zero GLR conflicts over IELR(1)"
        );
    }

    #[test]
    fn start_prod_never_emits_zero_length_reduction() {
        let plan = compile_glr(
            r#"
            start s = "a"? ;
            "#,
        );
        // Production 0 is `__start -> s`: no rn_reduction should reference prod_id == 0.
        assert!(
            plan.rn_reductions.iter().all(|r| r.prod_id != 0),
            "__start must never emit an rn_reduction"
        );
        // State 0 must not have Accept directly; Accept occurs after GOTO(0, s).
        let eof_col = (plan.num_terminals - 1) as u16;
        assert_ne!(plan.action_at(0, eof_col), GlrAction::Accept);
        if let GlrAction::Multi(idx) = plan.action_at(0, eof_col) {
            for &raw in plan.conflict_slice(idx) {
                assert_ne!(decode_glr_action(raw), GlrAction::Accept);
            }
        }
    }
}
