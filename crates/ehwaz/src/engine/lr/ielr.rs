use std::collections::VecDeque;

use fixedbitset::FixedBitSet;
use rustc_hash::{FxHashMap, FxHashSet};

use super::bnf::{BnfGrammar, Sym};
use super::lalr::{
    LalrOutput, LrAutomaton, LrState, build_lalr_with_meta, compute_lookaheads_for_states,
    populate_state_reductions_and_contexts,
};
use super::lr0::{ClosureWorkspace, Lr0Transition, union_changed};

const MAX_ANNOTATIONS_PER_STATE: usize = 256;

#[derive(Debug, Clone, PartialEq, Eq, Hash, PartialOrd, Ord)]
enum Contrib {
    /// Token is spontaneously generated along the path (independent of kernel lookaheads).
    Always,
    /// Sorted kernel item indices in this LR(0) state that propagate the token.
    /// Empty means impossible along this path.
    Kernel(Vec<u16>),
}

impl Contrib {
    fn is_empty(&self) -> bool {
        matches!(self, Contrib::Kernel(ks) if ks.is_empty())
    }

    fn active(&self, state_la: &[FixedBitSet], token: u16) -> bool {
        match self {
            Contrib::Always => true,
            Contrib::Kernel(ks) => ks
                .iter()
                .any(|&k| state_la[k as usize].contains(token as usize)),
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
struct PairAnnotation {
    token: u16,
    c0: Contrib,
    c1: Contrib,
}

impl PairAnnotation {
    fn canonical(token: u16, c0: Contrib, c1: Contrib) -> Option<Self> {
        if c0.is_empty() || c1.is_empty() {
            return None;
        }
        if matches!((&c0, &c1), (Contrib::Always, Contrib::Always)) {
            return None;
        }
        if c0 <= c1 {
            Some(Self { token, c0, c1 })
        } else {
            Some(Self {
                token,
                c0: c1,
                c1: c0,
            })
        }
    }
}

struct SplitState {
    lr0_state: u32,
    la: Vec<FixedBitSet>,
    out_targets: Vec<Option<u32>>,
}

/// Build an IELR(1) automaton (Denny & Malloy) over `grammar`, returning `(automaton, lr0_state_count)`.
///
/// Fast-paths immediately to the LALR(1) automaton when no reduce/reduce inadequacy exists.
pub(super) fn build_ielr_automaton(grammar: &BnfGrammar) -> (LrAutomaton, u32) {
    let LalrOutput {
        lr0,
        kernel_la,
        automaton: lalr_auto,
    } = build_lalr_with_meta(grammar);
    let lr0_count = u32::try_from(lr0.states.len()).expect("LR(0) state count exceeds u32");

    // Fast path: without Yacc-style conflict resolution rules, merging LR(1) states can only
    // introduce reduce/reduce conflicts (not pure shift/reduce conflicts). If no state has a
    // reduce/reduce conflict, LALR(1) already matches full LR(1) capability with zero splitting.
    let inadequate_states: Vec<usize> = lalr_auto
        .states
        .iter()
        .enumerate()
        .filter_map(|(sid, st)| has_reduce_reduce_conflict(&st.reductions).then_some(sid))
        .collect();

    if inadequate_states.is_empty() {
        return (lalr_auto, lr0_count);
    }

    let num_lr0 = lr0.states.len();
    let width = grammar.num_terminals as usize;
    let dummy_bit = width;

    let mut annotations_vec: Vec<Vec<PairAnnotation>> = vec![Vec::new(); num_lr0];
    let mut annotations_set: Vec<FxHashSet<PairAnnotation>> = vec![FxHashSet::default(); num_lr0];
    let mut exact_split = vec![false; num_lr0];
    let mut ann_worklist: VecDeque<(usize, PairAnnotation)> = VecDeque::new();

    // Phase 1a: Seed pairwise annotations at each reduce/reduce inadequate state.
    let mut ws = ClosureWorkspace::new(width + 1);
    for &state_idx in &inadequate_states {
        let base_k = lr0.state_kernel_offsets[state_idx];
        let mut spont_red: FxHashMap<u32, FixedBitSet> = FxHashMap::default();
        let mut prop_red: FxHashMap<u32, Vec<u16>> = FxHashMap::default();

        for (k_offset, &(seed_prod, seed_dot)) in lr0.states[state_idx].kernel.iter().enumerate() {
            let k_u16 = u16::try_from(k_offset).expect("LR(0) kernel size exceeds u16");
            ws.reset();
            ws.add_single_bit((seed_prod, seed_dot), dummy_bit);
            ws.run_closure(grammar, &lr0.nullable, &lr0.first1);

            for (item_idx, &(prod_id, dot)) in ws.keys.iter().enumerate() {
                if dot as usize != grammar.productions[prod_id as usize].rhs.len() {
                    continue;
                }
                let la_set = &ws.sets[item_idx];
                if la_set.contains(dummy_bit) {
                    prop_red.entry(prod_id).or_default().push(k_u16);
                }
                let spont_entry = spont_red
                    .entry(prod_id)
                    .or_insert_with(|| FixedBitSet::with_capacity(width));
                for bit in la_set.ones() {
                    if bit < width {
                        spont_entry.insert(bit);
                    }
                }
            }
        }

        for srcs in prop_red.values_mut() {
            srcs.sort_unstable();
            srcs.dedup();
        }

        let reds = &lalr_auto.states[state_idx].reductions;
        let mut idx = 0usize;
        while idx < reds.len() {
            let col = reds[idx].0;
            let start = idx;
            while idx < reds.len() && reds[idx].0 == col {
                idx += 1;
            }
            if idx - start < 2 {
                continue;
            }
            let conflict_prods = &reds[start..idx];
            for i in 0..conflict_prods.len() {
                let p0 = conflict_prods[i].1;
                let c0 = base_contrib(&spont_red, &prop_red, p0, base_k, &kernel_la, col);
                for &(_, p1) in &conflict_prods[(i + 1)..] {
                    let c1 = base_contrib(&spont_red, &prop_red, p1, base_k, &kernel_la, col);
                    if let Some(ann) = PairAnnotation::canonical(col, c0.clone(), c1) {
                        record_annotation(
                            state_idx,
                            ann,
                            &mut annotations_vec,
                            &mut annotations_set,
                            &mut exact_split,
                            &mut ann_worklist,
                        );
                    }
                }
            }
        }
    }

    // Phase 1b: Pull pairwise annotations backward along LR(0) transitions.
    while let Some((v, ann)) = ann_worklist.pop_front() {
        for &tr_idx in &lr0.states[v].in_transitions {
            let tr = &lr0.transitions[tr_idx];
            let u = tr.from as usize;
            if exact_split[u] {
                continue;
            }
            let u_base_k = lr0.state_kernel_offsets[u];
            let pc0 = pullback_contrib(&ann.c0, tr, u_base_k, &kernel_la, ann.token);
            let pc1 = pullback_contrib(&ann.c1, tr, u_base_k, &kernel_la, ann.token);
            if let Some(new_ann) = PairAnnotation::canonical(ann.token, pc0, pc1) {
                record_annotation(
                    u,
                    new_ann,
                    &mut annotations_vec,
                    &mut annotations_set,
                    &mut exact_split,
                    &mut ann_worklist,
                );
            }
        }
    }

    // Phase 2: Forward annotation-guided state splitting over LR(0) transitions.
    let mut init_la = vec![FixedBitSet::with_capacity(width); lr0.states[0].kernel.len()];
    init_la[0].insert(grammar.eof_col as usize);

    let mut split_states = vec![SplitState {
        lr0_state: 0,
        la: init_la,
        out_targets: vec![None; lr0.states[0].out_transitions.len()],
    }];
    let mut isocores: Vec<Vec<u32>> = vec![Vec::new(); num_lr0];
    isocores[0].push(0);

    let mut worklist = VecDeque::from([0u32]);
    let mut in_worklist = vec![true];

    while let Some(p) = worklist.pop_front() {
        in_worklist[p as usize] = false;
        let u = split_states[p as usize].lr0_state as usize;
        let num_out = lr0.states[u].out_transitions.len();

        for slot in 0..num_out {
            let tr_idx = lr0.states[u].out_transitions[slot];
            let tr = &lr0.transitions[tr_idx];
            let v = tr.to as usize;

            let mut cand_la = tr.spont.clone();
            for (m, src_ks) in tr.prop_sources.iter().enumerate() {
                for &k in src_ks {
                    cand_la[m].union_with(&split_states[p as usize].la[k as usize]);
                }
            }

            let anns = &annotations_vec[v];
            let exact = exact_split[v];

            let compatible_existing = split_states[p as usize].out_targets[slot]
                .filter(|&prev_q| {
                    is_compatible(&split_states[prev_q as usize].la, &cand_la, anns, exact)
                })
                .or_else(|| {
                    isocores[v].iter().copied().find(|&q| {
                        is_compatible(&split_states[q as usize].la, &cand_la, anns, exact)
                    })
                });

            if let Some(q) = compatible_existing {
                split_states[p as usize].out_targets[slot] = Some(q);
                let mut changed = false;
                for (dst, src) in split_states[q as usize].la.iter_mut().zip(&cand_la) {
                    if union_changed(dst, src) {
                        changed = true;
                    }
                }
                if changed && !in_worklist[q as usize] {
                    in_worklist[q as usize] = true;
                    worklist.push_back(q);
                }
            } else {
                let new_q =
                    u32::try_from(split_states.len()).expect("IELR split state count exceeds u32");
                split_states.push(SplitState {
                    lr0_state: v as u32,
                    la: cand_la,
                    out_targets: vec![None; lr0.states[v].out_transitions.len()],
                });
                isocores[v].push(new_q);
                split_states[p as usize].out_targets[slot] = Some(new_q);
                in_worklist.push(true);
                worklist.push_back(new_q);
            }
        }
    }

    // Phase 3: Compact reachable split states from state 0 and recompute exact lookaheads.
    let mut old_to_new: Vec<Option<u32>> = vec![None; split_states.len()];
    let mut order: Vec<u32> = Vec::new();
    old_to_new[0] = Some(0);
    order.push(0);

    let mut bfs_idx = 0usize;
    while bfs_idx < order.len() {
        let old_s = order[bfs_idx] as usize;
        bfs_idx += 1;
        for &opt_target in &split_states[old_s].out_targets {
            let old_t = opt_target.expect("reachable split state transition must be assigned");
            if old_to_new[old_t as usize].is_none() {
                let new_id = u32::try_from(order.len()).expect("IELR state count exceeds u32");
                old_to_new[old_t as usize] = Some(new_id);
                order.push(old_t);
            }
        }
    }

    let mut final_states = Vec::with_capacity(order.len());
    for &old_s in &order {
        let lr0_idx = split_states[old_s as usize].lr0_state as usize;
        let lr0_st = &lr0.states[lr0_idx];
        let mut term_shifts = Vec::with_capacity(lr0_st.term_shifts.len());
        let mut nt_gotos = Vec::with_capacity(lr0_st.nt_gotos.len());

        for (slot, &tr_idx) in lr0_st.out_transitions.iter().enumerate() {
            let old_t = split_states[old_s as usize].out_targets[slot]
                .expect("reachable split state transition must be assigned");
            let new_t = old_to_new[old_t as usize].expect("target split state must be reachable");
            match lr0.transitions[tr_idx].sym {
                Sym::Term(t) => term_shifts.push((t, new_t)),
                Sym::NonTerm(nt) => nt_gotos.push((nt, new_t)),
            }
        }

        final_states.push(LrState {
            kernel: lr0_st.kernel.clone(),
            term_shifts,
            nt_gotos,
            reductions: Vec::new(),
            context_rules: Vec::new(),
        });
    }

    let (offsets, mut final_la) =
        compute_lookaheads_for_states(grammar, &lr0.nullable, &lr0.first1, &final_states);
    populate_state_reductions_and_contexts(
        grammar,
        &lr0.nullable,
        &lr0.first1,
        &mut final_states,
        &offsets,
        &mut final_la,
    );

    (
        LrAutomaton {
            states: final_states,
        },
        lr0_count,
    )
}

fn has_reduce_reduce_conflict(reductions: &[(u16, u32)]) -> bool {
    let mut i = 0usize;
    while i + 1 < reductions.len() {
        if reductions[i].0 == reductions[i + 1].0 {
            return true;
        }
        i += 1;
    }
    false
}

fn base_contrib(
    spont_red: &FxHashMap<u32, FixedBitSet>,
    prop_red: &FxHashMap<u32, Vec<u16>>,
    prod_id: u32,
    base_k: usize,
    kernel_la: &[FixedBitSet],
    col: u16,
) -> Contrib {
    if spont_red
        .get(&prod_id)
        .is_some_and(|set| set.contains(col as usize))
    {
        return Contrib::Always;
    }
    let ks = prop_red
        .get(&prod_id)
        .map(|srcs| {
            srcs.iter()
                .copied()
                .filter(|&k| kernel_la[base_k + k as usize].contains(col as usize))
                .collect()
        })
        .unwrap_or_default();
    Contrib::Kernel(ks)
}

fn record_annotation(
    state: usize,
    ann: PairAnnotation,
    annotations_vec: &mut [Vec<PairAnnotation>],
    annotations_set: &mut [FxHashSet<PairAnnotation>],
    exact_split: &mut [bool],
    worklist: &mut VecDeque<(usize, PairAnnotation)>,
) {
    if exact_split[state] {
        return;
    }
    if annotations_set[state].insert(ann.clone()) {
        if annotations_vec[state].len() >= MAX_ANNOTATIONS_PER_STATE {
            exact_split[state] = true;
        } else {
            annotations_vec[state].push(ann.clone());
            worklist.push_back((state, ann));
        }
    }
}

fn pullback_contrib(
    c: &Contrib,
    tr: &Lr0Transition,
    u_base_k: usize,
    kernel_la: &[FixedBitSet],
    token: u16,
) -> Contrib {
    match c {
        Contrib::Always => Contrib::Always,
        Contrib::Kernel(target_ks) => {
            let tok = token as usize;
            let mut src_ks = Vec::new();
            for &m in target_ks {
                let m_idx = m as usize;
                if tr.spont[m_idx].contains(tok) {
                    return Contrib::Always;
                }
                for &k in &tr.prop_sources[m_idx] {
                    if kernel_la[u_base_k + k as usize].contains(tok) {
                        src_ks.push(k);
                    }
                }
            }
            src_ks.sort_unstable();
            src_ks.dedup();
            Contrib::Kernel(src_ks)
        }
    }
}

fn is_compatible(
    existing: &[FixedBitSet],
    cand: &[FixedBitSet],
    anns: &[PairAnnotation],
    exact: bool,
) -> bool {
    if exact {
        return existing == cand;
    }
    for ann in anns {
        let a0 = ann.c0.active(existing, ann.token);
        let a1 = ann.c1.active(existing, ann.token);
        let b0 = ann.c0.active(cand, ann.token);
        let b1 = ann.c1.active(cand, ann.token);
        let merged_conflict = (a0 || b0) && (a1 || b1);
        if merged_conflict && !(a0 && a1 && b0 && b1) {
            return false;
        }
    }
    true
}
