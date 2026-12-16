use std::collections::VecDeque;

use fixedbitset::FixedBitSet;
use rustc_hash::FxHashSet;

use super::bnf::{BnfGrammar, Sym};
use super::lr0::{
    ClosureWorkspace, Lr0Automaton, build_lr0_with_transfers, lookup_nt_goto, lookup_term_shift,
    union_changed,
};
use crate::arena::RuleId;

#[derive(Debug, Clone)]
pub(super) struct LrState {
    pub kernel: Vec<(u32, u16)>,
    pub term_shifts: Vec<(u32, u32)>,
    pub nt_gotos: Vec<(u32, u32)>,
    /// Sorted, deduplicated `(term_col, prod_id)` pairs.
    pub reductions: Vec<(u16, u32)>,
    pub context_rules: Vec<RuleId>,
}

#[derive(Debug, Clone)]
pub(super) struct LrAutomaton {
    pub states: Vec<LrState>,
}

pub(super) struct LalrOutput {
    pub lr0: Lr0Automaton,
    pub kernel_la: Vec<FixedBitSet>,
    pub automaton: LrAutomaton,
}

/// Build the LALR(1) automaton directly on LR(0) kernels without constructing
/// the canonical LR(1) state graph first.
pub(super) fn build_lalr_automaton(grammar: &BnfGrammar) -> LrAutomaton {
    build_lalr_with_meta(grammar).automaton
}

/// Build the LALR(1) automaton while also retaining the underlying LR(0) transfer
/// graph and per-kernel lookahead sets for IELR(1).
pub(super) fn build_lalr_with_meta(grammar: &BnfGrammar) -> LalrOutput {
    let lr0 = build_lr0_with_transfers(grammar);
    let width = grammar.num_terminals as usize;

    let mut spont = vec![FixedBitSet::with_capacity(width); lr0.total_kernels];
    // Initial LR(1) item: [__start -> . start_rule, $]
    spont[0].insert(grammar.eof_col as usize);

    let mut prop_edges: Vec<Vec<usize>> = vec![Vec::new(); lr0.total_kernels];
    for tr in &lr0.transitions {
        let from_base = lr0.state_kernel_offsets[tr.from as usize];
        let to_base = lr0.state_kernel_offsets[tr.to as usize];
        for (m, src_ks) in tr.prop_sources.iter().enumerate() {
            let target_k_id = to_base + m;
            spont[target_k_id].union_with(&tr.spont[m]);
            for &k in src_ks {
                prop_edges[from_base + k as usize].push(target_k_id);
            }
        }
    }
    for edges in &mut prop_edges {
        edges.sort_unstable();
        edges.dedup();
    }

    let mut kernel_la = propagate_lookaheads(lr0.total_kernels, width, spont, &prop_edges);

    let mut states: Vec<LrState> = lr0
        .states
        .iter()
        .map(|st| LrState {
            kernel: st.kernel.clone(),
            term_shifts: st.term_shifts.clone(),
            nt_gotos: st.nt_gotos.clone(),
            reductions: Vec::new(),
            context_rules: Vec::new(),
        })
        .collect();

    populate_state_reductions_and_contexts(
        grammar,
        &lr0.nullable,
        &lr0.first1,
        &mut states,
        &lr0.state_kernel_offsets,
        &mut kernel_la,
    );

    LalrOutput {
        lr0,
        kernel_la,
        automaton: LrAutomaton { states },
    }
}

/// Compute exact LALR(1) kernel lookaheads over an arbitrary split state graph `states`
/// using Dragon Book Alg. 4.62 / 4.63.
pub(super) fn compute_lookaheads_for_states(
    grammar: &BnfGrammar,
    nullable: &FixedBitSet,
    first1: &[FixedBitSet],
    states: &[LrState],
) -> (Vec<usize>, Vec<FixedBitSet>) {
    let mut offsets = Vec::with_capacity(states.len());
    let mut total_kernels = 0usize;
    for st in states {
        offsets.push(total_kernels);
        total_kernels += st.kernel.len();
    }

    let width = grammar.num_terminals as usize;
    let dummy_bit = width;

    let mut spont = vec![FixedBitSet::with_capacity(width); total_kernels];
    spont[0].insert(grammar.eof_col as usize);

    let mut prop_edges: Vec<Vec<usize>> = vec![Vec::new(); total_kernels];
    let mut ws = ClosureWorkspace::new(width + 1);

    for (state_idx, state) in states.iter().enumerate() {
        let base_k = offsets[state_idx];
        for (k_offset, &(seed_prod, seed_dot)) in state.kernel.iter().enumerate() {
            let k_id = base_k + k_offset;
            let rhs = &grammar.productions[seed_prod as usize].rhs;
            let Some(&next_sym) = rhs.get(seed_dot as usize) else {
                continue;
            };

            if let Sym::Term(t) = next_sym {
                let target_state = lookup_term_shift(&state.term_shifts, t);
                let target_k_idx = states[target_state as usize]
                    .kernel
                    .binary_search(&(seed_prod, seed_dot + 1))
                    .expect("shifted item must exist in target kernel");
                let target_k_id = offsets[target_state as usize] + target_k_idx;
                prop_edges[k_id].push(target_k_id);
                continue;
            }

            ws.reset();
            ws.add_single_bit((seed_prod, seed_dot), dummy_bit);
            ws.run_closure(grammar, nullable, first1);

            for (item_idx, &(prod_id, dot)) in ws.keys.iter().enumerate() {
                let Some(&sym) = grammar.productions[prod_id as usize].rhs.get(dot as usize) else {
                    continue;
                };
                let target_state = match sym {
                    Sym::Term(t) => lookup_term_shift(&state.term_shifts, t),
                    Sym::NonTerm(nt) => lookup_nt_goto(&state.nt_gotos, nt),
                };
                let target_k_idx = states[target_state as usize]
                    .kernel
                    .binary_search(&(prod_id, dot + 1))
                    .expect("goto item must exist in target kernel");
                let target_k_id = offsets[target_state as usize] + target_k_idx;

                let la_set = &ws.sets[item_idx];
                if la_set.contains(dummy_bit) {
                    prop_edges[k_id].push(target_k_id);
                }
                for bit in la_set.ones() {
                    if bit < width {
                        spont[target_k_id].insert(bit);
                    }
                }
            }
        }
    }

    for edges in &mut prop_edges {
        edges.sort_unstable();
        edges.dedup();
    }

    let la = propagate_lookaheads(total_kernels, width, spont, &prop_edges);
    (offsets, la)
}

fn propagate_lookaheads(
    total_kernels: usize,
    width: usize,
    mut la: Vec<FixedBitSet>,
    prop_edges: &[Vec<usize>],
) -> Vec<FixedBitSet> {
    let mut queue = VecDeque::new();
    let mut in_queue = FixedBitSet::with_capacity(total_kernels);
    for (k_id, set) in la.iter().enumerate() {
        if !set.is_clear() {
            in_queue.insert(k_id);
            queue.push_back(k_id);
        }
    }

    let mut scratch = FixedBitSet::with_capacity(width);
    while let Some(k_id) = queue.pop_front() {
        in_queue.set(k_id, false);
        scratch.clone_from(&la[k_id]);
        for &target in &prop_edges[k_id] {
            if target == k_id {
                continue;
            }
            if union_changed(&mut la[target], &scratch) && !in_queue.contains(target) {
                in_queue.insert(target);
                queue.push_back(target);
            }
        }
    }

    la
}

pub(super) fn populate_state_reductions_and_contexts(
    grammar: &BnfGrammar,
    nullable: &FixedBitSet,
    first1: &[FixedBitSet],
    states: &mut [LrState],
    state_kernel_offsets: &[usize],
    la: &mut [FixedBitSet],
) {
    let width = grammar.num_terminals as usize;
    let mut ws = ClosureWorkspace::new(width);
    let mut seen_rules: FxHashSet<RuleId> = FxHashSet::default();
    let mut sorted_items: Vec<(u32, u16)> = Vec::new();

    for (state_idx, state) in states.iter_mut().enumerate() {
        let base_k = state_kernel_offsets[state_idx];
        ws.reset();
        for (k_offset, &item) in state.kernel.iter().enumerate() {
            ws.add_bits(item, &la[base_k + k_offset]);
        }
        ws.run_closure(grammar, nullable, first1);

        let mut reductions = Vec::new();
        for (item_idx, &(prod_id, dot)) in ws.keys.iter().enumerate() {
            if dot as usize == grammar.productions[prod_id as usize].rhs.len() {
                for bit in ws.sets[item_idx].ones() {
                    let col = u16::try_from(bit).expect("terminal column exceeds u16");
                    reductions.push((col, prod_id));
                }
            }
        }
        reductions.sort_unstable();
        reductions.dedup();
        state.reductions = reductions;

        // Collect deduplicated `source_rule`s deterministically (kernel first, then closure).
        seen_rules.clear();
        let mut contexts = Vec::new();
        for &(prod_id, _) in &state.kernel {
            if let Some(rid) = grammar.productions[prod_id as usize].source_rule
                && seen_rules.insert(rid)
            {
                contexts.push(rid);
            }
        }
        sorted_items.clear();
        sorted_items.extend_from_slice(&ws.keys);
        sorted_items.sort_unstable();
        for &(prod_id, _) in &sorted_items {
            if let Some(rid) = grammar.productions[prod_id as usize].source_rule
                && seen_rules.insert(rid)
            {
                contexts.push(rid);
            }
        }
        state.context_rules = contexts;
    }
}
