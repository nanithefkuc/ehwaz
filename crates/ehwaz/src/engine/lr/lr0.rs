use std::collections::{BTreeMap, VecDeque};

use fixedbitset::FixedBitSet;
use rustc_hash::FxHashMap;

use super::bnf::{BnfGrammar, Sym};

#[derive(Debug, Clone)]
pub(super) struct Lr0State {
    pub kernel: Vec<(u32, u16)>,
    pub term_shifts: Vec<(u32, u32)>,
    pub nt_gotos: Vec<(u32, u32)>,
    /// Outgoing transition indices into `Lr0Automaton::transitions` (`term_shifts` then `nt_gotos`).
    pub out_transitions: Vec<usize>,
    /// Incoming transition indices into `Lr0Automaton::transitions`.
    pub in_transitions: Vec<usize>,
}

#[derive(Debug, Clone)]
pub(super) struct Lr0Transition {
    pub from: u32,
    pub sym: Sym,
    pub to: u32,
    /// Length = `states[to].kernel.len()`. Spontaneous terminals generated onto each target kernel item.
    pub spont: Vec<FixedBitSet>,
    /// Length = `states[to].kernel.len()`. Sorted deduplicated source kernel item indices `k` in `from`
    /// that propagate lookaheads to `to.kernel[m]`.
    pub prop_sources: Vec<Vec<u16>>,
}

#[derive(Debug, Clone)]
pub(super) struct Lr0Automaton {
    pub nullable: FixedBitSet,
    pub first1: Vec<FixedBitSet>,
    pub states: Vec<Lr0State>,
    pub state_kernel_offsets: Vec<usize>,
    pub total_kernels: usize,
    pub transitions: Vec<Lr0Transition>,
}

pub(super) fn compute_nullable_and_first1(
    grammar: &BnfGrammar,
    width: usize,
) -> (FixedBitSet, Vec<FixedBitSet>) {
    let num_nt = grammar.nonterminals.len();
    let mut nullable = FixedBitSet::with_capacity(num_nt);

    loop {
        let mut changed = false;
        for prod in &grammar.productions {
            let lhs = prod.lhs as usize;
            if nullable.contains(lhs) {
                continue;
            }
            let all_nullable = prod
                .rhs
                .iter()
                .all(|sym| matches!(sym, Sym::NonTerm(b) if nullable.contains(*b as usize)));
            if all_nullable {
                nullable.insert(lhs);
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }

    let mut first1 = vec![FixedBitSet::with_capacity(width); num_nt];
    loop {
        let mut changed = false;
        for prod in &grammar.productions {
            let lhs = prod.lhs as usize;
            for &sym in &prod.rhs {
                match sym {
                    Sym::Term(t) => {
                        let bit = t as usize;
                        if !first1[lhs].contains(bit) {
                            first1[lhs].insert(bit);
                            changed = true;
                        }
                        break;
                    }
                    Sym::NonTerm(b) => {
                        let b_idx = b as usize;
                        if lhs != b_idx {
                            let (left, right) = if lhs < b_idx {
                                let (lo, hi) = first1.split_at_mut(b_idx);
                                (&mut lo[lhs], &hi[0])
                            } else {
                                let (lo, hi) = first1.split_at_mut(lhs);
                                (&mut hi[0], &lo[b_idx])
                            };
                            if union_changed(left, right) {
                                changed = true;
                            }
                        }
                        if !nullable.contains(b_idx) {
                            break;
                        }
                    }
                }
            }
        }
        if !changed {
            break;
        }
    }

    (nullable, first1)
}

pub(super) fn first_of_seq(
    seq: &[Sym],
    extra: Option<&FixedBitSet>,
    nullable: &FixedBitSet,
    first1: &[FixedBitSet],
    out: &mut FixedBitSet,
) {
    out.clear();
    for &sym in seq {
        match sym {
            Sym::Term(t) => {
                out.insert(t as usize);
                return;
            }
            Sym::NonTerm(b) => {
                out.union_with(&first1[b as usize]);
                if !nullable.contains(b as usize) {
                    return;
                }
            }
        }
    }
    if let Some(tail) = extra {
        out.union_with(tail);
    }
}

pub(super) struct ClosureWorkspace {
    width: usize,
    item_to_idx: FxHashMap<(u32, u16), usize>,
    pub keys: Vec<(u32, u16)>,
    pub sets: Vec<FixedBitSet>,
    worklist: VecDeque<usize>,
    in_worklist: Vec<bool>,
    scratch_set: FixedBitSet,
    scratch_follow: FixedBitSet,
}

impl ClosureWorkspace {
    pub(super) fn new(width: usize) -> Self {
        Self {
            width,
            item_to_idx: FxHashMap::default(),
            keys: Vec::new(),
            sets: Vec::new(),
            worklist: VecDeque::new(),
            in_worklist: Vec::new(),
            scratch_set: FixedBitSet::with_capacity(width),
            scratch_follow: FixedBitSet::with_capacity(width),
        }
    }

    pub(super) fn reset(&mut self) {
        self.item_to_idx.clear();
        self.keys.clear();
        self.sets.clear();
        self.worklist.clear();
        self.in_worklist.clear();
    }

    pub(super) fn add_bits(&mut self, item: (u32, u16), bits: &FixedBitSet) {
        if let Some(&idx) = self.item_to_idx.get(&item) {
            if union_changed(&mut self.sets[idx], bits) && !self.in_worklist[idx] {
                self.in_worklist[idx] = true;
                self.worklist.push_back(idx);
            }
        } else {
            let idx = self.keys.len();
            self.item_to_idx.insert(item, idx);
            self.keys.push(item);
            let mut bs = FixedBitSet::with_capacity(self.width);
            bs.union_with(bits);
            self.sets.push(bs);
            self.in_worklist.push(true);
            self.worklist.push_back(idx);
        }
    }

    pub(super) fn add_single_bit(&mut self, item: (u32, u16), bit: usize) {
        let idx = self.keys.len();
        self.item_to_idx.insert(item, idx);
        self.keys.push(item);
        let mut bs = FixedBitSet::with_capacity(self.width);
        bs.insert(bit);
        self.sets.push(bs);
        self.in_worklist.push(true);
        self.worklist.push_back(idx);
    }

    pub(super) fn run_closure(
        &mut self,
        grammar: &BnfGrammar,
        nullable: &FixedBitSet,
        first1: &[FixedBitSet],
    ) {
        while let Some(item_idx) = self.worklist.pop_front() {
            self.in_worklist[item_idx] = false;
            let (prod_id, dot) = self.keys[item_idx];
            let rhs = &grammar.productions[prod_id as usize].rhs;
            let Some(&Sym::NonTerm(b)) = rhs.get(dot as usize) else {
                continue;
            };
            let tail = &rhs[dot as usize + 1..];
            self.scratch_set.clone_from(&self.sets[item_idx]);
            first_of_seq(
                tail,
                Some(&self.scratch_set),
                nullable,
                first1,
                &mut self.scratch_follow,
            );

            for &q in &grammar.nonterminals[b as usize].prods {
                let target_item = (q, 0u16);
                if let Some(&q_idx) = self.item_to_idx.get(&target_item) {
                    if union_changed(&mut self.sets[q_idx], &self.scratch_follow)
                        && !self.in_worklist[q_idx]
                    {
                        self.in_worklist[q_idx] = true;
                        self.worklist.push_back(q_idx);
                    }
                } else {
                    let q_idx = self.keys.len();
                    self.item_to_idx.insert(target_item, q_idx);
                    self.keys.push(target_item);
                    let mut bs = FixedBitSet::with_capacity(self.width);
                    bs.union_with(&self.scratch_follow);
                    self.sets.push(bs);
                    self.in_worklist.push(true);
                    self.worklist.push_back(q_idx);
                }
            }
        }
    }

    /// Right-nulled closure for RNGLR state reductions: only the augmented start
    /// production (`prod_id == 0`, which emits `Accept` at `dot == 1` rather than an
    /// RN reduction at `dot == 0`) propagates its inherited lookaheads across a
    /// nullable suffix. All other items propagate only spontaneous `FIRST(tail)`
    /// tokens into closed items so that right-nulled reductions do not collide with
    /// redundant `pop = 0` reductions on the parent's lookahead.
    pub(super) fn run_closure_rn(
        &mut self,
        grammar: &BnfGrammar,
        nullable: &FixedBitSet,
        first1: &[FixedBitSet],
    ) {
        while let Some(item_idx) = self.worklist.pop_front() {
            self.in_worklist[item_idx] = false;
            let (prod_id, dot) = self.keys[item_idx];
            let rhs = &grammar.productions[prod_id as usize].rhs;
            let Some(&Sym::NonTerm(b)) = rhs.get(dot as usize) else {
                continue;
            };
            let tail = &rhs[dot as usize + 1..];
            let inherited = if prod_id == 0 {
                self.scratch_set.clone_from(&self.sets[item_idx]);
                Some(&self.scratch_set)
            } else {
                None
            };
            first_of_seq(tail, inherited, nullable, first1, &mut self.scratch_follow);

            for &q in &grammar.nonterminals[b as usize].prods {
                let target_item = (q, 0u16);
                if let Some(&q_idx) = self.item_to_idx.get(&target_item) {
                    if union_changed(&mut self.sets[q_idx], &self.scratch_follow)
                        && !self.in_worklist[q_idx]
                    {
                        self.in_worklist[q_idx] = true;
                        self.worklist.push_back(q_idx);
                    }
                } else {
                    let q_idx = self.keys.len();
                    self.item_to_idx.insert(target_item, q_idx);
                    self.keys.push(target_item);
                    let mut bs = FixedBitSet::with_capacity(self.width);
                    bs.union_with(&self.scratch_follow);
                    self.sets.push(bs);
                    self.in_worklist.push(true);
                    self.worklist.push_back(q_idx);
                }
            }
        }
    }
}

pub(super) fn build_lr0_with_transfers(grammar: &BnfGrammar) -> Lr0Automaton {
    let width = grammar.num_terminals as usize;
    let (nullable, first1) = compute_nullable_and_first1(grammar, width);

    let num_nt = grammar.nonterminals.len();
    let mut states: Vec<Lr0State> = Vec::new();
    let mut kernel_map: FxHashMap<Vec<(u32, u16)>, u32> = FxHashMap::default();
    let mut queue: VecDeque<u32> = VecDeque::new();

    let init_kernel = vec![(0u32, 0u16)];
    kernel_map.insert(init_kernel.clone(), 0);
    states.push(Lr0State {
        kernel: init_kernel,
        term_shifts: Vec::new(),
        nt_gotos: Vec::new(),
        out_transitions: Vec::new(),
        in_transitions: Vec::new(),
    });
    queue.push_back(0);

    let mut closure_items: Vec<(u32, u16)> = Vec::new();
    let mut added_nts = FixedBitSet::with_capacity(num_nt);
    let mut grouped: BTreeMap<Sym, Vec<(u32, u16)>> = BTreeMap::new();

    while let Some(state_id) = queue.pop_front() {
        closure_items.clear();
        closure_items.extend_from_slice(&states[state_id as usize].kernel);
        added_nts.clear();

        let mut idx = 0;
        while idx < closure_items.len() {
            let (prod_id, dot) = closure_items[idx];
            idx += 1;
            if let Some(&Sym::NonTerm(b)) =
                grammar.productions[prod_id as usize].rhs.get(dot as usize)
            {
                let b_idx = b as usize;
                if !added_nts.contains(b_idx) {
                    added_nts.insert(b_idx);
                    for &p in &grammar.nonterminals[b_idx].prods {
                        closure_items.push((p, 0));
                    }
                }
            }
        }

        grouped.clear();
        for &(prod_id, dot) in &closure_items {
            if let Some(&sym) = grammar.productions[prod_id as usize].rhs.get(dot as usize) {
                grouped.entry(sym).or_default().push((prod_id, dot + 1));
            }
        }

        let mut term_shifts = Vec::new();
        let mut nt_gotos = Vec::new();

        for (sym, mut next_kernel) in std::mem::take(&mut grouped) {
            next_kernel.sort_unstable();
            next_kernel.dedup();
            let target_id = if let Some(&existing) = kernel_map.get(&next_kernel) {
                existing
            } else {
                let new_id = u32::try_from(states.len()).expect("LR state count exceeds u32");
                kernel_map.insert(next_kernel.clone(), new_id);
                states.push(Lr0State {
                    kernel: next_kernel,
                    term_shifts: Vec::new(),
                    nt_gotos: Vec::new(),
                    out_transitions: Vec::new(),
                    in_transitions: Vec::new(),
                });
                queue.push_back(new_id);
                new_id
            };
            match sym {
                Sym::Term(t) => term_shifts.push((t, target_id)),
                Sym::NonTerm(nt) => nt_gotos.push((nt, target_id)),
            }
        }

        // `grouped` is BTreeMap<Sym, _>, so `term_shifts` and `nt_gotos` are already sorted.
        states[state_id as usize].term_shifts = term_shifts;
        states[state_id as usize].nt_gotos = nt_gotos;
    }

    let mut state_kernel_offsets = Vec::with_capacity(states.len());
    let mut total_kernels = 0usize;
    for st in &states {
        state_kernel_offsets.push(total_kernels);
        total_kernels += st.kernel.len();
    }

    // Build explicit transitions (`term_shifts` then `nt_gotos`) and incoming/outgoing edges.
    let mut transitions = Vec::new();
    for from_idx in 0..states.len() {
        let from = from_idx as u32;
        let term_shifts = states[from_idx].term_shifts.clone();
        let nt_gotos = states[from_idx].nt_gotos.clone();

        for (t, to) in term_shifts {
            let target_k_len = states[to as usize].kernel.len();
            let tr_idx = transitions.len();
            transitions.push(Lr0Transition {
                from,
                sym: Sym::Term(t),
                to,
                spont: vec![FixedBitSet::with_capacity(width); target_k_len],
                prop_sources: vec![Vec::new(); target_k_len],
            });
            states[from_idx].out_transitions.push(tr_idx);
            states[to as usize].in_transitions.push(tr_idx);
        }

        for (nt, to) in nt_gotos {
            let target_k_len = states[to as usize].kernel.len();
            let tr_idx = transitions.len();
            transitions.push(Lr0Transition {
                from,
                sym: Sym::NonTerm(nt),
                to,
                spont: vec![FixedBitSet::with_capacity(width); target_k_len],
                prop_sources: vec![Vec::new(); target_k_len],
            });
            states[from_idx].out_transitions.push(tr_idx);
            states[to as usize].in_transitions.push(tr_idx);
        }
    }

    // Compute per-transition spontaneous and propagated lookahead transfers (Dragon Book Alg. 4.62).
    let dummy_bit = width;
    let mut ws = ClosureWorkspace::new(width + 1);

    for state in &states {
        for (k_offset, &(seed_prod, seed_dot)) in state.kernel.iter().enumerate() {
            let k_u16 = u16::try_from(k_offset).expect("LR(0) kernel size exceeds u16");
            let rhs = &grammar.productions[seed_prod as usize].rhs;
            let Some(&next_sym) = rhs.get(seed_dot as usize) else {
                continue;
            };

            if let Sym::Term(t) = next_sym {
                let tr_idx = lookup_out_transition(state, Sym::Term(t));
                let target_state = transitions[tr_idx].to as usize;
                let target_k_idx = states[target_state]
                    .kernel
                    .binary_search(&(seed_prod, seed_dot + 1))
                    .expect("shifted item must exist in target kernel");
                transitions[tr_idx].prop_sources[target_k_idx].push(k_u16);
                continue;
            }

            ws.reset();
            ws.add_single_bit((seed_prod, seed_dot), dummy_bit);
            ws.run_closure(grammar, &nullable, &first1);

            for (item_idx, &(prod_id, dot)) in ws.keys.iter().enumerate() {
                let Some(&sym) = grammar.productions[prod_id as usize].rhs.get(dot as usize) else {
                    continue;
                };
                let tr_idx = lookup_out_transition(state, sym);
                let target_state = transitions[tr_idx].to as usize;
                let target_k_idx = states[target_state]
                    .kernel
                    .binary_search(&(prod_id, dot + 1))
                    .expect("goto item must exist in target kernel");

                let la_set = &ws.sets[item_idx];
                if la_set.contains(dummy_bit) {
                    transitions[tr_idx].prop_sources[target_k_idx].push(k_u16);
                }
                for bit in la_set.ones() {
                    if bit < width {
                        transitions[tr_idx].spont[target_k_idx].insert(bit);
                    }
                }
            }
        }
    }

    for tr in &mut transitions {
        for srcs in &mut tr.prop_sources {
            srcs.sort_unstable();
            srcs.dedup();
        }
    }

    Lr0Automaton {
        nullable,
        first1,
        states,
        state_kernel_offsets,
        total_kernels,
        transitions,
    }
}

#[inline]
fn lookup_out_transition(state: &Lr0State, sym: Sym) -> usize {
    match sym {
        Sym::Term(t) => {
            let pos = state
                .term_shifts
                .binary_search_by_key(&t, |&(x, _)| x)
                .expect("terminal transition must exist");
            state.out_transitions[pos]
        }
        Sym::NonTerm(nt) => {
            let pos = state
                .nt_gotos
                .binary_search_by_key(&nt, |&(x, _)| x)
                .expect("nonterminal goto transition must exist");
            state.out_transitions[state.term_shifts.len() + pos]
        }
    }
}

#[inline]
pub(super) fn lookup_term_shift(shifts: &[(u32, u32)], term: u32) -> u32 {
    let idx = shifts
        .binary_search_by_key(&term, |&(t, _)| t)
        .expect("terminal transition must exist");
    shifts[idx].1
}

#[inline]
pub(super) fn lookup_nt_goto(gotos: &[(u32, u32)], nt: u32) -> u32 {
    let idx = gotos
        .binary_search_by_key(&nt, |&(n, _)| n)
        .expect("nonterminal goto transition must exist");
    gotos[idx].1
}

#[inline]
pub(super) fn union_changed(dst: &mut FixedBitSet, src: &FixedBitSet) -> bool {
    let mut changed = false;
    for (d, &s) in dst.as_mut_slice().iter_mut().zip(src.as_slice()) {
        let before = *d;
        let after = before | s;
        if after != before {
            *d = after;
            changed = true;
        }
    }
    changed
}
