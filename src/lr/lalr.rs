//! LALR(1) state merging.
//!
//! Constructed from the canonical LR(1) collection produced by
//! [`super::items`]. LALR(1) merges LR(1) states that share the same LR(0)
//! core (the set of (production, dot) pairs, ignoring lookaheads), unioning
//! their lookahead sets. This shrinks the state count dramatically while
//! introducing at most reduce/reduce conflicts (shift/reduce conflicts that
//! exist in LR(1) are preserved, not created).
//!
//! After merging, [`MergedStates`] is a re-numbered collection where each
//! state is the union of all LR(1) states with the same core, and goto
//! transitions are rebuilt to point at merged states.

use super::bnf::BnfGrammar;
use super::items::LrItemSets;
use super::LrSymbol;
use std::collections::{BTreeMap, BTreeSet};

/// The LR(0) core of an item set: the set of (production, dot) pairs,
/// ignoring lookaheads. Two item sets with the same core are merged under
/// LALR.
#[derive(Debug, Clone, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct Core {
    pub items: BTreeSet<(usize, usize)>, // (production, dot)
}

impl Core {
    /// Compute the core of an LR(1) item set (drop the lookaheads).
    pub fn from_item_set(set: &super::items::ItemSet) -> Self {
        Self {
            items: set
                .items
                .iter()
                .map(|i| (i.production, i.dot))
                .collect(),
        }
    }
}

/// A merged LALR state: an LR(0) core with the union of all lookaheads from
/// the LR(1) states that shared that core.
#[derive(Debug, Clone)]
pub struct MergedState {
    /// Maps (production, dot) -> set of lookaheads found across all merged
    /// LR(1) states.
    pub items: BTreeMap<(usize, usize), BTreeSet<LrSymbol>>,
}

impl MergedState {
    pub fn new() -> Self {
        Self {
            items: BTreeMap::new(),
        }
    }

    pub fn from_item_set(set: &super::items::ItemSet) -> Self {
        let mut s = Self::new();
        for item in &set.items {
            s.items
                .entry((item.production, item.dot))
                .or_default()
                .insert(item.lookahead.clone());
        }
        s
    }

    /// Merge another state's lookaheads into this one. Returns true if any
    /// new lookahead was added (i.e. this state changed).
    pub fn merge(&mut self, other: &MergedState) -> bool {
        let mut changed = false;
        for (key, las) in &other.items {
            let entry = self.items.entry(key.clone()).or_default();
            for la in las {
                if entry.insert(la.clone()) {
                    changed = true;
                }
            }
        }
        changed
    }

    /// The set of symbols that appear immediately after the dot in any item
    /// of this state.
    pub fn symbols_after_dots<'a>(&'a self, grammar: &'a BnfGrammar) -> BTreeSet<LrSymbol> {
        self.items
            .keys()
            .filter_map(|&(prod, dot)| grammar.productions.get(prod)?.rhs.get(dot).cloned())
            .collect()
    }
}

/// The merged LALR(1) collection.
#[derive(Debug, Clone)]
pub struct MergedStates {
    pub states: Vec<MergedState>,
    /// `(state, symbol) -> target state`.
    pub goto: BTreeMap<(usize, LrSymbol), usize>,
}

impl MergedStates {
    pub fn goto(&self, state: usize, symbol: &LrSymbol) -> Option<usize> {
        self.goto.get(&(state, symbol.clone())).copied()
    }
}

/// Merge the canonical LR(1) collection into an LALR(1) collection.
///
/// Algorithm:
/// 1. Group LR(1) states by core.
/// 2. For each group, create one merged state with the union of lookaheads.
/// 3. Rebuild goto transitions on the merged states.
pub fn merge(lr1: LrItemSets) -> MergedStates {
    // 1. Group states by core.
    let mut groups: BTreeMap<Core, Vec<usize>> = BTreeMap::new();
    for (idx, set) in lr1.states.iter().enumerate() {
        let core = Core::from_item_set(set);
        groups.entry(core).or_default().push(idx);
    }

    // 2. Assign each group a merged state index. State 0 (the initial closure)
    //    should map to merged state 0 because it's the only state with its
    //    core. We order groups by their minimum member to keep state 0 first.
    let mut groups: Vec<(Core, Vec<usize>)> = groups.into_iter().collect();
    groups.sort_by_key(|(_, members)| members.iter().copied().min().unwrap());

    let mut merged: Vec<MergedState> = Vec::with_capacity(groups.len());
    let mut lr1_to_merged: BTreeMap<usize, usize> = BTreeMap::new();
    for (merged_idx, (_, members)) in groups.iter().enumerate() {
        let mut ms = MergedState::new();
        for &lr1_idx in members {
            ms.merge(&MergedState::from_item_set(&lr1.states[lr1_idx]));
            lr1_to_merged.insert(lr1_idx, merged_idx);
        }
        merged.push(ms);
    }

    // 3. Rebuild goto: for each (src_lr1, symbol, dst_lr1) transition in the
    //    LR(1) collection, map to (src_merged, symbol, dst_merged).
    let mut goto: BTreeMap<(usize, LrSymbol), usize> = BTreeMap::new();
    for ((src_lr1, sym), dst_lr1) in &lr1.goto {
        let src = lr1_to_merged.get(src_lr1).copied().unwrap();
        let dst = lr1_to_merged.get(dst_lr1).copied().unwrap();
        // Multiple LR(1) transitions map to the same merged transition; the
        // last write wins, but they should all agree on the target.
        goto.insert((src, sym.clone()), dst);
    }

    MergedStates { states: merged, goto }
}

#[cfg(test)]
mod tests {
    use super::*;
    use super::super::bnf::test_support::{alt, flatten_one_rule, term};
    use super::super::items;
    use crate::canonical::ir::Expr;

    #[test]
    fn merged_state_count_le_lr1_state_count() {
        // A -> x | y  (LR(1) builds 4 states; LALR should be ≤ 4.)
        let g = flatten_one_rule("A", alt(vec![term("term:Test.x"), term("term:Test.y")]));
        let lr1 = items::build(&g);
        let merged = merge(lr1);
        assert!(merged.states.len() <= 4);
        assert!(merged.states.len() >= 3); // at least the start, the reduce, the accept
    }

    #[test]
    fn merged_gotos_are_well_formed() {
        // A -> x
        let g = flatten_one_rule("A", term("term:Test.x"));
        let lr1 = items::build(&g);
        let merged = merge(lr1);
        // Every goto target must be a valid merged state index.
        for (_, &target) in merged.goto.iter() {
            assert!(target < merged.states.len());
        }
    }

    #[test]
    fn merge_unions_lookaheads() {
        // Construct two LR(1) states with the same core but different
        // lookaheads; the merged state should contain the union.
        let mut s1 = MergedState::new();
        s1.items
            .entry((1, 0))
            .or_default()
            .insert(LrSymbol::terminal("term:Test.x"));
        let mut s2 = MergedState::new();
        s2.items
            .entry((1, 0))
            .or_default()
            .insert(LrSymbol::terminal("term:Test.y"));
        assert!(s1.merge(&s2));
        assert_eq!(s1.items.get(&(1, 0)).unwrap().len(), 2);
        // Merging again should not change anything.
        assert!(!s1.merge(&s2));
    }
}
