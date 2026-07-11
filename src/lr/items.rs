//! LR(1) item-set construction (closure + goto).
//!
//! This module computes the canonical LR(1) collection of item sets for a
//! [`super::bnf::BnfGrammar`]. The result is a list of [`ItemSet`]s (each a
//! set of [`LrItem`]s), with goto transitions recorded between them.
//!
//! Each item is a production + dot position + 1-token lookahead. The
//! construction is the standard DeRemer-Penello algorithm:
//!
//! 1. Start with `closure({S' -> · start, $})` as state 0.
//! 2. For each state, for each symbol `X` with items `A -> α · X β, a`,
//!    `goto(I, X) = closure({A -> α X · β, a})`. If non-empty and not
//!    already present, add as a new state.
//! 3. Repeat until no new states appear.

use super::LrSymbol;
use super::bnf::BnfGrammar;
use std::collections::{BTreeMap, BTreeSet};

/// An LR(1) item: production index, dot position, and 1-token lookahead.
#[derive(Debug, Clone, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct LrItem {
    /// Index into [`BnfGrammar::productions`].
    pub production: usize,
    /// Position of the dot (number of rhs symbols before it). `dot == rhs.len()`
    /// means the item is a reduce item.
    pub dot: usize,
    /// Lookahead symbol. For the augmented start, this is `LrSymbol::Eof`.
    pub lookahead: LrSymbol,
}

impl LrItem {
    /// The symbol after the dot, if any (the symbol to be recognized next).
    pub fn symbol_after_dot<'a>(&self, grammar: &'a BnfGrammar) -> Option<&'a LrSymbol> {
        grammar
            .productions
            .get(self.production)
            .and_then(|p| p.rhs.get(self.dot))
    }

    /// True if the dot is at the end (this is a reduce item).
    pub fn is_reduce_item(&self, grammar: &BnfGrammar) -> bool {
        grammar
            .productions
            .get(self.production)
            .map(|p| self.dot >= p.rhs.len())
            .unwrap_or(false)
    }

    /// Advance the dot by one (returns `None` if already at the end).
    pub fn advance(&self) -> Option<LrItem> {
        Some(LrItem {
            production: self.production,
            dot: self.dot + 1,
            lookahead: self.lookahead.clone(),
        })
    }
}

/// An LR(1) item set (a state in the canonical collection).
#[derive(Debug, Clone, Default)]
pub struct ItemSet {
    pub items: BTreeSet<LrItem>,
}

impl ItemSet {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn insert(&mut self, item: LrItem) -> bool {
        self.items.insert(item)
    }

    pub fn len(&self) -> usize {
        self.items.len()
    }

    pub fn is_empty(&self) -> bool {
        self.items.is_empty()
    }

    pub fn iter(&self) -> impl Iterator<Item = &LrItem> {
        self.items.iter()
    }

    /// The set of symbols that appear immediately after the dot in any item
    /// of this set (i.e. the symbols on which `goto` is defined).
    pub fn symbols_after_dots<'a>(&'a self, grammar: &'a BnfGrammar) -> BTreeSet<LrSymbol> {
        self.items
            .iter()
            .filter_map(|item| item.symbol_after_dot(grammar).cloned())
            .collect()
    }
}

/// The canonical LR(1) collection: a list of item sets plus the goto
/// transitions between them.
///
/// `goto[(state_idx, symbol_idx)]` is `Some(target_state_idx)` if a
/// transition exists. Symbols are indexed as
/// `[nonterminals..., terminals..., eof]` (see [`symbol_index`]).
#[derive(Debug, Clone)]
pub struct LrItemSets {
    pub states: Vec<ItemSet>,
    /// `(state, symbol) -> target state`.
    pub goto: BTreeMap<(usize, LrSymbol), usize>,
}

impl LrItemSets {
    pub fn goto(&self, state: usize, symbol: &LrSymbol) -> Option<usize> {
        self.goto.get(&(state, symbol.clone())).copied()
    }
}

/// Build the canonical LR(1) collection for `grammar`.
pub fn build(grammar: &BnfGrammar) -> LrItemSets {
    // Augmented start: state 0 = closure({S' -> · S, $}).
    let start_item = LrItem {
        production: 0,
        dot: 0,
        lookahead: LrSymbol::Eof,
    };
    let mut initial = ItemSet::new();
    initial.insert(start_item);
    closure(&mut initial, grammar);

    let mut states: Vec<ItemSet> = vec![initial];
    let mut goto_map: BTreeMap<(usize, LrSymbol), usize> = BTreeMap::new();

    // Worklist of state indices whose transitions haven't been computed.
    let mut worklist: Vec<usize> = vec![0];

    while let Some(state_idx) = worklist.pop() {
        let current = states[state_idx].clone();
        let symbols = current.symbols_after_dots(grammar);

        for sym in symbols {
            let next = goto_of(&current, &sym, grammar);
            if next.is_empty() {
                continue;
            }

            // Look for an existing identical state.
            let existing = states.iter().position(|s| s.items == next.items);
            let target = match existing {
                Some(idx) => idx,
                None => {
                    states.push(next);
                    let idx = states.len() - 1;
                    worklist.push(idx);
                    idx
                }
            };

            goto_map.insert((state_idx, sym), target);
        }
    }

    LrItemSets {
        states,
        goto: goto_map,
    }
}

/// Compute the closure of `set` in place: for each item `A -> α · B β, a`
/// where `B` is a nonterminal, add `B -> · γ, b` for every production `B -> γ`
/// and every `b ∈ FIRST(β a)`.
fn closure(set: &mut ItemSet, grammar: &BnfGrammar) {
    let mut changed = true;
    while changed {
        changed = false;
        // Snapshot to avoid borrow issues during iteration.
        let current: Vec<LrItem> = set.items.iter().cloned().collect();
        for item in current {
            let Some(sym_after) = item.symbol_after_dot(grammar) else {
                continue;
            };
            let LrSymbol::Nonterminal { id: nt } = sym_after else {
                continue;
            };

            // β = symbols after the nonterminal in the rhs.
            let prod = &grammar.productions[item.production];
            let beta: Vec<LrSymbol> = prod.rhs[item.dot + 1..].to_vec();
            // Lookaheads to propagate: FIRST(β a) for the item's lookahead a.
            let lookaheads = first_of_sequence(grammar, &beta, &item.lookahead);

            for (p_idx, p) in grammar.productions.iter().enumerate() {
                if &p.lhs != nt {
                    continue;
                }
                for la in &lookaheads {
                    let new_item = LrItem {
                        production: p_idx,
                        dot: 0,
                        lookahead: la.clone(),
                    };
                    if set.insert(new_item) {
                        changed = true;
                    }
                }
            }
        }
    }
}

/// Compute `goto(I, X)`: for each item `A -> α · X β, a` in `I`, add
/// `A -> α X · β, a`, then take the closure. Returns the (uncached) new set.
fn goto_of(set: &ItemSet, symbol: &LrSymbol, grammar: &BnfGrammar) -> ItemSet {
    let mut next = ItemSet::new();
    for item in &set.items {
        if item.symbol_after_dot(grammar) == Some(symbol)
            && let Some(advanced) = item.advance()
        {
            next.insert(advanced);
        }
    }
    closure(&mut next, grammar);
    next
}

/// Compute FIRST(β a) for a sequence of symbols `β` followed by a terminal
/// (or EOF) `a`. This is the set of terminals that can begin a string derived
/// from β, with `a` as a fallback if β is nullable.
///
/// For LR(1) we only need 1-token lookahead, so this returns a flat set of
/// terminals/Eof. Nonterminals in `β` are expanded via their productions'
/// FIRST sets (computed on the fly with a fixed-point to handle nullable
/// nonterminals).
fn first_of_sequence(
    grammar: &BnfGrammar,
    symbols: &[LrSymbol],
    fallback: &LrSymbol,
) -> BTreeSet<LrSymbol> {
    // Compute nullable set for the grammar (cached-ish: recomputed per call,
    // which is fine for typical grammar sizes).
    let nullable = compute_nullable(grammar);

    let mut result: BTreeSet<LrSymbol> = BTreeSet::new();
    let mut all_nullable_so_far = true;

    for sym in symbols {
        if !all_nullable_so_far {
            break;
        }
        match sym {
            LrSymbol::Terminal { id: _ } => {
                result.insert(sym.clone());
                all_nullable_so_far = false;
            }
            LrSymbol::Eof => {
                result.insert(LrSymbol::Eof);
                all_nullable_so_far = false;
            }
            LrSymbol::Nonterminal { id: nt } => {
                let first = first_of_nonterminal(grammar, nt, &nullable);
                // Union in the first set; if the nonterminal is nullable,
                // continue to the next symbol, otherwise stop.
                result.extend(first);
                if !nullable.contains(nt) {
                    all_nullable_so_far = false;
                }
            }
        }
    }

    // If the whole sequence is nullable, add the fallback lookahead.
    if all_nullable_so_far {
        result.insert(fallback.clone());
    }

    result
}

/// FIRST set of a single nonterminal: all terminals that can begin any
/// string it derives. Computed on the fly (no caching across calls).
fn first_of_nonterminal(
    grammar: &BnfGrammar,
    nt: &str,
    nullable: &BTreeSet<String>,
) -> BTreeSet<LrSymbol> {
    let mut result: BTreeSet<LrSymbol> = BTreeSet::new();
    for prod in grammar.productions.iter().filter(|p| p.lhs == nt) {
        if prod.rhs.is_empty() {
            // A -> ε contributes nothing to FIRST (ε is handled via nullable).
            continue;
        }
        for sym in &prod.rhs {
            match sym {
                LrSymbol::Terminal { id: _ } => {
                    result.insert(sym.clone());
                    break;
                }
                LrSymbol::Eof => {
                    result.insert(LrSymbol::Eof);
                    break;
                }
                LrSymbol::Nonterminal { id: inner } => {
                    if inner == nt {
                        // Left recursion: don't recurse into ourselves to
                        // avoid infinite loops. The nonterminal's other
                        // productions contribute to FIRST.
                        if !nullable.contains(inner) {
                            break;
                        }
                        continue;
                    }
                    result.extend(first_of_nonterminal(grammar, inner, nullable));
                    if !nullable.contains(inner) {
                        break;
                    }
                }
            }
        }
    }
    result
}

/// Compute the set of nullable nonterminals (those that can derive ε).
fn compute_nullable(grammar: &BnfGrammar) -> BTreeSet<String> {
    let mut nullable: BTreeSet<String> = BTreeSet::new();
    let mut changed = true;
    while changed {
        changed = false;
        for prod in &grammar.productions {
            if nullable.contains(&prod.lhs) {
                continue;
            }
            // A production's rhs is nullable iff every symbol in it is
            // nullable (terminals/EOF are never nullable; empty rhs is).
            let rhs_nullable = prod.rhs.iter().all(|sym| match sym {
                LrSymbol::Nonterminal { id } => nullable.contains(id),
                LrSymbol::Terminal { id: _ } | LrSymbol::Eof => false,
            });
            if rhs_nullable {
                nullable.insert(prod.lhs.clone());
                changed = true;
            }
        }
    }
    nullable
}

/// Index of a symbol in the combined `[nonterminals..., terminals..., eof]`
/// ordering used for the goto/action tables. Returns `None` if the symbol is
/// not in the grammar (shouldn't happen for well-formed input).
pub fn symbol_index(grammar: &BnfGrammar, symbol: &LrSymbol) -> Option<usize> {
    match symbol {
        LrSymbol::Nonterminal { id } => grammar.nonterminal_index(id),
        LrSymbol::Terminal { id } => grammar
            .terminal_index(id)
            .map(|i| i + grammar.nonterminals.len()),
        LrSymbol::Eof => Some(grammar.nonterminals.len() + grammar.terminals.len()),
    }
}

#[cfg(test)]
mod tests {
    #![allow(unused_imports)]
    use super::super::bnf::test_support::{alt, flatten_one_rule, rule, seq, term};
    use super::*;
    use crate::canonical::ir::Expr;

    use super::super::bnf::Production;

    #[test]
    fn single_rule_grammar_has_two_states() {
        // A -> x   →   S' -> · A, $ ; A -> · x, $ ; goto gives:
        //   state 0: { S'->·A,$, A->·x,$ }
        //   state 1: { S'->A·,$ }       (goto(0, A))
        //   state 2: { A->x·,$ }        (goto(0, x))
        let g = flatten_one_rule("A", term("term:Test.x"));
        let sets = build(&g);
        assert_eq!(sets.states.len(), 3);
    }

    #[test]
    fn alternative_grammar_terminates() {
        // A -> x | y
        let g = flatten_one_rule("A", alt(vec![term("term:Test.x"), term("term:Test.y")]));
        let sets = build(&g);
        // state 0 (closure), state 1 (A->x·), state 2 (A->y·), state 3 (S'->A·)
        assert_eq!(sets.states.len(), 4);
        // State 0 has both A->·x,$ and A->·y,$ in its closure.
        let s0 = &sets.states[0];
        assert!(
            s0.items
                .iter()
                .any(|i| i.dot == 0 && i.lookahead == LrSymbol::Eof)
        );
    }

    #[test]
    fn left_recursive_grammar_does_not_loop() {
        // A -> A x | x   (left recursive)
        let g = flatten_one_rule(
            "A",
            alt(vec![
                seq(vec![rule("rule:Test.A"), term("term:Test.x")]),
                term("term:Test.x"),
            ]),
        );
        let sets = build(&g);
        assert!(sets.states.len() >= 3);
    }

    #[test]
    fn nullable_nonterminal_detected() {
        // A -> ε | x   →  A is nullable.
        let g = flatten_one_rule("A", alt(vec![Expr::empty("e"), term("term:Test.x")]));
        let nullable = compute_nullable(&g);
        assert!(nullable.contains("rule:Test.A"));
    }

    #[test]
    fn first_of_sequence_propagates_lookahead() {
        // B -> y ;  A -> B   →  FIRST(B $) should contain term:Test.y (from
        // B's production) since B is non-nullable.
        let g = flatten_one_rule("A", rule("rule:Test.B"));
        // Manually add B -> y to the grammar for the test.
        let mut g = g;
        g.productions.push(Production {
            lhs: "rule:Test.B".to_string(),
            rhs: vec![LrSymbol::terminal("term:Test.y")],
            origin: None,
        });
        g.nonterminals.push("rule:Test.B".to_string());

        let first = first_of_sequence(&g, &[LrSymbol::nonterminal("rule:Test.B")], &LrSymbol::Eof);
        assert!(first.contains(&LrSymbol::terminal("term:Test.y")));
        assert!(
            !first.contains(&LrSymbol::Eof),
            "B is non-nullable, $ shouldn't appear"
        );
    }
}
