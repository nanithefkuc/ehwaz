mod bnf;
mod glr;
mod ielr;
mod lalr;
mod lr0;
mod table;

use crate::diagnostic::{Diagnostic, Diagnostics};
use crate::hir::Hir;
use crate::plan::{GlrPlan, LrKind, LrPlan};
use crate::schema::{Schema, TreePlan};

fn reject_disambig_for_lr(
    grammar: &bnf::BnfGrammar,
    engine_name: &str,
    table_res: Result<LrPlan, Diagnostics>,
) -> Result<LrPlan, Diagnostics> {
    if grammar.disambig_spans.is_empty() {
        return table_res;
    }
    let mut diags = match table_res {
        Ok(_) => Diagnostics::new(),
        Err(d) => d,
    };
    for &span in &grammar.disambig_spans {
        diags.push(
            Diagnostic::error(
                "E_ENGINE_UNSUPPORTED_FEATURE",
                format!(
                    "GLR disambiguation annotations (`@prefer`, `@avoid`, `@longest`, `@shortest`) are not supported by the `{engine_name}` engine"
                ),
            )
            .with_label(span, "unsupported outside `--engine glr`"),
        );
    }
    Err(diags)
}

/// Lower `hir` into BNF, construct direct LALR(1) tables, and build [`LrPlan`].
pub fn build_lr_plan(hir: &Hir, schema: &Schema, trees: &TreePlan) -> Result<LrPlan, Diagnostics> {
    let grammar = bnf::lower_to_bnf(hir, schema, trees)?;
    let automaton = lalr::build_lalr_automaton(&grammar);
    let lr0_states = u32::try_from(automaton.states.len()).expect("LR(0) state count exceeds u32");
    let res = table::build_lr_table(hir, trees, &grammar, &automaton, LrKind::Lalr, lr0_states);
    reject_disambig_for_lr(&grammar, "lalr", res)
}

/// Lower `hir` into BNF, construct minimal IELR(1) tables, and build [`LrPlan`].
pub fn build_ielr_plan(
    hir: &Hir,
    schema: &Schema,
    trees: &TreePlan,
) -> Result<LrPlan, Diagnostics> {
    let grammar = bnf::lower_to_bnf(hir, schema, trees)?;
    let (automaton, lr0_states) = ielr::build_ielr_automaton(&grammar);
    let res = table::build_lr_table(hir, trees, &grammar, &automaton, LrKind::Ielr, lr0_states);
    reject_disambig_for_lr(&grammar, "ielr", res)
}

/// Lower `hir` into BNF and build RNGLR ([`GlrPlan`]) tables over the IELR(1) automaton.
pub fn build_glr_plan(
    hir: &Hir,
    schema: &Schema,
    trees: &TreePlan,
) -> Result<GlrPlan, Diagnostics> {
    let grammar = bnf::lower_to_bnf(hir, schema, trees)?;
    glr::build_glr_plan_from_bnf(hir, trees, &grammar)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::arena::{ExprId, FieldId, Idx, NodeKindId, RuleId, TermId};
    use crate::cst::{self, Token, TreeBuilder};
    use crate::hir::{
        AltArm, Associativity, Expr, ExprKind, OpArm, OpForm, OpRule, OpTier, Rule, RuleBody,
        RuleVisibility, Terminal, TerminalKind, TierKind, TokenChannel,
    };
    use crate::plan::LrAction;
    use crate::schema::{NodeKindInfo, NodeOrigin, TreeRecipe};
    use crate::span::{SourceMap, Span};
    use rustc_hash::FxHashMap;
    use std::collections::{BTreeMap, BTreeSet, VecDeque};

    struct Fixture {
        hir: Hir,
        schema: Schema,
        trees: TreePlan,
    }

    impl Fixture {
        fn new(name: &str) -> Self {
            Self {
                hir: Hir::new(name, SourceMap::new()),
                schema: Schema::default(),
                trees: TreePlan::default(),
            }
        }

        fn term(&mut self, name: &str, display: &str) -> TermId {
            let name_s = name.to_string();
            let disp_s = display.to_string();
            self.hir.terminals.alloc_with(|id| Terminal {
                id,
                name: name_s.clone(),
                display: disp_s,
                kind: TerminalKind::Literal(name_s),
                priority: 100,
                channel: TokenChannel::Normal,
                anonymous: false,
                span: Span::dummy(),
            })
        }

        fn field(&mut self, name: &str) -> FieldId {
            self.hir.intern_field(name)
        }

        fn node_kind(&mut self, name: &str, origin: NodeOrigin) -> NodeKindId {
            self.schema.node_kinds.alloc_with(|id| NodeKindInfo {
                id,
                name: name.to_string(),
                origin,
            })
        }

        fn empty_expr(&mut self) -> ExprId {
            self.hir.exprs.alloc(Expr {
                kind: ExprKind::Empty,
                span: Span::dummy(),
            })
        }

        fn term_expr(&mut self, t: TermId) -> ExprId {
            self.hir.exprs.alloc(Expr {
                kind: ExprKind::Term(t),
                span: Span::dummy(),
            })
        }

        fn rule_expr(&mut self, r: RuleId) -> ExprId {
            self.hir.exprs.alloc(Expr {
                kind: ExprKind::Rule(r),
                span: Span::dummy(),
            })
        }

        fn seq(&mut self, items: Vec<ExprId>) -> ExprId {
            self.hir.exprs.alloc(Expr {
                kind: ExprKind::Seq(items),
                span: Span::dummy(),
            })
        }

        fn alt(&mut self, arms: Vec<(ExprId, Option<&str>)>) -> ExprId {
            let alt_arms = arms
                .into_iter()
                .map(|(expr, variant)| AltArm {
                    expr,
                    variant: variant.map(str::to_string),
                    disambig: crate::hir::ArmDisambig::default(),
                    span: Span::dummy(),
                })
                .collect();
            self.hir.exprs.alloc(Expr {
                kind: ExprKind::Alt(alt_arms),
                span: Span::dummy(),
            })
        }

        fn repeat(&mut self, body: ExprId, min: u32, max: Option<u32>) -> ExprId {
            self.hir.exprs.alloc(Expr {
                kind: ExprKind::Repeat { body, min, max },
                span: Span::dummy(),
            })
        }

        fn label(&mut self, field: FieldId, body: ExprId) -> ExprId {
            self.hir.exprs.alloc(Expr {
                kind: ExprKind::Label { field, body },
                span: Span::dummy(),
            })
        }

        fn alloc_rule_placeholder(&mut self, name: &str, visibility: RuleVisibility) -> RuleId {
            let dummy = self.empty_expr();
            let id = self.hir.rules.alloc_with(|id| Rule {
                id,
                name: name.to_string(),
                visibility,
                body: RuleBody::Ebnf(dummy),
                single_arm_disambig: crate::hir::ArmDisambig::default(),
                span: Span::dummy(),
            });
            while self.trees.rule_recipes.len() <= id.index() {
                self.trees.rule_recipes.push(TreeRecipe::transparent());
            }
            while self.trees.variant_node_kinds.len() <= id.index() {
                self.trees.variant_node_kinds.push(Vec::new());
            }
            id
        }

        fn set_struct_rule(&mut self, rule: RuleId, expr: ExprId, nk_name: &str) -> NodeKindId {
            let nk = self.node_kind(nk_name, NodeOrigin::Rule(rule));
            self.hir.rules[rule].body = RuleBody::Ebnf(expr);
            self.trees.rule_recipes[rule.index()] = TreeRecipe::Construct {
                kind: nk,
                slots: Vec::new(),
            };
            nk
        }

        fn set_inline_rule(&mut self, rule: RuleId, expr: ExprId) {
            self.hir.rules[rule].visibility = RuleVisibility::Inline;
            self.hir.rules[rule].body = RuleBody::Ebnf(expr);
            self.trees.rule_recipes[rule.index()] = TreeRecipe::transparent();
        }

        fn set_enum_rule(
            &mut self,
            rule: RuleId,
            arms: Vec<(ExprId, Option<&str>)>,
        ) -> Vec<Option<NodeKindId>> {
            let mut variant_nks = Vec::with_capacity(arms.len());
            for &(_, v) in &arms {
                let nk = v.map(|vname| {
                    self.node_kind(
                        vname,
                        NodeOrigin::Variant {
                            rule,
                            variant: vname.to_string(),
                        },
                    )
                });
                variant_nks.push(nk);
            }
            let alt_id = self.alt(arms);
            self.hir.rules[rule].body = RuleBody::Ebnf(alt_id);
            self.trees.rule_recipes[rule.index()] = TreeRecipe::transparent();
            self.trees.variant_node_kinds[rule.index()] = variant_nks.clone();
            variant_nks
        }
    }

    // -----------------------------------------------------------------------
    // Runtime LR simulator for end-to-end parse + CST verification
    // -----------------------------------------------------------------------

    fn run_lr_parser(
        plan: &LrPlan,
        hir: &Hir,
        schema: &Schema,
        tokens: &[(TermId, &str)],
    ) -> Result<(String, usize), String> {
        let mut src = String::new();
        let mut tok_vec = Vec::with_capacity(tokens.len());
        let mut trivia_mask = Vec::with_capacity(tokens.len());
        for &(tid, text) in tokens {
            let start = src.len() as u32;
            src.push_str(text);
            let end = src.len() as u32;
            tok_vec.push(Token::new(tid.as_u32() as u16, start, end));
            trivia_mask.push(false);
        }

        let eof_col = (plan.num_terminals - 1) as u16;
        let mut builder = TreeBuilder::new(&src, tok_vec, trivia_mask);
        let mut stack: Vec<(u32, u32)> = vec![(0, 0)]; // (state, mark)
        let mut max_depth = 1usize;
        let mut pos = 0usize;

        loop {
            let state = stack.last().expect("non-empty LR stack").0;
            let (col, tok_idx_opt) = if pos < tokens.len() {
                (tokens[pos].0.as_u32() as u16, Some(pos as u32))
            } else {
                (eof_col, None)
            };

            match plan.action_at(state, col) {
                LrAction::Error => {
                    return Err(format!(
                        "parse error at token pos {pos} (col {col}) in state {state}"
                    ));
                }
                LrAction::Shift(next_state) => {
                    let tok_idx = tok_idx_opt.expect("cannot shift EOF");
                    let mark = builder.mark();
                    builder.push_token(tok_idx, FieldId::NONE);
                    stack.push((next_state, mark));
                    max_depth = max_depth.max(stack.len());
                    pos += 1;
                }
                LrAction::Reduce(prod_id) => {
                    let prod = &plan.productions[prod_id as usize];
                    let rhs_len = prod.rhs_len as usize;
                    let base = stack.len() - rhs_len;

                    let slots = match &prod.recipe {
                        TreeRecipe::Transparent { slots } | TreeRecipe::Construct { slots, .. } => {
                            slots
                        }
                    };
                    for sr in slots {
                        let slot_i = sr.slot as usize;
                        let start = if slot_i < rhs_len {
                            stack[base + slot_i].1
                        } else {
                            builder.pending_len() as u32
                        };
                        let end = if slot_i + 1 < rhs_len {
                            stack[base + slot_i + 1].1
                        } else {
                            builder.pending_len() as u32
                        };
                        builder.tag_range(start, end, sr.field);
                    }

                    let lhs_mark = if rhs_len > 0 {
                        stack[base].1
                    } else {
                        builder.mark()
                    };

                    if let TreeRecipe::Construct { kind, .. } = prod.recipe {
                        builder.wrap(lhs_mark, kind);
                    }

                    stack.truncate(base);
                    let top_state = stack.last().expect("non-empty LR stack").0;
                    let goto_state = plan
                        .goto_at(top_state, prod.lhs)
                        .expect("valid GOTO after reduce");
                    stack.push((goto_state, lhs_mark));
                    max_depth = max_depth.max(stack.len());
                }
                LrAction::Accept => {
                    let tree = builder.finish_top();
                    return Ok((cst::format_sexpr(&tree, hir, schema), max_depth));
                }
            }
        }
    }

    // -----------------------------------------------------------------------
    // Canonical LR(1) -> Core-Merged LALR(1) Oracle (for mathematical verification)
    // -----------------------------------------------------------------------

    #[derive(Debug, Clone, Copy, PartialEq, Eq)]
    enum OracleCell {
        Error,
        Shift(usize),
        Reduce(u32),
        Accept,
        Conflict,
    }

    struct OracleTable {
        cores: Vec<BTreeSet<(u32, u16)>>,
        actions: Vec<Vec<OracleCell>>,
        gotos: Vec<Vec<Option<usize>>>,
        has_conflict: bool,
        canonical_had_conflict: bool,
        canonical_state_count: usize,
    }

    fn build_canonical_lr1_merged_oracle(grammar: &bnf::BnfGrammar) -> OracleTable {
        let num_nt = grammar.nonterminals.len();
        let num_t = grammar.num_terminals as usize;
        let eof = grammar.eof_col as usize;

        // Independent fixed-point nullable & first1 for oracle.
        let mut nullable = vec![false; num_nt];
        loop {
            let mut changed = false;
            for p in &grammar.productions {
                if !nullable[p.lhs as usize]
                    && p.rhs
                        .iter()
                        .all(|s| matches!(s, bnf::Sym::NonTerm(b) if nullable[*b as usize]))
                {
                    nullable[p.lhs as usize] = true;
                    changed = true;
                }
            }
            if !changed {
                break;
            }
        }

        let mut first1: Vec<BTreeSet<usize>> = vec![BTreeSet::new(); num_nt];
        loop {
            let mut changed = false;
            for p in &grammar.productions {
                let lhs = p.lhs as usize;
                for &s in &p.rhs {
                    match s {
                        bnf::Sym::Term(t) => {
                            if first1[lhs].insert(t as usize) {
                                changed = true;
                            }
                            break;
                        }
                        bnf::Sym::NonTerm(b) => {
                            let add: Vec<usize> = first1[b as usize].iter().copied().collect();
                            for t in add {
                                if first1[lhs].insert(t) {
                                    changed = true;
                                }
                            }
                            if !nullable[b as usize] {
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

        let lr1_closure =
            |seed: BTreeMap<(u32, u16), BTreeSet<usize>>| -> BTreeMap<(u32, u16), BTreeSet<usize>> {
                let mut state = seed;
                loop {
                    let mut changed = false;
                    let snapshot: Vec<((u32, u16), Vec<usize>)> = state
                        .iter()
                        .map(|(&k, v)| (k, v.iter().copied().collect()))
                        .collect();
                    for ((p, d), la) in snapshot {
                        let rhs = &grammar.productions[p as usize].rhs;
                        let Some(&bnf::Sym::NonTerm(b)) = rhs.get(d as usize) else {
                            continue;
                        };
                        let mut follow_b = BTreeSet::new();
                        let mut tail_nullable = true;
                        for &sym in &rhs[d as usize + 1..] {
                            match sym {
                                bnf::Sym::Term(t) => {
                                    follow_b.insert(t as usize);
                                    tail_nullable = false;
                                    break;
                                }
                                bnf::Sym::NonTerm(nt) => {
                                    follow_b.extend(&first1[nt as usize]);
                                    if !nullable[nt as usize] {
                                        tail_nullable = false;
                                        break;
                                    }
                                }
                            }
                        }
                        if tail_nullable {
                            follow_b.extend(la);
                        }
                        for &q in &grammar.nonterminals[b as usize].prods {
                            let entry = state.entry((q, 0)).or_default();
                            for &t in &follow_b {
                                if entry.insert(t) {
                                    changed = true;
                                }
                            }
                        }
                    }
                    if !changed {
                        break;
                    }
                }
                state
            };

        // Build canonical LR(1) states.
        let mut init = BTreeMap::new();
        init.insert((0u32, 0u16), BTreeSet::from([eof]));
        let s0 = lr1_closure(init);

        let mut lr1_states: Vec<BTreeMap<(u32, u16), BTreeSet<usize>>> = vec![s0.clone()];
        let mut lr1_map: BTreeMap<BTreeMap<(u32, u16), BTreeSet<usize>>, usize> = BTreeMap::new();
        lr1_map.insert(s0, 0);
        let mut lr1_trans: Vec<BTreeMap<bnf::Sym, usize>> = vec![BTreeMap::new()];
        let mut q = VecDeque::from([0usize]);

        while let Some(sid) = q.pop_front() {
            let mut next_seeds: BTreeMap<bnf::Sym, BTreeMap<(u32, u16), BTreeSet<usize>>> =
                BTreeMap::new();
            for (&(p, d), la) in &lr1_states[sid] {
                if let Some(&sym) = grammar.productions[p as usize].rhs.get(d as usize) {
                    next_seeds
                        .entry(sym)
                        .or_default()
                        .entry((p, d + 1))
                        .or_default()
                        .extend(la);
                }
            }
            let mut edges = BTreeMap::new();
            for (sym, seed) in next_seeds {
                let target_state = lr1_closure(seed);
                let tid = if let Some(&existing) = lr1_map.get(&target_state) {
                    existing
                } else {
                    let nid = lr1_states.len();
                    lr1_map.insert(target_state.clone(), nid);
                    lr1_states.push(target_state);
                    lr1_trans.push(BTreeMap::new());
                    q.push_back(nid);
                    nid
                };
                edges.insert(sym, tid);
            }
            lr1_trans[sid] = edges;
        }

        // Check canonical LR(1) conflicts.
        let mut canonical_had_conflict = false;
        for (sid, st) in lr1_states.iter().enumerate() {
            for col in 0..num_t {
                let mut act_count = 0usize;
                if col < eof && lr1_trans[sid].contains_key(&bnf::Sym::Term(col as u32)) {
                    act_count += 1;
                }
                for (&(p, d), la) in st {
                    if d as usize == grammar.productions[p as usize].rhs.len() && la.contains(&col)
                    {
                        act_count += 1;
                    }
                }
                if act_count > 1 {
                    canonical_had_conflict = true;
                }
            }
        }

        // Merge LR(1) states by LR(0) core.
        let mut core_to_id: BTreeMap<BTreeSet<(u32, u16)>, usize> = BTreeMap::new();
        let mut cores: Vec<BTreeSet<(u32, u16)>> = Vec::new();
        let mut merged_items: Vec<BTreeMap<(u32, u16), BTreeSet<usize>>> = Vec::new();
        let mut lr1_to_core: Vec<usize> = Vec::with_capacity(lr1_states.len());

        for st in &lr1_states {
            let core: BTreeSet<(u32, u16)> = st.keys().copied().collect();
            let cid = if let Some(&existing) = core_to_id.get(&core) {
                existing
            } else {
                let nid = cores.len();
                core_to_id.insert(core.clone(), nid);
                cores.push(core);
                merged_items.push(BTreeMap::new());
                nid
            };
            lr1_to_core.push(cid);
            for (&item, la) in st {
                merged_items[cid].entry(item).or_default().extend(la);
            }
        }

        let num_cores = cores.len();
        let mut actions = vec![vec![OracleCell::Error; num_t]; num_cores];
        let mut gotos = vec![vec![None; num_nt]; num_cores];
        let mut has_conflict = false;

        for (sid, trans) in lr1_trans.iter().enumerate() {
            let cid = lr1_to_core[sid];
            for (&sym, &target_lr1) in trans {
                let target_core = lr1_to_core[target_lr1];
                match sym {
                    bnf::Sym::Term(t) => actions[cid][t as usize] = OracleCell::Shift(target_core),
                    bnf::Sym::NonTerm(nt) => gotos[cid][nt as usize] = Some(target_core),
                }
            }
        }

        for (cid, items) in merged_items.iter().enumerate() {
            for (&(p, d), la) in items {
                if d as usize != grammar.productions[p as usize].rhs.len() {
                    continue;
                }
                for &col in la {
                    let next = if p == 0 && col == eof {
                        OracleCell::Accept
                    } else {
                        OracleCell::Reduce(p)
                    };
                    match actions[cid][col] {
                        OracleCell::Error => actions[cid][col] = next,
                        prev if prev == next => {}
                        _ => {
                            actions[cid][col] = OracleCell::Conflict;
                            has_conflict = true;
                        }
                    }
                }
            }
        }

        OracleTable {
            cores,
            actions,
            gotos,
            has_conflict,
            canonical_had_conflict,
            canonical_state_count: lr1_states.len(),
        }
    }

    fn assert_matches_canonical_oracle(hir: &Hir, schema: &Schema, trees: &TreePlan) {
        let grammar = bnf::lower_to_bnf(hir, schema, trees).expect("BNF lowering");
        let automaton = lalr::build_lalr_automaton(&grammar);
        let oracle = build_canonical_lr1_merged_oracle(&grammar);
        let direct_res = table::build_lr_table(
            hir,
            trees,
            &grammar,
            &automaton,
            LrKind::Lalr,
            automaton.states.len() as u32,
        );

        assert_eq!(
            direct_res.is_err(),
            oracle.has_conflict,
            "conflict status mismatch between direct LALR(1) and canonical-merged oracle"
        );
        assert_eq!(automaton.states.len(), oracle.cores.len());

        let ielr_res = build_ielr_plan(hir, schema, trees);
        assert_eq!(
            ielr_res.is_ok(),
            !oracle.canonical_had_conflict,
            "IELR(1) conflict status mismatch with canonical LR(1)"
        );
        if let Ok(ielr_plan) = &ielr_res {
            assert_eq!(ielr_plan.kind, LrKind::Ielr);
            assert!(ielr_plan.num_states >= ielr_plan.lr0_states);
            assert!(
                ielr_plan.num_states as usize <= oracle.canonical_state_count,
                "IELR states ({}) exceeded canonical LR(1) states ({})",
                ielr_plan.num_states,
                oracle.canonical_state_count
            );
            if !oracle.has_conflict {
                assert_eq!(
                    ielr_plan.num_states, ielr_plan.lr0_states,
                    "LALR-clean grammar should have 0 IELR split states"
                );
            }
        }

        // Build bijection between direct state index and oracle core index via kernel items.
        let mut core_by_kernel: FxHashMap<Vec<(u32, u16)>, usize> = FxHashMap::default();
        for (cid, core) in oracle.cores.iter().enumerate() {
            let mut kernel: Vec<(u32, u16)> = core
                .iter()
                .copied()
                .filter(|&(p, d)| d > 0 || (p == 0 && d == 0))
                .collect();
            kernel.sort_unstable();
            core_by_kernel.insert(kernel, cid);
        }

        let mut direct_to_core = Vec::with_capacity(automaton.states.len());
        for st in &automaton.states {
            let cid = *core_by_kernel
                .get(&st.kernel)
                .expect("every direct LR(0) kernel must match an oracle core");
            direct_to_core.push(cid);
        }

        if let Ok(plan) = direct_res {
            for (d_state, &o_core) in direct_to_core.iter().enumerate() {
                for col in 0..plan.num_terminals {
                    let d_act = plan.action_at(d_state as u32, col as u16);
                    let o_act = oracle.actions[o_core][col as usize];
                    match (d_act, o_act) {
                        (LrAction::Error, OracleCell::Error)
                        | (LrAction::Accept, OracleCell::Accept) => {}
                        (LrAction::Shift(ds), OracleCell::Shift(oc)) => {
                            assert_eq!(direct_to_core[ds as usize], oc);
                        }
                        (LrAction::Reduce(dp), OracleCell::Reduce(op)) => {
                            assert_eq!(dp, op);
                        }
                        other => panic!(
                            "ACTION mismatch in state {d_state} (oracle core {o_core}), col {col}: {other:?}"
                        ),
                    }
                }
                for nt in 0..plan.num_nonterminals {
                    let d_goto = plan.goto_at(d_state as u32, nt);
                    let o_goto = oracle.gotos[o_core][nt as usize];
                    match (d_goto, o_goto) {
                        (None, None) => {}
                        (Some(ds), Some(oc)) => assert_eq!(direct_to_core[ds as usize], oc),
                        other => panic!(
                            "GOTO mismatch in state {d_state} (oracle core {o_core}), nt {nt}: {other:?}"
                        ),
                    }
                }
            }
        }
    }

    // -----------------------------------------------------------------------
    // Tests
    // -----------------------------------------------------------------------

    #[test]
    fn oracle_crosscheck_non_slr_grammar() {
        // Dragon Book Ex. 4.48 / 4.54: LALR(1) but NOT SLR(1)
        // S -> L "=" R | R
        // L -> "*" R | "id"
        // R -> L
        let mut fx = Fixture::new("non_slr");
        let eq = fx.term("EQ", "\"=\"");
        let star = fx.term("STAR", "\"*\"");
        let id = fx.term("ID", "\"id\"");

        let s = fx.alloc_rule_placeholder("s", RuleVisibility::Normal);
        let l = fx.alloc_rule_placeholder("l", RuleVisibility::Normal);
        let r = fx.alloc_rule_placeholder("r", RuleVisibility::Normal);
        fx.hir.start_rule = s;

        let l_ref = fx.rule_expr(l);
        let r_ref = fx.rule_expr(r);
        let eq_e = fx.term_expr(eq);
        let star_e = fx.term_expr(star);
        let id_e = fx.term_expr(id);

        let assign_arm = fx.seq(vec![l_ref, eq_e, r_ref]);
        fx.set_enum_rule(s, vec![(assign_arm, Some("Assign")), (r_ref, None)]);

        let deref_arm = fx.seq(vec![star_e, r_ref]);
        fx.set_enum_rule(l, vec![(deref_arm, Some("Deref")), (id_e, Some("Id"))]);

        fx.set_struct_rule(r, l_ref, "RNode");

        assert_matches_canonical_oracle(&fx.hir, &fx.schema, &fx.trees);

        let plan = build_lr_plan(&fx.hir, &fx.schema, &fx.trees).expect("LALR(1) succeeds");
        let (cst, _) = run_lr_parser(
            &plan,
            &fx.hir,
            &fx.schema,
            &[(star, "*"), (id, "x"), (eq, "="), (id, "y")],
        )
        .expect("parses *x = y");
        assert_eq!(
            cst,
            "(Assign (Deref \"*\" (RNode (Id \"x\"))) \"=\" (RNode (Id \"y\")))"
        );
    }

    #[test]
    fn oracle_crosscheck_epsilon_chains_and_indirect_lookahead() {
        // S -> A "x" | B "y"
        // A -> C "a"
        // B -> C "b"
        // C -> D E
        // D -> "d"?
        // E -> "e"?
        let mut fx = Fixture::new("eps_chain");
        let tx = fx.term("X", "\"x\"");
        let ty = fx.term("Y", "\"y\"");
        let ta = fx.term("A", "\"a\"");
        let tb = fx.term("B", "\"b\"");
        let td = fx.term("D", "\"d\"");
        let te = fx.term("E", "\"e\"");

        let s = fx.alloc_rule_placeholder("s", RuleVisibility::Normal);
        let ra = fx.alloc_rule_placeholder("ra", RuleVisibility::Normal);
        let rb = fx.alloc_rule_placeholder("rb", RuleVisibility::Normal);
        let rc = fx.alloc_rule_placeholder("rc", RuleVisibility::Normal);
        fx.hir.start_rule = s;

        let ra_ref = fx.rule_expr(ra);
        let rb_ref = fx.rule_expr(rb);
        let rc_ref = fx.rule_expr(rc);
        let tx_e = fx.term_expr(tx);
        let ty_e = fx.term_expr(ty);
        let ta_e = fx.term_expr(ta);
        let tb_e = fx.term_expr(tb);
        let td_e = fx.term_expr(td);
        let te_e = fx.term_expr(te);

        let s1 = fx.seq(vec![ra_ref, tx_e]);
        let s2 = fx.seq(vec![rb_ref, ty_e]);
        fx.set_enum_rule(s, vec![(s1, Some("SX")), (s2, Some("SY"))]);

        let a_body = fx.seq(vec![rc_ref, ta_e]);
        fx.set_struct_rule(ra, a_body, "RA");

        let b_body = fx.seq(vec![rc_ref, tb_e]);
        fx.set_struct_rule(rb, b_body, "RB");

        let d_opt = fx.repeat(td_e, 0, Some(1));
        let e_opt = fx.repeat(te_e, 0, Some(1));
        let c_body = fx.seq(vec![d_opt, e_opt]);
        fx.set_struct_rule(rc, c_body, "RC");

        assert_matches_canonical_oracle(&fx.hir, &fx.schema, &fx.trees);

        let plan = build_lr_plan(&fx.hir, &fx.schema, &fx.trees).expect("LALR(1) succeeds");
        let (cst_empty, _) =
            run_lr_parser(&plan, &fx.hir, &fx.schema, &[(ta, "a"), (tx, "x")]).unwrap();
        assert_eq!(cst_empty, "(SX (RA (RC) \"a\") \"x\")");

        let (cst_full, _) = run_lr_parser(
            &plan,
            &fx.hir,
            &fx.schema,
            &[(td, "d"), (te, "e"), (tb, "b"), (ty, "y")],
        )
        .unwrap();
        assert_eq!(cst_full, "(SY (RB (RC \"d\" \"e\") \"b\") \"y\")");
    }

    #[test]
    fn oracle_crosscheck_lr1_but_not_lalr1_detects_reduce_reduce() {
        // Classic LR(1) \ LALR(1) grammar:
        // S -> "a" A "d" | "b" B "d" | "a" B "e" | "b" A "e"
        // A -> "c"
        // B -> "c"
        let mut fx = Fixture::new("not_lalr");
        let ta = fx.term("A", "\"a\"");
        let tb = fx.term("B", "\"b\"");
        let tc = fx.term("C", "\"c\"");
        let td = fx.term("D", "\"d\"");
        let te = fx.term("E", "\"e\"");

        let s = fx.alloc_rule_placeholder("s", RuleVisibility::Normal);
        let ra = fx.alloc_rule_placeholder("ra", RuleVisibility::Normal);
        let rb = fx.alloc_rule_placeholder("rb", RuleVisibility::Normal);
        fx.hir.start_rule = s;

        let ra_ref = fx.rule_expr(ra);
        let rb_ref = fx.rule_expr(rb);
        let ta_e = fx.term_expr(ta);
        let tb_e = fx.term_expr(tb);
        let tc_e = fx.term_expr(tc);
        let td_e = fx.term_expr(td);
        let te_e = fx.term_expr(te);

        fx.set_struct_rule(ra, tc_e, "A");
        fx.set_struct_rule(rb, tc_e, "B");

        let arm1 = fx.seq(vec![ta_e, ra_ref, td_e]);
        let arm2 = fx.seq(vec![tb_e, rb_ref, td_e]);
        let arm3 = fx.seq(vec![ta_e, rb_ref, te_e]);
        let arm4 = fx.seq(vec![tb_e, ra_ref, te_e]);
        fx.set_enum_rule(
            s,
            vec![
                (arm1, Some("S1")),
                (arm2, Some("S2")),
                (arm3, Some("S3")),
                (arm4, Some("S4")),
            ],
        );

        let grammar = bnf::lower_to_bnf(&fx.hir, &fx.schema, &fx.trees).unwrap();
        let oracle = build_canonical_lr1_merged_oracle(&grammar);
        assert!(
            !oracle.canonical_had_conflict,
            "grammar must be conflict-free in canonical LR(1)"
        );
        assert!(oracle.has_conflict, "grammar must conflict in LALR(1)");

        assert_matches_canonical_oracle(&fx.hir, &fx.schema, &fx.trees);

        let diags = build_lr_plan(&fx.hir, &fx.schema, &fx.trees).unwrap_err();
        assert_eq!(diags.iter().next().unwrap().code, "E_LR_CONFLICT");
        let msg = &diags.iter().next().unwrap().message;
        assert!(msg.contains("reduce/reduce"), "unexpected msg: {msg}");
    }

    #[test]
    fn mutual_left_recursion_terminates_and_parses() {
        // a = b "x" | "y";
        // b = a "z" | "w";
        let mut fx = Fixture::new("mutual_left_rec");
        let tx = fx.term("X", "\"x\"");
        let ty = fx.term("Y", "\"y\"");
        let tz = fx.term("Z", "\"z\"");
        let tw = fx.term("W", "\"w\"");

        let ra = fx.alloc_rule_placeholder("a", RuleVisibility::Normal);
        let rb = fx.alloc_rule_placeholder("b", RuleVisibility::Normal);
        fx.hir.start_rule = ra;

        let ra_ref = fx.rule_expr(ra);
        let rb_ref = fx.rule_expr(rb);
        let tx_e = fx.term_expr(tx);
        let ty_e = fx.term_expr(ty);
        let tz_e = fx.term_expr(tz);
        let tw_e = fx.term_expr(tw);

        let a_rec = fx.seq(vec![rb_ref, tx_e]);
        fx.set_enum_rule(ra, vec![(a_rec, Some("AX")), (ty_e, Some("AY"))]);

        let b_rec = fx.seq(vec![ra_ref, tz_e]);
        fx.set_enum_rule(rb, vec![(b_rec, Some("BZ")), (tw_e, Some("BW"))]);

        assert_matches_canonical_oracle(&fx.hir, &fx.schema, &fx.trees);

        let plan = build_lr_plan(&fx.hir, &fx.schema, &fx.trees).expect("valid LALR(1)");
        let (cst1, _) = run_lr_parser(&plan, &fx.hir, &fx.schema, &[(ty, "y")]).unwrap();
        assert_eq!(cst1, "(AY \"y\")");

        let (cst2, _) = run_lr_parser(
            &plan,
            &fx.hir,
            &fx.schema,
            &[(tw, "w"), (tx, "x"), (tz, "z"), (tx, "x")],
        )
        .unwrap();
        assert_eq!(cst2, "(AX (BZ (AX (BW \"w\") \"x\") \"z\") \"x\")");
    }

    #[test]
    fn large_synthetic_grammar_beyond_1000_states_and_productions() {
        // Build a synthetic grammar with 300 distinct prefixed rules of length 4:
        // start = r0 | r1 | ... | r299;
        // r_i = kw_i a b c;
        // Produces > 1200 states and > 1200 productions with zero conflicts!
        let mut fx = Fixture::new("large");
        let ta = fx.term("A", "\"a\"");
        let tb = fx.term("B", "\"b\"");
        let tc = fx.term("C", "\"c\"");
        let ta_e = fx.term_expr(ta);
        let tb_e = fx.term_expr(tb);
        let tc_e = fx.term_expr(tc);

        let start = fx.alloc_rule_placeholder("start", RuleVisibility::Normal);
        fx.hir.start_rule = start;

        let mut arms = Vec::with_capacity(600);
        let mut last_kw = ta;
        for i in 0..600 {
            let kw = fx.term(&format!("KW_{i}"), &format!("\"kw{i}\""));
            last_kw = kw;
            let kw_e = fx.term_expr(kw);
            let sub = fx.alloc_rule_placeholder(&format!("rule_{i}"), RuleVisibility::Normal);
            let seq = fx.seq(vec![kw_e, ta_e, tb_e, tc_e]);
            fx.set_struct_rule(sub, seq, &format!("Rule{i}"));

            let sub_e = fx.rule_expr(sub);
            arms.push((sub_e, None));
        }
        fx.set_enum_rule(start, arms);

        let plan = build_lr_plan(&fx.hir, &fx.schema, &fx.trees).expect("large grammar builds");
        assert!(
            plan.num_states > 1000,
            "expected > 1000 states, got {}",
            plan.num_states
        );
        assert!(
            plan.productions.len() > 1000,
            "expected > 1000 productions, got {}",
            plan.productions.len()
        );

        // Verify bit-tagged action cells decode cleanly for high state/prod IDs (> 1000).
        let mut saw_high_shift = false;
        let mut saw_high_reduce = false;
        let mut saw_accept = false;
        for s in 0..plan.num_states {
            for col in 0..plan.num_terminals {
                match plan.action_at(s, col as u16) {
                    LrAction::Shift(target) if target >= 1000 => saw_high_shift = true,
                    LrAction::Reduce(prod) if prod >= 1000 => saw_high_reduce = true,
                    LrAction::Accept => saw_accept = true,
                    _ => {}
                }
            }
        }
        assert!(saw_high_shift, "expected Shift(>=1000) in table");
        assert!(saw_high_reduce, "expected Reduce(>=1000) in table");
        assert!(saw_accept, "expected Accept in table");

        // Parse through the last rule (exercises high state & production indices!).
        let (cst, _) = run_lr_parser(
            &plan,
            &fx.hir,
            &fx.schema,
            &[(last_kw, "kw599"), (ta, "a"), (tb, "b"), (tc, "c")],
        )
        .expect("parses high rule");
        assert_eq!(cst, "(Rule599 \"kw599\" \"a\" \"b\" \"c\")");
    }

    #[test]
    fn structural_precedence_lua_power_prefix_nonassoc_and_ternary() {
        let mut fx = Fixture::new("prec");
        let num = fx.term("NUM", "NUM");
        let pow = fx.term("POW", "\"^\"");
        let minus = fx.term("MINUS", "\"-\"");
        let tilde = fx.term("TILDE", "\"~\"");
        let plus = fx.term("PLUS", "\"+\"");
        let eqeq = fx.term("EQEQ", "\"==\"");
        let qmark = fx.term("QMARK", "\"?\"");
        let colon = fx.term("COLON", "\":\"");
        let bang = fx.term("BANG", "\"!\"");
        let lparen = fx.term("LPAREN", "\"(\"");
        let rparen = fx.term("RPAREN", "\")\"");

        let f_lhs = fx.field("lhs");
        let f_rhs = fx.field("rhs");
        let f_op = fx.field("op");
        let f_operand = fx.field("operand");
        let f_test = fx.field("test");
        let f_mid = fx.field("mid");
        let f_val = fx.field("val");

        let expr = fx.alloc_rule_placeholder("expr", RuleVisibility::Normal);
        let paren_rule = fx.alloc_rule_placeholder("paren", RuleVisibility::Normal);
        fx.hir.start_rule = expr;

        let expr_ref = fx.rule_expr(expr);
        let lp_e = fx.term_expr(lparen);
        let rp_e = fx.term_expr(rparen);
        let paren_body = fx.seq(vec![lp_e, expr_ref, rp_e]);
        fx.set_struct_rule(paren_rule, paren_body, "Paren");

        let num_e = fx.term_expr(num);
        let labeled_num = fx.label(f_val, num_e);
        let paren_ref = fx.rule_expr(paren_rule);

        let pow_e = fx.term_expr(pow);
        let labeled_pow = fx.label(f_op, pow_e);
        let minus_e = fx.term_expr(minus);
        let tilde_e = fx.term_expr(tilde);
        let plus_e = fx.term_expr(plus);
        let labeled_plus = fx.label(f_op, plus_e);
        let eqeq_e = fx.term_expr(eqeq);
        let qmark_e = fx.term_expr(qmark);
        let colon_e = fx.term_expr(colon);
        let bang_e = fx.term_expr(bang);

        let nk_lit = fx.node_kind(
            "Lit",
            NodeOrigin::Variant {
                rule: expr,
                variant: "Lit".to_string(),
            },
        );
        let nk_fact = fx.node_kind(
            "Fact",
            NodeOrigin::Variant {
                rule: expr,
                variant: "Fact".to_string(),
            },
        );
        let nk_pow = fx.node_kind(
            "Pow",
            NodeOrigin::Variant {
                rule: expr,
                variant: "Pow".to_string(),
            },
        );
        let nk_neg = fx.node_kind(
            "Neg",
            NodeOrigin::Variant {
                rule: expr,
                variant: "Neg".to_string(),
            },
        );
        let nk_bitnot = fx.node_kind(
            "BitNot",
            NodeOrigin::Variant {
                rule: expr,
                variant: "BitNot".to_string(),
            },
        );
        let nk_add = fx.node_kind(
            "Add",
            NodeOrigin::Variant {
                rule: expr,
                variant: "Add".to_string(),
            },
        );
        let nk_eq = fx.node_kind(
            "Eq",
            NodeOrigin::Variant {
                rule: expr,
                variant: "Eq".to_string(),
            },
        );
        let nk_tern = fx.node_kind(
            "Ternary",
            NodeOrigin::Variant {
                rule: expr,
                variant: "Ternary".to_string(),
            },
        );

        let op_id = fx.hir.op_rules.alloc(OpRule {
            rule: expr,
            atoms: vec![
                AltArm {
                    expr: labeled_num,
                    variant: Some("Lit".to_string()),
                    disambig: crate::hir::ArmDisambig::default(),
                    span: Span::dummy(),
                },
                AltArm {
                    expr: paren_ref,
                    variant: None, // delegating atom variant!
                    disambig: crate::hir::ArmDisambig::default(),
                    span: Span::dummy(),
                },
            ],
            tiers: vec![
                // Tier 0 (tightest): Postfix `!`
                OpTier {
                    kind: TierKind::Postfix,
                    arms: vec![OpArm {
                        variant: Some("Fact".to_string()),
                        form: OpForm::Postfix {
                            operand_field: f_operand,
                            suffix: bang_e,
                        },
                        raw_expr: bang_e,
                        disambig: crate::hir::ArmDisambig::default(),
                        span: Span::dummy(),
                    }],
                    span: Span::dummy(),
                },
                // Tier 1: Right-assoc `^` (coupled with tiers 2 & 3 Prefix!)
                OpTier {
                    kind: TierKind::Infix(Associativity::Right),
                    arms: vec![OpArm {
                        variant: Some("Pow".to_string()),
                        form: OpForm::Binary {
                            lhs_field: f_lhs,
                            op: labeled_pow,
                            rhs_field: f_rhs,
                        },
                        raw_expr: labeled_pow,
                        disambig: crate::hir::ArmDisambig::default(),
                        span: Span::dummy(),
                    }],
                    span: Span::dummy(),
                },
                // Tier 2: Prefix `-`
                OpTier {
                    kind: TierKind::Prefix,
                    arms: vec![OpArm {
                        variant: Some("Neg".to_string()),
                        form: OpForm::Prefix {
                            head: minus_e,
                            operand_field: f_operand,
                        },
                        raw_expr: minus_e,
                        disambig: crate::hir::ArmDisambig::default(),
                        span: Span::dummy(),
                    }],
                    span: Span::dummy(),
                },
                // Tier 3: Prefix `~` (second contiguous prefix tier!)
                OpTier {
                    kind: TierKind::Prefix,
                    arms: vec![OpArm {
                        variant: Some("BitNot".to_string()),
                        form: OpForm::Prefix {
                            head: tilde_e,
                            operand_field: f_operand,
                        },
                        raw_expr: tilde_e,
                        disambig: crate::hir::ArmDisambig::default(),
                        span: Span::dummy(),
                    }],
                    span: Span::dummy(),
                },
                // Tier 4: Left-assoc `+`
                OpTier {
                    kind: TierKind::Infix(Associativity::Left),
                    arms: vec![OpArm {
                        variant: Some("Add".to_string()),
                        form: OpForm::Binary {
                            lhs_field: f_lhs,
                            op: labeled_plus,
                            rhs_field: f_rhs,
                        },
                        raw_expr: labeled_plus,
                        disambig: crate::hir::ArmDisambig::default(),
                        span: Span::dummy(),
                    }],
                    span: Span::dummy(),
                },
                // Tier 5: Nonassoc `==`
                OpTier {
                    kind: TierKind::Infix(Associativity::Nonassoc),
                    arms: vec![OpArm {
                        variant: Some("Eq".to_string()),
                        form: OpForm::Binary {
                            lhs_field: f_lhs,
                            op: eqeq_e,
                            rhs_field: f_rhs,
                        },
                        raw_expr: eqeq_e,
                        disambig: crate::hir::ArmDisambig::default(),
                        span: Span::dummy(),
                    }],
                    span: Span::dummy(),
                },
                // Tier 6 (loosest): Right-assoc ternary `? :`
                OpTier {
                    kind: TierKind::Infix(Associativity::Right),
                    arms: vec![OpArm {
                        variant: Some("Ternary".to_string()),
                        form: OpForm::Ternary {
                            test_field: f_test,
                            first: qmark_e,
                            mid_field: f_mid,
                            second: colon_e,
                            rhs_field: f_rhs,
                        },
                        raw_expr: qmark_e,
                        disambig: crate::hir::ArmDisambig::default(),
                        span: Span::dummy(),
                    }],
                    span: Span::dummy(),
                },
            ],
        });

        fx.hir.rules[expr].body = RuleBody::Operators(op_id);
        fx.trees.atom_node_kinds = vec![vec![Some(nk_lit), None]];
        fx.trees.op_arm_recipes = vec![vec![
            vec![TreeRecipe::Construct {
                kind: nk_fact,
                slots: Vec::new(),
            }],
            vec![TreeRecipe::Construct {
                kind: nk_pow,
                slots: Vec::new(),
            }],
            vec![TreeRecipe::Construct {
                kind: nk_neg,
                slots: Vec::new(),
            }],
            vec![TreeRecipe::Construct {
                kind: nk_bitnot,
                slots: Vec::new(),
            }],
            vec![TreeRecipe::Construct {
                kind: nk_add,
                slots: Vec::new(),
            }],
            vec![TreeRecipe::Construct {
                kind: nk_eq,
                slots: Vec::new(),
            }],
            vec![TreeRecipe::Construct {
                kind: nk_tern,
                slots: Vec::new(),
            }],
        ]];

        assert_matches_canonical_oracle(&fx.hir, &fx.schema, &fx.trees);
        let plan = build_lr_plan(&fx.hir, &fx.schema, &fx.trees).expect("zero LR conflicts");

        // Lua: -2^2 -> Neg(Pow(2, 2))
        let (cst, _) = run_lr_parser(
            &plan,
            &fx.hir,
            &fx.schema,
            &[(minus, "-"), (num, "2"), (pow, "^"), (num, "2")],
        )
        .unwrap();
        assert_eq!(
            cst,
            "(Neg \"-\" operand=(Pow lhs=(Lit val=\"2\") op=\"^\" rhs=(Lit val=\"2\")))"
        );

        // Coupled Right + Prefix: 2^-3 -> Pow(2, Neg(3))
        let (cst, _) = run_lr_parser(
            &plan,
            &fx.hir,
            &fx.schema,
            &[(num, "2"), (pow, "^"), (minus, "-"), (num, "3")],
        )
        .unwrap();
        assert_eq!(
            cst,
            "(Pow lhs=(Lit val=\"2\") op=\"^\" rhs=(Neg \"-\" operand=(Lit val=\"3\")))"
        );

        // Coupled Right + multi-Prefix: 2^~-3 -> Pow(2, BitNot(Neg(3)))
        let (cst, _) = run_lr_parser(
            &plan,
            &fx.hir,
            &fx.schema,
            &[
                (num, "2"),
                (pow, "^"),
                (tilde, "~"),
                (minus, "-"),
                (num, "3"),
            ],
        )
        .unwrap();
        assert_eq!(
            cst,
            "(Pow lhs=(Lit val=\"2\") op=\"^\" rhs=(BitNot \"~\" operand=(Neg \"-\" operand=(Lit val=\"3\"))))"
        );

        // Right-associativity: 2^3^4 -> Pow(2, Pow(3, 4))
        let (cst, _) = run_lr_parser(
            &plan,
            &fx.hir,
            &fx.schema,
            &[(num, "2"), (pow, "^"), (num, "3"), (pow, "^"), (num, "4")],
        )
        .unwrap();
        assert_eq!(
            cst,
            "(Pow lhs=(Lit val=\"2\") op=\"^\" rhs=(Pow lhs=(Lit val=\"3\") op=\"^\" rhs=(Lit val=\"4\")))"
        );

        // Postfix tighter than Pow: 2!^3 -> Pow(Fact(2), 3)
        let (cst, _) = run_lr_parser(
            &plan,
            &fx.hir,
            &fx.schema,
            &[(num, "2"), (bang, "!"), (pow, "^"), (num, "3")],
        )
        .unwrap();
        assert_eq!(
            cst,
            "(Pow lhs=(Fact operand=(Lit val=\"2\") \"!\") op=\"^\" rhs=(Lit val=\"3\"))"
        );

        // Delegating atom `(1 + 2)` has NO wrapper around `Paren`.
        let (cst, _) = run_lr_parser(
            &plan,
            &fx.hir,
            &fx.schema,
            &[
                (lparen, "("),
                (num, "1"),
                (plus, "+"),
                (num, "2"),
                (rparen, ")"),
            ],
        )
        .unwrap();
        assert_eq!(
            cst,
            "(Paren \"(\" (Add lhs=(Lit val=\"1\") op=\"+\" rhs=(Lit val=\"2\")) \")\")"
        );

        // Nonassoc: 1 == 2 succeeds, 1 == 2 == 3 is rejected!
        assert!(
            run_lr_parser(
                &plan,
                &fx.hir,
                &fx.schema,
                &[(num, "1"), (eqeq, "=="), (num, "2")],
            )
            .is_ok()
        );
        assert!(
            run_lr_parser(
                &plan,
                &fx.hir,
                &fx.schema,
                &[
                    (num, "1"),
                    (eqeq, "=="),
                    (num, "2"),
                    (eqeq, "=="),
                    (num, "3")
                ],
            )
            .is_err()
        );

        // Ternary mid allows loosest tier: 1 ? 2 ? 3 : 4 : 5
        let (cst, _) = run_lr_parser(
            &plan,
            &fx.hir,
            &fx.schema,
            &[
                (num, "1"),
                (qmark, "?"),
                (num, "2"),
                (qmark, "?"),
                (num, "3"),
                (colon, ":"),
                (num, "4"),
                (colon, ":"),
                (num, "5"),
            ],
        )
        .unwrap();
        assert_eq!(
            cst,
            "(Ternary test=(Lit val=\"1\") \"?\" mid=(Ternary test=(Lit val=\"2\") \"?\" mid=(Lit val=\"3\") \":\" rhs=(Lit val=\"4\")) \":\" rhs=(Lit val=\"5\"))"
        );

        // Ternary right-associativity: 1 ? 2 : 3 ? 4 : 5
        let (cst, _) = run_lr_parser(
            &plan,
            &fx.hir,
            &fx.schema,
            &[
                (num, "1"),
                (qmark, "?"),
                (num, "2"),
                (colon, ":"),
                (num, "3"),
                (qmark, "?"),
                (num, "4"),
                (colon, ":"),
                (num, "5"),
            ],
        )
        .unwrap();
        assert_eq!(
            cst,
            "(Ternary test=(Lit val=\"1\") \"?\" mid=(Lit val=\"2\") \":\" rhs=(Ternary test=(Lit val=\"3\") \"?\" mid=(Lit val=\"4\") \":\" rhs=(Lit val=\"5\")))"
        );
    }

    #[test]
    fn op_rule_empty_tiers_and_struct_fallback() {
        // Test OpRule with tiers.is_empty() and struct-mode rule_node_kind fallback.
        let mut fx = Fixture::new("op_no_tiers");
        let num = fx.term("NUM", "NUM");
        let num_e = fx.term_expr(num);
        let f_val = fx.field("val");
        let l_num = fx.label(f_val, num_e);

        let expr = fx.alloc_rule_placeholder("expr", RuleVisibility::Normal);
        fx.hir.start_rule = expr;
        let nk = fx.node_kind("AtomExpr", NodeOrigin::Rule(expr));
        fx.trees.rule_recipes[expr.index()] = TreeRecipe::Construct {
            kind: nk,
            slots: Vec::new(),
        };

        let op_id = fx.hir.op_rules.alloc(OpRule {
            rule: expr,
            atoms: vec![AltArm {
                expr: l_num,
                variant: None,
                disambig: crate::hir::ArmDisambig::default(),
                span: Span::dummy(),
            }],
            tiers: Vec::new(),
        });
        fx.hir.rules[expr].body = RuleBody::Operators(op_id);

        let plan = build_lr_plan(&fx.hir, &fx.schema, &fx.trees).expect("empty tiers builds");
        let (cst, _) = run_lr_parser(&plan, &fx.hir, &fx.schema, &[(num, "42")]).unwrap();
        assert_eq!(cst, "(AtomExpr val=\"42\")");
    }

    #[test]
    fn inline_rules_repeats_labels_and_o1_stack_depth() {
        // inline pair = k:ID ":" v:NUM;
        // list = "[" items:pair* "]" trailing:("," ID)?;
        let mut fx = Fixture::new("ebnf_labels");
        let id = fx.term("ID", "ID");
        let num = fx.term("NUM", "NUM");
        let lbrack = fx.term("LBRACK", "\"[\"");
        let rbrack = fx.term("RBRACK", "\"]\"");
        let colon = fx.term("COLON", "\":\"");
        let comma = fx.term("COMMA", "\",\"");

        let f_k = fx.field("k");
        let f_v = fx.field("v");
        let f_items = fx.field("items");
        let f_tail = fx.field("tail");

        let pair = fx.alloc_rule_placeholder("pair", RuleVisibility::Inline);
        let list = fx.alloc_rule_placeholder("list", RuleVisibility::Normal);
        fx.hir.start_rule = list;

        let id_e = fx.term_expr(id);
        let num_e = fx.term_expr(num);
        let colon_e = fx.term_expr(colon);
        let k_id = fx.label(f_k, id_e);
        let v_num = fx.label(f_v, num_e);
        let pair_seq = fx.seq(vec![k_id, colon_e, v_num]);
        fx.set_inline_rule(pair, pair_seq);

        let lb_e = fx.term_expr(lbrack);
        let rb_e = fx.term_expr(rbrack);
        let comma_e = fx.term_expr(comma);
        let pair_ref = fx.rule_expr(pair);
        let pairs_star = fx.repeat(pair_ref, 0, None);
        let labeled_items = fx.label(f_items, pairs_star);
        let tail_seq = fx.seq(vec![comma_e, id_e]);
        let tail_opt = fx.repeat(tail_seq, 0, Some(1));
        let labeled_tail = fx.label(f_tail, tail_opt);

        let list_seq = fx.seq(vec![lb_e, labeled_items, labeled_tail, rb_e]);
        fx.set_struct_rule(list, list_seq, "List");

        let plan = build_lr_plan(&fx.hir, &fx.schema, &fx.trees).expect("valid EBNF");

        // Verify labels inside `inline` rule preserved (`k`, `v`), while unlabeled `:` gets `items`,
        // and optional tail gets `tail`.
        let (cst, _) = run_lr_parser(
            &plan,
            &fx.hir,
            &fx.schema,
            &[
                (lbrack, "["),
                (id, "a"),
                (colon, ":"),
                (num, "1"),
                (comma, ","),
                (id, "end"),
                (rbrack, "]"),
            ],
        )
        .unwrap();
        assert_eq!(
            cst,
            "(List \"[\" k=\"a\" items=\":\" v=\"1\" tail=\",\" tail=\"end\" \"]\")"
        );

        // Verify left-recursive `*` keeps LR stack depth O(1) on 2,000 items!
        let mut huge_tokens = vec![(lbrack, "[")];
        for _ in 0..2000 {
            huge_tokens.push((id, "x"));
            huge_tokens.push((colon, ":"));
            huge_tokens.push((num, "7"));
        }
        huge_tokens.push((rbrack, "]"));
        let (_, max_depth) = run_lr_parser(&plan, &fx.hir, &fx.schema, &huge_tokens).unwrap();
        assert!(
            max_depth <= 10,
            "expected O(1) LR stack depth on 2000-item list, got {max_depth}"
        );
    }

    #[test]
    fn dangling_else_conflict_reports_witness_counterexample() {
        // stmt = "if" expr "then" stmt | "if" expr "then" stmt "else" stmt | "s";
        // expr = "e";
        let mut fx = Fixture::new("dangling_else");
        let kw_if = fx.term("IF", "\"if\"");
        let kw_then = fx.term("THEN", "\"then\"");
        let kw_else = fx.term("ELSE", "\"else\"");
        let tok_s = fx.term("S", "\"s\"");
        let tok_e = fx.term("E", "\"e\"");

        let stmt = fx.alloc_rule_placeholder("stmt", RuleVisibility::Normal);
        let expr = fx.alloc_rule_placeholder("expr", RuleVisibility::Normal);
        fx.hir.start_rule = stmt;

        let if_e = fx.term_expr(kw_if);
        let then_e = fx.term_expr(kw_then);
        let else_e = fx.term_expr(kw_else);
        let s_e = fx.term_expr(tok_s);
        let e_e = fx.term_expr(tok_e);
        let stmt_ref = fx.rule_expr(stmt);
        let expr_ref = fx.rule_expr(expr);

        fx.set_struct_rule(expr, e_e, "Expr");
        let arm_if = fx.seq(vec![if_e, expr_ref, then_e, stmt_ref]);
        let arm_if_else = fx.seq(vec![if_e, expr_ref, then_e, stmt_ref, else_e, stmt_ref]);
        fx.set_enum_rule(
            stmt,
            vec![
                (arm_if, Some("If")),
                (arm_if_else, Some("IfElse")),
                (s_e, Some("Simple")),
            ],
        );

        let diags = build_lr_plan(&fx.hir, &fx.schema, &fx.trees)
            .expect_err("dangling else must report conflict");
        assert!(diags.has_errors());
        let d = diags.iter().next().unwrap();
        assert_eq!(d.code, "E_LR_CONFLICT");
        assert!(
            d.message.contains("shift/reduce"),
            "missing conflict kind in: {}",
            d.message
        );
        assert!(
            d.message.contains("\"else\""),
            "missing conflict terminal in: {}",
            d.message
        );
        assert!(
            d.message.contains("stmt ->"),
            "missing production rule in: {}",
            d.message
        );
        assert!(
            d.message.contains("\"if\" \"e\" \"then\" \"s\""),
            "missing shortest witness terminal sequence in: {}",
            d.message
        );
        let notes = d.notes.join("\n");
        assert!(
            notes.contains("\"if\" \"e\" \"then\" \"s\""),
            "missing witness in notes: {notes}"
        );
    }

    #[test]
    fn state_contexts_populated_for_all_states() {
        let mut fx = Fixture::new("ctx");
        let a = fx.term("A", "\"a\"");
        let b = fx.term("B", "\"b\"");
        let start = fx.alloc_rule_placeholder("start", RuleVisibility::Normal);
        let sub = fx.alloc_rule_placeholder("sub", RuleVisibility::Normal);
        fx.hir.start_rule = start;

        let a_e = fx.term_expr(a);
        let b_e = fx.term_expr(b);
        let sub_ref = fx.rule_expr(sub);
        fx.set_struct_rule(sub, b_e, "Sub");
        let seq = fx.seq(vec![a_e, sub_ref]);
        fx.set_struct_rule(start, seq, "Start");

        let plan = build_lr_plan(&fx.hir, &fx.schema, &fx.trees).unwrap();
        assert_eq!(plan.state_contexts.len(), plan.num_states as usize);
        assert!(
            plan.state_contexts.iter().all(|ctx| !ctx.is_empty()),
            "every reachable state should carry rule context"
        );
        assert_eq!(plan.start_rule, start);
        assert_eq!(plan.start_node_kind, fx.trees.rule_node_kind(start));
        assert_eq!(plan.productions[0].lhs, 0);
        assert_eq!(plan.productions[0].rhs_len, 1);
        assert_eq!(plan.productions[0].recipe, TreeRecipe::transparent());
    }

    #[test]
    fn nested_alt_seq_plus_repeat_and_delegating_variant_recipes() {
        // start = deleg | inline_var:"+" (x:ID | y:NUM) entries:(k:ID "=" v:NUM)+;
        // deleg = ID;
        let mut fx = Fixture::new("nested_ebnf");
        let id = fx.term("ID", "ID");
        let num = fx.term("NUM", "NUM");
        let plus = fx.term("PLUS", "\"+\"");
        let eq = fx.term("EQ", "\"=\"");

        let f_x = fx.field("x");
        let f_y = fx.field("y");
        let f_choice = fx.field("choice");
        let f_k = fx.field("k");
        let f_v = fx.field("v");
        let f_entries = fx.field("entries");

        let start = fx.alloc_rule_placeholder("start", RuleVisibility::Normal);
        let deleg = fx.alloc_rule_placeholder("deleg", RuleVisibility::Normal);
        fx.hir.start_rule = start;

        let id_e = fx.term_expr(id);
        let num_e = fx.term_expr(num);
        let plus_e = fx.term_expr(plus);
        let eq_e = fx.term_expr(eq);

        fx.set_struct_rule(deleg, id_e, "Deleg");
        let deleg_ref = fx.rule_expr(deleg);

        let lx = fx.label(f_x, id_e);
        let ly = fx.label(f_y, num_e);
        let nested_alt = fx.alt(vec![(lx, None), (ly, None)]);
        let labeled_alt = fx.label(f_choice, nested_alt);

        let lk = fx.label(f_k, id_e);
        let lv = fx.label(f_v, num_e);
        let entry_seq = fx.seq(vec![lk, eq_e, lv]);
        let entries_plus = fx.repeat(entry_seq, 1, None);
        let labeled_entries = fx.label(f_entries, entries_plus);

        let inline_arm = fx.seq(vec![plus_e, labeled_alt, labeled_entries]);
        fx.set_enum_rule(
            start,
            vec![(deleg_ref, None), (inline_arm, Some("Complex"))],
        );

        let plan = build_lr_plan(&fx.hir, &fx.schema, &fx.trees).expect("valid grammar");

        // Delegating variant production must be Transparent with empty slots.
        assert!(
            plan.productions
                .iter()
                .any(|p| p.lhs == 1 && p.recipe == TreeRecipe::Transparent { slots: Vec::new() })
        );

        let (cst_deleg, _) = run_lr_parser(&plan, &fx.hir, &fx.schema, &[(id, "solo")]).unwrap();
        assert_eq!(cst_deleg, "(Deleg \"solo\")");

        // `x:ID` preserves `x` (over `choice`), `=` gets `entries`, `k`/`v` preserved.
        let (cst_complex, _) = run_lr_parser(
            &plan,
            &fx.hir,
            &fx.schema,
            &[
                (plus, "+"),
                (id, "a"),
                (id, "k1"),
                (eq, "="),
                (num, "1"),
                (id, "k2"),
                (eq, "="),
                (num, "2"),
            ],
        )
        .unwrap();
        assert_eq!(
            cst_complex,
            "(Complex \"+\" x=\"a\" k=\"k1\" entries=\"=\" v=\"1\" k=\"k2\" entries=\"=\" v=\"2\")"
        );

        // Verify `+` left recursion also keeps LR stack O(1) on 1,500 items.
        let mut toks = vec![(plus, "+"), (num, "0")];
        for _ in 0..1500 {
            toks.push((id, "k"));
            toks.push((eq, "="));
            toks.push((num, "1"));
        }
        let (_, max_depth) = run_lr_parser(&plan, &fx.hir, &fx.schema, &toks).unwrap();
        assert!(
            max_depth <= 12,
            "expected O(1) stack depth, got {max_depth}"
        );
    }

    #[test]
    fn op_rule_multi_token_operators_and_struct_mode_fallback() {
        // Struct-mode OpRule where operator tokens are multi-part sequences with labels:
        // expr = NUM | expr (kw:"as" ty:ID) expr
        let mut fx = Fixture::new("op_multitok");
        let num = fx.term("NUM", "NUM");
        let kw_as = fx.term("AS", "\"as\"");
        let id = fx.term("ID", "ID");

        let f_lhs = fx.field("lhs");
        let f_rhs = fx.field("rhs");
        let f_kw = fx.field("kw");
        let f_ty = fx.field("ty");
        let f_val = fx.field("val");

        let expr = fx.alloc_rule_placeholder("expr", RuleVisibility::Normal);
        fx.hir.start_rule = expr;
        let nk = fx.node_kind("ExprNode", NodeOrigin::Rule(expr));
        fx.trees.rule_recipes[expr.index()] = TreeRecipe::Construct {
            kind: nk,
            slots: Vec::new(),
        };

        let num_e = fx.term_expr(num);
        let val_num = fx.label(f_val, num_e);
        let as_e = fx.term_expr(kw_as);
        let id_e = fx.term_expr(id);
        let l_kw = fx.label(f_kw, as_e);
        let l_ty = fx.label(f_ty, id_e);
        let op_seq = fx.seq(vec![l_kw, l_ty]);

        let op_id = fx.hir.op_rules.alloc(OpRule {
            rule: expr,
            atoms: vec![AltArm {
                expr: val_num,
                variant: None,
                disambig: crate::hir::ArmDisambig::default(),
                span: Span::dummy(),
            }],
            tiers: vec![OpTier {
                kind: TierKind::Infix(Associativity::Left),
                arms: vec![OpArm {
                    variant: None,
                    form: OpForm::Binary {
                        lhs_field: f_lhs,
                        op: op_seq,
                        rhs_field: f_rhs,
                    },
                    raw_expr: op_seq,
                    disambig: crate::hir::ArmDisambig::default(),
                    span: Span::dummy(),
                }],
                span: Span::dummy(),
            }],
        });
        fx.hir.rules[expr].body = RuleBody::Operators(op_id);
        // Intentionally leave `op_arm_recipes` empty to test struct-mode fallback to `rule_node_kind`.

        let plan = build_lr_plan(&fx.hir, &fx.schema, &fx.trees).expect("valid op rule");
        let bad_res = run_lr_parser(
            &plan,
            &fx.hir,
            &fx.schema,
            &[
                (num, "1"),
                (kw_as, "as"),
                (id, "i64"),
                (kw_as, "as"),
                (id, "u64"),
                (num, "2"),
            ],
        );
        assert!(bad_res.is_err()); // invalid input `1 as i64 as u64 2`

        let (cst, _) = run_lr_parser(
            &plan,
            &fx.hir,
            &fx.schema,
            &[
                (num, "1"),
                (kw_as, "as"),
                (id, "i64"),
                (num, "2"),
                (kw_as, "as"),
                (id, "u64"),
                (num, "3"),
            ],
        )
        .unwrap();
        assert_eq!(
            cst,
            "(ExprNode lhs=(ExprNode lhs=(ExprNode val=\"1\") kw=\"as\" ty=\"i64\" rhs=(ExprNode val=\"2\")) kw=\"as\" ty=\"u64\" rhs=(ExprNode val=\"3\"))"
        );
    }

    #[test]
    fn nullable_start_rule_and_error_cases() {
        // 1. Nullable start rule: start = "a"?;
        let mut fx = Fixture::new("nullable_start");
        let ta = fx.term("A", "\"a\"");
        let start = fx.alloc_rule_placeholder("start", RuleVisibility::Normal);
        fx.hir.start_rule = start;
        let ta_e = fx.term_expr(ta);
        let opt_a = fx.repeat(ta_e, 0, Some(1));
        fx.set_struct_rule(start, opt_a, "Start");

        assert_matches_canonical_oracle(&fx.hir, &fx.schema, &fx.trees);
        let plan = build_lr_plan(&fx.hir, &fx.schema, &fx.trees).unwrap();
        assert_eq!(
            run_lr_parser(&plan, &fx.hir, &fx.schema, &[]).unwrap().0,
            "(Start)"
        );
        assert_eq!(
            run_lr_parser(&plan, &fx.hir, &fx.schema, &[(ta, "a")])
                .unwrap()
                .0,
            "(Start \"a\")"
        );

        // 2. Invalid start rule yields error diagnostic without panic.
        let bad_hir = Hir::new("invalid", SourceMap::new());
        let diags = build_lr_plan(&bad_hir, &Schema::default(), &TreePlan::default()).unwrap_err();
        assert_eq!(diags.iter().next().unwrap().code, "E_LR_INVALID_START");

        // 3. Ambiguous nullable start loop (`start = start opt; opt = "a"?`) catches conflict on EOF!
        let mut ambig = Fixture::new("ambig_eof");
        let ta2 = ambig.term("A", "\"a\"");
        let s2 = ambig.alloc_rule_placeholder("start", RuleVisibility::Normal);
        let opt2 = ambig.alloc_rule_placeholder("opt", RuleVisibility::Normal);
        ambig.hir.start_rule = s2;
        let ta2_e = ambig.term_expr(ta2);
        let opt_body = ambig.repeat(ta2_e, 0, Some(1));
        ambig.set_struct_rule(opt2, opt_body, "Opt");
        let s2_ref = ambig.rule_expr(s2);
        let opt2_ref = ambig.rule_expr(opt2);
        let s2_body = ambig.seq(vec![s2_ref, opt2_ref]);
        ambig.set_struct_rule(s2, s2_body, "Start");

        let ambig_diags = build_lr_plan(&ambig.hir, &ambig.schema, &ambig.trees).unwrap_err();
        assert_eq!(ambig_diags.iter().next().unwrap().code, "E_LR_CONFLICT");
    }

    #[test]
    fn ielr_resolves_classic_lr1_not_lalr1() {
        // Classic LR(1) \ LALR(1):
        // S -> "a" A "d" | "b" B "d" | "a" B "e" | "b" A "e"
        // A -> "c"; B -> "c"
        let mut fx = Fixture::new("ielr_classic");
        let ta = fx.term("A", "\"a\"");
        let tb = fx.term("B", "\"b\"");
        let tc = fx.term("C", "\"c\"");
        let td = fx.term("D", "\"d\"");
        let te = fx.term("E", "\"e\"");

        let s = fx.alloc_rule_placeholder("s", RuleVisibility::Normal);
        let ra = fx.alloc_rule_placeholder("ra", RuleVisibility::Normal);
        let rb = fx.alloc_rule_placeholder("rb", RuleVisibility::Normal);
        fx.hir.start_rule = s;

        let ra_ref = fx.rule_expr(ra);
        let rb_ref = fx.rule_expr(rb);
        let ta_e = fx.term_expr(ta);
        let tb_e = fx.term_expr(tb);
        let tc_e = fx.term_expr(tc);
        let td_e = fx.term_expr(td);
        let te_e = fx.term_expr(te);

        fx.set_struct_rule(ra, tc_e, "A");
        fx.set_struct_rule(rb, tc_e, "B");

        let arm1 = fx.seq(vec![ta_e, ra_ref, td_e]);
        let arm2 = fx.seq(vec![tb_e, rb_ref, td_e]);
        let arm3 = fx.seq(vec![ta_e, rb_ref, te_e]);
        let arm4 = fx.seq(vec![tb_e, ra_ref, te_e]);
        fx.set_enum_rule(
            s,
            vec![
                (arm1, Some("S1")),
                (arm2, Some("S2")),
                (arm3, Some("S3")),
                (arm4, Some("S4")),
            ],
        );

        assert!(build_lr_plan(&fx.hir, &fx.schema, &fx.trees).is_err());
        assert_matches_canonical_oracle(&fx.hir, &fx.schema, &fx.trees);

        let plan = build_ielr_plan(&fx.hir, &fx.schema, &fx.trees).expect("IELR succeeds");
        assert_eq!(plan.kind, LrKind::Ielr);
        assert!(plan.num_states > plan.lr0_states);

        assert_eq!(
            run_lr_parser(
                &plan,
                &fx.hir,
                &fx.schema,
                &[(ta, "a"), (tc, "c"), (td, "d")]
            )
            .unwrap()
            .0,
            "(S1 \"a\" (A \"c\") \"d\")"
        );
        assert_eq!(
            run_lr_parser(
                &plan,
                &fx.hir,
                &fx.schema,
                &[(tb, "b"), (tc, "c"), (td, "d")]
            )
            .unwrap()
            .0,
            "(S2 \"b\" (B \"c\") \"d\")"
        );
        assert_eq!(
            run_lr_parser(
                &plan,
                &fx.hir,
                &fx.schema,
                &[(ta, "a"), (tc, "c"), (te, "e")]
            )
            .unwrap()
            .0,
            "(S3 \"a\" (B \"c\") \"e\")"
        );
        assert_eq!(
            run_lr_parser(
                &plan,
                &fx.hir,
                &fx.schema,
                &[(tb, "b"), (tc, "c"), (te, "e")]
            )
            .unwrap()
            .0,
            "(S4 \"b\" (A \"c\") \"e\")"
        );
    }

    #[test]
    fn ielr_resolves_multi_hop_propagation_lr1_not_lalr1() {
        // Multi-hop propagation chain:
        // S -> "a" X "d" | "b" Y "d" | "a" Y "e" | "b" X "e"
        // X -> "x" A
        // Y -> "x" B
        // A -> "c" "y"
        // B -> "c" "y"
        let mut fx = Fixture::new("ielr_multihop");
        let ta = fx.term("A", "\"a\"");
        let tb = fx.term("B", "\"b\"");
        let tc = fx.term("C", "\"c\"");
        let td = fx.term("D", "\"d\"");
        let te = fx.term("E", "\"e\"");
        let tx = fx.term("X", "\"x\"");
        let ty = fx.term("Y", "\"y\"");

        let s = fx.alloc_rule_placeholder("s", RuleVisibility::Normal);
        let rx = fx.alloc_rule_placeholder("rx", RuleVisibility::Normal);
        let ry = fx.alloc_rule_placeholder("ry", RuleVisibility::Normal);
        let ra = fx.alloc_rule_placeholder("ra", RuleVisibility::Normal);
        let rb = fx.alloc_rule_placeholder("rb", RuleVisibility::Normal);
        fx.hir.start_rule = s;

        let ta_e = fx.term_expr(ta);
        let tb_e = fx.term_expr(tb);
        let tc_e = fx.term_expr(tc);
        let td_e = fx.term_expr(td);
        let te_e = fx.term_expr(te);
        let tx_e = fx.term_expr(tx);
        let ty_e = fx.term_expr(ty);

        let cy1 = fx.seq(vec![tc_e, ty_e]);
        let cy2 = fx.seq(vec![tc_e, ty_e]);
        fx.set_struct_rule(ra, cy1, "A");
        fx.set_struct_rule(rb, cy2, "B");

        let ra_ref = fx.rule_expr(ra);
        let rb_ref = fx.rule_expr(rb);
        let xa = fx.seq(vec![tx_e, ra_ref]);
        let xb = fx.seq(vec![tx_e, rb_ref]);
        fx.set_struct_rule(rx, xa, "X");
        fx.set_struct_rule(ry, xb, "Y");

        let rx_ref = fx.rule_expr(rx);
        let ry_ref = fx.rule_expr(ry);
        let arm1 = fx.seq(vec![ta_e, rx_ref, td_e]);
        let arm2 = fx.seq(vec![tb_e, ry_ref, td_e]);
        let arm3 = fx.seq(vec![ta_e, ry_ref, te_e]);
        let arm4 = fx.seq(vec![tb_e, rx_ref, te_e]);
        fx.set_enum_rule(
            s,
            vec![
                (arm1, Some("S1")),
                (arm2, Some("S2")),
                (arm3, Some("S3")),
                (arm4, Some("S4")),
            ],
        );

        assert!(build_lr_plan(&fx.hir, &fx.schema, &fx.trees).is_err());
        assert_matches_canonical_oracle(&fx.hir, &fx.schema, &fx.trees);

        let plan = build_ielr_plan(&fx.hir, &fx.schema, &fx.trees).expect("IELR succeeds");
        assert!(plan.num_states > plan.lr0_states);
        assert_eq!(
            run_lr_parser(
                &plan,
                &fx.hir,
                &fx.schema,
                &[(ta, "a"), (tx, "x"), (tc, "c"), (ty, "y"), (td, "d")]
            )
            .unwrap()
            .0,
            "(S1 \"a\" (X \"x\" (A \"c\" \"y\")) \"d\")"
        );
        assert_eq!(
            run_lr_parser(
                &plan,
                &fx.hir,
                &fx.schema,
                &[(ta, "a"), (tx, "x"), (tc, "c"), (ty, "y"), (te, "e")]
            )
            .unwrap()
            .0,
            "(S3 \"a\" (Y \"x\" (B \"c\" \"y\")) \"e\")"
        );
    }

    #[test]
    fn ielr_resolves_epsilon_reduction_lr1_not_lalr1() {
        // Non-kernel epsilon reduction in closure:
        // S -> "a" X "d" | "b" Y "d" | "a" Y "e" | "b" X "e"
        // X -> "c" A; Y -> "c" B; A -> ; B -> ;
        let mut fx = Fixture::new("ielr_epsilon");
        let ta = fx.term("A", "\"a\"");
        let tb = fx.term("B", "\"b\"");
        let tc = fx.term("C", "\"c\"");
        let td = fx.term("D", "\"d\"");
        let te = fx.term("E", "\"e\"");

        let s = fx.alloc_rule_placeholder("s", RuleVisibility::Normal);
        let rx = fx.alloc_rule_placeholder("rx", RuleVisibility::Normal);
        let ry = fx.alloc_rule_placeholder("ry", RuleVisibility::Normal);
        let ra = fx.alloc_rule_placeholder("ra", RuleVisibility::Normal);
        let rb = fx.alloc_rule_placeholder("rb", RuleVisibility::Normal);
        fx.hir.start_rule = s;

        let ta_e = fx.term_expr(ta);
        let tb_e = fx.term_expr(tb);
        let tc_e = fx.term_expr(tc);
        let td_e = fx.term_expr(td);
        let te_e = fx.term_expr(te);
        let emp_a = fx.empty_expr();
        let emp_b = fx.empty_expr();

        fx.set_struct_rule(ra, emp_a, "A");
        fx.set_struct_rule(rb, emp_b, "B");

        let ra_ref = fx.rule_expr(ra);
        let rb_ref = fx.rule_expr(rb);
        let ca = fx.seq(vec![tc_e, ra_ref]);
        let cb = fx.seq(vec![tc_e, rb_ref]);
        fx.set_struct_rule(rx, ca, "X");
        fx.set_struct_rule(ry, cb, "Y");

        let rx_ref = fx.rule_expr(rx);
        let ry_ref = fx.rule_expr(ry);
        let arm1 = fx.seq(vec![ta_e, rx_ref, td_e]);
        let arm2 = fx.seq(vec![tb_e, ry_ref, td_e]);
        let arm3 = fx.seq(vec![ta_e, ry_ref, te_e]);
        let arm4 = fx.seq(vec![tb_e, rx_ref, te_e]);
        fx.set_enum_rule(
            s,
            vec![
                (arm1, Some("S1")),
                (arm2, Some("S2")),
                (arm3, Some("S3")),
                (arm4, Some("S4")),
            ],
        );

        assert!(build_lr_plan(&fx.hir, &fx.schema, &fx.trees).is_err());
        assert_matches_canonical_oracle(&fx.hir, &fx.schema, &fx.trees);

        let plan = build_ielr_plan(&fx.hir, &fx.schema, &fx.trees).expect("IELR succeeds");
        assert!(plan.num_states > plan.lr0_states);
        assert_eq!(
            run_lr_parser(
                &plan,
                &fx.hir,
                &fx.schema,
                &[(ta, "a"), (tc, "c"), (td, "d")]
            )
            .unwrap()
            .0,
            "(S1 \"a\" (X \"c\" (A)) \"d\")"
        );
        assert_eq!(
            run_lr_parser(
                &plan,
                &fx.hir,
                &fx.schema,
                &[(ta, "a"), (tc, "c"), (te, "e")]
            )
            .unwrap()
            .0,
            "(S3 \"a\" (Y \"c\" (B)) \"e\")"
        );
        assert_eq!(
            run_lr_parser(
                &plan,
                &fx.hir,
                &fx.schema,
                &[(tb, "b"), (tc, "c"), (td, "d")]
            )
            .unwrap()
            .0,
            "(S2 \"b\" (Y \"c\" (B)) \"d\")"
        );
    }

    #[test]
    fn ielr_resolves_cyclic_lr1_not_lalr1() {
        // Pullback and forward splitting across LR(0) cycle on `"x"`:
        // S -> "a" L "d" | "b" R "d" | "a" R "e" | "b" L "e"
        // L -> "x" L | "c"; R -> "x" R | "c"
        let mut fx = Fixture::new("ielr_cycle");
        let ta = fx.term("A", "\"a\"");
        let tb = fx.term("B", "\"b\"");
        let tc = fx.term("C", "\"c\"");
        let td = fx.term("D", "\"d\"");
        let te = fx.term("E", "\"e\"");
        let tx = fx.term("X", "\"x\"");

        let s = fx.alloc_rule_placeholder("s", RuleVisibility::Normal);
        let rl = fx.alloc_rule_placeholder("rl", RuleVisibility::Normal);
        let rr = fx.alloc_rule_placeholder("rr", RuleVisibility::Normal);
        fx.hir.start_rule = s;

        let ta_e = fx.term_expr(ta);
        let tb_e = fx.term_expr(tb);
        let tc_e = fx.term_expr(tc);
        let td_e = fx.term_expr(td);
        let te_e = fx.term_expr(te);
        let tx_e = fx.term_expr(tx);

        let rl_ref = fx.rule_expr(rl);
        let rr_ref = fx.rule_expr(rr);
        let l_rec = fx.seq(vec![tx_e, rl_ref]);
        let r_rec = fx.seq(vec![tx_e, rr_ref]);
        fx.set_enum_rule(rl, vec![(l_rec, Some("LRec")), (tc_e, Some("LBase"))]);
        fx.set_enum_rule(rr, vec![(r_rec, Some("RRec")), (tc_e, Some("RBase"))]);

        let arm1 = fx.seq(vec![ta_e, rl_ref, td_e]);
        let arm2 = fx.seq(vec![tb_e, rr_ref, td_e]);
        let arm3 = fx.seq(vec![ta_e, rr_ref, te_e]);
        let arm4 = fx.seq(vec![tb_e, rl_ref, te_e]);
        fx.set_enum_rule(
            s,
            vec![
                (arm1, Some("S1")),
                (arm2, Some("S2")),
                (arm3, Some("S3")),
                (arm4, Some("S4")),
            ],
        );

        assert!(build_lr_plan(&fx.hir, &fx.schema, &fx.trees).is_err());
        assert_matches_canonical_oracle(&fx.hir, &fx.schema, &fx.trees);

        let plan = build_ielr_plan(&fx.hir, &fx.schema, &fx.trees).expect("IELR succeeds");
        assert!(plan.num_states > plan.lr0_states);
        assert_eq!(
            run_lr_parser(
                &plan,
                &fx.hir,
                &fx.schema,
                &[(ta, "a"), (tx, "x"), (tx, "x"), (tc, "c"), (td, "d")]
            )
            .unwrap()
            .0,
            "(S1 \"a\" (LRec \"x\" (LRec \"x\" (LBase \"c\"))) \"d\")"
        );
        assert_eq!(
            run_lr_parser(
                &plan,
                &fx.hir,
                &fx.schema,
                &[(ta, "a"), (tx, "x"), (tx, "x"), (tc, "c"), (te, "e")]
            )
            .unwrap()
            .0,
            "(S3 \"a\" (RRec \"x\" (RRec \"x\" (RBase \"c\"))) \"e\")"
        );
    }

    #[test]
    fn ielr_fast_path_zero_splits_on_lalr_clean_grammars() {
        // Non-SLR Dragon Book Ex. 4.48 / 4.54: LALR(1)-clean -> IELR adds 0 split states.
        let mut fx = Fixture::new("non_slr_ielr");
        let eq = fx.term("EQ", "\"=\"");
        let star = fx.term("STAR", "\"*\"");
        let id = fx.term("ID", "\"id\"");

        let s = fx.alloc_rule_placeholder("s", RuleVisibility::Normal);
        let l = fx.alloc_rule_placeholder("l", RuleVisibility::Normal);
        let r = fx.alloc_rule_placeholder("r", RuleVisibility::Normal);
        fx.hir.start_rule = s;

        let l_ref = fx.rule_expr(l);
        let r_ref = fx.rule_expr(r);
        let eq_e = fx.term_expr(eq);
        let star_e = fx.term_expr(star);
        let id_e = fx.term_expr(id);

        let assign_arm = fx.seq(vec![l_ref, eq_e, r_ref]);
        fx.set_enum_rule(s, vec![(assign_arm, Some("Assign")), (r_ref, None)]);
        let deref_arm = fx.seq(vec![star_e, r_ref]);
        fx.set_enum_rule(l, vec![(deref_arm, Some("Deref")), (id_e, Some("Id"))]);
        fx.set_struct_rule(r, l_ref, "RNode");

        let lalr = build_lr_plan(&fx.hir, &fx.schema, &fx.trees).expect("LALR succeeds");
        let ielr = build_ielr_plan(&fx.hir, &fx.schema, &fx.trees).expect("IELR succeeds");
        assert_eq!(ielr.kind, LrKind::Ielr);
        assert_eq!(ielr.lr0_states, lalr.num_states);
        assert_eq!(ielr.num_states, ielr.lr0_states);
        let (lalr_cst, _) = run_lr_parser(
            &lalr,
            &fx.hir,
            &fx.schema,
            &[(star, "*"), (id, "x"), (eq, "="), (id, "y")],
        )
        .unwrap();
        let (ielr_cst, _) = run_lr_parser(
            &ielr,
            &fx.hir,
            &fx.schema,
            &[(star, "*"), (id, "x"), (eq, "="), (id, "y")],
        )
        .unwrap();
        assert_eq!(lalr_cst, ielr_cst);
    }

    #[test]
    fn ielr_rejects_genuine_non_lr1_grammars() {
        // Dangling else (genuine S/R ambiguity) is still rejected by IELR(1) with E_LR_CONFLICT.
        let mut fx = Fixture::new("ielr_dangling_else");
        let kw_if = fx.term("IF", "\"if\"");
        let kw_then = fx.term("THEN", "\"then\"");
        let kw_else = fx.term("ELSE", "\"else\"");
        let tok_s = fx.term("S", "\"s\"");
        let tok_e = fx.term("E", "\"e\"");

        let stmt = fx.alloc_rule_placeholder("stmt", RuleVisibility::Normal);
        let expr = fx.alloc_rule_placeholder("expr", RuleVisibility::Normal);
        fx.hir.start_rule = stmt;

        let if_e = fx.term_expr(kw_if);
        let then_e = fx.term_expr(kw_then);
        let else_e = fx.term_expr(kw_else);
        let s_e = fx.term_expr(tok_s);
        let e_e = fx.term_expr(tok_e);
        let stmt_ref = fx.rule_expr(stmt);
        let expr_ref = fx.rule_expr(expr);

        fx.set_struct_rule(expr, e_e, "Expr");
        let arm_if = fx.seq(vec![if_e, expr_ref, then_e, stmt_ref]);
        let arm_if_else = fx.seq(vec![if_e, expr_ref, then_e, stmt_ref, else_e, stmt_ref]);
        fx.set_enum_rule(
            stmt,
            vec![
                (arm_if, Some("If")),
                (arm_if_else, Some("IfElse")),
                (s_e, Some("Simple")),
            ],
        );

        let diags = build_ielr_plan(&fx.hir, &fx.schema, &fx.trees)
            .expect_err("genuine ambiguity must still fail IELR(1)");
        let d = diags.iter().next().unwrap();
        assert_eq!(d.code, "E_LR_CONFLICT");
        assert!(d.message.contains("shift/reduce"));
    }

    #[test]
    fn ielr_eliminates_spurious_rr_even_with_unrelated_sr_conflict() {
        // Grammar with both an LALR-only R/R conflict and a genuine S/R conflict:
        // S -> "a" A "d" | "b" B "d" | "a" B "e" | "b" A "e" | "z" D
        // A -> "c"; B -> "c"
        // D -> "if" "e" "then" D | "if" "e" "then" D "else" D | "s"
        let mut fx = Fixture::new("ielr_mixed_sr_rr");
        let ta = fx.term("A", "\"a\"");
        let tb = fx.term("B", "\"b\"");
        let tc = fx.term("C", "\"c\"");
        let td = fx.term("D", "\"d\"");
        let te = fx.term("E", "\"e\"");
        let tz = fx.term("Z", "\"z\"");
        let kw_if = fx.term("IF", "\"if\"");
        let kw_then = fx.term("THEN", "\"then\"");
        let kw_else = fx.term("ELSE", "\"else\"");
        let ts = fx.term("S", "\"s\"");

        let s = fx.alloc_rule_placeholder("s", RuleVisibility::Normal);
        let ra = fx.alloc_rule_placeholder("ra", RuleVisibility::Normal);
        let rb = fx.alloc_rule_placeholder("rb", RuleVisibility::Normal);
        let rd = fx.alloc_rule_placeholder("rd", RuleVisibility::Normal);
        fx.hir.start_rule = s;

        let ta_e = fx.term_expr(ta);
        let tb_e = fx.term_expr(tb);
        let tc_e = fx.term_expr(tc);
        let td_e = fx.term_expr(td);
        let te_e = fx.term_expr(te);
        let tz_e = fx.term_expr(tz);
        let if_e = fx.term_expr(kw_if);
        let then_e = fx.term_expr(kw_then);
        let else_e = fx.term_expr(kw_else);
        let ts_e = fx.term_expr(ts);

        fx.set_struct_rule(ra, tc_e, "A");
        fx.set_struct_rule(rb, tc_e, "B");
        let rd_ref = fx.rule_expr(rd);
        let d_if = fx.seq(vec![if_e, te_e, then_e, rd_ref]);
        let d_if_else = fx.seq(vec![if_e, te_e, then_e, rd_ref, else_e, rd_ref]);
        fx.set_enum_rule(
            rd,
            vec![
                (d_if, Some("DIf")),
                (d_if_else, Some("DIfElse")),
                (ts_e, Some("DSimple")),
            ],
        );

        let ra_ref = fx.rule_expr(ra);
        let rb_ref = fx.rule_expr(rb);
        let arm1 = fx.seq(vec![ta_e, ra_ref, td_e]);
        let arm2 = fx.seq(vec![tb_e, rb_ref, td_e]);
        let arm3 = fx.seq(vec![ta_e, rb_ref, te_e]);
        let arm4 = fx.seq(vec![tb_e, ra_ref, te_e]);
        let arm5 = fx.seq(vec![tz_e, rd_ref]);
        fx.set_enum_rule(
            s,
            vec![
                (arm1, Some("S1")),
                (arm2, Some("S2")),
                (arm3, Some("S3")),
                (arm4, Some("S4")),
                (arm5, Some("S5")),
            ],
        );

        let lalr_diags = build_lr_plan(&fx.hir, &fx.schema, &fx.trees).unwrap_err();
        assert!(
            lalr_diags
                .iter()
                .any(|d| d.message.contains("reduce/reduce")),
            "LALR must report reduce/reduce conflict"
        );
        assert!(
            lalr_diags
                .iter()
                .any(|d| d.message.contains("shift/reduce")),
            "LALR must also report shift/reduce conflict"
        );

        let ielr_diags = build_ielr_plan(&fx.hir, &fx.schema, &fx.trees).unwrap_err();
        assert!(
            !ielr_diags
                .iter()
                .any(|d| d.message.contains("reduce/reduce")),
            "IELR must eliminate spurious reduce/reduce conflicts, got: {:?}",
            ielr_diags.iter().map(|d| &d.message).collect::<Vec<_>>()
        );
        assert!(
            ielr_diags
                .iter()
                .any(|d| d.message.contains("shift/reduce")),
            "IELR must still report the genuine shift/reduce conflict"
        );
    }
}
