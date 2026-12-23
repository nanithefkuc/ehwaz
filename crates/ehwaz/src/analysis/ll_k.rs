use std::collections::BTreeSet;

use fixedbitset::FixedBitSet;
use rustc_hash::FxHashSet;

use crate::analysis::facts::{
    collect_expr_first1, expr_nullable, propagate_follow1_expr, union_changed,
};
use crate::analysis::{DecisionAnalysis, GrammarFacts, LlAnalysis, OpArmLookahead, OpRuleAnalysis};
use crate::arena::{ExprId, Idx, OpRuleId, RuleId, TermId};
use crate::diagnostic::{Diagnostic, Diagnostics, Severity};
use crate::hir::{ExprKind, Hir, OpForm, RuleBody};
use crate::plan::{DecisionKind, LookaheadSym};
use crate::span::Span;

type FirstKSet = BTreeSet<Vec<LookaheadSym>>;
type ResolveConflict = (usize, usize, Vec<LookaheadSym>);

#[derive(Debug, Clone, Copy)]
enum ContItem {
    Expr(ExprId),
    Star(ExprId),
    Opt(ExprId),
    Rule(RuleId),
}

/// A single continuation frame in a bottom-to-top suffix stack (`last()` is top).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
enum StepItem {
    Expr(ExprId),
    Rule(RuleId),
    Star(ExprId),
    RepeatRem {
        body: ExprId,
        rem_min: u32,
        rem_max: Option<u32>,
    },
    OpLedLoop(OpRuleId),
    ExitRule(RuleId),
    ExitOpExternal(OpRuleId),
}

/// Extract a sorted, deduplicated non-empty terminal set from a single-terminal
/// or flat terminal-alternation predicate expression (`&T`, `!T`, `&(A | B)`, `!(A | B)`).
/// Returns `None` for general multi-token or non-terminal PEG predicates.
pub(crate) fn extract_ll_pred_terms(hir: &Hir, expr: ExprId) -> Option<Vec<TermId>> {
    fn collect(hir: &Hir, expr: ExprId, out: &mut Vec<TermId>) -> bool {
        match &hir.exprs[expr].kind {
            ExprKind::Term(tid) => {
                out.push(*tid);
                true
            }
            ExprKind::Alt(arms) if !arms.is_empty() => {
                for arm in arms {
                    if !collect(hir, arm.expr, out) {
                        return false;
                    }
                }
                true
            }
            _ => false,
        }
    }

    let mut terms = Vec::new();
    if !collect(hir, expr, &mut terms) || terms.is_empty() {
        return None;
    }
    terms.sort_unstable();
    terms.dedup();
    Some(terms)
}

fn expr_contains_pred(hir: &Hir, expr: ExprId) -> bool {
    match &hir.exprs[expr].kind {
        ExprKind::And(_) | ExprKind::Not(_) => true,
        ExprKind::Empty | ExprKind::Term(_) | ExprKind::Rule(_) | ExprKind::Adjacent => false,
        ExprKind::Label { body, .. } | ExprKind::Repeat { body, .. } => {
            expr_contains_pred(hir, *body)
        }
        ExprKind::Seq(items) => items.iter().any(|&e| expr_contains_pred(hir, e)),
        ExprKind::Alt(arms) => arms.iter().any(|a| expr_contains_pred(hir, a.expr)),
    }
}

type StepState = Vec<StepItem>;

/// Perform LL(k) lookahead analysis (with per-decision auto-`k` up to `max_k`)
/// and Pratt operator `nud`/`led`/external-FOLLOW checks over `hir`.
pub fn analyze_ll(hir: &Hir, facts: &GrammarFacts, max_k: u8) -> Result<LlAnalysis, Diagnostics> {
    let mut diags = Diagnostics::new();

    for span in hir.collect_reachable_disambig_spans(|rid| facts.is_reachable(rid)) {
        diags.push(
            Diagnostic::error(
                "E_ENGINE_UNSUPPORTED_FEATURE",
                "GLR disambiguation annotations (`@prefer`, `@avoid`, `@longest`, `@shortest`) are not supported by the `ll` engine",
            )
            .with_label(span, "unsupported outside `--engine glr`"),
        );
    }

    for (rid, rule) in hir.rules.iter() {
        if facts.is_reachable(rid) {
            if !facts.is_productive(rid) {
                diags.push(
                    Diagnostic::error(
                        "E_GRAMMAR_UNPRODUCTIVE",
                        format!(
                            "rule `{}` is unproductive (cannot derive any terminal string)",
                            rule.name
                        ),
                    )
                    .with_label(rule.span, "unproductive rule"),
                );
            }
        } else {
            diags.push(
                Diagnostic::warning(
                    "W_GRAMMAR_UNREACHABLE",
                    format!("rule `{}` is unreachable from start rule", rule.name),
                )
                .with_label(rule.span, "unreachable rule"),
            );
        }
    }

    for cycle in &facts.left_recursive_cycles {
        if cycle.is_empty() {
            continue;
        }
        let mut names: Vec<&str> = cycle
            .iter()
            .map(|&rid| hir.rules[rid].name.as_str())
            .collect();
        if let Some(&first_name) = names.first() {
            names.push(first_name);
        }
        let cycle_str = names.join(" -> ");
        let mut diag = Diagnostic::error(
            "E_LL_LEFT_RECURSION",
            format!("left recursion detected in LL grammar: {cycle_str}"),
        )
        .with_label(hir.rules[cycle[0]].span, "left-recursive cycle starts here");
        for &other in &cycle[1..] {
            diag = diag.with_secondary(hir.rules[other].span, "cycle continues through here");
        }
        diags.push(diag);
    }

    if diags.has_errors() {
        return Err(diags);
    }

    let max_k = max_k.max(1);
    let mut ctx = LlCtx::new(hir, facts, max_k);

    for (rid, rule) in hir.rules.iter() {
        if !facts.is_reachable(rid) {
            continue;
        }
        match rule.body {
            RuleBody::Ebnf(expr) => {
                ctx.collect_decisions(rid, expr, &[]);
            }
            RuleBody::Operators(op_id) => {
                ctx.collect_op_inner_decisions(op_id);
            }
        }
    }

    for (op_id, op_rule) in hir.op_rules.iter() {
        if !facts.is_reachable(op_rule.rule) {
            continue;
        }
        if let Some(op_analysis) = ctx.analyze_op_rule(op_id) {
            ctx.analysis.op_rules[op_id.index()] = Some(op_analysis);
        }
    }

    diags.extend(ctx.errors);

    if diags.has_errors() {
        Err(diags)
    } else {
        for diag in diags.into_vec() {
            if diag.severity == Severity::Warning {
                ctx.analysis.warnings.push(diag);
            }
        }
        Ok(ctx.analysis)
    }
}

/// Compute `FIRST_k(expr)` as sorted, deduplicated lookahead tuples up to length `k`.
pub fn expr_first_k(
    hir: &Hir,
    facts: &GrammarFacts,
    expr: ExprId,
    k: usize,
) -> Vec<Vec<LookaheadSym>> {
    if k == 0 {
        return vec![Vec::new()];
    }
    let rule_first_k = compute_first_k_table_with_facts(hir, facts, k);
    eval_expr_first_k(hir, expr, k, &rule_first_k)
        .into_iter()
        .collect()
}

/// Compute `FIRST_k(exprs)` for a sequence of expressions as sorted, deduplicated tuples.
pub fn seq_first_k(
    hir: &Hir,
    facts: &GrammarFacts,
    exprs: &[ExprId],
    k: usize,
) -> Vec<Vec<LookaheadSym>> {
    if k == 0 {
        return vec![Vec::new()];
    }
    let rule_first_k = compute_first_k_table_with_facts(hir, facts, k);
    let mut acc = BTreeSet::new();
    acc.insert(Vec::new());
    for &expr in exprs {
        let part = eval_expr_first_k(hir, expr, k, &rule_first_k);
        acc = concat_k(&acc, &part, k);
    }
    acc.into_iter().collect()
}

struct LlCtx<'a> {
    hir: &'a Hir,
    facts: &'a GrammarFacts,
    max_k: u8,
    expr_first1: Vec<FixedBitSet>,
    expr_nullable: Vec<bool>,
    expr_has_pred: Vec<bool>,
    op_led_first1: Vec<FixedBitSet>,
    op_ext_follow1: Vec<FixedBitSet>,
    /// Inverted caller graph: for each `callee` rule, every unique bottom-to-top
    /// continuation stack (ending with `ExitRule(caller)` at index 0) that follows
    /// a call to `callee`.
    callers: Vec<Vec<StepState>>,
    /// External callers for each `OpRule` (excludes `op_id`'s own `lhs` transitions).
    op_ext_callers: Vec<Vec<StepState>>,
    analysis: LlAnalysis,
    errors: Vec<Diagnostic>,
}

impl<'a> LlCtx<'a> {
    fn new(hir: &'a Hir, facts: &'a GrammarFacts, max_k: u8) -> Self {
        let term_bits = facts.eof_bit + 1;
        let mut expr_first1 = Vec::with_capacity(hir.exprs.len());
        let mut expr_nullable_vec = Vec::with_capacity(hir.exprs.len());
        let mut expr_has_pred = Vec::with_capacity(hir.exprs.len());
        for (eid, _) in hir.exprs.iter() {
            let mut bs = FixedBitSet::with_capacity(term_bits);
            collect_expr_first1(hir, eid, &facts.nullable, &facts.first1, &mut bs);
            expr_first1.push(bs);
            expr_nullable_vec.push(expr_nullable(hir, eid, &facts.nullable));
            expr_has_pred.push(expr_contains_pred(hir, eid));
        }

        let mut op_led_first1 = Vec::with_capacity(hir.op_rules.len());
        let mut op_ext_follow1 = Vec::with_capacity(hir.op_rules.len());
        for (op_id, op_rule) in hir.op_rules.iter() {
            let mut bs = FixedBitSet::with_capacity(term_bits);
            for tier in &op_rule.tiers {
                for arm in &tier.arms {
                    let head = match arm.form {
                        OpForm::Prefix { .. } => continue,
                        OpForm::Postfix { suffix, .. } => suffix,
                        OpForm::Binary { op, .. } => op,
                        OpForm::Ternary { first, .. } => first,
                    };
                    bs.union_with(&expr_first1[head.index()]);
                }
            }
            op_led_first1.push(bs);
            op_ext_follow1.push(compute_op_ext_follow1(hir, facts, op_id));
        }

        let (callers, op_ext_callers) = build_caller_graph(hir, facts);

        Self {
            hir,
            facts,
            max_k,
            expr_first1,
            expr_nullable: expr_nullable_vec,
            expr_has_pred,
            op_led_first1,
            op_ext_follow1,
            callers,
            op_ext_callers,
            analysis: LlAnalysis {
                max_k,
                decisions: Default::default(),
                expr_to_decision: Default::default(),
                op_rules: vec![None; hir.op_rules.len()],
                warnings: Diagnostics::new(),
            },
            errors: Vec::new(),
        }
    }

    fn tail_to_stack(owner: RuleId, tail: &[ContItem]) -> StepState {
        let mut stack = Vec::with_capacity(tail.len() + 1);
        stack.push(StepItem::ExitRule(owner));
        for &item in tail.iter().rev() {
            stack.push(cont_to_step(item));
        }
        stack
    }

    fn first1_of_pred_expr(&self, eid: ExprId, below: &[StepItem], out: &mut FixedBitSet) {
        let term_bits = self.facts.eof_bit + 1;
        match &self.hir.exprs[eid].kind {
            ExprKind::And(body) => {
                let mut sub = FixedBitSet::with_capacity(term_bits);
                self.first1_of_state(below, &mut sub);
                if let Some(terms) = extract_ll_pred_terms(self.hir, *body) {
                    let mut mask = FixedBitSet::with_capacity(term_bits);
                    for t in terms {
                        mask.insert(t.index());
                    }
                    sub.intersect_with(&mask);
                }
                out.union_with(&sub);
            }
            ExprKind::Not(body) => {
                let mut sub = FixedBitSet::with_capacity(term_bits);
                self.first1_of_state(below, &mut sub);
                if let Some(terms) = extract_ll_pred_terms(self.hir, *body) {
                    for t in terms {
                        sub.set(t.index(), false);
                    }
                }
                out.union_with(&sub);
            }
            ExprKind::Label { body, .. } => self.first1_of_pred_expr(*body, below, out),
            ExprKind::Seq(items) => {
                let mut tmp = below.to_vec();
                for &item in items.iter().rev() {
                    tmp.push(StepItem::Expr(item));
                }
                self.first1_of_state(&tmp, out);
            }
            ExprKind::Alt(arms) => {
                for arm in arms {
                    let mut tmp = below.to_vec();
                    tmp.push(StepItem::Expr(arm.expr));
                    self.first1_of_state(&tmp, out);
                }
            }
            ExprKind::Repeat { body, min, max } => {
                if *min == 0 {
                    self.first1_of_state(below, out);
                }
                if *max != Some(0) {
                    let mut tmp = below.to_vec();
                    let next_min = min.saturating_sub(1);
                    let next_max = max.map(|m| m - 1);
                    match next_max {
                        None => tmp.push(StepItem::Star(*body)),
                        Some(0) => {}
                        Some(_) => tmp.push(StepItem::RepeatRem {
                            body: *body,
                            rem_min: next_min,
                            rem_max: next_max,
                        }),
                    }
                    tmp.push(StepItem::Expr(*body));
                    self.first1_of_state(&tmp, out);
                }
            }
            _ => {
                out.union_with(&self.expr_first1[eid.index()]);
                if self.expr_nullable[eid.index()] {
                    self.first1_of_state(below, out);
                }
            }
        }
    }

    fn first1_of_state(&self, stack: &[StepItem], out: &mut FixedBitSet) {
        for idx in (0..stack.len()).rev() {
            match stack[idx] {
                StepItem::Expr(e) => {
                    if self.expr_has_pred[e.index()] {
                        self.first1_of_pred_expr(e, &stack[..idx], out);
                        return;
                    }
                    out.union_with(&self.expr_first1[e.index()]);
                    if !self.expr_nullable[e.index()] {
                        return;
                    }
                }
                StepItem::Rule(r) => {
                    out.union_with(&self.facts.first1[r.index()]);
                    if !self.facts.is_nullable(r) {
                        return;
                    }
                }
                StepItem::Star(b) => {
                    if self.expr_has_pred[b.index()] {
                        self.first1_of_pred_expr(b, &stack[..=idx], out);
                    } else {
                        out.union_with(&self.expr_first1[b.index()]);
                    }
                }
                StepItem::RepeatRem { body, rem_min, .. } => {
                    if self.expr_has_pred[body.index()] {
                        self.first1_of_pred_expr(body, &stack[..idx], out);
                    } else {
                        out.union_with(&self.expr_first1[body.index()]);
                    }
                    if rem_min > 0 && !self.expr_nullable[body.index()] {
                        return;
                    }
                }
                StepItem::OpLedLoop(op_id) => {
                    out.union_with(&self.op_led_first1[op_id.index()]);
                }
                StepItem::ExitRule(rid) => {
                    out.union_with(&self.facts.follow1[rid.index()]);
                    return;
                }
                StepItem::ExitOpExternal(op_id) => {
                    out.union_with(&self.op_ext_follow1[op_id.index()]);
                    return;
                }
            }
        }
        out.insert(self.facts.eof_bit);
    }

    fn first1_of_states(&self, states: &[StepState]) -> FixedBitSet {
        let mut out = FixedBitSet::with_capacity(self.facts.eof_bit + 1);
        for st in states {
            self.first1_of_state(st, &mut out);
        }
        out
    }

    fn step_states_by_term(&self, states: &[StepState], tok: TermId) -> Vec<StepState> {
        let tok_idx = tok.index();
        let mut worklist: Vec<StepState> = states.to_vec();
        let mut visited: FxHashSet<StepState> = worklist.iter().cloned().collect();
        let mut visited_exits: FxHashSet<RuleId> = FxHashSet::default();
        let mut visited_ext_exits: FxHashSet<OpRuleId> = FxHashSet::default();
        let mut next_set: FxHashSet<StepState> = FxHashSet::default();
        let mut next_vec: Vec<StepState> = Vec::new();

        while let Some(mut cur) = worklist.pop() {
            let Some(top) = cur.pop() else {
                continue;
            };
            match top {
                StepItem::Expr(eid) => match &self.hir.exprs[eid].kind {
                    ExprKind::Empty | ExprKind::Adjacent => {
                        if visited.insert(cur.clone()) {
                            worklist.push(cur);
                        }
                    }
                    ExprKind::And(body) => {
                        let allowed = extract_ll_pred_terms(self.hir, *body)
                            .is_none_or(|terms| terms.binary_search(&tok).is_ok());
                        if allowed && visited.insert(cur.clone()) {
                            worklist.push(cur);
                        }
                    }
                    ExprKind::Not(body) => {
                        let allowed = extract_ll_pred_terms(self.hir, *body)
                            .is_none_or(|terms| terms.binary_search(&tok).is_err());
                        if allowed && visited.insert(cur.clone()) {
                            worklist.push(cur);
                        }
                    }
                    ExprKind::Term(t) => {
                        if *t == tok && next_set.insert(cur.clone()) {
                            next_vec.push(cur);
                        }
                    }
                    ExprKind::Rule(rid) => {
                        self.expand_rule_step(*rid, &cur, tok_idx, &mut visited, &mut worklist);
                    }
                    ExprKind::Label { body, .. } => {
                        cur.push(StepItem::Expr(*body));
                        if visited.insert(cur.clone()) {
                            worklist.push(cur);
                        }
                    }
                    ExprKind::Seq(items) => {
                        for &item in items.iter().rev() {
                            cur.push(StepItem::Expr(item));
                        }
                        if visited.insert(cur.clone()) {
                            worklist.push(cur);
                        }
                    }
                    ExprKind::Alt(arms) => {
                        for arm in arms {
                            let idx = arm.expr.index();
                            if !self.expr_first1[idx].contains(tok_idx) && !self.expr_nullable[idx]
                            {
                                continue;
                            }
                            let mut cand = cur.clone();
                            cand.push(StepItem::Expr(arm.expr));
                            if visited.insert(cand.clone()) {
                                worklist.push(cand);
                            }
                        }
                    }
                    ExprKind::Repeat { body, min, max } => {
                        self.expand_repeat_step(
                            *body,
                            *min,
                            *max,
                            &cur,
                            tok_idx,
                            &mut visited,
                            &mut worklist,
                        );
                    }
                },
                StepItem::Rule(rid) => {
                    self.expand_rule_step(rid, &cur, tok_idx, &mut visited, &mut worklist);
                }
                StepItem::Star(body) => {
                    self.expand_repeat_step(
                        body,
                        0,
                        None,
                        &cur,
                        tok_idx,
                        &mut visited,
                        &mut worklist,
                    );
                }
                StepItem::RepeatRem {
                    body,
                    rem_min,
                    rem_max,
                } => {
                    self.expand_repeat_step(
                        body,
                        rem_min,
                        rem_max,
                        &cur,
                        tok_idx,
                        &mut visited,
                        &mut worklist,
                    );
                }
                StepItem::OpLedLoop(op_id) => {
                    // Option 1: exit led loop.
                    if visited.insert(cur.clone()) {
                        worklist.push(cur.clone());
                    }
                    // Option 2: take any led arm whose FIRST_1 can match `tok`.
                    if self.op_led_first1[op_id.index()].contains(tok_idx) {
                        let op_rule = &self.hir.op_rules[op_id];
                        let self_rule = op_rule.rule;
                        for tier in &op_rule.tiers {
                            for arm in &tier.arms {
                                match arm.form {
                                    OpForm::Prefix { .. } => {}
                                    OpForm::Postfix { suffix, .. } => {
                                        let idx = suffix.index();
                                        if self.expr_first1[idx].contains(tok_idx)
                                            || self.expr_nullable[idx]
                                        {
                                            let mut cand = cur.clone();
                                            cand.push(StepItem::OpLedLoop(op_id));
                                            cand.push(StepItem::Expr(suffix));
                                            if visited.insert(cand.clone()) {
                                                worklist.push(cand);
                                            }
                                        }
                                    }
                                    OpForm::Binary { op, .. } => {
                                        let idx = op.index();
                                        if self.expr_first1[idx].contains(tok_idx)
                                            || self.expr_nullable[idx]
                                        {
                                            let mut cand = cur.clone();
                                            cand.push(StepItem::OpLedLoop(op_id));
                                            cand.push(StepItem::Rule(self_rule));
                                            cand.push(StepItem::Expr(op));
                                            if visited.insert(cand.clone()) {
                                                worklist.push(cand);
                                            }
                                        }
                                    }
                                    OpForm::Ternary { first, second, .. } => {
                                        let idx = first.index();
                                        if self.expr_first1[idx].contains(tok_idx)
                                            || self.expr_nullable[idx]
                                        {
                                            let mut cand = cur.clone();
                                            cand.push(StepItem::OpLedLoop(op_id));
                                            cand.push(StepItem::Rule(self_rule));
                                            cand.push(StepItem::Expr(second));
                                            cand.push(StepItem::Rule(self_rule));
                                            cand.push(StepItem::Expr(first));
                                            if visited.insert(cand.clone()) {
                                                worklist.push(cand);
                                            }
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
                StepItem::ExitRule(rid) => {
                    if !self.facts.follow1[rid.index()].contains(tok_idx) {
                        continue;
                    }
                    if !visited_exits.insert(rid) {
                        continue;
                    }
                    for caller_stack in &self.callers[rid.index()] {
                        if visited.insert(caller_stack.clone()) {
                            worklist.push(caller_stack.clone());
                        }
                    }
                }
                StepItem::ExitOpExternal(op_id) => {
                    if !self.op_ext_follow1[op_id.index()].contains(tok_idx) {
                        continue;
                    }
                    if !visited_ext_exits.insert(op_id) {
                        continue;
                    }
                    for caller_stack in &self.op_ext_callers[op_id.index()] {
                        if visited.insert(caller_stack.clone()) {
                            worklist.push(caller_stack.clone());
                        }
                    }
                }
            }
        }

        next_vec
    }

    fn expand_rule_step(
        &self,
        rid: RuleId,
        rest: &StepState,
        tok_idx: usize,
        visited: &mut FxHashSet<StepState>,
        worklist: &mut Vec<StepState>,
    ) {
        if self.facts.is_nullable(rid) && visited.insert(rest.clone()) {
            worklist.push(rest.clone());
        }
        if !self.facts.first1[rid.index()].contains(tok_idx) {
            return;
        }
        match self.hir.rules[rid].body {
            RuleBody::Ebnf(body) => {
                let mut cand = rest.clone();
                cand.push(StepItem::Expr(body));
                if visited.insert(cand.clone()) {
                    worklist.push(cand);
                }
            }
            RuleBody::Operators(op_id) => {
                let op_rule = &self.hir.op_rules[op_id];
                for atom in &op_rule.atoms {
                    let idx = atom.expr.index();
                    if self.expr_first1[idx].contains(tok_idx) || self.expr_nullable[idx] {
                        let mut cand = rest.clone();
                        cand.push(StepItem::OpLedLoop(op_id));
                        cand.push(StepItem::Expr(atom.expr));
                        if visited.insert(cand.clone()) {
                            worklist.push(cand);
                        }
                    }
                }
                for tier in &op_rule.tiers {
                    for arm in &tier.arms {
                        if let OpForm::Prefix { head, .. } = arm.form {
                            let idx = head.index();
                            if self.expr_first1[idx].contains(tok_idx) || self.expr_nullable[idx] {
                                let mut cand = rest.clone();
                                cand.push(StepItem::OpLedLoop(op_id));
                                cand.push(StepItem::Rule(rid));
                                cand.push(StepItem::Expr(head));
                                if visited.insert(cand.clone()) {
                                    worklist.push(cand);
                                }
                            }
                        }
                    }
                }
            }
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn expand_repeat_step(
        &self,
        body: ExprId,
        min: u32,
        max: Option<u32>,
        rest: &StepState,
        tok_idx: usize,
        visited: &mut FxHashSet<StepState>,
        worklist: &mut Vec<StepState>,
    ) {
        if min == 0 && visited.insert(rest.clone()) {
            worklist.push(rest.clone());
        }
        if max == Some(0) {
            return;
        }
        let bidx = body.index();
        if !self.expr_first1[bidx].contains(tok_idx) && !self.expr_nullable[bidx] {
            return;
        }
        let next_min = min.saturating_sub(1);
        let next_max = max.map(|m| m - 1);
        let mut cand = rest.clone();
        match next_max {
            None => cand.push(StepItem::Star(body)),
            Some(0) => {}
            Some(_) => cand.push(StepItem::RepeatRem {
                body,
                rem_min: next_min,
                rem_max: next_max,
            }),
        }
        cand.push(StepItem::Expr(body));
        if visited.insert(cand.clone()) {
            worklist.push(cand);
        }
    }

    /// Resolve a multi-arm LL(k) decision by stepping only along colliding prefixes.
    /// Returns `Ok((chosen_k, arm_tuples))` or `Err((arm_i, arm_j, witness))`.
    fn resolve_decision(
        &self,
        init_arms: Vec<Vec<StepState>>,
    ) -> Result<(u8, Vec<FirstKSet>), ResolveConflict> {
        let mut out_arms: Vec<FirstKSet> = vec![BTreeSet::new(); init_arms.len()];
        let active: Vec<(usize, Vec<StepState>)> = init_arms.into_iter().enumerate().collect();
        let mut prefix = Vec::with_capacity(self.max_k as usize);
        let mut conflict = None;
        self.resolve_at_depth(&mut prefix, &active, &mut out_arms, &mut conflict);
        if let Some(c) = conflict {
            return Err(c);
        }
        let chosen_k = out_arms
            .iter()
            .flat_map(|set| set.iter().map(Vec::len))
            .max()
            .unwrap_or(1)
            .max(1) as u8;
        Ok((chosen_k, out_arms))
    }

    fn resolve_at_depth(
        &self,
        prefix: &mut Vec<LookaheadSym>,
        active: &[(usize, Vec<StepState>)],
        out_arms: &mut [FirstKSet],
        conflict: &mut Option<(usize, usize, Vec<LookaheadSym>)>,
    ) {
        if conflict.is_some() {
            return;
        }
        let term_bits = self.facts.eof_bit + 1;
        let arm_bits: Vec<FixedBitSet> = active
            .iter()
            .map(|(_, states)| self.first1_of_states(states))
            .collect();

        let mut any_bits = FixedBitSet::with_capacity(term_bits);
        for bs in &arm_bits {
            any_bits.union_with(bs);
        }

        let mut owners: Vec<usize> = Vec::new();
        for bit in any_bits.ones() {
            owners.clear();
            for (pos, bs) in arm_bits.iter().enumerate() {
                if bs.contains(bit) {
                    owners.push(pos);
                }
            }
            let sym = if bit == self.facts.eof_bit {
                LookaheadSym::Eof
            } else {
                LookaheadSym::Term(Idx::from_index(bit))
            };

            if owners.len() == 1 {
                let arm_idx = active[owners[0]].0;
                let mut tup = prefix.clone();
                tup.push(sym);
                out_arms[arm_idx].insert(tup);
                continue;
            }

            let next_depth = prefix.len() + 1;
            let LookaheadSym::Term(tid) = sym else {
                let mut witness = prefix.clone();
                witness.push(LookaheadSym::Eof);
                *conflict = Some((active[owners[0]].0, active[owners[1]].0, witness));
                return;
            };
            if next_depth >= self.max_k as usize {
                let mut witness = prefix.clone();
                witness.push(sym);
                *conflict = Some((active[owners[0]].0, active[owners[1]].0, witness));
                return;
            }

            let mut next_active = Vec::with_capacity(owners.len());
            for &pos in &owners {
                let (arm_idx, ref states) = active[pos];
                let stepped = self.step_states_by_term(states, tid);
                if !stepped.is_empty() {
                    next_active.push((arm_idx, stepped));
                }
            }

            if next_active.len() <= 1 {
                if let Some((arm_idx, _)) = next_active.first() {
                    let mut tup = prefix.clone();
                    tup.push(sym);
                    out_arms[*arm_idx].insert(tup);
                }
                continue;
            }

            prefix.push(sym);
            self.resolve_at_depth(prefix, &next_active, out_arms, conflict);
            prefix.pop();
            if conflict.is_some() {
                return;
            }
        }
    }

    fn first1_as_tuples(&self, states: &[StepState]) -> Vec<Vec<LookaheadSym>> {
        let bs = self.first1_of_states(states);
        let mut out = Vec::new();
        for bit in bs.ones() {
            let sym = if bit == self.facts.eof_bit {
                LookaheadSym::Eof
            } else {
                LookaheadSym::Term(Idx::from_index(bit))
            };
            out.push(vec![sym]);
        }
        out
    }

    fn collect_op_inner_decisions(&mut self, op_id: OpRuleId) {
        let op_rule = &self.hir.op_rules[op_id];
        let owner = op_rule.rule;

        for atom in &op_rule.atoms {
            self.collect_decisions(owner, atom.expr, &[]);
        }

        for tier in &op_rule.tiers {
            for arm in &tier.arms {
                match arm.form {
                    OpForm::Prefix { head, .. } => {
                        self.collect_decisions(owner, head, &[ContItem::Rule(owner)]);
                    }
                    OpForm::Postfix { suffix, .. } => {
                        self.collect_decisions(owner, suffix, &[]);
                    }
                    OpForm::Binary { op, .. } => {
                        self.collect_decisions(owner, op, &[ContItem::Rule(owner)]);
                    }
                    OpForm::Ternary { first, second, .. } => {
                        let tail_second = [ContItem::Rule(owner)];
                        let tail_first = [
                            ContItem::Rule(owner),
                            ContItem::Expr(second),
                            ContItem::Rule(owner),
                        ];
                        self.collect_decisions(owner, first, &tail_first);
                        self.collect_decisions(owner, second, &tail_second);
                    }
                }
            }
        }
    }

    fn collect_decisions(&mut self, owner: RuleId, expr: ExprId, tail: &[ContItem]) {
        match &self.hir.exprs[expr].kind {
            ExprKind::Empty | ExprKind::Term(_) | ExprKind::Rule(_) | ExprKind::Adjacent => {}
            ExprKind::And(body) | ExprKind::Not(body) => {
                if extract_ll_pred_terms(self.hir, *body).is_none() {
                    self.errors.push(
                        Diagnostic::error(
                            "E_ENGINE_UNSUPPORTED_FEATURE",
                            "general PEG lookahead predicates (`&`, `!`) are only supported by the `packrat` engine (LL supports single-terminal or flat terminal-alternation predicates only)",
                        )
                        .with_label(
                            self.hir.exprs[expr].span,
                            "unsupported in LL engine; use `--engine packrat`",
                        ),
                    );
                }
            }
            ExprKind::Label { body, .. } => {
                self.collect_decisions(owner, *body, tail);
            }
            ExprKind::Seq(items) => {
                for idx in 0..items.len() {
                    let mut sub_tail = Vec::with_capacity(items.len() - idx - 1 + tail.len());
                    for &next_item in &items[idx + 1..] {
                        sub_tail.push(ContItem::Expr(next_item));
                    }
                    sub_tail.extend_from_slice(tail);
                    self.collect_decisions(owner, items[idx], &sub_tail);
                }
            }
            ExprKind::Alt(arms) => {
                self.analyze_alt_decision(owner, expr, arms, tail);
                for arm in arms {
                    self.collect_decisions(owner, arm.expr, tail);
                }
            }
            ExprKind::Repeat { body, min, max } => {
                let min = *min;
                let max = *max;
                let body = *body;

                let is_deterministic_exact = max == Some(min);
                if !is_deterministic_exact {
                    self.analyze_repeat_decision(owner, expr, body, min, max, tail);
                }

                let mut body_tail = Vec::with_capacity(1 + tail.len());
                match max {
                    None => body_tail.push(ContItem::Star(body)),
                    Some(m) if m > 1 => {
                        for _ in 0..(m - 1) {
                            body_tail.push(ContItem::Opt(body));
                        }
                    }
                    _ => {}
                }
                body_tail.extend_from_slice(tail);
                self.collect_decisions(owner, body, &body_tail);
            }
        }
    }

    fn analyze_alt_decision(
        &mut self,
        owner: RuleId,
        expr: ExprId,
        arms: &[crate::hir::AltArm],
        tail: &[ContItem],
    ) {
        if self.analysis.expr_to_decision.contains_key(&expr) {
            return;
        }

        if arms.len() <= 1 {
            let mut chosen_arms = Vec::with_capacity(arms.len());
            if let Some(arm) = arms.first() {
                let mut st = Self::tail_to_stack(owner, tail);
                st.push(StepItem::Expr(arm.expr));
                chosen_arms.push(self.first1_as_tuples(&[st]));
            }
            let expected_first = collect_expected_first(&chosen_arms);
            let id = self.analysis.decisions.alloc_with(|id| DecisionAnalysis {
                id,
                expr,
                owner,
                kind: DecisionKind::Alternative,
                k: 1,
                arms: chosen_arms,
                expected_first,
            });
            self.analysis.expr_to_decision.insert(expr, id);
            return;
        }

        let base_tail = Self::tail_to_stack(owner, tail);
        let init_arms: Vec<Vec<StepState>> = arms
            .iter()
            .map(|arm| {
                let mut st = base_tail.clone();
                st.push(StepItem::Expr(arm.expr));
                vec![st]
            })
            .collect();

        match self.resolve_decision(init_arms) {
            Ok((chosen_k, arm_sets)) => {
                let arms_vec: Vec<Vec<Vec<LookaheadSym>>> = arm_sets
                    .into_iter()
                    .map(|s| s.into_iter().collect())
                    .collect();
                let expected_first = collect_expected_first(&arms_vec);
                let id = self.analysis.decisions.alloc_with(|id| DecisionAnalysis {
                    id,
                    expr,
                    owner,
                    kind: DecisionKind::Alternative,
                    k: chosen_k,
                    arms: arms_vec,
                    expected_first,
                });
                self.analysis.expr_to_decision.insert(expr, id);
            }
            Err((i, j, witness)) => {
                let witness_str = format_tuple(self.hir, &witness);
                let rule_name = &self.hir.rules[owner].name;
                let diag = Diagnostic::error(
                    "E_LL_CONFLICT",
                    format!(
                        "LL({}) conflict in rule `{rule_name}` between alternative arms {} and {} on lookahead `{witness_str}`",
                        self.max_k,
                        i + 1,
                        j + 1
                    ),
                )
                .with_label(
                    self.hir.exprs[expr].span,
                    format!("ambiguous choice up to k={}", self.max_k),
                )
                .with_secondary(
                    arms[i].span,
                    format!("alternative {} matches `{witness_str}`", i + 1),
                )
                .with_secondary(
                    arms[j].span,
                    format!("alternative {} also matches `{witness_str}`", j + 1),
                );
                self.errors.push(diag);
            }
        }
    }

    fn analyze_repeat_decision(
        &mut self,
        owner: RuleId,
        expr: ExprId,
        body: ExprId,
        min: u32,
        max: Option<u32>,
        tail: &[ContItem],
    ) {
        if self.analysis.expr_to_decision.contains_key(&expr) {
            return;
        }
        let kind = if min == 0 && max == Some(1) {
            DecisionKind::Optional
        } else {
            DecisionKind::Repeat
        };

        let exit_st = Self::tail_to_stack(owner, tail);
        let mut cont_st = exit_st.clone();
        match max {
            None => cont_st.push(StepItem::Star(body)),
            Some(m) if m > min + 1 => cont_st.push(StepItem::RepeatRem {
                body,
                rem_min: 0,
                rem_max: Some(m - min - 1),
            }),
            _ => {}
        }
        cont_st.push(StepItem::Expr(body));

        match self.resolve_decision(vec![vec![cont_st], vec![exit_st]]) {
            Ok((chosen_k, mut arm_sets)) => {
                let exit_set = arm_sets.pop().unwrap_or_default();
                let continue_set = arm_sets.pop().unwrap_or_default();
                let arms_vec = vec![
                    continue_set.into_iter().collect(),
                    exit_set.into_iter().collect(),
                ];
                let expected_first = collect_expected_first(&arms_vec);
                let id = self.analysis.decisions.alloc_with(|id| DecisionAnalysis {
                    id,
                    expr,
                    owner,
                    kind,
                    k: chosen_k,
                    arms: arms_vec,
                    expected_first,
                });
                self.analysis.expr_to_decision.insert(expr, id);
            }
            Err((_, _, witness)) => {
                let witness_str = format_tuple(self.hir, &witness);
                let rule_name = &self.hir.rules[owner].name;
                let kind_label = match kind {
                    DecisionKind::Optional => "optional",
                    DecisionKind::Repeat => "repeat",
                    DecisionKind::Alternative => "alternative",
                };
                let diag = Diagnostic::error(
                    "E_LL_CONFLICT",
                    format!(
                        "LL({}) conflict in rule `{rule_name}` on {kind_label} decision (continue vs exit) for lookahead `{witness_str}`",
                        self.max_k
                    ),
                )
                .with_label(
                    self.hir.exprs[expr].span,
                    format!("ambiguous {kind_label} up to k={}", self.max_k),
                )
                .with_secondary(
                    self.hir.exprs[body].span,
                    format!("entering body matches `{witness_str}`"),
                )
                .with_note(format!(
                    "exiting this {kind_label} can also see `{witness_str}` in its continuation"
                ));
                self.errors.push(diag);
            }
        }
    }

    fn analyze_op_rule(&mut self, op_id: OpRuleId) -> Option<OpRuleAnalysis> {
        let op_rule = &self.hir.op_rules[op_id];
        let self_rule = op_rule.rule;
        let rule_name = self.hir.rules[self_rule].name.clone();

        // 1. Analyze nud arms (atoms + Prefix arms).
        enum NudSource {
            Atom(usize),
            Prefix {
                tier: usize,
                arm: usize,
                head: ExprId,
            },
        }

        let mut nud_sources = Vec::new();
        let mut nud_spans = Vec::new();
        let mut nud_labels = Vec::new();

        for (idx, atom) in op_rule.atoms.iter().enumerate() {
            nud_sources.push(NudSource::Atom(idx));
            nud_spans.push(atom.span);
            nud_labels.push(format!("atom {}", idx + 1));
        }
        for (ti, tier) in op_rule.tiers.iter().enumerate() {
            for (ai, arm) in tier.arms.iter().enumerate() {
                if let OpForm::Prefix { head, .. } = arm.form {
                    nud_sources.push(NudSource::Prefix {
                        tier: ti,
                        arm: ai,
                        head,
                    });
                    nud_spans.push(arm.span);
                    nud_labels.push(format!("prefix arm (tier {}, arm {})", ti + 1, ai + 1));
                }
            }
        }

        let mut chosen_nud_k = 1u8;
        let mut nud_sets_final: Vec<FirstKSet> = vec![BTreeSet::new(); nud_sources.len()];

        let build_nud_state = |src: &NudSource| -> StepState {
            match *src {
                NudSource::Atom(idx) => {
                    let atom_expr = self.hir.op_rules[op_id].atoms[idx].expr;
                    vec![StepItem::ExitRule(self_rule), StepItem::Expr(atom_expr)]
                }
                NudSource::Prefix { head, .. } => vec![
                    StepItem::ExitRule(self_rule),
                    StepItem::Rule(self_rule),
                    StepItem::Expr(head),
                ],
            }
        };

        if nud_sources.len() > 1 {
            let init_arms: Vec<Vec<StepState>> = nud_sources
                .iter()
                .map(|src| vec![build_nud_state(src)])
                .collect();
            match self.resolve_decision(init_arms) {
                Ok((k, sets)) => {
                    chosen_nud_k = k;
                    nud_sets_final = sets;
                }
                Err((i, j, witness)) => {
                    let witness_str = format_tuple(self.hir, &witness);
                    self.errors.push(
                        Diagnostic::error(
                            "E_LL_CONFLICT",
                            format!(
                                "LL({}) conflict in `nud` of precedence rule `{rule_name}` between {} and {} on lookahead `{witness_str}`",
                                self.max_k, nud_labels[i], nud_labels[j]
                            ),
                        )
                        .with_label(
                            nud_spans[i],
                            format!("{} matches `{witness_str}`", nud_labels[i]),
                        )
                        .with_secondary(
                            nud_spans[j],
                            format!("{} also matches `{witness_str}`", nud_labels[j]),
                        ),
                    );
                    chosen_nud_k = self.max_k;
                }
            }
        } else if nud_sources.len() == 1 {
            let st = build_nud_state(&nud_sources[0]);
            nud_sets_final[0] = self.first1_as_tuples(&[st]).into_iter().collect();
        }

        // 2. Analyze led arms (Postfix / Binary / Ternary).
        struct LedSource {
            tier: usize,
            arm: usize,
            span: Span,
            label: String,
        }

        let mut led_sources = Vec::new();
        for (ti, tier) in op_rule.tiers.iter().enumerate() {
            for (ai, arm) in tier.arms.iter().enumerate() {
                if !matches!(arm.form, OpForm::Prefix { .. }) {
                    led_sources.push(LedSource {
                        tier: ti,
                        arm: ai,
                        span: arm.span,
                        label: format!("operator arm (tier {}, arm {})", ti + 1, ai + 1),
                    });
                }
            }
        }

        let build_led_state = |src: &LedSource| -> StepState {
            match self.hir.op_rules[op_id].tiers[src.tier].arms[src.arm].form {
                OpForm::Prefix { .. } => Vec::new(),
                OpForm::Postfix { suffix, .. } => {
                    vec![StepItem::ExitRule(self_rule), StepItem::Expr(suffix)]
                }
                OpForm::Binary { op, .. } => vec![
                    StepItem::ExitRule(self_rule),
                    StepItem::Rule(self_rule),
                    StepItem::Expr(op),
                ],
                OpForm::Ternary { first, second, .. } => vec![
                    StepItem::ExitRule(self_rule),
                    StepItem::Rule(self_rule),
                    StepItem::Expr(second),
                    StepItem::Rule(self_rule),
                    StepItem::Expr(first),
                ],
            }
        };

        let mut chosen_led_k = 1u8;
        let mut led_sets_final: Vec<FirstKSet> = vec![BTreeSet::new(); led_sources.len()];

        // Check whether any `led` arm overlaps external FOLLOW_1 of `self_rule`.
        // If so, include an explicit external-exit arm in LL(k) resolution so
        // multi-token prefixes (such as `>`/`>=`/`>>` vs external `>>=`) can
        // disambiguate cleanly up to `max_k`, emitting `E_LL_OP_FOLLOW_CONFLICT`
        // only when a genuine conflict persists at `max_k`.
        let ext_follow = &self.op_ext_follow1[op_id.index()];
        let has_ext_overlap = led_sources.iter().any(|src| {
            let head_expr = match self.hir.op_rules[op_id].tiers[src.tier].arms[src.arm].form {
                OpForm::Prefix { .. } => return false,
                OpForm::Postfix { suffix, .. } => suffix,
                OpForm::Binary { op, .. } => op,
                OpForm::Ternary { first, .. } => first,
            };
            self.expr_first1[head_expr.index()]
                .ones()
                .any(|bit| ext_follow.contains(bit))
        });

        if led_sources.len() > 1 || (led_sources.len() == 1 && has_ext_overlap) {
            let mut init_arms: Vec<Vec<StepState>> = led_sources
                .iter()
                .map(|src| vec![build_led_state(src)])
                .collect();
            let exit_idx = if has_ext_overlap {
                init_arms.push(vec![vec![StepItem::ExitOpExternal(op_id)]]);
                Some(led_sources.len())
            } else {
                None
            };
            match self.resolve_decision(init_arms) {
                Ok((k, mut sets)) => {
                    if exit_idx.is_some() {
                        sets.pop();
                    }
                    chosen_led_k = k;
                    led_sets_final = sets;
                }
                Err((i, j, witness)) => {
                    let witness_str = format_tuple(self.hir, &witness);
                    if exit_idx == Some(i) || exit_idx == Some(j) {
                        let led_idx = if exit_idx == Some(i) { j } else { i };
                        self.errors.push(
                            Diagnostic::error(
                                "E_LL_OP_FOLLOW_CONFLICT",
                                format!(
                                    "operator `led` lookahead `{witness_str}` in precedence rule `{rule_name}` conflicts with external FOLLOW set"
                                ),
                            )
                            .with_label(
                                led_sources[led_idx].span,
                                format!(
                                    "`led` operator matches `{witness_str}`, which can also follow `{rule_name}` externally"
                                ),
                            )
                            .with_secondary(
                                self.hir.rules[self_rule].span,
                                format!("precedence rule `{rule_name}` defined here"),
                            ),
                        );
                    } else {
                        self.errors.push(
                            Diagnostic::error(
                                "E_LL_CONFLICT",
                                format!(
                                    "LL({}) conflict in `led` of precedence rule `{rule_name}` between {} and {} on lookahead `{witness_str}`",
                                    self.max_k, led_sources[i].label, led_sources[j].label
                                ),
                            )
                            .with_label(
                                led_sources[i].span,
                                format!("{} matches `{witness_str}`", led_sources[i].label),
                            )
                            .with_secondary(
                                led_sources[j].span,
                                format!("{} also matches `{witness_str}`", led_sources[j].label),
                            ),
                        );
                    }
                    chosen_led_k = self.max_k;
                }
            }
        } else if led_sources.len() == 1 {
            let st = build_led_state(&led_sources[0]);
            led_sets_final[0] = self.first1_as_tuples(&[st]).into_iter().collect();
        }

        // Assemble OpRuleAnalysis.
        let op_rule = &self.hir.op_rules[op_id];
        let mut atoms_out: Vec<Vec<Vec<LookaheadSym>>> = vec![Vec::new(); op_rule.atoms.len()];
        let mut tiers_out: Vec<Vec<OpArmLookahead>> = op_rule
            .tiers
            .iter()
            .map(|t| {
                vec![
                    OpArmLookahead {
                        k: 1,
                        lookahead: Vec::new(),
                    };
                    t.arms.len()
                ]
            })
            .collect();

        for (src, set) in nud_sources.into_iter().zip(nud_sets_final) {
            let vec_set: Vec<Vec<LookaheadSym>> = set.into_iter().collect();
            match src {
                NudSource::Atom(idx) => atoms_out[idx] = vec_set,
                NudSource::Prefix { tier, arm, .. } => {
                    tiers_out[tier][arm] = OpArmLookahead {
                        k: chosen_nud_k,
                        lookahead: vec_set,
                    };
                }
            }
        }

        for (src, set) in led_sources.into_iter().zip(led_sets_final) {
            tiers_out[src.tier][src.arm] = OpArmLookahead {
                k: chosen_led_k,
                lookahead: set.into_iter().collect(),
            };
        }

        Some(OpRuleAnalysis {
            nud_k: chosen_nud_k,
            led_k: chosen_led_k,
            atoms: atoms_out,
            tiers: tiers_out,
        })
    }
}

fn compute_op_ext_follow1(hir: &Hir, facts: &GrammarFacts, target_op_id: OpRuleId) -> FixedBitSet {
    let op_rule = &hir.op_rules[target_op_id];
    let target_rule = op_rule.rule;
    let num_rules = hir.rules.len();
    let eof_bit = facts.eof_bit;
    let term_bits = eof_bit + 1;

    let mut ext_follow = vec![FixedBitSet::with_capacity(term_bits); num_rules];
    if hir.start_rule.is_valid() && hir.start_rule.index() < num_rules {
        ext_follow[hir.start_rule.index()].insert(eof_bit);
    }

    loop {
        let mut changed = false;
        for (rid, rule) in hir.rules.iter() {
            if !facts.is_reachable(rid) {
                continue;
            }
            let rule_follow = ext_follow[rid.index()].clone();
            match rule.body {
                RuleBody::Ebnf(expr) => {
                    if propagate_follow1_expr(
                        hir,
                        expr,
                        &rule_follow,
                        term_bits,
                        &facts.nullable,
                        &facts.first1,
                        &mut ext_follow,
                    ) {
                        changed = true;
                    }
                }
                RuleBody::Operators(op_id) => {
                    let cur_op = &hir.op_rules[op_id];
                    let self_idx = cur_op.rule.index();
                    let self_null = facts.is_nullable(cur_op.rule);

                    for atom in &cur_op.atoms {
                        if propagate_follow1_expr(
                            hir,
                            atom.expr,
                            &rule_follow,
                            term_bits,
                            &facts.nullable,
                            &facts.first1,
                            &mut ext_follow,
                        ) {
                            changed = true;
                        }
                    }

                    let mut after_self = facts.first1[self_idx].clone();
                    if self_null {
                        after_self.union_with(&rule_follow);
                    }

                    for tier in &cur_op.tiers {
                        for arm in &tier.arms {
                            match arm.form {
                                OpForm::Prefix { head, .. } => {
                                    if propagate_follow1_expr(
                                        hir,
                                        head,
                                        &after_self,
                                        term_bits,
                                        &facts.nullable,
                                        &facts.first1,
                                        &mut ext_follow,
                                    ) {
                                        changed = true;
                                    }
                                }
                                OpForm::Postfix { suffix, .. } => {
                                    if op_id != target_op_id {
                                        let mut after_lhs = FixedBitSet::with_capacity(term_bits);
                                        collect_expr_first1(
                                            hir,
                                            suffix,
                                            &facts.nullable,
                                            &facts.first1,
                                            &mut after_lhs,
                                        );
                                        if expr_nullable(hir, suffix, &facts.nullable) {
                                            after_lhs.union_with(&rule_follow);
                                        }
                                        if union_changed(&mut ext_follow[self_idx], &after_lhs) {
                                            changed = true;
                                        }
                                    }
                                    if propagate_follow1_expr(
                                        hir,
                                        suffix,
                                        &rule_follow,
                                        term_bits,
                                        &facts.nullable,
                                        &facts.first1,
                                        &mut ext_follow,
                                    ) {
                                        changed = true;
                                    }
                                }
                                OpForm::Binary { op, .. } => {
                                    if op_id != target_op_id {
                                        let mut after_lhs = FixedBitSet::with_capacity(term_bits);
                                        collect_expr_first1(
                                            hir,
                                            op,
                                            &facts.nullable,
                                            &facts.first1,
                                            &mut after_lhs,
                                        );
                                        if expr_nullable(hir, op, &facts.nullable) {
                                            after_lhs.union_with(&after_self);
                                        }
                                        if union_changed(&mut ext_follow[self_idx], &after_lhs) {
                                            changed = true;
                                        }
                                    }
                                    if propagate_follow1_expr(
                                        hir,
                                        op,
                                        &after_self,
                                        term_bits,
                                        &facts.nullable,
                                        &facts.first1,
                                        &mut ext_follow,
                                    ) {
                                        changed = true;
                                    }
                                }
                                OpForm::Ternary { first, second, .. } => {
                                    let mut after_mid = FixedBitSet::with_capacity(term_bits);
                                    collect_expr_first1(
                                        hir,
                                        second,
                                        &facts.nullable,
                                        &facts.first1,
                                        &mut after_mid,
                                    );
                                    if expr_nullable(hir, second, &facts.nullable) {
                                        after_mid.union_with(&after_self);
                                    }

                                    let mut after_first = facts.first1[self_idx].clone();
                                    if self_null {
                                        after_first.union_with(&after_mid);
                                    }

                                    if op_id != target_op_id {
                                        let mut after_test = FixedBitSet::with_capacity(term_bits);
                                        collect_expr_first1(
                                            hir,
                                            first,
                                            &facts.nullable,
                                            &facts.first1,
                                            &mut after_test,
                                        );
                                        if expr_nullable(hir, first, &facts.nullable) {
                                            after_test.union_with(&after_first);
                                        }
                                        if union_changed(&mut ext_follow[self_idx], &after_test) {
                                            changed = true;
                                        }
                                    }
                                    // Mid operand of Ternary is parsed at bp=0 before `second`,
                                    // so `second` also acts as a follow delimiter for `self_rule`.
                                    if union_changed(&mut ext_follow[self_idx], &after_mid) {
                                        changed = true;
                                    }
                                    if propagate_follow1_expr(
                                        hir,
                                        first,
                                        &after_first,
                                        term_bits,
                                        &facts.nullable,
                                        &facts.first1,
                                        &mut ext_follow,
                                    ) {
                                        changed = true;
                                    }
                                    if propagate_follow1_expr(
                                        hir,
                                        second,
                                        &after_self,
                                        term_bits,
                                        &facts.nullable,
                                        &facts.first1,
                                        &mut ext_follow,
                                    ) {
                                        changed = true;
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
        if !changed {
            break;
        }
    }

    ext_follow[target_rule.index()].clone()
}

fn cont_to_step(item: ContItem) -> StepItem {
    match item {
        ContItem::Expr(e) => StepItem::Expr(e),
        ContItem::Star(b) => StepItem::Star(b),
        ContItem::Opt(b) => StepItem::RepeatRem {
            body: b,
            rem_min: 0,
            rem_max: Some(1),
        },
        ContItem::Rule(r) => StepItem::Rule(r),
    }
}

fn build_caller_graph(
    hir: &Hir,
    facts: &GrammarFacts,
) -> (Vec<Vec<StepState>>, Vec<Vec<StepState>>) {
    let mut callers_set: Vec<FxHashSet<StepState>> = vec![FxHashSet::default(); hir.rules.len()];
    let mut callers: Vec<Vec<StepState>> = vec![Vec::new(); hir.rules.len()];
    let mut op_ext_set: Vec<FxHashSet<StepState>> = vec![FxHashSet::default(); hir.op_rules.len()];
    let mut op_ext_callers: Vec<Vec<StepState>> = vec![Vec::new(); hir.op_rules.len()];
    let mut rule_to_op: Vec<Option<OpRuleId>> = vec![None; hir.rules.len()];
    for (op_id, op_rule) in hir.op_rules.iter() {
        rule_to_op[op_rule.rule.index()] = Some(op_id);
    }

    let mut push_caller_inner = |callee: RuleId, stack: StepState, is_self_lhs: bool| {
        let idx = callee.index();
        if callers_set[idx].insert(stack.clone()) {
            callers[idx].push(stack.clone());
        }
        if !is_self_lhs && let Some(op_id) = rule_to_op[idx] {
            let oidx = op_id.index();
            if op_ext_set[oidx].insert(stack.clone()) {
                op_ext_callers[oidx].push(stack);
            }
        }
    };

    for (rid, rule) in hir.rules.iter() {
        if !facts.is_reachable(rid) {
            continue;
        }
        match rule.body {
            RuleBody::Ebnf(expr) => {
                let mut tail = vec![StepItem::ExitRule(rid)];
                let mut push_ext = |c, s| push_caller_inner(c, s, false);
                collect_callers_expr(hir, expr, &mut tail, &mut push_ext);
            }
            RuleBody::Operators(op_id) => {
                let op_rule = &hir.op_rules[op_id];
                let self_rule = op_rule.rule;
                for atom in &op_rule.atoms {
                    let mut tail = vec![StepItem::ExitRule(self_rule)];
                    let mut push_ext = |c, s| push_caller_inner(c, s, false);
                    collect_callers_expr(hir, atom.expr, &mut tail, &mut push_ext);
                }
                for tier in &op_rule.tiers {
                    for arm in &tier.arms {
                        match arm.form {
                            OpForm::Prefix { head, .. } => {
                                let mut tail =
                                    vec![StepItem::ExitRule(self_rule), StepItem::Rule(self_rule)];
                                let mut push_ext = |c, s| push_caller_inner(c, s, false);
                                collect_callers_expr(hir, head, &mut tail, &mut push_ext);
                            }
                            OpForm::Postfix { suffix, .. } => {
                                push_caller_inner(
                                    self_rule,
                                    vec![StepItem::ExitRule(self_rule), StepItem::Expr(suffix)],
                                    true,
                                );
                                let mut tail = vec![StepItem::ExitRule(self_rule)];
                                let mut push_ext = |c, s| push_caller_inner(c, s, false);
                                collect_callers_expr(hir, suffix, &mut tail, &mut push_ext);
                            }
                            OpForm::Binary { op, .. } => {
                                push_caller_inner(
                                    self_rule,
                                    vec![
                                        StepItem::ExitRule(self_rule),
                                        StepItem::Rule(self_rule),
                                        StepItem::Expr(op),
                                    ],
                                    true,
                                );
                                let mut tail =
                                    vec![StepItem::ExitRule(self_rule), StepItem::Rule(self_rule)];
                                let mut push_ext = |c, s| push_caller_inner(c, s, false);
                                collect_callers_expr(hir, op, &mut tail, &mut push_ext);
                            }
                            OpForm::Ternary { first, second, .. } => {
                                push_caller_inner(
                                    self_rule,
                                    vec![
                                        StepItem::ExitRule(self_rule),
                                        StepItem::Rule(self_rule),
                                        StepItem::Expr(second),
                                        StepItem::Rule(self_rule),
                                        StepItem::Expr(first),
                                    ],
                                    true,
                                );
                                push_caller_inner(
                                    self_rule,
                                    vec![
                                        StepItem::ExitRule(self_rule),
                                        StepItem::Rule(self_rule),
                                        StepItem::Expr(second),
                                    ],
                                    false,
                                );
                                let mut tail_first = vec![
                                    StepItem::ExitRule(self_rule),
                                    StepItem::Rule(self_rule),
                                    StepItem::Expr(second),
                                    StepItem::Rule(self_rule),
                                ];
                                let mut push_ext = |c, s| push_caller_inner(c, s, false);
                                collect_callers_expr(hir, first, &mut tail_first, &mut push_ext);
                                let mut tail_second =
                                    vec![StepItem::ExitRule(self_rule), StepItem::Rule(self_rule)];
                                collect_callers_expr(hir, second, &mut tail_second, &mut push_ext);
                            }
                        }
                    }
                }
            }
        }
    }

    (callers, op_ext_callers)
}

fn collect_callers_expr(
    hir: &Hir,
    expr: ExprId,
    tail: &mut StepState,
    push_caller: &mut impl FnMut(RuleId, StepState),
) {
    match &hir.exprs[expr].kind {
        ExprKind::Empty | ExprKind::Term(_) | ExprKind::Adjacent => {}
        ExprKind::And(body) | ExprKind::Not(body) | ExprKind::Label { body, .. } => {
            collect_callers_expr(hir, *body, tail, push_caller);
        }
        ExprKind::Rule(callee) => {
            push_caller(*callee, tail.clone());
        }
        ExprKind::Alt(arms) => {
            for arm in arms {
                collect_callers_expr(hir, arm.expr, tail, push_caller);
            }
        }
        ExprKind::Seq(items) => {
            let saved_len = tail.len();
            for idx in 0..items.len() {
                tail.truncate(saved_len);
                for &next_item in items[idx + 1..].iter().rev() {
                    tail.push(StepItem::Expr(next_item));
                }
                collect_callers_expr(hir, items[idx], tail, push_caller);
            }
            tail.truncate(saved_len);
        }
        ExprKind::Repeat { body, max, .. } => {
            let saved_len = tail.len();
            match *max {
                None => tail.push(StepItem::Star(*body)),
                Some(m) if m > 1 => tail.push(StepItem::RepeatRem {
                    body: *body,
                    rem_min: 0,
                    rem_max: Some(m - 1),
                }),
                _ => {}
            }
            collect_callers_expr(hir, *body, tail, push_caller);
            tail.truncate(saved_len);
        }
    }
}

fn compute_first_k_table_with_facts(hir: &Hir, facts: &GrammarFacts, k: usize) -> Vec<FirstKSet> {
    if k == 1 {
        return hir
            .rules
            .ids()
            .map(|rid| {
                let mut set = BTreeSet::new();
                if facts.is_nullable(rid) {
                    set.insert(Vec::new());
                }
                for bit in facts.first1[rid.index()].ones() {
                    if bit < facts.eof_bit {
                        set.insert(vec![LookaheadSym::Term(Idx::from_index(bit))]);
                    }
                }
                set
            })
            .collect();
    }
    compute_first_k_table(hir, k)
}

fn compute_first_k_table(hir: &Hir, k: usize) -> Vec<FirstKSet> {
    let mut table = vec![BTreeSet::new(); hir.rules.len()];

    loop {
        let mut changed = false;
        for (rid, rule) in hir.rules.iter() {
            let new_set = match rule.body {
                RuleBody::Ebnf(expr) => eval_expr_first_k(hir, expr, k, &table),
                RuleBody::Operators(op_id) => eval_op_rule_first_k(hir, op_id, k, &table),
            };
            let dst = &mut table[rid.index()];
            for tup in new_set {
                if dst.insert(tup) {
                    changed = true;
                }
            }
        }
        if !changed {
            break;
        }
    }

    table
}

fn eval_op_rule_first_k(
    hir: &Hir,
    op_id: OpRuleId,
    k: usize,
    rule_first_k: &[FirstKSet],
) -> FirstKSet {
    let op_rule = &hir.op_rules[op_id];
    let self_set = &rule_first_k[op_rule.rule.index()];
    let mut out = BTreeSet::new();

    for atom in &op_rule.atoms {
        out.extend(eval_expr_first_k(hir, atom.expr, k, rule_first_k));
    }
    for tier in &op_rule.tiers {
        for arm in &tier.arms {
            let derived = match arm.form {
                OpForm::Prefix { head, .. } => {
                    let h = eval_expr_first_k(hir, head, k, rule_first_k);
                    concat_k(&h, self_set, k)
                }
                OpForm::Postfix { suffix, .. } => {
                    let s = eval_expr_first_k(hir, suffix, k, rule_first_k);
                    concat_k(self_set, &s, k)
                }
                OpForm::Binary { op, .. } => {
                    let o = eval_expr_first_k(hir, op, k, rule_first_k);
                    let tail = concat_k(&o, self_set, k);
                    concat_k(self_set, &tail, k)
                }
                OpForm::Ternary { first, second, .. } => {
                    let f = eval_expr_first_k(hir, first, k, rule_first_k);
                    let s = eval_expr_first_k(hir, second, k, rule_first_k);
                    let tail1 = concat_k(&s, self_set, k);
                    let tail2 = concat_k(self_set, &tail1, k);
                    let tail3 = concat_k(&f, &tail2, k);
                    concat_k(self_set, &tail3, k)
                }
            };
            out.extend(derived);
        }
    }

    out
}

fn eval_expr_first_k(hir: &Hir, expr: ExprId, k: usize, rule_first_k: &[FirstKSet]) -> FirstKSet {
    match &hir.exprs[expr].kind {
        ExprKind::Empty | ExprKind::And(_) | ExprKind::Not(_) | ExprKind::Adjacent => {
            let mut s = BTreeSet::new();
            s.insert(Vec::new());
            s
        }
        ExprKind::Term(tid) => {
            let mut s = BTreeSet::new();
            s.insert(vec![LookaheadSym::Term(*tid)]);
            s
        }
        ExprKind::Rule(rid) => rule_first_k[rid.index()].clone(),
        ExprKind::Seq(items) => {
            let mut acc = BTreeSet::new();
            acc.insert(Vec::new());
            for &item in items {
                let part = eval_expr_first_k(hir, item, k, rule_first_k);
                acc = concat_k(&acc, &part, k);
                if acc.is_empty() {
                    break;
                }
            }
            acc
        }
        ExprKind::Alt(arms) => {
            let mut out = BTreeSet::new();
            for arm in arms {
                out.extend(eval_expr_first_k(hir, arm.expr, k, rule_first_k));
            }
            out
        }
        ExprKind::Repeat { body, min, max } => {
            let body_set = eval_expr_first_k(hir, *body, k, rule_first_k);
            repeat_first_k(&body_set, *min, *max, k)
        }
        ExprKind::Label { body, .. } => eval_expr_first_k(hir, *body, k, rule_first_k),
    }
}

fn repeat_first_k(body: &FirstKSet, min: u32, max: Option<u32>, k: usize) -> FirstKSet {
    if body.is_empty() {
        let mut s = BTreeSet::new();
        if min == 0 {
            s.insert(Vec::new());
        }
        return s;
    }

    let mut mandatory = BTreeSet::new();
    mandatory.insert(Vec::new());
    for _ in 0..min {
        let next = concat_k(&mandatory, body, k);
        if next == mandatory {
            break;
        }
        mandatory = next;
    }

    match max {
        Some(m) => {
            if m <= min {
                return mandatory;
            }
            let mut opt_body = body.clone();
            opt_body.insert(Vec::new());
            for _ in min..m {
                let next = concat_k(&mandatory, &opt_body, k);
                if next == mandatory {
                    break;
                }
                mandatory = next;
            }
            mandatory
        }
        None => {
            let mut star = BTreeSet::new();
            star.insert(Vec::new());
            loop {
                let mut next = concat_k(body, &star, k);
                next.insert(Vec::new());
                if next == star {
                    break;
                }
                star = next;
            }
            concat_k(&mandatory, &star, k)
        }
    }
}

fn concat_k(left: &FirstKSet, right: &FirstKSet, k: usize) -> FirstKSet {
    if left.is_empty() || right.is_empty() {
        return BTreeSet::new();
    }
    let mut out = BTreeSet::new();
    for l in left {
        if l.len() >= k || l.last() == Some(&LookaheadSym::Eof) {
            out.insert(l[..l.len().min(k)].to_vec());
            continue;
        }
        for r in right {
            let mut combined = Vec::with_capacity((l.len() + r.len()).min(k));
            combined.extend_from_slice(l);
            let rem = k - combined.len();
            for &sym in r.iter().take(rem) {
                combined.push(sym);
                if sym == LookaheadSym::Eof {
                    break;
                }
            }
            out.insert(combined);
        }
    }
    out
}

fn collect_expected_first(arms: &[Vec<Vec<LookaheadSym>>]) -> Vec<LookaheadSym> {
    let mut syms = BTreeSet::new();
    for arm in arms {
        for tuple in arm {
            if let Some(&first) = tuple.first() {
                syms.insert(first);
            }
        }
    }
    syms.into_iter().collect()
}

fn format_tuple(hir: &Hir, tuple: &[LookaheadSym]) -> String {
    if tuple.is_empty() {
        return "ε".to_string();
    }
    tuple
        .iter()
        .map(|sym| match sym {
            LookaheadSym::Term(tid) => hir.terminals[*tid].display.clone(),
            LookaheadSym::Eof => "<EOF>".to_string(),
        })
        .collect::<Vec<_>>()
        .join(" ")
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::analysis::compute_facts;
    use crate::hir::lower_grammar;
    use crate::span::MemorySourceProvider;

    fn lower_src(src: &str) -> Hir {
        lower_grammar("test", "test.ehwaz", src, &MemorySourceProvider::new())
            .expect("grammar should lower cleanly")
    }

    fn rule_expr(hir: &Hir, name: &str) -> ExprId {
        let rule = hir
            .rules
            .values()
            .iter()
            .find(|r| r.name == name)
            .unwrap_or_else(|| panic!("missing rule `{name}`"));
        match rule.body {
            RuleBody::Ebnf(e) => e,
            RuleBody::Operators(_) => panic!("rule `{name}` is an OpRule"),
        }
    }

    fn term_sym(hir: &Hir, display: &str) -> LookaheadSym {
        let id = hir
            .terminals
            .iter()
            .find(|(_, t)| t.display == display || t.name == display)
            .map(|(id, _)| id)
            .unwrap_or_else(|| panic!("missing terminal `{display}`"));
        LookaheadSym::Term(id)
    }

    #[test]
    fn guarded_ll2_cycle_and_short_tuples_at_eof() {
        let src = r#"
            IDENT = /[a-z]+/
            start expr = "(" expr ")"
                       | IDENT "[" expr "]"
                       | IDENT
        "#;
        let hir = lower_src(src);
        let facts = compute_facts(&hir);
        assert!(facts.left_recursive_cycles.is_empty());

        let ll = analyze_ll(&hir, &facts, 4).expect("guarded LL(2) grammar succeeds");
        let root_expr = rule_expr(&hir, "expr");
        let dec_id = ll.expr_to_decision[&root_expr];
        let dec = &ll.decisions[dec_id];

        assert_eq!(dec.k, 2);
        let ident = term_sym(&hir, "IDENT");
        let lbrack = term_sym(&hir, "\"[\"");
        let rbrack = term_sym(&hir, "\"]\"");
        let rparen = term_sym(&hir, "\")\"");

        assert!(dec.arms[1].contains(&vec![ident, lbrack]));
        assert!(dec.arms[2].contains(&vec![ident, rparen]));
        assert!(dec.arms[2].contains(&vec![ident, rbrack]));
        assert!(dec.arms[2].contains(&vec![ident, LookaheadSym::Eof]));

        // At k=3, short tuple `[IDENT, Eof]` of length 2 < 3 is preserved via `expr_first_k` too:
        let f3 = expr_first_k(&hir, &facts, root_expr, 3);
        assert!(f3.contains(&vec![ident]));
        let lparen = term_sym(&hir, "\"(\"");
        assert!(f3.contains(&vec![lparen, ident, rparen]));
        assert!(f3.contains(&vec![lparen, lparen, lparen]));
    }

    #[test]
    fn multi_iteration_repeat_first_k_and_seq_first_k() {
        let src = r#"
            start entry = "a"* "b"
        "#;
        let hir = lower_src(src);
        let facts = compute_facts(&hir);
        let entry_expr = rule_expr(&hir, "entry");

        let a = term_sym(&hir, "\"a\"");
        let b = term_sym(&hir, "\"b\"");

        let f3 = expr_first_k(&hir, &facts, entry_expr, 3);
        assert_eq!(f3, vec![vec![a, a, a], vec![a, a, b], vec![a, b], vec![b],]);

        let items = match &hir.exprs[entry_expr].kind {
            ExprKind::Seq(items) => items.clone(),
            other => panic!("expected Seq, got {other:?}"),
        };
        let sf2 = seq_first_k(&hir, &facts, &items, 2);
        assert_eq!(sf2, vec![vec![a, a], vec![a, b], vec![b]]);
    }

    #[test]
    fn preserves_short_eof_tuple_for_optional_at_k2() {
        let src = r#"
            start entry = "a"?
        "#;
        let hir = lower_src(src);
        let facts = compute_facts(&hir);
        let ll = analyze_ll(&hir, &facts, 2).expect("optional succeeds at k=1");
        let entry_expr = rule_expr(&hir, "entry");
        let dec = &ll.decisions[ll.expr_to_decision[&entry_expr]];
        assert_eq!(dec.k, 1);
        assert_eq!(dec.arms[0], vec![vec![term_sym(&hir, "\"a\"")]]);
        assert_eq!(dec.arms[1], vec![vec![LookaheadSym::Eof]]);

        // Now force k=2 so exit at EOF has tuple `[Eof]` (len 1 < k=2):
        let src2 = r#"
            start entry = ("a" "b") | ("a" "c") | "d"?
        "#;
        let hir2 = lower_src(src2);
        let facts2 = compute_facts(&hir2);
        let ll2 = analyze_ll(&hir2, &facts2, 2).expect("succeeds at k=2");
        let root2 = rule_expr(&hir2, "entry");
        let dec2 = &ll2.decisions[ll2.expr_to_decision[&root2]];
        assert_eq!(dec2.k, 2);
        assert!(dec2.arms[2].contains(&vec![LookaheadSym::Eof]));
    }

    #[test]
    fn detects_repeat_exit_conflict_and_allows_ll2_resolution() {
        // Unresolvable repeat/exit conflict even at k=3: `("a"?)+ "b"` and `"a"* "a"*`
        let bad_src = r#"
            start entry = ("a"?)+ "b"
        "#;
        let bad_hir = lower_src(bad_src);
        let bad_facts = compute_facts(&bad_hir);
        let diags = analyze_ll(&bad_hir, &bad_facts, 3).expect_err("ambiguous repeat must fail");
        assert!(diags.errors().any(|d| d.code == "E_LL_CONFLICT"));

        let bad_src2 = r#"
            start entry = "a"* "a"*
        "#;
        let bad_hir2 = lower_src(bad_src2);
        let bad_facts2 = compute_facts(&bad_hir2);
        let diags2 =
            analyze_ll(&bad_hir2, &bad_facts2, 3).expect_err("ambiguous repeat pair must fail");
        assert!(diags2.errors().any(|d| d.code == "E_LL_CONFLICT"));

        // `"a"* "a"` fails at k=1, but resolves cleanly at k=2 (continue = [a, a], exit = [a, EOF])!
        let ll2_src = r#"
            start entry = "a"* "a"
        "#;
        let ll2_hir = lower_src(ll2_src);
        let ll2_facts = compute_facts(&ll2_hir);
        let diags_k1 = analyze_ll(&ll2_hir, &ll2_facts, 1).expect_err("fails at k=1");
        assert!(diags_k1.errors().any(|d| d.code == "E_LL_CONFLICT"));
        let ll = analyze_ll(&ll2_hir, &ll2_facts, 2).expect("resolved at k=2");
        let entry_expr = rule_expr(&ll2_hir, "entry");
        let items = match &ll2_hir.exprs[entry_expr].kind {
            ExprKind::Seq(items) => items,
            _ => panic!("expected Seq"),
        };
        let dec = &ll.decisions[ll.expr_to_decision[&items[0]]];
        assert_eq!(dec.k, 2);

        // Resolvable at k=2: `"a"? "a"` (continue = [a, a], exit = [a, EOF])
        let ok_src = r#"
            start entry = "a"? "a"
        "#;
        let ok_hir = lower_src(ok_src);
        let ok_facts = compute_facts(&ok_hir);
        let ll_opt = analyze_ll(&ok_hir, &ok_facts, 2).expect("resolved at k=2");
        let entry_expr = rule_expr(&ok_hir, "entry");
        let items = match &ok_hir.exprs[entry_expr].kind {
            ExprKind::Seq(items) => items,
            _ => panic!("expected Seq"),
        };
        let dec = &ll_opt.decisions[ll_opt.expr_to_decision[&items[0]]];
        assert_eq!(dec.k, 2);
    }

    #[test]
    fn emits_left_recursion_unproductive_and_unreachable_diagnostics() {
        let src = r#"
            start entry = a | dead
            a = b "x" | "y"
            b = a "z"
            dead = "(" dead ")"
            unused = "q"
        "#;
        let hir = lower_src(src);
        let facts = compute_facts(&hir);
        let diags = analyze_ll(&hir, &facts, 2).expect_err("must report grammar errors");

        assert!(diags.errors().any(|d| d.code == "E_LL_LEFT_RECURSION"));
        assert!(diags.errors().any(|d| d.code == "E_GRAMMAR_UNPRODUCTIVE"));
        assert!(diags.warnings().any(|d| d.code == "W_GRAMMAR_UNREACHABLE"));

        // Warning alone must NOT fail analyze_ll:
        let warn_only_src = r#"
            start entry = "ok"
            unused = "dead"
        "#;
        let warn_hir = lower_src(warn_only_src);
        let warn_facts = compute_facts(&warn_hir);
        analyze_ll(&warn_hir, &warn_facts, 2).expect("warnings alone must succeed");
    }

    #[test]
    fn op_rule_nud_led_auto_k_and_external_follow_conflict() {
        // Auto-bump nud_k=2 (IDENT vs IDENT "(" ")") and led_k=2 ("is" vs "is" "not").
        let ok_src = r#"
            IDENT = /[a-z]+/
            start stmt = expr ";"
            expr = IDENT
                 | IDENT "(" expr ")"
                 | "(" expr ")"
              > prefix "-" expr
              > left expr "is" expr
              > left expr "is" "not" expr
        "#;
        let ok_hir = lower_src(ok_src);
        let ok_facts = compute_facts(&ok_hir);
        let ll = analyze_ll(&ok_hir, &ok_facts, 3).expect("op rule should resolve at k=2");
        let op_analysis = ll.op_rules[0].as_ref().expect("op_rule analyzed");
        assert_eq!(op_analysis.nud_k, 2);
        assert_eq!(op_analysis.led_k, 2);

        // External FOLLOW conflict: `stmt` expects `+` right after `expr`, colliding with `expr + expr`.
        let bad_src = r#"
            INT = /[0-9]+/
            start stmt = expr "+" INT ";"
            expr = INT
              > left expr "+" expr
        "#;
        let bad_hir = lower_src(bad_src);
        let bad_facts = compute_facts(&bad_hir);
        let diags =
            analyze_ll(&bad_hir, &bad_facts, 2).expect_err("external follow conflict must fail");
        assert!(diags.errors().any(|d| d.code == "E_LL_OP_FOLLOW_CONFLICT"));

        // `nud` conflict even up to max_k=2, and `led` conflict even up to max_k=2:
        let nud_bad = lower_src(
            r#"
            INT = /[0-9]+/
            start expr = "-" INT | "-" "-" INT
              > prefix "-" expr
        "#,
        );
        let nud_bad_facts = compute_facts(&nud_bad);
        let nud_diags = analyze_ll(&nud_bad, &nud_bad_facts, 2).expect_err("nud conflict");
        assert!(nud_diags.errors().any(|d| d.code == "E_LL_CONFLICT"));

        let led_bad = lower_src(
            r#"
            INT = /[0-9]+/
            start expr = INT
              > left expr "is" "not" expr
              > left expr "is" "not" "equal" expr
        "#,
        );
        let led_bad_facts = compute_facts(&led_bad);
        let led_diags = analyze_ll(&led_bad, &led_bad_facts, 2).expect_err("led conflict at k=2");
        assert!(led_diags.errors().any(|d| d.code == "E_LL_CONFLICT"));
        assert!(analyze_ll(&led_bad, &led_bad_facts, 3).is_ok());
    }

    #[test]
    fn repeat_inner_alt_threads_loop_continuation_and_op_inner_decisions() {
        // Inner Alt ("a" | "a" "b") inside `*` followed by "c" resolves at k=2 by looking into loop-back!
        let src = r#"
            start entry = ("a" | "a" "b")* "c"
        "#;
        let hir = lower_src(src);
        let facts = compute_facts(&hir);
        let ll = analyze_ll(&hir, &facts, 2).expect("inner alt in repeat resolves at k=2");
        assert_eq!(ll.decisions.len(), 2);

        // OpRule containing inner Optional and Repeat decisions in atom and Alt in prefix
        let op_src = r#"
            INT = /[0-9]+/
            start expr = INT
                       | "(" (expr ("," expr)*)? ")"
              > prefix ("-" | "+") expr
              > left expr "*" expr
        "#;
        let op_hir = lower_src(op_src);
        let op_facts = compute_facts(&op_hir);
        let op_ll =
            analyze_ll(&op_hir, &op_facts, 2).expect("op rule with inner decisions succeeds");
        assert_eq!(op_ll.decisions.len(), 3);
    }
}
