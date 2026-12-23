use std::collections::BTreeSet;

use fixedbitset::FixedBitSet;

use crate::analysis::facts::{
    collect_expr_first1, expr_nullable, propagate_follow1_expr, union_changed,
};
use crate::analysis::{DecisionAnalysis, GrammarFacts, LlAnalysis, OpArmLookahead, OpRuleAnalysis};
use crate::arena::{ExprId, Idx, OpRuleId, RuleId};
use crate::diagnostic::{Diagnostic, Diagnostics, Severity};
use crate::hir::{ExprKind, Hir, OpForm, RuleBody};
use crate::plan::{DecisionKind, LookaheadSym};
use crate::span::Span;

type FirstKSet = BTreeSet<Vec<LookaheadSym>>;

#[derive(Debug, Clone, Copy)]
enum ContItem {
    Expr(ExprId),
    Star(ExprId),
    Opt(ExprId),
    Rule(RuleId),
}

/// Perform LL(k) lookahead analysis (with per-decision auto-`k` up to `max_k`)
/// and Pratt operator `nud`/`led`/external-FOLLOW checks over `hir`.
pub fn analyze_ll(hir: &Hir, facts: &GrammarFacts, max_k: u8) -> Result<LlAnalysis, Diagnostics> {
    let mut diags = Diagnostics::new();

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
    tables: Vec<Option<(Vec<FirstKSet>, Vec<FirstKSet>)>>,
    analysis: LlAnalysis,
    errors: Vec<Diagnostic>,
}

impl<'a> LlCtx<'a> {
    fn new(hir: &'a Hir, facts: &'a GrammarFacts, max_k: u8) -> Self {
        Self {
            hir,
            facts,
            max_k,
            tables: vec![None; max_k as usize + 1],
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

    fn ensure_tables(&mut self, k: usize) {
        ensure_tables_in(self.hir, self.facts, &mut self.tables, k);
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
            ExprKind::Empty | ExprKind::Term(_) | ExprKind::Rule(_) => {}
            ExprKind::And(_) | ExprKind::Not(_) | ExprKind::Adjacent => {
                self.errors.push(
                    Diagnostic::error(
                        "E_ENGINE_UNSUPPORTED_FEATURE",
                        "PEG lookahead predicates (`&`, `!`) and token adjacency (`~`) are only supported by the `packrat` engine",
                    )
                    .with_label(
                        self.hir.exprs[expr].span,
                        "unsupported in LL engine; use `--engine packrat`",
                    ),
                );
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
                let cont = self.eval_tail(owner, tail, 1);
                self.ensure_tables(1);
                let first = {
                    let (first_k, _) = self.tables[1].as_ref().expect("populated");
                    eval_expr_first_k(self.hir, arm.expr, 1, first_k)
                };
                let set = concat_k(&first, &cont, 1);
                chosen_arms.push(set.into_iter().collect::<Vec<_>>());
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

        for k in 1..=self.max_k as usize {
            let cont = self.eval_tail(owner, tail, k);
            let mut arm_sets = Vec::with_capacity(arms.len());
            self.ensure_tables(k);
            let (first_k, _) = self.tables[k].as_ref().expect("populated");
            for arm in arms {
                let head = eval_expr_first_k(self.hir, arm.expr, k, first_k);
                arm_sets.push(concat_k(&head, &cont, k));
            }

            if let Some((i, j, witness)) = find_first_conflict(&arm_sets) {
                if k == self.max_k as usize {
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
                continue;
            }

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
                k: k as u8,
                arms: arms_vec,
                expected_first,
            });
            self.analysis.expr_to_decision.insert(expr, id);
            return;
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

        for k in 1..=self.max_k as usize {
            let exit_set = self.eval_tail(owner, tail, k);
            let continue_set = {
                self.ensure_tables(k);
                let (first_k, _) = self.tables[k].as_ref().expect("populated");
                let body_first = eval_expr_first_k(self.hir, body, k, first_k);
                let rest = match max {
                    None => {
                        let star = repeat_first_k(&body_first, 0, None, k);
                        concat_k(&star, &exit_set, k)
                    }
                    Some(m) if m > min => {
                        let extra = repeat_first_k(&body_first, 0, Some(m - min - 1), k);
                        concat_k(&extra, &exit_set, k)
                    }
                    _ => exit_set.clone(),
                };
                concat_k(&body_first, &rest, k)
            };

            if let Some(witness) = find_pair_conflict(&continue_set, &exit_set) {
                if k == self.max_k as usize {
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
                continue;
            }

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
                k: k as u8,
                arms: arms_vec,
                expected_first,
            });
            self.analysis.expr_to_decision.insert(expr, id);
            return;
        }
    }

    fn eval_tail(&mut self, owner: RuleId, tail: &[ContItem], k: usize) -> FirstKSet {
        self.ensure_tables(k);
        let (first_k, follow_k) = self.tables[k].as_ref().expect("populated");
        let mut acc = follow_k[owner.index()].clone();
        for &item in tail.iter().rev() {
            let item_set = match item {
                ContItem::Expr(e) => eval_expr_first_k(self.hir, e, k, first_k),
                ContItem::Star(b) => {
                    let inner = eval_expr_first_k(self.hir, b, k, first_k);
                    repeat_first_k(&inner, 0, None, k)
                }
                ContItem::Opt(b) => {
                    let inner = eval_expr_first_k(self.hir, b, k, first_k);
                    repeat_first_k(&inner, 0, Some(1), k)
                }
                ContItem::Rule(r) => first_k[r.index()].clone(),
            };
            acc = concat_k(&item_set, &acc, k);
        }
        acc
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

        if nud_sources.len() > 1 {
            let mut resolved = false;
            for k in 1..=self.max_k as usize {
                let mut sets = Vec::with_capacity(nud_sources.len());
                self.ensure_tables(k);
                let (first_k, follow_k) = self.tables[k].as_ref().expect("populated");
                let rule_follow = &follow_k[self_rule.index()];
                let self_plus_follow = concat_k(&first_k[self_rule.index()], rule_follow, k);

                for src in &nud_sources {
                    let set = match *src {
                        NudSource::Atom(idx) => {
                            let atom_expr = self.hir.op_rules[op_id].atoms[idx].expr;
                            let head = eval_expr_first_k(self.hir, atom_expr, k, first_k);
                            concat_k(&head, rule_follow, k)
                        }
                        NudSource::Prefix { head, .. } => {
                            let head_set = eval_expr_first_k(self.hir, head, k, first_k);
                            concat_k(&head_set, &self_plus_follow, k)
                        }
                    };
                    sets.push(set);
                }

                if let Some((i, j, witness)) = find_first_conflict(&sets) {
                    if k == self.max_k as usize {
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
                    }
                    continue;
                }

                chosen_nud_k = k as u8;
                nud_sets_final = sets;
                resolved = true;
                break;
            }
            if !resolved {
                chosen_nud_k = self.max_k;
            }
        } else if nud_sources.len() == 1 {
            self.ensure_tables(1);
            let (first_k, follow_k) = self.tables[1].as_ref().expect("populated");
            let rule_follow = &follow_k[self_rule.index()];
            let self_plus_follow = concat_k(&first_k[self_rule.index()], rule_follow, 1);
            nud_sets_final[0] = match nud_sources[0] {
                NudSource::Atom(idx) => {
                    let atom_expr = self.hir.op_rules[op_id].atoms[idx].expr;
                    let head = eval_expr_first_k(self.hir, atom_expr, 1, first_k);
                    concat_k(&head, rule_follow, 1)
                }
                NudSource::Prefix { head, .. } => {
                    let head_set = eval_expr_first_k(self.hir, head, 1, first_k);
                    concat_k(&head_set, &self_plus_follow, 1)
                }
            };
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

        let mut chosen_led_k = 1u8;
        let mut led_sets_final: Vec<FirstKSet> = vec![BTreeSet::new(); led_sources.len()];

        if led_sources.len() > 1 {
            let mut resolved = false;
            for k in 1..=self.max_k as usize {
                let mut sets = Vec::with_capacity(led_sources.len());
                self.ensure_tables(k);
                let (first_k, follow_k) = self.tables[k].as_ref().expect("populated");
                let rule_follow = &follow_k[self_rule.index()];
                let self_plus_follow = concat_k(&first_k[self_rule.index()], rule_follow, k);

                for src in &led_sources {
                    let form = &self.hir.op_rules[op_id].tiers[src.tier].arms[src.arm].form;
                    let set = eval_led_lookahead(
                        self.hir,
                        self_rule,
                        form,
                        k,
                        first_k,
                        rule_follow,
                        &self_plus_follow,
                    );
                    sets.push(set);
                }

                if let Some((i, j, witness)) = find_first_conflict(&sets) {
                    if k == self.max_k as usize {
                        let witness_str = format_tuple(self.hir, &witness);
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
                    continue;
                }

                chosen_led_k = k as u8;
                led_sets_final = sets;
                resolved = true;
                break;
            }
            if !resolved {
                chosen_led_k = self.max_k;
            }
        } else if led_sources.len() == 1 {
            self.ensure_tables(1);
            let (first_k, follow_k) = self.tables[1].as_ref().expect("populated");
            let rule_follow = &follow_k[self_rule.index()];
            let self_plus_follow = concat_k(&first_k[self_rule.index()], rule_follow, 1);
            let src = &led_sources[0];
            let form = &self.hir.op_rules[op_id].tiers[src.tier].arms[src.arm].form;
            led_sets_final[0] = eval_led_lookahead(
                self.hir,
                self_rule,
                form,
                1,
                first_k,
                rule_follow,
                &self_plus_follow,
            );
        }

        // 3. Check external FOLLOW_1 of `self_rule` against `led` first tokens.
        self.check_op_external_follow(op_id);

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

    fn check_op_external_follow(&mut self, target_op_id: OpRuleId) {
        let op_rule = &self.hir.op_rules[target_op_id];
        let target_rule = op_rule.rule;
        let num_rules = self.hir.rules.len();
        let eof_bit = self.facts.eof_bit;
        let term_bits = eof_bit + 1;

        let mut ext_follow = vec![FixedBitSet::with_capacity(term_bits); num_rules];
        if self.hir.start_rule.is_valid() && self.hir.start_rule.index() < num_rules {
            ext_follow[self.hir.start_rule.index()].insert(eof_bit);
        }

        loop {
            let mut changed = false;
            for (rid, rule) in self.hir.rules.iter() {
                if !self.facts.is_reachable(rid) {
                    continue;
                }
                let rule_follow = ext_follow[rid.index()].clone();
                match rule.body {
                    RuleBody::Ebnf(expr) => {
                        if propagate_follow1_expr(
                            self.hir,
                            expr,
                            &rule_follow,
                            term_bits,
                            &self.facts.nullable,
                            &self.facts.first1,
                            &mut ext_follow,
                        ) {
                            changed = true;
                        }
                    }
                    RuleBody::Operators(op_id) => {
                        let cur_op = &self.hir.op_rules[op_id];
                        let self_idx = cur_op.rule.index();
                        let self_null = self.facts.is_nullable(cur_op.rule);

                        for atom in &cur_op.atoms {
                            if propagate_follow1_expr(
                                self.hir,
                                atom.expr,
                                &rule_follow,
                                term_bits,
                                &self.facts.nullable,
                                &self.facts.first1,
                                &mut ext_follow,
                            ) {
                                changed = true;
                            }
                        }

                        let mut after_self = self.facts.first1[self_idx].clone();
                        if self_null {
                            after_self.union_with(&rule_follow);
                        }

                        for tier in &cur_op.tiers {
                            for arm in &tier.arms {
                                match arm.form {
                                    OpForm::Prefix { head, .. } => {
                                        if propagate_follow1_expr(
                                            self.hir,
                                            head,
                                            &after_self,
                                            term_bits,
                                            &self.facts.nullable,
                                            &self.facts.first1,
                                            &mut ext_follow,
                                        ) {
                                            changed = true;
                                        }
                                    }
                                    OpForm::Postfix { suffix, .. } => {
                                        if op_id != target_op_id {
                                            let mut after_lhs =
                                                FixedBitSet::with_capacity(term_bits);
                                            collect_expr_first1(
                                                self.hir,
                                                suffix,
                                                &self.facts.nullable,
                                                &self.facts.first1,
                                                &mut after_lhs,
                                            );
                                            if expr_nullable(self.hir, suffix, &self.facts.nullable)
                                            {
                                                after_lhs.union_with(&rule_follow);
                                            }
                                            if union_changed(&mut ext_follow[self_idx], &after_lhs)
                                            {
                                                changed = true;
                                            }
                                        }
                                        if propagate_follow1_expr(
                                            self.hir,
                                            suffix,
                                            &rule_follow,
                                            term_bits,
                                            &self.facts.nullable,
                                            &self.facts.first1,
                                            &mut ext_follow,
                                        ) {
                                            changed = true;
                                        }
                                    }
                                    OpForm::Binary { op, .. } => {
                                        if op_id != target_op_id {
                                            let mut after_lhs =
                                                FixedBitSet::with_capacity(term_bits);
                                            collect_expr_first1(
                                                self.hir,
                                                op,
                                                &self.facts.nullable,
                                                &self.facts.first1,
                                                &mut after_lhs,
                                            );
                                            if expr_nullable(self.hir, op, &self.facts.nullable) {
                                                after_lhs.union_with(&after_self);
                                            }
                                            if union_changed(&mut ext_follow[self_idx], &after_lhs)
                                            {
                                                changed = true;
                                            }
                                        }
                                        if propagate_follow1_expr(
                                            self.hir,
                                            op,
                                            &after_self,
                                            term_bits,
                                            &self.facts.nullable,
                                            &self.facts.first1,
                                            &mut ext_follow,
                                        ) {
                                            changed = true;
                                        }
                                    }
                                    OpForm::Ternary { first, second, .. } => {
                                        let mut after_mid = FixedBitSet::with_capacity(term_bits);
                                        collect_expr_first1(
                                            self.hir,
                                            second,
                                            &self.facts.nullable,
                                            &self.facts.first1,
                                            &mut after_mid,
                                        );
                                        if expr_nullable(self.hir, second, &self.facts.nullable) {
                                            after_mid.union_with(&after_self);
                                        }

                                        let mut after_first = self.facts.first1[self_idx].clone();
                                        if self_null {
                                            after_first.union_with(&after_mid);
                                        }

                                        if op_id != target_op_id {
                                            let mut after_test =
                                                FixedBitSet::with_capacity(term_bits);
                                            collect_expr_first1(
                                                self.hir,
                                                first,
                                                &self.facts.nullable,
                                                &self.facts.first1,
                                                &mut after_test,
                                            );
                                            if expr_nullable(self.hir, first, &self.facts.nullable)
                                            {
                                                after_test.union_with(&after_first);
                                            }
                                            if union_changed(&mut ext_follow[self_idx], &after_test)
                                            {
                                                changed = true;
                                            }
                                        }
                                        // Mid operand of Ternary is parsed at bp=0 before `second`,
                                        // so `second` also acts as a follow delimiter for `self_rule`.
                                        if union_changed(&mut ext_follow[self_idx], &after_mid) {
                                            changed = true;
                                        }
                                        if propagate_follow1_expr(
                                            self.hir,
                                            first,
                                            &after_first,
                                            term_bits,
                                            &self.facts.nullable,
                                            &self.facts.first1,
                                            &mut ext_follow,
                                        ) {
                                            changed = true;
                                        }
                                        if propagate_follow1_expr(
                                            self.hir,
                                            second,
                                            &after_self,
                                            term_bits,
                                            &self.facts.nullable,
                                            &self.facts.first1,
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

        let target_ext = &ext_follow[target_rule.index()];
        let rule_name = &self.hir.rules[target_rule].name;

        for tier in &op_rule.tiers {
            for arm in &tier.arms {
                let head_expr = match arm.form {
                    OpForm::Prefix { .. } => continue,
                    OpForm::Postfix { suffix, .. } => suffix,
                    OpForm::Binary { op, .. } => op,
                    OpForm::Ternary { first, .. } => first,
                };
                let mut led_first = FixedBitSet::with_capacity(term_bits);
                collect_expr_first1(
                    self.hir,
                    head_expr,
                    &self.facts.nullable,
                    &self.facts.first1,
                    &mut led_first,
                );
                let mut overlap_syms = Vec::new();
                for bit in led_first.ones() {
                    if target_ext.contains(bit) {
                        if bit == eof_bit {
                            overlap_syms.push("<EOF>".to_string());
                        } else {
                            overlap_syms
                                .push(self.hir.terminals[Idx::from_index(bit)].display.clone());
                        }
                    }
                }
                if !overlap_syms.is_empty() {
                    let syms_str = overlap_syms.join(", ");
                    self.errors.push(
                        Diagnostic::error(
                            "E_LL_OP_FOLLOW_CONFLICT",
                            format!(
                                "operator `led` token(s) [{syms_str}] in precedence rule `{rule_name}` conflict with external FOLLOW set"
                            ),
                        )
                        .with_label(
                            arm.span,
                            format!(
                                "`led` operator starts with {syms_str}, which can follow `{rule_name}` externally"
                            ),
                        )
                        .with_secondary(
                            self.hir.rules[target_rule].span,
                            format!("precedence rule `{rule_name}` defined here"),
                        ),
                    );
                }
            }
        }
    }
}

fn ensure_tables_in(
    hir: &Hir,
    facts: &GrammarFacts,
    tables: &mut [Option<(Vec<FirstKSet>, Vec<FirstKSet>)>],
    k: usize,
) {
    if tables[k].is_none() {
        let first_k = compute_first_k_table_with_facts(hir, facts, k);
        let follow_k = compute_follow_k_table(hir, facts, &first_k, k);
        tables[k] = Some((first_k, follow_k));
    }
}

fn eval_led_lookahead(
    hir: &Hir,
    self_rule: RuleId,
    form: &OpForm,
    k: usize,
    first_k: &[FirstKSet],
    rule_follow: &FirstKSet,
    self_plus_follow: &FirstKSet,
) -> FirstKSet {
    match *form {
        OpForm::Prefix { .. } => BTreeSet::new(),
        OpForm::Postfix { suffix, .. } => {
            let head = eval_expr_first_k(hir, suffix, k, first_k);
            concat_k(&head, rule_follow, k)
        }
        OpForm::Binary { op, .. } => {
            let head = eval_expr_first_k(hir, op, k, first_k);
            concat_k(&head, self_plus_follow, k)
        }
        OpForm::Ternary { first, second, .. } => {
            let s1 = eval_expr_first_k(hir, first, k, first_k);
            let s2 = eval_expr_first_k(hir, second, k, first_k);
            let after_mid = concat_k(&s2, self_plus_follow, k);
            let after_first = concat_k(&first_k[self_rule.index()], &after_mid, k);
            concat_k(&s1, &after_first, k)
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

fn compute_follow_k_table(
    hir: &Hir,
    facts: &GrammarFacts,
    first_k: &[FirstKSet],
    k: usize,
) -> Vec<FirstKSet> {
    let mut follow_k = vec![BTreeSet::new(); hir.rules.len()];
    if hir.start_rule.is_valid() && hir.start_rule.index() < hir.rules.len() {
        follow_k[hir.start_rule.index()].insert(vec![LookaheadSym::Eof]);
    }

    loop {
        let mut changed = false;
        for (rid, rule) in hir.rules.iter() {
            if !facts.is_reachable(rid) {
                continue;
            }
            let rule_follow = follow_k[rid.index()].clone();
            if rule_follow.is_empty() {
                continue;
            }
            match rule.body {
                RuleBody::Ebnf(expr) => {
                    if propagate_follow_k_expr(hir, expr, &rule_follow, k, first_k, &mut follow_k) {
                        changed = true;
                    }
                }
                RuleBody::Operators(op_id) => {
                    if propagate_follow_k_op_rule(
                        hir,
                        op_id,
                        &rule_follow,
                        k,
                        first_k,
                        &mut follow_k,
                    ) {
                        changed = true;
                    }
                }
            }
        }
        if !changed {
            break;
        }
    }

    follow_k
}

fn propagate_follow_k_op_rule(
    hir: &Hir,
    op_id: OpRuleId,
    rule_follow: &FirstKSet,
    k: usize,
    first_k: &[FirstKSet],
    follow_k: &mut [FirstKSet],
) -> bool {
    let op_rule = &hir.op_rules[op_id];
    let self_idx = op_rule.rule.index();
    let mut changed = false;

    for atom in &op_rule.atoms {
        if propagate_follow_k_expr(hir, atom.expr, rule_follow, k, first_k, follow_k) {
            changed = true;
        }
    }

    let after_self = concat_k(&first_k[self_idx], rule_follow, k);

    for tier in &op_rule.tiers {
        for arm in &tier.arms {
            match arm.form {
                OpForm::Prefix { head, .. } => {
                    if propagate_follow_k_expr(hir, head, &after_self, k, first_k, follow_k) {
                        changed = true;
                    }
                }
                OpForm::Postfix { suffix, .. } => {
                    let s_first = eval_expr_first_k(hir, suffix, k, first_k);
                    let after_lhs = concat_k(&s_first, rule_follow, k);
                    if insert_all_changed(&mut follow_k[self_idx], &after_lhs) {
                        changed = true;
                    }
                    if propagate_follow_k_expr(hir, suffix, rule_follow, k, first_k, follow_k) {
                        changed = true;
                    }
                }
                OpForm::Binary { op, .. } => {
                    let o_first = eval_expr_first_k(hir, op, k, first_k);
                    let after_lhs = concat_k(&o_first, &after_self, k);
                    if insert_all_changed(&mut follow_k[self_idx], &after_lhs) {
                        changed = true;
                    }
                    if propagate_follow_k_expr(hir, op, &after_self, k, first_k, follow_k) {
                        changed = true;
                    }
                }
                OpForm::Ternary { first, second, .. } => {
                    let s2 = eval_expr_first_k(hir, second, k, first_k);
                    let after_mid = concat_k(&s2, &after_self, k);
                    let after_first = concat_k(&first_k[self_idx], &after_mid, k);
                    let s1 = eval_expr_first_k(hir, first, k, first_k);
                    let after_test = concat_k(&s1, &after_first, k);

                    if insert_all_changed(&mut follow_k[self_idx], &after_test) {
                        changed = true;
                    }
                    if insert_all_changed(&mut follow_k[self_idx], &after_mid) {
                        changed = true;
                    }
                    if propagate_follow_k_expr(hir, first, &after_first, k, first_k, follow_k) {
                        changed = true;
                    }
                    if propagate_follow_k_expr(hir, second, &after_self, k, first_k, follow_k) {
                        changed = true;
                    }
                }
            }
        }
    }

    changed
}

fn propagate_follow_k_expr(
    hir: &Hir,
    expr: ExprId,
    after: &FirstKSet,
    k: usize,
    first_k: &[FirstKSet],
    follow_k: &mut [FirstKSet],
) -> bool {
    match &hir.exprs[expr].kind {
        ExprKind::Empty
        | ExprKind::Term(_)
        | ExprKind::And(_)
        | ExprKind::Not(_)
        | ExprKind::Adjacent => false,
        ExprKind::Rule(callee) => insert_all_changed(&mut follow_k[callee.index()], after),
        ExprKind::Label { body, .. } => {
            propagate_follow_k_expr(hir, *body, after, k, first_k, follow_k)
        }
        ExprKind::Alt(arms) => {
            let mut changed = false;
            for arm in arms {
                if propagate_follow_k_expr(hir, arm.expr, after, k, first_k, follow_k) {
                    changed = true;
                }
            }
            changed
        }
        ExprKind::Repeat { body, max, .. } => {
            if *max == Some(1) {
                propagate_follow_k_expr(hir, *body, after, k, first_k, follow_k)
            } else {
                let body_set = eval_expr_first_k(hir, *body, k, first_k);
                let star = repeat_first_k(&body_set, 0, None, k);
                let inner_after = concat_k(&star, after, k);
                propagate_follow_k_expr(hir, *body, &inner_after, k, first_k, follow_k)
            }
        }
        ExprKind::Seq(items) => {
            let mut changed = false;
            let mut cur_after = after.clone();
            for &item in items.iter().rev() {
                if propagate_follow_k_expr(hir, item, &cur_after, k, first_k, follow_k) {
                    changed = true;
                }
                let item_set = eval_expr_first_k(hir, item, k, first_k);
                cur_after = concat_k(&item_set, &cur_after, k);
            }
            changed
        }
    }
}

fn insert_all_changed(dst: &mut FirstKSet, src: &FirstKSet) -> bool {
    let mut changed = false;
    for item in src {
        if dst.insert(item.clone()) {
            changed = true;
        }
    }
    changed
}

fn tuples_conflict(a: &[LookaheadSym], b: &[LookaheadSym]) -> bool {
    a.starts_with(b) || b.starts_with(a)
}

fn find_pair_conflict(a: &FirstKSet, b: &FirstKSet) -> Option<Vec<LookaheadSym>> {
    for u in a {
        for v in b {
            if tuples_conflict(u, v) {
                return Some(if u.len() >= v.len() {
                    u.clone()
                } else {
                    v.clone()
                });
            }
        }
    }
    None
}

fn find_first_conflict(sets: &[FirstKSet]) -> Option<(usize, usize, Vec<LookaheadSym>)> {
    for i in 0..sets.len() {
        for j in (i + 1)..sets.len() {
            if let Some(witness) = find_pair_conflict(&sets[i], &sets[j]) {
                return Some((i, j, witness));
            }
        }
    }
    None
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
