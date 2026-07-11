use super::ast_schema::finalize_ast_schema;
use super::decisions::{Conflict, DecisionBuilder, detect_conflicts};
use super::diagnostics::DiagnosticCollector;
use super::first_follow::FirstFollow;
use super::left_recursion::LeftRecursionDetector;
use crate::canonical::expr_eq::expr_structural_eq;
use crate::canonical::finalize::finalize;
use crate::canonical::ir::{
    Decision, Expr, GrammarClass, IrDocument, LeftRecursionStatus, ParserFamily, RuleAnalysis,
    RuleDef,
};
use crate::lr;
use crate::util::uid::{self, generate_uid};
use std::collections::{BTreeMap, BTreeSet};

/// Grammar analyzer: computes FIRST/FOLLOW, decisions, and diagnostics.
pub struct Analyzer;

impl Analyzer {
    pub fn new() -> Self {
        Self
    }

    pub fn analyze(&self, ir: IrDocument) -> IrDocument {
        self.analyze_internal(ir, true)
    }

    /// Analyze without running optimization passes (A1..A5).
    pub fn analyze_without_passes(&self, ir: IrDocument) -> IrDocument {
        self.analyze_internal(ir, false)
    }

    fn analyze_internal(&self, mut ir: IrDocument, run_passes: bool) -> IrDocument {
        let ast_diagnostics = finalize_ast_schema(&mut ir);
        // LALR(1) grammars take a separate path: LR table construction instead
        // of LL(k) FIRST/FOLLOW/decision analysis. Left recursion is fine
        // under LALR (it's the natural form), so the left-recursion detector
        // is skipped entirely. See `.plans/10-lalr-parser-backend.md`.
        if ir.grammar.parser_type.family == ParserFamily::Lalr {
            return self.analyze_lalr(ir, ast_diagnostics);
        }

        let mut first_follow = FirstFollow::new();
        first_follow.compute(&ir.syntax.rules);

        // Detect left recursion.
        // Pratt-marked rules are excluded: they handle left-associative
        // recursion natively via precedence climbing, so any left-recursive
        // cycle through them is a false positive.
        let mut lr_detector = LeftRecursionDetector::new();
        let cycles = lr_detector.detect_with_skip(&ir.syntax.rules, &ir.ast.pratt_rules);

        // Build decisions, bumping k automatically if configured.
        let (mut effective_k, mut all_decisions, mut conflicts) = if !cycles.is_empty() {
            (0, Vec::new(), Vec::new())
        } else {
            build_decisions_with_k_bumping(&mut first_follow, &ir)
        };

        // Pass A1 — Dead Arm Pruning.
        let mut pruned_dead_arms = Vec::new();
        if run_passes && cycles.is_empty() {
            let prune_result =
                prune_dead_alternative_arms(&mut ir, &first_follow, &mut all_decisions);
            pruned_dead_arms = prune_result.pruned_arms;

            if prune_result.changed {
                // Recompute dependencies/fingerprints and rerun analysis globally
                // after tree rewrites.
                finalize(&mut ir);
                first_follow = FirstFollow::new();
                first_follow.compute(&ir.syntax.rules);

                let (new_effective_k, new_decisions, new_conflicts) =
                    build_decisions_with_k_bumping(&mut first_follow, &ir);
                effective_k = new_effective_k;
                all_decisions = new_decisions;
                conflicts = new_conflicts;
            }
        }

        // Pass A2 — Common Prefix Factoring.
        if run_passes && cycles.is_empty() {
            let mut id_allocator = AnalyzerExprIdAllocator::default();
            let changed = factor_common_terminal_prefixes(&mut ir, &mut id_allocator);
            if changed {
                // Tree rewrites invalidate dependencies/fingerprints and all
                // analysis products; recompute globally.
                finalize(&mut ir);
                first_follow = FirstFollow::new();
                first_follow.compute(&ir.syntax.rules);

                let (new_effective_k, new_decisions, new_conflicts) =
                    build_decisions_with_k_bumping(&mut first_follow, &ir);
                effective_k = new_effective_k;
                all_decisions = new_decisions;
                conflicts = new_conflicts;
            }
        }

        // Pass A4 — Tail-Call to Loop Conversion.
        if run_passes && cycles.is_empty() {
            let mut id_allocator = AnalyzerExprIdAllocator::default();
            let changed = convert_tail_calls_to_repeat_loops(&mut ir, &mut id_allocator);
            if changed {
                // Tree rewrites invalidate dependencies/fingerprints and analysis.
                finalize(&mut ir);
                first_follow = FirstFollow::new();
                first_follow.compute(&ir.syntax.rules);

                let (new_effective_k, new_decisions, new_conflicts) =
                    build_decisions_with_k_bumping(&mut first_follow, &ir);
                effective_k = new_effective_k;
                all_decisions = new_decisions;
                conflicts = new_conflicts;
            }
        }

        // Pass A5 — Trivial Rule Inlining.
        if run_passes && cycles.is_empty() {
            let mut id_allocator = AnalyzerExprIdAllocator::default();
            let changed = inline_trivial_rules(&mut ir, &mut id_allocator, MAX_INLINE_CALLERS);
            if changed {
                // Rule/call-site rewrites invalidate dependencies/fingerprints and analysis.
                finalize(&mut ir);
                first_follow = FirstFollow::new();
                first_follow.compute(&ir.syntax.rules);

                let (new_effective_k, new_decisions, new_conflicts) =
                    build_decisions_with_k_bumping(&mut first_follow, &ir);
                effective_k = new_effective_k;
                all_decisions = new_decisions;
                conflicts = new_conflicts;
            }
        }

        // Pass A3 — Single-Token Switch Annotation.
        if run_passes {
            annotate_single_token_switches(&mut all_decisions, effective_k);
        }

        // Build diagnostics.
        let mut diagnostics = DiagnosticCollector::new();
        for diagnostic in ast_diagnostics {
            diagnostics.push_existing(diagnostic);
        }
        for cycle in &cycles {
            diagnostics.add_left_recursion(&ir.grammar.name, cycle);
        }
        for conflict in &conflicts {
            diagnostics.add_ll_conflict(
                &ir.grammar.name,
                &conflict.decision_id,
                conflict.lookahead_k,
                conflict.conflicting_arm_exprs.clone(),
                conflict.witnesses.clone(),
            );
        }
        for pruned in &pruned_dead_arms {
            diagnostics.add_dead_arm(&ir.grammar.name, &pruned.decision_id, &pruned.arm_expr_id);
        }

        // Unreachable rules.
        let reachable = compute_reachable_rules(&ir);
        for rule in &ir.syntax.rules {
            if !reachable.contains(&rule.id) {
                diagnostics.add_unreachable_rule(&ir.grammar.name, &rule.id);
            }
        }

        // Unused terminals.
        let used_terminals = compute_used_terminals(&ir);
        for terminal in &ir.lexicon.terminals {
            if !terminal.skip && !terminal.anonymous && !used_terminals.contains(&terminal.id) {
                diagnostics.add_unused_terminal(&ir.grammar.name, &terminal.id);
            }
        }

        // Populate rule analysis.
        let mut rule_analysis = BTreeMap::new();
        for rule in &ir.syntax.rules {
            let facts = first_follow.rule_facts(&rule.id);
            rule_analysis.insert(
                rule.id.clone(),
                RuleAnalysis {
                    nullable: facts.nullable,
                    first: facts.first.iter().map(|t| vec![t.clone()]).collect(),
                    follow: facts.follow.iter().map(|t| vec![t.clone()]).collect(),
                },
            );
        }

        // Determine grammar class.
        let has_errors = !cycles.is_empty() || !conflicts.is_empty();
        let effective_k = if has_errors { 0 } else { effective_k };

        ir.analysis.grammar_class = GrammarClass {
            family: "LL".to_string(),
            effective_k,
            left_recursion: LeftRecursionStatus {
                status: if cycles.is_empty() {
                    "none".to_string()
                } else {
                    "detected".to_string()
                },
            },
        };
        ir.analysis.rules = rule_analysis;

        // Assign persistent UIDs to decisions.
        for decision in &mut all_decisions {
            let seed = format!("{}:{}:{}", decision.owner, decision.kind, decision.expr);
            decision.uid = Some(generate_uid(uid::UID_PREFIX_DECISION, &seed));
        }
        ir.analysis.decisions = all_decisions;

        // Assign persistent UIDs to diagnostics.
        let mut diagnostics = diagnostics.into_diagnostics();
        for diag in &mut diagnostics {
            let seed = format!(
                "{}:{}:{}",
                diag.kind,
                diag.decision.as_deref().unwrap_or(""),
                diag.message
            );
            diag.uid = Some(generate_uid(uid::UID_PREFIX_DIAG, &seed));
        }
        ir.analysis.diagnostics = diagnostics;

        ir
    }

    /// LALR(1) analysis path: build LR(1) item sets, merge to LALR(1),
    /// construct action/goto tables, and report unresolved conflicts.
    ///
    /// Unlike the LL(k) path, this skips FIRST/FOLLOW/decision analysis and
    /// left-recursion detection (left recursion is the natural form under
    /// LALR). Rule-level reachability and unused-terminal checks still apply.
    fn analyze_lalr(
        &self,
        mut ir: IrDocument,
        ast_diagnostics: Vec<crate::canonical::ir::Diagnostic>,
    ) -> IrDocument {
        let grammar_name = ir.grammar.name.clone();

        // Build LALR(1) tables. Returns None only if the grammar has no start
        // rule, in which case we fall through with a diagnostic.
        let result = lr::build(&ir);
        let mut diagnostics = DiagnosticCollector::new();
        for diagnostic in ast_diagnostics {
            diagnostics.push_existing(diagnostic);
        }

        match result {
            Some(lr::BuildResult { table, conflicts }) => {
                // Conflicts from the LR builder are unresolved (Stage 5 will
                // add %op-based precedence resolution). Report them as errors.
                for conflict in &conflicts {
                    // Re-push through the collector for UID assignment + any
                    // future accounting; we keep the conflict's structured
                    // fields intact.
                    diagnostics.push_existing(conflict.clone());
                }
                ir.lr = Some(table);
            }
            None => {
                // No start rule — the canonicalizer should have caught this,
                // but guard defensively.
                diagnostics.push_existing(crate::canonical::ir::Diagnostic {
                    id: format!("diag:{grammar_name}.lr_missing_start.1"),
                    uid: None,
                    kind: "lr_missing_start".to_string(),
                    severity: "error".to_string(),
                    decision: None,
                    lookahead_k: None,
                    conflicting_arms: Vec::new(),
                    witness: Vec::new(),
                    message: "LALR grammar has no %start rule; cannot build tables".to_string(),
                    suggestions: Vec::new(),
                    span: None,
                });
            }
        }

        // Unreachable rules (reuse the LL helper; it's family-agnostic).
        let reachable = compute_reachable_rules(&ir);
        for rule in &ir.syntax.rules {
            if !reachable.contains(&rule.id) {
                diagnostics.add_unreachable_rule(&grammar_name, &rule.id);
            }
        }

        // Unused terminals (also family-agnostic).
        let used_terminals = compute_used_terminals(&ir);
        for terminal in &ir.lexicon.terminals {
            if !terminal.skip && !terminal.anonymous && !used_terminals.contains(&terminal.id) {
                diagnostics.add_unused_terminal(&grammar_name, &terminal.id);
            }
        }

        // Grammar class: LALR is 1-token lookahead, no left-recursion error.
        let has_errors = !diagnostics.is_empty();
        ir.analysis.grammar_class = GrammarClass {
            family: "LALR".to_string(),
            effective_k: if has_errors { 0 } else { 1 },
            left_recursion: LeftRecursionStatus {
                status: "none".to_string(),
            },
        };
        // Rule-level analysis (FIRST/FOLLOW) is left empty for LALR grammars;
        // the LR tables are the source of truth. We populate nullable/first
        // trivially so downstream consumers that peek at these fields don't
        // see an empty map (the LR builder has its own nullable computation
        // internally; exposing it here is a future extension).
        ir.analysis.rules = BTreeMap::new();
        ir.analysis.decisions = Vec::new();

        // Assign persistent UIDs to diagnostics.
        let mut diagnostics = diagnostics.into_diagnostics();
        for diag in &mut diagnostics {
            let seed = format!(
                "{}:{}:{}",
                diag.kind,
                diag.decision.as_deref().unwrap_or(""),
                diag.message
            );
            diag.uid = Some(generate_uid(uid::UID_PREFIX_DIAG, &seed));
        }
        ir.analysis.diagnostics = diagnostics;

        ir
    }
}

impl Default for Analyzer {
    fn default() -> Self {
        Self::new()
    }
}

const MAX_INLINE_CALLERS: usize = 5;

#[derive(Debug, Clone)]
struct PrunedDeadArm {
    decision_id: String,
    arm_expr_id: String,
}

#[derive(Debug, Default)]
struct DeadArmPruneResult {
    changed: bool,
    pruned_arms: Vec<PrunedDeadArm>,
}

fn prune_dead_alternative_arms(
    ir: &mut IrDocument,
    first_follow: &FirstFollow,
    decisions: &mut Vec<Decision>,
) -> DeadArmPruneResult {
    let mut result = DeadArmPruneResult::default();
    let mut decisions_to_drop = Vec::new();

    for (decision_idx, decision) in decisions.iter_mut().enumerate() {
        if decision.kind != "alternative" {
            continue;
        }

        let mut dead_arm_ids = BTreeSet::new();
        for arm in &decision.arms {
            if !arm.lookahead.is_empty() {
                continue;
            }

            let Some(arm_expr) = find_expr_in_rules(&ir.syntax.rules, &arm.expr) else {
                continue;
            };

            if !first_follow.expr_facts(arm_expr).nullable {
                dead_arm_ids.insert(arm.expr.clone());
                result.pruned_arms.push(PrunedDeadArm {
                    decision_id: decision.id.clone(),
                    arm_expr_id: arm.expr.clone(),
                });
            }
        }

        if dead_arm_ids.is_empty() {
            continue;
        }

        result.changed = true;
        decision
            .arms
            .retain(|arm| !dead_arm_ids.contains(&arm.expr));

        if let Some(alternative) = find_expr_mut_in_rules(&mut ir.syntax.rules, &decision.expr)
            && alternative.kind == "alternative"
        {
            alternative
                .arms
                .retain(|arm| !dead_arm_ids.contains(&arm.id));
            if alternative.arms.len() == 1 {
                let mut only_arm = alternative
                    .arms
                    .pop()
                    .expect("singleton alternative must contain one arm");
                std::mem::swap(alternative, &mut only_arm);
                decisions_to_drop.push(decision_idx);
            }
        }
    }

    for idx in decisions_to_drop.into_iter().rev() {
        decisions.remove(idx);
    }

    result
}

fn find_expr_in_rules<'a>(rules: &'a [RuleDef], expr_id: &str) -> Option<&'a Expr> {
    for rule in rules {
        if let Some(found) = find_expr_by_id(&rule.expr, expr_id) {
            return Some(found);
        }
    }
    None
}

fn find_expr_by_id<'a>(expr: &'a Expr, expr_id: &str) -> Option<&'a Expr> {
    if expr.id == expr_id {
        return Some(expr);
    }

    for item in &expr.items {
        if let Some(found) = find_expr_by_id(item, expr_id) {
            return Some(found);
        }
    }

    for arm in &expr.arms {
        if let Some(found) = find_expr_by_id(arm, expr_id) {
            return Some(found);
        }
    }

    if let Some(body) = &expr.body
        && let Some(found) = find_expr_by_id(body, expr_id)
    {
        return Some(found);
    }

    None
}

fn find_expr_mut_in_rules<'a>(rules: &'a mut [RuleDef], expr_id: &str) -> Option<&'a mut Expr> {
    for rule in rules {
        if let Some(found) = find_expr_mut_by_id(&mut rule.expr, expr_id) {
            return Some(found);
        }
    }
    None
}

fn find_expr_mut_by_id<'a>(expr: &'a mut Expr, expr_id: &str) -> Option<&'a mut Expr> {
    if expr.id == expr_id {
        return Some(expr);
    }

    for item in &mut expr.items {
        if let Some(found) = find_expr_mut_by_id(item, expr_id) {
            return Some(found);
        }
    }

    for arm in &mut expr.arms {
        if let Some(found) = find_expr_mut_by_id(arm, expr_id) {
            return Some(found);
        }
    }

    if let Some(body) = expr.body.as_mut()
        && let Some(found) = find_expr_mut_by_id(body, expr_id)
    {
        return Some(found);
    }

    None
}

#[derive(Debug, Default)]
struct AnalyzerExprIdAllocator {
    counter: usize,
}

impl AnalyzerExprIdAllocator {
    fn next_id(&mut self, base: &str, suffix: &str) -> String {
        self.counter += 1;
        format!("{base}.{suffix}{}", self.counter)
    }
}

fn factor_common_terminal_prefixes(
    ir: &mut IrDocument,
    id_allocator: &mut AnalyzerExprIdAllocator,
) -> bool {
    let mut changed = false;
    for rule in &mut ir.syntax.rules {
        changed |= factor_expr_common_terminal_prefixes(&mut rule.expr, id_allocator);
    }
    changed
}

fn factor_expr_common_terminal_prefixes(
    expr: &mut Expr,
    id_allocator: &mut AnalyzerExprIdAllocator,
) -> bool {
    let mut changed = false;

    for item in &mut expr.items {
        changed |= factor_expr_common_terminal_prefixes(item, id_allocator);
    }
    for arm in &mut expr.arms {
        changed |= factor_expr_common_terminal_prefixes(arm, id_allocator);
    }
    if let Some(body) = expr.body.as_mut() {
        changed |= factor_expr_common_terminal_prefixes(body, id_allocator);
    }

    if expr.kind != "alternative" || expr.arms.len() < 2 {
        return changed;
    }

    let sequences_per_arm: Vec<Vec<Expr>> = expr.arms.iter().map(normalize_arm_items).collect();
    let prefix_len = longest_common_terminal_prefix(&sequences_per_arm);
    if prefix_len == 0 {
        return changed;
    }

    let mut suffix_arms = Vec::new();
    for mut items in sequences_per_arm {
        let suffix_items = items.split_off(prefix_len);
        let suffix_expr = if suffix_items.is_empty() {
            Expr::empty(id_allocator.next_id(&expr.id, "a2.empty"))
        } else if suffix_items.len() == 1 {
            suffix_items.into_iter().next().expect("single suffix item")
        } else {
            Expr::sequence(id_allocator.next_id(&expr.id, "a2.suffix"), suffix_items)
        };
        suffix_arms.push(suffix_expr);
    }

    let prefix_items: Vec<Expr> = normalize_arm_items(&expr.arms[0])
        .into_iter()
        .take(prefix_len)
        .collect();

    let nested_alt = Expr::alternative(id_allocator.next_id(&expr.id, "a2.alt"), suffix_arms);
    let replacement = Expr::sequence(
        id_allocator.next_id(&expr.id, "a2.seq"),
        prefix_items
            .into_iter()
            .chain(std::iter::once(nested_alt))
            .collect(),
    );

    *expr = replacement;
    true
}

fn normalize_arm_items(arm: &Expr) -> Vec<Expr> {
    if arm.kind == "sequence" {
        arm.items.clone()
    } else {
        vec![arm.clone()]
    }
}

fn longest_common_terminal_prefix(arms: &[Vec<Expr>]) -> usize {
    let Some(first_arm) = arms.first() else {
        return 0;
    };

    let mut prefix_len = 0;
    while let Some(candidate) = first_arm.get(prefix_len) {
        if candidate.kind != "terminal" {
            break;
        }

        let all_match = arms.iter().all(|arm| {
            arm.get(prefix_len)
                .map(|expr| expr.kind == "terminal" && expr_structural_eq(candidate, expr))
                .unwrap_or(false)
        });

        if !all_match {
            break;
        }

        prefix_len += 1;
    }

    prefix_len
}

fn convert_tail_calls_to_repeat_loops(
    ir: &mut IrDocument,
    id_allocator: &mut AnalyzerExprIdAllocator,
) -> bool {
    let mut changed = false;

    for rule in &mut ir.syntax.rules {
        changed |= rewrite_rule_tail_call_to_loop(rule.id.as_str(), &mut rule.expr, id_allocator);
    }

    changed
}

fn rewrite_rule_tail_call_to_loop(
    rule_id: &str,
    expr: &mut Expr,
    id_allocator: &mut AnalyzerExprIdAllocator,
) -> bool {
    if expr.kind != "alternative" || expr.arms.len() != 2 {
        return false;
    }

    let (recursive_idx, base_idx) = if is_tail_recursive_arm(&expr.arms[0], rule_id) {
        (0usize, 1usize)
    } else if is_tail_recursive_arm(&expr.arms[1], rule_id) {
        (1usize, 0usize)
    } else {
        return false;
    };

    let recursive_arm = &expr.arms[recursive_idx];
    let base_arm = &expr.arms[base_idx];

    if references_rule(base_arm, rule_id) {
        return false;
    }

    let prefix_items = &recursive_arm.items[..recursive_arm.items.len() - 1];
    if prefix_items.is_empty() {
        return false;
    }

    if prefix_items
        .iter()
        .any(|item| references_rule(item, rule_id))
    {
        return false;
    }

    let repeat_body = if prefix_items.len() == 1 {
        prefix_items[0].clone()
    } else {
        Expr::sequence(
            id_allocator.next_id(&expr.id, "a4.prefix"),
            prefix_items.to_vec(),
        )
    };

    let repeat_expr = Expr::repeat(
        id_allocator.next_id(&expr.id, "a4.repeat"),
        0,
        None,
        repeat_body,
    );

    let new_expr = Expr::sequence(
        id_allocator.next_id(&expr.id, "a4.seq"),
        vec![base_arm.clone(), repeat_expr],
    );

    *expr = new_expr;
    true
}

fn is_tail_recursive_arm(arm: &Expr, rule_id: &str) -> bool {
    if arm.kind != "sequence" || arm.items.is_empty() {
        return false;
    }

    let Some(last) = arm.items.last() else {
        return false;
    };

    last.kind == "rule" && last.ref_id.as_deref() == Some(rule_id)
}

fn references_rule(expr: &Expr, rule_id: &str) -> bool {
    if expr.kind == "rule" && expr.ref_id.as_deref() == Some(rule_id) {
        return true;
    }

    expr.items.iter().any(|item| references_rule(item, rule_id))
        || expr.arms.iter().any(|arm| references_rule(arm, rule_id))
        || expr
            .body
            .as_ref()
            .map(|body| references_rule(body, rule_id))
            .unwrap_or(false)
}

fn inline_trivial_rules(
    ir: &mut IrDocument,
    id_allocator: &mut AnalyzerExprIdAllocator,
    max_inline_callers: usize,
) -> bool {
    let start_rule = ir.grammar.start_rule.as_deref();

    let mut call_counts: BTreeMap<String, usize> = BTreeMap::new();
    for rule in &ir.syntax.rules {
        collect_rule_ref_counts(&rule.expr, &mut call_counts);
    }

    let trivial_rules: BTreeMap<String, String> = ir
        .syntax
        .rules
        .iter()
        .filter_map(|rule| {
            let terminal_id = rule.expr.ref_id.as_ref()?;
            if rule.expr.kind != "terminal" {
                return None;
            }
            if Some(rule.id.as_str()) == start_rule {
                return None;
            }
            if call_counts.get(&rule.id).copied().unwrap_or(0) > max_inline_callers {
                return None;
            }
            Some((rule.id.clone(), terminal_id.clone()))
        })
        .collect();

    if trivial_rules.is_empty() {
        return false;
    }

    let mut changed = false;

    for rule in &mut ir.syntax.rules {
        changed |= inline_rule_refs_in_expr(&mut rule.expr, &trivial_rules, id_allocator);
    }

    if changed {
        ir.syntax
            .rules
            .retain(|rule| !trivial_rules.contains_key(&rule.id));
        for rule_id in trivial_rules.keys() {
            ir.symbols.remove(rule_id);
        }
    }

    changed
}

fn collect_rule_ref_counts(expr: &Expr, counts: &mut BTreeMap<String, usize>) {
    if expr.kind == "rule"
        && let Some(rule_id) = &expr.ref_id
    {
        *counts.entry(rule_id.clone()).or_insert(0) += 1;
    }

    for item in &expr.items {
        collect_rule_ref_counts(item, counts);
    }
    for arm in &expr.arms {
        collect_rule_ref_counts(arm, counts);
    }
    if let Some(body) = &expr.body {
        collect_rule_ref_counts(body, counts);
    }
}

fn inline_rule_refs_in_expr(
    expr: &mut Expr,
    trivial_rules: &BTreeMap<String, String>,
    id_allocator: &mut AnalyzerExprIdAllocator,
) -> bool {
    let mut changed = false;

    if expr.kind == "rule"
        && let Some(rule_id) = &expr.ref_id
        && let Some(terminal_id) = trivial_rules.get(rule_id)
    {
        let new_expr = Expr::terminal(id_allocator.next_id(&expr.id, "a5.inlined"), terminal_id);
        *expr = new_expr;
        return true;
    }

    for item in &mut expr.items {
        changed |= inline_rule_refs_in_expr(item, trivial_rules, id_allocator);
    }
    for arm in &mut expr.arms {
        changed |= inline_rule_refs_in_expr(arm, trivial_rules, id_allocator);
    }
    if let Some(body) = expr.body.as_mut() {
        changed |= inline_rule_refs_in_expr(body, trivial_rules, id_allocator);
    }

    changed
}

fn annotate_single_token_switches(decisions: &mut [Decision], effective_k: u32) {
    if effective_k != 1 {
        return;
    }

    for decision in decisions {
        if decision.kind != "alternative" || decision.lookahead_k != 1 {
            continue;
        }

        let all_single_token = decision
            .arms
            .iter()
            .all(|arm| !arm.lookahead.is_empty() && arm.lookahead.iter().all(|seq| seq.len() == 1));

        if all_single_token {
            decision.kind = "switch".to_string();
        }
    }
}

/// Build decisions for the grammar, automatically increasing lookahead length
/// `k` when `ParserType.auto_k` is enabled.
///
/// Returns `(effective_k, decisions, unresolved_conflicts)`.
fn build_decisions_with_k_bumping(
    first_follow: &mut FirstFollow,
    ir: &IrDocument,
) -> (u32, Vec<Decision>, Vec<Conflict>) {
    let parser_type = &ir.grammar.parser_type;
    let max_k = parser_type.max_k as usize;

    if let Some(requested_k) = parser_type.requested_k {
        let k = requested_k as usize;
        let decisions = build_decisions(first_follow, &ir.syntax.rules, k);
        let mut decisions_for_conflict = decisions.clone();
        let conflicts = detect_conflicts(&mut decisions_for_conflict);
        let effective_k = if conflicts.is_empty() { requested_k } else { 0 };
        return (effective_k, decisions, conflicts);
    }

    if !parser_type.auto_k {
        let decisions = build_decisions(first_follow, &ir.syntax.rules, 1);
        let mut decisions_for_conflict = decisions.clone();
        let conflicts = detect_conflicts(&mut decisions_for_conflict);
        let effective_k = if conflicts.is_empty() { 1 } else { 0 };
        return (effective_k, decisions, conflicts);
    }

    let mut k = 1usize;

    let (decisions, conflicts) = loop {
        let decisions = build_decisions(first_follow, &ir.syntax.rules, k);
        let mut decisions_for_conflict = decisions.clone();
        let conflicts = detect_conflicts(&mut decisions_for_conflict);

        if conflicts.is_empty() || k >= max_k {
            break (decisions, conflicts);
        }
        k += 1;
    };

    let effective_k = if conflicts.is_empty() { k as u32 } else { 0 };
    (effective_k, decisions, conflicts)
}

fn build_decisions(
    first_follow: &mut FirstFollow,
    rules: &[crate::canonical::ir::RuleDef],
    k: usize,
) -> Vec<Decision> {
    let mut all_decisions = Vec::new();
    let mut decision_builder = DecisionBuilder::new(first_follow, k);
    for rule in rules {
        let mut rule_decisions = decision_builder.build_for_rule(rule);
        all_decisions.append(&mut rule_decisions);
    }
    all_decisions
}

fn compute_reachable_rules(ir: &IrDocument) -> BTreeSet<String> {
    let mut reachable = BTreeSet::new();
    let mut worklist: Vec<String> = Vec::new();

    if let Some(start) = &ir.grammar.start_rule {
        worklist.push(start.clone());
        reachable.insert(start.clone());
    } else {
        // Library grammar: all rules are considered reachable for analysis.
        for rule in &ir.syntax.rules {
            reachable.insert(rule.id.clone());
        }
        return reachable;
    }

    while let Some(rule_id) = worklist.pop() {
        if let Some(deps) = ir.dependencies.get(&rule_id) {
            for dep in deps {
                if dep.starts_with("rule:") && reachable.insert(dep.clone()) {
                    worklist.push(dep.clone());
                }
            }
        }
    }

    reachable
}

fn compute_used_terminals(ir: &IrDocument) -> BTreeSet<String> {
    let mut used = BTreeSet::new();
    for rule in &ir.syntax.rules {
        collect_used_terminals(&rule.expr, &mut used);
    }
    used
}

fn collect_used_terminals(expr: &crate::canonical::ir::Expr, used: &mut BTreeSet<String>) {
    match expr.kind.as_str() {
        "terminal" => {
            if let Some(ref_id) = &expr.ref_id {
                used.insert(ref_id.clone());
            }
        }
        "sequence" => {
            for item in &expr.items {
                collect_used_terminals(item, used);
            }
        }
        "alternative" => {
            for arm in &expr.arms {
                collect_used_terminals(arm, used);
            }
        }
        "repeat" => {
            if let Some(body) = &expr.body {
                collect_used_terminals(body, used);
            }
        }
        "annotation" => {
            if let Some(body) = &expr.body {
                collect_used_terminals(body, used);
            }
        }
        _ => {}
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::canonical::canonicalizer::Canonicalizer;
    use crate::parser::parser::Parser;

    fn analyze(source: &str) -> IrDocument {
        let surface = Parser::new().parse(source).unwrap();
        let ir = Canonicalizer::new("test.ehwaz", source)
            .canonicalize(surface)
            .unwrap();
        Analyzer::new().analyze(ir)
    }

    #[test]
    fn pass_a1_prunes_dead_arm_and_unwraps_singleton_alternative() {
        let mut ir = IrDocument::new("Test");
        ir.grammar.start_rule = Some("rule:Test.s".to_string());

        ir.syntax.rules.push(RuleDef {
            id: "rule:Test.s".to_string(),
            uid: None,
            name: "s".to_string(),
            expr: Expr::alternative(
                "expr:Test.s.root",
                vec![
                    Expr::terminal("expr:Test.s.alt0", "term:Test.a"),
                    Expr {
                        id: "expr:Test.s.alt1".to_string(),
                        kind: "bogus".to_string(),
                        ..Default::default()
                    },
                ],
            ),
            annotations: Vec::new(),
            fingerprint: String::new(),
            expect_message: None,
        });

        let analyzed = Analyzer::new().analyze(ir);

        let root_expr = &analyzed.syntax.rules[0].expr;
        assert_eq!(root_expr.kind, "terminal");
        assert_eq!(root_expr.ref_id.as_deref(), Some("term:Test.a"));

        assert!(
            analyzed.analysis.decisions.is_empty(),
            "singleton alternative should be unwrapped and decision removed"
        );

        assert!(
            analyzed
                .analysis
                .diagnostics
                .iter()
                .any(|d| d.kind == "dead_arm" && d.severity == "warning"),
            "A1 should emit warning diagnostics for pruned dead arms"
        );
    }

    #[test]
    fn pass_a2_factors_common_terminal_prefix_and_reduces_k() {
        let source = r#"
            %grammar Factored
            %start s
            %skip WHITESPACE

            s = "a" "b"
              | "a" "c"

            WHITESPACE = /[ \t\n]+/
        "#;

        let ir = analyze(source);

        assert_eq!(ir.analysis.grammar_class.effective_k, 1);

        let rule = ir
            .syntax
            .rules
            .iter()
            .find(|r| r.name == "s")
            .expect("rule s missing");

        assert_eq!(rule.expr.kind, "sequence");
        assert_eq!(rule.expr.items.len(), 2);
        assert_eq!(rule.expr.items[0].kind, "terminal");
        assert_eq!(rule.expr.items[1].kind, "alternative");
        assert_eq!(rule.expr.items[1].arms.len(), 2);
    }

    #[test]
    fn pass_a4_converts_tail_recursive_alternative_to_repeat() {
        let mut ir = IrDocument::new("Loop");
        ir.grammar.start_rule = Some("rule:Loop.tail".to_string());
        ir.syntax.rules.push(crate::canonical::ir::RuleDef {
            id: "rule:Loop.tail".to_string(),
            uid: None,
            name: "tail".to_string(),
            expr: Expr::alternative(
                "expr:Loop.tail.root",
                vec![
                    Expr::sequence(
                        "expr:Loop.tail.rec",
                        vec![
                            Expr::terminal("expr:Loop.tail.comma", "term:Loop.COMMA"),
                            Expr::rule("expr:Loop.tail.self", "rule:Loop.tail"),
                        ],
                    ),
                    Expr::empty("expr:Loop.tail.base"),
                ],
            ),
            annotations: Vec::new(),
            fingerprint: String::new(),
            expect_message: None,
        });

        let analyzed = Analyzer::new().analyze(ir);
        let tail = analyzed
            .syntax
            .rules
            .iter()
            .find(|r| r.name == "tail")
            .expect("tail rule missing");

        assert_eq!(tail.expr.kind, "sequence");
        assert_eq!(tail.expr.items.len(), 2);
        assert_eq!(tail.expr.items[0].kind, "empty");
        assert_eq!(tail.expr.items[1].kind, "repeat");
        assert_eq!(tail.expr.items[1].min, 0);
        assert_eq!(tail.expr.items[1].max, None);
    }

    #[test]
    fn pass_a5_inlines_trivial_rule_and_removes_definition() {
        let source = r#"
            %grammar Inline
            %start s
            %skip WHITESPACE

            s = semicolon
            semicolon = ";"

            WHITESPACE = /[ \t\n]+/
        "#;

        let ir = analyze(source);

        let start_rule = ir
            .syntax
            .rules
            .iter()
            .find(|r| r.name == "s")
            .expect("start rule missing");

        assert_eq!(start_rule.expr.kind, "terminal");
        assert!(
            start_rule
                .expr
                .ref_id
                .as_deref()
                .is_some_and(|id| id.starts_with("term:Inline."))
        );

        assert!(
            ir.syntax.rules.iter().all(|r| r.name != "semicolon"),
            "A5 should remove inlined trivial rule definitions"
        );
        assert!(
            !ir.symbols.contains_key("rule:Inline.semicolon"),
            "A5 should remove inlined trivial rule symbols"
        );
    }

    #[test]
    fn pass_a3_marks_single_token_alternative_as_switch() {
        let source = r#"
            %grammar Switchy
            %start s
            %skip WHITESPACE

            s = "a" | "b"

            WHITESPACE = /[ \t\n]+/
        "#;

        let ir = analyze(source);
        assert_eq!(ir.analysis.grammar_class.effective_k, 1);

        assert!(
            ir.analysis
                .decisions
                .iter()
                .any(|d| d.kind == "switch" && d.lookahead_k == 1),
            "A3 should classify eligible LL(1) alternative decisions as switch"
        );
    }

    #[test]
    fn auto_k_bumps_to_ll2() {
        let source = r#"
            %grammar Two
            %start s
            %skip WHITESPACE

            s = p "b"
              | q "c"

            p = "a"
            q = "a"

            WHITESPACE = /[ \t\n]+/
        "#;

        let ir = analyze(source);
        assert_eq!(ir.analysis.grammar_class.effective_k, 2);
        assert!(
            ir.analysis
                .diagnostics
                .iter()
                .all(|d| d.severity != "error")
        );
        assert!(
            ir.analysis.decisions.iter().all(|d| d.kind != "switch"),
            "A3 should not mark decisions as switch when effective_k != 1"
        );
    }

    #[test]
    fn unresolved_conflict_reports_error_at_max_k() {
        let source = r#"
            %grammar Ambig
            %start a
            %skip WHITESPACE

            a = "x" | "x"

            WHITESPACE = /[ \t\n]+/
        "#;

        let ir = analyze(source);
        assert_eq!(ir.analysis.grammar_class.effective_k, 0);
        assert!(
            ir.analysis
                .diagnostics
                .iter()
                .any(|d| d.severity == "error")
        );
    }
}
