use super::decisions::{Conflict, DecisionBuilder, detect_conflicts};
use super::diagnostics::DiagnosticCollector;
use super::first_follow::FirstFollow;
use super::left_recursion::LeftRecursionDetector;
use crate::canonical::finalize::finalize;
use crate::canonical::ir::{
    Decision, Expr, GrammarClass, IrDocument, LeftRecursionStatus, RuleAnalysis,
};
use std::collections::{BTreeMap, BTreeSet};

/// Grammar analyzer: computes FIRST/FOLLOW, decisions, and diagnostics.
pub struct Analyzer;

impl Analyzer {
    pub fn new() -> Self {
        Self
    }

    pub fn analyze(&self, mut ir: IrDocument) -> IrDocument {
        let mut first_follow = FirstFollow::new();
        first_follow.compute(&ir.syntax.rules);

        // Detect left recursion.
        let mut lr_detector = LeftRecursionDetector::new();
        let cycles = lr_detector.detect(&ir.syntax.rules);

        // Build decisions, bumping k automatically if configured.
        let (mut effective_k, mut all_decisions, mut conflicts) = if !cycles.is_empty() {
            (0, Vec::new(), Vec::new())
        } else {
            build_decisions_with_k_bumping(&mut first_follow, &ir)
        };

        // Pass A5 — Trivial Rule Inlining.
        if cycles.is_empty() {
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

        // Build diagnostics.
        let mut diagnostics = DiagnosticCollector::new();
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
        ir.analysis.decisions = all_decisions;
        ir.analysis.diagnostics = diagnostics.into_diagnostics();

        ir
    }
}

impl Default for Analyzer {
    fn default() -> Self {
        Self::new()
    }
}

const MAX_INLINE_CALLERS: usize = 5;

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
    fn auto_k_bumps_to_ll2() {
        let source = r#"
            %grammar Two
            %start s
            %skip WHITESPACE

            s = "a" "a" "b"
              | "a" "b" "c"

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
