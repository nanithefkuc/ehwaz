use super::decisions::{Conflict, DecisionBuilder, detect_conflicts};
use super::diagnostics::DiagnosticCollector;
use super::first_follow::FirstFollow;
use super::left_recursion::LeftRecursionDetector;
use crate::canonical::ir::{Decision, GrammarClass, IrDocument, LeftRecursionStatus, RuleAnalysis};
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
        let (effective_k, mut all_decisions, conflicts) = if !cycles.is_empty() {
            (0, Vec::new(), Vec::new())
        } else {
            build_decisions_with_k_bumping(&mut first_follow, &ir)
        };

        // Pass A3 — Single-Token Switch Annotation.
        annotate_single_token_switches(&mut all_decisions, effective_k);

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
