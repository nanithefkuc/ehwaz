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

        // Pass A4 — Tail-Call to Loop Conversion.
        if cycles.is_empty() {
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
    fn pass_a4_converts_tail_recursive_alternative_to_repeat() {
        let mut ir = IrDocument::new("Loop");
        ir.grammar.start_rule = Some("rule:Loop.tail".to_string());
        ir.syntax.rules.push(crate::canonical::ir::RuleDef {
            id: "rule:Loop.tail".to_string(),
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
