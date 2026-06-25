use crate::canonical::ir::{Expr, RuleDef};
use std::collections::{BTreeMap, BTreeSet};

/// Detects left-recursive cycles in a grammar.
#[derive(Debug, Default)]
pub struct LeftRecursionDetector {
    cycles: Vec<Vec<String>>,
}

impl LeftRecursionDetector {
    pub fn new() -> Self {
        Self::default()
    }

    /// Detect all left-recursive cycles among the given rules.
    ///
    /// Rules whose names appear in `skip` are excluded from the call graph;
    /// this is used to suppress false positives for `@pratt`-marked rules,
    /// which handle left recursion natively via precedence climbing.
    pub fn detect(&mut self, rules: &[RuleDef]) -> Vec<Vec<String>> {
        self.detect_with_skip(rules, &BTreeSet::new())
    }

    /// Detect left-recursive cycles, excluding rules whose names are in `skip`.
    pub fn detect_with_skip(
        &mut self,
        rules: &[RuleDef],
        skip: &BTreeSet<String>,
    ) -> Vec<Vec<String>> {
        let mut graph: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();

        for rule in rules {
            // Pratt rules handle left recursion natively; skip them.
            if skip.contains(&rule.name) {
                graph.insert(rule.id.clone(), BTreeSet::new());
                continue;
            }
            let mut starts = BTreeSet::new();
            collect_starts(&rule.expr, &mut starts, skip);
            graph.insert(rule.id.clone(), starts);
        }

        self.cycles = find_cycles(&graph, rules);
        self.cycles.clone()
    }

    pub fn has_left_recursion(&self) -> bool {
        !self.cycles.is_empty()
    }
}

/// Collect rule references that can appear at the beginning of `expr` without
/// consuming any terminals. References to rules whose names are in `skip`
/// are not followed (treated as if they consume a terminal).
fn collect_starts(expr: &Expr, starts: &mut BTreeSet<String>, skip: &BTreeSet<String>) {
    match expr.kind.as_str() {
        "rule" => {
            if let Some(ref_id) = &expr.ref_id {
                // Skip references to pratt rules; they don't contribute to
                // left-recursive cycles in the recursive-descent sense.
                if let Some(rule_name) = ref_id.rsplit('.').next() {
                    if skip.contains(rule_name) {
                        return;
                    }
                }
                starts.insert(ref_id.clone());
            }
        }
        "sequence" => {
            for item in &expr.items {
                collect_starts(item, starts, skip);
                if !is_nullable(item) {
                    break;
                }
            }
        }
        "alternative" => {
            for arm in &expr.arms {
                collect_starts(arm, starts, skip);
            }
        }
        "repeat" => {
            if let Some(body) = &expr.body {
                collect_starts(body, starts, skip);
            }
        }
        "annotation" => {
            if let Some(body) = &expr.body {
                collect_starts(body, starts, skip);
            }
        }
        _ => {}
    }
}

fn is_nullable(expr: &Expr) -> bool {
    match expr.kind.as_str() {
        "empty" => true,
        "terminal" => false,
        "rule" => false, // Approximation; proper nullability comes from FirstFollow.
        "sequence" => expr.items.iter().all(is_nullable),
        "alternative" => expr.arms.iter().any(is_nullable),
        "repeat" => expr.min == 0,
        "annotation" => expr
            .body
            .as_ref()
            .map(|body| is_nullable(body))
            .unwrap_or(false),
        _ => false,
    }
}

fn find_cycles(graph: &BTreeMap<String, BTreeSet<String>>, rules: &[RuleDef]) -> Vec<Vec<String>> {
    let mut cycles = Vec::new();
    let mut visited = BTreeSet::new();

    for rule in rules {
        let mut path = Vec::new();
        let mut on_path = BTreeSet::new();
        dfs(
            rule.id.clone(),
            graph,
            &mut visited,
            &mut path,
            &mut on_path,
            &mut cycles,
        );
    }

    cycles
}

fn dfs(
    node: String,
    graph: &BTreeMap<String, BTreeSet<String>>,
    visited: &mut BTreeSet<String>,
    path: &mut Vec<String>,
    on_path: &mut BTreeSet<String>,
    cycles: &mut Vec<Vec<String>>,
) {
    if on_path.contains(&node) {
        // Extract the cycle from the path.
        let cycle_start = path.iter().position(|n| n == &node).unwrap();
        let cycle: Vec<String> = path[cycle_start..].to_vec();
        cycles.push(cycle);
        return;
    }

    if visited.contains(&node) {
        return;
    }

    visited.insert(node.clone());
    path.push(node.clone());
    on_path.insert(node.clone());

    if let Some(neighbors) = graph.get(&node) {
        for neighbor in neighbors {
            dfs(neighbor.clone(), graph, visited, path, on_path, cycles);
        }
    }

    path.pop();
    on_path.remove(&node);
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::canonical::ir::{Expr, RuleDef};

    fn rule(id: &str, expr: Expr) -> RuleDef {
        RuleDef {
            id: id.to_string(),
            uid: None,
            name: id
                .rsplit_once('.')
                .map(|(_, n)| n.to_string())
                .unwrap_or(id.to_string()),
            expr,
            annotations: Vec::new(),
            fingerprint: String::new(),
            expect_message: None,
        }
    }

    fn terminal_ref(id: &str, ref_id: &str) -> Expr {
        Expr::terminal(format!("expr:{id}.t"), ref_id)
    }

    fn rule_ref(id: &str, ref_id: &str) -> Expr {
        Expr::rule(format!("expr:{id}.r"), ref_id)
    }

    #[test]
    fn detect_returns_empty_for_non_recursive_grammar() {
        let mut detector = LeftRecursionDetector::new();
        let rules = vec![
            rule(
                "rule:Test.expr",
                Expr::sequence(
                    "expr:Test.expr.root",
                    vec![
                        terminal_ref("rule:Test.expr", "term:Test.NUMBER"),
                        rule_ref("rule:Test.expr", "rule:Test.term"),
                    ],
                ),
            ),
            rule(
                "rule:Test.term",
                Expr::sequence(
                    "expr:Test.term.root",
                    vec![terminal_ref("rule:Test.term", "term:Test.NUMBER")],
                ),
            ),
        ];

        let cycles = detector.detect(&rules);
        assert!(cycles.is_empty());
        assert!(!detector.has_left_recursion());
    }

    #[test]
    fn detect_finds_direct_left_recursion() {
        let mut detector = LeftRecursionDetector::new();
        let rules = vec![rule(
            "rule:Test.expr",
            Expr::alternative(
                "expr:Test.expr.root",
                vec![
                    Expr::sequence(
                        "expr:Test.expr.rec",
                        vec![
                            rule_ref("rule:Test.expr", "rule:Test.expr"),
                            terminal_ref("rule:Test.expr", "term:Test.NUMBER"),
                        ],
                    ),
                    terminal_ref("rule:Test.expr", "term:Test.NUMBER"),
                ],
            ),
        )];

        let cycles = detector.detect(&rules);
        assert!(!cycles.is_empty());
        assert!(detector.has_left_recursion());
        assert!(cycles[0].contains(&"rule:Test.expr".to_string()));
    }

    #[test]
    fn detect_finds_indirect_left_recursion() {
        let mut detector = LeftRecursionDetector::new();
        let rules = vec![
            rule(
                "rule:Test.a",
                Expr::sequence(
                    "expr:Test.a.root",
                    vec![
                        rule_ref("rule:Test.a", "rule:Test.b"),
                        terminal_ref("rule:Test.a", "term:Test.X"),
                    ],
                ),
            ),
            rule(
                "rule:Test.b",
                Expr::sequence(
                    "expr:Test.b.root",
                    vec![
                        rule_ref("rule:Test.b", "rule:Test.a"),
                        terminal_ref("rule:Test.b", "term:Test.Y"),
                    ],
                ),
            ),
        ];

        let cycles = detector.detect(&rules);
        assert!(!cycles.is_empty());
        assert!(detector.has_left_recursion());
    }

    #[test]
    fn detect_handles_empty_rule_list() {
        let mut detector = LeftRecursionDetector::new();
        let cycles = detector.detect(&[]);
        assert!(cycles.is_empty());
        assert!(!detector.has_left_recursion());
    }

    #[test]
    fn detect_handles_terminal_only_rule() {
        let mut detector = LeftRecursionDetector::new();
        let rules = vec![rule(
            "rule:Test.x",
            terminal_ref("rule:Test.x", "term:Test.NUMBER"),
        )];

        let cycles = detector.detect(&rules);
        assert!(cycles.is_empty());
        assert!(!detector.has_left_recursion());
    }

    #[test]
    fn detect_finds_recursion_through_nullable_prefix() {
        let mut detector = LeftRecursionDetector::new();
        // expr = (term)? expr — the `term` is nullable so the detector's
        // approximation still treats this as left-recursive because the
        // nullable prefix doesn't consume tokens before the self-reference.
        let rules = vec![rule(
            "rule:Test.expr",
            Expr::sequence(
                "expr:Test.expr.root",
                vec![
                    Expr::repeat(
                        "expr:Test.expr.opt",
                        0,
                        Some(1),
                        terminal_ref("rule:Test.expr", "term:Test.NUMBER"),
                    ),
                    rule_ref("rule:Test.expr", "rule:Test.expr"),
                ],
            ),
        )];

        let cycles = detector.detect(&rules);
        // The detector collects starts through nullable prefixes, so this
        // is detected as left-recursive.
        assert!(!cycles.is_empty());
    }

    #[test]
    fn has_left_recursion_returns_false_initially() {
        let detector = LeftRecursionDetector::new();
        assert!(!detector.has_left_recursion());
    }

    #[test]
    fn has_left_recursion_returns_true_after_detection() {
        let mut detector = LeftRecursionDetector::new();
        let rules = vec![rule(
            "rule:Test.expr",
            Expr::alternative(
                "expr:Test.expr.root",
                vec![
                    Expr::sequence(
                        "expr:Test.expr.rec",
                        vec![
                            rule_ref("rule:Test.expr", "rule:Test.expr"),
                            terminal_ref("rule:Test.expr", "term:Test.NUMBER"),
                        ],
                    ),
                    terminal_ref("rule:Test.expr", "term:Test.NUMBER"),
                ],
            ),
        )];

        detector.detect(&rules);
        assert!(detector.has_left_recursion());
    }

    #[test]
    fn detect_finds_recursion_through_alternative() {
        let mut detector = LeftRecursionDetector::new();
        let rules = vec![rule(
            "rule:Test.expr",
            Expr::alternative(
                "expr:Test.expr.root",
                vec![
                    Expr::sequence(
                        "expr:Test.expr.rec",
                        vec![
                            rule_ref("rule:Test.expr", "rule:Test.expr"),
                            terminal_ref("rule:Test.expr", "term:Test.NUMBER"),
                        ],
                    ),
                    Expr::sequence(
                        "expr:Test.expr.base",
                        vec![terminal_ref("rule:Test.expr", "term:Test.NUMBER")],
                    ),
                ],
            ),
        )];

        let cycles = detector.detect(&rules);
        assert!(!cycles.is_empty());
    }

    #[test]
    fn detect_finds_recursion_through_repeat() {
        let mut detector = LeftRecursionDetector::new();
        // expr = (expr NUMBER)*
        let rules = vec![rule(
            "rule:Test.expr",
            Expr::repeat(
                "expr:Test.expr.root",
                0,
                None,
                Expr::sequence(
                    "expr:Test.expr.body",
                    vec![
                        rule_ref("rule:Test.expr", "rule:Test.expr"),
                        terminal_ref("rule:Test.expr", "term:Test.NUMBER"),
                    ],
                ),
            ),
        )];

        let cycles = detector.detect(&rules);
        assert!(!cycles.is_empty());
    }

    #[test]
    fn detect_finds_recursion_through_annotation() {
        let mut detector = LeftRecursionDetector::new();
        let rules = vec![rule(
            "rule:Test.expr",
            Expr::annotation(
                "expr:Test.expr.root",
                "label",
                vec!["value".to_string()],
                Expr::sequence(
                    "expr:Test.expr.body",
                    vec![
                        rule_ref("rule:Test.expr", "rule:Test.expr"),
                        terminal_ref("rule:Test.expr", "term:Test.NUMBER"),
                    ],
                ),
            ),
        )];

        let cycles = detector.detect(&rules);
        assert!(!cycles.is_empty());
    }
}
