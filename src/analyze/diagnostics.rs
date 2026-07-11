use crate::canonical::ir::{Diagnostic, Suggestion};

/// Builds structured diagnostics.
#[derive(Debug, Default)]
pub struct DiagnosticCollector {
    diagnostics: Vec<Diagnostic>,
    counter: usize,
}

impl DiagnosticCollector {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn add_ll_conflict(
        &mut self,
        grammar_name: &str,
        decision_id: &str,
        lookahead_k: u32,
        conflicting_arms: Vec<String>,
        witnesses: Vec<String>,
    ) {
        self.counter += 1;
        self.diagnostics.push(Diagnostic {
            id: format!("diag:{grammar_name}.ll_conflict.{}", self.counter),
            uid: None,
            kind: "ll_conflict".to_string(),
            severity: "error".to_string(),
            decision: Some(decision_id.to_string()),
            lookahead_k: Some(lookahead_k),
            conflicting_arms,
            witness: witnesses,
            message: "LL(1) conflict: multiple alternatives can start with the same token."
                .to_string(),
            suggestions: vec![
                Suggestion {
                    kind: "left_factor".to_string(),
                    to_k: None,
                    rule: None,
                },
                Suggestion {
                    kind: "increase_lookahead".to_string(),
                    to_k: Some(2),
                    rule: None,
                },
            ],
            span: None,
        });
    }

    pub fn add_left_recursion(&mut self, grammar_name: &str, cycle: &[String]) {
        self.counter += 1;
        let cycle_str = cycle
            .iter()
            .map(|id| id.rsplit_once('.').map(|(_, n)| n).unwrap_or(id))
            .collect::<Vec<_>>()
            .join(" -> ");

        self.diagnostics.push(Diagnostic {
            id: format!("diag:{grammar_name}.left_recursion.{}", self.counter),
            uid: None,
            kind: "left_recursion".to_string(),
            severity: "error".to_string(),
            decision: None,
            lookahead_k: None,
            conflicting_arms: cycle.to_vec(),
            witness: Vec::new(),
            message: format!("Left-recursive cycle detected: {cycle_str}"),
            suggestions: vec![
                Suggestion {
                    kind: "rewrite_right_recursive".to_string(),
                    to_k: None,
                    rule: cycle.first().cloned(),
                },
                Suggestion {
                    kind: "use_precedence_nesting".to_string(),
                    to_k: None,
                    rule: cycle.first().cloned(),
                },
            ],
            span: None,
        });
    }

    pub fn add_unreachable_rule(&mut self, grammar_name: &str, rule_id: &str) {
        self.counter += 1;
        self.diagnostics.push(Diagnostic {
            id: format!("diag:{grammar_name}.unreachable_rule.{}", self.counter),
            uid: None,
            kind: "unreachable_rule".to_string(),
            severity: "warning".to_string(),
            decision: None,
            lookahead_k: None,
            conflicting_arms: Vec::new(),
            witness: Vec::new(),
            message: format!("Rule '{rule_id}' is unreachable from the start rule."),
            suggestions: vec![],
            span: None,
        });
    }

    pub fn add_unused_terminal(&mut self, grammar_name: &str, terminal_id: &str) {
        self.counter += 1;
        self.diagnostics.push(Diagnostic {
            id: format!("diag:{grammar_name}.unused_terminal.{}", self.counter),
            uid: None,
            kind: "unused_terminal".to_string(),
            severity: "warning".to_string(),
            decision: None,
            lookahead_k: None,
            conflicting_arms: Vec::new(),
            witness: Vec::new(),
            message: format!("Terminal '{terminal_id}' is not used by any rule."),
            suggestions: vec![],
            span: None,
        });
    }

    pub fn add_dead_arm(&mut self, grammar_name: &str, decision_id: &str, arm_expr_id: &str) {
        self.counter += 1;
        self.diagnostics.push(Diagnostic {
            id: format!("diag:{grammar_name}.dead_arm.{}", self.counter),
            uid: None,
            kind: "dead_arm".to_string(),
            severity: "warning".to_string(),
            decision: Some(decision_id.to_string()),
            lookahead_k: None,
            conflicting_arms: vec![arm_expr_id.to_string()],
            witness: Vec::new(),
            message: format!(
                "Alternative arm '{arm_expr_id}' can never be selected and was pruned."
            ),
            suggestions: vec![],
            span: None,
        });
    }

    pub fn into_diagnostics(self) -> Vec<Diagnostic> {
        self.diagnostics
    }

    /// Push an already-constructed diagnostic (e.g. one produced by another
    /// subsystem like the LR table builder) into the collector. Used when a
    /// non-LL analysis path produces structured diagnostics directly.
    pub fn push_existing(&mut self, diagnostic: Diagnostic) {
        self.counter += 1;
        self.diagnostics.push(diagnostic);
    }

    /// True if no diagnostics have been collected.
    pub fn is_empty(&self) -> bool {
        self.diagnostics.is_empty()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn add_ll_conflict_creates_error_diagnostic() {
        let mut collector = DiagnosticCollector::new();
        collector.add_ll_conflict(
            "Test",
            "decision:Test.x.alt",
            1,
            vec![
                "expr:Test.x.alt0".to_string(),
                "expr:Test.x.alt1".to_string(),
            ],
            vec!["term:Test.NUMBER".to_string()],
        );

        let diagnostics = collector.into_diagnostics();
        assert_eq!(diagnostics.len(), 1);
        let diag = &diagnostics[0];
        assert_eq!(diag.kind, "ll_conflict");
        assert_eq!(diag.severity, "error");
        assert_eq!(diag.decision.as_deref(), Some("decision:Test.x.alt"));
        assert_eq!(diag.lookahead_k, Some(1));
        assert_eq!(diag.conflicting_arms.len(), 2);
        assert_eq!(diag.witness, vec!["term:Test.NUMBER".to_string()]);
        assert!(diag.message.contains("LL(1) conflict"));
        assert_eq!(diag.suggestions.len(), 2);
        assert_eq!(diag.suggestions[0].kind, "left_factor");
        assert_eq!(diag.suggestions[1].kind, "increase_lookahead");
        assert_eq!(diag.suggestions[1].to_k, Some(2));
    }

    #[test]
    fn add_left_recursion_creates_error_diagnostic() {
        let mut collector = DiagnosticCollector::new();
        collector.add_left_recursion(
            "Test",
            &[
                "rule:Test.expr".to_string(),
                "rule:Test.term".to_string(),
                "rule:Test.expr".to_string(),
            ],
        );

        let diagnostics = collector.into_diagnostics();
        assert_eq!(diagnostics.len(), 1);
        let diag = &diagnostics[0];
        assert_eq!(diag.kind, "left_recursion");
        assert_eq!(diag.severity, "error");
        assert_eq!(diag.conflicting_arms.len(), 3);
        assert!(diag.message.contains("Left-recursive cycle"));
        assert!(diag.message.contains("expr -> term -> expr"));
        assert_eq!(diag.suggestions.len(), 2);
        assert_eq!(diag.suggestions[0].kind, "rewrite_right_recursive");
        assert_eq!(diag.suggestions[1].kind, "use_precedence_nesting");
        assert_eq!(diag.suggestions[0].rule.as_deref(), Some("rule:Test.expr"));
    }

    #[test]
    fn add_unreachable_rule_creates_warning_diagnostic() {
        let mut collector = DiagnosticCollector::new();
        collector.add_unreachable_rule("Test", "rule:Test.unused");

        let diagnostics = collector.into_diagnostics();
        assert_eq!(diagnostics.len(), 1);
        let diag = &diagnostics[0];
        assert_eq!(diag.kind, "unreachable_rule");
        assert_eq!(diag.severity, "warning");
        assert!(diag.message.contains("rule:Test.unused"));
        assert!(diag.message.contains("unreachable"));
        assert!(diag.suggestions.is_empty());
    }

    #[test]
    fn add_unused_terminal_creates_warning_diagnostic() {
        let mut collector = DiagnosticCollector::new();
        collector.add_unused_terminal("Test", "term:Test.UNUSED");

        let diagnostics = collector.into_diagnostics();
        assert_eq!(diagnostics.len(), 1);
        let diag = &diagnostics[0];
        assert_eq!(diag.kind, "unused_terminal");
        assert_eq!(diag.severity, "warning");
        assert!(diag.message.contains("term:Test.UNUSED"));
        assert!(diag.suggestions.is_empty());
    }

    #[test]
    fn add_dead_arm_creates_warning_diagnostic() {
        let mut collector = DiagnosticCollector::new();
        collector.add_dead_arm("Test", "decision:Test.x.alt", "expr:Test.x.alt2");

        let diagnostics = collector.into_diagnostics();
        assert_eq!(diagnostics.len(), 1);
        let diag = &diagnostics[0];
        assert_eq!(diag.kind, "dead_arm");
        assert_eq!(diag.severity, "warning");
        assert_eq!(diag.decision.as_deref(), Some("decision:Test.x.alt"));
        assert_eq!(diag.conflicting_arms, vec!["expr:Test.x.alt2".to_string()]);
        assert!(diag.message.contains("expr:Test.x.alt2"));
        assert!(diag.suggestions.is_empty());
    }

    #[test]
    fn diagnostic_ids_are_unique_within_kind() {
        let mut collector = DiagnosticCollector::new();
        collector.add_unreachable_rule("Test", "rule:Test.a");
        collector.add_unreachable_rule("Test", "rule:Test.b");
        collector.add_unused_terminal("Test", "term:Test.X");
        collector.add_unused_terminal("Test", "term:Test.Y");

        let diagnostics = collector.into_diagnostics();
        assert_eq!(diagnostics.len(), 4);
        let ids: Vec<&String> = diagnostics.iter().map(|d| &d.id).collect();
        let unique: std::collections::BTreeSet<&String> = ids.iter().cloned().collect();
        assert_eq!(unique.len(), 4);
    }

    #[test]
    fn diagnostic_counter_increments_across_kinds() {
        let mut collector = DiagnosticCollector::new();
        collector.add_unreachable_rule("Test", "rule:Test.a");
        collector.add_unused_terminal("Test", "term:Test.X");
        collector.add_dead_arm("Test", "decision:Test.x.alt", "expr:Test.x.alt2");

        let diagnostics = collector.into_diagnostics();
        assert_eq!(diagnostics.len(), 3);
        // Each diagnostic should have a unique counter suffix.
        assert!(diagnostics[0].id.ends_with(".1"));
        assert!(diagnostics[1].id.ends_with(".2"));
        assert!(diagnostics[2].id.ends_with(".3"));
    }

    #[test]
    fn into_diagnostics_returns_empty_for_fresh_collector() {
        let collector = DiagnosticCollector::new();
        let diagnostics = collector.into_diagnostics();
        assert!(diagnostics.is_empty());
    }

    #[test]
    fn default_collector_is_empty() {
        let collector = DiagnosticCollector::default();
        let diagnostics = collector.into_diagnostics();
        assert!(diagnostics.is_empty());
    }
}
