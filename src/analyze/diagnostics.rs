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
        });
    }

    pub fn add_unreachable_rule(&mut self, grammar_name: &str, rule_id: &str) {
        self.counter += 1;
        self.diagnostics.push(Diagnostic {
            id: format!("diag:{grammar_name}.unreachable_rule.{}", self.counter),
            kind: "unreachable_rule".to_string(),
            severity: "warning".to_string(),
            decision: None,
            lookahead_k: None,
            conflicting_arms: Vec::new(),
            witness: Vec::new(),
            message: format!("Rule '{rule_id}' is unreachable from the start rule."),
            suggestions: vec![],
        });
    }

    pub fn add_unused_terminal(&mut self, grammar_name: &str, terminal_id: &str) {
        self.counter += 1;
        self.diagnostics.push(Diagnostic {
            id: format!("diag:{grammar_name}.unused_terminal.{}", self.counter),
            kind: "unused_terminal".to_string(),
            severity: "warning".to_string(),
            decision: None,
            lookahead_k: None,
            conflicting_arms: Vec::new(),
            witness: Vec::new(),
            message: format!("Terminal '{terminal_id}' is not used by any rule."),
            suggestions: vec![],
        });
    }

    pub fn add_dead_arm(&mut self, grammar_name: &str, decision_id: &str, arm_expr_id: &str) {
        self.counter += 1;
        self.diagnostics.push(Diagnostic {
            id: format!("diag:{grammar_name}.dead_arm.{}", self.counter),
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
        });
    }

    pub fn into_diagnostics(self) -> Vec<Diagnostic> {
        self.diagnostics
    }
}
