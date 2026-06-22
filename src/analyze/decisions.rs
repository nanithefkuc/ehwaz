use crate::canonical::ir::{Decision, DecisionArm, Expr, RuleDef};
use std::collections::{BTreeMap, BTreeSet};

use super::first_follow::FirstFollow;

/// Builds parser decisions from normalized expressions.
#[derive(Debug)]
pub struct DecisionBuilder<'a> {
    first_follow: &'a mut FirstFollow,
    k: usize,
    decisions: Vec<Decision>,
    decision_counter: BTreeMap<String, usize>,
}

impl<'a> DecisionBuilder<'a> {
    pub fn new(first_follow: &'a mut FirstFollow, k: usize) -> Self {
        Self {
            first_follow,
            k,
            decisions: Vec::new(),
            decision_counter: BTreeMap::new(),
        }
    }

    /// Build decisions for all choice points in a rule.
    pub fn build_for_rule(&mut self, rule: &RuleDef) -> Vec<Decision> {
        self.build_expr_decisions(&rule.expr, &rule.id);
        std::mem::take(&mut self.decisions)
    }

    fn build_expr_decisions(&mut self, expr: &Expr, owner_rule: &str) {
        match expr.kind.as_str() {
            "alternative" => {
                self.build_alternative_decision(expr, owner_rule);
                for arm in &expr.arms {
                    self.build_expr_decisions(arm, owner_rule);
                }
            }
            "sequence" => {
                for item in &expr.items {
                    self.build_expr_decisions(item, owner_rule);
                }
            }
            "repeat" => {
                self.build_repeat_decision(expr, owner_rule);
                if let Some(body) = &expr.body {
                    self.build_expr_decisions(body, owner_rule);
                }
            }
            "annotation" => {
                if let Some(body) = &expr.body {
                    self.build_expr_decisions(body, owner_rule);
                }
            }
            _ => {}
        }
    }

    fn build_alternative_decision(&mut self, expr: &Expr, owner_rule: &str) {
        let decision_id = self.next_decision_id(owner_rule, "alt");
        let mut arms = Vec::new();

        for arm in &expr.arms {
            let first_k = self.first_follow.first_k(arm, self.k);
            let lookahead: Vec<Vec<String>> = first_k.into_iter().collect();
            arms.push(DecisionArm {
                expr: arm.id.clone(),
                lookahead,
            });
        }

        self.decisions.push(Decision {
            id: decision_id,
            uid: None,
            owner: owner_rule.to_string(),
            expr: expr.id.clone(),
            kind: "alternative".to_string(),
            lookahead_k: self.k as u32,
            conflict: false,
            arms,
        });
    }

    fn build_repeat_decision(&mut self, expr: &Expr, owner_rule: &str) {
        let decision_id = self.next_decision_id(owner_rule, "repeat");
        let body = expr.body.as_ref().expect("repeat body missing");
        let first_k = self.first_follow.first_k(body, self.k);

        let lookahead: Vec<Vec<String>> = first_k.into_iter().collect();

        self.decisions.push(Decision {
            id: decision_id,
            uid: None,
            owner: owner_rule.to_string(),
            expr: expr.id.clone(),
            kind: "repeat".to_string(),
            lookahead_k: self.k as u32,
            conflict: false,
            arms: vec![DecisionArm {
                expr: body.id.clone(),
                lookahead,
            }],
        });
    }

    fn next_decision_id(&mut self, rule_id: &str, kind: &str) -> String {
        let grammar_name = rule_id
            .split_once(':')
            .map(|(_, rest)| rest.split_once('.').map(|(g, _)| g).unwrap_or(rest))
            .unwrap_or("");
        let rule_name = rule_id.rsplit_once('.').map(|(_, n)| n).unwrap_or(rule_id);

        let counter = self
            .decision_counter
            .entry(rule_id.to_string())
            .or_insert(0);
        *counter += 1;

        if *counter == 1 {
            format!("decision:{grammar_name}.{rule_name}.{kind}")
        } else {
            format!("decision:{grammar_name}.{rule_name}.{kind}{counter}")
        }
    }
}

/// Detect LL(k) conflicts in a set of decisions.
///
/// Two arms of an alternative decision conflict if their lookahead token-tuple
/// sets intersect. The `k` is implicit in the tuple length stored on each
/// decision.
pub fn detect_conflicts(decisions: &mut [Decision]) -> Vec<Conflict> {
    let mut conflicts = Vec::new();

    for decision in decisions.iter_mut() {
        if decision.kind != "alternative" {
            continue;
        }

        let mut seen: BTreeSet<Vec<String>> = BTreeSet::new();
        let mut overlapping_arms: Vec<usize> = Vec::new();
        let mut witnesses: BTreeSet<Vec<String>> = BTreeSet::new();

        for (arm_idx, arm) in decision.arms.iter().enumerate() {
            let mut overlap = false;
            for tuple in &arm.lookahead {
                if !seen.insert(tuple.clone()) {
                    overlap = true;
                    witnesses.insert(tuple.clone());
                }
            }
            if overlap {
                overlapping_arms.push(arm_idx);
            }
        }

        if !overlapping_arms.is_empty() {
            decision.conflict = true;
            conflicts.push(Conflict {
                decision_id: decision.id.clone(),
                lookahead_k: decision.lookahead_k,
                conflicting_arm_exprs: overlapping_arms
                    .iter()
                    .map(|i| decision.arms[*i].expr.clone())
                    .collect(),
                witnesses: witnesses.into_iter().map(|w| w.join(" ")).collect(),
            });
        }
    }

    conflicts
}

#[derive(Debug, Clone)]
pub struct Conflict {
    pub decision_id: String,
    pub lookahead_k: u32,
    pub conflicting_arm_exprs: Vec<String>,
    pub witnesses: Vec<String>,
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::canonical::ir::{Decision, DecisionArm, Expr, RuleDef};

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
    fn decision_builder_new_starts_empty() {
        let mut ff = FirstFollow::new();
        let builder = DecisionBuilder::new(&mut ff, 1);
        assert_eq!(builder.k, 1);
        assert!(builder.decisions.is_empty());
        assert!(builder.decision_counter.is_empty());
    }

    #[test]
    fn build_for_rule_returns_empty_for_terminal_rule() {
        let mut ff = FirstFollow::new();
        let mut builder = DecisionBuilder::new(&mut ff, 1);
        let rule = rule(
            "rule:Test.x",
            terminal_ref("rule:Test.x", "term:Test.NUMBER"),
        );

        let decisions = builder.build_for_rule(&rule);
        assert!(decisions.is_empty());
    }

    #[test]
    fn build_for_rule_creates_alternative_decision() {
        let mut ff = FirstFollow::new();
        let mut builder = DecisionBuilder::new(&mut ff, 1);
        let rule = rule(
            "rule:Test.x",
            Expr::alternative(
                "expr:Test.x.root",
                vec![
                    terminal_ref("rule:Test.x", "term:Test.A"),
                    terminal_ref("rule:Test.x", "term:Test.B"),
                ],
            ),
        );

        let decisions = builder.build_for_rule(&rule);
        assert_eq!(decisions.len(), 1);
        assert_eq!(decisions[0].kind, "alternative");
        assert_eq!(decisions[0].lookahead_k, 1);
        assert_eq!(decisions[0].arms.len(), 2);
    }

    #[test]
    fn build_for_rule_creates_repeat_decision() {
        let mut ff = FirstFollow::new();
        let mut builder = DecisionBuilder::new(&mut ff, 1);
        let rule = rule(
            "rule:Test.x",
            Expr::repeat(
                "expr:Test.x.root",
                0,
                None,
                terminal_ref("rule:Test.x", "term:Test.NUMBER"),
            ),
        );

        let decisions = builder.build_for_rule(&rule);
        assert_eq!(decisions.len(), 1);
        assert_eq!(decisions[0].kind, "repeat");
        assert_eq!(decisions[0].arms.len(), 1);
    }

    #[test]
    fn build_for_rule_creates_decisions_for_nested_alternatives() {
        let mut ff = FirstFollow::new();
        let mut builder = DecisionBuilder::new(&mut ff, 1);
        let rule = rule(
            "rule:Test.x",
            Expr::sequence(
                "expr:Test.x.root",
                vec![
                    Expr::alternative(
                        "expr:Test.x.inner",
                        vec![
                            terminal_ref("rule:Test.x", "term:Test.A"),
                            terminal_ref("rule:Test.x", "term:Test.B"),
                        ],
                    ),
                    terminal_ref("rule:Test.x", "term:Test.C"),
                ],
            ),
        );

        let decisions = builder.build_for_rule(&rule);
        // One decision for the inner alternative.
        assert_eq!(decisions.len(), 1);
        assert_eq!(decisions[0].kind, "alternative");
    }

    #[test]
    fn build_for_rule_creates_decisions_for_repeat_inside_sequence() {
        let mut ff = FirstFollow::new();
        let mut builder = DecisionBuilder::new(&mut ff, 1);
        let rule = rule(
            "rule:Test.x",
            Expr::sequence(
                "expr:Test.x.root",
                vec![
                    Expr::repeat(
                        "expr:Test.x.loop",
                        0,
                        None,
                        terminal_ref("rule:Test.x", "term:Test.NUMBER"),
                    ),
                    terminal_ref("rule:Test.x", "term:Test.SEMI"),
                ],
            ),
        );

        let decisions = builder.build_for_rule(&rule);
        assert_eq!(decisions.len(), 1);
        assert_eq!(decisions[0].kind, "repeat");
    }

    #[test]
    fn build_for_rule_creates_decisions_for_annotation_body() {
        let mut ff = FirstFollow::new();
        let mut builder = DecisionBuilder::new(&mut ff, 1);
        let rule = rule(
            "rule:Test.x",
            Expr::annotation(
                "expr:Test.x.root",
                "label",
                vec!["value".to_string()],
                Expr::alternative(
                    "expr:Test.x.body",
                    vec![
                        terminal_ref("rule:Test.x", "term:Test.A"),
                        terminal_ref("rule:Test.x", "term:Test.B"),
                    ],
                ),
            ),
        );

        let decisions = builder.build_for_rule(&rule);
        assert_eq!(decisions.len(), 1);
        assert_eq!(decisions[0].kind, "alternative");
    }

    #[test]
    fn detect_conflicts_returns_empty_for_non_alternative_decisions() {
        let mut decisions = vec![Decision {
            id: "decision:Test.x.repeat".to_string(),
            uid: None,
            owner: "rule:Test.x".to_string(),
            expr: "expr:Test.x.root".to_string(),
            kind: "repeat".to_string(),
            lookahead_k: 1,
            conflict: false,
            arms: vec![DecisionArm {
                expr: "expr:Test.x.body".to_string(),
                lookahead: vec![vec!["term:Test.NUMBER".to_string()]],
            }],
        }];

        let conflicts = detect_conflicts(&mut decisions);
        assert!(conflicts.is_empty());
        assert!(!decisions[0].conflict);
    }

    #[test]
    fn detect_conflicts_returns_empty_for_disjoint_alternatives() {
        let mut decisions = vec![Decision {
            id: "decision:Test.x.alt".to_string(),
            uid: None,
            owner: "rule:Test.x".to_string(),
            expr: "expr:Test.x.root".to_string(),
            kind: "alternative".to_string(),
            lookahead_k: 1,
            conflict: false,
            arms: vec![
                DecisionArm {
                    expr: "expr:Test.x.alt0".to_string(),
                    lookahead: vec![vec!["term:Test.A".to_string()]],
                },
                DecisionArm {
                    expr: "expr:Test.x.alt1".to_string(),
                    lookahead: vec![vec!["term:Test.B".to_string()]],
                },
            ],
        }];

        let conflicts = detect_conflicts(&mut decisions);
        assert!(conflicts.is_empty());
        assert!(!decisions[0].conflict);
    }

    #[test]
    fn detect_conflicts_finds_overlapping_alternatives() {
        let mut decisions = vec![Decision {
            id: "decision:Test.x.alt".to_string(),
            uid: None,
            owner: "rule:Test.x".to_string(),
            expr: "expr:Test.x.root".to_string(),
            kind: "alternative".to_string(),
            lookahead_k: 1,
            conflict: false,
            arms: vec![
                DecisionArm {
                    expr: "expr:Test.x.alt0".to_string(),
                    lookahead: vec![vec!["term:Test.A".to_string()]],
                },
                DecisionArm {
                    expr: "expr:Test.x.alt1".to_string(),
                    lookahead: vec![vec!["term:Test.A".to_string()]],
                },
            ],
        }];

        let conflicts = detect_conflicts(&mut decisions);
        assert_eq!(conflicts.len(), 1);
        assert_eq!(conflicts[0].decision_id, "decision:Test.x.alt");
        assert_eq!(conflicts[0].lookahead_k, 1);
        // Only the second arm is marked as overlapping (the first arm's
        // tuple is inserted into the seen set without conflict).
        assert_eq!(conflicts[0].conflicting_arm_exprs.len(), 1);
        assert_eq!(
            conflicts[0].conflicting_arm_exprs[0],
            "expr:Test.x.alt1".to_string()
        );
        assert!(conflicts[0].witnesses.contains(&"term:Test.A".to_string()));
        assert!(decisions[0].conflict);
    }

    #[test]
    fn detect_conflicts_handles_multiple_witnesses() {
        let mut decisions = vec![Decision {
            id: "decision:Test.x.alt".to_string(),
            uid: None,
            owner: "rule:Test.x".to_string(),
            expr: "expr:Test.x.root".to_string(),
            kind: "alternative".to_string(),
            lookahead_k: 1,
            conflict: false,
            arms: vec![
                DecisionArm {
                    expr: "expr:Test.x.alt0".to_string(),
                    lookahead: vec![
                        vec!["term:Test.A".to_string()],
                        vec!["term:Test.B".to_string()],
                    ],
                },
                DecisionArm {
                    expr: "expr:Test.x.alt1".to_string(),
                    lookahead: vec![
                        vec!["term:Test.A".to_string()],
                        vec!["term:Test.B".to_string()],
                    ],
                },
            ],
        }];

        let conflicts = detect_conflicts(&mut decisions);
        assert_eq!(conflicts.len(), 1);
        assert_eq!(conflicts[0].witnesses.len(), 2);
    }

    #[test]
    fn detect_conflicts_handles_empty_decision_list() {
        let mut decisions: Vec<Decision> = Vec::new();
        let conflicts = detect_conflicts(&mut decisions);
        assert!(conflicts.is_empty());
    }

    #[test]
    fn build_for_rule_with_rule_reference_uses_first_follow() {
        let mut ff = FirstFollow::new();
        ff.compute(&[rule(
            "rule:Test.inner",
            terminal_ref("rule:Test.inner", "term:Test.NUMBER"),
        )]);

        let mut builder = DecisionBuilder::new(&mut ff, 1);
        let rule = rule(
            "rule:Test.outer",
            Expr::alternative(
                "expr:Test.outer.root",
                vec![
                    rule_ref("rule:Test.outer", "rule:Test.inner"),
                    terminal_ref("rule:Test.outer", "term:Test.OTHER"),
                ],
            ),
        );

        let decisions = builder.build_for_rule(&rule);
        assert_eq!(decisions.len(), 1);
        assert_eq!(decisions[0].arms.len(), 2);
        // The first arm should have a lookahead derived from the rule reference.
        assert!(!decisions[0].arms[0].lookahead.is_empty());
    }
}
