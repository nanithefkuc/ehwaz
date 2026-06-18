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
