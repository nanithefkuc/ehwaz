use crate::canonical::ir::{Expr, RuleDef};
use std::collections::{BTreeMap, BTreeSet};

/// A sequence of terminal token ids used for LL(k) lookahead.
pub type TokenSeq = Vec<String>;

/// A set of token sequences of bounded length used for LL(k) lookahead.
pub type FirstKSet = BTreeSet<TokenSeq>;

/// Computed grammar facts for a single rule or expression.
#[derive(Debug, Clone, Default)]
pub struct Facts {
    pub nullable: bool,
    pub first: BTreeSet<String>,
    pub follow: BTreeSet<String>,
}

/// FIRST/FOLLOW analyzer for normalized Ehwaz expressions.
#[derive(Debug)]
pub struct FirstFollow {
    rules: Vec<RuleDef>,
    rule_facts: BTreeMap<String, Facts>,
    /// Cache for `first_k` computations, keyed by `(rule_id, k)`.
    first_k_cache: BTreeMap<(String, usize), FirstKSet>,
}

impl FirstFollow {
    pub fn new() -> Self {
        Self {
            rules: Vec::new(),
            rule_facts: BTreeMap::new(),
            first_k_cache: BTreeMap::new(),
        }
    }

    /// Compute and store facts for all rules.
    pub fn compute(&mut self, rules: &[RuleDef]) {
        self.rules = rules.to_vec();
        // Initialize facts.
        for rule in rules {
            self.rule_facts.insert(
                rule.id.clone(),
                Facts {
                    nullable: false,
                    first: BTreeSet::new(),
                    follow: BTreeSet::new(),
                },
            );
        }

        // Fixed-point iteration for FIRST and nullable.
        let mut changed = true;
        while changed {
            changed = false;
            for rule in rules {
                let expr_facts = self.expr_facts(&rule.expr);
                let rule_fact = self.rule_facts.get_mut(&rule.id).unwrap();

                if expr_facts.nullable && !rule_fact.nullable {
                    rule_fact.nullable = true;
                    changed = true;
                }

                let old_first_len = rule_fact.first.len();
                rule_fact.first.extend(expr_facts.first);
                if rule_fact.first.len() != old_first_len {
                    changed = true;
                }
            }
        }

        // Fixed-point iteration for FOLLOW.
        changed = true;
        while changed {
            changed = false;
            for rule in rules {
                let rule_follow = self.rule_facts[&rule.id].follow.clone();
                let mut updater = ExprFollowUpdater {
                    rule_facts: &mut self.rule_facts,
                    inherited_follow: rule_follow.clone(),
                    changed: &mut changed,
                };
                updater.update(&rule.expr);
            }
        }
    }

    /// Returns the computed facts for a rule.
    pub fn rule_facts(&self, rule_id: &str) -> &Facts {
        self.rule_facts
            .get(rule_id)
            .unwrap_or_else(|| panic!("no facts for rule {rule_id}"))
    }

    /// Compute the set of terminal token sequences of length up to `k` that
    /// can start a derivation of `expr`.
    ///
    /// Results for rule references are cached per `(rule_id, k)`.
    pub fn first_k(&mut self, expr: &Expr, k: usize) -> FirstKSet {
        if k == 0 {
            return FirstKSet::new();
        }

        match expr.kind.as_str() {
            "empty" => {
                let mut set = FirstKSet::new();
                set.insert(TokenSeq::new());
                set
            }
            "terminal" => {
                let mut set = FirstKSet::new();
                if let Some(ref_id) = &expr.ref_id {
                    set.insert(vec![ref_id.clone()]);
                }
                set
            }
            "rule" => {
                let ref_id = expr.ref_id.as_ref().expect("rule ref missing");
                if let Some(cached) = self.first_k_cache.get(&(ref_id.clone(), k)) {
                    return cached.clone();
                }

                // Place an empty cache entry to avoid infinite recursion on
                // cyclic (but non-left-recursive) rules.
                self.first_k_cache
                    .insert((ref_id.clone(), k), FirstKSet::new());

                let result = if let Some(rule) = self.find_rule_by_id(ref_id) {
                    let expr = rule.expr.clone();
                    self.first_k(&expr, k)
                } else {
                    FirstKSet::new()
                };

                self.first_k_cache
                    .insert((ref_id.clone(), k), result.clone());
                result
            }
            "sequence" => self.sequence_first_k(&expr.items, k),
            "alternative" => self.alternative_first_k(&expr.arms, k),
            "repeat" => self.repeat_first_k(expr, k),
            "annotation" => expr
                .body
                .as_ref()
                .map(|body| self.first_k(body, k))
                .unwrap_or_default(),
            _ => FirstKSet::new(),
        }
    }

    fn find_rule_by_id(&self, rule_id: &str) -> Option<&RuleDef> {
        self.rules.iter().find(|rule| rule.id == rule_id)
    }

    fn sequence_first_k(&mut self, items: &[Expr], k: usize) -> FirstKSet {
        let mut result = FirstKSet::new();
        result.insert(TokenSeq::new());

        for item in items {
            let item_first = self.first_k(item, k);
            let mut next_result = FirstKSet::new();

            for seq in &result {
                for item_seq in &item_first {
                    next_result.insert(concat_seqs(seq, item_seq, k));
                }
            }

            // If the current item is not nullable, the empty sequence (which
            // represents derivations that have produced no tokens yet) is no
            // longer reachable.
            if !self.expr_facts(item).nullable {
                next_result.remove(&TokenSeq::new());
            }

            result = next_result;

            if result.iter().all(|seq| seq.len() >= k) {
                break;
            }
        }

        result
    }

    fn alternative_first_k(&mut self, arms: &[Expr], k: usize) -> FirstKSet {
        let mut result = FirstKSet::new();
        for arm in arms {
            result.extend(self.first_k(arm, k));
        }
        result
    }

    fn repeat_first_k(&mut self, expr: &Expr, k: usize) -> FirstKSet {
        let body = expr.body.as_ref().expect("repeat body missing");
        let body_first = self.first_k(body, k);

        let mut result = body_first;
        if expr.min == 0 {
            result.insert(TokenSeq::new());
        }
        result
    }

    /// Compute facts for an expression without caching.
    pub fn expr_facts(&self, expr: &Expr) -> Facts {
        match expr.kind.as_str() {
            "empty" => Facts {
                nullable: true,
                first: BTreeSet::new(),
                follow: BTreeSet::new(),
            },
            "terminal" => Facts {
                nullable: false,
                first: expr.ref_id.clone().into_iter().collect::<BTreeSet<_>>(),
                follow: BTreeSet::new(),
            },
            "rule" => {
                let ref_id = expr.ref_id.as_ref().expect("rule ref missing");
                if let Some(facts) = self.rule_facts.get(ref_id) {
                    facts.clone()
                } else {
                    Facts::default()
                }
            }
            "sequence" => self.sequence_facts(&expr.items),
            "alternative" => self.alternative_facts(&expr.arms),
            "repeat" => self.repeat_facts(expr),
            "annotation" => expr
                .body
                .as_ref()
                .map(|body| self.expr_facts(body))
                .unwrap_or_default(),
            _ => Facts::default(),
        }
    }

    fn sequence_facts(&self, items: &[Expr]) -> Facts {
        let mut nullable = true;
        let mut first = BTreeSet::new();

        for item in items {
            let item_facts = self.expr_facts(item);
            first.extend(item_facts.first);
            if !item_facts.nullable {
                nullable = false;
                break;
            }
        }

        Facts {
            nullable,
            first,
            follow: BTreeSet::new(),
        }
    }

    fn alternative_facts(&self, arms: &[Expr]) -> Facts {
        let mut nullable = false;
        let mut first = BTreeSet::new();

        for arm in arms {
            let arm_facts = self.expr_facts(arm);
            if arm_facts.nullable {
                nullable = true;
            }
            first.extend(arm_facts.first);
        }

        Facts {
            nullable,
            first,
            follow: BTreeSet::new(),
        }
    }

    fn repeat_facts(&self, expr: &Expr) -> Facts {
        let body = expr.body.as_ref().expect("repeat body missing");
        let body_facts = self.expr_facts(body);

        // min == 0 means the repeat is nullable.
        let nullable = expr.min == 0 || body_facts.nullable;

        Facts {
            nullable,
            first: body_facts.first,
            follow: BTreeSet::new(),
        }
    }
}

impl Default for FirstFollow {
    fn default() -> Self {
        Self::new()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::canonical::ir::Expr;

    fn terminal(id: &str) -> Expr {
        Expr::terminal(format!("expr:{id}"), id)
    }

    fn rule(id: &str) -> Expr {
        Expr::rule(format!("expr:{id}"), id)
    }

    #[test]
    fn first_k_terminal() {
        let mut ff = FirstFollow::new();
        let expr = terminal("A");
        let first = ff.first_k(&expr, 2);
        assert_eq!(first, BTreeSet::from([vec!["A".to_string()]]));
    }

    #[test]
    fn first_k_sequence() {
        let mut ff = FirstFollow::new();
        let expr = Expr::sequence("expr:seq", vec![terminal("A"), terminal("B")]);
        let first = ff.first_k(&expr, 2);
        assert_eq!(
            first,
            BTreeSet::from([vec!["A".to_string(), "B".to_string()]])
        );
    }

    #[test]
    fn first_k_alternative() {
        let mut ff = FirstFollow::new();
        let expr = Expr::alternative("expr:alt", vec![terminal("A"), terminal("B")]);
        let first = ff.first_k(&expr, 1);
        assert_eq!(
            first,
            BTreeSet::from([vec!["A".to_string()], vec!["B".to_string()],])
        );
    }

    #[test]
    fn first_k_truncates_to_k() {
        let mut ff = FirstFollow::new();
        let expr = Expr::sequence(
            "expr:seq",
            vec![terminal("A"), terminal("B"), terminal("C")],
        );
        let first = ff.first_k(&expr, 2);
        assert_eq!(
            first,
            BTreeSet::from([vec!["A".to_string(), "B".to_string()]])
        );
    }

    #[test]
    fn first_k_rule() {
        let mut ff = FirstFollow::new();
        ff.compute(&[RuleDef {
            id: "rule:Test.x".to_string(),
            uid: None,
            name: "x".to_string(),
            expr: terminal("A"),
            annotations: Vec::new(),
            fingerprint: String::new(),
            expect_message: None,
        }]);

        let expr = rule("rule:Test.x");
        let first = ff.first_k(&expr, 1);
        assert_eq!(first, BTreeSet::from([vec!["A".to_string()]]));
    }
}

struct ExprFollowUpdater<'a> {
    rule_facts: &'a mut BTreeMap<String, Facts>,
    inherited_follow: BTreeSet<String>,
    changed: &'a mut bool,
}

impl<'a> ExprFollowUpdater<'a> {
    fn update(&mut self, expr: &Expr) {
        match expr.kind.as_str() {
            "sequence" => self.update_sequence(&expr.items),
            "alternative" => {
                for arm in &expr.arms {
                    self.update(arm);
                }
            }
            "repeat" => {
                if let Some(body) = &expr.body {
                    self.update(body);
                }
            }
            "annotation" => {
                if let Some(body) = &expr.body {
                    self.update(body);
                }
            }
            _ => {}
        }
    }

    fn update_sequence(&mut self, items: &[Expr]) {
        for (i, item) in items.iter().enumerate() {
            // Compute follow for this item from subsequent items.
            let mut follow = BTreeSet::new();
            let mut subsequent_nullable = true;

            for next in &items[i + 1..] {
                let next_facts = expr_facts_static(next, self.rule_facts);
                follow.extend(next_facts.first);
                if !next_facts.nullable {
                    subsequent_nullable = false;
                    break;
                }
            }

            if subsequent_nullable {
                follow.extend(self.inherited_follow.clone());
            }

            self.apply_follow(item, follow);
            self.update(item);
        }
    }

    fn apply_follow(&mut self, expr: &Expr, follow: BTreeSet<String>) {
        match expr.kind.as_str() {
            "terminal" => {
                // Terminals don't need FOLLOW in the IR, but we could store it.
            }
            "rule" => {
                let ref_id = expr.ref_id.as_ref().expect("rule ref missing");
                let rule_fact = self.rule_facts.get_mut(ref_id).unwrap();
                let old_len = rule_fact.follow.len();
                rule_fact.follow.extend(follow);
                if rule_fact.follow.len() != old_len {
                    *self.changed = true;
                }
            }
            "sequence" => self.update_sequence(&expr.items),
            "alternative" => {
                for arm in &expr.arms {
                    self.apply_follow(arm, follow.clone());
                }
            }
            "repeat" => {
                if let Some(body) = &expr.body {
                    self.apply_follow(body, follow);
                }
            }
            "annotation" => {
                if let Some(body) = &expr.body {
                    self.apply_follow(body, follow);
                }
            }
            _ => {}
        }
    }
}

fn expr_facts_static(expr: &Expr, rule_facts: &BTreeMap<String, Facts>) -> Facts {
    match expr.kind.as_str() {
        "empty" => Facts {
            nullable: true,
            first: BTreeSet::new(),
            follow: BTreeSet::new(),
        },
        "terminal" => Facts {
            nullable: false,
            first: expr.ref_id.clone().into_iter().collect::<BTreeSet<_>>(),
            follow: BTreeSet::new(),
        },
        "rule" => {
            let ref_id = expr.ref_id.as_ref().expect("rule ref missing");
            rule_facts.get(ref_id).cloned().unwrap_or_default()
        }
        "sequence" => sequence_facts_static(&expr.items, rule_facts),
        "alternative" => alternative_facts_static(&expr.arms, rule_facts),
        "repeat" => repeat_facts_static(expr, rule_facts),
        "annotation" => expr
            .body
            .as_ref()
            .map(|body| expr_facts_static(body, rule_facts))
            .unwrap_or_default(),
        _ => Facts::default(),
    }
}

fn sequence_facts_static(items: &[Expr], rule_facts: &BTreeMap<String, Facts>) -> Facts {
    let mut nullable = true;
    let mut first = BTreeSet::new();

    for item in items {
        let item_facts = expr_facts_static(item, rule_facts);
        first.extend(item_facts.first);
        if !item_facts.nullable {
            nullable = false;
            break;
        }
    }

    Facts {
        nullable,
        first,
        follow: BTreeSet::new(),
    }
}

fn alternative_facts_static(arms: &[Expr], rule_facts: &BTreeMap<String, Facts>) -> Facts {
    let mut nullable = false;
    let mut first = BTreeSet::new();

    for arm in arms {
        let arm_facts = expr_facts_static(arm, rule_facts);
        if arm_facts.nullable {
            nullable = true;
        }
        first.extend(arm_facts.first);
    }

    Facts {
        nullable,
        first,
        follow: BTreeSet::new(),
    }
}

fn repeat_facts_static(expr: &Expr, rule_facts: &BTreeMap<String, Facts>) -> Facts {
    let body = expr.body.as_ref().expect("repeat body missing");
    let body_facts = expr_facts_static(body, rule_facts);
    let nullable = expr.min == 0 || body_facts.nullable;

    Facts {
        nullable,
        first: body_facts.first,
        follow: BTreeSet::new(),
    }
}

/// Concatenate two token sequences and truncate the result to length `k`.
///
/// If `left` is the empty sequence, the result is `right` truncated to `k`.
/// If `right` is the empty sequence, the result is `left`.
fn concat_seqs(left: &[String], right: &[String], k: usize) -> TokenSeq {
    if left.is_empty() {
        return right.iter().take(k).cloned().collect();
    }
    if right.is_empty() {
        return left.to_vec();
    }

    let mut result = left.to_vec();
    for token in right {
        if result.len() >= k {
            break;
        }
        result.push(token.clone());
    }
    result
}
