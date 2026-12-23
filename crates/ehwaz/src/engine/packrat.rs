use crate::analysis::GrammarFacts;
use crate::arena::{Arena, ExprId, FieldId, Idx, NodeKindId, OpRuleId, RuleId, TermId};
use crate::diagnostic::{Diagnostic, Diagnostics};
use crate::hir::{
    AltArm, Associativity, ExprKind, Hir, OpForm, OpRule, Rule, RuleBody, RuleVisibility, TierKind,
};
use crate::plan::{
    PackratOp, PackratPlan, PackratPrattAtom, PackratPrattLed, PackratPrattPlan,
    PackratPrattPrefix, PackratRulePlan, PrattLedKind,
};
use crate::schema::{Schema, TreePlan, TreeRecipe, TypeDef};
use crate::span::Span;
use rustc_hash::FxHashSet;

pub fn build_packrat_plan(
    hir: &Hir,
    facts: &GrammarFacts,
    schema: &Schema,
    trees: &TreePlan,
) -> Result<PackratPlan, Diagnostics> {
    PackratBuilder::new(hir, facts, schema, trees).build()
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum FlatAtom {
    Term(TermId),
    Rule(RuleId),
}

struct PackratBuilder<'a> {
    hir: &'a Hir,
    facts: &'a GrammarFacts,
    schema: &'a Schema,
    trees: &'a TreePlan,
    diags: Diagnostics,
}

impl<'a> PackratBuilder<'a> {
    fn new(hir: &'a Hir, facts: &'a GrammarFacts, schema: &'a Schema, trees: &'a TreePlan) -> Self {
        Self {
            hir,
            facts,
            schema,
            trees,
            diags: Diagnostics::new(),
        }
    }

    fn build(mut self) -> Result<PackratPlan, Diagnostics> {
        self.validate_grammar();
        self.lint_shadowed_arms();

        let mut rules = Arena::with_capacity(self.hir.rules.len());
        for (rule_id, rule) in self.hir.rules.iter() {
            let plan = match rule.body {
                RuleBody::Ebnf(root_expr) => self.lower_ebnf_rule(rule_id, rule, root_expr),
                RuleBody::Operators(op_id) => {
                    if self.hir.op_rules.get(op_id).is_none() {
                        self.diags.push(
                            Diagnostic::error(
                                "E_PACKRAT_INVALID_OP_RULE",
                                format!(
                                    "rule `{}` references invalid operator rule {}",
                                    rule.name,
                                    op_id.index()
                                ),
                            )
                            .with_label(rule.span, "operator rule referenced here"),
                        );
                        None
                    } else {
                        Some(PackratRulePlan {
                            rule: rule_id,
                            node_kind: None,
                            body: vec![PackratOp::Pratt(op_id)],
                        })
                    }
                }
            };
            rules.alloc(plan);
        }

        let mut pratt = Arena::with_capacity(self.hir.op_rules.len());
        for (op_id, op_rule) in self.hir.op_rules.iter() {
            if let Some(plan) = self.lower_pratt_rule(op_id, op_rule) {
                pratt.alloc(plan);
            }
        }

        if self.diags.has_errors() {
            return Err(self.diags);
        }

        Ok(PackratPlan {
            start: self.hir.start_rule,
            rules,
            pratt,
            warnings: self.diags,
        })
    }

    fn validate_grammar(&mut self) {
        if !self.hir.start_rule.is_valid() || self.hir.rules.get(self.hir.start_rule).is_none() {
            self.diags.push(Diagnostic::error(
                "E_GRAMMAR_NO_START",
                "grammar has no valid start rule",
            ));
        }

        for span in self
            .hir
            .collect_reachable_disambig_spans(|rid| self.facts.is_reachable(rid))
        {
            self.diags.push(
                Diagnostic::error(
                    "E_ENGINE_UNSUPPORTED_FEATURE",
                    "GLR disambiguation annotations (`@prefer`, `@avoid`, `@longest`, `@shortest`) are not supported by the `packrat` engine",
                )
                .with_label(span, "unsupported outside `--engine glr`"),
            );
        }

        for (rid, rule) in self.hir.rules.iter() {
            if self.facts.is_reachable(rid) {
                if !self.facts.is_productive(rid) {
                    self.diags.push(
                        Diagnostic::error(
                            "E_GRAMMAR_UNPRODUCTIVE",
                            format!(
                                "rule `{}` is unproductive (cannot derive any terminal string)",
                                rule.name
                            ),
                        )
                        .with_label(rule.span, "unproductive rule"),
                    );
                }
            } else {
                self.diags.push(
                    Diagnostic::warning(
                        "W_GRAMMAR_UNREACHABLE",
                        format!("rule `{}` is unreachable from start rule", rule.name),
                    )
                    .with_label(rule.span, "unreachable rule"),
                );
            }
        }

        for cycle in &self.facts.left_recursive_cycles {
            if cycle.is_empty() {
                continue;
            }
            let mut names: Vec<&str> = cycle
                .iter()
                .map(|&rid| self.hir.rules[rid].name.as_str())
                .collect();
            if let Some(&first_name) = names.first() {
                names.push(first_name);
            }
            let cycle_str = names.join(" -> ");
            let mut diag = Diagnostic::error(
                "E_PACKRAT_LEFT_RECURSION",
                format!("left recursion detected in Packrat grammar: {cycle_str}"),
            )
            .with_label(
                self.hir.rules[cycle[0]].span,
                "left-recursive cycle starts here",
            );
            for &other in &cycle[1..] {
                diag =
                    diag.with_secondary(self.hir.rules[other].span, "cycle continues through here");
            }
            self.diags.push(diag);
        }
    }

    fn lint_shadowed_arms(&mut self) {
        for (rid, rule) in self.hir.rules.iter() {
            if !self.facts.is_reachable(rid) {
                continue;
            }
            let rule_name = rule.name.clone();
            match rule.body {
                RuleBody::Ebnf(expr_id) => {
                    self.lint_expr(&rule_name, expr_id);
                }
                RuleBody::Operators(op_id) => {
                    let Some(op_rule) = self.hir.op_rules.get(op_id) else {
                        continue;
                    };
                    self.check_ordered_arms(&rule_name, &op_rule.atoms);
                    for atom in &op_rule.atoms {
                        self.lint_expr(&rule_name, atom.expr);
                    }
                    for tier in &op_rule.tiers {
                        for arm in &tier.arms {
                            match arm.form {
                                OpForm::Prefix { head, .. } => {
                                    self.lint_expr(&rule_name, head);
                                }
                                OpForm::Postfix { suffix, .. } => {
                                    self.lint_expr(&rule_name, suffix);
                                }
                                OpForm::Binary { op, .. } => {
                                    self.lint_expr(&rule_name, op);
                                }
                                OpForm::Ternary { first, second, .. } => {
                                    self.lint_expr(&rule_name, first);
                                    self.lint_expr(&rule_name, second);
                                }
                            }
                        }
                    }
                }
            }
        }
    }

    fn lint_expr(&mut self, rule_name: &str, expr_id: ExprId) {
        let Some(expr) = self.hir.exprs.get(expr_id) else {
            return;
        };
        match &expr.kind {
            ExprKind::Empty | ExprKind::Term(_) | ExprKind::Rule(_) | ExprKind::Adjacent => {}
            ExprKind::Seq(items) => {
                for &item in items {
                    self.lint_expr(rule_name, item);
                }
            }
            ExprKind::Alt(arms) => {
                self.check_ordered_arms(rule_name, arms);
                for arm in arms {
                    self.lint_expr(rule_name, arm.expr);
                }
            }
            ExprKind::Repeat { body, .. }
            | ExprKind::Label { body, .. }
            | ExprKind::And(body)
            | ExprKind::Not(body) => {
                self.lint_expr(rule_name, *body);
            }
        }
    }

    fn check_ordered_arms(&mut self, rule_name: &str, arms: &[AltArm]) {
        if arms.len() < 2 {
            return;
        }
        for i in 0..arms.len() - 1 {
            let mut visiting = FxHashSet::default();
            if expr_unconditionally_nullable(self.hir, arms[i].expr, &mut visiting) {
                self.diags.push(
                    Diagnostic::warning(
                        "W_PEG_SHADOWED_ARM",
                        format!(
                            "nullable alternative in rule `{rule_name}` unconditionally shadows subsequent alternatives"
                        ),
                    )
                    .with_label(
                        arms[i].span,
                        "nullable alternative always matches before later alternatives",
                    )
                    .with_secondary(
                        arms[i + 1].span,
                        "subsequent alternative is unreachable",
                    ),
                );
                continue;
            }

            let mut exact = Vec::new();
            if !extract_exact_seq(self.hir, arms[i].expr, &mut exact) || exact.is_empty() {
                continue;
            }
            for later in &arms[i + 1..] {
                let mut leading = Vec::new();
                extract_leading_seq(self.hir, later.expr, &mut leading);
                if leading.starts_with(&exact) {
                    self.diags.push(
                        Diagnostic::warning(
                            "W_PEG_SHADOWED_ARM",
                            format!(
                                "alternative in rule `{rule_name}` is shadowed by an earlier prefix alternative"
                            ),
                        )
                        .with_label(
                            later.span,
                            "shadowed alternative will never be reached in ordered choice",
                        )
                        .with_secondary(
                            arms[i].span,
                            "earlier prefix alternative always matches first",
                        ),
                    );
                }
            }
        }
    }

    fn lower_ebnf_rule(
        &mut self,
        rule_id: RuleId,
        rule: &Rule,
        root_expr: ExprId,
    ) -> Option<PackratRulePlan> {
        if rule.visibility == RuleVisibility::Inline {
            let body = self.lower_expr(rule_id, root_expr)?;
            return Some(PackratRulePlan {
                rule: rule_id,
                node_kind: None,
                body,
            });
        }

        if let Some(nk) = self.trees.rule_node_kind(rule_id) {
            let inner = self.lower_expr(rule_id, root_expr)?;
            return Some(PackratRulePlan {
                rule: rule_id,
                node_kind: Some(nk),
                body: wrap_node(nk, inner),
            });
        }

        if self.is_enum_rule(rule_id)
            && let Some(expr) = self.hir.exprs.get(root_expr)
            && let ExprKind::Alt(arms) = &expr.kind
        {
            let mut packed_arms = Vec::with_capacity(arms.len());
            for (i, arm) in arms.iter().enumerate() {
                let arm_ops = self.lower_expr(rule_id, arm.expr)?;
                let ops = match self.trees.variant_node_kind(rule_id, i) {
                    Some(nk) => wrap_node(nk, arm_ops),
                    None => arm_ops,
                };
                packed_arms.push(ops);
            }
            return Some(PackratRulePlan {
                rule: rule_id,
                node_kind: None,
                body: vec![PackratOp::OrderedChoice(packed_arms)],
            });
        }

        let body = self.lower_expr(rule_id, root_expr)?;
        Some(PackratRulePlan {
            rule: rule_id,
            node_kind: None,
            body,
        })
    }

    fn lower_expr(&mut self, rule_id: RuleId, expr_id: ExprId) -> Option<Vec<PackratOp>> {
        let mut ops = Vec::new();
        self.lower_expr_into(rule_id, expr_id, &mut ops)?;
        Some(ops)
    }

    fn lower_expr_into(
        &mut self,
        rule_id: RuleId,
        expr_id: ExprId,
        out: &mut Vec<PackratOp>,
    ) -> Option<()> {
        let Some(expr) = self.hir.exprs.get(expr_id) else {
            self.diags.push(
                Diagnostic::error(
                    "E_PACKRAT_INVALID_EXPR",
                    format!(
                        "invalid expression id {} in rule `{}`",
                        expr_id.index(),
                        self.rule_name(rule_id)
                    ),
                )
                .with_label(self.rule_span(rule_id), "rule defined here"),
            );
            return None;
        };

        match &expr.kind {
            ExprKind::Empty => {}
            ExprKind::Term(tid) => {
                out.push(PackratOp::Expect(*tid));
            }
            ExprKind::Rule(rid) => {
                out.push(PackratOp::Call(*rid));
            }
            ExprKind::Seq(items) => {
                for &item in items {
                    self.lower_expr_into(rule_id, item, out)?;
                }
            }
            ExprKind::Alt(arms) => {
                let mut lowered_arms = Vec::with_capacity(arms.len());
                for arm in arms {
                    lowered_arms.push(self.lower_expr(rule_id, arm.expr)?);
                }
                out.push(PackratOp::OrderedChoice(lowered_arms));
            }
            ExprKind::Repeat { body, min, max } => {
                let body_ops = self.lower_expr(rule_id, *body)?;
                if *min == 0 && *max == Some(1) {
                    out.push(PackratOp::Optional(body_ops));
                } else {
                    out.push(PackratOp::Repeat {
                        min: *min,
                        max: *max,
                        body: body_ops,
                    });
                }
            }
            ExprKind::Label { field, body } => {
                let body_ops = self.lower_expr(rule_id, *body)?;
                out.push(PackratOp::TagField {
                    field: *field,
                    body: body_ops,
                });
            }
            ExprKind::And(body) => {
                let body_ops = self.lower_expr(rule_id, *body)?;
                out.push(PackratOp::And(body_ops));
            }
            ExprKind::Not(body) => {
                let body_ops = self.lower_expr(rule_id, *body)?;
                out.push(PackratOp::Not(body_ops));
            }
            ExprKind::Adjacent => {
                out.push(PackratOp::Adjacent);
            }
        }
        Some(())
    }

    fn lower_pratt_rule(&mut self, op_id: OpRuleId, op_rule: &OpRule) -> Option<PackratPrattPlan> {
        let tier_count = op_rule.tiers.len();
        if tier_count >= u8::MAX as usize {
            self.diags.push(
                Diagnostic::error(
                    "E_PACKRAT_TOO_MANY_TIERS",
                    format!(
                        "operator rule `{}` has {} tiers, exceeding max {}",
                        self.rule_name(op_rule.rule),
                        tier_count,
                        u8::MAX as usize - 1
                    ),
                )
                .with_label(self.rule_span(op_rule.rule), "operator rule defined here"),
            );
            return None;
        }

        let mut atoms = Vec::with_capacity(op_rule.atoms.len());
        for (i, arm) in op_rule.atoms.iter().enumerate() {
            let variant_node = self
                .trees
                .atom_node_kind(op_id, i)
                .or_else(|| self.trees.rule_node_kind(op_rule.rule));
            let ops = self.lower_expr(op_rule.rule, arm.expr)?;
            atoms.push(PackratPrattAtom { variant_node, ops });
        }

        let mut prefix = Vec::new();
        let mut led = Vec::new();

        for (t, tier) in op_rule.tiers.iter().enumerate() {
            let p = (tier_count - t) as u8;
            let tier_id = t as u16;

            for (a, arm) in tier.arms.iter().enumerate() {
                let node_kind = self.op_arm_node_kind(op_id, t, a, op_rule.rule, arm.span)?;

                match (tier.kind, &arm.form) {
                    (
                        TierKind::Prefix,
                        OpForm::Prefix {
                            head,
                            operand_field,
                        },
                    ) => {
                        let head_ops = self.lower_expr(op_rule.rule, *head)?;
                        prefix.push(PackratPrattPrefix {
                            bp: p,
                            node_kind,
                            operand_field: *operand_field,
                            head_ops,
                        });
                    }
                    (
                        TierKind::Postfix,
                        OpForm::Postfix {
                            operand_field,
                            suffix,
                        },
                    ) => {
                        let op_ops = self.lower_expr(op_rule.rule, *suffix)?;
                        led.push(PackratPrattLed {
                            lbp: p,
                            rbp: p + 1,
                            tier_id,
                            nonassoc: false,
                            kind: PrattLedKind::Postfix,
                            node_kind,
                            lhs_field: *operand_field,
                            op_ops,
                            rhs_field: FieldId::NONE,
                            mid_field: FieldId::NONE,
                            second_ops: Vec::new(),
                        });
                    }
                    (
                        TierKind::Infix(assoc),
                        OpForm::Binary {
                            lhs_field,
                            op,
                            rhs_field,
                        },
                    ) => {
                        let (lbp, rbp, nonassoc) = infix_bp(p, assoc);
                        let op_ops = self.lower_expr(op_rule.rule, *op)?;
                        led.push(PackratPrattLed {
                            lbp,
                            rbp,
                            tier_id,
                            nonassoc,
                            kind: PrattLedKind::Binary,
                            node_kind,
                            lhs_field: *lhs_field,
                            op_ops,
                            rhs_field: *rhs_field,
                            mid_field: FieldId::NONE,
                            second_ops: Vec::new(),
                        });
                    }
                    (
                        TierKind::Infix(assoc),
                        OpForm::Ternary {
                            test_field,
                            first,
                            mid_field,
                            second,
                            rhs_field,
                        },
                    ) => {
                        let (lbp, rbp, nonassoc) = infix_bp(p, assoc);
                        let op_ops = self.lower_expr(op_rule.rule, *first)?;
                        let second_ops = self.lower_expr(op_rule.rule, *second)?;
                        led.push(PackratPrattLed {
                            lbp,
                            rbp,
                            tier_id,
                            nonassoc,
                            kind: PrattLedKind::Ternary,
                            node_kind,
                            lhs_field: *test_field,
                            op_ops,
                            rhs_field: *rhs_field,
                            mid_field: *mid_field,
                            second_ops,
                        });
                    }
                    _ => {
                        self.diags.push(
                            Diagnostic::error(
                                "E_PACKRAT_INVALID_OP_FORM",
                                format!(
                                    "mismatched operator tier kind {:?} and arm form in rule `{}`",
                                    tier.kind,
                                    self.rule_name(op_rule.rule)
                                ),
                            )
                            .with_label(arm.span, "mismatched operator arm here"),
                        );
                        return None;
                    }
                }
            }
        }

        let max_bp = prefix
            .iter()
            .map(|p| p.bp)
            .chain(led.iter().map(|l| l.rbp))
            .max()
            .unwrap_or(0);

        Some(PackratPrattPlan {
            rule: op_rule.rule,
            max_bp,
            atoms,
            prefix,
            led,
        })
    }

    fn is_enum_rule(&self, rule_id: RuleId) -> bool {
        self.schema
            .rule_to_type
            .get(rule_id.index())
            .and_then(|opt| *opt)
            .and_then(|type_id| self.schema.types.get(type_id))
            .is_some_and(|ty| matches!(ty, TypeDef::Enum(_)))
    }

    fn op_arm_node_kind(
        &mut self,
        op_id: OpRuleId,
        tier_idx: usize,
        arm_idx: usize,
        rule_id: RuleId,
        arm_span: Span,
    ) -> Option<NodeKindId> {
        let recipe_kind = self
            .trees
            .op_arm_recipes
            .get(op_id.index())
            .and_then(|tiers| tiers.get(tier_idx))
            .and_then(|arms| arms.get(arm_idx))
            .and_then(|recipe| match recipe {
                TreeRecipe::Construct { kind, .. } => Some(*kind),
                TreeRecipe::Transparent { .. } => None,
            });
        let resolved = recipe_kind.or_else(|| self.trees.rule_node_kind(rule_id));
        if resolved.is_none() {
            self.diags.push(
                Diagnostic::error(
                    "E_PACKRAT_MISSING_NODE_KIND",
                    format!(
                        "missing node kind for operator tier {} arm {} in rule `{}`",
                        tier_idx,
                        arm_idx,
                        self.rule_name(rule_id)
                    ),
                )
                .with_label(arm_span, "operator arm here"),
            );
        }
        resolved
    }

    fn rule_name(&self, rule_id: RuleId) -> &str {
        self.hir
            .rules
            .get(rule_id)
            .map_or("<invalid>", |r| r.name.as_str())
    }

    fn rule_span(&self, rule_id: RuleId) -> Span {
        self.hir
            .rules
            .get(rule_id)
            .map_or_else(Span::dummy, |r| r.span)
    }
}

fn extract_exact_seq(hir: &Hir, expr_id: ExprId, out: &mut Vec<FlatAtom>) -> bool {
    let Some(expr) = hir.exprs.get(expr_id) else {
        return false;
    };
    match &expr.kind {
        ExprKind::Empty => true,
        ExprKind::Term(tid) => {
            out.push(FlatAtom::Term(*tid));
            true
        }
        ExprKind::Rule(rid) => {
            out.push(FlatAtom::Rule(*rid));
            true
        }
        ExprKind::Label { body, .. } => extract_exact_seq(hir, *body, out),
        ExprKind::Seq(items) => items.iter().all(|&item| extract_exact_seq(hir, item, out)),
        ExprKind::Alt(_)
        | ExprKind::Repeat { .. }
        | ExprKind::And(_)
        | ExprKind::Not(_)
        | ExprKind::Adjacent => false,
    }
}

fn extract_leading_seq(hir: &Hir, expr_id: ExprId, out: &mut Vec<FlatAtom>) -> bool {
    let Some(expr) = hir.exprs.get(expr_id) else {
        return false;
    };
    match &expr.kind {
        ExprKind::Empty => true,
        ExprKind::Term(tid) => {
            out.push(FlatAtom::Term(*tid));
            true
        }
        ExprKind::Rule(rid) => {
            out.push(FlatAtom::Rule(*rid));
            true
        }
        ExprKind::Label { body, .. } => extract_leading_seq(hir, *body, out),
        ExprKind::Seq(items) => {
            for &item in items {
                if !extract_leading_seq(hir, item, out) {
                    return false;
                }
            }
            true
        }
        ExprKind::Repeat { body, min, .. } => {
            if *min >= 1 {
                let _ = extract_leading_seq(hir, *body, out);
            }
            false
        }
        ExprKind::Alt(_) | ExprKind::And(_) | ExprKind::Not(_) | ExprKind::Adjacent => false,
    }
}

fn expr_unconditionally_nullable(
    hir: &Hir,
    expr_id: ExprId,
    visiting: &mut FxHashSet<RuleId>,
) -> bool {
    let Some(expr) = hir.exprs.get(expr_id) else {
        return false;
    };
    match &expr.kind {
        ExprKind::Empty => true,
        ExprKind::Term(_) | ExprKind::And(_) | ExprKind::Not(_) | ExprKind::Adjacent => false,
        ExprKind::Rule(rid) => {
            if !visiting.insert(*rid) {
                return false;
            }
            let res = match hir.rules[*rid].body {
                RuleBody::Ebnf(e) => expr_unconditionally_nullable(hir, e, visiting),
                RuleBody::Operators(op_id) => hir.op_rules[op_id]
                    .atoms
                    .iter()
                    .any(|a| expr_unconditionally_nullable(hir, a.expr, visiting)),
            };
            visiting.remove(rid);
            res
        }
        ExprKind::Seq(items) => items
            .iter()
            .all(|&it| expr_unconditionally_nullable(hir, it, visiting)),
        ExprKind::Alt(arms) => arms
            .iter()
            .any(|a| expr_unconditionally_nullable(hir, a.expr, visiting)),
        ExprKind::Repeat { body, min, .. } => {
            *min == 0 || expr_unconditionally_nullable(hir, *body, visiting)
        }
        ExprKind::Label { body, .. } => expr_unconditionally_nullable(hir, *body, visiting),
    }
}

fn wrap_node(kind: NodeKindId, inner: Vec<PackratOp>) -> Vec<PackratOp> {
    let mut ops = Vec::with_capacity(inner.len() + 2);
    ops.push(PackratOp::StartNode(kind));
    ops.extend(inner);
    ops.push(PackratOp::FinishNode);
    ops
}

fn infix_bp(p: u8, assoc: Associativity) -> (u8, u8, bool) {
    match assoc {
        Associativity::Left => (p, p + 1, false),
        Associativity::Right => (p, p, false),
        Associativity::Nonassoc => (p, p + 1, true),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::analysis::compute_facts;
    use crate::hir::lower_grammar;
    use crate::plan::{EngineKind, EnginePlan};
    use crate::schema::infer_schema;
    use crate::span::MemorySourceProvider;

    fn compile_packrat(src: &str) -> Result<PackratPlan, Diagnostics> {
        let provider = MemorySourceProvider::new();
        let hir = lower_grammar("test", "test.ehwaz", src, &provider)
            .unwrap_or_else(|(_, d)| panic!("HIR failed: {d:?}"));
        let facts = compute_facts(&hir);
        let (schema, trees) = infer_schema(&hir).unwrap_or_else(|d| panic!("schema failed: {d:?}"));
        build_packrat_plan(&hir, &facts, &schema, &trees)
    }

    #[test]
    fn rejects_direct_and_indirect_left_recursion() {
        let direct = r#"
            use std.ws.WHITESPACE
            skip WHITESPACE
            start expr = expr "+" "1" | "1" ;
        "#;
        let diags = compile_packrat(direct).expect_err("direct left recursion must fail");
        assert!(diags.errors().any(|d| d.code == "E_PACKRAT_LEFT_RECURSION"));

        let indirect = r#"
            use std.ws.WHITESPACE
            skip WHITESPACE
            start a = b "x" | "z" ;
            b = a "y" | "w" ;
        "#;
        let diags2 = compile_packrat(indirect).expect_err("indirect left recursion must fail");
        assert!(
            diags2
                .errors()
                .any(|d| d.code == "E_PACKRAT_LEFT_RECURSION")
        );
    }

    #[test]
    fn allows_left_recursive_op_rule_tiers_and_checks_binding_powers() {
        let src = r#"
            use std.num.UINT
            use std.ws.WHITESPACE
            skip WHITESPACE

            start expr = val:UINT -> Int
                       > right lhs:expr "^" rhs:expr -> Pow
                       > prefix "-" operand:expr -> Neg
                       > left lhs:expr "*" rhs:expr -> Mul
                       > nonassoc lhs:expr "<" rhs:expr -> Lt
                       > right c:expr "?" t:expr ":" e:expr -> Cond ;
        "#;
        let compiled = crate::compile_source(
            "test",
            "test.ehwaz",
            src,
            EngineKind::Packrat,
            &MemorySourceProvider::new(),
        )
        .expect("OpRule should compile cleanly");
        let EnginePlan::Packrat(plan) = compiled.engine else {
            panic!("expected Packrat plan");
        };
        assert!(plan.warnings.is_empty());
        assert_eq!(plan.pratt.len(), 1);
        let pratt = &plan.pratt[OpRuleId::from_index(0)];
        assert_eq!(pratt.prefix.len(), 1);
        assert_eq!(pratt.prefix[0].bp, 4);
        assert_eq!(pratt.led.len(), 4);
        // Pow (tier 0 => p=5): Right => (5, 5, false)
        assert_eq!(
            (pratt.led[0].lbp, pratt.led[0].rbp, pratt.led[0].nonassoc),
            (5, 5, false)
        );
        // Mul (tier 2 => p=3): Left => (3, 4, false)
        assert_eq!(
            (pratt.led[1].lbp, pratt.led[1].rbp, pratt.led[1].nonassoc),
            (3, 4, false)
        );
        // Lt (tier 3 => p=2): Nonassoc => (2, 3, true)
        assert_eq!(
            (pratt.led[2].lbp, pratt.led[2].rbp, pratt.led[2].nonassoc),
            (2, 3, true)
        );
        // Cond (tier 4 => p=1): Right => (1, 1, false)
        assert_eq!(
            (pratt.led[3].lbp, pratt.led[3].rbp, pratt.led[3].nonassoc),
            (1, 1, false)
        );
        assert_eq!(pratt.max_bp, 5);
    }

    #[test]
    fn emits_shadowed_arm_warnings_without_failing_compilation() {
        let nullable_src = r#"
            use std.ws.WHITESPACE
            skip WHITESPACE
            start entry = "a"? | "b" ;
        "#;
        let plan = compile_packrat(nullable_src).expect("warnings must not fail compilation");
        assert!(
            plan.warnings
                .warnings()
                .any(|d| d.code == "W_PEG_SHADOWED_ARM"),
            "expected W_PEG_SHADOWED_ARM for nullable earlier arm"
        );

        let prefix_src = r#"
            use std.ascii.IDENT
            use std.ws.WHITESPACE
            skip WHITESPACE
            start expr = IDENT
                       | IDENT "(" expr ")" ;
        "#;
        let plan2 = compile_packrat(prefix_src).expect("warnings must not fail compilation");
        let w: Vec<_> = plan2
            .warnings
            .warnings()
            .filter(|d| d.code == "W_PEG_SHADOWED_ARM")
            .collect();
        assert_eq!(w.len(), 1, "expected 1 prefix shadowed warning: {w:?}");
        assert!(w[0].labels.iter().any(|l| l.primary));
        assert!(w[0].labels.iter().any(|l| !l.primary));

        // OpRule::atoms prefix shadowing
        let op_prefix_src = r#"
            use std.ascii.IDENT
            use std.ws.WHITESPACE
            skip WHITESPACE
            start expr = IDENT -> Var
                       | IDENT "(" inner:expr ")" -> Call
                       > left lhs:expr "+" rhs:expr -> Add ;
        "#;
        let plan3 = compile_packrat(op_prefix_src).expect("warnings must not fail compilation");
        assert!(
            plan3
                .warnings
                .warnings()
                .any(|d| d.code == "W_PEG_SHADOWED_ARM"),
            "expected W_PEG_SHADOWED_ARM in OpRule::atoms"
        );

        // Non-shadowed longest-first order must NOT warn
        let longest_first_src = r#"
            use std.ascii.IDENT
            use std.ws.WHITESPACE
            skip WHITESPACE
            start expr = IDENT "(" inner:expr ")" -> Call
                       | IDENT -> Var ;
        "#;
        let plan4 = compile_packrat(longest_first_src).expect("compiles cleanly");
        assert!(
            !plan4
                .warnings
                .warnings()
                .any(|d| d.code == "W_PEG_SHADOWED_ARM")
        );
    }

    #[test]
    fn reports_unproductive_unreachable_and_too_many_tiers() {
        let src = r#"
            use std.ws.WHITESPACE
            skip WHITESPACE
            start entry = bad ;
            bad = "a" bad ;
            dead = "x" ;
        "#;
        let diags = compile_packrat(src).expect_err("unproductive rule must error");
        assert!(diags.errors().any(|d| d.code == "E_GRAMMAR_UNPRODUCTIVE"));
        assert!(diags.warnings().any(|d| d.code == "W_GRAMMAR_UNREACHABLE"));

        // > 254 tiers
        let mut many_tiers = String::from(
            "use std.num.UINT\nuse std.ws.WHITESPACE\nskip WHITESPACE\nstart expr = UINT -> Int\n",
        );
        for i in 0..255 {
            many_tiers.push_str(&format!(" > left lhs:expr \"op{i}\" rhs:expr -> Op{i}\n"));
        }
        many_tiers.push(';');
        let diags2 = compile_packrat(&many_tiers).expect_err("too many tiers must error");
        assert!(
            diags2
                .errors()
                .any(|d| d.code == "E_PACKRAT_TOO_MANY_TIERS")
        );
    }
}
