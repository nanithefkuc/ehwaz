use crate::analysis::{DecisionAnalysis, GrammarFacts, LlAnalysis, OpRuleAnalysis};
use crate::arena::{Arena, DecisionId, ExprId, FieldId, Idx, NodeKindId, OpRuleId, RuleId};
use crate::diagnostic::{Diagnostic, Diagnostics};
use crate::hir::{
    Associativity, ExprKind, Hir, OpForm, OpRule, Rule, RuleBody, RuleVisibility, TierKind,
};
use crate::plan::{
    LlArm, LlDecision, LlOp, LlRulePlan, PrattAtom, PrattLed, PrattLedKind, PrattPlan, PrattPrefix,
    PredictivePlan,
};
use crate::schema::{Schema, TreePlan, TreeRecipe, TypeDef};
use crate::span::Span;

pub fn build_ll_plan(
    hir: &Hir,
    facts: &GrammarFacts,
    ll: &LlAnalysis,
    schema: &Schema,
    trees: &TreePlan,
) -> Result<PredictivePlan, Diagnostics> {
    let _ = facts;
    LlBuilder::new(hir, ll, schema, trees).build()
}

struct LlBuilder<'a> {
    hir: &'a Hir,
    ll: &'a LlAnalysis,
    schema: &'a Schema,
    trees: &'a TreePlan,
    diags: Diagnostics,
}

impl<'a> LlBuilder<'a> {
    fn new(hir: &'a Hir, ll: &'a LlAnalysis, schema: &'a Schema, trees: &'a TreePlan) -> Self {
        Self {
            hir,
            ll,
            schema,
            trees,
            diags: Diagnostics::new(),
        }
    }

    fn build(mut self) -> Result<PredictivePlan, Diagnostics> {
        let mut rules = Arena::with_capacity(self.hir.rules.len());
        for (rule_id, rule) in self.hir.rules.iter() {
            let plan = match rule.body {
                RuleBody::Ebnf(root_expr) => self.lower_ebnf_rule(rule_id, rule, root_expr),
                RuleBody::Operators(op_id) => {
                    if self.hir.op_rules.get(op_id).is_none() {
                        self.diags.push(
                            Diagnostic::error(
                                "E_LL_INVALID_OP_RULE",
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
                        Some(LlRulePlan {
                            rule: rule_id,
                            node_kind: None,
                            body: vec![LlOp::Pratt(op_id)],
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

        let mut decisions = Arena::with_capacity(self.ll.decisions.len());
        for (_id, dec) in self.ll.decisions.iter() {
            decisions.alloc(LlDecision {
                owner: dec.owner,
                k: dec.k,
                kind: dec.kind,
                arms: dec.arms.clone(),
                expected_first: dec.expected_first.clone(),
            });
        }

        Ok(PredictivePlan {
            start: self.hir.start_rule,
            max_k: self.ll.max_k,
            rules,
            decisions,
            pratt,
        })
    }

    fn lower_ebnf_rule(
        &mut self,
        rule_id: RuleId,
        rule: &Rule,
        root_expr: ExprId,
    ) -> Option<LlRulePlan> {
        if rule.visibility == RuleVisibility::Inline {
            let body = self.lower_expr(rule_id, root_expr)?;
            return Some(LlRulePlan {
                rule: rule_id,
                node_kind: None,
                body,
            });
        }

        if let Some(nk) = self.trees.rule_node_kind(rule_id) {
            let inner = self.lower_expr(rule_id, root_expr)?;
            return Some(LlRulePlan {
                rule: rule_id,
                node_kind: Some(nk),
                body: wrap_node(nk, inner),
            });
        }

        if self.is_enum_rule(rule_id)
            && let Some(expr) = self.hir.exprs.get(root_expr)
            && let ExprKind::Alt(arms) = &expr.kind
        {
            let decision = self.lookup_decision(rule_id, root_expr)?;
            let dec_analysis = self.lookup_decision_analysis(rule_id, decision, root_expr)?;
            if dec_analysis.arms.len() != arms.len() {
                self.diags.push(
                    Diagnostic::error(
                        "E_LL_DECISION_ARM_MISMATCH",
                        format!(
                            "decision {} has {} lookahead arms, expected {} for enum rule `{}`",
                            decision.index(),
                            dec_analysis.arms.len(),
                            arms.len(),
                            rule.name
                        ),
                    )
                    .with_label(expr.span, "enum alternatives here"),
                );
                return None;
            }

            let mut ll_arms = Vec::with_capacity(arms.len());
            for (i, arm) in arms.iter().enumerate() {
                let lookahead = dec_analysis.arms[i].clone();
                let arm_ops = self.lower_expr(rule_id, arm.expr)?;
                let ops = match self.trees.variant_node_kind(rule_id, i) {
                    Some(nk) => wrap_node(nk, arm_ops),
                    None => arm_ops,
                };
                ll_arms.push(LlArm { lookahead, ops });
            }

            return Some(LlRulePlan {
                rule: rule_id,
                node_kind: None,
                body: vec![LlOp::Choice {
                    decision,
                    arms: ll_arms,
                }],
            });
        }

        let body = self.lower_expr(rule_id, root_expr)?;
        Some(LlRulePlan {
            rule: rule_id,
            node_kind: None,
            body,
        })
    }

    fn lower_expr(&mut self, rule_id: RuleId, expr_id: ExprId) -> Option<Vec<LlOp>> {
        let mut ops = Vec::new();
        self.lower_expr_into(rule_id, expr_id, &mut ops)?;
        Some(ops)
    }

    fn lower_expr_into(
        &mut self,
        rule_id: RuleId,
        expr_id: ExprId,
        out: &mut Vec<LlOp>,
    ) -> Option<()> {
        let Some(expr) = self.hir.exprs.get(expr_id) else {
            self.diags.push(
                Diagnostic::error(
                    "E_LL_INVALID_EXPR",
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
                out.push(LlOp::Expect(*tid));
            }
            ExprKind::Rule(rid) => {
                out.push(LlOp::Call(*rid));
            }
            ExprKind::Seq(items) => {
                for &item in items {
                    self.lower_expr_into(rule_id, item, out)?;
                }
            }
            ExprKind::Alt(arms) => {
                let decision = self.lookup_decision(rule_id, expr_id)?;
                let dec_analysis = self.lookup_decision_analysis(rule_id, decision, expr_id)?;
                if dec_analysis.arms.len() != arms.len() {
                    self.diags.push(
                        Diagnostic::error(
                            "E_LL_DECISION_ARM_MISMATCH",
                            format!(
                                "decision {} has {} lookahead arms, expected {}",
                                decision.index(),
                                dec_analysis.arms.len(),
                                arms.len()
                            ),
                        )
                        .with_label(expr.span, "alternation here"),
                    );
                    return None;
                }

                let mut ll_arms = Vec::with_capacity(arms.len());
                for (i, arm) in arms.iter().enumerate() {
                    let lookahead = dec_analysis.arms[i].clone();
                    let ops = self.lower_expr(rule_id, arm.expr)?;
                    ll_arms.push(LlArm { lookahead, ops });
                }
                out.push(LlOp::Choice {
                    decision,
                    arms: ll_arms,
                });
            }
            ExprKind::Repeat { body, min, max } => {
                let decision = self.lookup_decision(rule_id, expr_id)?;
                let dec_analysis = self.lookup_decision_analysis(rule_id, decision, expr_id)?;
                let when = dec_analysis.arms.first().cloned().unwrap_or_default();
                let body_ops = self.lower_expr(rule_id, *body)?;
                if *min == 0 && *max == Some(1) {
                    out.push(LlOp::Optional {
                        decision,
                        when,
                        body: body_ops,
                    });
                } else {
                    out.push(LlOp::Repeat {
                        decision,
                        min: *min,
                        max: *max,
                        when,
                        body: body_ops,
                    });
                }
            }
            ExprKind::Label { field, body } => {
                let body_ops = self.lower_expr(rule_id, *body)?;
                out.push(LlOp::TagField {
                    field: *field,
                    body: body_ops,
                });
            }
            ExprKind::Adjacent => {
                out.push(LlOp::Adjacent);
            }
            ExprKind::And(body) => {
                if let Some(terms) = crate::analysis::ll_k::extract_ll_pred_terms(self.hir, *body) {
                    out.push(LlOp::AndTerms(terms));
                } else {
                    self.diags.push(
                        Diagnostic::error(
                            "E_ENGINE_UNSUPPORTED_FEATURE",
                            "general PEG lookahead predicates (`&`, `!`) are only supported by the `packrat` engine",
                        )
                        .with_label(
                            expr.span,
                            "unsupported in LL engine; use `--engine packrat`",
                        ),
                    );
                    return None;
                }
            }
            ExprKind::Not(body) => {
                if let Some(terms) = crate::analysis::ll_k::extract_ll_pred_terms(self.hir, *body) {
                    out.push(LlOp::NotTerms(terms));
                } else {
                    self.diags.push(
                        Diagnostic::error(
                            "E_ENGINE_UNSUPPORTED_FEATURE",
                            "general PEG lookahead predicates (`&`, `!`) are only supported by the `packrat` engine",
                        )
                        .with_label(
                            expr.span,
                            "unsupported in LL engine; use `--engine packrat`",
                        ),
                    );
                    return None;
                }
            }
        }
        Some(())
    }

    fn lower_pratt_rule(&mut self, op_id: OpRuleId, op_rule: &OpRule) -> Option<PrattPlan> {
        let op_analysis = self.lookup_op_analysis(op_id, op_rule.rule)?;

        if op_analysis.atoms.len() != op_rule.atoms.len() {
            self.diags.push(
                Diagnostic::error(
                    "E_LL_OP_ATOM_MISMATCH",
                    format!(
                        "operator rule `{}` has {} atoms but analysis has {}",
                        self.rule_name(op_rule.rule),
                        op_rule.atoms.len(),
                        op_analysis.atoms.len()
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
            atoms.push(PrattAtom {
                lookahead_k: op_analysis.nud_k,
                lookahead: op_analysis.atoms[i].clone(),
                variant_node,
                ops,
            });
        }

        let tier_count = op_rule.tiers.len();
        if tier_count >= u8::MAX as usize {
            self.diags.push(
                Diagnostic::error(
                    "E_LL_TOO_MANY_TIERS",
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

        if op_analysis.tiers.len() != tier_count {
            self.diags.push(
                Diagnostic::error(
                    "E_LL_OP_TIER_MISMATCH",
                    format!(
                        "operator rule `{}` has {} tiers but analysis has {}",
                        self.rule_name(op_rule.rule),
                        tier_count,
                        op_analysis.tiers.len()
                    ),
                )
                .with_label(self.rule_span(op_rule.rule), "operator rule defined here"),
            );
            return None;
        }

        let mut prefix = Vec::new();
        let mut led = Vec::new();

        for (t, tier) in op_rule.tiers.iter().enumerate() {
            if op_analysis.tiers[t].len() != tier.arms.len() {
                self.diags.push(
                    Diagnostic::error(
                        "E_LL_OP_ARM_MISMATCH",
                        format!(
                            "operator rule `{}` tier {} has {} arms but analysis has {}",
                            self.rule_name(op_rule.rule),
                            t,
                            tier.arms.len(),
                            op_analysis.tiers[t].len()
                        ),
                    )
                    .with_label(tier.span, "tier defined here"),
                );
                return None;
            }

            let p = (tier_count - t) as u8;
            let tier_id = t as u16;

            for (a, arm) in tier.arms.iter().enumerate() {
                let arm_la = &op_analysis.tiers[t][a];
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
                        prefix.push(PrattPrefix {
                            bp: p,
                            lookahead_k: arm_la.k,
                            lookahead: arm_la.lookahead.clone(),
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
                        led.push(PrattLed {
                            lbp: p,
                            rbp: p + 1,
                            tier_id,
                            nonassoc: false,
                            kind: PrattLedKind::Postfix,
                            lookahead_k: arm_la.k,
                            lookahead: arm_la.lookahead.clone(),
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
                        led.push(PrattLed {
                            lbp,
                            rbp,
                            tier_id,
                            nonassoc,
                            kind: PrattLedKind::Binary,
                            lookahead_k: arm_la.k,
                            lookahead: arm_la.lookahead.clone(),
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
                        led.push(PrattLed {
                            lbp,
                            rbp,
                            tier_id,
                            nonassoc,
                            kind: PrattLedKind::Ternary,
                            lookahead_k: arm_la.k,
                            lookahead: arm_la.lookahead.clone(),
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
                                "E_LL_INVALID_OP_FORM",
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

        Some(PrattPlan {
            rule: op_rule.rule,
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
                    "E_LL_MISSING_NODE_KIND",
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

    fn lookup_op_analysis(
        &mut self,
        op_id: OpRuleId,
        rule_id: RuleId,
    ) -> Option<&'a OpRuleAnalysis> {
        if let Some(Some(analysis)) = self.ll.op_rules.get(op_id.index()) {
            return Some(analysis);
        }
        self.diags.push(
            Diagnostic::error(
                "E_LL_MISSING_OP_ANALYSIS",
                format!(
                    "missing LL analysis for operator rule `{}`",
                    self.rule_name(rule_id)
                ),
            )
            .with_label(self.rule_span(rule_id), "operator rule here"),
        );
        None
    }

    fn lookup_decision(&mut self, rule_id: RuleId, expr_id: ExprId) -> Option<DecisionId> {
        if let Some(&id) = self.ll.expr_to_decision.get(&expr_id) {
            return Some(id);
        }
        self.diags.push(
            Diagnostic::error(
                "E_LL_MISSING_DECISION",
                format!(
                    "missing LL decision for expression {} in rule `{}`",
                    expr_id.index(),
                    self.rule_name(rule_id)
                ),
            )
            .with_label(self.expr_span(rule_id, expr_id), "decision point here"),
        );
        None
    }

    fn lookup_decision_analysis(
        &mut self,
        rule_id: RuleId,
        decision: DecisionId,
        expr_id: ExprId,
    ) -> Option<&'a DecisionAnalysis> {
        if let Some(info) = self.ll.decisions.get(decision) {
            return Some(info);
        }
        self.diags.push(
            Diagnostic::error(
                "E_LL_INVALID_DECISION",
                format!(
                    "invalid decision id {} in rule `{}`",
                    decision.index(),
                    self.rule_name(rule_id)
                ),
            )
            .with_label(self.expr_span(rule_id, expr_id), "decision point here"),
        );
        None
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

    fn expr_span(&self, rule_id: RuleId, expr_id: ExprId) -> Span {
        self.hir
            .exprs
            .get(expr_id)
            .map_or_else(|| self.rule_span(rule_id), |e| e.span)
    }
}

fn wrap_node(kind: NodeKindId, inner: Vec<LlOp>) -> Vec<LlOp> {
    let mut ops = Vec::with_capacity(inner.len() + 2);
    ops.push(LlOp::StartNode(kind));
    ops.extend(inner);
    ops.push(LlOp::FinishNode);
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
    use crate::analysis::OpArmLookahead;
    use crate::arena::TermId;
    use crate::hir::{
        AltArm, Expr, OpArm, OpTier, RegexFlags, Terminal, TerminalKind, TokenChannel,
    };
    use crate::plan::{DecisionKind, LookaheadSym};
    use crate::schema::{
        Cardinality, EnumDef, FieldType, NodeKindInfo, NodeOrigin, SchemaField, StructDef,
        VariantDef, VariantKind,
    };
    use crate::span::SourceMap;
    use fixedbitset::FixedBitSet;

    fn add_term(hir: &mut Hir, name: &str, lit: &str) -> TermId {
        hir.terminals.alloc_with(|id| Terminal {
            id,
            name: name.to_string(),
            display: format!("`{lit}`"),
            kind: TerminalKind::Literal(lit.to_string()),
            priority: 1,
            channel: TokenChannel::Normal,
            anonymous: false,
            span: Span::dummy(),
        })
    }

    fn alloc_expr(hir: &mut Hir, kind: ExprKind) -> ExprId {
        hir.exprs.alloc(Expr {
            kind,
            span: Span::dummy(),
        })
    }

    fn alloc_node_kind(schema: &mut Schema, name: &str, origin: NodeOrigin) -> NodeKindId {
        schema.node_kinds.alloc_with(|id| NodeKindInfo {
            id,
            name: name.to_string(),
            origin,
        })
    }

    fn empty_facts(num_rules: usize, num_terms: usize) -> GrammarFacts {
        let bit_len = num_terms + 1;
        GrammarFacts {
            nullable: FixedBitSet::with_capacity(num_rules),
            productive: FixedBitSet::with_capacity(num_rules),
            reachable: FixedBitSet::with_capacity(num_rules),
            first1: vec![FixedBitSet::with_capacity(bit_len); num_rules],
            follow1: vec![FixedBitSet::with_capacity(bit_len); num_rules],
            eof_bit: num_terms,
            left_recursive_cycles: Vec::new(),
        }
    }

    fn alloc_decision(
        ll: &mut LlAnalysis,
        owner: RuleId,
        expr: ExprId,
        kind: DecisionKind,
        k: u8,
        arms: Vec<Vec<Vec<LookaheadSym>>>,
        expected_first: Vec<LookaheadSym>,
    ) -> DecisionId {
        let id = ll.decisions.alloc_with(|id| DecisionAnalysis {
            id,
            expr,
            owner,
            kind,
            k,
            arms,
            expected_first,
        });
        ll.expr_to_decision.insert(expr, id);
        id
    }

    #[test]
    fn lowers_ebnf_struct_inline_and_nested_decisions() {
        let mut hir = Hir::new("ebnf", SourceMap::new());
        let kw_let = add_term(&mut hir, "LET", "let");
        let ident = add_term(&mut hir, "IDENT", "id");
        let eq = add_term(&mut hir, "EQ", "=");
        let semi = add_term(&mut hir, "SEMI", ";");
        let comma = add_term(&mut hir, "COMMA", ",");
        let int_tok = add_term(&mut hir, "INT", "0");

        let f_name = hir.intern_field("name");
        let f_init = hir.intern_field("init");
        let f_extra = hir.intern_field("extra");

        let atom_id = RuleId::from_index(0);
        let inline_id = RuleId::from_index(1);
        let stmt_id = RuleId::from_index(2);

        // atom = INT | IDENT ;
        let e_int = alloc_expr(&mut hir, ExprKind::Term(int_tok));
        let e_ident_atom = alloc_expr(&mut hir, ExprKind::Term(ident));
        let e_atom = alloc_expr(
            &mut hir,
            ExprKind::Alt(vec![
                AltArm {
                    expr: e_int,
                    variant: None,
                    disambig: crate::hir::ArmDisambig::default(),
                    span: Span::dummy(),
                },
                AltArm {
                    expr: e_ident_atom,
                    variant: None,
                    disambig: crate::hir::ArmDisambig::default(),
                    span: Span::dummy(),
                },
            ]),
        );

        // inline comma_items = ("," extra:atom)+ ;
        let e_comma = alloc_expr(&mut hir, ExprKind::Term(comma));
        let e_call_atom_extra = alloc_expr(&mut hir, ExprKind::Rule(atom_id));
        let e_lbl_extra = alloc_expr(
            &mut hir,
            ExprKind::Label {
                field: f_extra,
                body: e_call_atom_extra,
            },
        );
        let e_comma_seq = alloc_expr(&mut hir, ExprKind::Seq(vec![e_comma, e_lbl_extra]));
        let e_plus = alloc_expr(
            &mut hir,
            ExprKind::Repeat {
                body: e_comma_seq,
                min: 1,
                max: None,
            },
        );

        // stmt = "let" name:IDENT ("=" init:atom)? comma_items? empty ";" ;
        let e_let = alloc_expr(&mut hir, ExprKind::Term(kw_let));
        let e_ident = alloc_expr(&mut hir, ExprKind::Term(ident));
        let e_lbl_name = alloc_expr(
            &mut hir,
            ExprKind::Label {
                field: f_name,
                body: e_ident,
            },
        );
        let e_eq = alloc_expr(&mut hir, ExprKind::Term(eq));
        let e_call_atom_init = alloc_expr(&mut hir, ExprKind::Rule(atom_id));
        let e_lbl_init = alloc_expr(
            &mut hir,
            ExprKind::Label {
                field: f_init,
                body: e_call_atom_init,
            },
        );
        let e_opt_init_body = alloc_expr(&mut hir, ExprKind::Seq(vec![e_eq, e_lbl_init]));
        let e_opt_init = alloc_expr(
            &mut hir,
            ExprKind::Repeat {
                body: e_opt_init_body,
                min: 0,
                max: Some(1),
            },
        );
        let e_call_inline = alloc_expr(&mut hir, ExprKind::Rule(inline_id));
        let e_opt_inline = alloc_expr(
            &mut hir,
            ExprKind::Repeat {
                body: e_call_inline,
                min: 0,
                max: Some(1),
            },
        );
        let e_empty = alloc_expr(&mut hir, ExprKind::Empty);
        let e_semi = alloc_expr(&mut hir, ExprKind::Term(semi));
        let e_stmt = alloc_expr(
            &mut hir,
            ExprKind::Seq(vec![
                e_let,
                e_lbl_name,
                e_opt_init,
                e_opt_inline,
                e_empty,
                e_semi,
            ]),
        );

        hir.rules.alloc(Rule {
            id: atom_id,
            name: "atom".to_string(),
            visibility: RuleVisibility::Normal,
            body: RuleBody::Ebnf(e_atom),
            single_arm_disambig: crate::hir::ArmDisambig::default(),
            span: Span::dummy(),
        });
        hir.rules.alloc(Rule {
            id: inline_id,
            name: "comma_items".to_string(),
            visibility: RuleVisibility::Inline,
            body: RuleBody::Ebnf(e_plus),
            single_arm_disambig: crate::hir::ArmDisambig::default(),
            span: Span::dummy(),
        });
        hir.rules.alloc(Rule {
            id: stmt_id,
            name: "stmt".to_string(),
            visibility: RuleVisibility::Normal,
            body: RuleBody::Ebnf(e_stmt),
            single_arm_disambig: crate::hir::ArmDisambig::default(),
            span: Span::dummy(),
        });
        hir.start_rule = stmt_id;

        let mut schema = Schema::default();
        let nk_atom = alloc_node_kind(&mut schema, "Atom", NodeOrigin::Rule(atom_id));
        let nk_stmt = alloc_node_kind(&mut schema, "Stmt", NodeOrigin::Rule(stmt_id));
        let ty_atom = schema.types.alloc(TypeDef::Struct(StructDef {
            name: "Atom".to_string(),
            rule: atom_id,
            node_kind: nk_atom,
            fields: vec![],
        }));
        let ty_stmt = schema.types.alloc(TypeDef::Struct(StructDef {
            name: "Stmt".to_string(),
            rule: stmt_id,
            node_kind: nk_stmt,
            fields: vec![SchemaField {
                field_id: f_name,
                name: "name".to_string(),
                ty: FieldType::Token,
                cardinality: Cardinality::One,
                span: Span::dummy(),
            }],
        }));
        schema.rule_to_type = vec![Some(ty_atom), None, Some(ty_stmt)];
        schema.rule_to_node_kind = vec![Some(nk_atom), None, Some(nk_stmt)];

        let trees = TreePlan {
            rule_recipes: vec![
                TreeRecipe::Construct {
                    kind: nk_atom,
                    slots: vec![],
                },
                TreeRecipe::transparent(),
                TreeRecipe::Construct {
                    kind: nk_stmt,
                    slots: vec![],
                },
            ],
            ..Default::default()
        };

        let mut ll = LlAnalysis {
            max_k: 2,
            ..Default::default()
        };
        let dec_atom = alloc_decision(
            &mut ll,
            atom_id,
            e_atom,
            DecisionKind::Alternative,
            1,
            vec![
                vec![vec![LookaheadSym::Term(int_tok)]],
                vec![vec![LookaheadSym::Term(ident)]],
            ],
            vec![LookaheadSym::Term(int_tok), LookaheadSym::Term(ident)],
        );
        let dec_plus = alloc_decision(
            &mut ll,
            inline_id,
            e_plus,
            DecisionKind::Repeat,
            1,
            vec![
                vec![vec![LookaheadSym::Term(comma)]],
                vec![vec![LookaheadSym::Term(semi)]],
            ],
            vec![LookaheadSym::Term(comma)],
        );
        let dec_opt_init = alloc_decision(
            &mut ll,
            stmt_id,
            e_opt_init,
            DecisionKind::Optional,
            1,
            vec![
                vec![vec![LookaheadSym::Term(eq)]],
                vec![
                    vec![LookaheadSym::Term(comma)],
                    vec![LookaheadSym::Term(semi)],
                ],
            ],
            vec![LookaheadSym::Term(eq)],
        );
        let dec_opt_inline = alloc_decision(
            &mut ll,
            stmt_id,
            e_opt_inline,
            DecisionKind::Optional,
            2,
            vec![
                vec![vec![LookaheadSym::Term(comma), LookaheadSym::Term(int_tok)]],
                vec![vec![LookaheadSym::Term(semi), LookaheadSym::Eof]],
            ],
            vec![LookaheadSym::Term(comma)],
        );

        let facts = empty_facts(hir.rules.len(), hir.terminals.len());
        let plan = build_ll_plan(&hir, &facts, &ll, &schema, &trees).expect("EBNF plan");

        assert_eq!(plan.start, stmt_id);
        assert_eq!(plan.max_k, 2);
        assert_eq!(plan.decisions.len(), 4);
        assert_eq!(plan.decisions[dec_opt_inline].k, 2);
        assert_eq!(
            plan.decisions[dec_opt_inline].expected_first,
            vec![LookaheadSym::Term(comma)]
        );

        // Inline rule: no StartNode / FinishNode.
        let inline_plan = plan.rules[inline_id].as_ref().expect("inline rule plan");
        assert_eq!(inline_plan.node_kind, None);
        assert_eq!(inline_plan.body.len(), 1);
        match &inline_plan.body[0] {
            LlOp::Repeat {
                decision,
                min,
                max,
                when,
                body,
            } => {
                assert_eq!(*decision, dec_plus);
                assert_eq!(*min, 1);
                assert_eq!(*max, None);
                assert_eq!(when, &vec![vec![LookaheadSym::Term(comma)]]);
                assert!(matches!(body[0], LlOp::Expect(t) if t == comma));
                assert!(matches!(
                    &body[1],
                    LlOp::TagField { field, body }
                        if *field == f_extra && matches!(body.as_slice(), [LlOp::Call(r)] if *r == atom_id)
                ));
            }
            other => panic!("expected Repeat, got {other:?}"),
        }

        // Struct rule stmt: wrapped in StartNode(nk_stmt) ... FinishNode, Empty omitted.
        let stmt_plan = plan.rules[stmt_id].as_ref().expect("stmt rule plan");
        assert_eq!(stmt_plan.node_kind, Some(nk_stmt));
        assert!(matches!(stmt_plan.body.first(), Some(LlOp::StartNode(nk)) if *nk == nk_stmt));
        assert!(matches!(stmt_plan.body.last(), Some(LlOp::FinishNode)));
        // StartNode, Expect(let), TagField(name), Optional(init), Optional(inline), Expect(semi), FinishNode
        assert_eq!(stmt_plan.body.len(), 7);
        assert!(matches!(stmt_plan.body[1], LlOp::Expect(t) if t == kw_let));
        assert!(matches!(
            &stmt_plan.body[2],
            LlOp::TagField { field, body }
                if *field == f_name && matches!(body.as_slice(), [LlOp::Expect(t)] if *t == ident)
        ));
        assert!(matches!(
            &stmt_plan.body[3],
            LlOp::Optional { decision, when, body }
                if *decision == dec_opt_init
                && when == &vec![vec![LookaheadSym::Term(eq)]]
                && body.len() == 2
        ));
        assert!(matches!(
            &stmt_plan.body[4],
            LlOp::Optional { decision, when, .. }
                if *decision == dec_opt_inline
                && when == &vec![vec![LookaheadSym::Term(comma), LookaheadSym::Term(int_tok)]]
        ));
        assert!(matches!(stmt_plan.body[5], LlOp::Expect(t) if t == semi));

        // Nested Alt inside Struct rule atom: StartNode(nk_atom), Choice, FinishNode.
        let atom_plan = plan.rules[atom_id].as_ref().expect("atom rule plan");
        assert_eq!(atom_plan.node_kind, Some(nk_atom));
        assert_eq!(atom_plan.body.len(), 3);
        assert!(matches!(atom_plan.body[0], LlOp::StartNode(nk) if nk == nk_atom));
        match &atom_plan.body[1] {
            LlOp::Choice { decision, arms } => {
                assert_eq!(*decision, dec_atom);
                assert_eq!(arms.len(), 2);
                assert_eq!(arms[0].lookahead, vec![vec![LookaheadSym::Term(int_tok)]]);
                assert!(matches!(arms[0].ops.as_slice(), [LlOp::Expect(t)] if *t == int_tok));
                assert_eq!(arms[1].lookahead, vec![vec![LookaheadSym::Term(ident)]]);
                assert!(matches!(arms[1].ops.as_slice(), [LlOp::Expect(t)] if *t == ident));
            }
            other => panic!("expected Choice, got {other:?}"),
        }
        assert!(matches!(atom_plan.body[2], LlOp::FinishNode));
    }

    #[test]
    fn lowers_enum_rule_with_inline_and_delegating_variants() {
        let mut hir = Hir::new("enums", SourceMap::new());
        let kw_ret = add_term(&mut hir, "RET", "return");
        let ident = add_term(&mut hir, "IDENT", "id");
        let eq = add_term(&mut hir, "EQ", "=");
        let semi = add_term(&mut hir, "SEMI", ";");
        let f_val = hir.intern_field("val");
        let f_lhs = hir.intern_field("lhs");

        let assign_id = RuleId::from_index(0);
        let stmt_id = RuleId::from_index(1);

        // assign = lhs:IDENT "=" ";" ;
        let e_ident = alloc_expr(&mut hir, ExprKind::Term(ident));
        let e_lbl_lhs = alloc_expr(
            &mut hir,
            ExprKind::Label {
                field: f_lhs,
                body: e_ident,
            },
        );
        let e_eq = alloc_expr(&mut hir, ExprKind::Term(eq));
        let e_semi_a = alloc_expr(&mut hir, ExprKind::Term(semi));
        let e_assign = alloc_expr(&mut hir, ExprKind::Seq(vec![e_lbl_lhs, e_eq, e_semi_a]));

        // enum stmt = Return: "return" val:IDENT ";" | assign | Pass: empty ;
        let e_ret = alloc_expr(&mut hir, ExprKind::Term(kw_ret));
        let e_val_ident = alloc_expr(&mut hir, ExprKind::Term(ident));
        let e_lbl_val = alloc_expr(
            &mut hir,
            ExprKind::Label {
                field: f_val,
                body: e_val_ident,
            },
        );
        let e_semi_r = alloc_expr(&mut hir, ExprKind::Term(semi));
        let e_arm_ret = alloc_expr(&mut hir, ExprKind::Seq(vec![e_ret, e_lbl_val, e_semi_r]));
        let e_arm_assign = alloc_expr(&mut hir, ExprKind::Rule(assign_id));
        let e_arm_pass = alloc_expr(&mut hir, ExprKind::Empty);
        let e_stmt = alloc_expr(
            &mut hir,
            ExprKind::Alt(vec![
                AltArm {
                    expr: e_arm_ret,
                    variant: Some("Return".to_string()),
                    disambig: crate::hir::ArmDisambig::default(),
                    span: Span::dummy(),
                },
                AltArm {
                    expr: e_arm_assign,
                    variant: None,
                    disambig: crate::hir::ArmDisambig::default(),
                    span: Span::dummy(),
                },
                AltArm {
                    expr: e_arm_pass,
                    variant: Some("Pass".to_string()),
                    disambig: crate::hir::ArmDisambig::default(),
                    span: Span::dummy(),
                },
            ]),
        );

        hir.rules.alloc(Rule {
            id: assign_id,
            name: "assign".to_string(),
            visibility: RuleVisibility::Normal,
            body: RuleBody::Ebnf(e_assign),
            single_arm_disambig: crate::hir::ArmDisambig::default(),
            span: Span::dummy(),
        });
        hir.rules.alloc(Rule {
            id: stmt_id,
            name: "stmt".to_string(),
            visibility: RuleVisibility::Normal,
            body: RuleBody::Ebnf(e_stmt),
            single_arm_disambig: crate::hir::ArmDisambig::default(),
            span: Span::dummy(),
        });
        hir.start_rule = stmt_id;

        let mut schema = Schema::default();
        let nk_assign = alloc_node_kind(&mut schema, "Assign", NodeOrigin::Rule(assign_id));
        let nk_ret = alloc_node_kind(
            &mut schema,
            "Return",
            NodeOrigin::Variant {
                rule: stmt_id,
                variant: "Return".to_string(),
            },
        );
        let nk_pass = alloc_node_kind(
            &mut schema,
            "Pass",
            NodeOrigin::Variant {
                rule: stmt_id,
                variant: "Pass".to_string(),
            },
        );
        let ty_assign = schema.types.alloc(TypeDef::Struct(StructDef {
            name: "Assign".to_string(),
            rule: assign_id,
            node_kind: nk_assign,
            fields: vec![],
        }));
        let ty_stmt = schema.types.alloc(TypeDef::Enum(EnumDef {
            name: "Stmt".to_string(),
            rule: stmt_id,
            variants: vec![
                VariantDef {
                    name: "Return".to_string(),
                    kind: VariantKind::Inline {
                        node_kind: nk_ret,
                        fields: vec![],
                    },
                    span: Span::dummy(),
                },
                VariantDef {
                    name: "Assign".to_string(),
                    kind: VariantKind::Delegate {
                        target_rule: assign_id,
                        target_type: ty_assign,
                    },
                    span: Span::dummy(),
                },
                VariantDef {
                    name: "Pass".to_string(),
                    kind: VariantKind::Inline {
                        node_kind: nk_pass,
                        fields: vec![],
                    },
                    span: Span::dummy(),
                },
            ],
        }));
        schema.rule_to_type = vec![Some(ty_assign), Some(ty_stmt)];
        schema.rule_to_node_kind = vec![Some(nk_assign), None];

        let trees = TreePlan {
            rule_recipes: vec![
                TreeRecipe::Construct {
                    kind: nk_assign,
                    slots: vec![],
                },
                TreeRecipe::transparent(),
            ],
            variant_node_kinds: vec![vec![], vec![Some(nk_ret), None, Some(nk_pass)]],
            ..Default::default()
        };

        let mut ll = LlAnalysis {
            max_k: 1,
            ..Default::default()
        };
        let dec_stmt = alloc_decision(
            &mut ll,
            stmt_id,
            e_stmt,
            DecisionKind::Alternative,
            1,
            vec![
                vec![vec![LookaheadSym::Term(kw_ret)]],
                vec![vec![LookaheadSym::Term(ident)]],
                vec![vec![LookaheadSym::Eof]],
            ],
            vec![
                LookaheadSym::Term(kw_ret),
                LookaheadSym::Term(ident),
                LookaheadSym::Eof,
            ],
        );

        let facts = empty_facts(hir.rules.len(), hir.terminals.len());
        let plan = build_ll_plan(&hir, &facts, &ll, &schema, &trees).expect("enum plan");

        let stmt_plan = plan.rules[stmt_id].as_ref().expect("stmt plan");
        assert_eq!(stmt_plan.node_kind, None);
        assert_eq!(stmt_plan.body.len(), 1);

        let LlOp::Choice { decision, arms } = &stmt_plan.body[0] else {
            panic!("expected Choice");
        };
        assert_eq!(*decision, dec_stmt);
        assert_eq!(arms.len(), 3);

        // Inline variant Return: StartNode(nk_ret) ... FinishNode
        assert_eq!(arms[0].ops.len(), 5);
        assert!(matches!(arms[0].ops[0], LlOp::StartNode(nk) if nk == nk_ret));
        assert!(matches!(arms[0].ops[1], LlOp::Expect(t) if t == kw_ret));
        assert!(matches!(arms[0].ops[2], LlOp::TagField { field, .. } if field == f_val));
        assert!(matches!(arms[0].ops[3], LlOp::Expect(t) if t == semi));
        assert!(matches!(arms[0].ops[4], LlOp::FinishNode));

        // Delegating variant assign: direct Call(assign_id) with NO wrapper!
        assert_eq!(arms[1].ops.len(), 1);
        assert!(matches!(arms[1].ops[0], LlOp::Call(r) if r == assign_id));

        // Empty inline variant Pass: StartNode(nk_pass), FinishNode.
        assert_eq!(arms[2].ops.len(), 2);
        assert!(matches!(arms[2].ops[0], LlOp::StartNode(nk) if nk == nk_pass));
        assert!(matches!(arms[2].ops[1], LlOp::FinishNode));
    }

    #[test]
    fn lowers_pratt_binding_powers_prefix_postfix_ternary_and_nonassoc() {
        let mut hir = Hir::new("pratt", SourceMap::new());
        let int_tok = add_term(&mut hir, "INT", "0");
        let lparen = add_term(&mut hir, "LPAREN", "(");
        let rparen = add_term(&mut hir, "RPAREN", ")");
        let bang = add_term(&mut hir, "BANG", "!");
        let lbrack = add_term(&mut hir, "LBRACK", "[");
        let rbrack = add_term(&mut hir, "RBRACK", "]");
        let caret = add_term(&mut hir, "CARET", "^");
        let minus = add_term(&mut hir, "MINUS", "-");
        let plus = add_term(&mut hir, "PLUS", "+");
        let eqeq = add_term(&mut hir, "EQEQ", "==");
        let qmark = add_term(&mut hir, "QMARK", "?");
        let colon = add_term(&mut hir, "COLON", ":");

        let f_operand = hir.intern_field("operand");
        let f_lhs = hir.intern_field("lhs");
        let f_rhs = hir.intern_field("rhs");
        let f_cond = hir.intern_field("cond");
        let f_mid = hir.intern_field("mid");
        let f_alt = hir.intern_field("alt");
        let f_idx = hir.intern_field("idx");

        let expr_id = RuleId::from_index(0);

        // Atoms: Int | "(" expr ")"
        let e_int = alloc_expr(&mut hir, ExprKind::Term(int_tok));
        let e_lp = alloc_expr(&mut hir, ExprKind::Term(lparen));
        let e_self = alloc_expr(&mut hir, ExprKind::Rule(expr_id));
        let e_rp = alloc_expr(&mut hir, ExprKind::Term(rparen));
        let e_group = alloc_expr(&mut hir, ExprKind::Seq(vec![e_lp, e_self, e_rp]));

        // Tier 0 (p = 6): postfix "!" | "[" idx:expr "]"
        let e_bang = alloc_expr(&mut hir, ExprKind::Term(bang));
        let e_lb = alloc_expr(&mut hir, ExprKind::Term(lbrack));
        let e_idx_self = alloc_expr(&mut hir, ExprKind::Rule(expr_id));
        let e_idx_lbl = alloc_expr(
            &mut hir,
            ExprKind::Label {
                field: f_idx,
                body: e_idx_self,
            },
        );
        let e_rb = alloc_expr(&mut hir, ExprKind::Term(rbrack));
        let e_index_suffix = alloc_expr(&mut hir, ExprKind::Seq(vec![e_lb, e_idx_lbl, e_rb]));

        // Tier 1 (p = 5): right "^"
        let e_caret = alloc_expr(&mut hir, ExprKind::Term(caret));
        // Tier 2 (p = 4): prefix "-"
        let e_minus = alloc_expr(&mut hir, ExprKind::Term(minus));
        // Tier 3 (p = 3): left "+"
        let e_plus = alloc_expr(&mut hir, ExprKind::Term(plus));
        // Tier 4 (p = 2): nonassoc "=="
        let e_eqeq = alloc_expr(&mut hir, ExprKind::Term(eqeq));
        // Tier 5 (p = 1): right cond:expr "?" expr ":" alt:expr
        let e_qmark = alloc_expr(&mut hir, ExprKind::Term(qmark));
        let e_colon = alloc_expr(&mut hir, ExprKind::Term(colon));

        let op_id = hir.op_rules.alloc(OpRule {
            rule: expr_id,
            atoms: vec![
                AltArm {
                    expr: e_int,
                    variant: Some("Int".to_string()),
                    disambig: crate::hir::ArmDisambig::default(),
                    span: Span::dummy(),
                },
                AltArm {
                    expr: e_group,
                    variant: None,
                    disambig: crate::hir::ArmDisambig::default(),
                    span: Span::dummy(),
                },
            ],
            tiers: vec![
                OpTier {
                    kind: TierKind::Postfix,
                    arms: vec![
                        OpArm {
                            variant: Some("Fact".to_string()),
                            form: OpForm::Postfix {
                                operand_field: f_operand,
                                suffix: e_bang,
                            },
                            raw_expr: e_bang,
                            disambig: crate::hir::ArmDisambig::default(),
                            span: Span::dummy(),
                        },
                        OpArm {
                            variant: Some("Index".to_string()),
                            form: OpForm::Postfix {
                                operand_field: f_operand,
                                suffix: e_index_suffix,
                            },
                            raw_expr: e_index_suffix,
                            disambig: crate::hir::ArmDisambig::default(),
                            span: Span::dummy(),
                        },
                    ],
                    span: Span::dummy(),
                },
                OpTier {
                    kind: TierKind::Infix(Associativity::Right),
                    arms: vec![OpArm {
                        variant: Some("Pow".to_string()),
                        form: OpForm::Binary {
                            lhs_field: f_lhs,
                            op: e_caret,
                            rhs_field: f_rhs,
                        },
                        raw_expr: e_caret,
                        disambig: crate::hir::ArmDisambig::default(),
                        span: Span::dummy(),
                    }],
                    span: Span::dummy(),
                },
                OpTier {
                    kind: TierKind::Prefix,
                    arms: vec![OpArm {
                        variant: Some("Neg".to_string()),
                        form: OpForm::Prefix {
                            head: e_minus,
                            operand_field: f_operand,
                        },
                        raw_expr: e_minus,
                        disambig: crate::hir::ArmDisambig::default(),
                        span: Span::dummy(),
                    }],
                    span: Span::dummy(),
                },
                OpTier {
                    kind: TierKind::Infix(Associativity::Left),
                    arms: vec![OpArm {
                        variant: Some("Add".to_string()),
                        form: OpForm::Binary {
                            lhs_field: f_lhs,
                            op: e_plus,
                            rhs_field: f_rhs,
                        },
                        raw_expr: e_plus,
                        disambig: crate::hir::ArmDisambig::default(),
                        span: Span::dummy(),
                    }],
                    span: Span::dummy(),
                },
                OpTier {
                    kind: TierKind::Infix(Associativity::Nonassoc),
                    arms: vec![OpArm {
                        variant: Some("Eq".to_string()),
                        form: OpForm::Binary {
                            lhs_field: f_lhs,
                            op: e_eqeq,
                            rhs_field: f_rhs,
                        },
                        raw_expr: e_eqeq,
                        disambig: crate::hir::ArmDisambig::default(),
                        span: Span::dummy(),
                    }],
                    span: Span::dummy(),
                },
                OpTier {
                    kind: TierKind::Infix(Associativity::Right),
                    arms: vec![OpArm {
                        variant: Some("Cond".to_string()),
                        form: OpForm::Ternary {
                            test_field: f_cond,
                            first: e_qmark,
                            mid_field: f_mid,
                            second: e_colon,
                            rhs_field: f_alt,
                        },
                        raw_expr: e_qmark,
                        disambig: crate::hir::ArmDisambig::default(),
                        span: Span::dummy(),
                    }],
                    span: Span::dummy(),
                },
            ],
        });

        hir.rules.alloc(Rule {
            id: expr_id,
            name: "expr".to_string(),
            visibility: RuleVisibility::Normal,
            body: RuleBody::Operators(op_id),
            single_arm_disambig: crate::hir::ArmDisambig::default(),
            span: Span::dummy(),
        });
        hir.start_rule = expr_id;

        let mut schema = Schema::default();
        let nk_int = alloc_node_kind(
            &mut schema,
            "Int",
            NodeOrigin::Variant {
                rule: expr_id,
                variant: "Int".to_string(),
            },
        );
        let nk_fact = alloc_node_kind(
            &mut schema,
            "Fact",
            NodeOrigin::Variant {
                rule: expr_id,
                variant: "Fact".to_string(),
            },
        );
        let nk_index = alloc_node_kind(
            &mut schema,
            "Index",
            NodeOrigin::Variant {
                rule: expr_id,
                variant: "Index".to_string(),
            },
        );
        let nk_pow = alloc_node_kind(
            &mut schema,
            "Pow",
            NodeOrigin::Variant {
                rule: expr_id,
                variant: "Pow".to_string(),
            },
        );
        let nk_neg = alloc_node_kind(
            &mut schema,
            "Neg",
            NodeOrigin::Variant {
                rule: expr_id,
                variant: "Neg".to_string(),
            },
        );
        let nk_add = alloc_node_kind(
            &mut schema,
            "Add",
            NodeOrigin::Variant {
                rule: expr_id,
                variant: "Add".to_string(),
            },
        );
        let nk_eq = alloc_node_kind(
            &mut schema,
            "Eq",
            NodeOrigin::Variant {
                rule: expr_id,
                variant: "Eq".to_string(),
            },
        );
        let nk_cond = alloc_node_kind(
            &mut schema,
            "Cond",
            NodeOrigin::Variant {
                rule: expr_id,
                variant: "Cond".to_string(),
            },
        );

        let trees = TreePlan {
            rule_recipes: vec![TreeRecipe::transparent()],
            variant_node_kinds: vec![vec![]],
            atom_node_kinds: vec![vec![Some(nk_int), None]],
            op_arm_recipes: vec![vec![
                vec![
                    TreeRecipe::Construct {
                        kind: nk_fact,
                        slots: vec![],
                    },
                    TreeRecipe::Construct {
                        kind: nk_index,
                        slots: vec![],
                    },
                ],
                vec![TreeRecipe::Construct {
                    kind: nk_pow,
                    slots: vec![],
                }],
                vec![TreeRecipe::Construct {
                    kind: nk_neg,
                    slots: vec![],
                }],
                vec![TreeRecipe::Construct {
                    kind: nk_add,
                    slots: vec![],
                }],
                vec![TreeRecipe::Construct {
                    kind: nk_eq,
                    slots: vec![],
                }],
                vec![TreeRecipe::Construct {
                    kind: nk_cond,
                    slots: vec![],
                }],
            ]],
        };

        let ll = LlAnalysis {
            max_k: 1,
            decisions: Arena::new(),
            expr_to_decision: Default::default(),
            op_rules: vec![Some(OpRuleAnalysis {
                nud_k: 1,
                led_k: 1,
                atoms: vec![
                    vec![vec![LookaheadSym::Term(int_tok)]],
                    vec![vec![LookaheadSym::Term(lparen)]],
                ],
                tiers: vec![
                    vec![
                        OpArmLookahead {
                            k: 1,
                            lookahead: vec![vec![LookaheadSym::Term(bang)]],
                        },
                        OpArmLookahead {
                            k: 1,
                            lookahead: vec![vec![LookaheadSym::Term(lbrack)]],
                        },
                    ],
                    vec![OpArmLookahead {
                        k: 1,
                        lookahead: vec![vec![LookaheadSym::Term(caret)]],
                    }],
                    vec![OpArmLookahead {
                        k: 1,
                        lookahead: vec![vec![LookaheadSym::Term(minus)]],
                    }],
                    vec![OpArmLookahead {
                        k: 1,
                        lookahead: vec![vec![LookaheadSym::Term(plus)]],
                    }],
                    vec![OpArmLookahead {
                        k: 1,
                        lookahead: vec![vec![LookaheadSym::Term(eqeq)]],
                    }],
                    vec![OpArmLookahead {
                        k: 1,
                        lookahead: vec![vec![LookaheadSym::Term(qmark)]],
                    }],
                ],
            })],
            ..Default::default()
        };

        let facts = empty_facts(hir.rules.len(), hir.terminals.len());
        let plan = build_ll_plan(&hir, &facts, &ll, &schema, &trees).expect("pratt plan");

        let expr_plan = plan.rules[expr_id].as_ref().expect("expr rule plan");
        assert_eq!(expr_plan.node_kind, None);
        assert!(matches!(expr_plan.body.as_slice(), [LlOp::Pratt(id)] if *id == op_id));

        let pratt = &plan.pratt[op_id];
        assert_eq!(pratt.rule, expr_id);
        assert_eq!(pratt.atoms.len(), 2);
        assert_eq!(pratt.atoms[0].variant_node, Some(nk_int));
        assert_eq!(pratt.atoms[0].lookahead_k, 1);
        assert_eq!(
            pratt.atoms[0].lookahead,
            vec![vec![LookaheadSym::Term(int_tok)]]
        );
        assert!(matches!(pratt.atoms[0].ops.as_slice(), [LlOp::Expect(t)] if *t == int_tok));

        assert_eq!(pratt.atoms[1].variant_node, None);
        assert!(matches!(
            pratt.atoms[1].ops.as_slice(),
            [LlOp::Expect(l), LlOp::Call(r), LlOp::Expect(rp)]
                if *l == lparen && *r == expr_id && *rp == rparen
        ));

        // Prefix: Neg (tier 2 => bp = 6 - 2 = 4)
        assert_eq!(pratt.prefix.len(), 1);
        let neg = &pratt.prefix[0];
        assert_eq!(neg.bp, 4);
        assert_eq!(neg.lookahead_k, 1);
        assert_eq!(neg.node_kind, nk_neg);
        assert_eq!(neg.operand_field, f_operand);
        assert!(matches!(neg.head_ops.as_slice(), [LlOp::Expect(t)] if *t == minus));

        // Led: Fact, Index, Pow, Add, Eq, Cond
        assert_eq!(pratt.led.len(), 6);
        let fact = &pratt.led[0];
        let index = &pratt.led[1];
        let pow = &pratt.led[2];
        let add = &pratt.led[3];
        let eq = &pratt.led[4];
        let cond = &pratt.led[5];

        // Postfix tier 0 => lbp = 6, rbp = 7, nonassoc = false (supports a!! and a[0][1])
        assert_eq!(
            (fact.lbp, fact.rbp, fact.tier_id, fact.nonassoc, fact.kind),
            (6, 7, 0, false, PrattLedKind::Postfix)
        );
        assert_eq!(fact.node_kind, nk_fact);
        assert_eq!(fact.lhs_field, f_operand);
        assert_eq!(fact.rhs_field, FieldId::NONE);
        assert_eq!(fact.mid_field, FieldId::NONE);
        assert!(fact.second_ops.is_empty());

        assert_eq!(
            (
                index.lbp,
                index.rbp,
                index.tier_id,
                index.nonassoc,
                index.kind
            ),
            (6, 7, 0, false, PrattLedKind::Postfix)
        );
        assert_eq!(index.node_kind, nk_index);
        assert!(matches!(
            index.op_ops.as_slice(),
            [
                LlOp::Expect(lb),
                LlOp::TagField { field, body },
                LlOp::Expect(rb)
            ] if *lb == lbrack
                && *field == f_idx
                && matches!(body.as_slice(), [LlOp::Call(r)] if *r == expr_id)
                && *rb == rbrack
        ));

        // Pow (Right, tier 1 => lbp = 5, rbp = 5)
        // Crucial check: `-2^2` vs `2^-3`:
        // - Pow.lbp (5) >= Neg.bp (4) => `-2^2` parses as `-(2^2)`
        // - Neg in nud parses inside `Pow` RHS at `min_bp = Pow.rbp (5)` => `2^-3` parses as `2^(-3)`
        assert_eq!(
            (pow.lbp, pow.rbp, pow.tier_id, pow.nonassoc, pow.kind),
            (5, 5, 1, false, PrattLedKind::Binary)
        );
        assert!(pow.lbp >= neg.bp);
        assert_eq!(pow.node_kind, nk_pow);
        assert_eq!(pow.lhs_field, f_lhs);
        assert_eq!(pow.rhs_field, f_rhs);

        // Add (Left, tier 3 => lbp = 3, rbp = 4); weaker than Neg (bp = 4) => `-2 + 3` == `(-2) + 3`
        assert_eq!(
            (add.lbp, add.rbp, add.tier_id, add.nonassoc, add.kind),
            (3, 4, 3, false, PrattLedKind::Binary)
        );
        assert!(add.lbp < neg.bp);
        assert_eq!(add.node_kind, nk_add);

        // Eq (Nonassoc, tier 4 => lbp = 2, rbp = 3, nonassoc = true)
        assert_eq!(
            (eq.lbp, eq.rbp, eq.tier_id, eq.nonassoc, eq.kind),
            (2, 3, 4, true, PrattLedKind::Binary)
        );
        assert_eq!(eq.node_kind, nk_eq);

        // Cond (Right ternary, tier 5 => lbp = 1, rbp = 1, nonassoc = false)
        assert_eq!(
            (cond.lbp, cond.rbp, cond.tier_id, cond.nonassoc, cond.kind),
            (1, 1, 5, false, PrattLedKind::Ternary)
        );
        assert_eq!(cond.node_kind, nk_cond);
        assert_eq!(cond.lhs_field, f_cond);
        assert_eq!(cond.mid_field, f_mid);
        assert_eq!(cond.rhs_field, f_alt);
        assert!(matches!(cond.op_ops.as_slice(), [LlOp::Expect(t)] if *t == qmark));
        assert!(matches!(cond.second_ops.as_slice(), [LlOp::Expect(t)] if *t == colon));
    }

    #[test]
    fn pratt_falls_back_to_rule_node_kind_when_atom_or_recipe_is_transparent() {
        let mut hir = Hir::new("fallback", SourceMap::new());
        let int_tok = add_term(&mut hir, "INT", "0");
        let minus = add_term(&mut hir, "MINUS", "-");
        let plus = add_term(&mut hir, "PLUS", "+");
        let f_op = hir.intern_field("operand");
        let f_lhs = hir.intern_field("lhs");
        let f_rhs = hir.intern_field("rhs");

        let expr_id = RuleId::from_index(0);
        let e_int = alloc_expr(&mut hir, ExprKind::Term(int_tok));
        let e_minus = alloc_expr(&mut hir, ExprKind::Term(minus));
        let e_plus = alloc_expr(&mut hir, ExprKind::Term(plus));

        let op_id = hir.op_rules.alloc(OpRule {
            rule: expr_id,
            atoms: vec![AltArm {
                expr: e_int,
                variant: None,
                disambig: crate::hir::ArmDisambig::default(),
                span: Span::dummy(),
            }],
            tiers: vec![
                OpTier {
                    kind: TierKind::Prefix,
                    arms: vec![OpArm {
                        variant: None,
                        form: OpForm::Prefix {
                            head: e_minus,
                            operand_field: f_op,
                        },
                        raw_expr: e_minus,
                        disambig: crate::hir::ArmDisambig::default(),
                        span: Span::dummy(),
                    }],
                    span: Span::dummy(),
                },
                OpTier {
                    kind: TierKind::Infix(Associativity::Left),
                    arms: vec![OpArm {
                        variant: None,
                        form: OpForm::Binary {
                            lhs_field: f_lhs,
                            op: e_plus,
                            rhs_field: f_rhs,
                        },
                        raw_expr: e_plus,
                        disambig: crate::hir::ArmDisambig::default(),
                        span: Span::dummy(),
                    }],
                    span: Span::dummy(),
                },
            ],
        });

        hir.rules.alloc(Rule {
            id: expr_id,
            name: "expr".to_string(),
            visibility: RuleVisibility::Normal,
            body: RuleBody::Operators(op_id),
            single_arm_disambig: crate::hir::ArmDisambig::default(),
            span: Span::dummy(),
        });
        hir.start_rule = expr_id;

        let mut schema = Schema::default();
        let nk_expr = alloc_node_kind(&mut schema, "Expr", NodeOrigin::Rule(expr_id));
        let trees = TreePlan {
            rule_recipes: vec![TreeRecipe::Construct {
                kind: nk_expr,
                slots: vec![],
            }],
            atom_node_kinds: vec![vec![None]],
            op_arm_recipes: vec![vec![
                vec![TreeRecipe::transparent()],
                vec![TreeRecipe::transparent()],
            ]],
            ..Default::default()
        };

        let ll = LlAnalysis {
            max_k: 2,
            decisions: Arena::new(),
            expr_to_decision: Default::default(),
            op_rules: vec![Some(OpRuleAnalysis {
                nud_k: 1,
                led_k: 2,
                atoms: vec![vec![vec![LookaheadSym::Term(int_tok)]]],
                tiers: vec![
                    vec![OpArmLookahead {
                        k: 1,
                        lookahead: vec![vec![LookaheadSym::Term(minus)]],
                    }],
                    vec![OpArmLookahead {
                        k: 2,
                        lookahead: vec![vec![
                            LookaheadSym::Term(plus),
                            LookaheadSym::Term(int_tok),
                        ]],
                    }],
                ],
            })],
            ..Default::default()
        };

        let facts = empty_facts(hir.rules.len(), hir.terminals.len());
        let plan = build_ll_plan(&hir, &facts, &ll, &schema, &trees).expect("fallback plan");
        let pratt = &plan.pratt[op_id];
        assert_eq!(pratt.atoms[0].variant_node, Some(nk_expr));
        assert_eq!(pratt.prefix[0].node_kind, nk_expr);
        assert_eq!(pratt.led[0].node_kind, nk_expr);
        assert_eq!(pratt.led[0].lookahead_k, 2);
        assert_eq!(
            pratt.led[0].lookahead,
            vec![vec![LookaheadSym::Term(plus), LookaheadSym::Term(int_tok)]]
        );
    }

    #[test]
    fn reports_diagnostics_on_missing_decision_or_op_analysis() {
        let mut hir = Hir::new("broken", SourceMap::new());
        let t_a = hir.terminals.alloc_with(|id| Terminal {
            id,
            name: "A".to_string(),
            display: "`a`".to_string(),
            kind: TerminalKind::Regex {
                pattern: "a".to_string(),
                flags: RegexFlags::default(),
            },
            priority: 1,
            channel: TokenChannel::Normal,
            anonymous: false,
            span: Span::dummy(),
        });
        let e_a = alloc_expr(&mut hir, ExprKind::Term(t_a));
        let e_rep = alloc_expr(
            &mut hir,
            ExprKind::Repeat {
                body: e_a,
                min: 0,
                max: None,
            },
        );
        let r0 = hir.rules.alloc_with(|id| Rule {
            id,
            name: "start".to_string(),
            visibility: RuleVisibility::Normal,
            body: RuleBody::Ebnf(e_rep),
            single_arm_disambig: crate::hir::ArmDisambig::default(),
            span: Span::dummy(),
        });
        hir.start_rule = r0;

        let facts = empty_facts(1, 1);
        let ll = LlAnalysis::default();
        let schema = Schema::default();
        let trees = TreePlan::default();

        let diags = build_ll_plan(&hir, &facts, &ll, &schema, &trees)
            .expect_err("missing decision must error");
        assert!(diags.has_errors());
        assert!(diags.errors().any(|d| d.code == "E_LL_MISSING_DECISION"));
    }

    #[test]
    fn reports_diagnostic_when_op_arm_has_no_node_kind() {
        let mut hir = Hir::new("broken_op", SourceMap::new());
        let int_tok = add_term(&mut hir, "INT", "0");
        let minus = add_term(&mut hir, "MINUS", "-");
        let f_op = hir.intern_field("operand");

        let expr_id = RuleId::from_index(0);
        let e_int = alloc_expr(&mut hir, ExprKind::Term(int_tok));
        let e_minus = alloc_expr(&mut hir, ExprKind::Term(minus));

        let op_id = hir.op_rules.alloc(OpRule {
            rule: expr_id,
            atoms: vec![AltArm {
                expr: e_int,
                variant: None,
                disambig: crate::hir::ArmDisambig::default(),
                span: Span::dummy(),
            }],
            tiers: vec![OpTier {
                kind: TierKind::Prefix,
                arms: vec![OpArm {
                    variant: None,
                    form: OpForm::Prefix {
                        head: e_minus,
                        operand_field: f_op,
                    },
                    raw_expr: e_minus,
                    disambig: crate::hir::ArmDisambig::default(),
                    span: Span::dummy(),
                }],
                span: Span::dummy(),
            }],
        });
        hir.rules.alloc(Rule {
            id: expr_id,
            name: "expr".to_string(),
            visibility: RuleVisibility::Normal,
            body: RuleBody::Operators(op_id),
            single_arm_disambig: crate::hir::ArmDisambig::default(),
            span: Span::dummy(),
        });
        hir.start_rule = expr_id;

        let ll = LlAnalysis {
            max_k: 1,
            decisions: Arena::new(),
            expr_to_decision: Default::default(),
            op_rules: vec![Some(OpRuleAnalysis {
                nud_k: 1,
                led_k: 1,
                atoms: vec![vec![vec![LookaheadSym::Term(int_tok)]]],
                tiers: vec![vec![OpArmLookahead {
                    k: 1,
                    lookahead: vec![vec![LookaheadSym::Term(minus)]],
                }]],
            })],
            ..Default::default()
        };
        let facts = empty_facts(1, 2);
        let schema = Schema::default();
        let trees = TreePlan {
            rule_recipes: vec![TreeRecipe::transparent()],
            op_arm_recipes: vec![vec![vec![TreeRecipe::transparent()]]],
            ..Default::default()
        };

        let diags = build_ll_plan(&hir, &facts, &ll, &schema, &trees)
            .expect_err("missing node kind must error");
        assert!(diags.has_errors());
        assert!(diags.errors().any(|d| d.code == "E_LL_MISSING_NODE_KIND"));
    }

    #[test]
    fn lowers_star_bounded_repeat_multi_arm_nonassoc_and_nested_pratt_alt() {
        let mut hir = Hir::new("repeats_and_nonassoc", SourceMap::new());
        let tok_a = add_term(&mut hir, "A", "a");
        let tok_lt = add_term(&mut hir, "LT", "<");
        let tok_le = add_term(&mut hir, "LE", "<=");
        let tok_is = add_term(&mut hir, "IS", "is");
        let tok_not = add_term(&mut hir, "NOT", "not");

        let f_lhs = hir.intern_field("lhs");
        let f_rhs = hir.intern_field("rhs");

        let list_id = RuleId::from_index(0);
        let expr_id = RuleId::from_index(1);

        // list = "a"* "a"{2,4} ;
        let e_a1 = alloc_expr(&mut hir, ExprKind::Term(tok_a));
        let e_star = alloc_expr(
            &mut hir,
            ExprKind::Repeat {
                body: e_a1,
                min: 0,
                max: None,
            },
        );
        let e_a2 = alloc_expr(&mut hir, ExprKind::Term(tok_a));
        let e_bounded = alloc_expr(
            &mut hir,
            ExprKind::Repeat {
                body: e_a2,
                min: 2,
                max: Some(4),
            },
        );
        let e_list = alloc_expr(&mut hir, ExprKind::Seq(vec![e_star, e_bounded]));

        // expr: atom "a", nonassoc tier 0 with two arms: ("<" | "<=") and ("is" "not"?)
        let e_atom_a = alloc_expr(&mut hir, ExprKind::Term(tok_a));
        let e_lt = alloc_expr(&mut hir, ExprKind::Term(tok_lt));
        let e_le = alloc_expr(&mut hir, ExprKind::Term(tok_le));
        let e_cmp_alt = alloc_expr(
            &mut hir,
            ExprKind::Alt(vec![
                AltArm {
                    expr: e_lt,
                    variant: None,
                    disambig: crate::hir::ArmDisambig::default(),
                    span: Span::dummy(),
                },
                AltArm {
                    expr: e_le,
                    variant: None,
                    disambig: crate::hir::ArmDisambig::default(),
                    span: Span::dummy(),
                },
            ]),
        );
        let e_is = alloc_expr(&mut hir, ExprKind::Term(tok_is));
        let e_not = alloc_expr(&mut hir, ExprKind::Term(tok_not));
        let e_opt_not = alloc_expr(
            &mut hir,
            ExprKind::Repeat {
                body: e_not,
                min: 0,
                max: Some(1),
            },
        );
        let e_is_op = alloc_expr(&mut hir, ExprKind::Seq(vec![e_is, e_opt_not]));

        let op_id = hir.op_rules.alloc(OpRule {
            rule: expr_id,
            atoms: vec![AltArm {
                expr: e_atom_a,
                variant: None,
                disambig: crate::hir::ArmDisambig::default(),
                span: Span::dummy(),
            }],
            tiers: vec![OpTier {
                kind: TierKind::Infix(Associativity::Nonassoc),
                arms: vec![
                    OpArm {
                        variant: Some("Cmp".to_string()),
                        form: OpForm::Binary {
                            lhs_field: f_lhs,
                            op: e_cmp_alt,
                            rhs_field: f_rhs,
                        },
                        raw_expr: e_cmp_alt,
                        disambig: crate::hir::ArmDisambig::default(),
                        span: Span::dummy(),
                    },
                    OpArm {
                        variant: Some("Is".to_string()),
                        form: OpForm::Binary {
                            lhs_field: f_lhs,
                            op: e_is_op,
                            rhs_field: f_rhs,
                        },
                        raw_expr: e_is_op,
                        disambig: crate::hir::ArmDisambig::default(),
                        span: Span::dummy(),
                    },
                ],
                span: Span::dummy(),
            }],
        });

        hir.rules.alloc(Rule {
            id: list_id,
            name: "list".to_string(),
            visibility: RuleVisibility::Normal,
            body: RuleBody::Ebnf(e_list),
            single_arm_disambig: crate::hir::ArmDisambig::default(),
            span: Span::dummy(),
        });
        hir.rules.alloc(Rule {
            id: expr_id,
            name: "expr".to_string(),
            visibility: RuleVisibility::Normal,
            body: RuleBody::Operators(op_id),
            single_arm_disambig: crate::hir::ArmDisambig::default(),
            span: Span::dummy(),
        });
        hir.start_rule = expr_id;

        let mut schema = Schema::default();
        let nk_list = alloc_node_kind(&mut schema, "List", NodeOrigin::Rule(list_id));
        let nk_cmp = alloc_node_kind(
            &mut schema,
            "Cmp",
            NodeOrigin::Variant {
                rule: expr_id,
                variant: "Cmp".to_string(),
            },
        );
        let nk_is = alloc_node_kind(
            &mut schema,
            "Is",
            NodeOrigin::Variant {
                rule: expr_id,
                variant: "Is".to_string(),
            },
        );
        let trees = TreePlan {
            rule_recipes: vec![
                TreeRecipe::Construct {
                    kind: nk_list,
                    slots: vec![],
                },
                TreeRecipe::transparent(),
            ],
            atom_node_kinds: vec![vec![None]],
            op_arm_recipes: vec![vec![vec![
                TreeRecipe::Construct {
                    kind: nk_cmp,
                    slots: vec![],
                },
                TreeRecipe::Construct {
                    kind: nk_is,
                    slots: vec![],
                },
            ]]],
            ..Default::default()
        };

        let mut ll = LlAnalysis {
            max_k: 1,
            op_rules: vec![Some(OpRuleAnalysis {
                nud_k: 1,
                led_k: 1,
                atoms: vec![vec![vec![LookaheadSym::Term(tok_a)]]],
                tiers: vec![vec![
                    OpArmLookahead {
                        k: 1,
                        lookahead: vec![
                            vec![LookaheadSym::Term(tok_lt)],
                            vec![LookaheadSym::Term(tok_le)],
                        ],
                    },
                    OpArmLookahead {
                        k: 1,
                        lookahead: vec![vec![LookaheadSym::Term(tok_is)]],
                    },
                ]],
            })],
            ..Default::default()
        };
        let dec_star = alloc_decision(
            &mut ll,
            list_id,
            e_star,
            DecisionKind::Repeat,
            1,
            vec![vec![vec![LookaheadSym::Term(tok_a)]]],
            vec![LookaheadSym::Term(tok_a)],
        );
        let dec_bounded = alloc_decision(
            &mut ll,
            list_id,
            e_bounded,
            DecisionKind::Repeat,
            1,
            vec![vec![vec![LookaheadSym::Term(tok_a)]]],
            vec![LookaheadSym::Term(tok_a)],
        );
        let dec_cmp = alloc_decision(
            &mut ll,
            expr_id,
            e_cmp_alt,
            DecisionKind::Alternative,
            1,
            vec![
                vec![vec![LookaheadSym::Term(tok_lt)]],
                vec![vec![LookaheadSym::Term(tok_le)]],
            ],
            vec![LookaheadSym::Term(tok_lt), LookaheadSym::Term(tok_le)],
        );
        let dec_not = alloc_decision(
            &mut ll,
            expr_id,
            e_opt_not,
            DecisionKind::Optional,
            1,
            vec![vec![vec![LookaheadSym::Term(tok_not)]]],
            vec![LookaheadSym::Term(tok_not)],
        );

        let facts = empty_facts(hir.rules.len(), hir.terminals.len());
        let plan = build_ll_plan(&hir, &facts, &ll, &schema, &trees).expect("plan");

        let list_plan = plan.rules[list_id].as_ref().expect("list plan");
        assert!(matches!(
            &list_plan.body[1],
            LlOp::Repeat {
                decision,
                min: 0,
                max: None,
                ..
            } if *decision == dec_star
        ));
        assert!(matches!(
            &list_plan.body[2],
            LlOp::Repeat {
                decision,
                min: 2,
                max: Some(4),
                ..
            } if *decision == dec_bounded
        ));

        let pratt = &plan.pratt[op_id];
        assert_eq!(pratt.led.len(), 2);
        assert_eq!(
            (
                pratt.led[0].lbp,
                pratt.led[0].rbp,
                pratt.led[0].tier_id,
                pratt.led[0].nonassoc
            ),
            (1, 2, 0, true)
        );
        assert_eq!(
            (
                pratt.led[1].lbp,
                pratt.led[1].rbp,
                pratt.led[1].tier_id,
                pratt.led[1].nonassoc
            ),
            (1, 2, 0, true)
        );
        assert!(matches!(
            pratt.led[0].op_ops.as_slice(),
            [LlOp::Choice { decision, arms }] if *decision == dec_cmp && arms.len() == 2
        ));
        assert!(matches!(
            pratt.led[1].op_ops.as_slice(),
            [LlOp::Expect(t), LlOp::Optional { decision, .. }] if *t == tok_is && *decision == dec_not
        ));
    }

    #[test]
    fn reports_diagnostic_on_mismatched_op_form() {
        let mut hir = Hir::new("bad_form", SourceMap::new());
        let tok = add_term(&mut hir, "A", "a");
        let f_op = hir.intern_field("operand");
        let r0 = RuleId::from_index(0);
        let e_tok = alloc_expr(&mut hir, ExprKind::Term(tok));

        let op_id = hir.op_rules.alloc(OpRule {
            rule: r0,
            atoms: vec![AltArm {
                expr: e_tok,
                variant: None,
                disambig: crate::hir::ArmDisambig::default(),
                span: Span::dummy(),
            }],
            tiers: vec![OpTier {
                kind: TierKind::Prefix,
                arms: vec![OpArm {
                    variant: None,
                    form: OpForm::Postfix {
                        operand_field: f_op,
                        suffix: e_tok,
                    },
                    raw_expr: e_tok,
                    disambig: crate::hir::ArmDisambig::default(),
                    span: Span::dummy(),
                }],
                span: Span::dummy(),
            }],
        });
        hir.rules.alloc(Rule {
            id: r0,
            name: "expr".to_string(),
            visibility: RuleVisibility::Normal,
            body: RuleBody::Operators(op_id),
            single_arm_disambig: crate::hir::ArmDisambig::default(),
            span: Span::dummy(),
        });
        hir.start_rule = r0;

        let mut schema = Schema::default();
        let nk = alloc_node_kind(&mut schema, "Expr", NodeOrigin::Rule(r0));
        let trees = TreePlan {
            rule_recipes: vec![TreeRecipe::Construct {
                kind: nk,
                slots: vec![],
            }],
            ..Default::default()
        };
        let ll = LlAnalysis {
            max_k: 1,
            op_rules: vec![Some(OpRuleAnalysis {
                nud_k: 1,
                led_k: 1,
                atoms: vec![vec![vec![LookaheadSym::Term(tok)]]],
                tiers: vec![vec![OpArmLookahead {
                    k: 1,
                    lookahead: vec![vec![LookaheadSym::Term(tok)]],
                }]],
            })],
            ..Default::default()
        };
        let facts = empty_facts(1, 1);

        let diags = build_ll_plan(&hir, &facts, &ll, &schema, &trees)
            .expect_err("mismatched form must error");
        assert!(diags.has_errors());
        assert!(diags.errors().any(|d| d.code == "E_LL_INVALID_OP_FORM"));
    }
}
