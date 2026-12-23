use rustc_hash::{FxHashMap, FxHashSet};

use crate::arena::{ExprId, FieldId, Idx, NodeKindId, OpRuleId, RuleId, TypeId};
use crate::diagnostic::{Diagnostic, Diagnostics};
use crate::emit::symbols::{NameCase, normalize};
use crate::hir::{AltArm, ExprKind, Hir, OpForm, RuleBody, RuleVisibility};
use crate::schema::{
    Cardinality, EnumDef, FieldType, NodeKindInfo, NodeOrigin, Schema, SchemaField, SlotRecipe,
    StructDef, TreePlan, TreeRecipe, TypeDef, VariantDef, VariantKind,
};
use crate::span::Span;

/// Infer the public AST [`Schema`] and CST [`TreePlan`] from a lowered [`Hir`].
pub fn infer_schema(hir: &Hir) -> Result<(Schema, TreePlan), Diagnostics> {
    let mut ctx = InferCtx::new(hir);
    ctx.pass1_allocate();
    ctx.pass2_infer_fields();
    ctx.allocate_terminal_node_kinds();

    if ctx.diags.has_errors() {
        Err(ctx.diags)
    } else {
        Ok((ctx.schema, ctx.trees))
    }
}

#[derive(Debug, Clone)]
enum RulePlanKind {
    Inline,
    EbnfStruct {
        type_id: TypeId,
        root_expr: ExprId,
    },
    EbnfEnum {
        type_id: TypeId,
        arms: Vec<EnumArmPlan>,
    },
    OpStruct {
        type_id: TypeId,
        op_id: OpRuleId,
    },
    OpEnum {
        type_id: TypeId,
        op_id: OpRuleId,
        atom_plans: Vec<EnumArmPlan>,
        tier_arm_plans: Vec<Vec<OpEnumArmPlan>>,
    },
}

#[derive(Debug, Clone)]
struct EnumArmPlan {
    variant_name: String,
    span: Span,
    kind: EnumArmKind,
}

#[derive(Debug, Clone)]
enum EnumArmKind {
    Inline { node_kind: NodeKindId, expr: ExprId },
    Delegate { target_rule: RuleId },
}

#[derive(Debug, Clone)]
struct OpEnumArmPlan {
    variant_name: String,
    span: Span,
    node_kind: NodeKindId,
}

#[derive(Debug, Clone)]
struct InferredField {
    field_id: FieldId,
    ty: FieldType,
    cardinality: Cardinality,
    span: Span,
}

#[derive(Debug, Clone, Default)]
struct FieldMap {
    order: Vec<FieldId>,
    entries: FxHashMap<FieldId, InferredField>,
}

impl FieldMap {
    fn new() -> Self {
        Self::default()
    }

    fn insert_or_combine(
        &mut self,
        incoming: InferredField,
        hir: &Hir,
        diags: &mut Diagnostics,
        combine: fn(Cardinality, Cardinality) -> Cardinality,
    ) {
        if let Some(existing) = self.entries.get_mut(&incoming.field_id) {
            if existing.ty != incoming.ty {
                let fname = &hir.fields[incoming.field_id];
                diags.push(
                    Diagnostic::error(
                        "E_SCHEMA_HETEROGENEOUS_FIELD",
                        format!("field `{fname}` is captured with incompatible types"),
                    )
                    .with_label(incoming.span, "conflicting capture type here")
                    .with_secondary(existing.span, "first captured with a different type here"),
                );
                return;
            }
            existing.cardinality = combine(existing.cardinality, incoming.cardinality);
        } else {
            self.order.push(incoming.field_id);
            self.entries.insert(incoming.field_id, incoming);
        }
    }

    fn into_schema_fields(self, hir: &Hir) -> Vec<SchemaField> {
        self.order
            .into_iter()
            .filter_map(|fid| self.entries.get(&fid))
            .map(|f| SchemaField {
                field_id: f.field_id,
                name: hir.fields[f.field_id].clone(),
                ty: f.ty,
                cardinality: f.cardinality,
                span: f.span,
            })
            .collect()
    }
}

struct InferCtx<'a> {
    hir: &'a Hir,
    schema: Schema,
    trees: TreePlan,
    rule_plans: Vec<RulePlanKind>,
    diags: Diagnostics,
}

impl<'a> InferCtx<'a> {
    fn new(hir: &'a Hir) -> Self {
        let mut schema = Schema {
            rule_to_type: vec![None; hir.rules.len()],
            rule_to_node_kind: vec![None; hir.rules.len()],
            ..Schema::default()
        };
        let err_nk = schema.node_kinds.alloc_with(|id| NodeKindInfo {
            id,
            name: "Error".to_string(),
            origin: NodeOrigin::Error,
        });
        debug_assert_eq!(err_nk, NodeKindId(0));

        let trees = TreePlan {
            rule_recipes: vec![TreeRecipe::transparent(); hir.rules.len()],
            variant_node_kinds: vec![Vec::new(); hir.rules.len()],
            atom_node_kinds: vec![Vec::new(); hir.op_rules.len()],
            op_arm_recipes: vec![Vec::new(); hir.op_rules.len()],
        };

        Self {
            hir,
            schema,
            trees,
            rule_plans: Vec::with_capacity(hir.rules.len()),
            diags: Diagnostics::new(),
        }
    }

    fn pass1_allocate(&mut self) {
        for (rid, rule) in self.hir.rules.iter() {
            if rule.visibility == RuleVisibility::Inline {
                if let RuleBody::Operators(op_id) = rule.body {
                    let op_rule = &self.hir.op_rules[op_id];
                    self.trees.atom_node_kinds[op_id.index()] = vec![None; op_rule.atoms.len()];
                    self.trees.op_arm_recipes[op_id.index()] = op_rule
                        .tiers
                        .iter()
                        .map(|t| vec![TreeRecipe::transparent(); t.arms.len()])
                        .collect();
                    self.diags.push(
                        Diagnostic::error(
                            "E_SCHEMA_INLINE_OP",
                            format!("precedence rule `{}` cannot be marked `inline`", rule.name),
                        )
                        .with_label(rule.span, "inline precedence rule is not supported"),
                    );
                }
                self.rule_plans.push(RulePlanKind::Inline);
                continue;
            }

            let rule_pascal = to_pascal(&rule.name, "Rule");
            match rule.body {
                RuleBody::Ebnf(root_expr) => {
                    let plan = self.classify_ebnf_rule(rid, &rule_pascal, root_expr);
                    self.rule_plans.push(plan);
                }
                RuleBody::Operators(op_id) => {
                    let plan = self.classify_op_rule(rid, &rule_pascal, op_id);
                    self.rule_plans.push(plan);
                }
            }
        }
    }

    fn classify_ebnf_rule(
        &mut self,
        rid: RuleId,
        rule_pascal: &str,
        root_expr: ExprId,
    ) -> RulePlanKind {
        if let ExprKind::Alt(arms) = &self.hir.exprs[root_expr].kind
            && arms.iter().any(|a| a.variant.is_some())
        {
            let first_with_variant = arms.iter().find(|a| a.variant.is_some()).expect("any");
            let mut missing_variant = false;
            for arm in arms {
                if arm.variant.is_none() {
                    missing_variant = true;
                    self.diags.push(
                        Diagnostic::error(
                            "E_SCHEMA_MIXED_VARIANTS",
                            format!(
                                "rule `{}` mixes tagged (`-> Variant`) and untagged arms",
                                self.hir.rules[rid].name
                            ),
                        )
                        .with_label(arm.span, "missing `-> Variant` tag on this arm")
                        .with_secondary(
                            first_with_variant.span,
                            "variant tag declared on this arm",
                        ),
                    );
                }
            }

            let mut seen_variants: FxHashMap<String, Span> = FxHashMap::default();
            let mut seen_delegates: FxHashMap<RuleId, (String, Span)> = FxHashMap::default();
            let mut arm_plans = Vec::with_capacity(arms.len());
            let mut arm_nks = Vec::with_capacity(arms.len());

            for (idx, arm) in arms.iter().enumerate() {
                let raw_name = arm
                    .variant
                    .clone()
                    .unwrap_or_else(|| format!("Arm{}", idx + 1));
                let var_pascal = to_pascal(&raw_name, "Variant");
                if !missing_variant || arm.variant.is_some() {
                    if let Some(&prev_span) = seen_variants.get(&var_pascal) {
                        self.diags.push(
                            Diagnostic::error(
                                "E_SCHEMA_DUP_VARIANT",
                                format!(
                                    "duplicate variant `{var_pascal}` in rule `{}`",
                                    self.hir.rules[rid].name
                                ),
                            )
                            .with_label(arm.span, "duplicate variant name")
                            .with_secondary(prev_span, "first declared here"),
                        );
                    } else {
                        seen_variants.insert(var_pascal.clone(), arm.span);
                    }
                }

                if let Some(target_rule) = self.detect_delegate_target(arm.expr) {
                    if let Some((prev_var, prev_span)) = seen_delegates.get(&target_rule) {
                        self.diags.push(
                            Diagnostic::error(
                                "E_SCHEMA_DUP_DELEGATE",
                                format!(
                                    "rule `{}` delegates to `{}` in multiple variants (`{prev_var}` and `{var_pascal}`)",
                                    self.hir.rules[rid].name,
                                    self.hir.rules[target_rule].name
                                ),
                            )
                            .with_label(arm.span, "ambiguous delegating variant")
                            .with_secondary(*prev_span, "target rule already delegated here"),
                        );
                    } else {
                        seen_delegates.insert(target_rule, (var_pascal.clone(), arm.span));
                    }
                    arm_nks.push(None);
                    arm_plans.push(EnumArmPlan {
                        variant_name: var_pascal,
                        span: arm.span,
                        kind: EnumArmKind::Delegate { target_rule },
                    });
                } else {
                    let nk = self.alloc_variant_node_kind(rid, rule_pascal, &var_pascal);
                    arm_nks.push(Some(nk));
                    arm_plans.push(EnumArmPlan {
                        variant_name: var_pascal,
                        span: arm.span,
                        kind: EnumArmKind::Inline {
                            node_kind: nk,
                            expr: arm.expr,
                        },
                    });
                }
            }

            let type_id = self.schema.types.alloc(TypeDef::Enum(EnumDef {
                name: rule_pascal.to_string(),
                rule: rid,
                variants: Vec::new(),
            }));
            self.schema.rule_to_type[rid.index()] = Some(type_id);
            self.schema.rule_to_node_kind[rid.index()] = None;
            self.trees.rule_recipes[rid.index()] = TreeRecipe::transparent();
            self.trees.variant_node_kinds[rid.index()] = arm_nks;

            return RulePlanKind::EbnfEnum {
                type_id,
                arms: arm_plans,
            };
        }

        let nk = self.alloc_rule_node_kind(rid, rule_pascal);
        let type_id = self.schema.types.alloc(TypeDef::Struct(StructDef {
            name: rule_pascal.to_string(),
            rule: rid,
            node_kind: nk,
            fields: Vec::new(),
        }));
        self.schema.rule_to_type[rid.index()] = Some(type_id);
        self.schema.rule_to_node_kind[rid.index()] = Some(nk);
        self.trees.rule_recipes[rid.index()] = TreeRecipe::Construct {
            kind: nk,
            slots: top_level_slots(self.hir, root_expr),
        };

        RulePlanKind::EbnfStruct { type_id, root_expr }
    }

    fn classify_op_rule(
        &mut self,
        rid: RuleId,
        rule_pascal: &str,
        op_id: OpRuleId,
    ) -> RulePlanKind {
        let op_rule = &self.hir.op_rules[op_id];
        let any_variant = op_rule.atoms.iter().any(|a| a.variant.is_some())
            || op_rule
                .tiers
                .iter()
                .any(|t| t.arms.iter().any(|a| a.variant.is_some()));

        if any_variant {
            let first_with_variant = op_rule
                .atoms
                .iter()
                .find_map(|a| a.variant.as_ref().map(|_| a.span))
                .or_else(|| {
                    op_rule.tiers.iter().find_map(|t| {
                        t.arms
                            .iter()
                            .find_map(|a| a.variant.as_ref().map(|_| a.span))
                    })
                })
                .expect("any_variant");

            let mut missing_variant = false;
            for atom in &op_rule.atoms {
                if atom.variant.is_none() {
                    missing_variant = true;
                    self.diags.push(
                        Diagnostic::error(
                            "E_SCHEMA_MIXED_VARIANTS",
                            format!(
                                "precedence rule `{}` mixes tagged (`-> Variant`) and untagged arms",
                                self.hir.rules[rid].name
                            ),
                        )
                        .with_label(atom.span, "missing `-> Variant` tag on atom")
                        .with_secondary(first_with_variant, "variant tag declared here"),
                    );
                }
            }
            for tier in &op_rule.tiers {
                for arm in &tier.arms {
                    if arm.variant.is_none() {
                        missing_variant = true;
                        self.diags.push(
                            Diagnostic::error(
                                "E_SCHEMA_MIXED_VARIANTS",
                                format!(
                                    "precedence rule `{}` mixes tagged (`-> Variant`) and untagged arms",
                                    self.hir.rules[rid].name
                                ),
                            )
                            .with_label(arm.span, "missing `-> Variant` tag on operator arm")
                            .with_secondary(first_with_variant, "variant tag declared here"),
                        );
                    }
                }
            }

            let mut seen_variants: FxHashMap<String, Span> = FxHashMap::default();
            let mut seen_delegates: FxHashMap<RuleId, (String, Span)> = FxHashMap::default();
            let mut atom_plans = Vec::with_capacity(op_rule.atoms.len());
            let mut atom_nks = Vec::with_capacity(op_rule.atoms.len());

            for (idx, atom) in op_rule.atoms.iter().enumerate() {
                let raw_name = atom
                    .variant
                    .clone()
                    .unwrap_or_else(|| format!("Atom{}", idx + 1));
                let var_pascal = to_pascal(&raw_name, "Variant");
                if !missing_variant || atom.variant.is_some() {
                    if let Some(&prev_span) = seen_variants.get(&var_pascal) {
                        self.diags.push(
                            Diagnostic::error(
                                "E_SCHEMA_DUP_VARIANT",
                                format!(
                                    "duplicate variant `{var_pascal}` in rule `{}`",
                                    self.hir.rules[rid].name
                                ),
                            )
                            .with_label(atom.span, "duplicate variant name")
                            .with_secondary(prev_span, "first declared here"),
                        );
                    } else {
                        seen_variants.insert(var_pascal.clone(), atom.span);
                    }
                }

                if let Some(target_rule) = self.detect_delegate_target(atom.expr) {
                    if let Some((prev_var, prev_span)) = seen_delegates.get(&target_rule) {
                        self.diags.push(
                            Diagnostic::error(
                                "E_SCHEMA_DUP_DELEGATE",
                                format!(
                                    "rule `{}` delegates to `{}` in multiple variants (`{prev_var}` and `{var_pascal}`)",
                                    self.hir.rules[rid].name,
                                    self.hir.rules[target_rule].name
                                ),
                            )
                            .with_label(atom.span, "ambiguous delegating variant")
                            .with_secondary(*prev_span, "target rule already delegated here"),
                        );
                    } else {
                        seen_delegates.insert(target_rule, (var_pascal.clone(), atom.span));
                    }
                    atom_nks.push(None);
                    atom_plans.push(EnumArmPlan {
                        variant_name: var_pascal,
                        span: atom.span,
                        kind: EnumArmKind::Delegate { target_rule },
                    });
                } else {
                    let nk = self.alloc_variant_node_kind(rid, rule_pascal, &var_pascal);
                    atom_nks.push(Some(nk));
                    atom_plans.push(EnumArmPlan {
                        variant_name: var_pascal,
                        span: atom.span,
                        kind: EnumArmKind::Inline {
                            node_kind: nk,
                            expr: atom.expr,
                        },
                    });
                }
            }

            let mut tier_arm_plans = Vec::with_capacity(op_rule.tiers.len());
            let mut tier_recipes = Vec::with_capacity(op_rule.tiers.len());
            for (ti, tier) in op_rule.tiers.iter().enumerate() {
                let mut cur_plans = Vec::with_capacity(tier.arms.len());
                let mut cur_recipes = Vec::with_capacity(tier.arms.len());
                for (ai, arm) in tier.arms.iter().enumerate() {
                    let raw_name = arm
                        .variant
                        .clone()
                        .unwrap_or_else(|| format!("Tier{}Arm{}", ti + 1, ai + 1));
                    let var_pascal = to_pascal(&raw_name, "Variant");
                    if !missing_variant || arm.variant.is_some() {
                        if let Some(&prev_span) = seen_variants.get(&var_pascal) {
                            self.diags.push(
                                Diagnostic::error(
                                    "E_SCHEMA_DUP_VARIANT",
                                    format!(
                                        "duplicate variant `{var_pascal}` in rule `{}`",
                                        self.hir.rules[rid].name
                                    ),
                                )
                                .with_label(arm.span, "duplicate variant name")
                                .with_secondary(prev_span, "first declared here"),
                            );
                        } else {
                            seen_variants.insert(var_pascal.clone(), arm.span);
                        }
                    }

                    let nk = self.alloc_variant_node_kind(rid, rule_pascal, &var_pascal);
                    cur_recipes.push(TreeRecipe::Construct {
                        kind: nk,
                        slots: op_arm_slots(self.hir, &arm.form),
                    });
                    cur_plans.push(OpEnumArmPlan {
                        variant_name: var_pascal,
                        span: arm.span,
                        node_kind: nk,
                    });
                }
                tier_arm_plans.push(cur_plans);
                tier_recipes.push(cur_recipes);
            }

            let type_id = self.schema.types.alloc(TypeDef::Enum(EnumDef {
                name: rule_pascal.to_string(),
                rule: rid,
                variants: Vec::new(),
            }));
            self.schema.rule_to_type[rid.index()] = Some(type_id);
            self.schema.rule_to_node_kind[rid.index()] = None;
            self.trees.rule_recipes[rid.index()] = TreeRecipe::transparent();
            self.trees.atom_node_kinds[op_id.index()] = atom_nks;
            self.trees.op_arm_recipes[op_id.index()] = tier_recipes;

            return RulePlanKind::OpEnum {
                type_id,
                op_id,
                atom_plans,
                tier_arm_plans,
            };
        }

        let nk = self.alloc_rule_node_kind(rid, rule_pascal);
        let type_id = self.schema.types.alloc(TypeDef::Struct(StructDef {
            name: rule_pascal.to_string(),
            rule: rid,
            node_kind: nk,
            fields: Vec::new(),
        }));
        self.schema.rule_to_type[rid.index()] = Some(type_id);
        self.schema.rule_to_node_kind[rid.index()] = Some(nk);
        self.trees.rule_recipes[rid.index()] = TreeRecipe::Construct {
            kind: nk,
            slots: Vec::new(),
        };
        self.trees.atom_node_kinds[op_id.index()] = vec![Some(nk); op_rule.atoms.len()];
        self.trees.op_arm_recipes[op_id.index()] = op_rule
            .tiers
            .iter()
            .map(|tier| {
                tier.arms
                    .iter()
                    .map(|arm| TreeRecipe::Construct {
                        kind: nk,
                        slots: op_arm_slots(self.hir, &arm.form),
                    })
                    .collect()
            })
            .collect();

        RulePlanKind::OpStruct { type_id, op_id }
    }

    fn detect_delegate_target(&self, expr: ExprId) -> Option<RuleId> {
        if let ExprKind::Rule(target) = self.hir.exprs[expr].kind
            && self.hir.rules[target].visibility == RuleVisibility::Normal
        {
            Some(target)
        } else {
            None
        }
    }

    fn alloc_rule_node_kind(&mut self, rule: RuleId, name: &str) -> NodeKindId {
        self.schema.node_kinds.alloc_with(|id| NodeKindInfo {
            id,
            name: name.to_string(),
            origin: NodeOrigin::Rule(rule),
        })
    }

    fn alloc_variant_node_kind(
        &mut self,
        rule: RuleId,
        rule_pascal: &str,
        var_pascal: &str,
    ) -> NodeKindId {
        self.schema.node_kinds.alloc_with(|id| NodeKindInfo {
            id,
            name: format!("{rule_pascal}{var_pascal}"),
            origin: NodeOrigin::Variant {
                rule,
                variant: var_pascal.to_string(),
            },
        })
    }

    fn allocate_terminal_node_kinds(&mut self) {
        self.schema.term_to_node_kind = Vec::with_capacity(self.hir.terminals.len());
        for (tid, term) in self.hir.terminals.iter() {
            let nk = self.schema.node_kinds.alloc_with(|id| NodeKindInfo {
                id,
                name: term.name.clone(),
                origin: NodeOrigin::Terminal(tid),
            });
            self.schema.term_to_node_kind.push(nk);
        }
    }

    fn pass2_infer_fields(&mut self) {
        let plans = std::mem::take(&mut self.rule_plans);
        for (idx, plan) in plans.iter().enumerate() {
            let rid = RuleId::from_index(idx);
            match plan {
                RulePlanKind::Inline => {
                    if let RuleBody::Ebnf(expr) = self.hir.rules[rid].body {
                        let mut visiting = FxHashSet::default();
                        visiting.insert(rid);
                        let _ = self.infer_expr_fields(expr, &mut visiting);
                    }
                }
                RulePlanKind::EbnfStruct {
                    type_id, root_expr, ..
                } => {
                    let mut visiting = FxHashSet::default();
                    let fields = self
                        .infer_expr_fields(*root_expr, &mut visiting)
                        .into_schema_fields(self.hir);
                    if let TypeDef::Struct(s) = &mut self.schema.types[*type_id] {
                        s.fields = fields;
                    }
                }
                RulePlanKind::EbnfEnum { type_id, arms } => {
                    let mut variants = Vec::with_capacity(arms.len());
                    for arm in arms {
                        let kind = match arm.kind {
                            EnumArmKind::Inline { node_kind, expr } => {
                                let mut visiting = FxHashSet::default();
                                let fields = self
                                    .infer_expr_fields(expr, &mut visiting)
                                    .into_schema_fields(self.hir);
                                VariantKind::Inline { node_kind, fields }
                            }
                            EnumArmKind::Delegate { target_rule } => VariantKind::Delegate {
                                target_rule,
                                target_type: self.schema.rule_to_type[target_rule.index()]
                                    .expect("non-inline rule has TypeId"),
                            },
                        };
                        variants.push(VariantDef {
                            name: arm.variant_name.clone(),
                            kind,
                            span: arm.span,
                        });
                    }
                    if let TypeDef::Enum(e) = &mut self.schema.types[*type_id] {
                        e.variants = variants;
                    }
                }
                RulePlanKind::OpStruct { type_id, op_id, .. } => {
                    let self_type = *type_id;
                    let op_rule = &self.hir.op_rules[*op_id];
                    let mut arm_maps = Vec::new();
                    for atom in &op_rule.atoms {
                        let mut visiting = FxHashSet::default();
                        arm_maps.push(self.infer_expr_fields(atom.expr, &mut visiting));
                    }
                    for tier in &op_rule.tiers {
                        for arm in &tier.arms {
                            arm_maps.push(self.infer_op_arm_fields(self_type, &arm.form, arm.span));
                        }
                    }
                    let combined = self.combine_alt_maps(&arm_maps);
                    let fields = combined.into_schema_fields(self.hir);
                    if let TypeDef::Struct(s) = &mut self.schema.types[*type_id] {
                        s.fields = fields;
                    }
                }
                RulePlanKind::OpEnum {
                    type_id,
                    op_id,
                    atom_plans,
                    tier_arm_plans,
                } => {
                    let self_type = *type_id;
                    let op_rule = &self.hir.op_rules[*op_id];
                    let mut variants = Vec::new();

                    for atom_plan in atom_plans {
                        let kind = match atom_plan.kind {
                            EnumArmKind::Inline { node_kind, expr } => {
                                let mut visiting = FxHashSet::default();
                                let fields = self
                                    .infer_expr_fields(expr, &mut visiting)
                                    .into_schema_fields(self.hir);
                                VariantKind::Inline { node_kind, fields }
                            }
                            EnumArmKind::Delegate { target_rule } => VariantKind::Delegate {
                                target_rule,
                                target_type: self.schema.rule_to_type[target_rule.index()]
                                    .expect("non-inline rule has TypeId"),
                            },
                        };
                        variants.push(VariantDef {
                            name: atom_plan.variant_name.clone(),
                            kind,
                            span: atom_plan.span,
                        });
                    }

                    for (ti, tier) in op_rule.tiers.iter().enumerate() {
                        for (ai, arm) in tier.arms.iter().enumerate() {
                            let plan_arm = &tier_arm_plans[ti][ai];
                            let fields = self
                                .infer_op_arm_fields(self_type, &arm.form, arm.span)
                                .into_schema_fields(self.hir);
                            variants.push(VariantDef {
                                name: plan_arm.variant_name.clone(),
                                kind: VariantKind::Inline {
                                    node_kind: plan_arm.node_kind,
                                    fields,
                                },
                                span: plan_arm.span,
                            });
                        }
                    }

                    if let TypeDef::Enum(e) = &mut self.schema.types[*type_id] {
                        e.variants = variants;
                    }
                }
            }
        }
        self.rule_plans = plans;
    }

    fn infer_op_arm_fields(&mut self, self_type: TypeId, form: &OpForm, span: Span) -> FieldMap {
        let mut out = FieldMap::new();
        let mut visiting = FxHashSet::default();
        let node_ty = FieldType::Node(self_type);

        match *form {
            OpForm::Prefix {
                head,
                operand_field,
            } => {
                let head_fields = self.infer_expr_fields(head, &mut visiting);
                self.merge_seq_map(&mut out, head_fields);
                out.insert_or_combine(
                    InferredField {
                        field_id: operand_field,
                        ty: node_ty,
                        cardinality: Cardinality::One,
                        span,
                    },
                    self.hir,
                    &mut self.diags,
                    seq_combine,
                );
            }
            OpForm::Postfix {
                operand_field,
                suffix,
            } => {
                out.insert_or_combine(
                    InferredField {
                        field_id: operand_field,
                        ty: node_ty,
                        cardinality: Cardinality::One,
                        span,
                    },
                    self.hir,
                    &mut self.diags,
                    seq_combine,
                );
                let suffix_fields = self.infer_expr_fields(suffix, &mut visiting);
                self.merge_seq_map(&mut out, suffix_fields);
            }
            OpForm::Binary {
                lhs_field,
                op,
                rhs_field,
            } => {
                out.insert_or_combine(
                    InferredField {
                        field_id: lhs_field,
                        ty: node_ty,
                        cardinality: Cardinality::One,
                        span,
                    },
                    self.hir,
                    &mut self.diags,
                    seq_combine,
                );
                let op_fields = self.infer_expr_fields(op, &mut visiting);
                self.merge_seq_map(&mut out, op_fields);
                out.insert_or_combine(
                    InferredField {
                        field_id: rhs_field,
                        ty: node_ty,
                        cardinality: Cardinality::One,
                        span,
                    },
                    self.hir,
                    &mut self.diags,
                    seq_combine,
                );
            }
            OpForm::Ternary {
                test_field,
                first,
                mid_field,
                second,
                rhs_field,
            } => {
                out.insert_or_combine(
                    InferredField {
                        field_id: test_field,
                        ty: node_ty,
                        cardinality: Cardinality::One,
                        span,
                    },
                    self.hir,
                    &mut self.diags,
                    seq_combine,
                );
                let first_fields = self.infer_expr_fields(first, &mut visiting);
                self.merge_seq_map(&mut out, first_fields);
                out.insert_or_combine(
                    InferredField {
                        field_id: mid_field,
                        ty: node_ty,
                        cardinality: Cardinality::One,
                        span,
                    },
                    self.hir,
                    &mut self.diags,
                    seq_combine,
                );
                let second_fields = self.infer_expr_fields(second, &mut visiting);
                self.merge_seq_map(&mut out, second_fields);
                out.insert_or_combine(
                    InferredField {
                        field_id: rhs_field,
                        ty: node_ty,
                        cardinality: Cardinality::One,
                        span,
                    },
                    self.hir,
                    &mut self.diags,
                    seq_combine,
                );
            }
        }

        out
    }

    fn infer_expr_fields(
        &mut self,
        expr: ExprId,
        visiting_inline: &mut FxHashSet<RuleId>,
    ) -> FieldMap {
        let expr_node = &self.hir.exprs[expr];
        let span = expr_node.span;
        match &expr_node.kind {
            ExprKind::Empty | ExprKind::Term(_) | ExprKind::Adjacent => FieldMap::new(),
            ExprKind::And(body) | ExprKind::Not(body) => {
                self.reject_labels_in_predicate(*body);
                FieldMap::new()
            }
            ExprKind::Rule(rid) => {
                let rule = &self.hir.rules[*rid];
                if rule.visibility != RuleVisibility::Inline {
                    return FieldMap::new();
                }
                if !visiting_inline.insert(*rid) {
                    return FieldMap::new();
                }
                let forwarded = match rule.body {
                    RuleBody::Ebnf(body_expr) => self.infer_expr_fields(body_expr, visiting_inline),
                    RuleBody::Operators(_) => FieldMap::new(),
                };
                visiting_inline.remove(rid);
                forwarded
            }
            ExprKind::Label { field, body } => {
                let mut out = FieldMap::new();
                if let Some((ty, cardinality)) = self.infer_label_target(*field, *body, span) {
                    out.insert_or_combine(
                        InferredField {
                            field_id: *field,
                            ty,
                            cardinality,
                            span,
                        },
                        self.hir,
                        &mut self.diags,
                        seq_combine,
                    );
                }
                out
            }
            ExprKind::Seq(items) => {
                let mut out = FieldMap::new();
                for &item in items {
                    let sub = self.infer_expr_fields(item, visiting_inline);
                    self.merge_seq_map(&mut out, sub);
                }
                out
            }
            ExprKind::Repeat { body, min, max } => {
                let mut sub = self.infer_expr_fields(*body, visiting_inline);
                for entry in sub.entries.values_mut() {
                    entry.cardinality = repeat_widen(entry.cardinality, *min, *max);
                }
                sub
            }
            ExprKind::Alt(arms) => {
                let arm_maps: Vec<FieldMap> = arms
                    .iter()
                    .map(|arm| self.infer_expr_fields(arm.expr, visiting_inline))
                    .collect();
                self.combine_alt_maps(&arm_maps)
            }
        }
    }

    fn merge_seq_map(&mut self, dst: &mut FieldMap, src: FieldMap) {
        for fid in src.order {
            if let Some(field) = src.entries.get(&fid) {
                dst.insert_or_combine(field.clone(), self.hir, &mut self.diags, seq_combine);
            }
        }
    }

    fn combine_alt_maps(&mut self, arm_maps: &[FieldMap]) -> FieldMap {
        let mut out = FieldMap::new();
        if arm_maps.is_empty() {
            return out;
        }

        let mut all_fields = Vec::new();
        let mut seen = FxHashSet::default();
        for map in arm_maps {
            for &fid in &map.order {
                if seen.insert(fid) {
                    all_fields.push(fid);
                }
            }
        }

        let arm_count = arm_maps.len();
        for fid in all_fields {
            let mut present_count = 0usize;
            let mut combined_ty: Option<FieldType> = None;
            let mut combined_card: Option<Cardinality> = None;
            let mut first_span = Span::dummy();

            for map in arm_maps {
                let Some(entry) = map.entries.get(&fid) else {
                    continue;
                };
                present_count += 1;
                if let Some(prev_ty) = combined_ty {
                    if prev_ty != entry.ty {
                        let fname = &self.hir.fields[fid];
                        self.diags.push(
                            Diagnostic::error(
                                "E_SCHEMA_HETEROGENEOUS_FIELD",
                                format!("field `{fname}` is captured with incompatible types across alternatives"),
                            )
                            .with_label(entry.span, "conflicting capture type here")
                            .with_secondary(first_span, "first captured with a different type here"),
                        );
                    }
                } else {
                    combined_ty = Some(entry.ty);
                    first_span = entry.span;
                }
                combined_card = Some(match combined_card {
                    None => entry.cardinality,
                    Some(prev) => alt_join(prev, entry.cardinality),
                });
            }

            if let (Some(ty), Some(mut card)) = (combined_ty, combined_card) {
                if present_count < arm_count {
                    card = join_with_zero(card);
                }
                out.order.push(fid);
                out.entries.insert(
                    fid,
                    InferredField {
                        field_id: fid,
                        ty,
                        cardinality: card,
                        span: first_span,
                    },
                );
            }
        }

        out
    }

    fn infer_label_target(
        &mut self,
        field: FieldId,
        target: ExprId,
        label_span: Span,
    ) -> Option<(FieldType, Cardinality)> {
        let field_name = &self.hir.fields[field];
        let node = &self.hir.exprs[target];
        match &node.kind {
            ExprKind::Term(_) => Some((FieldType::Token, Cardinality::One)),
            ExprKind::Rule(rid) => {
                let rule = &self.hir.rules[*rid];
                if rule.visibility == RuleVisibility::Inline {
                    self.diags.push(
                        Diagnostic::error(
                            "E_SCHEMA_LABEL_INLINE",
                            format!(
                                "cannot directly label `inline` rule `{}` with field `{field_name}`",
                                rule.name
                            ),
                        )
                        .with_label(label_span, "direct label on `inline` rule is disallowed")
                        .with_secondary(rule.span, format!("`{}` is declared `inline` here", rule.name))
                        .with_note("reference the inline rule without a label so its internal fields are forwarded, or make the rule non-inline"),
                    );
                    None
                } else {
                    let ty_id = self.schema.rule_to_type[rid.index()]?;
                    Some((FieldType::Node(ty_id), Cardinality::One))
                }
            }
            ExprKind::Repeat { body, min, max } => {
                let (ty, inner_card) = self.infer_label_target(field, *body, label_span)?;
                Some((ty, repeat_widen(inner_card, *min, *max)))
            }
            ExprKind::Alt(arms) => self.infer_label_alt_target(field, arms, label_span),
            ExprKind::Seq(_)
            | ExprKind::Empty
            | ExprKind::Label { .. }
            | ExprKind::And(_)
            | ExprKind::Not(_)
            | ExprKind::Adjacent => {
                self.diags.push(
                    Diagnostic::error(
                        "E_SCHEMA_COMPLEX_LABEL",
                        format!(
                            "field `{field_name}` cannot capture a sequence, empty, predicate, adjacency, or nested label expression"
                        ),
                    )
                    .with_label(label_span, "complex expression inside field capture")
                    .with_note("only terminals, non-inline rules, terminal-only alternations, and repeats of them can be directly labeled"),
                );
                None
            }
        }
    }

    fn reject_labels_in_predicate(&mut self, expr: ExprId) {
        let node = &self.hir.exprs[expr];
        let span = node.span;
        match &node.kind {
            ExprKind::Empty | ExprKind::Term(_) | ExprKind::Rule(_) | ExprKind::Adjacent => {}
            ExprKind::Label { field, .. } => {
                let fname = &self.hir.fields[*field];
                self.diags.push(
                    Diagnostic::error(
                        "E_SCHEMA_LABEL_IN_PREDICATE",
                        format!(
                            "field label `{fname}:` is not allowed inside a lookahead predicate"
                        ),
                    )
                    .with_label(span, "lookahead predicates do not construct CST edges"),
                );
            }
            ExprKind::Seq(items) => {
                let items = items.clone();
                for item in items {
                    self.reject_labels_in_predicate(item);
                }
            }
            ExprKind::Alt(arms) => {
                let exprs: Vec<ExprId> = arms.iter().map(|a| a.expr).collect();
                for e in exprs {
                    self.reject_labels_in_predicate(e);
                }
            }
            ExprKind::Repeat { body, .. } | ExprKind::And(body) | ExprKind::Not(body) => {
                let body = *body;
                self.reject_labels_in_predicate(body);
            }
        }
    }

    fn infer_label_alt_target(
        &mut self,
        field: FieldId,
        arms: &[AltArm],
        label_span: Span,
    ) -> Option<(FieldType, Cardinality)> {
        if arms.is_empty() {
            self.diags.push(
                Diagnostic::error(
                    "E_SCHEMA_COMPLEX_LABEL",
                    format!(
                        "field `{}` cannot capture an empty alternation",
                        self.hir.fields[field]
                    ),
                )
                .with_label(label_span, "empty alternation inside label"),
            );
            return None;
        }

        let mut unified_ty: Option<FieldType> = None;
        let mut unified_card: Option<Cardinality> = None;
        let mut has_error = false;

        for arm in arms {
            let Some((ty, card)) = self.infer_label_target(field, arm.expr, arm.span) else {
                has_error = true;
                continue;
            };
            if let Some(prev_ty) = unified_ty {
                if prev_ty != ty {
                    has_error = true;
                    self.diags.push(
                        Diagnostic::error(
                            "E_SCHEMA_COMPLEX_LABEL",
                            format!(
                                "field `{}` captures heterogeneous alternatives inside a single label",
                                self.hir.fields[field]
                            ),
                        )
                        .with_label(arm.span, "incompatible alternative inside label")
                        .with_secondary(label_span, "label declared here"),
                    );
                }
            } else {
                unified_ty = Some(ty);
            }
            unified_card = Some(match unified_card {
                None => card,
                Some(prev) => alt_join(prev, card),
            });
        }

        if has_error {
            None
        } else {
            unified_ty.zip(unified_card)
        }
    }
}

#[inline]
fn seq_combine(a: Cardinality, b: Cardinality) -> Cardinality {
    match (a, b) {
        (Cardinality::One, Cardinality::One) => Cardinality::Many,
        (Cardinality::One, _) | (_, Cardinality::One) => Cardinality::OneOrMore,
        (Cardinality::OneOrMore, _) | (_, Cardinality::OneOrMore) => Cardinality::OneOrMore,
        (Cardinality::Optional | Cardinality::Many, Cardinality::Optional | Cardinality::Many) => {
            Cardinality::Many
        }
    }
}

#[inline]
fn alt_join(a: Cardinality, b: Cardinality) -> Cardinality {
    match (a, b) {
        (Cardinality::One, Cardinality::One) => Cardinality::One,
        (Cardinality::One | Cardinality::Optional, Cardinality::One | Cardinality::Optional) => {
            Cardinality::Optional
        }
        (Cardinality::One | Cardinality::OneOrMore, Cardinality::One | Cardinality::OneOrMore) => {
            Cardinality::OneOrMore
        }
        _ => Cardinality::Many,
    }
}

#[inline]
fn join_with_zero(c: Cardinality) -> Cardinality {
    match c {
        Cardinality::One | Cardinality::Optional => Cardinality::Optional,
        Cardinality::OneOrMore | Cardinality::Many => Cardinality::Many,
    }
}

#[inline]
fn repeat_widen(c: Cardinality, min: u32, max: Option<u32>) -> Cardinality {
    match (min, max) {
        (0, Some(1)) => join_with_zero(c),
        (0, None) => Cardinality::Many,
        (1.., None) => match c {
            Cardinality::One | Cardinality::OneOrMore => Cardinality::OneOrMore,
            Cardinality::Optional | Cardinality::Many => Cardinality::Many,
        },
        (0, Some(m)) if m > 1 => Cardinality::Many,
        (_, Some(m)) if m > 1 => match c {
            Cardinality::One | Cardinality::OneOrMore => Cardinality::OneOrMore,
            Cardinality::Optional | Cardinality::Many => Cardinality::Many,
        },
        _ => c,
    }
}

fn top_level_slots(hir: &Hir, expr: ExprId) -> Vec<SlotRecipe> {
    let mut slots = Vec::new();
    collect_slots_at(hir, expr, 0, &mut slots);
    slots
}

fn collect_slots_at(hir: &Hir, expr: ExprId, base_slot: u16, out: &mut Vec<SlotRecipe>) -> u16 {
    match &hir.exprs[expr].kind {
        ExprKind::Seq(items) => {
            let mut cur = base_slot;
            for &item in items {
                if let ExprKind::Label { field, .. } = hir.exprs[item].kind {
                    out.push(SlotRecipe { slot: cur, field });
                }
                cur += 1;
            }
            cur - base_slot
        }
        ExprKind::Label { field, .. } => {
            out.push(SlotRecipe {
                slot: base_slot,
                field: *field,
            });
            1
        }
        ExprKind::Empty => 0,
        _ => 1,
    }
}

fn op_arm_slots(hir: &Hir, form: &OpForm) -> Vec<SlotRecipe> {
    let mut slots = Vec::new();
    let mut cur = 0u16;
    match *form {
        OpForm::Prefix {
            head,
            operand_field,
        } => {
            cur += collect_slots_at(hir, head, cur, &mut slots);
            slots.push(SlotRecipe {
                slot: cur,
                field: operand_field,
            });
        }
        OpForm::Postfix {
            operand_field,
            suffix,
        } => {
            slots.push(SlotRecipe {
                slot: cur,
                field: operand_field,
            });
            cur += 1;
            collect_slots_at(hir, suffix, cur, &mut slots);
        }
        OpForm::Binary {
            lhs_field,
            op,
            rhs_field,
        } => {
            slots.push(SlotRecipe {
                slot: cur,
                field: lhs_field,
            });
            cur += 1;
            cur += collect_slots_at(hir, op, cur, &mut slots);
            slots.push(SlotRecipe {
                slot: cur,
                field: rhs_field,
            });
        }
        OpForm::Ternary {
            test_field,
            first,
            mid_field,
            second,
            rhs_field,
        } => {
            slots.push(SlotRecipe {
                slot: cur,
                field: test_field,
            });
            cur += 1;
            cur += collect_slots_at(hir, first, cur, &mut slots);
            slots.push(SlotRecipe {
                slot: cur,
                field: mid_field,
            });
            cur += 1;
            cur += collect_slots_at(hir, second, cur, &mut slots);
            slots.push(SlotRecipe {
                slot: cur,
                field: rhs_field,
            });
        }
    }
    slots
}

#[inline]
fn to_pascal(name: &str, fallback: &str) -> String {
    normalize(name, NameCase::Pascal, fallback)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::hir::lower_grammar;
    use crate::span::MemorySourceProvider;

    fn lower_src(src: &str) -> Hir {
        lower_grammar("test", "test.ehwaz", src, &MemorySourceProvider::new())
            .expect("grammar should lower cleanly")
    }

    fn find_type<'a>(schema: &'a Schema, name: &str) -> &'a TypeDef {
        schema
            .types
            .values()
            .iter()
            .find(|t| t.name() == name)
            .unwrap_or_else(|| panic!("missing type `{name}`"))
    }

    #[test]
    fn infers_struct_enum_and_delegating_variants() {
        let src = r#"
            IDENT = /[a-z]+/
            INT = /[0-9]+/
            start program = stmts:stmt*
            stmt = expr -> Expr
                 | "let" name:IDENT "=" value:expr ";" -> Let
                 | "empty" ";" -> Empty
            expr = val:INT
        "#;
        let hir = lower_src(src);
        let (schema, trees) = infer_schema(&hir).expect("schema inference should succeed");

        assert_eq!(schema.node_kinds[NodeKindId(0)].origin, NodeOrigin::Error);
        assert_eq!(schema.node_kinds[NodeKindId(0)].name, "Error");
        assert_eq!(schema.term_to_node_kind.len(), hir.terminals.len());

        let TypeDef::Struct(prog) = find_type(&schema, "Program") else {
            panic!("expected Program struct");
        };
        assert_eq!(prog.fields.len(), 1);
        assert_eq!(prog.fields[0].name, "stmts");
        assert_eq!(prog.fields[0].cardinality, Cardinality::Many);
        assert_eq!(
            prog.fields[0].ty,
            FieldType::Node(schema.rule_to_type[prog.rule.index() + 1].unwrap())
        );

        let TypeDef::Enum(stmt) = find_type(&schema, "Stmt") else {
            panic!("expected Stmt enum");
        };
        assert!(schema.rule_to_node_kind[stmt.rule.index()].is_none());
        assert_eq!(stmt.variants.len(), 3);

        // Variant 0: `expr -> Expr` is delegating!
        assert_eq!(stmt.variants[0].name, "Expr");
        assert!(matches!(
            stmt.variants[0].kind,
            VariantKind::Delegate { .. }
        ));
        assert_eq!(trees.variant_node_kind(stmt.rule, 0), None);

        // Variant 1: `Let` is inline with `StmtLet`
        assert_eq!(stmt.variants[1].name, "Let");
        match &stmt.variants[1].kind {
            VariantKind::Inline { node_kind, fields } => {
                assert_eq!(schema.node_kinds[*node_kind].name, "StmtLet");
                assert_eq!(trees.variant_node_kind(stmt.rule, 1), Some(*node_kind));
                assert_eq!(fields.len(), 2);
                assert_eq!(fields[0].name, "name");
                assert_eq!(fields[0].ty, FieldType::Token);
                assert_eq!(fields[1].name, "value");
                assert!(matches!(fields[1].ty, FieldType::Node(_)));
            }
            other => panic!("expected Inline Let, got {other:?}"),
        }

        // Variant 2: `Empty`
        assert_eq!(stmt.variants[2].name, "Empty");
        match &stmt.variants[2].kind {
            VariantKind::Inline { node_kind, fields } => {
                assert_eq!(schema.node_kinds[*node_kind].name, "StmtEmpty");
                assert!(fields.is_empty());
            }
            other => panic!("expected Inline Empty, got {other:?}"),
        }
    }

    #[test]
    fn infers_op_rule_enum_and_struct_modes() {
        // Mode 1: Enum OpRule with delegating atom + inline atom + prefix + binary
        let enum_src = r#"
            INT = /[0-9]+/
            start expr = lit -> Lit
                       | "(" inner:expr ")" -> Paren
              > prefix op:"-" expr -> Neg
              > left lhs:expr op:("+" | "-") rhs:expr -> Bin
            lit = val:INT
        "#;
        let enum_hir = lower_src(enum_src);
        let (schema, trees) = infer_schema(&enum_hir).expect("enum op rule should succeed");
        let TypeDef::Enum(expr_enum) = find_type(&schema, "Expr") else {
            panic!("expected Enum for expr");
        };
        assert_eq!(expr_enum.variants.len(), 4);
        assert_eq!(expr_enum.variants[0].name, "Lit");
        assert!(matches!(
            expr_enum.variants[0].kind,
            VariantKind::Delegate { .. }
        ));
        assert_eq!(trees.atom_node_kind(OpRuleId(0), 0), None);
        assert_eq!(
            schema.node_kinds[trees.atom_node_kind(OpRuleId(0), 1).unwrap()].name,
            "ExprParen"
        );
        match &expr_enum.variants[3].kind {
            VariantKind::Inline { node_kind, fields } => {
                assert_eq!(schema.node_kinds[*node_kind].name, "ExprBin");
                assert_eq!(fields.len(), 3);
                assert_eq!(fields[0].name, "lhs");
                assert_eq!(fields[1].name, "op");
                assert_eq!(fields[1].ty, FieldType::Token);
                assert_eq!(fields[2].name, "rhs");
            }
            other => panic!("expected Inline Bin, got {other:?}"),
        }
        assert!(matches!(
            trees.op_arm_recipe(OpRuleId(0), 1, 0),
            TreeRecipe::Construct { slots, .. } if slots.len() == 3
        ));

        // Mode 2: Struct OpRule (no variants anywhere)
        let struct_src = r#"
            INT = /[0-9]+/
            start expr = val:INT
                       | "(" expr ")"
              > left expr "+" expr
        "#;
        let struct_hir = lower_src(struct_src);
        let (schema2, trees2) = infer_schema(&struct_hir).expect("struct op rule should succeed");
        let TypeDef::Struct(expr_struct) = find_type(&schema2, "Expr") else {
            panic!("expected Struct for expr");
        };
        let nk = expr_struct.node_kind;
        assert_eq!(schema2.node_kinds[nk].name, "Expr");
        assert_eq!(trees2.atom_node_kind(OpRuleId(0), 0), Some(nk));
        assert_eq!(trees2.atom_node_kind(OpRuleId(0), 1), Some(nk));
        assert!(matches!(
            trees2.op_arm_recipe(OpRuleId(0), 0, 0),
            TreeRecipe::Construct { kind, .. } if *kind == nk
        ));
        // `val`, `lhs`, `rhs` are present in some arms -> Optional
        assert_eq!(expr_struct.fields.len(), 3);
        assert!(
            expr_struct
                .fields
                .iter()
                .all(|f| f.cardinality == Cardinality::Optional)
        );
    }

    #[test]
    fn inline_forwarding_repeated_captures_and_partial_inner_alt() {
        let src = r#"
            use std.sep_by
            IDENT = /[a-z]+/
            INT = /[0-9]+/
            inline kv = k:IDENT ":" v:INT
            start obj = "{" sep_by<kv, ","> "}"
                      | "[" items:INT ("," items:INT)* "]"
                      | "(" (pair:IDENT "," pair:IDENT) ")"
                      | "<" (left:IDENT | right:INT) ">"
        "#;
        let hir = lower_src(src);
        let (schema, _) = infer_schema(&hir).expect("schema inference succeeds");

        // Inline rule `kv` has no TypeId or NodeKindId
        let kv_rid = hir
            .rules
            .iter()
            .find(|(_, r)| r.name == "kv")
            .map(|(id, _)| id)
            .unwrap();
        assert_eq!(schema.rule_to_type[kv_rid.index()], None);
        assert_eq!(schema.rule_to_node_kind[kv_rid.index()], None);

        let TypeDef::Struct(obj) = find_type(&schema, "Obj") else {
            panic!("expected Obj struct");
        };
        let field_map: FxHashMap<&str, &SchemaField> =
            obj.fields.iter().map(|f| (f.name.as_str(), f)).collect();

        // Forwarded from `sep_by<kv, ",">` (`kv` once + `kv` many -> OneOrMore, inside 1 of 4 outer alts -> Many)
        assert_eq!(field_map["k"].cardinality, Cardinality::Many);
        assert_eq!(field_map["v"].cardinality, Cardinality::Many);

        // `items:INT ("," items:INT)*` -> One + Many = OneOrMore, inside 1 of 4 outer alts -> Many;
        // verify One + Many in isolation too!
        assert_eq!(field_map["left"].cardinality, Cardinality::Optional);
        assert_eq!(field_map["right"].cardinality, Cardinality::Optional);

        // Isolated single-arm checks for One+Many -> OneOrMore and One+One -> Many:
        let isolated = r#"
            use std.sep_by
            IDENT = /[a-z]+/
            INT = /[0-9]+/
            inline kv = k:IDENT ":" v:INT
            start entry = "{" sep_by<kv, ","> "}" pair:pair_rule opt:opt_rule
            pair_rule = x:INT "," x:INT
            opt_rule = (a:INT | b:IDENT)
        "#;
        let iso_hir = lower_src(isolated);
        let (iso_schema, _) = infer_schema(&iso_hir).expect("isolated schema succeeds");
        let TypeDef::Struct(entry) = find_type(&iso_schema, "Entry") else {
            panic!("expected Entry struct");
        };
        let ef: FxHashMap<&str, &SchemaField> =
            entry.fields.iter().map(|f| (f.name.as_str(), f)).collect();
        assert_eq!(ef["k"].cardinality, Cardinality::OneOrMore);
        assert_eq!(ef["v"].cardinality, Cardinality::OneOrMore);

        let TypeDef::Struct(pair_s) = find_type(&iso_schema, "PairRule") else {
            panic!("expected PairRule struct");
        };
        assert_eq!(pair_s.fields[0].name, "x");
        assert_eq!(pair_s.fields[0].cardinality, Cardinality::Many);

        let TypeDef::Struct(opt_s) = find_type(&iso_schema, "OptRule") else {
            panic!("expected OptRule struct");
        };
        assert_eq!(opt_s.fields[0].cardinality, Cardinality::Optional);
        assert_eq!(opt_s.fields[1].cardinality, Cardinality::Optional);
    }

    #[test]
    fn rejects_mixed_variants_label_inline_complex_label_and_heterogeneous_field() {
        // 1. Mixed variants
        let mixed = lower_src(
            r#"
            INT = /[0-9]+/
            start expr = INT -> Int | "(" expr ")"
        "#,
        );
        let diags = infer_schema(&mixed).expect_err("mixed variants must fail");
        assert!(diags.errors().any(|d| d.code == "E_SCHEMA_MIXED_VARIANTS"));

        // 2. Direct labeling of an inline rule
        let label_inline = lower_src(
            r#"
            INT = /[0-9]+/
            inline atom = INT
            start expr = a:atom
        "#,
        );
        let diags = infer_schema(&label_inline).expect_err("labeling inline rule must fail");
        assert!(diags.errors().any(|d| d.code == "E_SCHEMA_LABEL_INLINE"));

        // 3. Complex label (`Seq` inside label)
        let complex_lbl = lower_src(
            r#"
            INT = /[0-9]+/
            start expr = x:("(" INT ")")
        "#,
        );
        let diags = infer_schema(&complex_lbl).expect_err("complex label must fail");
        assert!(diags.errors().any(|d| d.code == "E_SCHEMA_COMPLEX_LABEL"));

        // 4. Heterogeneous field across alternatives
        let hetero = lower_src(
            r#"
            INT = /[0-9]+/
            start expr = x:INT | x:sub
            sub = INT
        "#,
        );
        let diags = infer_schema(&hetero).expect_err("heterogeneous field must fail");
        assert!(
            diags
                .errors()
                .any(|d| d.code == "E_SCHEMA_HETEROGENEOUS_FIELD")
        );

        // 5. Duplicate variant
        let dup_var = lower_src(
            r#"
            INT = /[0-9]+/
            start expr = INT -> Num | "(" INT ")" -> Num
        "#,
        );
        let diags = infer_schema(&dup_var).expect_err("duplicate variant must fail");
        assert!(diags.errors().any(|d| d.code == "E_SCHEMA_DUP_VARIANT"));

        // 6. Ambiguous delegating target in same enum
        let dup_del = lower_src(
            r#"
            INT = /[0-9]+/
            start stmt = atom -> First | atom -> Second
            atom = INT
        "#,
        );
        let diags = infer_schema(&dup_del).expect_err("duplicate delegate target must fail");
        assert!(diags.errors().any(|d| d.code == "E_SCHEMA_DUP_DELEGATE"));

        // 7. Mixed Term | Rule inside a single label
        let mixed_lbl = lower_src(
            r#"
            INT = /[0-9]+/
            start stmt = x:(INT | sub)
            sub = INT
        "#,
        );
        let diags = infer_schema(&mixed_lbl).expect_err("mixed alt inside label must fail");
        assert!(diags.errors().any(|d| d.code == "E_SCHEMA_COMPLEX_LABEL"));

        // 8. Valid optional terminal-alt label `sign:("+" | "-")?`
        let ok_lbl = lower_src(
            r#"
            INT = /[0-9]+/
            start signed = sign:("+" | "-")? val:INT
        "#,
        );
        let (ok_schema, _) = infer_schema(&ok_lbl).expect("optional terminal alt label succeeds");
        let TypeDef::Struct(signed_s) = find_type(&ok_schema, "Signed") else {
            panic!("expected Signed struct");
        };
        assert_eq!(signed_s.fields[0].name, "sign");
        assert_eq!(signed_s.fields[0].ty, FieldType::Token);
        assert_eq!(signed_s.fields[0].cardinality, Cardinality::Optional);
    }
}
