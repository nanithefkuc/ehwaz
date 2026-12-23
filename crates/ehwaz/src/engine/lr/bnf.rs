use std::collections::VecDeque;

use rustc_hash::FxHashMap;

use crate::arena::{ExprId, FieldId, Idx, OpRuleId, RuleId};
use crate::diagnostic::{Diagnostic, Diagnostics};
use crate::hir::{
    AltArm, ArmDisambig, Associativity, ExprKind, ExtentDir, Hir, OpForm, RuleBody, RuleVisibility,
    TierKind,
};
use crate::schema::{Schema, SlotRecipe, TreePlan, TreeRecipe};
use crate::span::Span;

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub(super) enum Sym {
    Term(u32),
    NonTerm(u32),
}

#[derive(Debug, Clone)]
pub(super) struct BnfProduction {
    pub lhs: u32,
    pub rhs: Vec<Sym>,
    pub recipe: TreeRecipe,
    pub source_rule: Option<RuleId>,
    pub rank: i8,
    pub extent: Option<(u16, ExtentDir, FieldId)>,
}

#[derive(Debug, Clone)]
pub(super) struct BnfNonTerminal {
    pub name: String,
    pub prods: Vec<u32>,
}

#[derive(Debug, Clone)]
pub(super) struct BnfGrammar {
    pub eof_col: u32,
    pub num_terminals: u32,
    pub nonterminals: Vec<BnfNonTerminal>,
    pub productions: Vec<BnfProduction>,
    pub disambig_spans: Vec<Span>,
}

/// Flatten all reachable HIR rules (including EBNF repeats and structural operator
/// precedence tiers) into a pure context-free BNF grammar with CST recipes.
pub(super) fn lower_to_bnf(
    hir: &Hir,
    _schema: &Schema,
    trees: &TreePlan,
) -> Result<BnfGrammar, Diagnostics> {
    let mut diags = Diagnostics::new();

    if !hir.start_rule.is_valid() || hir.rules.get(hir.start_rule).is_none() {
        diags.push(Diagnostic::error(
            "E_LR_INVALID_START",
            "cannot build LR plan: grammar has no valid start rule",
        ));
        return Err(diags);
    }

    let num_real_terminals = u32::try_from(hir.terminals.len()).map_err(|_| {
        let mut d = Diagnostics::new();
        d.push(Diagnostic::error(
            "E_LR_CAPACITY",
            "number of terminals exceeds u32 capacity",
        ));
        d
    })?;
    let eof_col = num_real_terminals;
    let num_terminals = num_real_terminals.checked_add(1).ok_or_else(|| {
        let mut d = Diagnostics::new();
        d.push(Diagnostic::error(
            "E_LR_CAPACITY",
            "number of terminals plus EOF overflows u32",
        ));
        d
    })?;

    let mut builder = BnfBuilder {
        hir,
        trees,
        diags,
        nonterminals: Vec::new(),
        productions: Vec::new(),
        rule_to_nt: FxHashMap::default(),
        pending_rules: VecDeque::new(),
        synth_counter: 0,
        disambig_spans: Vec::new(),
    };

    // Nonterminal 0 is always the augmented start symbol `__start -> start_rule`.
    let aug_nt = builder.alloc_nt("__start".to_string());
    debug_assert_eq!(aug_nt, 0);

    let start_nt = builder.ensure_rule(hir.start_rule);
    builder.push_prod(
        aug_nt,
        vec![Sym::NonTerm(start_nt)],
        TreeRecipe::transparent(),
        Some(hir.start_rule),
    );

    while let Some(rule_id) = builder.pending_rules.pop_front() {
        builder.lower_rule(rule_id);
    }

    if builder.diags.has_errors() {
        return Err(builder.diags);
    }

    Ok(BnfGrammar {
        eof_col,
        num_terminals,
        nonterminals: builder.nonterminals,
        productions: builder.productions,
        disambig_spans: builder.disambig_spans,
    })
}

struct BnfBuilder<'a> {
    hir: &'a Hir,
    trees: &'a TreePlan,
    diags: Diagnostics,
    nonterminals: Vec<BnfNonTerminal>,
    productions: Vec<BnfProduction>,
    rule_to_nt: FxHashMap<RuleId, u32>,
    pending_rules: VecDeque<RuleId>,
    synth_counter: u32,
    disambig_spans: Vec<Span>,
}

impl<'a> BnfBuilder<'a> {
    fn alloc_nt(&mut self, name: String) -> u32 {
        let idx = u32::try_from(self.nonterminals.len()).expect("nonterminal count exceeds u32");
        self.nonterminals.push(BnfNonTerminal {
            name,
            prods: Vec::new(),
        });
        idx
    }

    fn alloc_synth_nt(&mut self, prefix: &str, source_rule: Option<RuleId>) -> u32 {
        let id = self.synth_counter;
        self.synth_counter += 1;
        let name = if let Some(rid) = source_rule
            && let Some(r) = self.hir.rules.get(rid)
        {
            format!("{}::{prefix}_{id}", r.name)
        } else {
            format!("__{prefix}_{id}")
        };
        self.alloc_nt(name)
    }

    fn ensure_rule(&mut self, rule_id: RuleId) -> u32 {
        if let Some(&nt) = self.rule_to_nt.get(&rule_id) {
            return nt;
        }
        let Some(rule) = self.hir.rules.get(rule_id) else {
            self.diags.push(Diagnostic::error(
                "E_LR_INVALID_HIR",
                format!("reference to unknown rule id {:?}", rule_id),
            ));
            return self.alloc_synth_nt("invalid_rule", None);
        };
        let nt = self.alloc_nt(rule.name.clone());
        self.rule_to_nt.insert(rule_id, nt);
        self.pending_rules.push_back(rule_id);
        nt
    }

    fn push_prod(
        &mut self,
        lhs: u32,
        rhs: Vec<Sym>,
        recipe: TreeRecipe,
        source_rule: Option<RuleId>,
    ) {
        self.push_prod_disambig(lhs, rhs, recipe, source_rule, ArmDisambig::default());
    }

    fn push_prod_disambig(
        &mut self,
        lhs: u32,
        rhs: Vec<Sym>,
        recipe: TreeRecipe,
        source_rule: Option<RuleId>,
        disambig: ArmDisambig,
    ) {
        let prod_id = u32::try_from(self.productions.len()).expect("production count exceeds u32");
        if rhs.len() > u16::MAX as usize {
            self.diags.push(Diagnostic::error(
                "E_LR_CAPACITY",
                "production RHS length exceeds u16::MAX",
            ));
            return;
        }
        if !disambig.is_empty() {
            self.disambig_spans.push(disambig.span);
        }
        let extent = if let Some((dir, field)) = disambig.extent {
            let slots = match &recipe {
                TreeRecipe::Transparent { slots } | TreeRecipe::Construct { slots, .. } => slots,
            };
            let mut matched_slots: Vec<u16> = slots
                .iter()
                .filter(|sr| sr.field == field)
                .map(|sr| sr.slot)
                .collect();
            matched_slots.sort_unstable();
            matched_slots.dedup();
            let field_name = self
                .hir
                .fields
                .get(field)
                .map_or("<unknown>", String::as_str);
            let dir_kw = match dir {
                ExtentDir::Longest => "@longest",
                ExtentDir::Shortest => "@shortest",
            };
            match matched_slots.as_slice() {
                [only_slot] => Some((*only_slot, dir, field)),
                [] => {
                    self.diags.push(
                        Diagnostic::error(
                            "E_DISAMBIG_FIELD",
                            format!(
                                "`{dir_kw}({field_name})` references field `{field_name}`, which does not label any direct RHS symbol in this arm"
                            ),
                        )
                        .with_label(disambig.span, "invalid extent field"),
                    );
                    None
                }
                _ => {
                    self.diags.push(
                        Diagnostic::error(
                            "E_DISAMBIG_FIELD",
                            format!(
                                "`{dir_kw}({field_name})` references field `{field_name}`, which labels {} direct RHS slots in this arm (expected exactly 1)",
                                matched_slots.len()
                            ),
                        )
                        .with_label(disambig.span, "ambiguous extent field"),
                    );
                    None
                }
            }
        } else {
            None
        };
        self.productions.push(BnfProduction {
            lhs,
            rhs,
            recipe,
            source_rule,
            rank: disambig.rank,
            extent,
        });
        self.nonterminals[lhs as usize].prods.push(prod_id);
    }

    fn lower_rule(&mut self, rule_id: RuleId) {
        let nt = self.rule_to_nt[&rule_id];
        let rule = &self.hir.rules[rule_id];
        let visibility = rule.visibility;
        let body = rule.body.clone();
        match body {
            RuleBody::Ebnf(expr_id) => self.lower_ebnf_rule(rule_id, nt, visibility, expr_id),
            RuleBody::Operators(op_id) => self.lower_op_rule(rule_id, nt, op_id),
        }
    }

    fn lower_ebnf_rule(
        &mut self,
        rule_id: RuleId,
        nt: u32,
        visibility: RuleVisibility,
        expr_id: ExprId,
    ) {
        let Some(expr) = self.hir.exprs.get(expr_id) else {
            self.diags.push(Diagnostic::error(
                "E_LR_INVALID_HIR",
                format!(
                    "rule `{}` references missing expr {:?}",
                    self.hir.rules[rule_id].name, expr_id
                ),
            ));
            return;
        };

        let kind = expr.kind.clone();
        let single_disambig = self.hir.rules[rule_id].single_arm_disambig;
        match visibility {
            RuleVisibility::Inline => {
                if let ExprKind::Alt(arms) = kind {
                    for arm in &arms {
                        let (rhs, slots) = self.flatten_seq(arm.expr, Some(rule_id));
                        self.push_prod_disambig(
                            nt,
                            rhs,
                            TreeRecipe::Transparent { slots },
                            Some(rule_id),
                            arm.disambig,
                        );
                    }
                } else {
                    let (rhs, slots) = self.flatten_seq(expr_id, Some(rule_id));
                    self.push_prod_disambig(
                        nt,
                        rhs,
                        TreeRecipe::Transparent { slots },
                        Some(rule_id),
                        single_disambig,
                    );
                }
            }
            RuleVisibility::Normal => {
                if let Some(nk) = self.trees.rule_node_kind(rule_id) {
                    if let ExprKind::Alt(arms) = kind {
                        for arm in &arms {
                            let (rhs, slots) = self.flatten_seq(arm.expr, Some(rule_id));
                            self.push_prod_disambig(
                                nt,
                                rhs,
                                TreeRecipe::Construct { kind: nk, slots },
                                Some(rule_id),
                                arm.disambig,
                            );
                        }
                    } else {
                        let (rhs, slots) = self.flatten_seq(expr_id, Some(rule_id));
                        self.push_prod_disambig(
                            nt,
                            rhs,
                            TreeRecipe::Construct { kind: nk, slots },
                            Some(rule_id),
                            single_disambig,
                        );
                    }
                } else if let ExprKind::Alt(arms) = kind {
                    for (arm_idx, arm) in arms.iter().enumerate() {
                        let (rhs, slots) = self.flatten_seq(arm.expr, Some(rule_id));
                        let recipe = match self.trees.variant_node_kind(rule_id, arm_idx) {
                            Some(nk) => TreeRecipe::Construct { kind: nk, slots },
                            None => TreeRecipe::Transparent { slots },
                        };
                        self.push_prod_disambig(nt, rhs, recipe, Some(rule_id), arm.disambig);
                    }
                } else {
                    let (rhs, slots) = self.flatten_seq(expr_id, Some(rule_id));
                    self.push_prod_disambig(
                        nt,
                        rhs,
                        TreeRecipe::Transparent { slots },
                        Some(rule_id),
                        single_disambig,
                    );
                }
            }
        }
    }

    fn lower_op_rule(&mut self, rule_id: RuleId, rule_nt: u32, op_id: OpRuleId) {
        let Some(op_rule) = self.hir.op_rules.get(op_id).cloned() else {
            self.diags.push(Diagnostic::error(
                "E_LR_INVALID_HIR",
                format!(
                    "rule `{}` references missing op rule {:?}",
                    self.hir.rules[rule_id].name, op_id
                ),
            ));
            return;
        };

        let rule_name = self.hir.rules[rule_id].name.clone();
        let rule_nk = self.trees.rule_node_kind(op_rule.rule);
        let num_tiers = op_rule.tiers.len();

        let (atom_nt, tier_nts) = if num_tiers == 0 {
            (rule_nt, Vec::new())
        } else {
            let atom = self.alloc_nt(format!("{rule_name}::atom"));
            let mut tiers = Vec::with_capacity(num_tiers);
            for t in 0..(num_tiers - 1) {
                tiers.push(self.alloc_nt(format!("{rule_name}::tier{t}")));
            }
            // The loosest tier nonterminal IS `OpRule::rule`.
            tiers.push(rule_nt);
            (atom, tiers)
        };

        // Lower base atom alternatives onto `atom_nt`.
        for (atom_idx, atom) in op_rule.atoms.iter().enumerate() {
            let (rhs, slots) = self.flatten_seq(atom.expr, Some(rule_id));
            let nk = self.trees.atom_node_kind(op_id, atom_idx).or(rule_nk);
            let recipe = match nk {
                Some(kind) => TreeRecipe::Construct { kind, slots },
                None => TreeRecipe::Transparent { slots },
            };
            self.push_prod_disambig(atom_nt, rhs, recipe, Some(rule_id), atom.disambig);
        }

        // Lower tiers 0..T (tightest to loosest).
        for (t, tier) in op_rule.tiers.iter().enumerate() {
            let cur_nt = tier_nts[t];
            let prev_nt = if t == 0 { atom_nt } else { tier_nts[t - 1] };

            // Transparent fallthrough T_t -> T_{t-1}
            self.push_prod(
                cur_nt,
                vec![Sym::NonTerm(prev_nt)],
                TreeRecipe::transparent(),
                Some(rule_id),
            );

            // Coupled Right-assoc + contiguous looser Prefix tiers:
            // if tier `t` is Right and `t+1..=p_end` are Prefix, right operand uses T_{p_end}.
            let right_nt_for_right_assoc = if tier.kind == TierKind::Infix(Associativity::Right) {
                let mut p_end = t;
                while p_end + 1 < num_tiers && op_rule.tiers[p_end + 1].kind == TierKind::Prefix {
                    p_end += 1;
                }
                tier_nts[p_end]
            } else {
                cur_nt
            };

            for (arm_idx, arm) in tier.arms.iter().enumerate() {
                let mut rhs = Vec::new();
                let mut slots = Vec::new();

                match &arm.form {
                    OpForm::Prefix {
                        head,
                        operand_field,
                    } => {
                        self.flatten_seq_into(*head, Some(rule_id), &mut rhs, &mut slots);
                        let operand_slot = rhs.len() as u16;
                        rhs.push(Sym::NonTerm(cur_nt));
                        if !operand_field.is_none() {
                            slots.push(SlotRecipe {
                                slot: operand_slot,
                                field: *operand_field,
                            });
                        }
                    }
                    OpForm::Postfix {
                        operand_field,
                        suffix,
                    } => {
                        rhs.push(Sym::NonTerm(cur_nt));
                        if !operand_field.is_none() {
                            slots.push(SlotRecipe {
                                slot: 0,
                                field: *operand_field,
                            });
                        }
                        self.flatten_seq_into(*suffix, Some(rule_id), &mut rhs, &mut slots);
                    }
                    OpForm::Binary {
                        lhs_field,
                        op,
                        rhs_field,
                    } => {
                        let (left_nt, right_nt) = match tier.kind {
                            TierKind::Infix(Associativity::Left) => (cur_nt, prev_nt),
                            TierKind::Infix(Associativity::Right) => {
                                (prev_nt, right_nt_for_right_assoc)
                            }
                            TierKind::Infix(Associativity::Nonassoc) => (prev_nt, prev_nt),
                            _ => (cur_nt, prev_nt),
                        };
                        rhs.push(Sym::NonTerm(left_nt));
                        if !lhs_field.is_none() {
                            slots.push(SlotRecipe {
                                slot: 0,
                                field: *lhs_field,
                            });
                        }
                        self.flatten_seq_into(*op, Some(rule_id), &mut rhs, &mut slots);
                        let rhs_slot = rhs.len() as u16;
                        rhs.push(Sym::NonTerm(right_nt));
                        if !rhs_field.is_none() {
                            slots.push(SlotRecipe {
                                slot: rhs_slot,
                                field: *rhs_field,
                            });
                        }
                    }
                    OpForm::Ternary {
                        test_field,
                        first,
                        mid_field,
                        second,
                        rhs_field,
                    } => {
                        let (left_nt, right_nt) = match tier.kind {
                            TierKind::Infix(Associativity::Left) => (cur_nt, prev_nt),
                            TierKind::Infix(Associativity::Right) => {
                                (prev_nt, right_nt_for_right_assoc)
                            }
                            TierKind::Infix(Associativity::Nonassoc) => (prev_nt, prev_nt),
                            _ => (cur_nt, prev_nt),
                        };
                        rhs.push(Sym::NonTerm(left_nt));
                        if !test_field.is_none() {
                            slots.push(SlotRecipe {
                                slot: 0,
                                field: *test_field,
                            });
                        }
                        self.flatten_seq_into(*first, Some(rule_id), &mut rhs, &mut slots);
                        let mid_slot = rhs.len() as u16;
                        // Mid operand of ternary always allows full loosest `OpRule::rule`.
                        rhs.push(Sym::NonTerm(rule_nt));
                        if !mid_field.is_none() {
                            slots.push(SlotRecipe {
                                slot: mid_slot,
                                field: *mid_field,
                            });
                        }
                        self.flatten_seq_into(*second, Some(rule_id), &mut rhs, &mut slots);
                        let rhs_slot = rhs.len() as u16;
                        rhs.push(Sym::NonTerm(right_nt));
                        if !rhs_field.is_none() {
                            slots.push(SlotRecipe {
                                slot: rhs_slot,
                                field: *rhs_field,
                            });
                        }
                    }
                }

                let arm_nk = self
                    .trees
                    .op_arm_recipes
                    .get(op_id.index())
                    .and_then(|tiers| tiers.get(t))
                    .and_then(|arms| arms.get(arm_idx))
                    .and_then(|r| match r {
                        TreeRecipe::Construct { kind, .. } => Some(*kind),
                        TreeRecipe::Transparent { .. } => None,
                    })
                    .or(rule_nk);

                let recipe = match arm_nk {
                    Some(kind) => TreeRecipe::Construct { kind, slots },
                    None => TreeRecipe::Transparent { slots },
                };
                self.push_prod_disambig(cur_nt, rhs, recipe, Some(rule_id), arm.disambig);
            }
        }
    }

    fn flatten_seq(
        &mut self,
        expr_id: ExprId,
        source_rule: Option<RuleId>,
    ) -> (Vec<Sym>, Vec<SlotRecipe>) {
        let mut rhs = Vec::new();
        let mut slots = Vec::new();
        self.flatten_seq_into(expr_id, source_rule, &mut rhs, &mut slots);
        (rhs, slots)
    }

    fn flatten_seq_into(
        &mut self,
        expr_id: ExprId,
        source_rule: Option<RuleId>,
        rhs: &mut Vec<Sym>,
        slots: &mut Vec<SlotRecipe>,
    ) {
        let Some(expr) = self.hir.exprs.get(expr_id) else {
            self.diags.push(Diagnostic::error(
                "E_LR_INVALID_HIR",
                format!("reference to missing expr {:?}", expr_id),
            ));
            return;
        };

        let kind = expr.kind.clone();
        match kind {
            ExprKind::Empty => {}
            ExprKind::Term(tid) => {
                if self.hir.terminals.get(tid).is_none() {
                    self.diags.push(Diagnostic::error(
                        "E_LR_INVALID_HIR",
                        format!("reference to missing terminal {:?}", tid),
                    ));
                    return;
                }
                rhs.push(Sym::Term(tid.as_u32()));
            }
            ExprKind::Rule(rid) => {
                let nt = self.ensure_rule(rid);
                rhs.push(Sym::NonTerm(nt));
            }
            ExprKind::Seq(items) => {
                for item in items {
                    self.flatten_seq_into(item, source_rule, rhs, slots);
                }
            }
            ExprKind::Alt(arms) => {
                let helper_nt = self.lower_alt_helper(&arms, source_rule);
                rhs.push(Sym::NonTerm(helper_nt));
            }
            ExprKind::Repeat { body, min, max } => {
                let helper_nt = self.lower_repeat(body, min, max, source_rule);
                rhs.push(Sym::NonTerm(helper_nt));
            }
            ExprKind::Label { field, body } => {
                let start_slot = rhs.len() as u16;
                self.flatten_seq_into(body, source_rule, rhs, slots);
                let end_slot = rhs.len() as u16;
                if !field.is_none() {
                    for slot in start_slot..end_slot {
                        slots.push(SlotRecipe { slot, field });
                    }
                }
            }
            ExprKind::And(_) | ExprKind::Not(_) | ExprKind::Adjacent => {
                self.diags.push(
                    Diagnostic::error(
                        "E_ENGINE_UNSUPPORTED_FEATURE",
                        "PEG lookahead predicates (`&`, `!`) and token adjacency (`~`) are only supported by the `packrat` engine",
                    )
                    .with_label(
                        expr.span,
                        "unsupported in LR/GLR engine; use `--engine packrat`",
                    ),
                );
            }
        }
    }

    fn lower_alt_helper(&mut self, arms: &[AltArm], source_rule: Option<RuleId>) -> u32 {
        let helper_nt = self.alloc_synth_nt("alt", source_rule);
        for arm in arms {
            let (rhs, slots) = self.flatten_seq(arm.expr, source_rule);
            self.push_prod(
                helper_nt,
                rhs,
                TreeRecipe::Transparent { slots },
                source_rule,
            );
        }
        helper_nt
    }

    fn lower_repeat(
        &mut self,
        body: ExprId,
        min: u32,
        max: Option<u32>,
        source_rule: Option<RuleId>,
    ) -> u32 {
        match (min, max) {
            (0, Some(1)) => {
                let h = self.alloc_synth_nt("opt", source_rule);
                let (rhs_body, slots_body) = self.flatten_seq(body, source_rule);
                self.push_prod(
                    h,
                    rhs_body,
                    TreeRecipe::Transparent { slots: slots_body },
                    source_rule,
                );
                self.push_prod(h, Vec::new(), TreeRecipe::transparent(), source_rule);
                h
            }
            (0, None) => {
                let h = self.alloc_synth_nt("star", source_rule);
                let (rhs_body, slots_body) = self.flatten_seq(body, source_rule);
                let mut rec_rhs = Vec::with_capacity(1 + rhs_body.len());
                rec_rhs.push(Sym::NonTerm(h));
                rec_rhs.extend(rhs_body);
                let rec_slots = shift_slots(&slots_body, 1);
                self.push_prod(
                    h,
                    rec_rhs,
                    TreeRecipe::Transparent { slots: rec_slots },
                    source_rule,
                );
                self.push_prod(h, Vec::new(), TreeRecipe::transparent(), source_rule);
                h
            }
            (1, None) => {
                let h = self.alloc_synth_nt("plus", source_rule);
                let (rhs_body, slots_body) = self.flatten_seq(body, source_rule);
                self.emit_plus_prods(h, rhs_body, slots_body, source_rule);
                h
            }
            (0, Some(0)) => {
                let h = self.alloc_synth_nt("rep0", source_rule);
                self.push_prod(h, Vec::new(), TreeRecipe::transparent(), source_rule);
                h
            }
            (min_count, Some(max_count)) if max_count >= min_count => {
                let h = self.alloc_synth_nt("rep_range", source_rule);
                let (rhs_body, slots_body) = self.flatten_seq(body, source_rule);
                let mut full_rhs = Vec::new();
                let mut full_slots = Vec::new();
                for _ in 0..min_count {
                    let offset = full_rhs.len() as u16;
                    full_rhs.extend_from_slice(&rhs_body);
                    full_slots.extend(shift_slots(&slots_body, offset));
                }
                if max_count > min_count {
                    let opt_nt = self.alloc_synth_nt("opt", source_rule);
                    self.push_prod(
                        opt_nt,
                        rhs_body,
                        TreeRecipe::Transparent { slots: slots_body },
                        source_rule,
                    );
                    self.push_prod(opt_nt, Vec::new(), TreeRecipe::transparent(), source_rule);
                    for _ in min_count..max_count {
                        full_rhs.push(Sym::NonTerm(opt_nt));
                    }
                }
                self.push_prod(
                    h,
                    full_rhs,
                    TreeRecipe::Transparent { slots: full_slots },
                    source_rule,
                );
                h
            }
            (min_count, None) => {
                // min_count >= 2: (min_count - 1) copies followed by body+
                let h = self.alloc_synth_nt("rep_min", source_rule);
                let (rhs_body, slots_body) = self.flatten_seq(body, source_rule);
                let plus_nt = self.alloc_synth_nt("plus", source_rule);
                self.emit_plus_prods(plus_nt, rhs_body.clone(), slots_body.clone(), source_rule);
                let mut full_rhs = Vec::new();
                let mut full_slots = Vec::new();
                for _ in 0..(min_count - 1) {
                    let offset = full_rhs.len() as u16;
                    full_rhs.extend_from_slice(&rhs_body);
                    full_slots.extend(shift_slots(&slots_body, offset));
                }
                full_rhs.push(Sym::NonTerm(plus_nt));
                self.push_prod(
                    h,
                    full_rhs,
                    TreeRecipe::Transparent { slots: full_slots },
                    source_rule,
                );
                h
            }
            _ => {
                let h = self.alloc_synth_nt("rep_empty", source_rule);
                self.push_prod(h, Vec::new(), TreeRecipe::transparent(), source_rule);
                h
            }
        }
    }

    fn emit_plus_prods(
        &mut self,
        h: u32,
        rhs_body: Vec<Sym>,
        slots_body: Vec<SlotRecipe>,
        source_rule: Option<RuleId>,
    ) {
        let mut rec_rhs = Vec::with_capacity(1 + rhs_body.len());
        rec_rhs.push(Sym::NonTerm(h));
        rec_rhs.extend_from_slice(&rhs_body);
        let rec_slots = shift_slots(&slots_body, 1);
        self.push_prod(
            h,
            rec_rhs,
            TreeRecipe::Transparent { slots: rec_slots },
            source_rule,
        );
        self.push_prod(
            h,
            rhs_body,
            TreeRecipe::Transparent { slots: slots_body },
            source_rule,
        );
    }
}

fn shift_slots(slots: &[SlotRecipe], offset: u16) -> Vec<SlotRecipe> {
    slots
        .iter()
        .map(|s| SlotRecipe {
            slot: s.slot + offset,
            field: s.field,
        })
        .collect()
}
