use crate::arena::{Arena, FieldId, NodeKindId, OpRuleId, RuleId, TermId, TypeId};
use crate::span::Span;

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum NodeOrigin {
    Error,
    Rule(RuleId),
    Variant { rule: RuleId, variant: String },
    Terminal(TermId),
}

#[derive(Debug, Clone)]
pub struct NodeKindInfo {
    pub id: NodeKindId,
    pub name: String,
    pub origin: NodeOrigin,
}

#[derive(Debug, Clone)]
pub enum TypeDef {
    Struct(StructDef),
    Enum(EnumDef),
}

impl TypeDef {
    pub fn name(&self) -> &str {
        match self {
            TypeDef::Struct(s) => &s.name,
            TypeDef::Enum(e) => &e.name,
        }
    }

    pub fn rule(&self) -> RuleId {
        match self {
            TypeDef::Struct(s) => s.rule,
            TypeDef::Enum(e) => e.rule,
        }
    }
}

#[derive(Debug, Clone)]
pub struct StructDef {
    pub name: String,
    pub rule: RuleId,
    pub node_kind: NodeKindId,
    pub fields: Vec<SchemaField>,
}

#[derive(Debug, Clone)]
pub struct EnumDef {
    pub name: String,
    pub rule: RuleId,
    pub variants: Vec<VariantDef>,
}

#[derive(Debug, Clone)]
pub struct VariantDef {
    pub name: String,
    pub kind: VariantKind,
    pub span: Span,
}

#[derive(Debug, Clone)]
pub enum VariantKind {
    Inline {
        node_kind: NodeKindId,
        fields: Vec<SchemaField>,
    },
    Delegate {
        target_rule: RuleId,
        target_type: TypeId,
    },
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SchemaField {
    pub field_id: FieldId,
    pub name: String,
    pub ty: FieldType,
    pub cardinality: Cardinality,
    pub span: Span,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum FieldType {
    Token,
    Node(TypeId),
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Cardinality {
    One,
    Optional,
    Many,
    OneOrMore,
}

/// Strategy-independent public AST schema and CST node kinds.
#[derive(Debug, Clone, Default)]
pub struct Schema {
    pub types: Arena<TypeId, TypeDef>,
    pub node_kinds: Arena<NodeKindId, NodeKindInfo>,
    pub rule_to_type: Vec<Option<TypeId>>,
    pub rule_to_node_kind: Vec<Option<NodeKindId>>,
    pub term_to_node_kind: Vec<NodeKindId>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct SlotRecipe {
    pub slot: u16,
    pub field: FieldId,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum TreeRecipe {
    Transparent {
        slots: Vec<SlotRecipe>,
    },
    Construct {
        kind: NodeKindId,
        slots: Vec<SlotRecipe>,
    },
}

impl TreeRecipe {
    pub fn transparent() -> Self {
        Self::Transparent { slots: Vec::new() }
    }
}

/// Strategy-independent tree construction recipes derived alongside `Schema`.
#[derive(Debug, Clone, Default)]
pub struct TreePlan {
    pub rule_recipes: Vec<TreeRecipe>,
    pub variant_node_kinds: Vec<Vec<Option<NodeKindId>>>,
    pub atom_node_kinds: Vec<Vec<Option<NodeKindId>>>,
    pub op_arm_recipes: Vec<Vec<Vec<TreeRecipe>>>,
}

impl TreePlan {
    pub fn rule_node_kind(&self, rule: RuleId) -> Option<NodeKindId> {
        match self.rule_recipes.get(rule.0 as usize) {
            Some(TreeRecipe::Construct { kind, .. }) => Some(*kind),
            _ => None,
        }
    }

    pub fn variant_node_kind(&self, rule: RuleId, arm_idx: usize) -> Option<NodeKindId> {
        self.variant_node_kinds
            .get(rule.0 as usize)
            .and_then(|arms| arms.get(arm_idx))
            .copied()
            .flatten()
    }

    pub fn atom_node_kind(&self, op_rule: OpRuleId, atom_idx: usize) -> Option<NodeKindId> {
        self.atom_node_kinds
            .get(op_rule.0 as usize)
            .and_then(|atoms| atoms.get(atom_idx))
            .copied()
            .flatten()
    }

    pub fn op_arm_recipe(&self, op_rule: OpRuleId, tier_idx: usize, arm_idx: usize) -> &TreeRecipe {
        &self.op_arm_recipes[op_rule.0 as usize][tier_idx][arm_idx]
    }
}
