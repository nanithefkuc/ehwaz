use crate::arena::{Arena, DecisionId, ExprId, Idx, RuleId};
use crate::diagnostic::Diagnostics;
use crate::plan::{DecisionKind, LookaheadSym};
use fixedbitset::FixedBitSet;
use rustc_hash::FxHashMap;

#[derive(Debug, Clone)]
pub struct GrammarFacts {
    pub nullable: FixedBitSet,
    pub productive: FixedBitSet,
    pub reachable: FixedBitSet,
    pub first1: Vec<FixedBitSet>,
    pub follow1: Vec<FixedBitSet>,
    pub eof_bit: usize,
    pub left_recursive_cycles: Vec<Vec<RuleId>>,
}

impl GrammarFacts {
    #[inline]
    pub fn is_nullable(&self, rule: RuleId) -> bool {
        self.nullable.contains(rule.index())
    }

    #[inline]
    pub fn is_productive(&self, rule: RuleId) -> bool {
        self.productive.contains(rule.index())
    }

    #[inline]
    pub fn is_reachable(&self, rule: RuleId) -> bool {
        self.reachable.contains(rule.index())
    }

    #[inline]
    pub fn first1_of_rule(&self, rule: RuleId) -> &FixedBitSet {
        &self.first1[rule.index()]
    }

    #[inline]
    pub fn follow1_of_rule(&self, rule: RuleId) -> &FixedBitSet {
        &self.follow1[rule.index()]
    }
}

#[derive(Debug, Clone)]
pub struct DecisionAnalysis {
    pub id: DecisionId,
    pub expr: ExprId,
    pub owner: RuleId,
    pub kind: DecisionKind,
    pub k: u8,
    pub arms: Vec<Vec<Vec<LookaheadSym>>>,
    pub expected_first: Vec<LookaheadSym>,
}

#[derive(Debug, Clone)]
pub struct OpArmLookahead {
    pub k: u8,
    pub lookahead: Vec<Vec<LookaheadSym>>,
}

#[derive(Debug, Clone)]
pub struct OpRuleAnalysis {
    pub nud_k: u8,
    pub led_k: u8,
    pub atoms: Vec<Vec<Vec<LookaheadSym>>>,
    /// Indexed `[tier_idx][arm_idx]` matching `OpRule::tiers`.
    pub tiers: Vec<Vec<OpArmLookahead>>,
}

#[derive(Debug, Clone, Default)]
pub struct LlAnalysis {
    pub max_k: u8,
    pub decisions: Arena<DecisionId, DecisionAnalysis>,
    pub expr_to_decision: FxHashMap<ExprId, DecisionId>,
    pub op_rules: Vec<Option<OpRuleAnalysis>>,
    pub warnings: Diagnostics,
}
