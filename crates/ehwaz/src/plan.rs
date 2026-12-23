use crate::arena::{Arena, DecisionId, FieldId, NodeKindId, OpRuleId, RuleId, TermId};
use crate::diagnostic::Diagnostics;
use crate::hir::{ExtentDir, Hir, TokenChannel};
use crate::schema::{Schema, TreePlan, TreeRecipe};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum EngineKind {
    Ll,
    Lalr,
    Ielr,
    Glr,
    Packrat,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum TargetKind {
    Rust,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub enum LexCountExpr {
    #[default]
    Zero,
    Const(u32),
    LeadingByte {
        byte: u8,
        min: u32,
    },
    LenSub(u32),
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub enum LexTransition {
    #[default]
    None,
    Push {
        mode: u16,
        count: LexCountExpr,
        save_tag: bool,
    },
    Goto {
        mode: u16,
        count: Option<LexCountExpr>,
        save_tag: bool,
    },
    Pop,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub enum LexTrim {
    #[default]
    None,
    Keep(u32),
    KeepCount,
    Drop(u32),
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct LexCountGuard {
    pub byte: u8,
    pub split_excess: bool,
    pub fallback_term: Option<u16>,
    pub fallback_channel: TokenChannel,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct LexTagGuard {
    pub fallback_term: Option<u16>,
    pub fallback_channel: TokenChannel,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub enum LexEofAction {
    #[default]
    None,
    Error,
    Dedent(u16),
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct LexIndentAction {
    pub indent_term: u16,
    pub dedent_term: u16,
    pub tab_width: u8,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct LexRuleOutcome {
    pub term: Option<u16>,
    pub channel: TokenChannel,
    pub transition: LexTransition,
    pub trim: LexTrim,
    pub count_guard: Option<LexCountGuard>,
    pub tag_guard: Option<LexTagGuard>,
    pub indent: Option<LexIndentAction>,
}

#[derive(Debug, Clone)]
pub struct ModeDfa {
    pub name: String,
    pub eof_action: LexEofAction,
    pub classes: [u8; 256],
    pub class_count: u16,
    pub start: u32,
    /// Start state used at byte offset `0` (`== start` when the mode has no `bof` rules).
    pub start_bof: u32,
    pub dead: u32,
    pub transitions: Vec<u32>,
    /// When `outcomes.is_empty()` (simple single-mode grammar): `0` = non-accepting,
    /// `term_idx + 1` = winning `TermId`.
    /// When `!outcomes.is_empty()` (modal/action grammar): `0` = non-accepting,
    /// `outcome_idx + 1` = index into `self.outcomes`.
    pub accept: Vec<u16>,
    pub outcomes: Vec<LexRuleOutcome>,
}

#[derive(Debug, Clone)]
pub struct LexTerminalInfo {
    pub id: TermId,
    pub name: String,
    pub display: String,
    pub channel: TokenChannel,
}

#[derive(Debug, Clone)]
pub struct LexPlan {
    pub modes: Vec<ModeDfa>,
    pub start_mode: u16,
    pub terminals: Vec<LexTerminalInfo>,
    pub eof_kind: u16,
}

impl LexPlan {
    pub fn default_mode(&self) -> &ModeDfa {
        &self.modes[0]
    }

    pub fn is_simple(&self) -> bool {
        self.start_mode == 0
            && self.modes.len() == 1
            && self.modes[0].outcomes.is_empty()
            && self.modes[0].eof_action == LexEofAction::None
            && self.modes[0].start_bof == self.modes[0].start
    }

    pub fn uses_indent(&self) -> bool {
        self.modes.iter().any(|m| {
            matches!(m.eof_action, LexEofAction::Dedent(_))
                || m.outcomes.iter().any(|o| o.indent.is_some())
        })
    }

    pub fn uses_tags(&self) -> bool {
        self.modes.iter().any(|m| {
            m.outcomes.iter().any(|o| {
                o.tag_guard.is_some()
                    || matches!(
                        o.transition,
                        LexTransition::Push { save_tag: true, .. }
                            | LexTransition::Goto { save_tag: true, .. }
                    )
            })
        })
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum LookaheadSym {
    Term(TermId),
    Eof,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum DecisionKind {
    Alternative,
    Optional,
    Repeat,
}

#[derive(Debug, Clone)]
pub struct LlDecision {
    pub owner: RuleId,
    pub k: u8,
    pub kind: DecisionKind,
    pub arms: Vec<Vec<Vec<LookaheadSym>>>,
    pub expected_first: Vec<LookaheadSym>,
}

#[derive(Debug, Clone)]
pub struct LlArm {
    pub lookahead: Vec<Vec<LookaheadSym>>,
    pub ops: Vec<LlOp>,
}

#[derive(Debug, Clone)]
pub enum LlOp {
    StartNode(NodeKindId),
    FinishNode,
    TagField {
        field: FieldId,
        body: Vec<LlOp>,
    },
    Expect(TermId),
    Call(RuleId),
    Choice {
        decision: DecisionId,
        arms: Vec<LlArm>,
    },
    Optional {
        decision: DecisionId,
        when: Vec<Vec<LookaheadSym>>,
        body: Vec<LlOp>,
    },
    Repeat {
        decision: DecisionId,
        min: u32,
        max: Option<u32>,
        when: Vec<Vec<LookaheadSym>>,
        body: Vec<LlOp>,
    },
    Pratt(OpRuleId),
    Adjacent,
    AndTerms(Vec<TermId>),
    NotTerms(Vec<TermId>),
}

#[derive(Debug, Clone)]
pub struct LlRulePlan {
    pub rule: RuleId,
    pub node_kind: Option<NodeKindId>,
    pub body: Vec<LlOp>,
}

#[derive(Debug, Clone)]
pub struct PrattAtom {
    pub lookahead_k: u8,
    pub lookahead: Vec<Vec<LookaheadSym>>,
    pub variant_node: Option<NodeKindId>,
    pub ops: Vec<LlOp>,
}

#[derive(Debug, Clone)]
pub struct PrattPrefix {
    pub bp: u8,
    pub lookahead_k: u8,
    pub lookahead: Vec<Vec<LookaheadSym>>,
    pub node_kind: NodeKindId,
    pub operand_field: FieldId,
    pub head_ops: Vec<LlOp>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum PrattLedKind {
    Postfix,
    Binary,
    Ternary,
}

#[derive(Debug, Clone)]
pub struct PrattLed {
    pub lbp: u8,
    pub rbp: u8,
    pub tier_id: u16,
    pub nonassoc: bool,
    pub kind: PrattLedKind,
    pub lookahead_k: u8,
    pub lookahead: Vec<Vec<LookaheadSym>>,
    pub node_kind: NodeKindId,
    pub lhs_field: FieldId,
    pub op_ops: Vec<LlOp>,
    pub rhs_field: FieldId,
    pub mid_field: FieldId,
    pub second_ops: Vec<LlOp>,
}

#[derive(Debug, Clone)]
pub struct PrattPlan {
    pub rule: RuleId,
    pub atoms: Vec<PrattAtom>,
    pub prefix: Vec<PrattPrefix>,
    pub led: Vec<PrattLed>,
}

#[derive(Debug, Clone)]
pub struct PredictivePlan {
    pub start: RuleId,
    pub max_k: u8,
    pub rules: Arena<RuleId, Option<LlRulePlan>>,
    pub decisions: Arena<DecisionId, LlDecision>,
    pub pratt: Arena<OpRuleId, PrattPlan>,
}

pub const ACTION_TAG_SHIFT: u32 = 30;
pub const ACTION_PAYLOAD_MASK: u32 = (1 << 30) - 1;
pub const ACTION_ERROR: u32 = 0;
pub const ACTION_SHIFT: u32 = 1 << ACTION_TAG_SHIFT;
pub const ACTION_REDUCE: u32 = 2 << ACTION_TAG_SHIFT;
pub const ACTION_ACCEPT: u32 = 3 << ACTION_TAG_SHIFT;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum LrAction {
    Error,
    Shift(u32),
    Reduce(u32),
    Accept,
}

#[inline]
pub fn encode_action(action: LrAction) -> u32 {
    match action {
        LrAction::Error => ACTION_ERROR,
        LrAction::Shift(state) => {
            assert!(
                state <= ACTION_PAYLOAD_MASK,
                "LR state index exceeds 30-bit payload"
            );
            ACTION_SHIFT | state
        }
        LrAction::Reduce(prod) => {
            assert!(
                prod <= ACTION_PAYLOAD_MASK,
                "LR production index exceeds 30-bit payload"
            );
            ACTION_REDUCE | prod
        }
        LrAction::Accept => ACTION_ACCEPT,
    }
}

#[inline]
pub fn decode_action(raw: u32) -> LrAction {
    let tag = raw & !ACTION_PAYLOAD_MASK;
    let payload = raw & ACTION_PAYLOAD_MASK;
    match tag {
        ACTION_SHIFT => LrAction::Shift(payload),
        ACTION_REDUCE => LrAction::Reduce(payload),
        ACTION_ACCEPT => LrAction::Accept,
        _ => LrAction::Error,
    }
}

#[derive(Debug, Clone)]
pub struct LrProduction {
    pub lhs: u32,
    pub rhs_len: u16,
    pub recipe: TreeRecipe,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum LrKind {
    Lalr,
    Ielr,
}

#[derive(Debug, Clone)]
pub struct LrPlan {
    pub kind: LrKind,
    /// Base LR(0) state count prior to any IELR(1) splitting (`num_states - lr0_states` = split states).
    pub lr0_states: u32,
    pub start_rule: RuleId,
    pub start_node_kind: Option<NodeKindId>,
    pub productions: Vec<LrProduction>,
    pub num_states: u32,
    /// `hir.terminals.len() + 1` (EOF sits at index `num_terminals - 1`).
    pub num_terminals: u32,
    pub num_nonterminals: u32,
    /// Flat row-major `[state * num_terminals + term_idx]`.
    pub action: Vec<u32>,
    /// Flat row-major `[state * num_nonterminals + nt_idx]`, `u32::MAX` = None.
    pub goto: Vec<u32>,
    pub state_contexts: Vec<Vec<RuleId>>,
}

impl LrPlan {
    #[inline]
    pub fn action_at(&self, state: u32, term_col: u16) -> LrAction {
        let col = term_col as usize;
        if col >= self.num_terminals as usize {
            return LrAction::Error;
        }
        let idx = state as usize * self.num_terminals as usize + col;
        self.action
            .get(idx)
            .copied()
            .map(decode_action)
            .unwrap_or(LrAction::Error)
    }

    #[inline]
    pub fn goto_at(&self, state: u32, nt: u32) -> Option<u32> {
        let idx = state as usize * self.num_nonterminals as usize + nt as usize;
        match self.goto.get(idx).copied() {
            Some(v) if v != u32::MAX => Some(v),
            _ => None,
        }
    }

    pub fn expected_terminals(&self, state: u32) -> Vec<u16> {
        let row_start = state as usize * self.num_terminals as usize;
        let row_end = row_start + self.num_terminals as usize;
        let mut expected = Vec::new();
        if let Some(row) = self.action.get(row_start..row_end) {
            for (col, &raw) in row.iter().enumerate() {
                if decode_action(raw) != LrAction::Error {
                    expected.push(col as u16);
                }
            }
        }
        expected
    }
}

pub const GLR_ACTION_TAG_SHIFT: u32 = 29;
pub const GLR_ACTION_PAYLOAD_MASK: u32 = (1 << 29) - 1;
pub const GLR_ACTION_ERROR: u32 = 0;
pub const GLR_ACTION_SHIFT: u32 = 1 << GLR_ACTION_TAG_SHIFT;
pub const GLR_ACTION_REDUCE: u32 = 2 << GLR_ACTION_TAG_SHIFT;
pub const GLR_ACTION_ACCEPT: u32 = 3 << GLR_ACTION_TAG_SHIFT;
pub const GLR_ACTION_MULTI: u32 = 4 << GLR_ACTION_TAG_SHIFT;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum GlrAction {
    Error,
    Shift(u32),
    /// Payload indexes `GlrPlan::rn_reductions`.
    Reduce(u32),
    Accept,
    /// Payload indexes `GlrPlan::conflict_ranges`.
    Multi(u32),
}

#[inline]
pub fn encode_glr_action(action: GlrAction) -> u32 {
    match action {
        GlrAction::Error => GLR_ACTION_ERROR,
        GlrAction::Shift(state) => {
            assert!(
                state <= GLR_ACTION_PAYLOAD_MASK,
                "GLR state index exceeds 29-bit payload"
            );
            GLR_ACTION_SHIFT | state
        }
        GlrAction::Reduce(red_id) => {
            assert!(
                red_id <= GLR_ACTION_PAYLOAD_MASK,
                "GLR reduction index exceeds 29-bit payload"
            );
            GLR_ACTION_REDUCE | red_id
        }
        GlrAction::Accept => GLR_ACTION_ACCEPT,
        GlrAction::Multi(range_idx) => {
            assert!(
                range_idx <= GLR_ACTION_PAYLOAD_MASK,
                "GLR conflict range index exceeds 29-bit payload"
            );
            GLR_ACTION_MULTI | range_idx
        }
    }
}

#[inline]
pub fn decode_glr_action(raw: u32) -> GlrAction {
    let tag = raw & !GLR_ACTION_PAYLOAD_MASK;
    let payload = raw & GLR_ACTION_PAYLOAD_MASK;
    match tag {
        GLR_ACTION_SHIFT => GlrAction::Shift(payload),
        GLR_ACTION_REDUCE => GlrAction::Reduce(payload),
        GLR_ACTION_ACCEPT => GlrAction::Accept,
        GLR_ACTION_MULTI => GlrAction::Multi(payload),
        _ => GlrAction::Error,
    }
}

#[derive(Debug, Clone)]
pub struct GlrRnReduction {
    pub prod_id: u32,
    pub lhs: u32,
    pub pop_len: u16,
    pub eps_tail_start: u32,
    pub eps_tail_len: u16,
}

#[derive(Debug, Clone)]
pub struct GlrEpsFamily {
    pub prod_id: u32,
    pub children_start: u32,
    pub children_len: u16,
}

#[derive(Debug, Clone)]
pub struct GlrEpsNode {
    pub nt: u32,
    pub families_start: u32,
    pub families_len: u16,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct GlrProdExtent {
    pub slot: u16,
    pub dir: ExtentDir,
    pub field: FieldId,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum GlrEpsResolution {
    /// Unique winning acyclic family offset (`0..node.families_len`).
    Unique(u16),
    /// Residual tie or cycle in the selected epsilon forest.
    Ambiguous,
}

#[derive(Debug, Clone)]
pub struct GlrPlan {
    pub start_rule: RuleId,
    pub start_node_kind: Option<NodeKindId>,
    pub lr0_states: u32,
    pub num_states: u32,
    /// `hir.terminals.len() + 1` (EOF sits at index `num_terminals - 1`).
    pub num_terminals: u32,
    pub num_nonterminals: u32,
    pub nt_rules: Vec<Option<RuleId>>,
    pub nt_names: Vec<String>,
    pub productions: Vec<LrProduction>,
    /// Node-local disambiguation rank per production (`-1` = `@avoid`, `0` = unmarked, `+1` = `@prefer`).
    pub prod_rank: Vec<i8>,
    /// Optional shared-field extent tie-break per production (`@longest(field)` / `@shortest(field)`).
    pub prod_extent: Vec<Option<GlrProdExtent>>,
    pub rn_reductions: Vec<GlrRnReduction>,
    /// Flat row-major `[state * num_terminals + term_idx]`.
    pub action: Vec<u32>,
    pub conflict_ranges: Vec<(u32, u16)>,
    pub conflict_actions: Vec<u32>,
    /// Flat row-major `[state * num_nonterminals + nt_idx]`, `u32::MAX` = None.
    pub goto: Vec<u32>,
    pub nt_to_eps: Vec<u32>,
    pub eps_nodes: Vec<GlrEpsNode>,
    pub eps_families: Vec<GlrEpsFamily>,
    pub eps_child_pool: Vec<u32>,
    /// Static resolution for each epsilon node (`Unique(rel_idx)` or `Ambiguous`).
    pub eps_resolution: Vec<GlrEpsResolution>,
    /// Preference-aware acyclic family offset (`0..families_len`) for `materialize_eps`.
    pub eps_recovery_choice: Vec<u16>,
    /// True iff any production carries `@prefer`, `@avoid`, `@longest(...)`, or `@shortest(...)`.
    pub has_disambig: bool,
    /// True iff any epsilon node remains unresolved (`GlrEpsResolution::Ambiguous`).
    pub has_unresolved_eps: bool,
    pub eps_tail_pool: Vec<u32>,
    pub state_contexts: Vec<Vec<RuleId>>,
}

impl GlrPlan {
    #[inline]
    pub fn action_at(&self, state: u32, term_col: u16) -> GlrAction {
        let col = term_col as usize;
        if col >= self.num_terminals as usize {
            return GlrAction::Error;
        }
        let idx = state as usize * self.num_terminals as usize + col;
        self.action
            .get(idx)
            .copied()
            .map(decode_glr_action)
            .unwrap_or(GlrAction::Error)
    }

    #[inline]
    pub fn goto_at(&self, state: u32, nt: u32) -> Option<u32> {
        let idx = state as usize * self.num_nonterminals as usize + nt as usize;
        match self.goto.get(idx).copied() {
            Some(v) if v != u32::MAX => Some(v),
            _ => None,
        }
    }

    #[inline]
    pub fn conflict_slice(&self, range_idx: u32) -> &[u32] {
        let Some(&(start, len)) = self.conflict_ranges.get(range_idx as usize) else {
            return &[];
        };
        let s = start as usize;
        let e = s
            .saturating_add(len as usize)
            .min(self.conflict_actions.len());
        if s >= e {
            &[]
        } else {
            &self.conflict_actions[s..e]
        }
    }

    pub fn expected_terminals(&self, state: u32) -> Vec<u16> {
        let row_start = state as usize * self.num_terminals as usize;
        let row_end = row_start + self.num_terminals as usize;
        let mut expected = Vec::new();
        if let Some(row) = self.action.get(row_start..row_end) {
            for (col, &raw) in row.iter().enumerate() {
                if decode_glr_action(raw) != GlrAction::Error {
                    expected.push(col as u16);
                }
            }
        }
        expected
    }

    pub fn conflict_cell_count(&self) -> usize {
        self.action
            .iter()
            .filter(|&&raw| matches!(decode_glr_action(raw), GlrAction::Multi(_)))
            .count()
    }

    pub fn max_cell_actions(&self) -> usize {
        let max_conflict = self
            .conflict_ranges
            .iter()
            .map(|&(_, len)| len as usize)
            .max()
            .unwrap_or(0);
        if max_conflict > 0 {
            max_conflict
        } else if self
            .action
            .iter()
            .any(|&raw| decode_glr_action(raw) != GlrAction::Error)
        {
            1
        } else {
            0
        }
    }
}

#[derive(Debug, Clone)]
pub enum PackratOp {
    StartNode(NodeKindId),
    FinishNode,
    TagField {
        field: FieldId,
        body: Vec<PackratOp>,
    },
    Expect(TermId),
    Call(RuleId),
    OrderedChoice(Vec<Vec<PackratOp>>),
    Optional(Vec<PackratOp>),
    Repeat {
        min: u32,
        max: Option<u32>,
        body: Vec<PackratOp>,
    },
    Pratt(OpRuleId),
    And(Vec<PackratOp>),
    Not(Vec<PackratOp>),
    Adjacent,
}

#[derive(Debug, Clone)]
pub struct PackratRulePlan {
    pub rule: RuleId,
    pub node_kind: Option<NodeKindId>,
    pub body: Vec<PackratOp>,
}

#[derive(Debug, Clone)]
pub struct PackratPrattAtom {
    pub variant_node: Option<NodeKindId>,
    pub ops: Vec<PackratOp>,
}

#[derive(Debug, Clone)]
pub struct PackratPrattPrefix {
    pub bp: u8,
    pub node_kind: NodeKindId,
    pub operand_field: FieldId,
    pub head_ops: Vec<PackratOp>,
}

#[derive(Debug, Clone)]
pub struct PackratPrattLed {
    pub lbp: u8,
    pub rbp: u8,
    pub tier_id: u16,
    pub nonassoc: bool,
    pub kind: PrattLedKind,
    pub node_kind: NodeKindId,
    pub lhs_field: FieldId,
    pub op_ops: Vec<PackratOp>,
    pub rhs_field: FieldId,
    pub mid_field: FieldId,
    pub second_ops: Vec<PackratOp>,
}

#[derive(Debug, Clone)]
pub struct PackratPrattPlan {
    pub rule: RuleId,
    pub max_bp: u8,
    pub atoms: Vec<PackratPrattAtom>,
    pub prefix: Vec<PackratPrattPrefix>,
    pub led: Vec<PackratPrattLed>,
}

#[derive(Debug, Clone)]
pub struct PackratPlan {
    pub start: RuleId,
    pub rules: Arena<RuleId, Option<PackratRulePlan>>,
    pub pratt: Arena<OpRuleId, PackratPrattPlan>,
    pub warnings: Diagnostics,
}

#[derive(Debug, Clone)]
pub enum EnginePlan {
    Predictive(PredictivePlan),
    Lr(LrPlan),
    Glr(Box<GlrPlan>),
    Packrat(PackratPlan),
}

#[derive(Debug, Clone)]
pub struct CompiledGrammar {
    pub name: String,
    pub hir: Hir,
    pub lex: LexPlan,
    pub schema: Schema,
    pub trees: TreePlan,
    pub engine: EnginePlan,
    pub warnings: Diagnostics,
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn action_encoding_round_trips_beyond_1000_states_and_prods() {
        for state in [0, 1, 999, 1000, 1024, 50_000, ACTION_PAYLOAD_MASK] {
            let enc = encode_action(LrAction::Shift(state));
            assert_eq!(decode_action(enc), LrAction::Shift(state));
        }
        for prod in [0, 1, 999, 1000, 2000, 42_000, ACTION_PAYLOAD_MASK] {
            let enc = encode_action(LrAction::Reduce(prod));
            assert_eq!(decode_action(enc), LrAction::Reduce(prod));
        }
        assert_eq!(
            decode_action(encode_action(LrAction::Error)),
            LrAction::Error
        );
        assert_eq!(
            decode_action(encode_action(LrAction::Accept)),
            LrAction::Accept
        );
    }
}
