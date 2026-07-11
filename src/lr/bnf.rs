//! EBNF-to-BNF flattening.
//!
//! The canonical IR stores rule bodies as `Expr` trees that may contain
//! `alternative`, `repeat` (with `min`/`max`), and `annotation` (labels)
//! nodes — the shape recursive-descent lowering wants. LR construction needs
//! flat productions of the form `A -> X Y Z` (or `A -> ε`).
//!
//! This module produces a [`BnfGrammar`]: a list of [`Production`]s whose
//! right-hand sides are flat `Vec<LrSymbol>` sequences. Each production
//! carries [`Origin`] metadata mapping it back to the rule (and, where
//! relevant, the labeled field slot) it came from, so the table-driven
//! driver can emit `start_node`/`start_field`/`finish_field` in the right
//! positions and `cst_to_ast` works unchanged.
//!
//! Flattening rules
//! ----------------
//! - `terminal`  → one symbol.
//! - `rule`      → one symbol.
//! - `empty`     → empty production (`A -> ε`).
//! - `sequence`  → flatten each item in order.
//! - `alternative A|B|C` → one production per arm, each arm flattened.
//! - `repeat *`  → `A -> A B | ε` using a fresh helper nonterminal `A`.
//! - `repeat +`  → `A -> A B | B`.
//! - `repeat ?`  (`min=0, max=1`) → `A -> B | ε`.
//! - `annotation @label(body)` → flatten `body`; record the field name and
//!   the *position range* of the flattened body symbols on the production, so
//!   the driver can wrap exactly those symbols with `start_field`/`finish_field`.
//!
//! Helper nonterminals introduced by flattening are marked
//! `Origin::synthetic`: they do not construct CST nodes (the driver only emits
//! `start_node`/`finish_node` for real rules via `Origin::rule`).

use crate::canonical::ir::{Expr, IrDocument, RuleDef};

use super::LrSymbol;

/// A flattened BNF grammar ready for LR(1) construction.
#[derive(Debug, Clone, Default)]
pub struct BnfGrammar {
    /// All productions, indexed by id (the production's position in this vec).
    /// Production 0 is the augmented start production `S' -> start`.
    pub productions: Vec<Production>,
    /// Non-augmented start nonterminal id (e.g. `rule:Test.expr`).
    pub start: String,
    /// Augmented-start nonterminal id (`rule:Test.__start`).
    pub start_augmented: String,
    /// Every nonterminal that appears as a lhs, in insertion order. The
    /// augmented start is first.
    pub nonterminals: Vec<String>,
    /// Every terminal referenced, in insertion order.
    pub terminals: Vec<String>,
}

impl BnfGrammar {
    pub fn nonterminal_index(&self, name: &str) -> Option<usize> {
        self.nonterminals.iter().position(|n| n == name)
    }

    pub fn terminal_index(&self, name: &str) -> Option<usize> {
        self.terminals.iter().position(|t| t == name)
    }

    /// Iter productions of `lhs` (by nonterminal id).
    pub fn productions_of(&self, lhs: &str) -> impl Iterator<Item = (usize, &Production)> {
        self.productions
            .iter()
            .enumerate()
            .filter(move |(_, p)| p.lhs == lhs)
    }
}

/// A flat BNF production.
#[derive(Debug, Clone)]
pub struct Production {
    pub lhs: String,
    pub rhs: Vec<LrSymbol>,
    /// Origin metadata for CST construction. `None` only for the augmented
    /// start production.
    pub origin: Option<Origin>,
}

/// Where a flattened production came from.
#[derive(Debug, Clone)]
pub enum Origin {
    /// Production originated from a real grammar rule's top-level expression.
    /// The driver emits `start_node(rule)/.../finish_node()` on reduce.
    Rule {
        rule_id: String,
        rule_name: String,
        node: Option<String>,
    },
    /// Production introduced by flattening a repeat/optional. No CST node is
    /// emitted; the symbols flow into the enclosing rule's production.
    Synthetic,
    /// Production carries a labeled field around a sub-range of its rhs.
    /// The field wraps `rhs[field_start..field_end]` (half-open).
    /// `rule`/`node` come from the enclosing rule; the driver emits
    /// `start_field(name)` before reducing those symbols and
    /// `finish_field()` after.
    Labeled {
        rule_id: String,
        rule_name: String,
        node: Option<String>,
        field: String,
        field_start: usize,
        field_end: usize,
    },
}

impl Origin {
    pub fn rule_id(&self) -> Option<&str> {
        match self {
            Origin::Rule { rule_id, .. } | Origin::Labeled { rule_id, .. } => Some(rule_id),
            Origin::Synthetic => None,
        }
    }
}

/// Flatten the canonical IR's rules into a BNF grammar.
///
/// `start_rule` is the full rule id (e.g. `rule:Test.expr`) of the grammar's
/// start symbol; an augmented start production `S' -> start` is prepended.
pub fn flatten(ir: &IrDocument, start_rule: &str) -> BnfGrammar {
    let mut ctx = FlattenCtx::new(ir);

    // Augmented start: __start -> <start_rule>.
    let aug = augmented_start_id(&ir.grammar.name);
    ctx.register_nonterminal(&aug);
    ctx.push_production(Production {
        lhs: aug.clone(),
        rhs: vec![LrSymbol::nonterminal(start_rule)],
        origin: None,
    });
    ctx.start = start_rule.to_string();
    ctx.start_augmented = aug;

    for rule in &ir.syntax.rules {
        flatten_rule(rule, &mut ctx);
    }

    ctx.finish()
}

/// Construct the augmented-start nonterminal id.
pub fn augmented_start_id(grammar_name: &str) -> String {
    format!("rule:{grammar_name}.__start")
}

struct FlattenCtx<'a> {
    ir: &'a IrDocument,
    /// Accumulated productions (index 0 is the augmented start, filled by
    /// `flatten`).
    productions: Vec<Production>,
    nonterminals: Vec<String>,
    terminals: Vec<String>,
    /// Counter for generating unique helper nonterminal names within a rule.
    helper_counter: u32,
    /// Current rule's id (for origin metadata). Cleared per-rule.
    cur_rule_id: String,
    cur_rule_name: String,
    /// Whether the current rule is `@inline` (no CST node).
    cur_inlined: bool,
    /// CST node kind for the current rule (None if inlined or no AST node).
    cur_node: Option<String>,
    start: String,
    start_augmented: String,
    seen_nonterminals: std::collections::BTreeSet<String>,
    seen_terminals: std::collections::BTreeSet<String>,
}

impl<'a> FlattenCtx<'a> {
    fn new(ir: &'a IrDocument) -> Self {
        Self {
            ir,
            productions: Vec::new(),
            nonterminals: Vec::new(),
            terminals: Vec::new(),
            helper_counter: 0,
            cur_rule_id: String::new(),
            cur_rule_name: String::new(),
            cur_inlined: false,
            cur_node: None,
            start: String::new(),
            start_augmented: String::new(),
            seen_nonterminals: Default::default(),
            seen_terminals: Default::default(),
        }
    }

    fn finish(mut self) -> BnfGrammar {
        // Augmented start is always present (first nonterminal); the real
        // start is second. Register the real start if not already.
        let start = self.start.clone();
        self.register_nonterminal(&start);
        BnfGrammar {
            productions: self.productions,
            start: self.start,
            start_augmented: self.start_augmented,
            nonterminals: self.nonterminals,
            terminals: self.terminals,
        }
    }

    fn register_nonterminal(&mut self, name: &str) {
        if self.seen_nonterminals.insert(name.to_string()) {
            self.nonterminals.push(name.to_string());
        }
    }

    fn register_terminal(&mut self, name: &str) {
        if self.seen_terminals.insert(name.to_string()) {
            self.terminals.push(name.to_string());
        }
    }

    fn push_production(&mut self, p: Production) {
        self.register_nonterminal(&p.lhs);
        for s in &p.rhs {
            match s {
                LrSymbol::Nonterminal { id } => self.register_nonterminal(id),
                LrSymbol::Terminal { id } => self.register_terminal(id),
                LrSymbol::Eof => {}
            }
        }
        self.productions.push(p);
    }

    fn fresh_helper(&mut self) -> String {
        let c = self.helper_counter;
        self.helper_counter += 1;
        format!("{}.__h{c}", self.cur_rule_id)
    }

    fn rule_origin(&self) -> Origin {
        if self.cur_inlined {
            // Inlined rules produce no CST node of their own.
            Origin::Rule {
                rule_id: self.cur_rule_id.clone(),
                rule_name: self.cur_rule_name.clone(),
                node: None,
            }
        } else {
            Origin::Rule {
                rule_id: self.cur_rule_id.clone(),
                rule_name: self.cur_rule_name.clone(),
                node: self.cur_node.clone(),
            }
        }
    }
}

fn flatten_rule(rule: &RuleDef, ctx: &mut FlattenCtx<'_>) {
    ctx.helper_counter = 0;
    ctx.cur_rule_id = rule.id.clone();
    ctx.cur_rule_name = rule.name.clone();
    ctx.cur_inlined = ctx.ir.ast.inlined_rules.contains(&rule.name);
    ctx.cur_node = node_kind_for_rule(ctx.ir, rule);

    // Flatten the rule's top-level expression into one or more productions
    // for the rule's own nonterminal. A bare `empty` yields `A -> ε`.
    flatten_expr_to(&rule.expr, &rule.id.clone(), ctx.rule_origin(), ctx);
}

/// Resolve the CST node kind name (the `NodeKind::Foo` variant identifier) for
/// `rule`, if any. Mirrors what the recursive-descent backend does: inlined
/// rules and rules without a corresponding `AstNode` produce no node.
fn node_kind_for_rule(ir: &IrDocument, rule: &RuleDef) -> Option<String> {
    if ir.ast.inlined_rules.contains(&rule.name) {
        return None;
    }
    ir.ast
        .nodes
        .iter()
        .find(|n| n.source_rule == rule.id)
        .map(|n| n.name.clone())
        .or_else(|| Some(rule.name.clone()))
}

/// Flatten `expr` into one or more productions with lhs `lhs`, tagged with
/// `origin`. This is the core recursion: the result is appended to `ctx`.
///
/// Returns the number of productions emitted.
fn flatten_expr_to(expr: &Expr, lhs: &str, origin: Origin, ctx: &mut FlattenCtx<'_>) -> usize {
    match expr.kind.as_str() {
        "empty" => {
            ctx.push_production(Production {
                lhs: lhs.to_string(),
                rhs: Vec::new(),
                origin: Some(origin),
            });
            1
        }
        "terminal" | "rule" => {
            let sym = symbol_for_ref(expr);
            ctx.push_production(Production {
                lhs: lhs.to_string(),
                rhs: vec![sym],
                origin: Some(origin),
            });
            1
        }
        "sequence" => {
            // Flatten each item; items that expand to multiple productions
            // (alternatives, repeats) are hoisted into a helper so the
            // enclosing sequence stays flat. A sequence with no items is ε.
            let items: Vec<&Expr> = expr.items.iter().collect();
            flatten_sequence_to(&items, lhs, origin, ctx)
        }
        "alternative" => {
            let mut count = 0;
            for arm in &expr.arms {
                count += flatten_expr_to(arm, lhs, origin.clone(), ctx);
            }
            count
        }
        "repeat" => flatten_repeat_to(expr, lhs, origin, ctx),
        "annotation" => flatten_annotation_to(expr, lhs, origin, ctx),
        other => {
            // Unknown expr kind: treat as ε to avoid losing the rule. The
            // canonicalizer should have normalized everything, so this is
            // defensive.
            debug_assert!(
                false,
                "lr::bnf: unhandled expr kind '{other}' in {}",
                ctx.cur_rule_id
            );
            ctx.push_production(Production {
                lhs: lhs.to_string(),
                rhs: Vec::new(),
                origin: Some(origin),
            });
            1
        }
    }
}

/// Flatten a sequence (a list of expr items) into productions for `lhs`.
///
/// Each item is either:
/// - *simple* (terminal/rule/empty): contributes its symbol directly to the
///   single output production.
/// - *complex* (alternative/repeat/annotation-of-complex/nested-sequence):
///   hoisted into a fresh helper nonterminal `H`, and `H` is referenced in
///   the output production instead. The helper is then flattened recursively.
///
/// A sequence of all-simple items produces a single production. A sequence
/// containing complex items still produces a single production (its symbols
/// are a mix of direct symbols and helper references), unless the whole
/// sequence is empty → `A -> ε`.
fn flatten_sequence_to(
    items: &[&Expr],
    lhs: &str,
    origin: Origin,
    ctx: &mut FlattenCtx<'_>,
) -> usize {
    if items.is_empty() {
        ctx.push_production(Production {
            lhs: lhs.to_string(),
            rhs: Vec::new(),
            origin: Some(origin),
        });
        return 1;
    }

    // For each item, decide simple vs complex and record (symbol | helper-id).
    // For labels that wrap a complex sub-expression, we need to remember the
    // field name and the rhs slot range it occupies, so the driver can wrap
    // exactly those slots.
    let mut rhs: Vec<LrSymbol> = Vec::with_capacity(items.len());
    // Pending field annotations to attach to the production once its rhs is
    // finalized: (field_name, start, end).
    let mut pending_fields: Vec<(String, usize, usize)> = Vec::new();

    for item in items {
        match flatten_sequence_item(item, &mut rhs, ctx) {
            ItemFlatten::Simple => {}
            ItemFlatten::Labeled { name, start, end } => {
                pending_fields.push((name, start, end));
            }
        }
    }

    // Attach the first pending field to the production origin. (Multiple
    // fields on one production are rare; if present, the driver handles them
    // by nesting, but we only need one for the common `left:term (op right)*`
    // shape. This can be extended later.)
    let origin = if let Some((field, start, end)) = pending_fields.into_iter().next() {
        match origin {
            Origin::Rule {
                rule_id,
                rule_name,
                node,
            } => Origin::Labeled {
                rule_id,
                rule_name,
                node,
                field,
                field_start: start,
                field_end: end,
            },
            // If the enclosing origin was already synthetic/labeled, keep it
            // synthetic — nested labels inside helpers don't propagate.
            other => other,
        }
    } else {
        origin
    };

    ctx.push_production(Production {
        lhs: lhs.to_string(),
        rhs,
        origin: Some(origin),
    });
    1
}

enum ItemFlatten {
    Simple,
    Labeled {
        name: String,
        start: usize,
        end: usize,
    },
}

/// Flatten one sequence item, appending its symbol(s) to `rhs`.
fn flatten_sequence_item(
    item: &Expr,
    rhs: &mut Vec<LrSymbol>,
    ctx: &mut FlattenCtx<'_>,
) -> ItemFlatten {
    match item.kind.as_str() {
        "empty" => ItemFlatten::Simple,
        "terminal" | "rule" => {
            rhs.push(symbol_for_ref(item));
            ItemFlatten::Simple
        }
        "sequence" => {
            // Inline a nested sequence's items directly (flatten the
            // sequence-of-sequences).
            for sub in &item.items {
                flatten_sequence_item(sub, rhs, ctx);
            }
            ItemFlatten::Simple
        }
        "alternative" | "repeat" => {
            // Complex: hoist into a helper nonterminal.
            let helper = ctx.fresh_helper();
            rhs.push(LrSymbol::nonterminal(&helper));
            flatten_expr_to(item, &helper, Origin::Synthetic, ctx);
            ItemFlatten::Simple
        }
        "annotation" => {
            // A label wrapping a sub-expression. If the body is simple
            // (terminal/rule), we record the field slot directly. If the body
            // is complex, we hoist it into a helper (which becomes the field's
            // symbol slot).
            let ann = item
                .annotation
                .as_ref()
                .expect("annotation expr without annotation");
            let body = item.body.as_deref().expect("annotation expr without body");

            if ann.name == "label" {
                let field_name = ann.args.first().cloned().unwrap_or_default();
                let start = rhs.len();
                match body.kind.as_str() {
                    "terminal" | "rule" => {
                        rhs.push(symbol_for_ref(body));
                    }
                    "empty" => {}
                    "sequence" => {
                        for sub in &body.items {
                            flatten_sequence_item(sub, rhs, ctx);
                        }
                    }
                    _ => {
                        // Complex body: hoist.
                        let helper = ctx.fresh_helper();
                        rhs.push(LrSymbol::nonterminal(&helper));
                        flatten_expr_to(body, &helper, Origin::Synthetic, ctx);
                    }
                }
                let end = rhs.len();
                ItemFlatten::Labeled {
                    name: field_name,
                    start,
                    end,
                }
            } else {
                // Non-label annotation (@inline, @field, @op, ...): unwrap
                // and flatten the body. These don't affect LR structure.
                flatten_sequence_item(body, rhs, ctx)
            }
        }
        other => {
            debug_assert!(false, "lr::bnf: unhandled item kind '{other}'");
            ItemFlatten::Simple
        }
    }
}

/// Flatten a `repeat` expr (`*`, `+`, `?`) into recursive productions.
fn flatten_repeat_to(expr: &Expr, lhs: &str, origin: Origin, ctx: &mut FlattenCtx<'_>) -> usize {
    let body = expr.body.as_deref().expect("repeat expr without body");
    let min = expr.min;
    let max = expr.max;

    // `?`: min=0, max=1 → A -> B | ε
    if min == 0 && max == Some(1) {
        let _ = flatten_expr_to(body, lhs, origin.clone(), ctx);
        ctx.push_production(Production {
            lhs: lhs.to_string(),
            rhs: Vec::new(),
            origin: Some(origin),
        });
        return 2;
    }

    // For `*` (min=0) and `+` (min=1), and bounded repeats, hoist the body
    // into a helper `B` (so the body's own productions don't collide with
    // `lhs`'s recursive ones), then emit:
    //   `*`  : A -> A B | ε
    //   `+`  : A -> A B | B
    // Bounded `max=N` is rare in practice; we approximate by treating any
    // `max=None or max>1` repeat as the unbounded form. (Full bounded-repeat
    // expansion would bloat tables for little benefit; users can write the
    // explicit shape if they need exact counts.)
    let body_helper = ctx.fresh_helper();
    flatten_expr_to(body, &body_helper, Origin::Synthetic, ctx);

    let body_sym = LrSymbol::nonterminal(&body_helper);

    if min == 0 {
        // `*`: A -> A B | ε
        ctx.push_production(Production {
            lhs: lhs.to_string(),
            rhs: vec![LrSymbol::nonterminal(lhs), body_sym.clone()],
            origin: Some(origin.clone()),
        });
        ctx.push_production(Production {
            lhs: lhs.to_string(),
            rhs: Vec::new(),
            origin: Some(origin),
        });
        2
    } else {
        // `+`: A -> A B | B
        ctx.push_production(Production {
            lhs: lhs.to_string(),
            rhs: vec![LrSymbol::nonterminal(lhs), body_sym.clone()],
            origin: Some(origin.clone()),
        });
        ctx.push_production(Production {
            lhs: lhs.to_string(),
            rhs: vec![body_sym],
            origin: Some(origin),
        });
        2
    }
}

/// Flatten an `annotation` expr that appears as a rule's top-level body
/// (rather than as a sequence item — the sequence-item path is handled in
/// `flatten_sequence_item`).
fn flatten_annotation_to(
    expr: &Expr,
    lhs: &str,
    origin: Origin,
    ctx: &mut FlattenCtx<'_>,
) -> usize {
    let ann = expr
        .annotation
        .as_ref()
        .expect("annotation expr without annotation");
    let body = expr.body.as_deref().expect("annotation expr without body");

    match ann.name.as_str() {
        "label" => {
            // A label as the rule's whole body: flatten the body, then tag
            // the single resulting production (if exactly one) with the
            // field covering its entire rhs.
            let field = ann.args.first().cloned().unwrap_or_default();
            let before = ctx.productions.len();
            let n = flatten_expr_to(body, lhs, origin.clone(), ctx);
            if n == 1 {
                // Patch the just-pushed production to carry the field label.
                let p = &mut ctx.productions[before];
                let rhs_len = p.rhs.len();
                p.origin = Some(match origin {
                    Origin::Rule {
                        rule_id,
                        rule_name,
                        node,
                    } => Origin::Labeled {
                        rule_id,
                        rule_name,
                        node,
                        field,
                        field_start: 0,
                        field_end: rhs_len,
                    },
                    other => other,
                });
            }
            n
        }
        _ => {
            // Non-label annotations: unwrap and flatten the body.
            flatten_expr_to(body, lhs, origin, ctx)
        }
    }
}

/// Build an [`LrSymbol`] for a `terminal` or `rule` expr (which carry their
/// target id in `ref_id`).
fn symbol_for_ref(expr: &Expr) -> LrSymbol {
    let id = expr.ref_id.clone().unwrap_or_default();
    match expr.kind.as_str() {
        "terminal" => LrSymbol::terminal(id),
        "rule" => LrSymbol::nonterminal(id),
        other => panic!("symbol_for_ref called on '{other}' expr"),
    }
}

#[cfg(test)]
pub(super) mod test_support {
    //! Shared test helpers for the LR submodules. Located here (rather than
    //! in a private `tests` module) so `items`, `lalr`, and `table` tests can
    //! construct a minimal BNF grammar from a single rule's expr.

    use super::*;

    /// Build a minimal BNF from a single rule's expr, for unit testing the
    /// flattener in isolation.
    pub fn flatten_one_rule(rule_name: &str, expr: Expr) -> BnfGrammar {
        let rule_id = format!("rule:Test.{rule_name}");
        let aug = "rule:Test.__start".to_string();
        let mut ctx = FlattenCtx {
            ir: &IrDocument::new("Test"),
            productions: Vec::new(),
            nonterminals: Vec::new(),
            terminals: Vec::new(),
            helper_counter: 0,
            cur_rule_id: String::new(),
            cur_rule_name: String::new(),
            cur_inlined: false,
            cur_node: None,
            start: rule_id.clone(),
            start_augmented: aug.clone(),
            seen_nonterminals: Default::default(),
            seen_terminals: Default::default(),
        };
        ctx.register_nonterminal(&aug);
        ctx.push_production(Production {
            lhs: aug,
            rhs: vec![LrSymbol::nonterminal(&rule_id)],
            origin: None,
        });
        ctx.cur_rule_id = rule_id.clone();
        ctx.cur_rule_name = rule_name.to_string();
        ctx.cur_node = Some(rule_name.to_string());
        flatten_expr_to(
            &expr,
            &rule_id,
            Origin::Rule {
                rule_id: rule_id.clone(),
                rule_name: rule_name.to_string(),
                node: Some(rule_name.to_string()),
            },
            &mut ctx,
        );
        ctx.finish()
    }

    pub fn term(id: &str) -> Expr {
        Expr::terminal(format!("expr:t.{id}"), id.to_string())
    }

    pub fn rule(id: &str) -> Expr {
        Expr::rule(format!("expr:r.{id}"), id.to_string())
    }

    pub fn seq(items: Vec<Expr>) -> Expr {
        Expr::sequence("expr:s", items)
    }

    pub fn alt(arms: Vec<Expr>) -> Expr {
        Expr::alternative("expr:a", arms)
    }
}

#[cfg(test)]
mod tests {
    use super::test_support::{alt, flatten_one_rule, rule, seq, term};
    use super::*;

    #[test]
    fn flatten_single_terminal() {
        // A -> x
        let g = flatten_one_rule("A", term("term:Test.x"));
        assert_eq!(g.productions.len(), 2);
        assert_eq!(g.productions[1].lhs, "rule:Test.A");
        assert_eq!(
            g.productions[1].rhs,
            vec![LrSymbol::terminal("term:Test.x")]
        );
    }

    #[test]
    fn flatten_alternative() {
        // A -> x | y | z
        let g = flatten_one_rule(
            "A",
            alt(vec![
                term("term:Test.x"),
                term("term:Test.y"),
                term("term:Test.z"),
            ]),
        );
        assert_eq!(g.productions.len(), 4); // 3 arms + augmented start
        assert_eq!(
            g.productions[1].rhs,
            vec![LrSymbol::terminal("term:Test.x")]
        );
        assert_eq!(
            g.productions[2].rhs,
            vec![LrSymbol::terminal("term:Test.y")]
        );
        assert_eq!(
            g.productions[3].rhs,
            vec![LrSymbol::terminal("term:Test.z")]
        );
    }

    #[test]
    fn flatten_sequence() {
        // A -> x y z
        let g = flatten_one_rule(
            "A",
            seq(vec![
                term("term:Test.x"),
                term("term:Test.y"),
                term("term:Test.z"),
            ]),
        );
        assert_eq!(g.productions.len(), 2);
        assert_eq!(
            g.productions[1].rhs,
            vec![
                LrSymbol::terminal("term:Test.x"),
                LrSymbol::terminal("term:Test.y"),
                LrSymbol::terminal("term:Test.z"),
            ]
        );
    }

    #[test]
    fn flatten_empty() {
        // A -> ε
        let g = flatten_one_rule("A", Expr::empty("expr:e"));
        assert_eq!(g.productions.len(), 2);
        assert!(g.productions[1].rhs.is_empty());
    }

    #[test]
    fn flatten_star_repeat() {
        // A -> B*  →  A -> A B | ε  (B is a helper for the body)
        let g = flatten_one_rule("A", Expr::repeat("expr:r", 0, None, term("term:Test.x")));
        // Expect: augmented, H->x, A->A H, A->ε  = 4 productions.
        assert_eq!(g.productions.len(), 4);
        // H -> x  (body helper, emitted first)
        assert_eq!(g.productions[1].lhs, "rule:Test.A.__h0");
        assert_eq!(
            g.productions[1].rhs,
            vec![LrSymbol::terminal("term:Test.x")]
        );
        // A -> A H
        assert_eq!(g.productions[2].lhs, "rule:Test.A");
        assert_eq!(g.productions[2].rhs.len(), 2);
        assert!(g.productions[2].rhs[0].is_nonterminal());
        // A -> ε
        assert!(g.productions[3].rhs.is_empty());
    }

    #[test]
    fn flatten_plus_repeat() {
        // A -> B+  →  A -> A B | B
        let g = flatten_one_rule("A", Expr::repeat("expr:r", 1, None, term("term:Test.x")));
        // augmented, H->x, A->A H, A->H = 4.
        assert_eq!(g.productions.len(), 4);
        // H -> x
        assert_eq!(
            g.productions[1].rhs,
            vec![LrSymbol::terminal("term:Test.x")]
        );
        // A -> A H
        assert_eq!(g.productions[2].rhs.len(), 2);
        // A -> H
        assert_eq!(g.productions[3].rhs.len(), 1);
    }

    #[test]
    fn flatten_optional() {
        // A -> B?  →  A -> B | ε
        let g = flatten_one_rule("A", Expr::repeat("expr:r", 0, Some(1), term("term:Test.x")));
        // augmented, A->x, A->ε = 3.
        assert_eq!(g.productions.len(), 3);
        assert_eq!(
            g.productions[1].rhs,
            vec![LrSymbol::terminal("term:Test.x")]
        );
        assert!(g.productions[2].rhs.is_empty());
    }

    #[test]
    fn flatten_alternative_in_sequence_is_hoisted() {
        // A -> x (y | z) w  →  H -> y | z ; A -> x H w
        let g = flatten_one_rule(
            "A",
            seq(vec![
                term("term:Test.x"),
                alt(vec![term("term:Test.y"), term("term:Test.z")]),
                term("term:Test.w"),
            ]),
        );
        // augmented, H->y, H->z, A->x H w = 4.
        assert_eq!(g.productions.len(), 4);
        // H -> y
        assert_eq!(g.productions[1].lhs, "rule:Test.A.__h0");
        assert_eq!(
            g.productions[1].rhs,
            vec![LrSymbol::terminal("term:Test.y")]
        );
        // H -> z
        assert_eq!(
            g.productions[2].rhs,
            vec![LrSymbol::terminal("term:Test.z")]
        );
        // A -> x H w
        let a = &g.productions[3];
        assert_eq!(a.lhs, "rule:Test.A");
        assert_eq!(a.rhs.len(), 3);
        assert_eq!(a.rhs[0], LrSymbol::terminal("term:Test.x"));
        assert!(a.rhs[1].is_nonterminal(), "middle should be a helper");
        assert_eq!(a.rhs[2], LrSymbol::terminal("term:Test.w"));
    }

    #[test]
    fn flatten_label_on_simple_body() {
        // A -> label:x  →  one production tagged Labeled{field=x, 0..1}
        let body = Expr::annotation(
            "expr:ann",
            "label",
            vec!["x".to_string()],
            term("term:Test.x"),
        );
        let g = flatten_one_rule("A", body);
        assert_eq!(g.productions.len(), 2);
        match &g.productions[1].origin {
            Some(Origin::Labeled {
                field,
                field_start,
                field_end,
                ..
            }) => {
                assert_eq!(field, "x");
                assert_eq!(*field_start, 0);
                assert_eq!(*field_end, 1);
            }
            other => panic!("expected Labeled origin, got {other:?}"),
        }
    }

    #[test]
    fn augmented_start_is_production_zero() {
        let g = flatten_one_rule("A", term("term:Test.x"));
        assert_eq!(g.productions[0].lhs, "rule:Test.__start");
        assert_eq!(
            g.productions[0].rhs,
            vec![LrSymbol::nonterminal("rule:Test.A")]
        );
        assert!(g.productions[0].origin.is_none());
        assert_eq!(g.start_augmented, "rule:Test.__start");
        assert_eq!(g.start, "rule:Test.A");
    }

    #[test]
    fn terminals_and_nonterminals_collected() {
        // A -> B x
        let g = flatten_one_rule("A", seq(vec![rule("rule:Test.B"), term("term:Test.x")]));
        assert!(g.nonterminals.contains(&"rule:Test.A".to_string()));
        assert!(g.nonterminals.contains(&"rule:Test.B".to_string()));
        assert!(g.nonterminals.contains(&"rule:Test.__start".to_string()));
        assert!(g.terminals.contains(&"term:Test.x".to_string()));
    }
}
