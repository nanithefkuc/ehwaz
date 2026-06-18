use crate::canonical::ir::Expr;
use crate::util::id::expr_id;
use std::collections::HashMap;

/// Run the canonicalizer optimization passes to a fixpoint.
///
/// Currently this runs C1 (Empty Node Elimination). C3 and C2 will be added
/// here as they are implemented, since the three passes interact and must be
/// iterated until the tree stabilizes.
pub fn run_to_fixpoint(rules: &mut [crate::canonical::ir::RuleDef], grammar_name: &str) -> bool {
    let mut counters: HashMap<String, usize> = HashMap::new();
    let mut any_changed = false;

    loop {
        let mut changed = false;
        for rule in rules.iter_mut() {
            let rule_name = rule.name.clone();
            let mut next_id = || {
                let counter = counters.entry(rule_name.clone()).or_insert(0);
                *counter += 1;
                let suffix = if *counter == 1 {
                    "c1".to_string()
                } else {
                    format!("c1_{counter}")
                };
                expr_id(grammar_name, &rule_name, &suffix)
            };
            changed |= eliminate_empty_nodes(&mut rule.expr, &mut next_id);
        }

        if !changed {
            break;
        }
        any_changed = true;
    }

    any_changed
}

/// C1 — Empty Node Elimination.
///
/// For every sequence containing `empty` items, strip them. If the sequence
/// becomes empty, replace it with `Expr::empty`. If it contains a single item,
/// replace the sequence with that item.
///
/// Note: as of the current surface grammar, `normalize_expr` only produces
/// `empty` nodes for explicit `SurfaceExprKind::Empty`, which the parser never
/// emits inside sequences. This pass is therefore inactive on surface grammars
/// but is kept wired so future canonicalizer transformations (or surface
/// syntax additions) that introduce empty-in-sequence shapes are handled.
pub fn eliminate_empty_nodes<F>(expr: &mut Expr, next_id: &mut F) -> bool
where
    F: FnMut() -> String,
{
    let mut changed = false;

    // Recursively process children first.
    for item in &mut expr.items {
        changed |= eliminate_empty_nodes(item, next_id);
    }
    for arm in &mut expr.arms {
        changed |= eliminate_empty_nodes(arm, next_id);
    }
    if let Some(body) = &mut expr.body {
        changed |= eliminate_empty_nodes(body, next_id);
    }

    // Apply the rewrite to this node if it is a sequence.
    if expr.kind == "sequence" && expr.items.iter().any(|e| e.kind == "empty") {
        let pruned: Vec<Expr> = expr.items.drain(..).filter(|e| e.kind != "empty").collect();
        if pruned.is_empty() {
            *expr = Expr::empty(next_id());
        } else if pruned.len() == 1 {
            *expr = pruned.into_iter().next().unwrap();
        } else {
            expr.items = pruned;
        }
        changed = true;
    }

    changed
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::canonical::ir::Expr;

    fn next_id() -> String {
        use std::sync::atomic::{AtomicUsize, Ordering};
        static COUNTER: AtomicUsize = AtomicUsize::new(0);
        format!(
            "expr:test.rule.c1_{}",
            COUNTER.fetch_add(1, Ordering::SeqCst)
        )
    }

    #[test]
    fn strips_empty_from_sequence() {
        let mut expr = Expr::sequence(
            "id",
            vec![
                Expr::terminal("t1", "term:X"),
                Expr::empty("e1"),
                Expr::terminal("t2", "term:Y"),
            ],
        );
        eliminate_empty_nodes(&mut expr, &mut next_id);
        assert_eq!(expr.kind, "sequence");
        assert_eq!(expr.items.len(), 2);
        assert_eq!(expr.items[0].ref_id, Some("term:X".to_string()));
        assert_eq!(expr.items[1].ref_id, Some("term:Y".to_string()));
    }

    #[test]
    fn collapses_sequence_to_empty_when_all_items_empty() {
        let mut expr = Expr::sequence("id", vec![Expr::empty("e1"), Expr::empty("e2")]);
        eliminate_empty_nodes(&mut expr, &mut next_id);
        assert_eq!(expr.kind, "empty");
    }

    #[test]
    fn collapses_sequence_to_single_item() {
        let mut expr = Expr::sequence(
            "id",
            vec![Expr::empty("e1"), Expr::terminal("t1", "term:X")],
        );
        eliminate_empty_nodes(&mut expr, &mut next_id);
        assert_eq!(expr.kind, "terminal");
        assert_eq!(expr.ref_id, Some("term:X".to_string()));
    }

    #[test]
    fn leaves_sequence_without_empty_unchanged() {
        let mut expr = Expr::sequence(
            "id",
            vec![
                Expr::terminal("t1", "term:X"),
                Expr::terminal("t2", "term:Y"),
            ],
        );
        eliminate_empty_nodes(&mut expr, &mut next_id);
        assert_eq!(expr.kind, "sequence");
        assert_eq!(expr.items.len(), 2);
    }

    #[test]
    fn processes_nested_sequences() {
        let mut expr = Expr::sequence(
            "id",
            vec![
                Expr::sequence(
                    "inner",
                    vec![Expr::empty("e1"), Expr::terminal("t1", "term:X")],
                ),
                Expr::empty("e2"),
            ],
        );
        eliminate_empty_nodes(&mut expr, &mut next_id);
        assert_eq!(expr.kind, "terminal");
        assert_eq!(expr.ref_id, Some("term:X".to_string()));
    }
}
