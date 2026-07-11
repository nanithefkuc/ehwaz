use crate::canonical::ir::{Expr, ExprAnnotation};

/// Compare two `Expr` subtrees for structural equality, ignoring expression IDs.
///
/// Two expressions are considered structurally equal when they have the same
/// `kind`, `ref_id`, `ordered`, `min`, `max`, annotation (name + args), and
/// recursively equal `items`, `arms`, and `body`. The `id` field is ignored
/// because every `Expr` node is assigned a unique ID during canonicalization.
pub fn expr_structural_eq(a: &Expr, b: &Expr) -> bool {
    if a.kind != b.kind {
        return false;
    }
    if a.ref_id != b.ref_id {
        return false;
    }
    if a.ordered != b.ordered {
        return false;
    }
    if a.min != b.min {
        return false;
    }
    if a.max != b.max {
        return false;
    }
    if !annotation_eq(&a.annotation, &b.annotation) {
        return false;
    }
    if a.items.len() != b.items.len() {
        return false;
    }
    for (ai, bi) in a.items.iter().zip(&b.items) {
        if !expr_structural_eq(ai, bi) {
            return false;
        }
    }
    if a.arms.len() != b.arms.len() {
        return false;
    }
    for (ai, bi) in a.arms.iter().zip(&b.arms) {
        if !expr_structural_eq(ai, bi) {
            return false;
        }
    }
    match (&a.body, &b.body) {
        (Some(ab), Some(bb)) => expr_structural_eq(ab, bb),
        (None, None) => true,
        _ => false,
    }
}

fn annotation_eq(a: &Option<ExprAnnotation>, b: &Option<ExprAnnotation>) -> bool {
    match (a, b) {
        (Some(a), Some(b)) => a.name == b.name && a.args == b.args,
        (None, None) => true,
        _ => false,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn equal_despite_different_ids() {
        let a = Expr::terminal("expr:A.t1", "term:X");
        let b = Expr::terminal("expr:B.t2", "term:X");
        assert!(expr_structural_eq(&a, &b));
    }

    #[test]
    fn different_ref_id_not_equal() {
        let a = Expr::terminal("id", "term:X");
        let b = Expr::terminal("id", "term:Y");
        assert!(!expr_structural_eq(&a, &b));
    }

    #[test]
    fn nested_sequence_equal() {
        let a = Expr::sequence(
            "id-a",
            vec![
                Expr::terminal("id-a-1", "term:X"),
                Expr::rule("id-a-2", "rule:R"),
            ],
        );
        let b = Expr::sequence(
            "id-b",
            vec![
                Expr::terminal("id-b-1", "term:X"),
                Expr::rule("id-b-2", "rule:R"),
            ],
        );
        assert!(expr_structural_eq(&a, &b));
    }

    #[test]
    fn nested_sequence_different_order_not_equal() {
        let a = Expr::sequence(
            "id-a",
            vec![
                Expr::terminal("id-a-1", "term:X"),
                Expr::rule("id-a-2", "rule:R"),
            ],
        );
        let b = Expr::sequence(
            "id-b",
            vec![
                Expr::rule("id-b-1", "rule:R"),
                Expr::terminal("id-b-2", "term:X"),
            ],
        );
        assert!(!expr_structural_eq(&a, &b));
    }

    #[test]
    fn repeat_bounds_compared() {
        let a = Expr::repeat("id-a", 0, Some(1), Expr::terminal("t1", "term:X"));
        let b = Expr::repeat("id-b", 0, None, Expr::terminal("t2", "term:X"));
        assert!(!expr_structural_eq(&a, &b));
    }

    #[test]
    fn annotation_compared() {
        let a = Expr::annotation("id-a", "foo", vec!["x".to_string()], Expr::empty("e1"));
        let b = Expr::annotation("id-b", "foo", vec!["x".to_string()], Expr::empty("e2"));
        assert!(expr_structural_eq(&a, &b));

        let c = Expr::annotation("id-c", "foo", vec!["y".to_string()], Expr::empty("e3"));
        assert!(!expr_structural_eq(&a, &c));
    }

    #[test]
    fn alternative_arms_compared_recursively() {
        let a = Expr::alternative(
            "id-a",
            vec![
                Expr::sequence(
                    "id-a-1",
                    vec![
                        Expr::terminal("id-a-1-1", "term:X"),
                        Expr::terminal("id-a-1-2", "term:Y"),
                    ],
                ),
                Expr::terminal("id-a-2", "term:Z"),
            ],
        );
        let b = Expr::alternative(
            "id-b",
            vec![
                Expr::sequence(
                    "id-b-1",
                    vec![
                        Expr::terminal("id-b-1-1", "term:X"),
                        Expr::terminal("id-b-1-2", "term:Y"),
                    ],
                ),
                Expr::terminal("id-b-2", "term:Z"),
            ],
        );
        assert!(expr_structural_eq(&a, &b));
    }

    #[test]
    fn different_kind_not_equal() {
        let a = Expr::terminal("id", "term:X");
        let b = Expr::rule("id", "term:X");
        assert!(!expr_structural_eq(&a, &b));
    }

    #[test]
    fn different_ordered_flag_not_equal() {
        let a = Expr {
            id: "id".to_string(),
            kind: "alternative".to_string(),
            ordered: true,
            arms: vec![Expr::terminal("a", "term:X")],
            ..Default::default()
        };
        let b = Expr {
            id: "id".to_string(),
            kind: "alternative".to_string(),
            ordered: false,
            arms: vec![Expr::terminal("a", "term:X")],
            ..Default::default()
        };
        assert!(!expr_structural_eq(&a, &b));
    }

    #[test]
    fn different_min_not_equal() {
        let a = Expr::repeat("id-a", 0, None, Expr::terminal("t", "term:X"));
        let b = Expr::repeat("id-b", 1, None, Expr::terminal("t", "term:X"));
        assert!(!expr_structural_eq(&a, &b));
    }

    #[test]
    fn different_max_not_equal() {
        let a = Expr::repeat("id-a", 0, Some(2), Expr::terminal("t", "term:X"));
        let b = Expr::repeat("id-b", 0, Some(3), Expr::terminal("t", "term:X"));
        assert!(!expr_structural_eq(&a, &b));
    }

    #[test]
    fn different_items_length_not_equal() {
        let a = Expr::sequence(
            "id-a",
            vec![
                Expr::terminal("t1", "term:X"),
                Expr::terminal("t2", "term:Y"),
            ],
        );
        let b = Expr::sequence("id-b", vec![Expr::terminal("t1", "term:X")]);
        assert!(!expr_structural_eq(&a, &b));
    }

    #[test]
    fn different_arms_length_not_equal() {
        let a = Expr::alternative(
            "id-a",
            vec![
                Expr::terminal("t1", "term:X"),
                Expr::terminal("t2", "term:Y"),
            ],
        );
        let b = Expr::alternative("id-b", vec![Expr::terminal("t1", "term:X")]);
        assert!(!expr_structural_eq(&a, &b));
    }

    #[test]
    fn body_some_vs_none_not_equal() {
        let a = Expr::repeat("id-a", 0, None, Expr::terminal("t", "term:X"));
        let b = Expr {
            id: "id-b".to_string(),
            kind: "repeat".to_string(),
            min: 0,
            max: None,
            body: None,
            ..Default::default()
        };
        assert!(!expr_structural_eq(&a, &b));
    }

    #[test]
    fn body_some_vs_some_compared_recursively() {
        let a = Expr::repeat("id-a", 0, None, Expr::terminal("t", "term:X"));
        let b = Expr::repeat("id-b", 0, None, Expr::terminal("t", "term:Y"));
        assert!(!expr_structural_eq(&a, &b));
    }

    #[test]
    fn annotation_some_vs_none_not_equal() {
        let a = Expr::annotation("id-a", "foo", vec![], Expr::empty("e"));
        let b = Expr::empty("id-b");
        assert!(!expr_structural_eq(&a, &b));
    }

    #[test]
    fn annotation_name_differs_not_equal() {
        let a = Expr::annotation("id-a", "foo", vec![], Expr::empty("e1"));
        let b = Expr::annotation("id-b", "bar", vec![], Expr::empty("e2"));
        assert!(!expr_structural_eq(&a, &b));
    }
}
