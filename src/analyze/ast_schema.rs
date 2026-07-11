use std::collections::{BTreeMap, BTreeSet};

use crate::canonical::ir::{AstFieldType, Diagnostic, Expr, IrDocument, ParserFamily, Span};

/// Resolves the concrete type of every supported AST field and reports field
/// shapes that the AST backends cannot represent consistently.
pub fn finalize_ast_schema(ir: &mut IrDocument) -> Vec<Diagnostic> {
    let grammar_name = ir.grammar.name.clone();
    let lalr = ir.grammar.parser_type.family == ParserFamily::Lalr;
    let inlined_rules = ir.ast.inlined_rules.clone();
    let ast_nodes_by_rule: BTreeMap<String, String> = ir
        .ast
        .nodes
        .iter()
        .map(|node| (node.source_rule.clone(), node.id.clone()))
        .collect();
    let rule_labels: BTreeMap<String, RuleLabels> = ir
        .syntax
        .rules
        .iter()
        .map(|rule| (rule.id.clone(), RuleLabels::from_expr(&rule.expr)))
        .collect();

    let mut diagnostics = Vec::new();

    for node in &mut ir.ast.nodes {
        let labels = rule_labels.get(&node.source_rule);

        for field in &mut node.fields {
            // Recompute rather than wrapping an earlier result, making the pass
            // idempotent while ensuring invalid fields never retain a type.
            field.resolved_type = None;

            let label_is_partial = labels.is_some_and(|labels| {
                labels.partial.contains(&field.name) && labels.field_came_from_label(field)
            });
            let label_is_ambiguous = labels.is_some_and(|labels| {
                labels.ambiguous.contains(&field.name) && labels.field_came_from_label(field)
            });
            let label_is_heterogeneous = labels.is_some_and(|labels| {
                field.from.iter().any(|source| {
                    labels
                        .elements_by_id
                        .get(source)
                        .is_some_and(|element| element != &field.element)
                })
            });

            let result = if lalr {
                Err("AST fields are not supported for LALR grammars".to_string())
            } else if label_is_partial {
                Err(format!(
                    "AST field '{}.{}' is labeled in only some alternatives",
                    node.name, field.name
                ))
            } else if label_is_ambiguous {
                Err(format!(
                    "AST field '{}.{}' has ambiguous occurrences across alternatives",
                    node.name, field.name
                ))
            } else if label_is_heterogeneous {
                Err(format!(
                    "AST field '{}.{}' has inconsistent element types",
                    node.name, field.name
                ))
            } else if field.from.len() > 1 && field.kind != "many" {
                Err(format!(
                    "AST field '{}.{}' is produced by multiple labeled expressions",
                    node.name, field.name
                ))
            } else {
                resolve_field_type(
                    &field.kind,
                    &field.element,
                    &ast_nodes_by_rule,
                    &inlined_rules,
                )
            };

            match result {
                Ok(resolved_type) => field.resolved_type = Some(resolved_type),
                Err(message) => {
                    push_diagnostic(&mut diagnostics, &grammar_name, message, field.span.clone())
                }
            }
        }
    }

    diagnostics
}

fn resolve_field_type(
    kind: &str,
    element: &str,
    ast_nodes_by_rule: &BTreeMap<String, String>,
    inlined_rules: &BTreeSet<String>,
) -> Result<AstFieldType, String> {
    let base = if element.starts_with("term:") {
        AstFieldType::TokenText
    } else if element.starts_with("rule:") {
        if inlined_rules.contains(element) {
            return Err(format!(
                "AST field targets inlined rule '{element}', which has no concrete AST node"
            ));
        }

        let node_id = ast_nodes_by_rule.get(element).ok_or_else(|| {
            format!("AST field targets rule '{element}', which has no concrete AST node")
        })?;
        AstFieldType::Node {
            node_id: node_id.clone(),
        }
    } else {
        return Err(match element {
            "sequence" => "AST field labels a sequence, which is unsupported".to_string(),
            "alternative" => "AST field labels an alternative, which is unsupported".to_string(),
            _ => format!(
                "AST field has unsupported element '{element}'; expected a terminal or rule ID"
            ),
        });
    };

    match kind {
        "one" => Ok(base),
        "optional" => Ok(AstFieldType::Optional {
            inner: Box::new(base),
        }),
        "many" => Ok(AstFieldType::List {
            inner: Box::new(base),
        }),
        _ => Err(format!("AST field has unknown cardinality '{kind}'")),
    }
}

fn push_diagnostic(
    diagnostics: &mut Vec<Diagnostic>,
    grammar_name: &str,
    message: String,
    span: Option<Span>,
) {
    let counter = diagnostics.len() + 1;
    diagnostics.push(Diagnostic {
        id: format!("diag:{grammar_name}.unsupported_ast_shape.{counter}"),
        uid: None,
        kind: "unsupported_ast_shape".to_string(),
        severity: "error".to_string(),
        decision: None,
        lookahead_k: None,
        conflicting_arms: Vec::new(),
        witness: Vec::new(),
        message,
        suggestions: Vec::new(),
        span,
    });
}

#[derive(Default)]
struct RuleLabels {
    ids_by_name: BTreeMap<String, BTreeSet<String>>,
    elements_by_id: BTreeMap<String, String>,
    partial: BTreeSet<String>,
    ambiguous: BTreeSet<String>,
}

impl RuleLabels {
    fn from_expr(expr: &Expr) -> Self {
        let mut labels = Self::default();
        collect_label_ids(expr, &mut labels.ids_by_name, &mut labels.elements_by_id);
        collect_alternative_labels(expr, &mut labels.partial, &mut labels.ambiguous);
        labels
    }

    fn field_came_from_label(&self, field: &crate::canonical::ir::AstField) -> bool {
        self.ids_by_name.get(&field.name).is_some_and(|ids| {
            !field.from.is_empty() && field.from.iter().all(|source| ids.contains(source))
        })
    }
}

fn collect_label_ids(
    expr: &Expr,
    labels: &mut BTreeMap<String, BTreeSet<String>>,
    elements: &mut BTreeMap<String, String>,
) {
    if let Some(annotation) = &expr.annotation
        && annotation.name == "label"
        && let Some(name) = annotation.args.first()
    {
        labels
            .entry(name.clone())
            .or_default()
            .insert(expr.id.clone());
        if let Some(element) = label_element(expr.body.as_deref()) {
            elements.insert(expr.id.clone(), element);
        }
    }

    for child in expr_children(expr) {
        collect_label_ids(child, labels, elements);
    }
}

fn collect_alternative_labels(
    expr: &Expr,
    partial: &mut BTreeSet<String>,
    ambiguous: &mut BTreeSet<String>,
) {
    if expr.kind == "alternative" && !expr.arms.is_empty() {
        let labels_by_arm: Vec<BTreeSet<String>> = expr
            .arms
            .iter()
            .map(|arm| {
                let mut labels = BTreeSet::new();
                collect_label_names(arm, &mut labels);
                labels
            })
            .collect();

        let all_labels: BTreeSet<String> = labels_by_arm
            .iter()
            .flat_map(|labels| labels.iter().cloned())
            .collect();
        for label in all_labels {
            let containing_arms = labels_by_arm
                .iter()
                .filter(|labels| labels.contains(&label))
                .count();
            if containing_arms != labels_by_arm.len() {
                partial.insert(label.clone());
            }
            if containing_arms > 1 {
                ambiguous.insert(label);
            }
        }
    }

    for child in expr_children(expr) {
        collect_alternative_labels(child, partial, ambiguous);
    }
}

fn label_element(body: Option<&Expr>) -> Option<String> {
    let mut inner = body?;
    if inner.kind == "annotation" {
        inner = inner.body.as_deref()?;
    }
    if inner.kind == "repeat" {
        inner = inner.body.as_deref()?;
    }
    match inner.kind.as_str() {
        "rule" | "terminal" => inner.ref_id.clone(),
        _ => Some(inner.kind.clone()),
    }
}

fn collect_label_names(expr: &Expr, labels: &mut BTreeSet<String>) {
    if let Some(annotation) = &expr.annotation
        && annotation.name == "label"
        && let Some(name) = annotation.args.first()
    {
        labels.insert(name.clone());
    }

    for child in expr_children(expr) {
        collect_label_names(child, labels);
    }
}

fn expr_children(expr: &Expr) -> impl Iterator<Item = &Expr> {
    expr.items
        .iter()
        .chain(expr.arms.iter())
        .chain(expr.body.iter().map(Box::as_ref))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::canonical::canonicalizer::Canonicalizer;
    use crate::parser::parser::Parser;

    fn canonicalize(source: &str) -> IrDocument {
        let surface = Parser::new().parse(source).unwrap();
        Canonicalizer::new("test.ehwaz", source)
            .canonicalize(surface)
            .unwrap()
    }

    fn field<'a>(ir: &'a IrDocument, name: &str) -> &'a crate::canonical::ir::AstField {
        ir.ast
            .nodes
            .iter()
            .flat_map(|node| &node.fields)
            .find(|field| field.name == name)
            .unwrap()
    }

    #[test]
    fn resolves_terminal_one_optional_and_many() {
        let mut ir = canonicalize(
            "%grammar Test\n%start root\nroot = single:ONE (maybe:TWO)? (repeated:THREE)*\nONE = \"1\"\nTWO = \"2\"\nTHREE = \"3\"\n",
        );

        assert!(finalize_ast_schema(&mut ir).is_empty());
        assert_eq!(
            field(&ir, "single").resolved_type,
            Some(AstFieldType::TokenText)
        );
        assert_eq!(
            field(&ir, "maybe").resolved_type,
            Some(AstFieldType::Optional {
                inner: Box::new(AstFieldType::TokenText),
            })
        );
        assert_eq!(
            field(&ir, "repeated").resolved_type,
            Some(AstFieldType::List {
                inner: Box::new(AstFieldType::TokenText),
            })
        );
    }

    #[test]
    fn rejects_rule_target_without_ast_node() {
        let mut ir = canonicalize(
            "%grammar Test\n%start root\nroot = child:leaf\nleaf = TOKEN\nTOKEN = \"x\"\n",
        );

        let diagnostics = finalize_ast_schema(&mut ir);
        assert_eq!(diagnostics.len(), 1);
        assert!(diagnostics[0].message.contains("no concrete AST node"));
        assert_eq!(field(&ir, "child").resolved_type, None);
    }

    #[test]
    fn rejects_sequence_label() {
        let mut ir = canonicalize(
            "%grammar Test\n%start root\nroot = pair:(ONE TWO)\nONE = \"1\"\nTWO = \"2\"\n",
        );

        let diagnostics = finalize_ast_schema(&mut ir);
        assert_eq!(diagnostics.len(), 1);
        assert!(diagnostics[0].message.contains("sequence"));
        assert_eq!(field(&ir, "pair").resolved_type, None);
    }

    #[test]
    fn rejects_label_present_in_only_some_alternatives_with_field_span() {
        let mut ir = canonicalize(
            "%grammar Test\n%start root\nroot = value:ONE | TWO\nONE = \"1\"\nTWO = \"2\"\n",
        );
        let expected_span = field(&ir, "value").span.clone().unwrap();

        let diagnostics = finalize_ast_schema(&mut ir);
        assert_eq!(diagnostics.len(), 1);
        assert!(diagnostics[0].message.contains("only some alternatives"));
        let diagnostic_span = diagnostics[0].span.as_ref().unwrap();
        assert_eq!(diagnostic_span.start_byte, expected_span.start_byte);
        assert_eq!(diagnostic_span.end_byte, expected_span.end_byte);
    }

    #[test]
    fn rejects_duplicate_label_once() {
        let mut ir = canonicalize(
            "%grammar Test\n%start root\nroot = value:ONE value:TWO\nONE = \"1\"\nTWO = \"2\"\n",
        );

        let diagnostics = finalize_ast_schema(&mut ir);
        assert_eq!(diagnostics.len(), 1);
        assert!(
            diagnostics[0]
                .message
                .contains("inconsistent element types")
        );
        assert_eq!(field(&ir, "value").resolved_type, None);
    }

    #[test]
    fn rejects_labeled_lalr_field() {
        let mut ir = canonicalize(
            "%grammar Test\n%type LALR\n%start root\nroot = value:TOKEN\nTOKEN = \"x\"\n",
        );

        let diagnostics = finalize_ast_schema(&mut ir);
        assert_eq!(diagnostics.len(), 1);
        assert!(diagnostics[0].message.contains("LALR"));
        assert_eq!(diagnostics[0].kind, "unsupported_ast_shape");
        assert_eq!(field(&ir, "value").resolved_type, None);
    }
}
