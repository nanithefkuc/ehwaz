//! CST→AST conversion types and helpers.
//!
//! This module defines the `AstValue` type used to represent typed AST nodes
//! during conversion. The actual CST→AST conversion function is generated
//! inline in `parser.rs` by the Rust backend code generator, since the
//! generated `parser.rs` is a standalone file that cannot import from the
//! library crate.
//!
//! The `AstConverter` struct provides helper methods for resolving operator
//! tokens against `%op` group declarations and looking up AST node definitions
//! from IR metadata. These are used by the generated conversion code.

use crate::canonical::ir::{AstNode, IrDocument, OpGroup};
use std::collections::BTreeMap;

/// A typed AST value produced by the conversion pass.
///
/// This is a dynamic representation that can hold any AST node type,
/// operator enum variant, or raw token.
#[derive(Debug, Clone)]
pub enum AstValue {
    /// A typed AST node (struct instance).
    Node {
        /// The AST node type name, e.g. "ExprNode".
        type_name: String,
        /// Field values, keyed by field name.
        fields: BTreeMap<String, AstValue>,
    },
    /// An operator enum variant.
    Op {
        /// The stable operator group ID, e.g. "op-group:Arith.infix.1".
        group: String,
        /// The operator variant name, e.g. "Plus".
        variant: String,
        /// The raw token text.
        text: String,
    },
    /// A raw token (terminal leaf).
    Token {
        /// The token kind string, e.g. "term:Arith.NUMBER".
        kind: String,
        /// The token text.
        text: String,
    },
    /// A list of values (for `many` cardinality fields).
    List(Vec<AstValue>),
    /// A missing optional value.
    None,
}

/// Context for CST→AST conversion, carrying IR metadata needed for
/// resolving field types and operator groups.
pub struct AstConverter<'a> {
    /// Operator group lookup by stable group ID.
    pub op_groups: BTreeMap<&'a str, &'a OpGroup>,
    /// AST node lookup by source rule ID.
    pub ast_nodes: BTreeMap<&'a str, &'a AstNode>,
}

impl<'a> AstConverter<'a> {
    pub fn new(ir: &'a IrDocument) -> Self {
        let op_groups: BTreeMap<&str, &OpGroup> = ir
            .ast
            .op_groups
            .iter()
            .map(|g| (g.id.as_str(), g))
            .collect();

        let ast_nodes: BTreeMap<&str, &AstNode> = ir
            .ast
            .nodes
            .iter()
            .map(|n| (n.source_rule.as_str(), n))
            .collect();

        Self {
            op_groups,
            ast_nodes,
        }
    }

    /// Resolve an operator token against the declared `%op` groups.
    ///
    /// Returns the operator enum variant if the token text matches a
    /// spelling in any operator group.
    pub fn resolve_op(&self, token_text: &str, group_id: Option<&str>) -> Option<AstValue> {
        if let Some(group_id) = group_id {
            // Resolve against a specific stable group identity.
            let group = self.op_groups.get(group_id)?;
            if let Some(mapping) = group.mappings.get(token_text) {
                return Some(AstValue::Op {
                    group: group.id.clone(),
                    variant: mapping.op_name.clone(),
                    text: token_text.to_string(),
                });
            }
            return None;
        }

        // Bare @op: search all groups.
        for group in self.op_groups.values() {
            if let Some(mapping) = group.mappings.get(token_text) {
                return Some(AstValue::Op {
                    group: group.id.clone(),
                    variant: mapping.op_name.clone(),
                    text: token_text.to_string(),
                });
            }
        }

        None
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::canonical::ir::{AstNode, IrDocument, OpGroup, OpMapping};

    fn make_ir_with_op_group() -> IrDocument {
        let mut doc = IrDocument::new("Test");
        let mut mappings = BTreeMap::new();
        mappings.insert(
            "+".to_string(),
            OpMapping {
                op_name: "Plus".to_string(),
                binding_power: None,
                associativity: None,
            },
        );
        mappings.insert(
            "-".to_string(),
            OpMapping {
                op_name: "Minus".to_string(),
                binding_power: None,
                associativity: None,
            },
        );
        doc.ast.op_groups.push(OpGroup {
            id: "op-group:Test.infix.1".to_string(),
            name: "infix".to_string(),
            mappings,
            binding_power: 0,
            associativity: "left".to_string(),
            fixity: "infix".to_string(),
        });
        doc.ast.nodes.push(AstNode {
            id: "ast:Test:ExprNode".to_string(),
            name: "ExprNode".to_string(),
            source_rule: "rule:Test.expr".to_string(),
            fields: Vec::new(),
        });
        doc
    }

    #[test]
    fn ast_value_node_roundtrip() {
        let mut fields = BTreeMap::new();
        fields.insert("left".to_string(), AstValue::None);
        let node = AstValue::Node {
            type_name: "ExprNode".to_string(),
            fields,
        };
        match &node {
            AstValue::Node { type_name, .. } => {
                assert_eq!(type_name, "ExprNode");
            }
            _ => panic!("expected Node variant"),
        }
    }

    #[test]
    fn ast_value_op_roundtrip() {
        let op = AstValue::Op {
            group: "infix".to_string(),
            variant: "Plus".to_string(),
            text: "+".to_string(),
        };
        match &op {
            AstValue::Op {
                group,
                variant,
                text,
            } => {
                assert_eq!(group, "infix");
                assert_eq!(variant, "Plus");
                assert_eq!(text, "+");
            }
            _ => panic!("expected Op variant"),
        }
    }

    #[test]
    fn ast_value_token_roundtrip() {
        let token = AstValue::Token {
            kind: "term:Test.NUMBER".to_string(),
            text: "42".to_string(),
        };
        match &token {
            AstValue::Token { kind, text } => {
                assert_eq!(kind, "term:Test.NUMBER");
                assert_eq!(text, "42");
            }
            _ => panic!("expected Token variant"),
        }
    }

    #[test]
    fn ast_value_list_roundtrip() {
        let list = AstValue::List(vec![AstValue::None, AstValue::None]);
        match &list {
            AstValue::List(items) => assert_eq!(items.len(), 2),
            _ => panic!("expected List variant"),
        }
    }

    #[test]
    fn ast_value_none_roundtrip() {
        let value = AstValue::None;
        match &value {
            AstValue::None => {}
            _ => panic!("expected None variant"),
        }
    }

    #[test]
    fn ast_converter_new_populates_op_groups_and_nodes() {
        let doc = make_ir_with_op_group();
        let converter = AstConverter::new(&doc);

        assert_eq!(converter.op_groups.len(), 1);
        assert!(converter.op_groups.contains_key("op-group:Test.infix.1"));
        assert_eq!(converter.ast_nodes.len(), 1);
        assert!(converter.ast_nodes.contains_key("rule:Test.expr"));
    }

    #[test]
    fn ast_converter_new_handles_empty_ir() {
        let doc = IrDocument::new("Empty");
        let converter = AstConverter::new(&doc);
        assert!(converter.op_groups.is_empty());
        assert!(converter.ast_nodes.is_empty());
    }

    #[test]
    fn resolve_op_returns_variant_for_known_spelling() {
        let doc = make_ir_with_op_group();
        let converter = AstConverter::new(&doc);

        let resolved = converter.resolve_op("+", None).expect("should resolve");
        match resolved {
            AstValue::Op {
                group,
                variant,
                text,
            } => {
                assert_eq!(group, "op-group:Test.infix.1");
                assert_eq!(variant, "Plus");
                assert_eq!(text, "+");
            }
            _ => panic!("expected Op variant"),
        }
    }

    #[test]
    fn resolve_op_returns_none_for_unknown_spelling() {
        let doc = make_ir_with_op_group();
        let converter = AstConverter::new(&doc);
        assert!(converter.resolve_op("?", None).is_none());
    }

    #[test]
    fn resolve_op_with_group_name_returns_variant() {
        let doc = make_ir_with_op_group();
        let converter = AstConverter::new(&doc);

        let resolved = converter
            .resolve_op("-", Some("op-group:Test.infix.1"))
            .expect("should resolve");
        match resolved {
            AstValue::Op { variant, .. } => assert_eq!(variant, "Minus"),
            _ => panic!("expected Op variant"),
        }
    }

    #[test]
    fn resolve_op_with_unknown_group_returns_none() {
        let doc = make_ir_with_op_group();
        let converter = AstConverter::new(&doc);
        assert!(converter.resolve_op("+", Some("prefix")).is_none());
    }

    #[test]
    fn resolve_op_with_group_name_returns_none_for_unknown_spelling() {
        let doc = make_ir_with_op_group();
        let converter = AstConverter::new(&doc);
        assert!(
            converter
                .resolve_op("?", Some("op-group:Test.infix.1"))
                .is_none()
        );
    }
}
