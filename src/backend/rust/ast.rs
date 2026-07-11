use crate::backend::symbols::{Language, NameCase, SymbolAllocator, string_literal};
use crate::canonical::ir::{AstField, AstFieldType, AstNode, IrDocument};
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write;

use super::generate::format_rust_source;
use super::token::{to_pascal_case, to_snake_case};

/// Region markers for the Rust AST section.
pub const AST_REGION_START: &str = "// <ehwaz:region ast:start>";
pub const AST_REGION_END: &str = "// <ehwaz:region ast:end>";

/// Generate the Rust AST section: op enums, ResolvedOp, node structs, cst_to_ast converter.
///
/// `node_kind_map` maps rule names and `leaf:<terminal_id>` keys to their `NodeKind`
/// variant names; it is used to emit `match kind { NodeKind::Variant => ... }` arms
/// in the CST→AST converter instead of string comparisons.
pub fn generate_ast_section(ir: &IrDocument, node_kind_map: &BTreeMap<String, String>) -> String {
    let mut allocated_ir = ir.clone();
    let mut type_symbols = SymbolAllocator::new(Language::Rust);
    for reserved in [
        "AstNode",
        "ResolvedOp",
        "TokenKind",
        "NodeKind",
        "Span",
        "Token",
        "Lexer",
        "Parser",
        "ParseError",
        "ParseResult",
        "NodeId",
        "CstNodeData",
        "CstNode",
        "Cst",
    ] {
        type_symbols.allocate(reserved, NameCase::Pascal, "GeneratedType");
    }
    for node in &mut allocated_ir.ast.nodes {
        node.name = type_symbols.allocate(&node.name, NameCase::Pascal, "Node");
    }
    for group in &mut allocated_ir.ast.op_groups {
        for mapping in group.mappings.values_mut() {
            mapping.op_name = SymbolAllocator::new(Language::Rust).allocate(
                &mapping.op_name,
                NameCase::Pascal,
                "Operator",
            );
        }
    }

    let mut field_sources = BTreeMap::new();
    for node in &mut allocated_ir.ast.nodes {
        let mut fields = SymbolAllocator::new(Language::Rust);
        for field in &mut node.fields {
            let source = field.name.clone();
            field.name = fields.allocate(&source, NameCase::Snake, "field");
            field_sources.insert((node.id.clone(), field.name.clone()), source);
        }
    }

    generate_allocated_ast_section(&allocated_ir, node_kind_map, &field_sources)
}

fn generate_allocated_ast_section(
    ir: &IrDocument,
    node_kind_map: &BTreeMap<String, String>,
    field_sources: &BTreeMap<(String, String), String>,
) -> String {
    let mut out = String::new();

    // Generate operator enums from %op groups.
    // Assign unique enum names: when multiple groups share the same name
    // (e.g. multiple "infix" groups at different precedence levels), append
    // a numeric suffix.
    let mut enum_symbols = SymbolAllocator::new(Language::Rust);
    for reserved in [
        "AstNode",
        "ResolvedOp",
        "TokenKind",
        "NodeKind",
        "Span",
        "Token",
        "Lexer",
        "Parser",
        "ParseError",
        "ParseResult",
        "NodeId",
        "CstNodeData",
        "CstNode",
        "Cst",
    ] {
        enum_symbols.allocate(reserved, NameCase::Pascal, "GeneratedType");
    }
    for node in &ir.ast.nodes {
        enum_symbols.allocate(&node.name, NameCase::Pascal, "Node");
    }
    let enum_names: Vec<String> = ir
        .ast
        .op_groups
        .iter()
        .map(|group| {
            enum_symbols.allocate(
                &format!("{} op", group.name),
                NameCase::Pascal,
                "OperatorGroup",
            )
        })
        .collect();

    for (group, enum_name) in ir.ast.op_groups.iter().zip(enum_names.iter()) {
        writeln!(out, "#[derive(Debug, Clone, Copy, PartialEq, Eq)]").unwrap();
        writeln!(out, "pub enum {enum_name} {{").unwrap();
        let mut variants = SymbolAllocator::new(Language::Rust);
        let mut op_names: BTreeMap<&str, String> = BTreeMap::new();
        for mapping in group.mappings.values() {
            op_names.entry(&mapping.op_name).or_insert_with(|| {
                variants.allocate(&mapping.op_name, NameCase::Pascal, "Operator")
            });
        }
        for op_name in op_names.values() {
            writeln!(out, "    {op_name},").unwrap();
        }
        writeln!(out, "}}").unwrap();
        writeln!(out).unwrap();

        // Generate from_token_text for resolving token text to enum variant.
        writeln!(out, "impl {enum_name} {{").unwrap();
        writeln!(
            out,
            "    pub fn from_token_text(text: &str) -> Option<Self> {{"
        )
        .unwrap();
        writeln!(out, "        match text {{").unwrap();
        for (spelling, mapping) in &group.mappings {
            writeln!(
                out,
                "            {} => Some({enum_name}::{}),",
                string_literal(Language::Rust, spelling),
                op_names[&mapping.op_name.as_str()]
            )
            .unwrap();
        }
        writeln!(out, "            _ => None,").unwrap();
        writeln!(out, "        }}").unwrap();
        writeln!(out, "    }}").unwrap();
        writeln!(out, "}}").unwrap();
        writeln!(out).unwrap();
    }

    // Generate a resolver function that maps (group, token_text) pairs to
    // resolved operator enum values, using the generated operator enums.
    if !ir.ast.op_groups.is_empty() {
        writeln!(
            out,
            "/// Resolve an operator token to its typed enum value."
        )
        .unwrap();
        writeln!(
            out,
            "/// Returns `None` if the group is unknown or the token text doesn't match."
        )
        .unwrap();
        writeln!(
            out,
            "pub fn resolve_op(group: &str, text: &str) -> Option<ResolvedOp> {{"
        )
        .unwrap();
        writeln!(out, "    match group {{").unwrap();
        for (group, enum_name) in ir.ast.op_groups.iter().zip(enum_names.iter()) {
            writeln!(
                out,
                "        {} => {enum_name}::from_token_text(text).map(ResolvedOp::{enum_name}),",
                string_literal(Language::Rust, &group.id),
            )
            .unwrap();
        }
        writeln!(out, "        _ => None,").unwrap();
        writeln!(out, "    }}").unwrap();
        writeln!(out, "}}").unwrap();
        writeln!(out).unwrap();

        writeln!(
            out,
            "/// A resolved operator from any declared operator group."
        )
        .unwrap();
        writeln!(out, "#[derive(Debug, Clone, Copy, PartialEq, Eq)]").unwrap();
        writeln!(out, "pub enum ResolvedOp {{").unwrap();
        for enum_name in &enum_names {
            writeln!(out, "    {enum_name}({enum_name}),").unwrap();
        }
        writeln!(out, "}}").unwrap();
        writeln!(out).unwrap();
    }

    // Build the effective AST node list: all explicit nodes plus implicit nodes for
    // any unlabeled rule that is referenced as an element type.
    let mut effective_nodes: Vec<AstNode> = ir.ast.nodes.clone();
    let mut seen_rules: BTreeSet<String> =
        ir.ast.nodes.iter().map(|n| n.source_rule.clone()).collect();
    let mut needed: Vec<String> = Vec::new();
    for node in &ir.ast.nodes {
        for field in &node.fields {
            if field.element.starts_with("rule:") && !seen_rules.contains(&field.element) {
                seen_rules.insert(field.element.clone());
                needed.push(field.element.clone());
            }
        }
    }
    for rule_id in needed {
        let rule_name = rule_id.split(':').nth(2).unwrap_or(&rule_id);
        effective_nodes.push(AstNode {
            id: format!("ast:{}:{}", ir.grammar.name, rule_name),
            name: format!("{}Node", to_pascal_case(rule_name)),
            source_rule: rule_id,
            fields: Vec::new(),
        });
    }

    // Determine which node types need a lifetime parameter (because they contain
    // CstNode<'a> or transitively reference a node that does).
    let mut needs_lifetime: BTreeSet<String> = BTreeSet::new();
    let mut changed = true;
    while changed {
        changed = false;
        for node in &effective_nodes {
            let name = node.name.clone();
            if needs_lifetime.contains(&name) {
                continue;
            }
            for field in &node.fields {
                if field.element == "sequence" || field.element == "alternative" {
                    needs_lifetime.insert(name.clone());
                    changed = true;
                    break;
                }
                if field.element.starts_with("rule:") {
                    let target = if let Some(n) =
                        ir.ast.nodes.iter().find(|n| n.source_rule == field.element)
                    {
                        n.name.clone()
                    } else {
                        let rule_name = field.element.split(':').nth(2).unwrap_or(&field.element);
                        format!("{}Node", to_pascal_case(rule_name))
                    };
                    if needs_lifetime.contains(&target) {
                        needs_lifetime.insert(name.clone());
                        changed = true;
                        break;
                    }
                }
            }
        }
    }

    // Generate AST node structs.
    for node in &effective_nodes {
        let struct_name = &node.name;
        writeln!(out, "#[derive(Debug, Clone)]").unwrap();
        if needs_lifetime.contains(struct_name) {
            writeln!(out, "pub struct {struct_name}<'a> {{").unwrap();
        } else {
            writeln!(out, "pub struct {struct_name} {{").unwrap();
        }
        for field in &node.fields {
            let field_type = ast_field_type(field, ir, &needs_lifetime);
            let field_name = &field.name;
            writeln!(out, "    pub {field_name}: {field_type},").unwrap();
        }
        writeln!(out, "}}").unwrap();
        writeln!(out).unwrap();
    }

    if out.is_empty() {
        return "// No AST annotations defined.\n".to_string();
    }

    // Generate the CST→AST conversion function.
    generate_ast_conversion_fn(
        ir,
        &mut out,
        &effective_nodes,
        &needs_lifetime,
        node_kind_map,
        field_sources,
    );

    format_rust_source(&out)
}

fn generate_ast_conversion_fn(
    ir: &IrDocument,
    out: &mut String,
    effective_nodes: &[AstNode],
    needs_lifetime: &BTreeSet<String>,
    node_kind_map: &BTreeMap<String, String>,
    field_sources: &BTreeMap<(String, String), String>,
) {
    // Determine if any node needs a lifetime — if so, the whole enum and
    // conversion functions are generic over 'a.
    let any_needs_lifetime = effective_nodes
        .iter()
        .any(|n| needs_lifetime.contains(&n.name));

    if any_needs_lifetime {
        writeln!(out, "/// Typed AST node enum.").unwrap();
        writeln!(out, "#[derive(Debug, Clone)]").unwrap();
        writeln!(out, "pub enum AstNode<'a> {{").unwrap();
        for node in effective_nodes {
            let struct_name = &node.name;
            if needs_lifetime.contains(struct_name) {
                writeln!(out, "    {struct_name}({struct_name}<'a>),").unwrap();
            } else {
                writeln!(out, "    {struct_name}({struct_name}),").unwrap();
            }
        }
        writeln!(out, "}}").unwrap();
        writeln!(out).unwrap();

        writeln!(out, "/// Convert a CST to its typed AST representation.").unwrap();
        writeln!(
            out,
            "pub fn cst_to_ast<'a>(cst: &Cst<'a>) -> Option<AstNode<'a>> {{"
        )
        .unwrap();
        writeln!(out, "    let root_id = cst.root();").unwrap();
        writeln!(out, "    let root_kind = cst.kind(root_id);").unwrap();
        writeln!(out, "    convert_node(cst, root_id, root_kind)").unwrap();
        writeln!(out, "}}").unwrap();
        writeln!(out).unwrap();

        writeln!(
            out,
            "fn convert_node<'a>(cst: &Cst<'a>, node_id: NodeId, kind: NodeKind) -> Option<AstNode<'a>> {{"
        )
        .unwrap();
    } else {
        writeln!(out, "/// Typed AST node enum.").unwrap();
        writeln!(out, "#[derive(Debug, Clone)]").unwrap();
        writeln!(out, "pub enum AstNode {{").unwrap();
        for node in effective_nodes {
            let struct_name = &node.name;
            writeln!(out, "    {struct_name}({struct_name}),").unwrap();
        }
        writeln!(out, "}}").unwrap();
        writeln!(out).unwrap();

        writeln!(out, "/// Convert a CST to its typed AST representation.").unwrap();
        writeln!(
            out,
            "pub fn cst_to_ast(cst: &Cst<'_>) -> Option<AstNode> {{"
        )
        .unwrap();
        writeln!(out, "    let root_id = cst.root();").unwrap();
        writeln!(out, "    let root_kind = cst.kind(root_id);").unwrap();
        writeln!(out, "    convert_node(cst, root_id, root_kind)").unwrap();
        writeln!(out, "}}").unwrap();
        writeln!(out).unwrap();

        writeln!(
            out,
            "fn convert_node(cst: &Cst<'_>, node_id: NodeId, kind: NodeKind) -> Option<AstNode> {{"
        )
        .unwrap();
    }
    writeln!(out, "    match kind {{").unwrap();
    for node in effective_nodes {
        let struct_name = &node.name;
        let rule_kind_name = node
            .source_rule
            .rsplit_once('.')
            .map(|(_, n)| n)
            .unwrap_or_else(|| {
                node.source_rule
                    .rsplit_once(':')
                    .map(|(_, n)| n)
                    .unwrap_or(&node.source_rule)
            });
        let node_kind_variant = node_kind_map
            .get(rule_kind_name)
            .cloned()
            .unwrap_or_else(|| {
                panic!(
                    "AST node {struct_name} references rule `{rule_kind_name}` with no NodeKind variant"
                )
            });
        writeln!(out, "        NodeKind::{node_kind_variant} => {{").unwrap();
        writeln!(out, "            let fields = cst.node_fields(node_id);").unwrap();

        for field in &node.fields {
            let field_name = &field.name;
            let source_field_name = field_sources
                .get(&(node.id.clone(), field.name.clone()))
                .map(String::as_str)
                .unwrap_or(field_name);
            let source_field_literal = string_literal(Language::Rust, source_field_name);
            let field_type = ast_field_type(field, ir, needs_lifetime);
            match field.kind.as_str() {
                "one" => {
                    writeln!(out, "            let {field_name}: {field_type} = fields").unwrap();
                    writeln!(
                        out,
                        "                .and_then(|f| f.get({source_field_literal}))"
                    )
                    .unwrap();
                    writeln!(out, "                .and_then(|ids| ids.first())").unwrap();
                    let element_snake = to_snake_case(&field.element);
                    writeln!(
                        out,
                        "                .and_then(|&id| convert_child_{}_{}(cst, NodeId(id)))",
                        to_snake_case(&field.name),
                        element_snake
                    )
                    .unwrap();
                    writeln!(
                        out,
                        "                .expect(\"missing AST field: {field_name}\");"
                    )
                    .unwrap();
                }
                "optional" => {
                    writeln!(out, "            let {field_name}: {field_type} = fields").unwrap();
                    writeln!(
                        out,
                        "                .and_then(|f| f.get({source_field_literal}))"
                    )
                    .unwrap();
                    writeln!(out, "                .and_then(|ids| ids.first())").unwrap();
                    let element_snake = to_snake_case(&field.element);
                    writeln!(
                        out,
                        "                .and_then(|&id| convert_child_{}_{}(cst, NodeId(id)));",
                        to_snake_case(&field.name),
                        element_snake
                    )
                    .unwrap();
                }
                "many" => {
                    writeln!(out, "            let {field_name}: {field_type} = fields").unwrap();
                    writeln!(
                        out,
                        "                .and_then(|f| f.get({source_field_literal}))"
                    )
                    .unwrap();
                    writeln!(out, "                .map(|ids| {{").unwrap();
                    writeln!(out, "                    ids.iter()").unwrap();
                    let element_snake = to_snake_case(&field.element);
                    writeln!(out, "                        .filter_map(|&id| convert_child_{}_{}(cst, NodeId(id)))", to_snake_case(&field.name), element_snake).unwrap();
                    writeln!(out, "                        .collect()").unwrap();
                    writeln!(out, "                }})").unwrap();
                    writeln!(out, "                .unwrap_or_default();").unwrap();
                }
                _ => {
                    writeln!(out, "            let {field_name}: {field_type} = fields").unwrap();
                    writeln!(
                        out,
                        "                .and_then(|f| f.get({source_field_literal}))"
                    )
                    .unwrap();
                    writeln!(out, "                .and_then(|ids| ids.first())").unwrap();
                    let element_snake = to_snake_case(&field.element);
                    writeln!(
                        out,
                        "                .and_then(|&id| convert_child_{}_{}(cst, NodeId(id)))",
                        to_snake_case(&field.name),
                        element_snake
                    )
                    .unwrap();
                    writeln!(
                        out,
                        "                .expect(\"missing AST field: {field_name}\");"
                    )
                    .unwrap();
                }
            }
        }

        writeln!(
            out,
            "            Some(AstNode::{struct_name}({struct_name} {{"
        )
        .unwrap();
        for field in &node.fields {
            let field_name = &field.name;
            writeln!(out, "                {field_name},").unwrap();
        }
        writeln!(out, "            }}))").unwrap();
        writeln!(out, "        }}").unwrap();
    }
    writeln!(out, "        _ => None,").unwrap();
    writeln!(out, "    }}").unwrap();
    writeln!(out, "}}").unwrap();
    writeln!(out).unwrap();

    // child converters — keyed by (field name, element) so same-named fields with
    // different element types each get their own converter.
    let mut seen = std::collections::BTreeSet::new();
    for node in &ir.ast.nodes {
        for field in &node.fields {
            let element_snake = to_snake_case(&field.element);
            let fn_name = format!(
                "convert_child_{}_{}",
                to_snake_case(&field.name),
                element_snake
            );
            if !seen.insert(fn_name.clone()) {
                continue;
            }
            let element = &field.element;
            let ret_type = ast_element_type(element, ir, needs_lifetime);
            writeln!(
                out,
                "fn {fn_name}<'a>(cst: &Cst<'a>, node_id: NodeId) -> Option<{ret_type}> {{",
            )
            .unwrap();

            if element.starts_with("rule:") {
                writeln!(
                    out,
                    "    convert_node(cst, node_id, cst.kind(node_id)).map(|n| match n {{"
                )
                .unwrap();
                if let Some(target_node) = ir.ast.nodes.iter().find(|n| n.source_rule == *element) {
                    let target_struct = &target_node.name;
                    writeln!(out, "        AstNode::{target_struct}(node) => node,").unwrap();
                    writeln!(out, "        _ => unreachable!(),").unwrap();
                } else {
                    writeln!(out, "        _ => unreachable!(),").unwrap();
                }
                writeln!(out, "    }})").unwrap();
            } else if element.starts_with("term:") {
                writeln!(
                    out,
                    "    match cst.node(node_id).data {{ CstNodeData::Leaf {{ token }} => Some(token.text.to_string()), _ => None }}"
                )
                .unwrap();
            } else {
                writeln!(out, "    None").unwrap();
            }

            writeln!(out, "}}").unwrap();
            writeln!(out).unwrap();
        }
    }
}

fn ast_field_type(field: &AstField, ir: &IrDocument, needs_lifetime: &BTreeSet<String>) -> String {
    if let Some(resolved) = &field.resolved_type {
        return render_resolved_field_type(resolved, ir, needs_lifetime);
    }

    let element_type = ast_element_type(&field.element, ir, needs_lifetime);
    match field.kind.as_str() {
        "one" => element_type,
        "optional" => format!("Option<{element_type}>"),
        "many" => format!("Vec<{element_type}>"),
        _ => element_type,
    }
}

fn render_resolved_field_type(
    field_type: &AstFieldType,
    ir: &IrDocument,
    needs_lifetime: &BTreeSet<String>,
) -> String {
    match field_type {
        AstFieldType::TokenText => "String".to_string(),
        AstFieldType::Node { node_id } => {
            let node = ir
                .ast
                .nodes
                .iter()
                .find(|node| node.id == *node_id)
                .expect("analyzed AST field references a missing node");
            if needs_lifetime.contains(&node.name) {
                format!("{}<'a>", node.name)
            } else {
                node.name.clone()
            }
        }
        AstFieldType::Optional { inner } => format!(
            "Option<{}>",
            render_resolved_field_type(inner, ir, needs_lifetime)
        ),
        AstFieldType::List { inner } => format!(
            "Vec<{}>",
            render_resolved_field_type(inner, ir, needs_lifetime)
        ),
    }
}

/// Map an element reference (rule ID, terminal ID, or expression kind) to a Rust type name.
fn ast_element_type(element: &str, ir: &IrDocument, needs_lifetime: &BTreeSet<String>) -> String {
    if element.starts_with("rule:") {
        if let Some(node) = ir.ast.nodes.iter().find(|n| n.source_rule == element) {
            if needs_lifetime.contains(&node.name) {
                return format!("{}<'a>", node.name);
            }
            return node.name.clone();
        }
        let rule_name = element.split(':').nth(2).unwrap_or(element);
        let name = format!("{}Node", to_pascal_case(rule_name));
        if needs_lifetime.contains(&name) {
            return format!("{}<'a>", name);
        }
        return name;
    }
    if element.starts_with("term:") {
        return "String".to_string();
    }
    match element {
        "sequence" | "alternative" => "CstNode<'a>".to_string(),
        _ => "CstNode<'a>".to_string(),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::canonical::ir::{AstField, AstNode, IrDocument, OpGroup, OpMapping};
    use std::collections::BTreeMap;

    fn op_mapping(op_name: &str) -> OpMapping {
        OpMapping {
            op_name: op_name.to_string(),
            binding_power: None,
            associativity: None,
        }
    }

    fn op_group(name: &str, entries: &[(&str, &str)]) -> OpGroup {
        let mut mappings = BTreeMap::new();
        for (spelling, op_name) in entries {
            mappings.insert(spelling.to_string(), op_mapping(op_name));
        }
        OpGroup {
            id: format!("op-group:Test.{name}.1"),
            name: name.to_string(),
            mappings,
            binding_power: 0,
            associativity: "left".to_string(),
            fixity: name.to_string(),
        }
    }

    fn make_ir_with_ast_nodes(nodes: Vec<AstNode>) -> IrDocument {
        let mut ir = IrDocument::new("Test");
        ir.ast.nodes = nodes;
        ir
    }

    fn make_node(name: &str, source_rule: &str, fields: Vec<AstField>) -> AstNode {
        AstNode {
            id: format!("ast:Test.{name}"),
            name: name.to_string(),
            source_rule: source_rule.to_string(),
            fields,
        }
    }

    /// Build a `node_kind_map` covering every rule referenced by the given AST nodes,
    /// including implicit nodes synthesized for unlabeled rules referenced as field
    /// element types. Each rule name maps to its PascalCase `NodeKind` variant,
    /// matching what `build_node_kind_map` would produce for a real IR with those rules.
    fn node_kind_map_for(nodes: &[AstNode]) -> BTreeMap<String, String> {
        fn rule_name_of(source_rule: &str) -> &str {
            source_rule
                .rsplit_once('.')
                .map(|(_, n)| n)
                .unwrap_or_else(|| {
                    source_rule
                        .rsplit_once(':')
                        .map(|(_, n)| n)
                        .unwrap_or(source_rule)
                })
        }
        let mut map = BTreeMap::new();
        for node in nodes {
            let rule_name = rule_name_of(&node.source_rule);
            map.insert(rule_name.to_string(), to_pascal_case(rule_name));
            for field in &node.fields {
                if field.element.starts_with("rule:") {
                    let rule_name = rule_name_of(&field.element);
                    map.insert(rule_name.to_string(), to_pascal_case(rule_name));
                }
            }
        }
        map
    }

    fn make_field(name: &str, kind: &str, element: &str) -> AstField {
        AstField {
            name: name.to_string(),
            kind: kind.to_string(),
            element: element.to_string(),
            resolved_type: None,
            span: None,
            from: Vec::new(),
        }
    }

    #[test]
    fn ast_element_type_returns_node_name_for_known_rule() {
        let node = make_node("Expr", "rule:Test.expr", vec![]);
        let ir = make_ir_with_ast_nodes(vec![node]);
        let needs_lifetime = BTreeSet::new();
        let result = ast_element_type("rule:Test.expr", &ir, &needs_lifetime);
        assert_eq!(result, "Expr");
    }

    #[test]
    fn ast_element_type_returns_pascal_node_for_unknown_rule() {
        let ir = IrDocument::new("Test");
        let needs_lifetime = BTreeSet::new();
        let result = ast_element_type("rule:Test.expr", &ir, &needs_lifetime);
        // The to_pascal_case function converts the entire string, so the result
        // includes the "rule:Test." prefix converted to PascalCase.
        assert!(result.ends_with("ExprNode"));
    }

    #[test]
    fn ast_element_type_returns_string_for_terminal() {
        let ir = IrDocument::new("Test");
        let needs_lifetime = BTreeSet::new();
        let result = ast_element_type("term:Test.NUMBER", &ir, &needs_lifetime);
        assert_eq!(result, "String");
    }

    #[test]
    fn ast_element_type_returns_cst_node_for_sequence() {
        let ir = IrDocument::new("Test");
        let needs_lifetime = BTreeSet::new();
        let result = ast_element_type("sequence", &ir, &needs_lifetime);
        assert_eq!(result, "CstNode<'a>");
    }

    #[test]
    fn ast_element_type_returns_cst_node_for_alternative() {
        let ir = IrDocument::new("Test");
        let needs_lifetime = BTreeSet::new();
        let result = ast_element_type("alternative", &ir, &needs_lifetime);
        assert_eq!(result, "CstNode<'a>");
    }

    #[test]
    fn ast_element_type_returns_cst_node_for_unknown() {
        let ir = IrDocument::new("Test");
        let needs_lifetime = BTreeSet::new();
        let result = ast_element_type("unknown", &ir, &needs_lifetime);
        assert_eq!(result, "CstNode<'a>");
    }

    #[test]
    fn ast_field_type_returns_element_type_for_one() {
        let field = make_field("x", "one", "term:Test.NUMBER");
        let ir = IrDocument::new("Test");
        let needs_lifetime = BTreeSet::new();
        let result = ast_field_type(&field, &ir, &needs_lifetime);
        assert_eq!(result, "String");
    }

    #[test]
    fn ast_field_type_returns_option_for_optional() {
        let field = make_field("x", "optional", "term:Test.NUMBER");
        let ir = IrDocument::new("Test");
        let needs_lifetime = BTreeSet::new();
        let result = ast_field_type(&field, &ir, &needs_lifetime);
        assert_eq!(result, "Option<String>");
    }

    #[test]
    fn ast_field_type_returns_vec_for_many() {
        let field = make_field("x", "many", "term:Test.NUMBER");
        let ir = IrDocument::new("Test");
        let needs_lifetime = BTreeSet::new();
        let result = ast_field_type(&field, &ir, &needs_lifetime);
        assert_eq!(result, "Vec<String>");
    }

    #[test]
    fn ast_field_type_returns_element_type_for_unknown_kind() {
        let field = make_field("x", "unknown", "term:Test.NUMBER");
        let ir = IrDocument::new("Test");
        let needs_lifetime = BTreeSet::new();
        let result = ast_field_type(&field, &ir, &needs_lifetime);
        assert_eq!(result, "String");
    }

    #[test]
    fn generate_ast_section_returns_placeholder_when_empty() {
        let ir = IrDocument::new("Test");
        let section = generate_ast_section(&ir, &BTreeMap::new());
        assert!(section.contains("No AST annotations defined"));
    }

    #[test]
    fn generate_ast_section_includes_op_group_enum() {
        let mut ir = IrDocument::new("Test");
        ir.ast
            .op_groups
            .push(op_group("infix", &[("+", "Add"), ("-", "Sub")]));

        let section = generate_ast_section(&ir, &BTreeMap::new());
        assert!(section.contains("pub enum InfixOp"));
        assert!(section.contains("Add"));
        assert!(section.contains("Sub"));
        assert!(section.contains("from_token_text"));
    }

    #[test]
    fn generate_ast_section_includes_resolve_op_function() {
        let mut ir = IrDocument::new("Test");
        ir.ast.op_groups.push(op_group("infix", &[("+", "Add")]));

        let section = generate_ast_section(&ir, &BTreeMap::new());
        assert!(section.contains("pub fn resolve_op"));
        assert!(section.contains("pub enum ResolvedOp"));
        assert!(section.contains("InfixOp"));
    }

    #[test]
    fn generate_ast_section_includes_node_struct() {
        let node = make_node(
            "Expr",
            "rule:Test.expr",
            vec![make_field("value", "one", "term:Test.NUMBER")],
        );
        let nkm = node_kind_map_for(std::slice::from_ref(&node));
        let ir = make_ir_with_ast_nodes(vec![node]);
        let section = generate_ast_section(&ir, &nkm);

        assert!(section.contains("pub struct Expr"));
        assert!(section.contains("pub value: String"));
    }

    #[test]
    fn generate_ast_section_includes_cst_to_ast_conversion() {
        let node = make_node(
            "Expr",
            "rule:Test.expr",
            vec![make_field("value", "one", "term:Test.NUMBER")],
        );
        let nkm = node_kind_map_for(std::slice::from_ref(&node));
        let ir = make_ir_with_ast_nodes(vec![node]);
        let section = generate_ast_section(&ir, &nkm);

        assert!(section.contains("pub enum AstNode"));
        assert!(section.contains("pub fn cst_to_ast"));
        assert!(section.contains("fn convert_node"));
    }

    #[test]
    fn generate_ast_section_handles_one_field_kind() {
        let node = make_node(
            "Expr",
            "rule:Test.expr",
            vec![make_field("value", "one", "term:Test.NUMBER")],
        );
        let nkm = node_kind_map_for(std::slice::from_ref(&node));
        let ir = make_ir_with_ast_nodes(vec![node]);
        let section = generate_ast_section(&ir, &nkm);

        assert!(section.contains("expect(\"missing AST field: value\")"));
    }

    #[test]
    fn generate_ast_section_handles_optional_field_kind() {
        let node = make_node(
            "Expr",
            "rule:Test.expr",
            vec![make_field("value", "optional", "term:Test.NUMBER")],
        );
        let nkm = node_kind_map_for(std::slice::from_ref(&node));
        let ir = make_ir_with_ast_nodes(vec![node]);
        let section = generate_ast_section(&ir, &nkm);

        assert!(section.contains("Option<String>"));
    }

    #[test]
    fn generate_ast_section_handles_many_field_kind() {
        let node = make_node(
            "Expr",
            "rule:Test.expr",
            vec![make_field("items", "many", "term:Test.NUMBER")],
        );
        let nkm = node_kind_map_for(std::slice::from_ref(&node));
        let ir = make_ir_with_ast_nodes(vec![node]);
        let section = generate_ast_section(&ir, &nkm);

        assert!(section.contains("Vec<String>"));
        assert!(section.contains("filter_map"));
    }

    #[test]
    fn generate_ast_section_handles_unknown_field_kind() {
        let node = make_node(
            "Expr",
            "rule:Test.expr",
            vec![make_field("value", "unknown_kind", "term:Test.NUMBER")],
        );
        let nkm = node_kind_map_for(std::slice::from_ref(&node));
        let ir = make_ir_with_ast_nodes(vec![node]);
        let section = generate_ast_section(&ir, &nkm);

        assert!(section.contains("pub struct Expr"));
    }

    #[test]
    fn generate_ast_section_generates_convert_child_for_rule_element() {
        let node = make_node(
            "Expr",
            "rule:Test.expr",
            vec![make_field("child", "one", "rule:Test.term")],
        );
        let nkm = node_kind_map_for(std::slice::from_ref(&node));
        let ir = make_ir_with_ast_nodes(vec![node]);
        let section = generate_ast_section(&ir, &nkm);

        assert!(section.contains("fn convert_child_child_rule_test_term"));
    }

    #[test]
    fn generate_ast_section_generates_convert_child_for_terminal_element() {
        let node = make_node(
            "Expr",
            "rule:Test.expr",
            vec![make_field("value", "one", "term:Test.NUMBER")],
        );
        let nkm = node_kind_map_for(std::slice::from_ref(&node));
        let ir = make_ir_with_ast_nodes(vec![node]);
        let section = generate_ast_section(&ir, &nkm);

        assert!(section.contains("fn convert_child_value_term_test_n_u_m_b_e_r"));
        assert!(section.contains("CstNodeData::Leaf { token } => Some(token.text.to_string())"));
    }

    #[test]
    fn generate_ast_section_handles_multiple_op_groups() {
        let mut ir = IrDocument::new("Test");
        ir.ast.op_groups.push(op_group("infix", &[("+", "Add")]));
        ir.ast.op_groups.push(op_group("prefix", &[("!", "Not")]));

        let section = generate_ast_section(&ir, &BTreeMap::new());
        assert!(section.contains("InfixOp"));
        assert!(section.contains("PrefixOp"));
        assert!(section.contains("\"op-group:Test.infix.1\" =>"));
        assert!(section.contains("\"op-group:Test.prefix.1\" =>"));
    }

    #[test]
    fn repeated_fixity_groups_resolve_by_unique_ids() {
        let mut ir = IrDocument::new("Test");
        let first = op_group("infix", &[("+", "Add")]);
        let mut second = op_group("infix", &[("*", "Mul")]);
        second.id = "op-group:Test.infix.2".to_string();
        ir.ast.op_groups.extend([first, second]);

        let section = generate_ast_section(&ir, &BTreeMap::new());
        assert!(section.contains("\"op-group:Test.infix.1\""));
        assert!(section.contains("\"op-group:Test.infix.2\""));
        assert!(section.contains("ResolvedOp::InfixOp"));
        assert!(section.contains("ResolvedOp::InfixOp2"));
        assert!(!section.contains("        \"infix\" =>"));
    }
}
