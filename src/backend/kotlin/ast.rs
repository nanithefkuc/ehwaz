use crate::backend::kotlin::token::to_pascal_case;
use crate::backend::symbols::{Language, NameCase, SymbolAllocator, string_literal};
use crate::canonical::ir::{AstField, AstFieldType, IrDocument};
use std::collections::BTreeMap;

/// Region markers for the Kotlin AST section.
pub const AST_REGION_START: &str = "// <ehwaz:region ast:start>";
pub const AST_REGION_END: &str = "// <ehwaz:region ast:end>";

/// Generate Kotlin AST type definitions from `ast.nodes` and operator enums from `ast.op_groups`.
///
/// `node_kind_map` maps rule names to their `NodeKind` variant names so the
/// CST→AST converter can `when (kind)` on `NodeKind` variants instead of strings.
pub fn generate_ast_section(ir: &IrDocument, node_kind_map: &BTreeMap<String, String>) -> String {
    let mut allocated_ir = ir.clone();
    let mut type_symbols = SymbolAllocator::new(Language::Kotlin);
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

    let mut field_sources = BTreeMap::new();
    for node in &mut allocated_ir.ast.nodes {
        let mut fields = SymbolAllocator::new(Language::Kotlin);
        for field in &mut node.fields {
            let source = field.name.clone();
            field.name = fields.allocate(&source, NameCase::Camel, "field");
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
    let mut enum_symbols = SymbolAllocator::new(Language::Kotlin);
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
        out.push_str(&format!("enum class {enum_name} {{\n"));
        let mut variants = SymbolAllocator::new(Language::Kotlin);
        let mut op_names: BTreeMap<&str, String> = BTreeMap::new();
        for mapping in group.mappings.values() {
            op_names.entry(&mapping.op_name).or_insert_with(|| {
                variants.allocate(&mapping.op_name, NameCase::Pascal, "Operator")
            });
        }
        for op_name in op_names.values() {
            out.push_str(&format!("    {op_name},\n"));
        }
        // In Kotlin, a semicolon is required between enum entries and
        // companion object / other members.
        out.push_str("    ;\n");

        out.push_str(&format!(
            "    companion object {{\n\
             \x20       fun fromTokenText(text: String): {enum_name}? = when (text) {{\n"
        ));
        for (spelling, mapping) in &group.mappings {
            out.push_str(&format!(
                "            {} -> {enum_name}.{}\n",
                string_literal(Language::Kotlin, spelling),
                op_names[&mapping.op_name.as_str()]
            ));
        }
        out.push_str("            else -> null\n");
        out.push_str("        }\n");
        out.push_str("    }\n");
        out.push_str("}\n\n");
    }

    // Generate resolve_op and ResolvedOp if any op groups.
    if !ir.ast.op_groups.is_empty() {
        out.push_str(
            "fun resolveOp(group: String, text: String): ResolvedOp? {\n\
             \x20   return when (group) {\n",
        );
        for (group, enum_name) in ir.ast.op_groups.iter().zip(enum_names.iter()) {
            // Use a distinct variant name to avoid Kotlin name shadowing
            // between the enum class and the ResolvedOp nested data class.
            let variant_name = format!("Resolved{enum_name}");
            out.push_str(&format!(
                "        {group_name} -> {enum_name}.fromTokenText(text)?.let {{ ResolvedOp.{variant_name}(it) }}\n",
                group_name = string_literal(Language::Kotlin, &group.id),
                enum_name = enum_name,
                variant_name = variant_name
            ));
        }
        out.push_str("        else -> null\n    }\n}\n\n");

        out.push_str("sealed class ResolvedOp {\n");
        for enum_name in &enum_names {
            let variant_name = format!("Resolved{enum_name}");
            out.push_str(&format!(
                "    data class {variant_name}(val value: {enum_name}) : ResolvedOp()\n"
            ));
        }
        out.push_str("}\n\n");
    }

    // Generate AST data classes.
    for node in &ir.ast.nodes {
        let class_name = &node.name;
        out.push_str(&format!("data class {class_name}(\n"));

        for (i, field) in node.fields.iter().enumerate() {
            let field_type = ast_field_type(field, ir);
            let comma = if i + 1 < node.fields.len() { "," } else { "" };
            out.push_str(&format!(
                "    val {}: {}{}\n",
                field.name, field_type, comma
            ));
        }

        out.push_str(")\n\n");
    }

    if out.is_empty() {
        return "// No AST annotations defined.\n".to_string();
    }

    // Generate cstToAst conversion.
    generate_cst_to_ast(ir, &mut out, node_kind_map, field_sources);

    out
}

fn generate_cst_to_ast(
    ir: &IrDocument,
    out: &mut String,
    node_kind_map: &BTreeMap<String, String>,
    field_sources: &BTreeMap<(String, String), String>,
) {
    out.push_str("sealed class AstNode {\n");
    for node in &ir.ast.nodes {
        let struct_name = &node.name;
        let wrapper_name = format!("{struct_name}Wrapper");
        out.push_str(&format!(
            "    data class {wrapper_name}(val node: {struct_name}) : AstNode()\n"
        ));
    }
    out.push_str("}\n\n");

    out.push_str(
        "fun cstToAst(cst: Cst, input: String): AstNode? {\n\
         \x20   val rootId = cst.root\n\
         \x20   val rootKind = cst.kind(rootId)\n\
         \x20   return convertNode(cst, rootId, rootKind, input)\n\
         }\n\n",
    );

    out.push_str(
        "private fun convertNode(cst: Cst, nodeId: NodeId, kind: NodeKind, input: String): AstNode? {\n\
         \x20   return when (kind) {\n",
    );
    for node in &ir.ast.nodes {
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
        out.push_str(&format!("        NodeKind.{node_kind_variant} -> {{\n"));
        out.push_str("            val fields = cst.nodeFields(nodeId)\n");

        for field in &node.fields {
            let field_name = &field.name;
            let source_field_name = field_sources
                .get(&(node.id.clone(), field.name.clone()))
                .map(String::as_str)
                .unwrap_or(field_name);
            let source_field_literal = string_literal(Language::Kotlin, source_field_name);
            let field_type = ast_field_type(field, ir);
            match field.kind.as_str() {
                "one" => {
                    out.push_str(&format!(
                        "            val {field_name}: {field_type} = fields?.get({source_field_literal})?.firstOrNull()?.let {{ convertChild{cap_field}{element_pascal}(cst, NodeId(it), input) }} ?: {default}\n",
                        field_name = field_name,
                        source_field_literal = source_field_literal,
                        cap_field = to_pascal_case(field_name),
                        element_pascal = to_pascal_case(&field.element),
                        default = if field_type.ends_with('?') { "null" } else { "error(\"missing\")" }
                    ));
                }
                "optional" => {
                    out.push_str(&format!(
                        "            val {field_name}: {field_type} = fields?.get({source_field_literal})?.firstOrNull()?.let {{ convertChild{cap_field}{element_pascal}(cst, NodeId(it), input) }}\n",
                        field_name = field_name,
                        source_field_literal = source_field_literal,
                        cap_field = to_pascal_case(field_name),
                        element_pascal = to_pascal_case(&field.element)
                    ));
                }
                "many" => {
                    out.push_str(&format!(
                        "            val {field_name}: {field_type} = fields?.get({source_field_literal})?.mapNotNull {{ convertChild{cap_field}{element_pascal}(cst, NodeId(it), input) }} ?: emptyList()\n",
                        field_name = field_name,
                        source_field_literal = source_field_literal,
                        cap_field = to_pascal_case(field_name),
                        element_pascal = to_pascal_case(&field.element)
                    ));
                }
                _ => {
                    out.push_str(&format!(
                        "            val {field_name}: {field_type} = fields?.get({source_field_literal})?.firstOrNull()?.let {{ convertChild{cap_field}{element_pascal}(cst, NodeId(it), input) }} ?: {default}\n",
                        field_name = field_name,
                        source_field_literal = source_field_literal,
                        cap_field = to_pascal_case(field_name),
                        element_pascal = to_pascal_case(&field.element),
                        default = if field_type.ends_with('?') { "null" } else { "error(\"missing\")" }
                    ));
                }
            }
        }

        out.push_str(&format!(
            "            AstNode.{wrapper_name}({struct_name}(\n",
            wrapper_name = format!("{struct_name}Wrapper"),
            struct_name = struct_name
        ));
        for field in &node.fields {
            out.push_str(&format!(
                "                {field_name} = {field_name},\n",
                field_name = field.name
            ));
        }
        out.push_str("            ))\n");
        out.push_str("        }\n");
    }
    out.push_str("        else -> null\n    }\n}\n\n");

    // child converters — keyed by (field name, element) so same-named fields with
    // different element types each get their own converter.
    let mut seen = std::collections::BTreeSet::new();
    for node in &ir.ast.nodes {
        for field in &node.fields {
            let element_pascal = to_pascal_case(&field.element);
            let fn_name = format!(
                "convertChild{}{}",
                to_pascal_case(&field.name),
                element_pascal
            );
            if !seen.insert(fn_name.clone()) {
                continue;
            }
            let element = &field.element;
            let ret = ast_element_type(element, ir);
            out.push_str(&format!(
                "private fun {fn_name}(cst: Cst, nodeId: NodeId, input: String): {ret}? {{\n",
                fn_name = fn_name,
                ret = ret
            ));
            if element.starts_with("rule:") {
                out.push_str(
                    "    val n = convertNode(cst, nodeId, cst.kind(nodeId), input) ?: return null\n    return when (n) {\n",
                );
                if let Some(target) = ir.ast.nodes.iter().find(|n| n.source_rule == *element) {
                    let target_wrapper = format!("{}Wrapper", target.name);
                    out.push_str(&format!(
                        "        is AstNode.{} -> n.node\n",
                        target_wrapper
                    ));
                    out.push_str("        else -> null\n    }\n");
                } else {
                    out.push_str("        else -> null\n    }\n");
                }
            } else if element.starts_with("term:") {
                out.push_str("    return when (val d = cst.node(nodeId).data) { is CstNodeData.Leaf -> d.token.text(input) else -> null }\n");
            } else {
                out.push_str("    return null\n");
            }
            out.push_str("}\n\n");
        }
    }
}

/// Map an AstField to its Kotlin type.
fn ast_field_type(field: &AstField, ir: &IrDocument) -> String {
    if let Some(resolved) = &field.resolved_type {
        return render_resolved_field_type(resolved, ir);
    }

    let element_type = ast_element_type(&field.element, ir);
    match field.kind.as_str() {
        "one" => element_type,
        "optional" => format!("{element_type}?"),
        "many" => format!("List<{element_type}>"),
        _ => element_type,
    }
}

fn render_resolved_field_type(field_type: &AstFieldType, ir: &IrDocument) -> String {
    match field_type {
        AstFieldType::TokenText => "String".to_string(),
        AstFieldType::Node { node_id } => ir
            .ast
            .nodes
            .iter()
            .find(|node| node.id == *node_id)
            .map(|node| node.name.clone())
            .expect("analyzed AST field references a missing node"),
        AstFieldType::Optional { inner } => {
            format!("{}?", render_resolved_field_type(inner, ir))
        }
        AstFieldType::List { inner } => {
            format!("List<{}>", render_resolved_field_type(inner, ir))
        }
    }
}

/// Map an element reference to a Kotlin type name.
fn ast_element_type(element: &str, ir: &IrDocument) -> String {
    if element.starts_with("rule:") {
        let rule_id = element;
        if let Some(node) = ir.ast.nodes.iter().find(|n| n.source_rule == rule_id) {
            return node.name.clone();
        }
        let rule_name = rule_id.split(':').nth(2).unwrap_or(rule_id);
        return format!("{}Node", to_pascal_case(rule_name));
    }

    if element.starts_with("term:") {
        return "String".to_string();
    }

    match element {
        "sequence" | "alternative" => "CstNode".to_string(),
        _ => "CstNode".to_string(),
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

    /// Build a `node_kind_map` covering every rule referenced by the given AST nodes,
    /// including rules referenced as field element types. Each key is the bare rule
    /// name (e.g. `expr` from `rule:Test.expr`), matching what `generate_cst_to_ast`
    /// looks up and what `build_node_kind_map` produces for a real IR.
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

    #[test]
    fn ast_element_type_returns_node_name_for_known_rule() {
        let node = make_node("Expr", "rule:Test.expr", vec![]);
        let ir = make_ir_with_ast_nodes(vec![node]);
        let result = ast_element_type("rule:Test.expr", &ir);
        assert_eq!(result, "Expr");
    }

    #[test]
    fn ast_element_type_returns_pascal_node_for_unknown_rule() {
        let ir = IrDocument::new("Test");
        let result = ast_element_type("rule:Test.expr", &ir);
        // The to_pascal_case function converts the entire string, so the result
        // includes the "rule:Test." prefix converted to PascalCase.
        assert!(result.ends_with("ExprNode"));
    }

    #[test]
    fn ast_element_type_returns_string_for_terminal() {
        let ir = IrDocument::new("Test");
        let result = ast_element_type("term:Test.NUMBER", &ir);
        assert_eq!(result, "String");
    }

    #[test]
    fn ast_element_type_returns_cst_node_for_sequence() {
        let ir = IrDocument::new("Test");
        let result = ast_element_type("sequence", &ir);
        assert_eq!(result, "CstNode");
    }

    #[test]
    fn ast_element_type_returns_cst_node_for_alternative() {
        let ir = IrDocument::new("Test");
        let result = ast_element_type("alternative", &ir);
        assert_eq!(result, "CstNode");
    }

    #[test]
    fn ast_element_type_returns_cst_node_for_unknown() {
        let ir = IrDocument::new("Test");
        let result = ast_element_type("unknown", &ir);
        assert_eq!(result, "CstNode");
    }

    #[test]
    fn ast_field_type_returns_element_type_for_one() {
        let field = make_field("x", "one", "term:Test.NUMBER");
        let ir = IrDocument::new("Test");
        let result = ast_field_type(&field, &ir);
        assert_eq!(result, "String");
    }

    #[test]
    fn ast_field_type_returns_nullable_for_optional() {
        let field = make_field("x", "optional", "term:Test.NUMBER");
        let ir = IrDocument::new("Test");
        let result = ast_field_type(&field, &ir);
        assert_eq!(result, "String?");
    }

    #[test]
    fn ast_field_type_returns_list_for_many() {
        let field = make_field("x", "many", "term:Test.NUMBER");
        let ir = IrDocument::new("Test");
        let result = ast_field_type(&field, &ir);
        assert_eq!(result, "List<String>");
    }

    #[test]
    fn ast_field_type_returns_element_type_for_unknown_kind() {
        let field = make_field("x", "unknown", "term:Test.NUMBER");
        let ir = IrDocument::new("Test");
        let result = ast_field_type(&field, &ir);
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
        assert!(section.contains("enum class InfixOp"));
        assert!(section.contains("Add"));
        assert!(section.contains("Sub"));
        assert!(section.contains("fromTokenText"));
    }

    #[test]
    fn generate_ast_section_includes_resolve_op_function() {
        let mut ir = IrDocument::new("Test");
        ir.ast.op_groups.push(op_group("infix", &[("+", "Add")]));

        let section = generate_ast_section(&ir, &BTreeMap::new());
        assert!(section.contains("fun resolveOp"));
        assert!(section.contains("sealed class ResolvedOp"));
        assert!(section.contains("InfixOp"));
    }

    #[test]
    fn generate_ast_section_includes_node_data_class() {
        let node = make_node(
            "Expr",
            "rule:Test.expr",
            vec![make_field("value", "one", "term:Test.NUMBER")],
        );
        let nkm = node_kind_map_for(&[node.clone()]);
        let ir = make_ir_with_ast_nodes(vec![node]);
        let section = generate_ast_section(&ir, &nkm);

        assert!(section.contains("data class Expr"));
        assert!(section.contains("val value: String"));
    }

    #[test]
    fn generate_ast_section_includes_cst_to_ast_conversion() {
        let node = make_node(
            "Expr",
            "rule:Test.expr",
            vec![make_field("value", "one", "term:Test.NUMBER")],
        );
        let nkm = node_kind_map_for(&[node.clone()]);
        let ir = make_ir_with_ast_nodes(vec![node]);
        let section = generate_ast_section(&ir, &nkm);

        assert!(section.contains("sealed class AstNode"));
        assert!(section.contains("data class ExprWrapper"));
        assert!(section.contains("fun cstToAst"));
        assert!(section.contains("private fun convertNode"));
    }

    #[test]
    fn generate_ast_section_handles_one_field_kind() {
        let node = make_node(
            "Expr",
            "rule:Test.expr",
            vec![make_field("value", "one", "term:Test.NUMBER")],
        );
        let nkm = node_kind_map_for(&[node.clone()]);
        let ir = make_ir_with_ast_nodes(vec![node]);
        let section = generate_ast_section(&ir, &nkm);

        assert!(section.contains("firstOrNull"));
    }

    #[test]
    fn generate_ast_section_handles_optional_field_kind() {
        let node = make_node(
            "Expr",
            "rule:Test.expr",
            vec![make_field("value", "optional", "term:Test.NUMBER")],
        );
        let nkm = node_kind_map_for(&[node.clone()]);
        let ir = make_ir_with_ast_nodes(vec![node]);
        let section = generate_ast_section(&ir, &nkm);

        assert!(section.contains("String?"));
    }

    #[test]
    fn generate_ast_section_handles_many_field_kind() {
        let node = make_node(
            "Expr",
            "rule:Test.expr",
            vec![make_field("items", "many", "term:Test.NUMBER")],
        );
        let nkm = node_kind_map_for(&[node.clone()]);
        let ir = make_ir_with_ast_nodes(vec![node]);
        let section = generate_ast_section(&ir, &nkm);

        assert!(section.contains("List<String>"));
        assert!(section.contains("mapNotNull"));
    }

    #[test]
    fn generate_ast_section_handles_unknown_field_kind() {
        let node = make_node(
            "Expr",
            "rule:Test.expr",
            vec![make_field("value", "unknown_kind", "term:Test.NUMBER")],
        );
        let nkm = node_kind_map_for(&[node.clone()]);
        let ir = make_ir_with_ast_nodes(vec![node]);
        let section = generate_ast_section(&ir, &nkm);

        assert!(section.contains("data class Expr"));
    }

    #[test]
    fn generate_ast_section_generates_convert_child_for_rule_element() {
        let node = make_node(
            "Expr",
            "rule:Test.expr",
            vec![make_field("child", "one", "rule:Test.term")],
        );
        let nkm = node_kind_map_for(&[node.clone()]);
        let ir = make_ir_with_ast_nodes(vec![node]);
        let section = generate_ast_section(&ir, &nkm);

        assert!(section.contains("private fun convertChildChildRuleTestTerm"));
    }

    #[test]
    fn generate_ast_section_generates_convert_child_for_terminal_element() {
        let node = make_node(
            "Expr",
            "rule:Test.expr",
            vec![make_field("value", "one", "term:Test.NUMBER")],
        );
        let nkm = node_kind_map_for(&[node.clone()]);
        let ir = make_ir_with_ast_nodes(vec![node]);
        let section = generate_ast_section(&ir, &nkm);

        assert!(section.contains("private fun convertChildValueTermTestNumber"));
        assert!(section.contains("d.token.text(input)"));
    }

    #[test]
    fn generate_ast_section_handles_multiple_op_groups() {
        let mut ir = IrDocument::new("Test");
        ir.ast.op_groups.push(op_group("infix", &[("+", "Add")]));
        ir.ast.op_groups.push(op_group("prefix", &[("!", "Not")]));

        let section = generate_ast_section(&ir, &BTreeMap::new());
        assert!(section.contains("InfixOp"));
        assert!(section.contains("PrefixOp"));
        assert!(section.contains("\"op-group:Test.infix.1\" ->"));
        assert!(section.contains("\"op-group:Test.prefix.1\" ->"));
    }

    #[test]
    fn repeated_fixity_groups_resolve_by_unique_ids() {
        let mut ir = IrDocument::new("Test");
        let first = op_group("infix", &[("+", "Add")]);
        let mut second = op_group("infix", &[("*", "Mul")]);
        second.id = "op-group:Test.infix.2".to_string();
        ir.ast.op_groups.extend([first, second]);

        let section = generate_ast_section(&ir, &BTreeMap::new());
        assert!(section.contains("\"op-group:Test.infix.1\" -> InfixOp."));
        assert!(section.contains("\"op-group:Test.infix.2\" -> InfixOp2."));
        assert!(!section.contains("        \"infix\" ->"));
    }
}
