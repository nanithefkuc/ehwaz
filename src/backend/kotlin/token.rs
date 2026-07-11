use crate::backend::symbols::{Language, NameCase, SymbolAllocator, string_literal};
use crate::canonical::ir::{IrDocument, TerminalDef};
use std::collections::{BTreeMap, BTreeSet};

/// Region markers for Kotlin output (Kotlin-compatible line comments).
pub const TOKENS_REGION_START: &str = "// <ehwaz:region tokens:start>";
pub const TOKENS_REGION_END: &str = "// <ehwaz:region tokens:end>";

/// Region markers for the Kotlin `NodeKind` enum.
pub const NODE_KIND_REGION_START: &str = "// <ehwaz:region node_kind:start>";
pub const NODE_KIND_REGION_END: &str = "// <ehwaz:region node_kind:end>";

/// Generate the Kotlin token section: `TokenKind` enum, `Span`, and `Token`.
pub fn generate_tokens_section(ir: &IrDocument, terminal_map: &BTreeMap<String, String>) -> String {
    let mut token_kinds = String::new();

    for terminal in &ir.lexicon.terminals {
        if let Some(kind) = terminal_map.get(&terminal.id) {
            token_kinds.push_str(&format!(
                "    {kind}({}),\n",
                string_literal(Language::Kotlin, &terminal.id)
            ));
        }
    }

    format!(
        "enum class TokenKind(val label: String) {{\n\
         {token_kinds}    Eof(\"<eof>\");\n\n\
            fun asStr(): String = label\n\
         }}\n\n\
         data class Span(val start: UInt, val end: UInt)\n\n\
         data class Token(\n\
             val kind: TokenKind,\n\
             val start: UInt,\n\
             val end: UInt,\n\
         ) {{\n\
             fun text(input: String): String = input.substring(start.toInt(), end.toInt())\n\
         }}"
    )
}

/// Build a mapping from terminal IR IDs to their Kotlin enum variant names.
pub fn build_terminal_map(ir: &IrDocument) -> BTreeMap<String, String> {
    let mut map = BTreeMap::new();
    let mut symbols = SymbolAllocator::new(Language::Kotlin);
    symbols.allocate("Eof", NameCase::Pascal, "Eof");

    for terminal in &ir.lexicon.terminals {
        let source = terminal
            .name
            .as_deref()
            .unwrap_or_else(|| terminal.id.split('.').next_back().unwrap_or("anonymous"));
        let name = symbols.allocate(source, NameCase::Pascal, "Token");
        map.insert(terminal.id.clone(), name);
    }

    map
}

/// Build a mapping for `NodeKind` variants from syntax rules and leaf terminals.
///
/// Syntax rules produce PascalCase variants named after the rule name. Leaf
/// terminals produce `Leaf`-prefixed variants derived from the `TokenKind` name.
/// Duplicate names are disambiguated with a numeric suffix via [`make_unique_variant`].
pub fn build_node_kind_map(
    ir: &IrDocument,
    terminal_map: &BTreeMap<String, String>,
) -> BTreeMap<String, String> {
    let mut map = BTreeMap::new();
    let mut symbols = SymbolAllocator::new(Language::Kotlin);

    for rule in &ir.syntax.rules {
        let name = symbols.allocate(&rule.name, NameCase::Pascal, "Rule");
        map.insert(rule.name.clone(), name);
    }

    for (term_id, token_variant) in terminal_map {
        let name = symbols.allocate(
            &format!("leaf {token_variant}"),
            NameCase::Pascal,
            "LeafToken",
        );
        map.insert(format!("leaf:{term_id}"), name);
    }

    map
}

/// Generate the Kotlin `NodeKind` enum: one variant per rule plus `Leaf*` variants
/// per terminal, with a `label` property mirroring the canonical rule/terminal name
/// and a `leafFromTokenKind` companion mapping `TokenKind` to leaf `NodeKind`.
pub fn generate_node_kind_section(
    node_kind_map: &BTreeMap<String, String>,
    terminal_map: &BTreeMap<String, String>,
) -> String {
    let mut variants = String::new();
    let entries: Vec<_> = node_kind_map.iter().collect();
    for (i, (canonical, variant)) in entries.iter().enumerate() {
        // Kotlin requires the last enum entry to end with `;` when followed by
        // members (companion object / functions).
        let terminator = if i + 1 == entries.len() { ';' } else { ',' };
        variants.push_str(&format!(
            "    {variant}({}){terminator}\n",
            string_literal(Language::Kotlin, canonical)
        ));
    }

    let mut leaf_arms = String::new();
    for (canonical, variant) in node_kind_map {
        if let Some(term_id) = canonical.strip_prefix("leaf:") {
            if let Some(token_variant) = terminal_map.get(term_id) {
                leaf_arms.push_str(&format!(
                    "            TokenKind.{token_variant} -> NodeKind.{variant}\n"
                ));
            }
        }
    }

    format!(
        "/// Discriminator for CST / parse-tree node kinds.\n\
         ///\n\
         /// Each variant identifies either a parser rule or a leaf (token) node.\n\
         enum class NodeKind(val label: String) {{\n\
         {variants}\
             companion object {{\n\
                 fun leafFromTokenKind(kind: TokenKind): NodeKind = when (kind) {{\n\
         {leaf_arms}\
                     TokenKind.Eof -> error(\"no NodeKind leaf for Eof\")\n\
                 }}\n\
                 fun asStr(kind: NodeKind): String = kind.label\n\
             }}\n\
             fun asStr(): String = label\n\
         }}"
    )
}

/// Derive a PascalCase variant name from a terminal's human-readable name or ID.
pub fn terminal_variant_name(terminal: &TerminalDef) -> String {
    if let Some(name) = &terminal.name {
        to_pascal_case(name)
    } else {
        let tail = terminal.id.split('.').next_back().unwrap_or("anon");
        to_pascal_case(tail)
    }
}

/// Ensure a variant name is unique within a set, appending a numeric suffix if needed.
pub fn make_unique_variant(base: &str, used: &mut BTreeSet<String>) -> String {
    if used.insert(base.to_string()) {
        return base.to_string();
    }

    let mut idx = 2usize;
    loop {
        let candidate = format!("{base}{idx}");
        if used.insert(candidate.clone()) {
            return candidate;
        }
        idx += 1;
    }
}

/// Convert an arbitrary string to PascalCase.
pub fn to_pascal_case(input: &str) -> String {
    let mut out = String::new();
    let mut capitalize = true;

    for ch in input.chars() {
        if ch.is_ascii_alphanumeric() {
            if capitalize {
                out.push(ch.to_ascii_uppercase());
                capitalize = false;
            } else {
                out.push(ch.to_ascii_lowercase());
            }
        } else {
            capitalize = true;
        }
    }

    if out.is_empty() {
        "Token".to_string()
    } else if out
        .chars()
        .next()
        .map(|c| c.is_ascii_digit())
        .unwrap_or(false)
    {
        format!("T{out}")
    } else {
        out
    }
}

/// Convert to snake_case. (pub for sharing with parser)
pub fn to_snake_case(input: &str) -> String {
    let mut out = String::new();
    let mut prev_is_sep = true;

    for ch in input.chars() {
        if ch.is_ascii_alphanumeric() {
            if ch.is_ascii_uppercase() && !prev_is_sep && !out.ends_with('_') {
                out.push('_');
            }
            out.push(ch.to_ascii_lowercase());
            prev_is_sep = false;
        } else {
            if !out.ends_with('_') && !out.is_empty() {
                out.push('_');
            }
            prev_is_sep = true;
        }
    }

    let trimmed = out.trim_matches('_').to_string();
    if trimmed.is_empty() {
        "rule".to_string()
    } else {
        trimmed
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::canonical::ir::{IrDocument, TerminalDef};

    fn make_terminal(id: &str, name: Option<&str>, kind: &str) -> TerminalDef {
        TerminalDef {
            id: id.to_string(),
            uid: None,
            name: name.map(|s| s.to_string()),
            kind: kind.to_string(),
            value: None,
            pattern: None,
            regex_dialect: None,
            flags: Vec::new(),
            priority: 0,
            skip: false,
            anonymous: false,
            trivia: false,
            dfa: None,
            fingerprint: String::new(),
        }
    }

    fn make_ir_with_terminals(terminals: Vec<TerminalDef>) -> IrDocument {
        let mut ir = IrDocument::new("Test");
        ir.lexicon.terminals = terminals;
        ir
    }

    #[test]
    fn to_pascal_case_handles_simple_lowercase() {
        assert_eq!(to_pascal_case("hello"), "Hello");
    }

    #[test]
    fn to_pascal_case_handles_snake_case() {
        assert_eq!(to_pascal_case("hello_world"), "HelloWorld");
    }

    #[test]
    fn to_pascal_case_handles_kebab_case() {
        assert_eq!(to_pascal_case("hello-world"), "HelloWorld");
    }

    #[test]
    fn to_pascal_case_handles_mixed_case() {
        assert_eq!(to_pascal_case("helloWorld"), "Helloworld");
    }

    #[test]
    fn to_pascal_case_handles_uppercase() {
        assert_eq!(to_pascal_case("HELLO"), "Hello");
    }

    #[test]
    fn to_pascal_case_handles_empty_string() {
        assert_eq!(to_pascal_case(""), "Token");
    }

    #[test]
    fn to_pascal_case_handles_only_separators() {
        assert_eq!(to_pascal_case("___"), "Token");
    }

    #[test]
    fn to_pascal_case_handles_leading_digit() {
        assert_eq!(to_pascal_case("123abc"), "T123abc");
    }

    #[test]
    fn to_pascal_case_handles_multiple_separators() {
        assert_eq!(to_pascal_case("foo__bar"), "FooBar");
    }

    #[test]
    fn to_pascal_case_handles_consecutive_capitals() {
        assert_eq!(to_pascal_case("FOOBar"), "Foobar");
    }

    #[test]
    fn to_snake_case_handles_simple_lowercase() {
        assert_eq!(to_snake_case("hello"), "hello");
    }

    #[test]
    fn to_snake_case_handles_pascal_case() {
        assert_eq!(to_snake_case("HelloWorld"), "hello_world");
    }

    #[test]
    fn to_snake_case_handles_kebab_case() {
        assert_eq!(to_snake_case("hello-world"), "hello_world");
    }

    #[test]
    fn to_snake_case_handles_uppercase() {
        assert_eq!(to_snake_case("HELLO"), "h_e_l_l_o");
    }

    #[test]
    fn to_snake_case_handles_empty_string() {
        assert_eq!(to_snake_case(""), "rule");
    }

    #[test]
    fn to_snake_case_handles_only_separators() {
        assert_eq!(to_snake_case("___"), "rule");
    }

    #[test]
    fn to_snake_case_handles_consecutive_separators() {
        assert_eq!(to_snake_case("foo__bar"), "foo_bar");
    }

    #[test]
    fn to_snake_case_handles_leading_separator() {
        assert_eq!(to_snake_case("_hello"), "hello");
    }

    #[test]
    fn to_snake_case_handles_trailing_separator() {
        assert_eq!(to_snake_case("hello_"), "hello");
    }

    #[test]
    fn to_snake_case_handles_already_snake_case() {
        assert_eq!(to_snake_case("hello_world"), "hello_world");
    }

    #[test]
    fn terminal_variant_name_uses_name_when_present() {
        let terminal = make_terminal("term:Test.NUMBER", Some("NUMBER"), "regex");
        assert_eq!(terminal_variant_name(&terminal), "Number");
    }

    #[test]
    fn terminal_variant_name_falls_back_to_id_tail() {
        let terminal = make_terminal("term:Test.MY_TOKEN", None, "regex");
        assert_eq!(terminal_variant_name(&terminal), "MyToken");
    }

    #[test]
    fn terminal_variant_name_handles_id_without_dot() {
        let terminal = make_terminal("ANON", None, "literal");
        assert_eq!(terminal_variant_name(&terminal), "Anon");
    }

    #[test]
    fn make_unique_variant_returns_base_when_unused() {
        let mut used = BTreeSet::new();
        let result = make_unique_variant("Foo", &mut used);
        assert_eq!(result, "Foo");
        assert!(used.contains("Foo"));
    }

    #[test]
    fn make_unique_variant_appends_suffix_on_collision() {
        let mut used = BTreeSet::new();
        used.insert("Foo".to_string());
        let result = make_unique_variant("Foo", &mut used);
        assert_eq!(result, "Foo2");
        assert!(used.contains("Foo2"));
    }

    #[test]
    fn make_unique_variant_increments_suffix_on_multiple_collisions() {
        let mut used = BTreeSet::new();
        used.insert("Foo".to_string());
        used.insert("Foo2".to_string());
        let result = make_unique_variant("Foo", &mut used);
        assert_eq!(result, "Foo3");
    }

    #[test]
    fn build_terminal_map_creates_unique_names() {
        let terminals = vec![
            make_terminal("term:Test.A", Some("A"), "literal"),
            make_terminal("term:Test.B", Some("A"), "literal"),
        ];
        let ir = make_ir_with_terminals(terminals);
        let map = build_terminal_map(&ir);

        assert_eq!(map.get("term:Test.A"), Some(&"A".to_string()));
        assert_eq!(map.get("term:Test.B"), Some(&"A2".to_string()));
    }

    #[test]
    fn build_terminal_map_handles_empty_terminals() {
        let ir = IrDocument::new("Test");
        let map = build_terminal_map(&ir);
        assert!(map.is_empty());
    }

    #[test]
    fn build_terminal_map_uses_id_tail_when_name_missing() {
        let terminals = vec![make_terminal("term:Test.MY_TOKEN", None, "regex")];
        let ir = make_ir_with_terminals(terminals);
        let map = build_terminal_map(&ir);
        assert_eq!(map.get("term:Test.MY_TOKEN"), Some(&"MyToken".to_string()));
    }

    #[test]
    fn generate_tokens_section_includes_token_kind_enum() {
        let terminals = vec![make_terminal("term:Test.NUMBER", Some("NUMBER"), "regex")];
        let ir = make_ir_with_terminals(terminals);
        let map = build_terminal_map(&ir);
        let section = generate_tokens_section(&ir, &map);

        assert!(section.contains("enum class TokenKind"));
        assert!(section.contains("Number"));
        assert!(section.contains("Eof"));
        assert!(section.contains("data class Span"));
        assert!(section.contains("data class Token"));
    }

    #[test]
    fn generate_tokens_section_includes_as_str_method() {
        let terminals = vec![make_terminal("term:Test.NUMBER", Some("NUMBER"), "regex")];
        let ir = make_ir_with_terminals(terminals);
        let map = build_terminal_map(&ir);
        let section = generate_tokens_section(&ir, &map);

        assert!(section.contains("fun asStr()"));
        assert!(section.contains("NUMBER"));
    }

    #[test]
    fn generate_tokens_section_handles_empty_terminals() {
        let ir = IrDocument::new("Test");
        let map = build_terminal_map(&ir);
        let section = generate_tokens_section(&ir, &map);

        assert!(section.contains("enum class TokenKind"));
        assert!(section.contains("Eof"));
    }

    #[test]
    fn generate_tokens_section_includes_terminal_id_as_label() {
        let terminals = vec![make_terminal("term:Test.NUMBER", Some("NUMBER"), "regex")];
        let ir = make_ir_with_terminals(terminals);
        let map = build_terminal_map(&ir);
        let section = generate_tokens_section(&ir, &map);

        assert!(section.contains("\"term:Test.NUMBER\""));
    }
}
