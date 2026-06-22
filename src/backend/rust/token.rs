use crate::canonical::ir::{IrDocument, TerminalDef};
use std::collections::{BTreeMap, BTreeSet};

use super::generate::format_rust_source;

/// Region markers for Rust output.
pub const TOKENS_REGION_START: &str = "// <ehwaz:region tokens:start>";
pub const TOKENS_REGION_END: &str = "// <ehwaz:region tokens:end>";

/// Generate the Rust token section: `TokenKind` enum, `Span`, and `Token`.
pub fn generate_tokens_section(ir: &IrDocument, terminal_map: &BTreeMap<String, String>) -> String {
    let mut token_kinds = String::new();

    for terminal in &ir.lexicon.terminals {
        if let Some(kind) = terminal_map.get(&terminal.id) {
            token_kinds.push_str("    ");
            token_kinds.push_str(kind);
            token_kinds.push_str(",\n");
        }
    }

    let as_str_arms = render_token_kind_to_str_arms(ir, terminal_map);

    let source = format!(
        "#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]\n\
         pub enum TokenKind {{\n\
         {token_kinds}\
            Eof,\n\
         }}\n\n\
         impl TokenKind {{\n\
             pub fn as_str(self) -> &'static str {{\n\
                 match self {{\n\
         {as_str_arms}\
                    TokenKind::Eof => \"<eof>\",\n\
                 }}\n\
             }}\n\
         }}\n\n\
         #[derive(Debug, Clone, Copy, PartialEq, Eq)]\n\
         pub struct Span {{\n\
             pub start: usize,\n\
             pub end: usize,\n\
         }}\n\n\
         #[derive(Debug, Clone, Copy)]\n\
             pub struct Token<'a> {{\n\
             pub kind: TokenKind,\n\
             pub text: &'a str,\n\
             pub span: Span,\n\
         }}\n"
    );

    format_rust_source(&source)
}

/// Build a mapping from terminal IR IDs to their Rust enum variant names.
pub fn build_terminal_map(ir: &IrDocument) -> BTreeMap<String, String> {
    let mut map = BTreeMap::new();
    let mut used = BTreeSet::new();

    for terminal in &ir.lexicon.terminals {
        let base_name = terminal_variant_name(terminal);
        let unique = make_unique_variant(&base_name, &mut used);
        map.insert(terminal.id.clone(), unique);
    }

    map
}

/// Derive a PascalCase variant name from a terminal's human-readable name or ID.
pub(crate) fn terminal_variant_name(terminal: &TerminalDef) -> String {
    if let Some(name) = &terminal.name {
        to_pascal_case(name)
    } else {
        let tail = terminal.id.split('.').next_back().unwrap_or("anon");
        to_pascal_case(tail)
    }
}

/// Ensure a variant name is unique within a set, appending a numeric suffix if needed.
pub(crate) fn make_unique_variant(base: &str, used: &mut BTreeSet<String>) -> String {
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

fn render_token_kind_to_str_arms(
    ir: &IrDocument,
    terminal_map: &BTreeMap<String, String>,
) -> String {
    let mut out = String::new();
    for terminal in &ir.lexicon.terminals {
        if let Some(kind) = terminal_map.get(&terminal.id) {
            out.push_str("                        TokenKind::");
            out.push_str(kind);
            out.push_str(" => ");
            out.push_str(&format!("{:?}", terminal.id));
            out.push_str(",\n");
        }
    }
    out
}

/// Convert an arbitrary string to PascalCase. (pub(crate) for sharing with ast/parser)
pub(crate) fn to_pascal_case(input: &str) -> String {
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

/// Convert to snake_case. (pub(crate) for sharing)
pub(crate) fn to_snake_case(input: &str) -> String {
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

        assert!(section.contains("pub enum TokenKind"));
        assert!(section.contains("Number"));
        assert!(section.contains("Eof"));
        assert!(section.contains("pub struct Span"));
        assert!(section.contains("pub struct Token<'a>"));
    }

    #[test]
    fn generate_tokens_section_includes_as_str_method() {
        let terminals = vec![make_terminal("term:Test.NUMBER", Some("NUMBER"), "regex")];
        let ir = make_ir_with_terminals(terminals);
        let map = build_terminal_map(&ir);
        let section = generate_tokens_section(&ir, &map);

        assert!(section.contains("pub fn as_str"));
        assert!(section.contains("TokenKind::Number"));
    }

    #[test]
    fn generate_tokens_section_handles_empty_terminals() {
        let ir = IrDocument::new("Test");
        let map = build_terminal_map(&ir);
        let section = generate_tokens_section(&ir, &map);

        assert!(section.contains("pub enum TokenKind"));
        assert!(section.contains("Eof"));
    }

    #[test]
    fn render_token_kind_to_str_arms_includes_all_terminals() {
        let terminals = vec![
            make_terminal("term:Test.A", Some("A"), "literal"),
            make_terminal("term:Test.B", Some("B"), "literal"),
        ];
        let ir = make_ir_with_terminals(terminals);
        let map = build_terminal_map(&ir);
        let section = generate_tokens_section(&ir, &map);

        assert!(section.contains("TokenKind::A"));
        assert!(section.contains("TokenKind::B"));
    }
}
