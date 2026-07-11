use crate::canonical::ir::{IrDocument, TerminalDef};
use std::collections::{BTreeMap, BTreeSet};

/// Region markers for Kotlin output (Kotlin-compatible line comments).
pub const TOKENS_REGION_START: &str = "// <ehwaz:region tokens:start>";
pub const TOKENS_REGION_END: &str = "// <ehwaz:region tokens:end>";

/// Generate the Kotlin token section: `TokenKind` enum, `Span`, and `Token`.
pub fn generate_tokens_section(ir: &IrDocument, terminal_map: &BTreeMap<String, String>) -> String {
    let mut token_kinds = String::new();

    for terminal in &ir.lexicon.terminals {
        if let Some(kind) = terminal_map.get(&terminal.id) {
            let label = terminal
                .name
                .as_deref()
                .unwrap_or_else(|| terminal.id.split('.').next_back().unwrap_or("anon"));
            token_kinds.push_str(&format!("    {kind}(\"{label}\"),\n"));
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
         )"
    )
}

/// Build a mapping from terminal IR IDs to their Kotlin enum variant names.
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
