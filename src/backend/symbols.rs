use std::collections::HashMap;
use std::fmt::Write as _;

/// Source language whose identifier and string-literal rules should be used.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Language {
    Rust,
    Kotlin,
}

/// Case convention applied while normalizing an identifier.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum NameCase {
    Pascal,
    Snake,
    Camel,
}

/// A normalization or keyword-adjustment collision resolved by the allocator.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Collision {
    pub source: String,
    pub previous_source: String,
    pub allocated: String,
}

/// Allocates unique, backend-safe generated identifiers.
#[derive(Debug)]
pub struct SymbolAllocator {
    language: Language,
    allocated_sources: HashMap<String, String>,
    collisions: Vec<Collision>,
}

impl SymbolAllocator {
    pub fn new(language: Language) -> Self {
        Self {
            language,
            allocated_sources: HashMap::new(),
            collisions: Vec::new(),
        }
    }

    pub fn allocate(&mut self, source: &str, case: NameCase, fallback: &str) -> String {
        let mut base = normalize(source, case, fallback);
        if is_reserved(self.language, &base) {
            base.push('_');
        }

        if !self.allocated_sources.contains_key(&base) {
            self.allocated_sources
                .insert(base.clone(), source.to_owned());
            return base;
        }

        let previous_source = self.allocated_sources[&base].clone();
        let mut suffix = 2_u64;
        let allocated = loop {
            let candidate = format!("{base}{suffix}");
            if !self.allocated_sources.contains_key(&candidate) {
                break candidate;
            }
            suffix += 1;
        };

        self.allocated_sources
            .insert(allocated.clone(), source.to_owned());
        self.collisions.push(Collision {
            source: source.to_owned(),
            previous_source,
            allocated: allocated.clone(),
        });
        allocated
    }

    pub fn collisions(&self) -> &[Collision] {
        &self.collisions
    }
}

/// Converts arbitrary text to a non-empty ASCII identifier.
///
/// ASCII punctuation, whitespace, and non-ASCII characters delimit words. If
/// `source` contains no words, `fallback` is normalized instead; if both are
/// empty after tokenization, `generated` is used. A leading digit is prefixed
/// with `_`.
pub fn normalize(source: &str, case: NameCase, fallback: &str) -> String {
    let mut components = words(source);
    if components.is_empty() {
        components = words(fallback);
    }
    if components.is_empty() {
        components.push("generated".to_owned());
    }

    let mut normalized = match case {
        NameCase::Pascal => components.iter().map(|word| title_word(word)).collect(),
        NameCase::Snake => components
            .iter()
            .map(|word| word.to_ascii_lowercase())
            .collect::<Vec<_>>()
            .join("_"),
        NameCase::Camel => {
            let mut result = components[0].to_ascii_lowercase();
            for word in &components[1..] {
                result.push_str(&title_word(word));
            }
            result
        }
    };

    if normalized.as_bytes()[0].is_ascii_digit() {
        normalized.insert(0, '_');
    }
    normalized
}

/// Returns whether `name` is a reserved or contextual/soft keyword.
pub fn is_reserved(language: Language, name: &str) -> bool {
    match language {
        Language::Rust => RUST_KEYWORDS.contains(&name),
        Language::Kotlin => KOTLIN_KEYWORDS.contains(&name),
    }
}

/// Produces a complete quoted source-language string literal.
pub fn string_literal(language: Language, value: &str) -> String {
    let mut literal = String::with_capacity(value.len() + 2);
    literal.push('"');

    for ch in value.chars() {
        match language {
            Language::Rust => push_rust_char(&mut literal, ch),
            Language::Kotlin => push_kotlin_char(&mut literal, ch),
        }
    }

    literal.push('"');
    literal
}

fn words(source: &str) -> Vec<String> {
    let chars: Vec<char> = source.chars().collect();
    let mut result = Vec::new();
    let mut current = String::new();

    for (index, &ch) in chars.iter().enumerate() {
        if !ch.is_ascii_alphanumeric() {
            if !current.is_empty() {
                result.push(std::mem::take(&mut current));
            }
            continue;
        }

        let previous = current.chars().last();
        let next = chars.get(index + 1).copied();
        let starts_word = ch.is_ascii_uppercase()
            && previous.is_some_and(|previous| {
                previous.is_ascii_lowercase()
                    || previous.is_ascii_digit()
                    || (previous.is_ascii_uppercase()
                        && next.is_some_and(|next| next.is_ascii_lowercase()))
            });

        if starts_word {
            result.push(std::mem::take(&mut current));
        }
        current.push(ch);
    }

    if !current.is_empty() {
        result.push(current);
    }
    result
}

fn title_word(word: &str) -> String {
    let mut result = String::with_capacity(word.len());
    let mut chars = word.chars();
    if let Some(first) = chars.next() {
        result.push(first.to_ascii_uppercase());
        for ch in chars {
            result.push(ch.to_ascii_lowercase());
        }
    }
    result
}

fn push_rust_char(output: &mut String, ch: char) {
    match ch {
        '"' => output.push_str("\\\""),
        '\\' => output.push_str("\\\\"),
        '\n' => output.push_str("\\n"),
        '\r' => output.push_str("\\r"),
        '\t' => output.push_str("\\t"),
        '\0' => output.push_str("\\0"),
        '\u{2028}' => output.push_str("\\u{2028}"),
        '\u{2029}' => output.push_str("\\u{2029}"),
        ch if ch.is_ascii_control() => {
            write!(output, "\\x{:02x}", ch as u32).expect("writing to String cannot fail");
        }
        ch if ch.is_control() => {
            write!(output, "\\u{{{:x}}}", ch as u32).expect("writing to String cannot fail");
        }
        ch => output.push(ch),
    }
}

fn push_kotlin_char(output: &mut String, ch: char) {
    match ch {
        '"' => output.push_str("\\\""),
        '\\' => output.push_str("\\\\"),
        '$' => output.push_str("\\$"),
        '\n' => output.push_str("\\n"),
        '\r' => output.push_str("\\r"),
        '\t' => output.push_str("\\t"),
        '\u{0008}' => output.push_str("\\b"),
        '\u{2028}' => output.push_str("\\u2028"),
        '\u{2029}' => output.push_str("\\u2029"),
        ch if ch.is_control() => {
            for unit in ch.encode_utf16(&mut [0; 2]) {
                write!(output, "\\u{unit:04x}").expect("writing to String cannot fail");
            }
        }
        ch => output.push(ch),
    }
}

// Rust Reference: strict, reserved, and weak/contextual keywords. The final
// contextual group is intentionally conservative for generated helper names.
const RUST_KEYWORDS: &[&str] = &[
    "Self",
    "abstract",
    "as",
    "async",
    "auto",
    "await",
    "become",
    "box",
    "break",
    "catch",
    "const",
    "continue",
    "crate",
    "default",
    "do",
    "dyn",
    "else",
    "enum",
    "extern",
    "false",
    "final",
    "fn",
    "for",
    "gen",
    "if",
    "impl",
    "in",
    "let",
    "loop",
    "macro",
    "macro_rules",
    "match",
    "mod",
    "move",
    "mut",
    "override",
    "priv",
    "pub",
    "raw",
    "ref",
    "return",
    "safe",
    "self",
    "static",
    "struct",
    "super",
    "trait",
    "true",
    "try",
    "type",
    "typeof",
    "union",
    "unsafe",
    "unsized",
    "use",
    "virtual",
    "where",
    "while",
    "yield",
];

// Kotlin hard and reserved keywords. Soft/modifier keywords remain valid in the
// generated declaration and property positions, so renaming them would cause
// unnecessary API churn without improving compilability.
const KOTLIN_KEYWORDS: &[&str] = &[
    "as",
    "break",
    "class",
    "continue",
    "do",
    "else",
    "false",
    "for",
    "fun",
    "if",
    "in",
    "interface",
    "is",
    "null",
    "object",
    "package",
    "return",
    "super",
    "this",
    "throw",
    "true",
    "try",
    "typealias",
    "typeof",
    "val",
    "var",
    "when",
    "while",
];

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn normalizes_common_boundaries_in_all_cases() {
        let cases = [
            ("http_server", "HttpServer", "http_server", "httpServer"),
            ("http-server", "HttpServer", "http_server", "httpServer"),
            ("HTTPServer", "HttpServer", "http_server", "httpServer"),
            (
                "XMLHttpRequest",
                "XmlHttpRequest",
                "xml_http_request",
                "xmlHttpRequest",
            ),
            (
                "alreadyCamel",
                "AlreadyCamel",
                "already_camel",
                "alreadyCamel",
            ),
            (
                "version2Value",
                "Version2Value",
                "version2_value",
                "version2Value",
            ),
        ];

        for (source, pascal, snake, camel) in cases {
            assert_eq!(normalize(source, NameCase::Pascal, "fallback"), pascal);
            assert_eq!(normalize(source, NameCase::Snake, "fallback"), snake);
            assert_eq!(normalize(source, NameCase::Camel, "fallback"), camel);
        }
    }

    #[test]
    fn punctuation_and_non_ascii_are_separators() {
        assert_eq!(
            normalize("one...two/三THREE", NameCase::Snake, "unused"),
            "one_two_three"
        );
        assert_eq!(
            normalize("éclair café", NameCase::Pascal, "unused"),
            "ClairCaf"
        );
    }

    #[test]
    fn punctuation_only_uses_normalized_fallback_and_then_default() {
        assert_eq!(
            normalize("---", NameCase::Camel, "fallback-name"),
            "fallbackName"
        );
        assert_eq!(normalize("💥", NameCase::Pascal, "***"), "Generated");
        assert_eq!(normalize("", NameCase::Snake, ""), "generated");
    }

    #[test]
    fn leading_digits_are_prefixed_deterministically() {
        assert_eq!(
            normalize("123-widget", NameCase::Pascal, "unused"),
            "_123Widget"
        );
        assert_eq!(
            normalize("123-widget", NameCase::Snake, "unused"),
            "_123_widget"
        );
        assert_eq!(
            normalize("123-widget", NameCase::Camel, "unused"),
            "_123Widget"
        );
        assert_eq!(
            normalize("---", NameCase::Snake, "99 bottles"),
            "_99_bottles"
        );
    }

    #[test]
    fn every_rust_keyword_is_reserved() {
        for &keyword in RUST_KEYWORDS {
            assert!(
                is_reserved(Language::Rust, keyword),
                "missing Rust keyword {keyword}"
            );
        }
        assert!(!is_reserved(Language::Rust, "identifier"));
        assert!(!is_reserved(Language::Rust, "Type"));
    }

    #[test]
    fn every_kotlin_keyword_is_reserved() {
        for &keyword in KOTLIN_KEYWORDS {
            assert!(
                is_reserved(Language::Kotlin, keyword),
                "missing Kotlin keyword {keyword}"
            );
        }
        assert!(!is_reserved(Language::Kotlin, "identifier"));
        assert!(!is_reserved(Language::Kotlin, "Class"));
    }

    #[test]
    fn keywords_are_adjusted_without_raw_or_backtick_identifiers() {
        let mut rust = SymbolAllocator::new(Language::Rust);
        assert_eq!(rust.allocate("type", NameCase::Snake, "unused"), "type_");
        assert_eq!(rust.allocate("Self", NameCase::Pascal, "unused"), "Self_");

        let mut kotlin = SymbolAllocator::new(Language::Kotlin);
        assert_eq!(
            kotlin.allocate("class", NameCase::Snake, "unused"),
            "class_"
        );
        assert_eq!(kotlin.allocate("when", NameCase::Snake, "unused"), "when_");
    }

    #[test]
    fn collisions_are_deterministic_and_recorded() {
        let mut allocator = SymbolAllocator::new(Language::Rust);
        assert_eq!(
            allocator.allocate("foo-bar", NameCase::Snake, "unused"),
            "foo_bar"
        );
        assert_eq!(
            allocator.allocate("foo bar", NameCase::Snake, "unused"),
            "foo_bar2"
        );
        assert_eq!(
            allocator.allocate("foo.bar", NameCase::Snake, "unused"),
            "foo_bar3"
        );

        assert_eq!(
            allocator.collisions(),
            &[
                Collision {
                    source: "foo bar".to_owned(),
                    previous_source: "foo-bar".to_owned(),
                    allocated: "foo_bar2".to_owned(),
                },
                Collision {
                    source: "foo.bar".to_owned(),
                    previous_source: "foo-bar".to_owned(),
                    allocated: "foo_bar3".to_owned(),
                },
            ]
        );
    }

    #[test]
    fn allocator_skips_existing_suffixes() {
        let mut allocator = SymbolAllocator::new(Language::Kotlin);
        assert_eq!(
            allocator.allocate("item", NameCase::Camel, "unused"),
            "item"
        );
        assert_eq!(
            allocator.allocate("item2", NameCase::Camel, "unused"),
            "item2"
        );
        assert_eq!(
            allocator.allocate("item", NameCase::Camel, "unused"),
            "item3"
        );
    }

    #[test]
    fn reserved_adjusted_names_collide_in_the_same_namespace() {
        let mut allocator = SymbolAllocator::new(Language::Rust);
        assert_eq!(
            allocator.allocate("type", NameCase::Snake, "unused"),
            "type_"
        );
        assert_eq!(
            allocator.allocate("type!", NameCase::Snake, "unused"),
            "type_2"
        );
        assert_eq!(
            allocator.allocate("type_2", NameCase::Snake, "unused"),
            "type_22"
        );
        assert_eq!(
            allocator.allocate("type", NameCase::Snake, "unused"),
            "type_3"
        );
    }

    #[test]
    fn rust_string_literals_escape_quotes_backslashes_and_controls() {
        assert_eq!(
            string_literal(Language::Rust, "quote=\" slash=\\\n\r\t\0\u{0008}\u{007f}"),
            "\"quote=\\\" slash=\\\\\\n\\r\\t\\0\\x08\\x7f\""
        );
        assert_eq!(
            string_literal(Language::Rust, "dollar=$ café"),
            "\"dollar=$ café\""
        );
        assert_eq!(
            string_literal(Language::Rust, "\u{0085}\u{2028}"),
            "\"\\u{85}\\u{2028}\""
        );
    }

    #[test]
    fn kotlin_string_literals_escape_interpolation_and_controls() {
        assert_eq!(
            string_literal(
                Language::Kotlin,
                "quote=\" slash=\\ dollar=$\n\r\t\u{0008}\u{000c}"
            ),
            "\"quote=\\\" slash=\\\\ dollar=\\$\\n\\r\\t\\b\\u000c\""
        );
        assert_eq!(string_literal(Language::Kotlin, "café"), "\"café\"");
        assert_eq!(
            string_literal(Language::Kotlin, "\u{007f}\u{2029}"),
            "\"\\u007f\\u2029\""
        );
    }
}
