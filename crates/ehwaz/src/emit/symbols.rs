use rustc_hash::FxHashMap;
use std::fmt::Write;

/// Target language for identifier hygiene and literal escaping.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum Language {
    Rust,
    Kotlin,
}

/// Naming convention used when normalizing identifiers.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum NameCase {
    Pascal,
    Snake,
    Camel,
}

/// Record of a symbol collision resolved by [`SymbolAllocator`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Collision {
    pub source: String,
    pub previous_source: String,
    pub allocated: String,
}

/// Stateful per-scope symbol allocator ensuring valid, unique target identifiers.
#[derive(Debug, Clone)]
pub struct SymbolAllocator {
    language: Language,
    used: FxHashMap<String, String>,
    collisions: Vec<Collision>,
}

impl SymbolAllocator {
    /// Creates a new allocator targeting `language`.
    pub fn new(language: Language) -> Self {
        Self {
            language,
            used: FxHashMap::default(),
            collisions: Vec::new(),
        }
    }

    /// Returns the target language configured for this allocator.
    pub fn language(&self) -> Language {
        self.language
    }

    /// Normalizes `source`, avoids reserved keywords, and resolves collisions deterministically.
    pub fn allocate(&mut self, source: &str, case: NameCase, fallback: &str) -> String {
        let base = normalize(source, case, fallback);
        let candidate = if is_reserved(self.language, &base) {
            format!("{base}_")
        } else {
            base.clone()
        };

        if let Some(previous_source) = self.used.get(&candidate).cloned() {
            let mut suffix = 2usize;
            loop {
                let disambiguated = suffixed_candidate(&base, case, suffix);
                if !is_reserved(self.language, &disambiguated)
                    && !self.used.contains_key(&disambiguated)
                {
                    self.used.insert(disambiguated.clone(), source.to_string());
                    self.collisions.push(Collision {
                        source: source.to_string(),
                        previous_source,
                        allocated: disambiguated.clone(),
                    });
                    return disambiguated;
                }
                suffix += 1;
            }
        }

        self.used.insert(candidate.clone(), source.to_string());
        candidate
    }

    /// Returns all collisions encountered while allocating symbols in this scope.
    pub fn collisions(&self) -> &[Collision] {
        &self.collisions
    }
}

/// Converts arbitrary text into a deterministic ASCII identifier in the requested `case`.
///
/// Uses `fallback` when `source` yields no ASCII alphanumeric words, and `"generated"` if both
/// yield no ASCII alphanumeric words. Leading digits are prefixed with `_`.
pub fn normalize(source: &str, case: NameCase, fallback: &str) -> String {
    let mut words = split_ascii_words(source);
    if words.is_empty() {
        words = split_ascii_words(fallback);
    }
    if words.is_empty() {
        words.push("generated");
    }
    format_words(&words, case)
}

/// Returns `true` if `name` is a reserved keyword or reserved identifier in `language`.
pub fn is_reserved(language: Language, name: &str) -> bool {
    match language {
        Language::Rust => matches!(
            name,
            // Strict keywords (2015, 2018, 2021, 2024)
            "as"
                | "async"
                | "await"
                | "break"
                | "const"
                | "continue"
                | "crate"
                | "dyn"
                | "else"
                | "enum"
                | "extern"
                | "false"
                | "fn"
                | "for"
                | "gen"
                | "if"
                | "impl"
                | "in"
                | "let"
                | "loop"
                | "match"
                | "mod"
                | "move"
                | "mut"
                | "pub"
                | "ref"
                | "return"
                | "self"
                | "Self"
                | "static"
                | "struct"
                | "super"
                | "trait"
                | "true"
                | "type"
                | "unsafe"
                | "use"
                | "where"
                | "while"
                // Reserved keywords
                | "abstract"
                | "become"
                | "box"
                | "do"
                | "final"
                | "macro"
                | "override"
                | "priv"
                | "try"
                | "typeof"
                | "unsized"
                | "virtual"
                | "yield"
                // Weak / contextual keywords & reserved wildcard identifier
                | "macro_rules"
                | "raw"
                | "safe"
                | "union"
                | "_"
        ),
        Language::Kotlin => matches!(
            name,
            // Hard / reserved keywords & reserved wildcard identifier
            "as" | "break"
                | "class"
                | "continue"
                | "do"
                | "else"
                | "false"
                | "for"
                | "fun"
                | "if"
                | "in"
                | "interface"
                | "is"
                | "null"
                | "object"
                | "package"
                | "return"
                | "super"
                | "this"
                | "throw"
                | "true"
                | "try"
                | "typealias"
                | "typeof"
                | "val"
                | "var"
                | "when"
                | "while"
                | "_"
        ),
    }
}

/// Formats `value` as a double-quoted string literal for `language`.
///
/// Escapes double quotes, backslashes, control characters, `\u{2028}`/`\u{2029}`, bidirectional
/// formatting code points, and `$` in Kotlin string templates.
pub fn string_literal(language: Language, value: &str) -> String {
    let mut out = String::with_capacity(value.len() + 2);
    out.push('"');
    for ch in value.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            '\0' => match language {
                Language::Rust => out.push_str("\\0"),
                Language::Kotlin => out.push_str("\\u0000"),
            },
            '$' => match language {
                Language::Rust => out.push('$'),
                Language::Kotlin => out.push_str("\\$"),
            },
            c if needs_unicode_escape(c) => match language {
                Language::Rust => {
                    let _ = write!(out, "\\u{{{:x}}}", c as u32);
                }
                Language::Kotlin => {
                    let _ = write!(out, "\\u{:04x}", c as u32);
                }
            },
            c => out.push(c),
        }
    }
    out.push('"');
    out
}

fn needs_unicode_escape(ch: char) -> bool {
    ch.is_control()
        || matches!(
            ch,
            '\u{2028}' | '\u{2029}' | '\u{202A}'..='\u{202E}' | '\u{2066}'..='\u{2069}'
        )
}

fn suffixed_candidate(base: &str, case: NameCase, suffix: usize) -> String {
    match case {
        NameCase::Snake => format!("{base}_{suffix}"),
        NameCase::Pascal | NameCase::Camel => {
            if base.as_bytes().last().is_some_and(u8::is_ascii_digit) {
                format!("{base}_{suffix}")
            } else {
                format!("{base}{suffix}")
            }
        }
    }
}

fn split_ascii_words(input: &str) -> Vec<&str> {
    let bytes = input.as_bytes();
    let mut words = Vec::new();
    let mut idx = 0;

    while idx < bytes.len() {
        if !bytes[idx].is_ascii_alphanumeric() {
            idx += 1;
            continue;
        }
        let run_start = idx;
        while idx < bytes.len() && bytes[idx].is_ascii_alphanumeric() {
            idx += 1;
        }
        let run_end = idx;

        let mut word_start = run_start;
        for pos in (run_start + 1)..run_end {
            let prev = bytes[pos - 1];
            let curr = bytes[pos];
            let next = (pos + 1 < run_end).then(|| bytes[pos + 1]);
            let is_boundary = curr.is_ascii_uppercase()
                && (prev.is_ascii_lowercase()
                    || prev.is_ascii_digit()
                    || (prev.is_ascii_uppercase() && next.is_some_and(|n| n.is_ascii_lowercase())));
            if is_boundary {
                words.push(&input[word_start..pos]);
                word_start = pos;
            }
        }
        words.push(&input[word_start..run_end]);
    }

    words
}

fn format_words(words: &[&str], case: NameCase) -> String {
    let mut out = String::new();
    if words
        .first()
        .and_then(|w| w.as_bytes().first())
        .is_some_and(u8::is_ascii_digit)
    {
        out.push('_');
    }

    for (idx, word) in words.iter().enumerate() {
        if matches!(case, NameCase::Snake) && idx > 0 {
            out.push('_');
        }
        let capitalize = match case {
            NameCase::Pascal => true,
            NameCase::Snake => false,
            NameCase::Camel => idx > 0,
        };
        for (byte_idx, byte) in word.bytes().enumerate() {
            let ch = if capitalize && byte_idx == 0 {
                byte.to_ascii_uppercase()
            } else {
                byte.to_ascii_lowercase()
            };
            out.push(ch as char);
        }
    }

    out
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn normalize_handles_all_three_cases_and_acronyms() {
        assert_eq!(
            normalize("XMLHttpRequest", NameCase::Pascal, "x"),
            "XmlHttpRequest"
        );
        assert_eq!(
            normalize("XMLHttpRequest", NameCase::Snake, "x"),
            "xml_http_request"
        );
        assert_eq!(
            normalize("XMLHttpRequest", NameCase::Camel, "x"),
            "xmlHttpRequest"
        );

        assert_eq!(normalize("foo__bar", NameCase::Pascal, "x"), "FooBar");
        assert_eq!(normalize("foo__bar", NameCase::Snake, "x"), "foo_bar");
        assert_eq!(normalize("foo__bar", NameCase::Camel, "x"), "fooBar");

        assert_eq!(
            normalize("SCREAMING_SNAKE_CASE", NameCase::Pascal, "x"),
            "ScreamingSnakeCase"
        );
        assert_eq!(
            normalize("SCREAMING_SNAKE_CASE", NameCase::Snake, "x"),
            "screaming_snake_case"
        );
        assert_eq!(
            normalize("SCREAMING_SNAKE_CASE", NameCase::Camel, "x"),
            "screamingSnakeCase"
        );

        assert_eq!(
            normalize("kebab-case-id", NameCase::Pascal, "x"),
            "KebabCaseId"
        );
        assert_eq!(
            normalize("kebab-case-id", NameCase::Snake, "x"),
            "kebab_case_id"
        );
        assert_eq!(
            normalize("kebab-case-id", NameCase::Camel, "x"),
            "kebabCaseId"
        );

        assert_eq!(normalize("getURL", NameCase::Pascal, "x"), "GetUrl");
        assert_eq!(normalize("getURL", NameCase::Snake, "x"), "get_url");
        assert_eq!(normalize("getURL", NameCase::Camel, "x"), "getUrl");

        assert_eq!(
            normalize("HTML5Parser", NameCase::Pascal, "x"),
            "Html5Parser"
        );
        assert_eq!(
            normalize("HTML5Parser", NameCase::Snake, "x"),
            "html5_parser"
        );
        assert_eq!(
            normalize("HTML5Parser", NameCase::Camel, "x"),
            "html5Parser"
        );

        assert_eq!(
            normalize("_leading_and_trailing_", NameCase::Snake, "x"),
            "leading_and_trailing"
        );
    }

    #[test]
    fn normalize_handles_punctuation_non_ascii_and_fallbacks() {
        assert_eq!(normalize("+", NameCase::Pascal, "token"), "Token");
        assert_eq!(normalize("+", NameCase::Snake, "token"), "token");
        assert_eq!(normalize("+", NameCase::Camel, "my_op"), "myOp");

        assert_eq!(normalize("->", NameCase::Pascal, "arrow_op"), "ArrowOp");
        assert_eq!(normalize("->", NameCase::Snake, "arrowOp"), "arrow_op");
        assert_eq!(normalize("==", NameCase::Camel, "eq_op"), "eqOp");

        assert_eq!(normalize("+", NameCase::Pascal, ""), "Generated");
        assert_eq!(normalize("->", NameCase::Snake, ""), "generated");
        assert_eq!(normalize("", NameCase::Camel, ""), "generated");
        assert_eq!(normalize("___", NameCase::Pascal, "---"), "Generated");

        assert_eq!(normalize("foo->bar", NameCase::Pascal, "x"), "FooBar");
        assert_eq!(normalize("a+b", NameCase::Snake, "x"), "a_b");

        assert_eq!(normalize("🚀✨", NameCase::Pascal, "emoji"), "Emoji");
        assert_eq!(normalize("αβγ", NameCase::Snake, ""), "generated");
        assert_eq!(normalize("café_latte", NameCase::Snake, "x"), "caf_latte");
        assert_eq!(normalize("foo🚀bar", NameCase::Camel, "x"), "fooBar");
    }

    #[test]
    fn normalize_prefixes_leading_digits() {
        assert_eq!(normalize("123", NameCase::Pascal, "x"), "_123");
        assert_eq!(normalize("123", NameCase::Snake, "x"), "_123");
        assert_eq!(normalize("123", NameCase::Camel, "x"), "_123");

        assert_eq!(normalize("2d_point", NameCase::Pascal, "x"), "_2dPoint");
        assert_eq!(normalize("2d_point", NameCase::Snake, "x"), "_2d_point");
        assert_eq!(normalize("2d_point", NameCase::Camel, "x"), "_2dPoint");

        assert_eq!(normalize("123ABC", NameCase::Pascal, "x"), "_123Abc");
        assert_eq!(normalize("123ABC", NameCase::Snake, "x"), "_123_abc");
        assert_eq!(normalize("123ABC", NameCase::Camel, "x"), "_123Abc");

        assert_eq!(normalize("+", NameCase::Snake, "42_tok"), "_42_tok");
    }

    #[test]
    fn is_reserved_covers_all_rust_and_kotlin_keywords() {
        let rust_keywords = [
            "as",
            "async",
            "await",
            "break",
            "const",
            "continue",
            "crate",
            "dyn",
            "else",
            "enum",
            "extern",
            "false",
            "fn",
            "for",
            "gen",
            "if",
            "impl",
            "in",
            "let",
            "loop",
            "match",
            "mod",
            "move",
            "mut",
            "pub",
            "ref",
            "return",
            "self",
            "Self",
            "static",
            "struct",
            "super",
            "trait",
            "true",
            "type",
            "unsafe",
            "use",
            "where",
            "while",
            "abstract",
            "become",
            "box",
            "do",
            "final",
            "macro",
            "override",
            "priv",
            "try",
            "typeof",
            "unsized",
            "virtual",
            "yield",
            "macro_rules",
            "raw",
            "safe",
            "union",
            "_",
        ];
        for kw in rust_keywords {
            assert!(
                is_reserved(Language::Rust, kw),
                "expected Rust keyword `{kw}` to be reserved"
            );
        }

        let rust_non_keywords = [
            "class",
            "when",
            "val",
            "var",
            "fun",
            "object",
            "interface",
            "Type",
            "Match",
            "default",
            "value",
            "token",
        ];
        for ident in rust_non_keywords {
            assert!(
                !is_reserved(Language::Rust, ident),
                "did not expect `{ident}` to be reserved in Rust"
            );
        }

        let kotlin_keywords = [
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
            "_",
        ];
        for kw in kotlin_keywords {
            assert!(
                is_reserved(Language::Kotlin, kw),
                "expected Kotlin keyword `{kw}` to be reserved"
            );
        }

        let kotlin_non_keywords = [
            "match", "type", "fn", "let", "struct", "impl", "self", "Self", "Class", "value",
            "field", "data", "enum", "yield",
        ];
        for ident in kotlin_non_keywords {
            assert!(
                !is_reserved(Language::Kotlin, ident),
                "did not expect `{ident}` to be reserved in Kotlin"
            );
        }
    }

    #[test]
    fn symbol_allocator_escapes_keywords_and_tracks_collisions() {
        let mut rust_alloc = SymbolAllocator::new(Language::Rust);
        assert_eq!(rust_alloc.language(), Language::Rust);
        assert_eq!(rust_alloc.allocate("type", NameCase::Snake, "f"), "type_");
        assert_eq!(rust_alloc.allocate("match", NameCase::Snake, "f"), "match_");
        assert_eq!(rust_alloc.allocate("self", NameCase::Pascal, "f"), "Self_");
        assert_eq!(rust_alloc.allocate("class", NameCase::Snake, "f"), "class");
        assert_eq!(
            rust_alloc.allocate("foo_bar", NameCase::Snake, "f"),
            "foo_bar"
        );
        assert!(rust_alloc.collisions().is_empty());

        // Collide with `foo_bar`, `type_`, and `Self_`
        assert_eq!(
            rust_alloc.allocate("foo__bar", NameCase::Snake, "f"),
            "foo_bar_2"
        );
        assert_eq!(rust_alloc.allocate("type_", NameCase::Snake, "f"), "type_2");
        assert_eq!(rust_alloc.allocate("Self", NameCase::Pascal, "f"), "Self2");

        // Pre-occupying `_3` skips cleanly when colliding again
        assert_eq!(
            rust_alloc.allocate("foo_bar_3", NameCase::Snake, "f"),
            "foo_bar_3"
        );
        assert_eq!(
            rust_alloc.allocate("foo-bar", NameCase::Snake, "f"),
            "foo_bar_4"
        );

        assert_eq!(
            rust_alloc.collisions(),
            &[
                Collision {
                    source: "foo__bar".to_string(),
                    previous_source: "foo_bar".to_string(),
                    allocated: "foo_bar_2".to_string(),
                },
                Collision {
                    source: "type_".to_string(),
                    previous_source: "type".to_string(),
                    allocated: "type_2".to_string(),
                },
                Collision {
                    source: "Self".to_string(),
                    previous_source: "self".to_string(),
                    allocated: "Self2".to_string(),
                },
                Collision {
                    source: "foo-bar".to_string(),
                    previous_source: "foo_bar".to_string(),
                    allocated: "foo_bar_4".to_string(),
                },
            ]
        );
    }

    #[test]
    fn symbol_allocator_handles_pascal_camel_and_kotlin_collisions() {
        let mut alloc = SymbolAllocator::new(Language::Kotlin);
        assert_eq!(alloc.allocate("class", NameCase::Camel, "f"), "class_");
        assert_eq!(alloc.allocate("when", NameCase::Camel, "f"), "when_");
        assert_eq!(alloc.allocate("type", NameCase::Camel, "f"), "type");
        assert_eq!(alloc.allocate("+", NameCase::Pascal, "tok"), "Tok");
        assert_eq!(alloc.allocate("->", NameCase::Pascal, "tok"), "Tok2");
        assert_eq!(alloc.allocate("*", NameCase::Pascal, "tok"), "Tok3");
        assert_eq!(alloc.allocate("v1", NameCase::Pascal, "tok"), "V1");
        assert_eq!(alloc.allocate("v_1", NameCase::Pascal, "tok"), "V1_2");
        assert_eq!(alloc.allocate("class", NameCase::Camel, "f"), "class2");

        assert_eq!(alloc.collisions().len(), 4);
        assert_eq!(alloc.collisions()[0].previous_source, "+");
        assert_eq!(alloc.collisions()[0].source, "->");
        assert_eq!(alloc.collisions()[0].allocated, "Tok2");
        assert_eq!(alloc.collisions()[2].allocated, "V1_2");
        assert_eq!(alloc.collisions()[3].allocated, "class2");
    }

    #[test]
    fn string_literal_escapes_rust_and_kotlin_safely() {
        assert_eq!(string_literal(Language::Rust, ""), "\"\"");
        assert_eq!(string_literal(Language::Kotlin, ""), "\"\"");

        assert_eq!(
            string_literal(Language::Rust, "a\"b\\c\n\r\t\0"),
            "\"a\\\"b\\\\c\\n\\r\\t\\0\""
        );
        assert_eq!(
            string_literal(Language::Kotlin, "a\"b\\c\n\r\t\0"),
            "\"a\\\"b\\\\c\\n\\r\\t\\u0000\""
        );

        assert_eq!(
            string_literal(Language::Rust, "$foo ${bar}"),
            "\"$foo ${bar}\""
        );
        assert_eq!(
            string_literal(Language::Kotlin, "$foo ${bar}"),
            "\"\\$foo \\${bar}\""
        );

        assert_eq!(
            string_literal(
                Language::Rust,
                "\x07\x1b\x7f\u{0085}\u{2028}\u{2029}\u{202e}"
            ),
            "\"\\u{7}\\u{1b}\\u{7f}\\u{85}\\u{2028}\\u{2029}\\u{202e}\""
        );
        assert_eq!(
            string_literal(
                Language::Kotlin,
                "\x07\x1b\x7f\u{0085}\u{2028}\u{2029}\u{202e}"
            ),
            "\"\\u0007\\u001b\\u007f\\u0085\\u2028\\u2029\\u202e\""
        );

        assert_eq!(
            string_literal(Language::Rust, "café 🚀 'x'"),
            "\"café 🚀 'x'\""
        );
        assert_eq!(
            string_literal(Language::Kotlin, "café 🚀 'x'"),
            "\"café 🚀 'x'\""
        );
    }
}
