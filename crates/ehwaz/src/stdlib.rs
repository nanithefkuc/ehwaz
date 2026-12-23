use crate::span::Span;
use crate::syntax::{Arm, Ident, RepeatKind, RuleBody, RuleDecl, SurfaceExpr};

/// Metadata for a built-in terminal provided by the `std` library.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct StdTerminal {
    pub module: &'static str,
    pub name: &'static str,
    pub pattern: &'static str,
    pub priority: u32,
}

/// Kind of built-in rule template provided by `std`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum StdTemplateKind {
    SepBy,
    SepByTrailing,
    Delim,
}

/// Built-in parameterized rule template in `std`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct StdTemplate {
    pub module: &'static str,
    pub name: &'static str,
    pub params: &'static [&'static str],
    pub kind: StdTemplateKind,
}

impl StdTemplate {
    /// Materialize this template as a `RuleDecl` AST for lowering/monomorphization.
    pub fn to_rule_decl(&self, span: Span) -> RuleDecl {
        let mk_ident = |s: &str| Ident {
            name: s.to_string(),
            span,
        };
        let params: Vec<Ident> = self.params.iter().map(|p| mk_ident(p)).collect();
        let body_expr = match self.kind {
            StdTemplateKind::SepBy => {
                // T (SEP T)*
                let t = SurfaceExpr::Ident {
                    name: mk_ident("T"),
                    args: Vec::new(),
                    span,
                };
                let sep = SurfaceExpr::Ident {
                    name: mk_ident("SEP"),
                    args: Vec::new(),
                    span,
                };
                let t2 = SurfaceExpr::Ident {
                    name: mk_ident("T"),
                    args: Vec::new(),
                    span,
                };
                let pair = SurfaceExpr::Group {
                    inner: Box::new(SurfaceExpr::Seq {
                        items: vec![sep, t2],
                        span,
                    }),
                    span,
                };
                let tail = SurfaceExpr::Repeat {
                    inner: Box::new(pair),
                    kind: RepeatKind::ZeroOrMore,
                    span,
                };
                SurfaceExpr::Seq {
                    items: vec![t, tail],
                    span,
                }
            }
            StdTemplateKind::SepByTrailing => {
                // T (SEP T)* SEP?
                let t = SurfaceExpr::Ident {
                    name: mk_ident("T"),
                    args: Vec::new(),
                    span,
                };
                let sep1 = SurfaceExpr::Ident {
                    name: mk_ident("SEP"),
                    args: Vec::new(),
                    span,
                };
                let t2 = SurfaceExpr::Ident {
                    name: mk_ident("T"),
                    args: Vec::new(),
                    span,
                };
                let pair = SurfaceExpr::Group {
                    inner: Box::new(SurfaceExpr::Seq {
                        items: vec![sep1, t2],
                        span,
                    }),
                    span,
                };
                let tail = SurfaceExpr::Repeat {
                    inner: Box::new(pair),
                    kind: RepeatKind::ZeroOrMore,
                    span,
                };
                let trailing = SurfaceExpr::Repeat {
                    inner: Box::new(SurfaceExpr::Ident {
                        name: mk_ident("SEP"),
                        args: Vec::new(),
                        span,
                    }),
                    kind: RepeatKind::Optional,
                    span,
                };
                SurfaceExpr::Seq {
                    items: vec![t, tail, trailing],
                    span,
                }
            }
            StdTemplateKind::Delim => {
                // OPEN T CLOSE
                let open = SurfaceExpr::Ident {
                    name: mk_ident("OPEN"),
                    args: Vec::new(),
                    span,
                };
                let t = SurfaceExpr::Ident {
                    name: mk_ident("T"),
                    args: Vec::new(),
                    span,
                };
                let close = SurfaceExpr::Ident {
                    name: mk_ident("CLOSE"),
                    args: Vec::new(),
                    span,
                };
                SurfaceExpr::Seq {
                    items: vec![open, t, close],
                    span,
                }
            }
        };

        RuleDecl {
            is_start: false,
            is_inline: true,
            name: mk_ident(self.name),
            params,
            body: RuleBody::Arms(vec![Arm {
                expr: body_expr,
                variant: None,
                disambig: None,
                span,
            }]),
            span,
        }
    }
}

pub mod ascii {
    use super::StdTerminal;

    pub const MODULE: &str = "std.ascii";

    pub const IDENT: StdTerminal = StdTerminal {
        module: MODULE,
        name: "IDENT",
        pattern: r"[a-zA-Z_][a-zA-Z0-9_]*",
        priority: 50,
    };

    pub const DIGITS: StdTerminal = StdTerminal {
        module: MODULE,
        name: "DIGITS",
        pattern: r"[0-9]+",
        priority: 50,
    };

    pub const HEX_DIGITS: StdTerminal = StdTerminal {
        module: MODULE,
        name: "HEX_DIGITS",
        pattern: r"[0-9a-fA-F]+",
        priority: 50,
    };

    pub const ALL: &[StdTerminal] = &[IDENT, DIGITS, HEX_DIGITS];
}

pub mod unicode {
    use super::StdTerminal;

    pub const MODULE: &str = "std.unicode";

    pub const XID_IDENT: StdTerminal = StdTerminal {
        module: MODULE,
        name: "XID_IDENT",
        pattern: r"[\p{XID_Start}_]\p{XID_Continue}*",
        priority: 50,
    };

    pub const ALL: &[StdTerminal] = &[XID_IDENT];
}

pub mod num {
    use super::StdTerminal;

    pub const MODULE: &str = "std.num";

    pub const UINT: StdTerminal = StdTerminal {
        module: MODULE,
        name: "UINT",
        pattern: r"0|[1-9][0-9]*",
        priority: 60,
    };

    pub const DECIMAL: StdTerminal = StdTerminal {
        module: MODULE,
        name: "DECIMAL",
        pattern: r"(?:0|[1-9][0-9]*)(?:\.[0-9]+)?(?:[eE][+-]?[0-9]+)?",
        priority: 50,
    };

    pub const HEX_INT: StdTerminal = StdTerminal {
        module: MODULE,
        name: "HEX_INT",
        pattern: r"0[xX][0-9a-fA-F]+",
        priority: 50,
    };

    pub const OCT_INT: StdTerminal = StdTerminal {
        module: MODULE,
        name: "OCT_INT",
        pattern: r"0[oO][0-7]+",
        priority: 50,
    };

    pub const BIN_INT: StdTerminal = StdTerminal {
        module: MODULE,
        name: "BIN_INT",
        pattern: r"0[bB][01]+",
        priority: 50,
    };

    pub const ALL: &[StdTerminal] = &[UINT, DECIMAL, HEX_INT, OCT_INT, BIN_INT];
}

pub mod ws {
    use super::StdTerminal;

    pub const MODULE: &str = "std.ws";

    pub const WHITESPACE: StdTerminal = StdTerminal {
        module: MODULE,
        name: "WHITESPACE",
        pattern: r"[ \t\n\r]+",
        priority: 50,
    };

    pub const HORIZONTAL: StdTerminal = StdTerminal {
        module: MODULE,
        name: "HORIZONTAL",
        pattern: r"[ \t]+",
        priority: 60,
    };

    pub const NEWLINE: StdTerminal = StdTerminal {
        module: MODULE,
        name: "NEWLINE",
        pattern: r"\r?\n",
        priority: 50,
    };

    pub const ALL: &[StdTerminal] = &[WHITESPACE, HORIZONTAL, NEWLINE];
}

pub mod comment {
    use super::StdTerminal;

    pub const MODULE: &str = "std.comment";

    pub const C_LINE: StdTerminal = StdTerminal {
        module: MODULE,
        name: "C_LINE",
        pattern: r"\/\/[^\r\n]*",
        priority: 50,
    };

    pub const C_BLOCK: StdTerminal = StdTerminal {
        module: MODULE,
        name: "C_BLOCK",
        pattern: r"\/\*[^*]*(?:\*+[^*\/][^*]*)*\*+\/",
        priority: 50,
    };

    pub const HASH_LINE: StdTerminal = StdTerminal {
        module: MODULE,
        name: "HASH_LINE",
        pattern: r"#[^\r\n]*",
        priority: 50,
    };

    pub const ALL: &[StdTerminal] = &[C_LINE, C_BLOCK, HASH_LINE];
}

pub mod string {
    use super::StdTerminal;

    pub const MODULE: &str = "std.string";

    pub const DOUBLE_QUOTED: StdTerminal = StdTerminal {
        module: MODULE,
        name: "DOUBLE_QUOTED",
        pattern: r#""(?:[^"\\]|\\[\s\S])*""#,
        priority: 50,
    };

    pub const SINGLE_QUOTED: StdTerminal = StdTerminal {
        module: MODULE,
        name: "SINGLE_QUOTED",
        pattern: r"'(?:[^'\\]|\\[\s\S])*'",
        priority: 50,
    };

    pub const ALL: &[StdTerminal] = &[DOUBLE_QUOTED, SINGLE_QUOTED];
}

pub mod json {
    use super::StdTerminal;

    pub const MODULE: &str = "std.json";

    pub const NUMBER: StdTerminal = StdTerminal {
        module: MODULE,
        name: "NUMBER",
        pattern: r"-?(?:0|[1-9][0-9]*)(?:\.[0-9]+)?(?:[eE][+-]?[0-9]+)?",
        priority: 50,
    };

    pub const STRING: StdTerminal = StdTerminal {
        module: MODULE,
        name: "STRING",
        pattern: r#""(?:[^"\\\x00-\x1f]|\\(?:["\\/bfnrt]|u[0-9a-fA-F]{4}))*""#,
        priority: 50,
    };

    pub const WHITESPACE: StdTerminal = StdTerminal {
        module: MODULE,
        name: "WHITESPACE",
        pattern: r"[ \t\n\r]+",
        priority: 50,
    };

    pub const ALL: &[StdTerminal] = &[NUMBER, STRING, WHITESPACE];
}

pub const SEP_BY: StdTemplate = StdTemplate {
    module: "std",
    name: "sep_by",
    params: &["T", "SEP"],
    kind: StdTemplateKind::SepBy,
};

pub const SEP_BY_TRAILING: StdTemplate = StdTemplate {
    module: "std",
    name: "sep_by_trailing",
    params: &["T", "SEP"],
    kind: StdTemplateKind::SepByTrailing,
};

pub const DELIM: StdTemplate = StdTemplate {
    module: "std",
    name: "delim",
    params: &["OPEN", "T", "CLOSE"],
    kind: StdTemplateKind::Delim,
};

pub const TEMPLATES: &[StdTemplate] = &[SEP_BY, SEP_BY_TRAILING, DELIM];

pub const TERMINAL_MODULES: &[&str] = &[
    ascii::MODULE,
    unicode::MODULE,
    num::MODULE,
    ws::MODULE,
    comment::MODULE,
    string::MODULE,
    json::MODULE,
];

/// Return all terminals belonging to a `std.*` module (e.g. `"std.num"`).
pub fn lookup_module_terminals(module: &str) -> Option<&'static [StdTerminal]> {
    match module {
        ascii::MODULE => Some(ascii::ALL),
        unicode::MODULE => Some(unicode::ALL),
        num::MODULE => Some(num::ALL),
        ws::MODULE => Some(ws::ALL),
        comment::MODULE => Some(comment::ALL),
        string::MODULE => Some(string::ALL),
        json::MODULE => Some(json::ALL),
        _ => None,
    }
}

/// Look up a specific terminal inside a `std.*` module.
pub fn lookup_terminal(module: &str, name: &str) -> Option<StdTerminal> {
    lookup_module_terminals(module)?
        .iter()
        .copied()
        .find(|t| t.name == name)
}

/// Look up a `std` rule template by name (e.g. `"sep_by"`, `"sep_by_trailing"`, `"delim"`).
pub fn lookup_template(name: &str) -> Option<StdTemplate> {
    TEMPLATES.iter().copied().find(|t| t.name == name)
}

/// Return all built-in `std` rule templates.
pub fn all_templates() -> &'static [StdTemplate] {
    TEMPLATES
}

/// Return true if `module` is a known `std` module (`"std"` or `"std.<submod>"`).
pub fn is_std_module(module: &str) -> bool {
    module == "std" || lookup_module_terminals(module).is_some()
}

/// Suggest the `std` module path if `name` matches a unique built-in terminal or template.
pub fn suggest_std_import(name: &str) -> Option<String> {
    if let Some(t) = lookup_template(name) {
        return Some(format!("std.{}", t.name));
    }
    for module in TERMINAL_MODULES {
        if lookup_terminal(module, name).is_some() {
            return Some(format!("{module}.{name}"));
        }
    }
    None
}

#[cfg(test)]
mod tests {
    use super::*;
    use regex::Regex;
    use regex_automata::dfa::dense::DFA;
    use regex_syntax::Parser as SyntaxParser;

    fn anchored(pattern: &str) -> Regex {
        Regex::new(&format!(r"\A(?:{pattern})\z")).expect("valid regex")
    }

    #[test]
    fn all_stdlib_patterns_parse_and_compile_to_dfa() {
        for module in TERMINAL_MODULES {
            let terms = lookup_module_terminals(module).expect("module exists");
            for term in terms {
                SyntaxParser::new().parse(term.pattern).unwrap_or_else(|e| {
                    panic!("{}.{}: regex-syntax failed: {e}", module, term.name)
                });
                Regex::new(term.pattern)
                    .unwrap_or_else(|e| panic!("{}.{}: regex failed: {e}", module, term.name));
                DFA::new(term.pattern).unwrap_or_else(|e| {
                    panic!("{}.{}: regex-automata DFA failed: {e}", module, term.name)
                });
            }
        }
    }

    #[test]
    fn num_module_is_unsigned_only_and_lexes_2_minus_3_as_three_tokens() {
        let uint = anchored(num::UINT.pattern);
        let dec = anchored(num::DECIMAL.pattern);
        let hex = anchored(num::HEX_INT.pattern);
        let oct = anchored(num::OCT_INT.pattern);
        let bin = anchored(num::BIN_INT.pattern);

        assert!(uint.is_match("0"));
        assert!(uint.is_match("42"));
        assert!(!uint.is_match("01"));
        assert!(!uint.is_match("-3"));

        assert!(dec.is_match("0"));
        assert!(dec.is_match("42.5"));
        assert!(dec.is_match("1e-3"));
        assert!(dec.is_match("10E+2"));
        assert!(!dec.is_match("-3"));
        assert!(!dec.is_match("-3.14"));

        assert!(hex.is_match("0xdeadBEEF"));
        assert!(oct.is_match("0o755"));
        assert!(bin.is_match("0b10101"));

        // Verify unanchored matching on "2-3" using maximal munch simulation:
        // neither UINT nor DECIMAL starts at "-3", so "2-3" lexes as "2", "-", "3".
        let dec_find = Regex::new(&format!(r"\A(?:{})", num::DECIMAL.pattern)).unwrap();
        let uint_find = Regex::new(&format!(r"\A(?:{})", num::UINT.pattern)).unwrap();
        let input = "2-3";
        let m1 = uint_find.find(input).expect("matches 2");
        assert_eq!(m1.as_str(), "2");
        let rest = &input[m1.end()..];
        assert!(uint_find.find(rest).is_none());
        assert!(dec_find.find(rest).is_none());
        assert!(rest.starts_with('-'));
        let m3 = uint_find.find(&rest[1..]).expect("matches 3");
        assert_eq!(m3.as_str(), "3");
    }

    #[test]
    fn comment_c_block_is_maximal_munch_safe_without_lazy_star() {
        assert!(!comment::C_BLOCK.pattern.contains("*?"));
        let c_block = Regex::new(comment::C_BLOCK.pattern).unwrap();

        let input = "/* a */ b /* c */";
        let matches: Vec<&str> = c_block.find_iter(input).map(|m| m.as_str()).collect();
        assert_eq!(matches, vec!["/* a */", "/* c */"]);

        let anchored_block = anchored(comment::C_BLOCK.pattern);
        assert!(anchored_block.is_match("/**/"));
        assert!(anchored_block.is_match("/***/"));
        assert!(anchored_block.is_match("/* * / */"));
        assert!(anchored_block.is_match("/* a ** b */"));
        assert!(anchored_block.is_match("/* a **/"));
        assert!(anchored_block.is_match("/*/**/"));
        assert!(anchored_block.is_match("/*\nmulti\nline\n*/"));
        assert!(!anchored_block.is_match("/*/"));
        assert!(!anchored_block.is_match("/* unclosed"));

        let c_line = anchored(comment::C_LINE.pattern);
        assert!(c_line.is_match("// hello"));
        assert!(!c_line.is_match("// hello\nworld"));

        let hash_line = anchored(comment::HASH_LINE.pattern);
        assert!(hash_line.is_match("# comment"));
        assert!(!hash_line.is_match("# comment\n"));
    }

    #[test]
    fn ascii_unicode_ws_string_and_json_match_expected_inputs() {
        let ident = anchored(ascii::IDENT.pattern);
        assert!(ident.is_match("_foo9"));
        assert!(!ident.is_match("9foo"));
        assert!(!ident.is_match("αβ"));

        let xid = anchored(unicode::XID_IDENT.pattern);
        assert!(xid.is_match("αβ_1"));
        assert!(xid.is_match("_hello"));
        assert!(!xid.is_match("1abc"));

        let digits = anchored(ascii::DIGITS.pattern);
        assert!(digits.is_match("007"));
        let hex_digits = anchored(ascii::HEX_DIGITS.pattern);
        assert!(hex_digits.is_match("09aF"));

        let ws_all = anchored(ws::WHITESPACE.pattern);
        let ws_horiz = anchored(ws::HORIZONTAL.pattern);
        let ws_nl = anchored(ws::NEWLINE.pattern);
        assert!(ws_all.is_match(" \t\r\n"));
        assert!(ws_horiz.is_match(" \t"));
        assert!(!ws_horiz.is_match("\n"));
        assert!(ws_nl.is_match("\n"));
        assert!(ws_nl.is_match("\r\n"));

        let dq = anchored(string::DOUBLE_QUOTED.pattern);
        let sq = anchored(string::SINGLE_QUOTED.pattern);
        assert!(dq.is_match(r#""hello \"world\" \\ \n""#));
        assert!(sq.is_match(r"'it\'s \\ ok'"));

        let j_num = anchored(json::NUMBER.pattern);
        let j_str = anchored(json::STRING.pattern);
        let j_ws = anchored(json::WHITESPACE.pattern);
        assert!(j_num.is_match("-0"));
        assert!(j_num.is_match("-12.34e+5"));
        assert!(!j_num.is_match("01"));
        assert!(j_str.is_match(r#""abc\/\"\\\b\f\n\r\t\u00Af""#));
        assert!(!j_str.is_match("\"\x01\""));
        assert!(!j_str.is_match("\"bad\nline\""));
        assert!(j_ws.is_match(" \n\t\r"));
    }

    #[test]
    fn template_lookup_and_ast_construction() {
        assert!(lookup_template("sep_by").is_some());
        assert!(lookup_template("sep_by_trailing").is_some());
        assert!(lookup_template("delim").is_some());
        assert!(lookup_template("missing").is_none());

        let sep = SEP_BY.to_rule_decl(Span::dummy());
        assert!(sep.is_inline);
        assert_eq!(sep.params.len(), 2);
        assert_eq!(sep.params[0].name, "T");
        assert_eq!(sep.params[1].name, "SEP");

        let delim = DELIM.to_rule_decl(Span::dummy());
        assert!(delim.is_inline);
        assert_eq!(delim.params.len(), 3);
    }
}
