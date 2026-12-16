pub mod ast;
pub mod fmt;
pub mod lexer;
pub mod parser;

pub use ast::*;

use crate::arena::FileId;
use crate::diagnostic::Diagnostics;

pub fn parse_grammar(file: FileId, source: &str) -> Result<GrammarFile, Diagnostics> {
    let tokens = lexer::lex(file, source)?;
    parser::parse(file, source, &tokens)
}

pub fn format_grammar(source: &str, width: usize) -> Result<String, Diagnostics> {
    fmt::format(source, width)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::span::SourceMap;

    #[test]
    fn public_entrypoints_round_trip_full_v2_grammar() {
        let src = r#"
// Mini language grammar in ehwaz v2
use std.{IDENT, NUMBER, WHITESPACE}
use "extra.ehwaz"

skip WHITESPACE, /\/\/[^\n]*/
trivia /\/\*[\s\S]*?\*\//

fragment DIGIT = /[0-9]/
HEX = /0[xX][0-9a-fA-F]+/
EQ  = "="

sep_by<T, SEP> = T (SEP T)*

start program = stmts:stmt* -> Program

stmt = "let" name:IDENT (":" ty:IDENT)? ("=" value:expr)? ";" -> LetStmt
     | value:expr ";"                                        -> ExprStmt

expr = NUMBER        -> Lit
     | IDENT         -> Var
     | "(" expr ")"  -> Group
     > prefix
       "-" rhs:expr  -> Neg
     > left
       left:expr "*" right:expr -> Mul
     | left:expr "/" right:expr -> Div
     > left
       left:expr "+" right:expr -> Add
     | left:expr "-" right:expr -> Sub
     > right
       left:expr "^" right:expr -> Pow
"#;

        let mut sm = SourceMap::new();
        let file = sm.add_file("mini.ehwaz", src);
        let ast = parse_grammar(file, src).expect("should parse full v2 grammar");
        assert_eq!(ast.items.len(), 11);

        // Verify all lexed regex patterns are valid for regex-syntax.
        for item in &ast.items {
            match item {
                Item::Terminal(t) => {
                    if let TerminalValue::Regex { pattern, .. } = &t.value {
                        regex_syntax::Parser::new()
                            .parse(pattern)
                            .unwrap_or_else(|e| panic!("invalid regex `{pattern}`: {e}"));
                    }
                }
                Item::Channel(c) => {
                    for target in &c.targets {
                        if let ChannelTarget::Regex { pattern, .. } = target {
                            regex_syntax::Parser::new()
                                .parse(pattern)
                                .unwrap_or_else(|e| panic!("invalid regex `{pattern}`: {e}"));
                        }
                    }
                }
                _ => {}
            }
        }

        let formatted = format_grammar(src, 100).expect("format should succeed");
        let reformatted = format_grammar(&formatted, 100).expect("reformat should succeed");
        assert_eq!(formatted, reformatted);
    }

    #[test]
    fn diagnostic_renders_cleanly_with_sourcemap() {
        let bad = "foo = \"unterminated";
        let mut sm = SourceMap::new();
        let file = sm.add_file("bad.ehwaz", bad);
        let diags = parse_grammar(file, bad).expect_err("should fail");
        let rendered = diags.render_human(&sm, false);
        assert!(rendered.contains("unterminated string literal"));
        assert!(rendered.contains("bad.ehwaz:1:"));
    }
}
