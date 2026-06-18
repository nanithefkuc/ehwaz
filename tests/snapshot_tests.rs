use ehwaz::canonical::canonicalizer::Canonicalizer;
use ehwaz::lexer::lexer::Lexer;
use ehwaz::parser::parser::Parser;
use insta::{assert_debug_snapshot, assert_snapshot};
use serde_json::json;

#[test]
fn lexer_token_stream_snapshot() {
    let source = "%grammar Demo\nexpr = NUMBER\nNUMBER = /[0-9]+/\n";
    let tokens = Lexer::new(source).lex().expect("lex failed");
    let compact: Vec<(String, String, usize, usize)> = tokens
        .into_iter()
        .map(|t| (format!("{:?}", t.kind), t.text, t.span.start, t.span.end))
        .collect();

    assert_debug_snapshot!(compact, @r#"
[
    (
        "Directive",
        "%grammar",
        0,
        8,
    ),
    (
        "UpperIdent",
        "Demo",
        9,
        13,
    ),
    (
        "Semi",
        "",
        14,
        14,
    ),
    (
        "Ident",
        "expr",
        14,
        18,
    ),
    (
        "Equals",
        "=",
        19,
        20,
    ),
    (
        "UpperIdent",
        "NUMBER",
        21,
        27,
    ),
    (
        "Semi",
        "",
        28,
        28,
    ),
    (
        "UpperIdent",
        "NUMBER",
        28,
        34,
    ),
    (
        "Equals",
        "=",
        35,
        36,
    ),
    (
        "Regex",
        "[0-9]+",
        37,
        45,
    ),
    (
        "Semi",
        "",
        46,
        46,
    ),
    (
        "Eof",
        "",
        46,
        46,
    ),
]
"#);
}

#[test]
fn canonical_ir_snapshot_redacted() {
    let source = "%grammar Demo; %start expr; expr = NUMBER; NUMBER = /[0-9]+/;";
    let surface = Parser::new().parse(source).expect("parse failed");
    let ir = Canonicalizer::new("demo.ehwaz", source)
        .canonicalize(surface)
        .expect("canonicalize failed");

    let summary = json!({
        "grammar": {
            "name": ir.grammar.name,
            "start_rule": ir.grammar.start_rule,
        },
        "terminals": ir.lexicon.terminals.iter().map(|t| json!({
            "id": t.id,
            "kind": t.kind,
            "name": t.name,
            "value": t.value,
            "pattern": t.pattern,
            "skip": t.skip,
            "anonymous": t.anonymous,
        })).collect::<Vec<_>>(),
        "rules": ir.syntax.rules.iter().map(|r| json!({
            "id": r.id,
            "name": r.name,
            "expr_kind": r.expr.kind,
            "expr_ref": r.expr.ref_id,
            "expr_annotation": r.expr.annotation,
        })).collect::<Vec<_>>(),
    });

    let summary_json = serde_json::to_string_pretty(&summary).expect("serialize summary");
    assert_snapshot!(summary_json, @r#"
{
  "grammar": {
    "name": "Demo",
    "start_rule": "rule:Demo.expr"
  },
  "rules": [
    {
      "expr_annotation": null,
      "expr_kind": "terminal",
      "expr_ref": "term:Demo.NUMBER",
      "id": "rule:Demo.expr",
      "name": "expr"
    }
  ],
  "terminals": [
    {
      "anonymous": false,
      "id": "term:Demo.NUMBER",
      "kind": "regex",
      "name": "NUMBER",
      "pattern": "[0-9]+",
      "skip": false,
      "value": null
    }
  ]
}
"#);
}
