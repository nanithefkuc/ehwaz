use std::fs;
use std::path::Path;
use std::process::Command;

use ehwaz::{
    CompiledGrammar, EngineKind, EnginePlan, FsSourceProvider, MemorySourceProvider,
    RecoveryOptions, compile_source, emit_rust, format_sexpr, format_source, parse_source,
    parse_source_recovering,
};

fn compile_all_five(
    grammar_src: &str,
) -> (
    CompiledGrammar,
    CompiledGrammar,
    CompiledGrammar,
    CompiledGrammar,
    CompiledGrammar,
) {
    let provider = MemorySourceProvider::new();
    let ll = compile_source("test", "test.ehwaz", grammar_src, EngineKind::Ll, &provider)
        .unwrap_or_else(|(sm, d)| panic!("LL compile failed:\n{}", d.render_human(&sm, false)));
    let lr = compile_source(
        "test",
        "test.ehwaz",
        grammar_src,
        EngineKind::Lalr,
        &provider,
    )
    .unwrap_or_else(|(sm, d)| panic!("LALR compile failed:\n{}", d.render_human(&sm, false)));
    let ielr = compile_source(
        "test",
        "test.ehwaz",
        grammar_src,
        EngineKind::Ielr,
        &provider,
    )
    .unwrap_or_else(|(sm, d)| panic!("IELR compile failed:\n{}", d.render_human(&sm, false)));
    let glr = compile_source(
        "test",
        "test.ehwaz",
        grammar_src,
        EngineKind::Glr,
        &provider,
    )
    .unwrap_or_else(|(sm, d)| panic!("GLR compile failed:\n{}", d.render_human(&sm, false)));
    let packrat = compile_source(
        "test",
        "test.ehwaz",
        grammar_src,
        EngineKind::Packrat,
        &provider,
    )
    .unwrap_or_else(|(sm, d)| panic!("Packrat compile failed:\n{}", d.render_human(&sm, false)));
    (ll, lr, ielr, glr, packrat)
}

fn compile_pair(grammar_src: &str) -> (CompiledGrammar, CompiledGrammar) {
    let (ll, lr, _, _, _) = compile_all_five(grammar_src);
    (ll, lr)
}

fn compile_and_run_rust(generated_rs: &str, driver_rs: &str) -> String {
    let dir = tempfile::tempdir().expect("create tempdir");
    let parser_path = dir.path().join("parser.rs");
    let main_path = dir.path().join("main.rs");
    let rlib_path = dir.path().join("libparser.rlib");
    let bin_path = dir.path().join("test_bin");

    fs::write(&parser_path, generated_rs).expect("write parser.rs");
    fs::write(&main_path, format!("mod parser;\n\n{driver_rs}")).expect("write main.rs");

    let lib_out = Command::new("rustc")
        .arg("--edition")
        .arg("2024")
        .arg("--crate-type")
        .arg("lib")
        .arg("-D")
        .arg("warnings")
        .arg(&parser_path)
        .arg("-o")
        .arg(&rlib_path)
        .output()
        .expect("invoke rustc lib");
    assert!(
        lib_out.status.success(),
        "rustc --crate-type lib failed:\n{}",
        String::from_utf8_lossy(&lib_out.stderr)
    );
    assert!(
        lib_out.stderr.is_empty(),
        "unexpected rustc lib stderr:\n{}",
        String::from_utf8_lossy(&lib_out.stderr)
    );

    let bin_out = Command::new("rustc")
        .arg("--edition")
        .arg("2024")
        .arg("-D")
        .arg("warnings")
        .arg(&main_path)
        .arg("-o")
        .arg(&bin_path)
        .output()
        .expect("invoke rustc bin");
    assert!(
        bin_out.status.success(),
        "rustc bin failed:\n{}",
        String::from_utf8_lossy(&bin_out.stderr)
    );
    assert!(
        bin_out.stderr.is_empty(),
        "unexpected rustc bin stderr:\n{}",
        String::from_utf8_lossy(&bin_out.stderr)
    );

    let run_out = Command::new(&bin_path).output().expect("run test_bin");
    assert!(
        run_out.status.success(),
        "test_bin failed:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&run_out.stdout),
        String::from_utf8_lossy(&run_out.stderr)
    );
    String::from_utf8(run_out.stdout).expect("utf-8 stdout")
}

fn rust_escape(s: &str) -> String {
    let mut out = String::with_capacity(s.len() + 2);
    out.push('"');
    for ch in s.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c => out.push(c),
        }
    }
    out.push('"');
    out
}

fn assert_four_way_equal(
    grammar_src: &str,
    accept_samples: &[&str],
    reject_samples: &[&str],
    recover_sample: Option<&str>,
    extra_driver_checks: &str,
) -> Vec<String> {
    let (ll, lr, ielr, glr, packrat) = compile_all_five(grammar_src);
    let engines = [
        ("LL", &ll),
        ("LALR", &lr),
        ("IELR", &ielr),
        ("GLR", &glr),
        ("Packrat", &packrat),
    ];

    let mut expected_sexprs = Vec::with_capacity(accept_samples.len());
    for &sample in accept_samples {
        let ll_tree =
            parse_source(&ll, sample).unwrap_or_else(|e| panic!("LL failed on `{sample}`: {e}"));
        let ll_sexpr = format_sexpr(&ll_tree, &ll.hir, &ll.schema);
        for &(label, compiled) in &engines[1..] {
            let tree = parse_source(compiled, sample)
                .unwrap_or_else(|e| panic!("{label} failed on `{sample}`: {e}"));
            let sexpr = format_sexpr(&tree, &compiled.hir, &compiled.schema);
            assert_eq!(
                ll_sexpr, sexpr,
                "LL vs {label} interpreter mismatch on `{sample}`"
            );
        }
        expected_sexprs.push(ll_sexpr);
    }

    for &sample in reject_samples {
        for &(label, compiled) in &engines {
            parse_source(compiled, sample)
                .expect_err(&format!("{label} interpreter should reject `{sample}`"));
        }
    }

    if let Some(bad) = recover_sample {
        for &(label, compiled) in &engines {
            let rep = parse_source_recovering(compiled, bad, RecoveryOptions::default());
            assert!(
                !rep.errors.is_empty(),
                "{label} recover should record errors on `{bad}`"
            );
        }
    }

    let mut driver = String::from("fn main() {\n    use parser::*;\n");
    for (idx, (&sample, exp)) in accept_samples.iter().zip(&expected_sexprs).enumerate() {
        let s_lit = rust_escape(sample);
        let e_lit = rust_escape(exp);
        driver.push_str(&format!(
            "    let parsed_{idx} = parse({s_lit}).expect(\"valid sample {idx}\");\n    assert_eq!(parsed_{idx}.tree().format_sexpr(), {e_lit});\n"
        ));
    }
    for (idx, &sample) in reject_samples.iter().enumerate() {
        let s_lit = rust_escape(sample);
        driver.push_str(&format!(
            "    assert!(parse({s_lit}).is_err(), \"should reject bad sample {idx}\");\n"
        ));
    }
    if let Some(bad) = recover_sample {
        let b_lit = rust_escape(bad);
        driver.push_str(&format!(
            "    let rep = parse_recovering({b_lit}, RecoveryOptions::default());\n    assert!(!rep.errors.is_empty());\n    assert!(!rep.tree().nodes.is_empty());\n"
        ));
    }
    driver.push_str(extra_driver_checks);
    driver.push_str("\n    println!(\"ok\");\n}\n");

    for &(label, compiled) in &engines {
        let rs =
            emit_rust(compiled).unwrap_or_else(|d| panic!("emit Rust failed for {label}: {d:?}"));
        assert_eq!(
            compile_and_run_rust(&rs, &driver).trim(),
            "ok",
            "generated Rust driver failed for {label}"
        );
    }

    expected_sexprs
}

#[test]
fn conformance_full_operator_precedence_matrix_and_borrowed_ast() {
    let grammar = r#"
use std.ascii.IDENT
use std.num.UINT
use std.ws.WHITESPACE
use std.comment.C_BLOCK

skip WHITESPACE
trivia C_BLOCK

start program = stmts:stmt*

stmt = "let" name:IDENT "=" value:expr ";" -> Let
     | value:expr ";"                     -> Expr

expr = UINT                               -> Int
     | IDENT                              -> Var
     | "(" inner:expr ")"                 -> Paren
     > postfix
       callee:expr "(" (args:expr ("," args:expr)*)? ")" -> Call
     | arr:expr "[" idx:expr "]"          -> Index
     > right
       lhs:expr "^" rhs:expr              -> Pow
     > prefix
       "-" operand:expr                   -> Neg
     > left
       lhs:expr "*" rhs:expr              -> Mul
     | lhs:expr "/" rhs:expr              -> Div
     > left
       lhs:expr "+" rhs:expr              -> Add
     | lhs:expr "-" rhs:expr              -> Sub
     > nonassoc
       lhs:expr "<" rhs:expr              -> Lt
     | lhs:expr "<=" rhs:expr             -> Le
     > right
       cond:expr "?" then_val:expr ":" else_val:expr -> Ternary
"#;

    let valid = [
        "2 + 3 * 4;",
        "2 * 3 + 4;",
        "2 - 3 - 4;",
        "2 ^ 3 ^ 4;",
        "-2 ^ 2;",
        "2 ^ -3;",
        "-2 ^ -3 ^ 4;",
        "(a < b) < c;",
        "f()();",
        "f(a, b)[i];",
        "a ? b : c ? d : e;",
        "2-3;",
        "letter + 1;",
        "let letter = 2-3;",
    ];
    let invalid = ["a < b < c;", "a < b <= c;", "1 + * 2;", "let + 1;"];

    let ast_checks = r#"
    let parsed_ast = parse("let x = -2^2; 2-3; a ? b : c ? d : e;").expect("ast check");
    let prog = parsed_ast.root();
    let stmts: Vec<_> = prog.stmts().collect();
    assert_eq!(stmts.len(), 3);
    match stmts[0].kind() {
        StmtKind::Let(let_s) => {
            assert_eq!(let_s.name(), "x");
            match let_s.value().kind() {
                ExprKind::Neg(neg) => match neg.operand().kind() {
                    ExprKind::Pow(pow) => {
                        assert_eq!(pow.lhs().text(), "2");
                        assert_eq!(pow.rhs().text(), "2");
                    }
                    other => panic!("expected Pow under Neg, got {other:?}"),
                },
                other => panic!("expected Neg, got {other:?}"),
            }
        }
        other => panic!("expected Let, got {other:?}"),
    }
    match stmts[1].kind() {
        StmtKind::Expr(e) => {
            assert_eq!(e.value().text(), "2-3");
            let non_trivia: Vec<_> = parsed_ast.tree().tokens.iter().map(|t| t.kind).collect();
            assert!(non_trivia.contains(&TokenKind::Uint));
        }
        other => panic!("expected Expr, got {other:?}"),
    }
    match stmts[2].kind() {
        StmtKind::Expr(e) => match e.value().kind() {
            ExprKind::Ternary(t) => {
                assert_eq!(t.cond().text(), "a");
                assert_eq!(t.then_val().text(), "b");
                assert!(matches!(t.else_val().kind(), ExprKind::Ternary(_)));
            }
            other => panic!("expected Ternary, got {other:?}"),
        },
        other => panic!("expected Expr, got {other:?}"),
    }
    // Check 2-3 token count (UINT, "-", UINT, ";")
    let two_minus_three = parse("2-3;").expect("2-3 parses");
    assert_eq!(two_minus_three.tree().tokens.len(), 4);
"#;

    let sexprs = assert_four_way_equal(grammar, &valid, &invalid, Some("1 + * 2;"), ast_checks);

    // Explicit sanity checks on precedence/associativity shapes.
    assert_eq!(
        sexprs[0],
        "(Program stmts=(StmtExpr value=(ExprAdd lhs=(ExprInt \"2\") \"+\" rhs=(ExprMul lhs=(ExprInt \"3\") \"*\" rhs=(ExprInt \"4\"))) \";\"))"
    );
    assert_eq!(
        sexprs[2],
        "(Program stmts=(StmtExpr value=(ExprSub lhs=(ExprSub lhs=(ExprInt \"2\") \"-\" rhs=(ExprInt \"3\")) \"-\" rhs=(ExprInt \"4\")) \";\"))"
    );
    assert_eq!(
        sexprs[3],
        "(Program stmts=(StmtExpr value=(ExprPow lhs=(ExprInt \"2\") \"^\" rhs=(ExprPow lhs=(ExprInt \"3\") \"^\" rhs=(ExprInt \"4\"))) \";\"))"
    );
    assert_eq!(
        sexprs[4],
        "(Program stmts=(StmtExpr value=(ExprNeg \"-\" operand=(ExprPow lhs=(ExprInt \"2\") \"^\" rhs=(ExprInt \"2\"))) \";\"))"
    );
    assert_eq!(
        sexprs[5],
        "(Program stmts=(StmtExpr value=(ExprPow lhs=(ExprInt \"2\") \"^\" rhs=(ExprNeg \"-\" operand=(ExprInt \"3\"))) \";\"))"
    );
}

#[test]
fn conformance_language_delegating_inline_trivia_and_borrowed_ast() {
    let grammar = r#"
use std.ascii.IDENT
use std.num.UINT
use std.ws.WHITESPACE
use std.comment.C_BLOCK

skip WHITESPACE
trivia C_BLOCK

start program = stmts:stmt*

stmt = let_stmt            -> Let
     | return_stmt         -> Return
     | value:expr semi     -> ExprStmt

inline semi = ";"
inline type_ann = ":" ty:IDENT

let_stmt = "let" name:IDENT type_ann? ("=" value:expr)? semi
return_stmt = "return" value:expr? semi

expr = UINT                -> Lit
     | IDENT               -> Var
     > left
       lhs:expr "+" rhs:expr -> Add
"#;

    let sample = "/* lead */ let x: int = 1 + 2; /* mid */ return x; /* tail */";
    let (ll, lr) = compile_pair(grammar);
    let ll_tree = parse_source(&ll, sample).expect("LL parse");
    let lr_tree = parse_source(&lr, sample).expect("LR parse");

    let ll_trivia = ll_tree
        .tokens
        .iter()
        .enumerate()
        .filter(|(i, _)| ll_tree.trivia_mask[*i])
        .count();
    let lr_trivia = lr_tree
        .tokens
        .iter()
        .enumerate()
        .filter(|(i, _)| lr_tree.trivia_mask[*i])
        .count();
    assert_eq!(ll_trivia, 3);
    assert_eq!(lr_trivia, 3);

    let ast_checks = &format!(
        r#"
    let parsed_lang = parse({s_lit}).expect("language sample");
    let trivia_texts: Vec<&str> = parsed_lang
        .tree()
        .tokens
        .iter()
        .enumerate()
        .filter(|(i, _)| parsed_lang.tree().is_trivia(*i))
        .map(|(_, t)| t.text(parsed_lang.tree().source))
        .collect();
    assert_eq!(trivia_texts, vec!["/* lead */", "/* mid */", "/* tail */"]);
    let stmts: Vec<_> = parsed_lang.root().stmts().collect();
    assert_eq!(stmts.len(), 2);
    match stmts[0].kind() {{
        StmtKind::Let(let_s) => {{
            assert_eq!(let_s.name(), "x");
            assert_eq!(let_s.ty(), Some("int"));
            let val = let_s.value().expect("initializer present");
            assert!(matches!(val.kind(), ExprKind::Add(_)));
        }}
        other => panic!("expected zero-wrapper Let(LetStmt), got {{other:?}}"),
    }}
    match stmts[1].kind() {{
        StmtKind::Return(ret_s) => {{
            assert_eq!(ret_s.value().expect("ret val").text(), "x");
        }}
        other => panic!("expected Return(ReturnStmt), got {{other:?}}"),
    }}
"#,
        s_lit = rust_escape(sample)
    );

    assert_four_way_equal(
        grammar,
        &[sample, "let z; 42;"],
        &["let = 1;"],
        None,
        ast_checks,
    );
}

#[test]
fn conformance_inline_subset_four_way_equal() {
    let payload = r#"
const x = 42;
let y = "hello";
var z = 'world';
function add(a, b) { return a + b; }
function fib(n) { if (n <= 1) { return n; } return fib(n - 1) + fib(n - 2); }
function process(items) { let i = 0; let sum = 0; while (i < 100) { sum = sum + fib(5); i = i + 1; } return sum; }
const result = process(10);
"#;

    let js_grammar = r#"
use std.ascii.IDENT
use std.num.UINT
use std.ws.WHITESPACE
use std.comment.{C_LINE, C_BLOCK}
use std.string.{DOUBLE_QUOTED, SINGLE_QUOTED}

skip WHITESPACE, C_LINE, C_BLOCK

start program = items:stmt*

stmt = var_decl    -> VarDecl
     | fn_decl     -> FnDecl
     | if_stmt     -> IfStmt
     | while_stmt  -> WhileStmt
     | return_stmt -> ReturnStmt
     | block       -> BlockStmt
     | value:expr ";" -> ExprStmt

inline var_kw = "const" | "let" | "var"

var_decl = var_kw name:IDENT ("=" init:expr)? ";"
fn_decl = "function" name:IDENT "(" (params:IDENT ("," params:IDENT)*)? ")" body:block
if_stmt = "if" "(" cond:expr ")" then_body:block ("else" else_body:block)?
while_stmt = "while" "(" cond:expr ")" body:block
return_stmt = "return" value:expr? ";"
block = "{" stmts:stmt* "}"

expr = UINT                  -> Num
     | DOUBLE_QUOTED         -> DoubleStr
     | SINGLE_QUOTED         -> SingleStr
     | IDENT                 -> Var
     | "(" inner:expr ")"    -> Group
     > postfix
       callee:expr "(" (args:expr ("," args:expr)*)? ")" -> Call
     > prefix
       "-" operand:expr      -> Neg
     > left
       lhs:expr "*" rhs:expr -> Mul
     | lhs:expr "/" rhs:expr -> Div
     > left
       lhs:expr "+" rhs:expr -> Add
     | lhs:expr "-" rhs:expr -> Sub
     > nonassoc
       lhs:expr "<=" rhs:expr -> Le
     | lhs:expr "<" rhs:expr  -> Lt
     | lhs:expr ">=" rhs:expr -> Ge
     | lhs:expr ">" rhs:expr  -> Gt
     > right
       lhs:expr "=" rhs:expr  -> Assign
"#;

    let ast_checks = &format!(
        r#"
    let parsed_js = parse({p_lit}).expect("sample_payload.js parses");
    let items: Vec<_> = parsed_js.root().items().collect();
    assert_eq!(items.len(), 7);
    match items[0].kind() {{
        StmtKind::VarDecl(v) => {{
            assert_eq!(v.name(), "x");
            assert_eq!(v.init().expect("init").text(), "42");
        }}
        other => panic!("expected VarDecl, got {{other:?}}"),
    }}
    match items[4].kind() {{
        StmtKind::FnDecl(f) => {{
            assert_eq!(f.name(), "fib");
            let params: Vec<_> = f.params().collect();
            assert_eq!(params, vec!["n"]);
        }}
        other => panic!("expected FnDecl, got {{other:?}}"),
    }}
"#,
        p_lit = rust_escape(payload)
    );

    assert_four_way_equal(
        js_grammar,
        &[payload],
        &["const x = ;", "function f(a,) {}"],
        Some("const x = 1 + * 2; let y = 3;"),
        ast_checks,
    );
}

#[test]
fn conformance_ll2_guarded_cycle() {
    let grammar = r#"
use std.ascii.IDENT
use std.num.UINT
use std.ws.WHITESPACE

skip WHITESPACE

start program = stmts:stmt*

stmt = name:IDENT "=" value:term ";"          -> Assign
     | callee:IDENT "(" arg:term? ")" ";"     -> CallStmt
     | "{" inner:stmt* "}"                    -> Block

term = target:IDENT "(" nested:term ")"       -> Wrap
     | target:IDENT "=" val:UINT              -> InlineAssign
     | raw:UINT                               -> Int
     | raw:IDENT                              -> Var
"#;

    let valid = [
        "x = 1; log(y); { a = wrap(b = 2); inner(); }",
        "outer(f(k = 9));",
    ];
    assert_four_way_equal(grammar, &valid, &["x + 1;"], None, "");
}

#[test]
fn conformance_rust_identifier_hygiene_and_raw_sexpr_names() {
    let grammar = r#"
use std.ascii.IDENT
use std.num.UINT
use std.ws.WHITESPACE

skip WHITESPACE

start tree = items:type*

type = "fn" fn:IDENT "in" in:match ";"   -> Fn
     | "match" node:IDENT "=" match:UINT ";" -> Match

match = type:IDENT -> Type
      | Self:UINT  -> Self
"#;

    let sample = "fn foo in bar; match x = 42; fn baz in 7;";
    let ast_checks = r#"
    let parsed_kw = parse("fn foo in bar; match x = 42; fn baz in 7;").expect("keyword sample");
    let items: Vec<_> = parsed_kw.root().items().collect();
    assert_eq!(items.len(), 3);
    match items[0].kind() {
        TypeKind::Fn(f) => {
            assert_eq!(f.fn_(), "foo");
            match f.in_().kind() {
                MatchKind::Type(t) => assert_eq!(t.type_(), "bar"),
                other => panic!("expected MatchKind::Type, got {other:?}"),
            }
        }
        other => panic!("expected TypeKind::Fn, got {other:?}"),
    }
    match items[1].kind() {
        TypeKind::Match(m) => {
            assert_eq!(m.node_2(), "x");
            assert_eq!(m.match_(), "42");
        }
        other => panic!("expected TypeKind::Match, got {other:?}"),
    }
    match items[2].kind() {
        TypeKind::Fn(f) => match f.in_().kind() {
            MatchKind::Self_(s) => assert_eq!(s.self_(), "7"),
            other => panic!("expected MatchKind::Self_, got {other:?}"),
        },
        other => panic!("expected TypeKind::Fn, got {other:?}"),
    }
"#;

    let sexprs = assert_four_way_equal(grammar, &[sample], &["fn foo;"], None, ast_checks);
    assert!(sexprs[0].contains("(TypeFn \"fn\" fn=\"foo\" \"in\" in=(MatchType type=\"bar\")"));
    assert!(sexprs[0].contains("(TypeMatch \"match\" node=\"x\" \"=\" match=\"42\""));
    assert!(sexprs[0].contains("in=(MatchSelf Self=\"7\")"));
}

#[test]
fn conformance_formatter_alignment_wrapping_comments_idempotency_and_compile() {
    let messy = r#"
// Header comment
use std.ascii.IDENT; use std.num.UINT; use std.ws.WHITESPACE;
skip WHITESPACE
/* start rule */
start expr = a:IDENT -> Var | n:UINT -> Num
           | "(" first_long_field:expr "," second_long_field:expr "," third_long_field:expr ")" -> TripleTuple // trailing note
           > left lhs:expr "+" rhs:expr -> Add | lhs:expr "-" rhs:expr -> Sub;
"#;

    let wide = format_source(messy, 120).expect("format wide");
    assert_eq!(
        format_source(&wide, 120).expect("reformat wide"),
        wide,
        "wide formatting must be idempotent"
    );
    assert!(wide.contains("// Header comment"));
    assert!(wide.contains("/* start rule */"));
    assert!(wide.contains("// trailing note"));

    // Verify `->` column alignment across consecutive short arms `-> Var` and `-> Num`.
    let var_arrow_col = wide
        .lines()
        .find(|l| l.contains("-> Var"))
        .and_then(|l| l.find("->"))
        .expect("Var arrow line");
    let num_arrow_col = wide
        .lines()
        .find(|l| l.contains("-> Num"))
        .and_then(|l| l.find("->"))
        .expect("Num arrow line");
    assert_eq!(var_arrow_col, num_arrow_col, "arrows should align:\n{wide}");

    let narrow = format_source(messy, 50).expect("format narrow");
    assert_eq!(
        format_source(&narrow, 50).expect("reformat narrow"),
        narrow,
        "narrow formatting must be idempotent"
    );
    // Labels must never be split across `field:\nexpr`.
    assert!(!narrow.contains(":\n"));

    // Round-trip compilation after formatting produces identical trees.
    let provider = MemorySourceProvider::new();
    let orig_lr = compile_source("fmt_test", "orig.ehwaz", messy, EngineKind::Lalr, &provider)
        .expect("orig compiles");
    let fmt_lr = compile_source(
        "fmt_test",
        "fmt.ehwaz",
        &narrow,
        EngineKind::Lalr,
        &provider,
    )
    .expect("formatted compiles");
    let input = "(1, 2, x) + y";
    let t1 = format_sexpr(
        &parse_source(&orig_lr, input).unwrap(),
        &orig_lr.hir,
        &orig_lr.schema,
    );
    let t2 = format_sexpr(
        &parse_source(&fmt_lr, input).unwrap(),
        &fmt_lr.hir,
        &fmt_lr.schema,
    );
    assert_eq!(t1, t2);
}

#[test]
fn conformance_stress_large_lr_grammar_beyond_1000_states_and_prods() {
    use std::fmt::Write as _;

    let count = 550usize;
    let mut grammar = String::from("use std.ws.WHITESPACE\nskip WHITESPACE\n\nstart program = ");
    for i in 0..count {
        if i > 0 {
            grammar.push_str(" | ");
        }
        let _ = write!(grammar, "r_{i:04} -> Arm{i:04}");
    }
    grammar.push_str("\n\n");
    for i in 0..count {
        let _ = writeln!(
            grammar,
            "r_{i:04} = \"kw_{i:04}\" a:\"a_{i:04}\" b:\"b_{i:04}\""
        );
    }

    let provider = MemorySourceProvider::new();
    let lr = compile_source("big_lr", "big.ehwaz", &grammar, EngineKind::Lalr, &provider)
        .expect("large LR grammar compiles");
    match &lr.engine {
        EnginePlan::Lr(plan) => {
            assert!(
                plan.num_states > 1000,
                "expected > 1000 LR states, got {}",
                plan.num_states
            );
            assert!(
                plan.productions.len() > 1000,
                "expected > 1000 LR productions, got {}",
                plan.productions.len()
            );
        }
        other => panic!("expected Lr plan, got {other:?}"),
    }

    let sample_first = "kw_0000 a_0000 b_0000";
    let sample_last = "kw_0549 a_0549 b_0549";
    let exp_first = format_sexpr(
        &parse_source(&lr, sample_first).expect("interp first"),
        &lr.hir,
        &lr.schema,
    );
    let exp_last = format_sexpr(
        &parse_source(&lr, sample_last).expect("interp last"),
        &lr.hir,
        &lr.schema,
    );

    let lr_rs = emit_rust(&lr).expect("emit Rust for >1000-state LR grammar");
    let driver = format!(
        r#"
fn main() {{
    use parser::*;
    let p1 = parse("{sample_first}").expect("first arm");
    assert_eq!(p1.tree().format_sexpr(), {exp_first});
    let p2 = parse("{sample_last}").expect("last arm");
    assert_eq!(p2.tree().format_sexpr(), {exp_last});
    assert!(parse("kw_0000 a_0349 b_0000").is_err());
    println!("ok");
}}
"#,
        exp_first = rust_escape(&exp_first),
        exp_last = rust_escape(&exp_last),
    );
    assert_eq!(compile_and_run_rust(&lr_rs, &driver).trim(), "ok");
}

#[test]
fn conformance_mutual_left_recursion_ll_rejects_lalr_and_rust_parse() {
    let grammar = r#"
use std.ws.WHITESPACE
skip WHITESPACE

start s = root:a
a = left:b x:"x" -> Ax
  | y:"y"        -> Ay
b = left:a z:"z" -> Bz
  | w:"w"        -> Bw
"#;

    let provider = MemorySourceProvider::new();
    let (_sm, ll_diags) = compile_source("lrec", "lrec.ehwaz", grammar, EngineKind::Ll, &provider)
        .expect_err("LL must reject mutual left recursion");
    assert!(
        ll_diags.iter().any(|d| d.code == "E_LL_LEFT_RECURSION"),
        "expected E_LL_LEFT_RECURSION, got {:?}",
        ll_diags.iter().map(|d| d.code).collect::<Vec<_>>()
    );

    let lr = compile_source("lrec", "lrec.ehwaz", grammar, EngineKind::Lalr, &provider)
        .expect("LALR handles mutual left recursion");
    let sample = "w x z x";
    let interp_sexpr = format_sexpr(
        &parse_source(&lr, sample).expect("LALR interp parses"),
        &lr.hir,
        &lr.schema,
    );
    assert_eq!(
        interp_sexpr,
        "(S root=(AAx left=(BBz left=(AAx left=(BBw w=\"w\") x=\"x\") z=\"z\") x=\"x\"))"
    );

    let lr_rs = emit_rust(&lr).expect("emit mutual-left-rec LALR Rust");
    let driver = format!(
        r#"
fn main() {{
    use parser::*;
    let p = parse("w x z x").expect("Rust LALR parses");
    assert_eq!(p.tree().format_sexpr(), {exp});
    println!("ok");
}}
"#,
        exp = rust_escape(&interp_sexpr)
    );
    assert_eq!(compile_and_run_rust(&lr_rs, &driver).trim(), "ok");
}

#[test]
fn conformance_multibyte_utf8_lex_error_span_and_line_col() {
    let grammar = r#"
use std.num.UINT
use std.ws.WHITESPACE
skip WHITESPACE

start expr = val:UINT -> Num
           > left
             lhs:expr "+" rhs:expr -> Add
"#;

    let input = "1 + 🚀";
    let (ll, lr) = compile_pair(grammar);

    for (label, compiled) in [("LL", &ll), ("LR", &lr)] {
        let err = parse_source(compiled, input)
            .expect_err(&format!("{label} interpreter should fail on emoji"));
        assert_eq!(err.code, "E_LEX_UNEXPECTED");
        assert_eq!(err.start, 4, "{label} start byte");
        assert_eq!(err.end, 8, "{label} end byte (4-byte UTF-8 scalar)");
        assert_eq!(err.line_col(input), (1, 5), "{label} line_col");
    }

    let driver = r#"
fn main() {
    use parser::*;
    let input = "1 + 🚀";
    let err = parse(input).expect_err("generated parser should fail on emoji");
    assert_eq!(err.code, "E_LEX_UNEXPECTED");
    assert_eq!(err.start, 4);
    assert_eq!(err.end, 8);
    assert_eq!(&input[err.start as usize..err.end as usize], "🚀");
    assert_eq!(err.line_col(input), (1, 5));
    println!("ok");
}
"#;
    let ll_rs = emit_rust(&ll).expect("emit LL");
    let lr_rs = emit_rust(&lr).expect("emit LR");
    assert_eq!(compile_and_run_rust(&ll_rs, driver).trim(), "ok");
    assert_eq!(compile_and_run_rust(&lr_rs, driver).trim(), "ok");
}

#[test]
fn conformance_ielr_resolves_lr1_not_lalr1_and_emits_rust() {
    // Contextual declaration prefix grammar that requires LR(1) state splitting:
    // - Rejected by LL(4) (distinguishing delimiter appears after 5 tokens)
    // - Rejected by LALR(1) (shared RHS merges `target_a` and `target_b` lookaheads into R/R conflict)
    // - Accepted by IELR(1) with minimal split states
    let grammar = r#"
use std.ascii.IDENT
use std.num.UINT
use std.ws.WHITESPACE

skip WHITESPACE

start unit = items:item*

item = "pub" decl:pub_target ";" -> PubItem
     | "prv" decl:prv_target ";" -> PrvItem
     | "pub" decl:prv_target "!" -> PubAlt
     | "prv" decl:pub_target "?" -> PrvAlt

pub_target = "fn" name:IDENT "=" val:UINT
prv_target = "fn" name:IDENT "=" val:UINT
"#;

    let provider = MemorySourceProvider::new();
    let (_sm, lalr_diags) = compile_source(
        "ielr_only",
        "ielr_only.ehwaz",
        grammar,
        EngineKind::Lalr,
        &provider,
    )
    .expect_err("LALR(1) must reject LR(1)\\LALR(1) grammar");
    assert!(
        lalr_diags.iter().any(|d| d.code == "E_LR_CONFLICT"),
        "expected E_LR_CONFLICT, got {:?}",
        lalr_diags.iter().map(|d| d.code).collect::<Vec<_>>()
    );

    let ielr = compile_source(
        "ielr_only",
        "ielr_only.ehwaz",
        grammar,
        EngineKind::Ielr,
        &provider,
    )
    .expect("IELR(1) must compile LR(1)\\LALR(1) grammar");
    match &ielr.engine {
        EnginePlan::Lr(plan) => {
            assert_eq!(plan.kind, ehwaz::LrKind::Ielr);
            assert!(
                plan.num_states > plan.lr0_states,
                "expected split states, got num_states={} lr0_states={}",
                plan.num_states,
                plan.lr0_states
            );
        }
        other => panic!("expected Lr plan, got {other:?}"),
    }

    let sample = "pub fn alpha = 1; prv fn beta = 2; pub fn gamma = 3! prv fn delta = 4?";
    let interp_tree = parse_source(&ielr, sample).expect("IELR interpreter parses");
    let interp_sexpr = format_sexpr(&interp_tree, &ielr.hir, &ielr.schema);
    assert_eq!(
        interp_sexpr,
        "(Unit items=(ItemPubItem \"pub\" decl=(PubTarget \"fn\" name=\"alpha\" \"=\" val=\"1\") \";\") items=(ItemPrvItem \"prv\" decl=(PrvTarget \"fn\" name=\"beta\" \"=\" val=\"2\") \";\") items=(ItemPubAlt \"pub\" decl=(PrvTarget \"fn\" name=\"gamma\" \"=\" val=\"3\") \"!\") items=(ItemPrvAlt \"prv\" decl=(PubTarget \"fn\" name=\"delta\" \"=\" val=\"4\") \"?\"))"
    );

    parse_source(&ielr, "pub fn bad = 1?").expect_err("invalid delimiter for pub must fail");
    let rec_rep = parse_source_recovering(
        &ielr,
        "pub fn bad = ?; prv fn ok = 7;",
        RecoveryOptions::default(),
    );
    assert!(!rec_rep.errors.is_empty());

    let ielr_rs = emit_rust(&ielr).expect("emit Rust for IELR");
    let driver = format!(
        r#"
fn main() {{
    use parser::*;
    let parsed = parse({sample_lit}).expect("generated IELR Rust parser parses");
    assert_eq!(parsed.tree().format_sexpr(), {exp_lit});

    let items: Vec<_> = parsed.root().items().collect();
    assert_eq!(items.len(), 4);
    match items[0].kind() {{
        ItemKind::PubItem(p) => assert_eq!(p.decl().name(), "alpha"),
        other => panic!("expected PubItem, got {{other:?}}"),
    }}
    match items[1].kind() {{
        ItemKind::PrvItem(p) => assert_eq!(p.decl().val(), "2"),
        other => panic!("expected PrvItem, got {{other:?}}"),
    }}
    match items[2].kind() {{
        ItemKind::PubAlt(p) => assert_eq!(p.decl().name(), "gamma"),
        other => panic!("expected PubAlt, got {{other:?}}"),
    }}
    match items[3].kind() {{
        ItemKind::PrvAlt(p) => assert_eq!(p.decl().val(), "4"),
        other => panic!("expected PrvAlt, got {{other:?}}"),
    }}

    assert!(parse("pub fn bad = 1?").is_err());
    let rep = parse_recovering("pub fn bad = ?; prv fn ok = 7;", RecoveryOptions::default());
    assert!(rep.has_errors());
    let _ = rep.root().items().count();
    println!("ok");
}}
"#,
        sample_lit = rust_escape(sample),
        exp_lit = rust_escape(&interp_sexpr),
    );
    assert_eq!(compile_and_run_rust(&ielr_rs, &driver).trim(), "ok");
}

#[test]
fn conformance_typescript_unbounded_lookahead_glr_and_packrat() {
    let ts_grammar = r#"
use std.ascii.IDENT
use std.num.UINT
use std.ws.WHITESPACE

skip WHITESPACE

start program = stmts:stmt*

stmt = "let" name:IDENT (":" ty:type_expr)? "=" value:expr ";" -> LetStmt
     | value:expr ";"                                        -> ExprStmt

type_expr = base:IDENT ("<" args:type_expr ("," args:type_expr)* ">")?

expr = val:UINT                                                                                      -> Int
     | name:IDENT                                                                                    -> Var
     | "(" inner:expr ")"                                                                            -> Paren
     > postfix
       callee:expr "<" type_args:type_expr ("," type_args:type_expr)* ">" "(" (args:expr ("," args:expr)*)? ")" -> GenericCall
     | callee:expr "(" (args:expr ("," args:expr)*)? ")"                                             -> Call
     > left
       lhs:expr "+" rhs:expr                                                                         -> Add
     > nonassoc
       lhs:expr "<" rhs:expr                                                                         -> Lt
     > right
       lhs:expr "=" rhs:expr                                                                         -> Assign
     > prefix
       "(" (params:param ("," params:param)*)? ")" (":" ret:type_expr)? "=>" body:expr               -> Arrow

param = name:IDENT (":" ty:type_expr)?
"#;

    let provider = MemorySourceProvider::new();
    for engine in [EngineKind::Ll, EngineKind::Lalr, EngineKind::Ielr] {
        assert!(
            compile_source("ts", "ts.ehwaz", ts_grammar, engine, &provider).is_err(),
            "deterministic bounded-lookahead engine {engine:?} should reject unbounded TS grammar"
        );
    }

    let glr = compile_source("ts", "ts.ehwaz", ts_grammar, EngineKind::Glr, &provider)
        .unwrap_or_else(|(sm, d)| panic!("GLR compile failed:\n{}", d.render_human(&sm, false)));
    let packrat = compile_source("ts", "ts.ehwaz", ts_grammar, EngineKind::Packrat, &provider)
        .unwrap_or_else(|(sm, d)| {
            panic!("Packrat compile failed:\n{}", d.render_human(&sm, false))
        });

    let samples = [
        "let id = (x: Num, y: Num, z: Num): Num => x + y;",
        "let empty = () => 1;",
        "let grouped = (1 + 2);",
        "let res: Box<Item> = map<Key, Val>(1, (a) => a + 1);",
        "a + b < f(c);",
    ];
    let invalid = ["let x = ;", "a < b < c;", "(a, b);", "f<A, B>;"];

    let mut expected_sexprs = Vec::with_capacity(samples.len());
    for &sample in &samples {
        let g_tree =
            parse_source(&glr, sample).unwrap_or_else(|e| panic!("GLR failed on `{sample}`: {e}"));
        let p_tree = parse_source(&packrat, sample)
            .unwrap_or_else(|e| panic!("Packrat failed on `{sample}`: {e}"));
        let g_sexpr = format_sexpr(&g_tree, &glr.hir, &glr.schema);
        let p_sexpr = format_sexpr(&p_tree, &packrat.hir, &packrat.schema);
        assert_eq!(
            g_sexpr, p_sexpr,
            "GLR vs Packrat TS S-expr mismatch on `{sample}`"
        );
        expected_sexprs.push(g_sexpr);
    }

    for &bad in &invalid {
        parse_source(&glr, bad).expect_err(&format!("GLR should reject `{bad}`"));
        parse_source(&packrat, bad).expect_err(&format!("Packrat should reject `{bad}`"));
    }

    let bad_rec = "let x = ; let ok = (a, b) => a + b;";
    assert!(
        !parse_source_recovering(&glr, bad_rec, RecoveryOptions::default())
            .errors
            .is_empty()
    );
    assert!(
        !parse_source_recovering(&packrat, bad_rec, RecoveryOptions::default())
            .errors
            .is_empty()
    );

    let mut driver = String::from("fn main() {\n    use parser::*;\n");
    for (idx, (&sample, exp)) in samples.iter().zip(&expected_sexprs).enumerate() {
        driver.push_str(&format!(
            "    let p_{idx} = parse({s}).expect(\"ts valid {idx}\");\n    assert_eq!(p_{idx}.tree().format_sexpr(), {e});\n",
            s = rust_escape(sample),
            e = rust_escape(exp),
        ));
    }
    for &bad in &invalid {
        driver.push_str(&format!(
            "    assert!(parse({b}).is_err());\n",
            b = rust_escape(bad)
        ));
    }
    driver.push_str(
        r#"
    let checked = parse("let res: Box<Item> = map<Key, Val>(1, (a) => a + 1);").unwrap();
    let stmts: Vec<_> = checked.root().stmts().collect();
    assert_eq!(stmts.len(), 1);
    match stmts[0].kind() {
        StmtKind::LetStmt(ls) => {
            assert_eq!(ls.name(), "res");
            assert_eq!(ls.ty().unwrap().base(), "Box");
            match ls.value().kind() {
                ExprKind::GenericCall(gc) => {
                    assert_eq!(gc.callee().text(), "map");
                    let targs: Vec<_> = gc.type_args().map(|t| t.base()).collect();
                    assert_eq!(targs, vec!["Key", "Val"]);
                    let args: Vec<_> = gc.args().collect();
                    assert_eq!(args.len(), 2);
                    assert!(matches!(args[1].kind(), ExprKind::Arrow(_)));
                }
                other => panic!("expected GenericCall, got {other:?}"),
            }
        }
        other => panic!("expected LetStmt, got {other:?}"),
    }
    let rep = parse_recovering("let x = ; let ok = (a, b) => a + b;", RecoveryOptions::default());
    assert!(rep.has_errors());
    let _ = rep.root().stmts().count();
    println!("ok");
}
"#,
    );

    let glr_rs = emit_rust(&glr).expect("emit Rust for TS GLR");
    let packrat_rs = emit_rust(&packrat).expect("emit Rust for TS Packrat");
    assert_eq!(compile_and_run_rust(&glr_rs, &driver).trim(), "ok");
    assert_eq!(compile_and_run_rust(&packrat_rs, &driver).trim(), "ok");
}

#[test]
fn conformance_kotlin_function_types_and_modifiers_glr_and_packrat() {
    let kt_grammar = r#"
use std.ascii.IDENT
use std.num.UINT
use std.ws.WHITESPACE

skip WHITESPACE

start file = decls:decl*

decl = modifier* "fun" name:k_ident "(" (params:param ("," params:param)*)? ")" (":" ret:type_ref)? ";" -> FunDecl
     | modifier* "val" name:k_ident ":" ty:type_ref "=" value:expr ";"                                     -> ValDecl
     | target:k_ident "=" value:expr ";"                                                                   -> AssignDecl

inline modifier = mods:("data" | "open" | "suspend")

k_ident = IDENT     -> Id
        | "data"    -> KwData
        | "open"    -> KwOpen
        | "suspend" -> KwSuspend

param = name:k_ident ":" ty:type_ref

type_ref = "(" (params:type_ref ("," params:type_ref)*)? ")" "->" ret:type_ref -> FnType
         | "(" inner:type_ref ")"                                              -> ParenType
         | name:IDENT                                                          -> NamedType

expr = UINT              -> Int
     | name:k_ident      -> Var
     | "(" inner:expr ")" -> Group
     > left
       lhs:expr "+" rhs:expr -> Add
"#;

    let provider = MemorySourceProvider::new();
    for engine in [EngineKind::Ll, EngineKind::Lalr, EngineKind::Ielr] {
        assert!(
            compile_source("kt", "kt.ehwaz", kt_grammar, engine, &provider).is_err(),
            "engine {engine:?} should reject Kotlin modifier/fn-type lookahead"
        );
    }

    let glr = compile_source("kt", "kt.ehwaz", kt_grammar, EngineKind::Glr, &provider)
        .unwrap_or_else(|(sm, d)| panic!("GLR compile failed:\n{}", d.render_human(&sm, false)));
    let packrat = compile_source("kt", "kt.ehwaz", kt_grammar, EngineKind::Packrat, &provider)
        .unwrap_or_else(|(sm, d)| {
            panic!("Packrat compile failed:\n{}", d.render_human(&sm, false))
        });

    let samples = [
        "suspend open data fun run(cb: (Int, (String) -> Unit) -> Unit): (Unit);",
        "open val suspend: (Int) = (1 + 2);",
        "data = suspend + open;",
    ];
    let invalid = ["fun (x: Int);", "val x: (Int, String) = 1;"];

    let mut expected_sexprs = Vec::with_capacity(samples.len());
    for &sample in &samples {
        let g_tree =
            parse_source(&glr, sample).unwrap_or_else(|e| panic!("GLR failed on `{sample}`: {e}"));
        let p_tree = parse_source(&packrat, sample)
            .unwrap_or_else(|e| panic!("Packrat failed on `{sample}`: {e}"));
        let g_sexpr = format_sexpr(&g_tree, &glr.hir, &glr.schema);
        let p_sexpr = format_sexpr(&p_tree, &packrat.hir, &packrat.schema);
        assert_eq!(
            g_sexpr, p_sexpr,
            "GLR vs Packrat Kotlin S-expr mismatch on `{sample}`"
        );
        expected_sexprs.push(g_sexpr);
    }

    let mut driver = String::from("fn main() {\n    use parser::*;\n");
    for (idx, (&sample, exp)) in samples.iter().zip(&expected_sexprs).enumerate() {
        driver.push_str(&format!(
            "    let p_{idx} = parse({s}).expect(\"kt valid {idx}\");\n    assert_eq!(p_{idx}.tree().format_sexpr(), {e});\n",
            s = rust_escape(sample),
            e = rust_escape(exp),
        ));
    }
    for &bad in &invalid {
        driver.push_str(&format!(
            "    assert!(parse({b}).is_err());\n",
            b = rust_escape(bad)
        ));
    }
    driver.push_str(
        r#"
    let p = parse("suspend open data fun run(cb: (Int, (String) -> Unit) -> Unit): (Unit); data = 1;").unwrap();
    let decls: Vec<_> = p.root().decls().collect();
    assert_eq!(decls.len(), 2);
    match decls[0].kind() {
        DeclKind::FunDecl(f) => {
            let mods: Vec<_> = f.mods().collect();
            assert_eq!(mods, vec!["suspend", "open", "data"]);
            assert_eq!(f.name().text(), "run");
            let params: Vec<_> = f.params().collect();
            assert_eq!(params.len(), 1);
            assert!(matches!(params[0].ty().kind(), TypeRefKind::FnType(_)));
            assert!(matches!(f.ret().unwrap().kind(), TypeRefKind::ParenType(_)));
        }
        other => panic!("expected FunDecl, got {other:?}"),
    }
    match decls[1].kind() {
        DeclKind::AssignDecl(a) => {
            assert_eq!(a.target().text(), "data");
            assert_eq!(a.value().text(), "1");
        }
        other => panic!("expected AssignDecl, got {other:?}"),
    }
    println!("ok");
}
"#,
    );

    let glr_rs = emit_rust(&glr).expect("emit Rust for Kotlin GLR");
    let packrat_rs = emit_rust(&packrat).expect("emit Rust for Kotlin Packrat");
    assert_eq!(compile_and_run_rust(&glr_rs, &driver).trim(), "ok");
    assert_eq!(compile_and_run_rust(&packrat_rs, &driver).trim(), "ok");
}

#[test]
fn conformance_glr_strict_ambiguity_and_hidden_left_recursion() {
    let provider = MemorySourceProvider::new();

    // 1. Strict E_PARSE_AMBIGUOUS on genuine CFG ambiguity + deterministic recovery
    let ambig_grammar = r#"
use std.num.UINT
use std.ws.WHITESPACE
skip WHITESPACE

start expr = val:UINT -> Num
           | lhs:expr "+" rhs:expr -> Add
"#;
    let glr = compile_source(
        "ambig",
        "ambig.ehwaz",
        ambig_grammar,
        EngineKind::Glr,
        &provider,
    )
    .expect("GLR compiles ambiguous CFG");
    let unambiguous = parse_source(&glr, "1 + 2").expect("1 + 2 is unambiguous");
    assert_eq!(
        format_sexpr(&unambiguous, &glr.hir, &glr.schema),
        "(ExprAdd lhs=(ExprNum val=\"1\") \"+\" rhs=(ExprNum val=\"2\"))"
    );
    let err =
        parse_source(&glr, "1 + 2 + 3").expect_err("ambiguous parse must fail in strict mode");
    assert_eq!(err.code, "E_PARSE_AMBIGUOUS");

    let rec = parse_source_recovering(&glr, "1 + 2 + 3", RecoveryOptions::default());
    assert!(rec.errors.iter().any(|e| e.code == "E_PARSE_AMBIGUOUS"));
    assert!(!rec.tree.nodes.is_empty());

    let glr_rs = emit_rust(&glr).expect("emit Rust for ambiguous GLR");
    let driver = r#"
fn main() {
    use parser::*;
    let ok = parse("1 + 2").expect("unambiguous");
    assert_eq!(
        ok.tree().format_sexpr(),
        "(ExprAdd lhs=(ExprNum val=\"1\") \"+\" rhs=(ExprNum val=\"2\"))"
    );
    let err = parse("1 + 2 + 3").expect_err("strict ambiguous must return Err");
    assert_eq!(err.code, "E_PARSE_AMBIGUOUS");
    let rep = parse_recovering("1 + 2 + 3", RecoveryOptions::default());
    assert!(rep.errors().iter().any(|e| e.code == "E_PARSE_AMBIGUOUS"));
    assert!(!rep.tree().nodes.is_empty());
    println!("ok");
}
"#;
    assert_eq!(compile_and_run_rust(&glr_rs, driver).trim(), "ok");

    // 2. Hidden left recursion (`s = a s "b" | "x"; a = ;`)
    let hidden_lrec = r#"
use std.ws.WHITESPACE
skip WHITESPACE

start s = pad:a inner:s "b" -> Rec
        | x:"x"              -> Base
a = ;
"#;
    let h_glr = compile_source(
        "hrec",
        "hrec.ehwaz",
        hidden_lrec,
        EngineKind::Glr,
        &provider,
    )
    .expect("GLR compiles hidden left recursion");
    let h_tree = parse_source(&h_glr, "x b b b").expect("hidden left recursion parses");
    let h_sexpr = format_sexpr(&h_tree, &h_glr.hir, &h_glr.schema);
    assert_eq!(
        h_sexpr,
        "(SRec pad=(A) inner=(SRec pad=(A) inner=(SRec pad=(A) inner=(SBase x=\"x\") \"b\") \"b\") \"b\")"
    );

    let h_rs = emit_rust(&h_glr).expect("emit Rust for hidden lrec GLR");
    let h_driver = format!(
        r#"
fn main() {{
    use parser::*;
    let parsed = parse("x b b b").expect("hidden left recursion parses");
    assert_eq!(parsed.tree().format_sexpr(), {exp});
    println!("ok");
}}
"#,
        exp = rust_escape(&h_sexpr)
    );
    assert_eq!(compile_and_run_rust(&h_rs, &h_driver).trim(), "ok");
}

#[test]
fn conformance_packrat_ordered_choice_and_linear_memoization() {
    let provider = MemorySourceProvider::new();

    // 1. Ordered choice resolution & W_PEG_SHADOWED_ARM lint
    let shadowed_grammar = r#"
use std.ws.WHITESPACE
skip WHITESPACE

start s = "a" -> Short
        | "a" "b" -> Long
"#;
    let shadowed = compile_source(
        "shadow",
        "shadow.ehwaz",
        shadowed_grammar,
        EngineKind::Packrat,
        &provider,
    )
    .expect("warnings do not fail Packrat compilation");
    match &shadowed.engine {
        EnginePlan::Packrat(plan) => {
            assert!(
                plan.warnings
                    .warnings()
                    .any(|w| w.code == "W_PEG_SHADOWED_ARM"),
                "expected W_PEG_SHADOWED_ARM warning"
            );
        }
        other => panic!("expected Packrat plan, got {other:?}"),
    }
    // First arm commits to `"a"` so `"a b"` fails at trailing `"b"`.
    parse_source(&shadowed, "a b").expect_err("ordered choice shadows second arm");

    // 2. Depth-30 exponential backtracking killer runs in linear time with Rust parity
    let killer = r#"
use std.ws.WHITESPACE
skip WHITESPACE

start entry = val:a
a = "(" inner:a ")" "x" -> X
  | "(" inner:a ")" "y" -> Y
  | "z"                 -> Z
"#;
    let pk = compile_source(
        "killer",
        "killer.ehwaz",
        killer,
        EngineKind::Packrat,
        &provider,
    )
    .expect("killer grammar compiles");
    let depth = 30usize;
    let mut input = "(".repeat(depth);
    input.push('z');
    for _ in 0..depth {
        input.push_str(")y");
    }
    let tree = parse_source(&pk, &input).expect("depth-30 backtracking parses linearly");
    let exp = format_sexpr(&tree, &pk.hir, &pk.schema);

    let pk_rs = emit_rust(&pk).expect("emit Rust for depth-30 Packrat");
    let driver = format!(
        r#"
fn main() {{
    use parser::*;
    let parsed = parse({inp}).expect("generated depth-30 Packrat parses linearly");
    assert_eq!(parsed.tree().format_sexpr(), {exp});
    println!("ok");
}}
"#,
        inp = rust_escape(&input),
        exp = rust_escape(&exp),
    );
    assert_eq!(compile_and_run_rust(&pk_rs, &driver).trim(), "ok");
}

#[test]
fn conformance_modal_lexing_and_counted_delimiters() {
    let provider = MemorySourceProvider::new();
    let grammar = r#"
skip /[ \t]+/
skip /\/\/[^\n]*/
skip /#![^\n]*/ -> bof
skip "/*" -> push(BLOCK_COMMENT)

NL = /\r?\n/
LPAREN = "(" -> push(INSIDE)
RPAREN = ")" -> pop
LBRACE = "{" -> push(DEFAULT)
RBRACE = "}" -> pop

INTERP_PREFIX = /\$+"/ -> drop(1) push(STRING_PREFIX, count("$"))
OPEN_QUOTE = "\"" -> push(STRING, 1)
RAW_OPEN_QUOTE = "\"\"\"" -> push(RAW_STRING, 1)

IDENT = /[a-zA-Z_][a-zA-Z0-9_]*/

mode BLOCK_COMMENT {
    eof error
    skip "/*" -> push(BLOCK_COMMENT)
    skip "*/" -> pop
    skip /[^*\/]+|[*\/]/
}

mode INSIDE : DEFAULT {
    skip NL
}

mode STRING_PREFIX {
    eof error
    RAW_OPEN_QUOTE = "\"\"\"" -> goto(RAW_STRING)
    OPEN_QUOTE = "\"" -> goto(STRING)
}

mode STRING {
    eof error
    CLOSING_QUOTE = "\"" -> pop
    STR_ESCAPE = /\\[^\n]/
    STR_TEXT = /[^\\"\n$]+/
    STR_DOLLAR = /\$+/ -> as STR_TEXT
    LONG_TMPL_START = /\$+\{/ -> push(LONG_TEMPLATE) when_count("$", else: STR_TEXT)
    SHORT_TMPL_START = /\$+[a-zA-Z_][a-zA-Z0-9_]*/ -> keep(count) push(SHORT_TEMPLATE) when_count("$", else: STR_TEXT)
}

mode RAW_STRING {
    eof error
    RAW_CLOSE_QUOTE = "\"\"\"" -> pop
    RAW_EXTRA_QUOTES = /""""+/ -> as STR_TEXT drop(3)
    STR_TEXT = /[^"$]+|"|\$+/
    LONG_TMPL_START = /\$+\{/ -> push(LONG_TEMPLATE) when_count("$", else: STR_TEXT)
    SHORT_TMPL_START = /\$+[a-zA-Z_][a-zA-Z0-9_]*/ -> keep(count) push(SHORT_TEMPLATE) when_count("$", else: STR_TEXT)
}

mode SHORT_TEMPLATE {
    SHORT_IDENT = /[a-zA-Z_][a-zA-Z0-9_]*/ -> pop
}

mode LONG_TEMPLATE : DEFAULT {
    LONG_TMPL_END = "}" -> pop
}

start file = (NL | stmt)*

stmt = name:IDENT "=" value:expr

expr = string_lit
     | "(" inner:expr ")"
     | "{" NL* body:stmt NL* "}"
     | IDENT

string_lit = INTERP_PREFIX? OPEN_QUOTE str_part* CLOSING_QUOTE
           | INTERP_PREFIX? RAW_OPEN_QUOTE str_part* RAW_CLOSE_QUOTE

str_part = STR_TEXT
         | STR_ESCAPE
         | SHORT_TMPL_START SHORT_IDENT
         | LONG_TMPL_START NL* expr NL* LONG_TMPL_END
"#;

    // Formatter round-trip & idempotency check
    let fmt1 = format_source(grammar, 100).expect("modal grammar formats cleanly");
    let fmt2 = format_source(&fmt1, 100).expect("modal grammar re-formats cleanly");
    assert_eq!(fmt1, fmt2, "formatter must be idempotent on modal grammar");

    let accept_samples = [
        "#!/usr/bin/env kotlin\n/* outer /* nested */ still comment */\nx = (a\n)\n",
        "s = \"hello $name and ${foo}\"\n",
        "s = \"nested ${\"inner $x\"}\"\n",
        "s = $$$\"$lit $$lit $$$real $$$$extra $${lit} $$$${expr}\"\n",
        "s = \"\"\"\"\"\"\n",
        "s = \"\"\" \"quoted\"\"\"\"\n",
        "s = (\"${{ a = b\n }}\")\n",
    ];
    let reject_samples = [
        "x = a /* unclosed /* nested */ comment",
        "x = a\n#!/not/at/bof\n",
        "x = \"unterminated\n",
    ];

    for engine in [EngineKind::Lalr, EngineKind::Packrat] {
        let compiled = compile_source("modal", "modal.ehwaz", &fmt1, engine, &provider)
            .unwrap_or_else(|(sm, d)| {
                panic!(
                    "compile modal grammar for {engine:?} failed:\n{}",
                    d.render_human(&sm, false)
                )
            });

        let mut expected_sexprs = Vec::new();
        for sample in &accept_samples {
            let tree = parse_source(&compiled, sample).unwrap_or_else(|e| {
                panic!("{engine:?} interp rejected valid sample {sample:?}: {e}")
            });
            expected_sexprs.push(format_sexpr(&tree, &compiled.hir, &compiled.schema));
        }
        for bad in &reject_samples {
            parse_source(&compiled, bad).expect_err(&format!(
                "{engine:?} interp should reject invalid sample {bad:?}"
            ));
        }

        let rs = emit_rust(&compiled).expect("emit Rust for modal lexer");
        let mut driver = String::from("fn main() {\n    use parser::*;\n");
        for (sample, exp) in accept_samples.iter().zip(expected_sexprs.iter()) {
            driver.push_str(&format!(
                "    let p = parse({s}).expect(\"valid sample\");\n    assert_eq!(p.tree().format_sexpr(), {e});\n",
                s = rust_escape(sample),
                e = rust_escape(exp),
            ));
        }
        for bad in &reject_samples {
            driver.push_str(&format!(
                "    assert!(parse({s}).is_err(), \"should reject invalid sample\");\n",
                s = rust_escape(bad),
            ));
        }
        driver.push_str("    println!(\"ok\");\n}\n");
        assert_eq!(compile_and_run_rust(&rs, &driver).trim(), "ok");
    }
}

#[test]
fn conformance_peg_predicates_and_token_adjacency() {
    let provider = MemorySourceProvider::new();
    let grammar = r#"
use std.ascii.IDENT
use std.ws.WHITESPACE
skip WHITESPACE

start program = items:stmt*

stmt = "return" ~ "@" ~ label:IDENT ";" -> ReturnLabeled
     | "return" val:expr ";"            -> ReturnVal
     | label:IDENT ~ "@" val:expr ";"   -> LabeledExpr
     | val:expr ";"                     -> ExprStmt

expr = name:IDENT -> Var
     > postfix
       lhs:expr "?" ~ "." member:IDENT -> SafeAccess
     | lhs:expr "!" ~ "!"              -> NotNull
     > prefix
       "!" operand:expr                -> Not
     > postfix
       lhs:expr "as" ty:type_ref       -> Cast
     > left
       lhs:expr "?" ~ ":" rhs:expr     -> Elvis
     > left
       lhs:expr "!" ~ "in" rhs:expr    -> NotIn

type_ref = base:IDENT (nullable:"?" !(~ ":"))?
"#;

    let fmt1 = format_source(grammar, 100).expect("predicate/adjacency grammar formats");
    let fmt2 = format_source(&fmt1, 100).expect("re-format idempotent");
    assert_eq!(fmt1, fmt2);

    // Non-Packrat engines must cleanly reject PEG predicates / adjacency.
    for engine in [
        EngineKind::Ll,
        EngineKind::Lalr,
        EngineKind::Ielr,
        EngineKind::Glr,
    ] {
        let (_, diags) = compile_source("pred", "pred.ehwaz", &fmt1, engine, &provider)
            .expect_err(&format!("{engine:?} should reject predicates/adjacency"));
        assert!(
            diags
                .errors()
                .any(|d| d.code == "E_ENGINE_UNSUPPORTED_FEATURE"),
            "expected E_ENGINE_UNSUPPORTED_FEATURE for {engine:?}"
        );
    }

    let pk = compile_source("pred", "pred.ehwaz", &fmt1, EngineKind::Packrat, &provider)
        .unwrap_or_else(|(sm, d)| {
            panic!("Packrat compile failed:\n{}", d.render_human(&sm, false))
        });

    let accept_samples = [
        "return@loop;",
        "lbl@ a?.b!!;",
        "!!x;",
        "!inside;",
        "a !in b;",
        "x as Int?: y;",
        "x as Int? ?: y;",
    ];
    let reject_samples = [
        "return @loop;",
        "return@ loop;",
        "lbl @ x;",
        "a ? . b;",
        "a ! in b;",
        "x ! !;",
    ];

    let mut expected_sexprs = Vec::new();
    for s in &accept_samples {
        let tree = parse_source(&pk, s)
            .unwrap_or_else(|e| panic!("Packrat interp rejected valid {s:?}: {e}"));
        expected_sexprs.push(format_sexpr(&tree, &pk.hir, &pk.schema));
    }
    for s in &reject_samples {
        parse_source(&pk, s).expect_err(&format!("Packrat interp should reject {s:?}"));
    }

    let rs = emit_rust(&pk).expect("emit Rust for predicate/adjacency Packrat");
    let mut driver = String::from("fn main() {\n    use parser::*;\n");
    for (sample, exp) in accept_samples.iter().zip(expected_sexprs.iter()) {
        driver.push_str(&format!(
            "    let p = parse({s}).expect(\"valid sample\");\n    assert_eq!(p.tree().format_sexpr(), {e});\n",
            s = rust_escape(sample),
            e = rust_escape(exp),
        ));
    }
    for bad in &reject_samples {
        driver.push_str(&format!(
            "    assert!(parse({s}).is_err(), \"should reject invalid sample\");\n",
            s = rust_escape(bad),
        ));
    }
    driver.push_str("    println!(\"ok\");\n}\n");
    assert_eq!(compile_and_run_rust(&rs, &driver).trim(), "ok");
}

#[test]
fn conformance_kotlin_2_5_grammar_and_parity() {
    let fixtures_dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/kotlin");
    for fname in ["kotlin_core.ehwaz", "kotlin.ehwaz", "kotlin_script.ehwaz"] {
        let path = fixtures_dir.join(fname);
        let src = fs::read_to_string(&path).expect("read kotlin fixture");
        let formatted = format_source(&src, 100).expect("format kotlin fixture");
        assert_eq!(
            formatted, src,
            "{fname} should be canonically formatted at width 100"
        );
    }

    let kt_path = fixtures_dir.join("kotlin.ehwaz");
    let kt_src = fs::read_to_string(&kt_path).expect("read kotlin.ehwaz");
    let provider = FsSourceProvider;
    let kt_compiled = compile_source(
        "kotlin",
        kt_path.to_str().expect("utf8 path"),
        &kt_src,
        EngineKind::Packrat,
        &provider,
    )
    .unwrap_or_else(|(sm, d)| {
        panic!(
            "compile kotlin.ehwaz failed:\n{}",
            d.render_human(&sm, false)
        )
    });
    assert!(
        kt_compiled.warnings.is_empty(),
        "expected zero warnings for kotlin.ehwaz, got:\n{}",
        kt_compiled
            .warnings
            .render_human(&kt_compiled.hir.files, false)
    );

    let kts_path = fixtures_dir.join("kotlin_script.ehwaz");
    let kts_src = fs::read_to_string(&kts_path).expect("read kotlin_script.ehwaz");
    let kts_compiled = compile_source(
        "kotlin_script",
        kts_path.to_str().expect("utf8 path"),
        &kts_src,
        EngineKind::Packrat,
        &provider,
    )
    .unwrap_or_else(|(sm, d)| {
        panic!(
            "compile kotlin_script.ehwaz failed:\n{}",
            d.render_human(&sm, false)
        )
    });
    assert!(
        kts_compiled.warnings.is_empty(),
        "expected zero warnings for kotlin_script.ehwaz"
    );

    // Comprehensive Kotlin 2.5.0 feature coverage (valid .kt units)
    let kt_valid = [
        // Rich errors: error modifier, union types `|`, error safe call `|.`
        r#"
error class NotFound(val msg: String)
fun lookup(id: Int): String | NotFound = if (id > 0) "ok" else NotFound("missing")
fun useLookup(id: Int): Int | NotFound = lookup(id)|.length
"#,
        // Companion blocks & companion extensions + explicit backing fields + unique accessors
        r#"
class Container {
    companion {
        val defaultSize = 16
        fun create() = Container()
    }
    val items: List<String>
        field = mutableListOf<String>()
        get() = field
    var count: Int = 0
        private set(value) { field = value }
}
companion fun String.parse(): Int = this.length
companion val String.empty: String get() = ""
"#,
        // Context parameters on decls, function types, anonymous funs, and supertypes
        r#"
context(logger: Logger, _: Config)
fun <T> runWith(block: suspend context(Logger) T.(Int) -> T & Any): T {
    val fn = context(a: Boolean) fun(): Boolean { return a }
    return block(this as T, 1)
}
class Handler : suspend context(String) () -> Unit {
    override suspend fun invoke() {}
}
abstract class ParenFnSuper : ((Int, String) -> Int)
"#,
        // Full & short name-based/positional destructuring, collection literals, when guards, contracts
        r#"
@file:Suppress("UNUSED")
@all:JvmName("Demo")
package demo.kt25

import kotlin.contracts.*

fun <T> showcase(input: Any?, pair: Pair<Int, String>): List<Int>
    contract [returns() implies (input != null)]
{
    (val first: Int = first, var second) = pair
    [val a, var b] = pair
    val (x = first, y) = pair
    val [value] = pair
    val xs = [1, 2, 3,]
    val empty = []
    val set = HashSet<String>()
    set.add("foo")
    val res = when (val (k, v) = pair) {
        is Pair<*, *> if k > 0 -> v.length
        else if false -> 0
        else -> 1
    }
    do while (false);
    lbl@ val tagged = res
    return@showcase xs
}
"#,
        // Multi-dollar strings, raw strings with >3 quotes, nested block comments, complex adjacency
        r#"#!/usr/bin/env kotlin
/* outer /* nested */ comment */
enum class Mode {
    inline,
    public,
    ;
    fun label() = $$$"$$lit $$$this $$$$extra $$$${1 + 2}"
}
val raw = """""quoted"""""
fun edges(a: Any?, b: Any?): Any? {
    val x = a as Int?: 0
    val y = a<b>?::class
    val z = a?
        ::toString
    val w = when (x) {
        1
        + 2 -> 3
        in 0
        .. 5 -> 4
        else -> super<
            Any
        >.hashCode()
    }
    return@edges (x + w)
}
fun <T> annotatedParam(x: @ann (T & Any)) {}
fun <T> @ann (T & Any).annotatedIntersectionReceiver() {}
fun @receiver:A () -> Unit?.annotatedFnReceiver() {}
"#,
    ];

    // Invalid Kotlin 2.5.0 syntax that must be rejected
    let kt_invalid = [
        // Unclosed nested block comment
        "/* outer /* inner */ still open",
        // Modified / annotated companion block
        "class A { private companion { fun f() {} } }",
        "class A { @Ann companion { fun f() {} } }",
        // Hard keyword in short string template
        r#"fun f() = "$try""#,
        // Reserved hard keyword `typeof`
        "fun typeof() {}",
        // Whitespace before `@` in return label
        "fun f(): Int { return @ann 1 }",
        // Tighter operator after `is`
        "fun f(x: Any) = x is Int .. true",
        // Duplicate property accessor
        "val a: Int\n    get() = 0\n    get() = 1",
        // Destructuring on non-local property in .kt
        "val (a, b) = 1 to 2",
        // Nameless non-companion object
        "class A { object { fun f() {} } }",
        // Label inside function-type context parameter list
        "fun f(g: context(lbl@String) () -> Unit) {}",
        // `try` without `catch` or `finally`
        "fun f() { try {} }",
        // Union type disallowed in `as`
        "fun f(x: Any) = x as Int | String",
    ];

    let mut kt_expected = Vec::new();
    for sample in &kt_valid {
        let tree = parse_source(&kt_compiled, sample).unwrap_or_else(|e| {
            panic!("kotlin.ehwaz interp rejected valid sample:\n{sample}\nerr: {e}")
        });
        kt_expected.push(format_sexpr(&tree, &kt_compiled.hir, &kt_compiled.schema));
    }
    for bad in &kt_invalid {
        parse_source(&kt_compiled, bad).expect_err(&format!(
            "kotlin.ehwaz interp should reject invalid sample: {bad:?}"
        ));
    }

    // Script (.kts) valid & invalid checks (interpreter)
    let kts_valid = "val (a, b) = 1 to 2\nprintln(a + b)\n";
    let kts_tree = parse_source(&kts_compiled, kts_valid).expect("kts valid destructuring");
    let _ = format_sexpr(&kts_tree, &kts_compiled.hir, &kts_compiled.schema);
    parse_source(&kts_compiled, "class Outer { object { fun f() {} } }")
        .expect_err("kts should reject nameless object inside class");

    // Emit standalone Rust 2024 parser for kotlin.ehwaz, compile with `-D warnings`,
    // and assert 100% interpreter / generated-Rust S-expression parity.
    let kt_rs = emit_rust(&kt_compiled).expect("emit Rust for kotlin.ehwaz");
    let mut driver = String::from("fn main() {\n    use parser::*;\n");
    for (sample, exp) in kt_valid.iter().zip(kt_expected.iter()) {
        driver.push_str(&format!(
            "    let p = parse({s}).expect(\"generated Kotlin parser accepts valid sample\");\n    assert_eq!(p.tree().format_sexpr(), {e});\n",
            s = rust_escape(sample),
            e = rust_escape(exp),
        ));
    }
    for bad in &kt_invalid {
        driver.push_str(&format!(
            "    assert!(parse({s}).is_err(), \"generated Kotlin parser rejects invalid sample\");\n",
            s = rust_escape(bad),
        ));
    }
    driver.push_str("    println!(\"ok\");\n}\n");
    assert_eq!(compile_and_run_rust(&kt_rs, &driver).trim(), "ok");
}

#[test]
fn conformance_ll_token_adjacency_and_terminal_predicates() {
    let provider = FsSourceProvider;

    // 1. Token adjacency (`~`), single-terminal `!T` / `&T`, and multi-token Pratt external follow
    //    (`>` / `>=` / `>>` inside Pratt `logic_expr` vs. external `>>=` in `assign`).
    let grammar = r#"
skip /[ \t\r\n]+/
IDENT = /[a-zA-Z_][a-zA-Z0-9_]*/
INT   = /[0-9]+/

start prog = stmt*
stmt = expr ";"
expr = logic_expr (">" ~ ">" ~ "=" expr)?

logic_expr = INT -> Lit
           | IDENT -> Ident
           > postfix
             lhs:logic_expr "as" ty:cast_ty -> Cast
           > left
             lhs:logic_expr "+" rhs:logic_expr -> Add
           > left
             lhs:logic_expr ">" ~ ">" rhs:logic_expr -> Shr
           > nonassoc
             lhs:logic_expr "<" rhs:logic_expr -> Lt
           | lhs:logic_expr ">" ~ "=" rhs:logic_expr -> Ge
           | lhs:logic_expr ">" rhs:logic_expr -> Gt

cast_ty = IDENT ("<" cast_ty ">" | !"<")
"#;

    let ll = compile_source("ll_ext", "ll_ext.ehwaz", grammar, EngineKind::Ll, &provider)
        .unwrap_or_else(|(sm, d)| panic!("LL compile failed:\n{}", d.render_human(&sm, false)));
    let pk = compile_source(
        "ll_ext",
        "ll_ext.ehwaz",
        grammar,
        EngineKind::Packrat,
        &provider,
    )
    .unwrap_or_else(|(sm, d)| panic!("Packrat compile failed:\n{}", d.render_human(&sm, false)));

    let valid_samples = [
        "x as Box<Int>;",
        "x as Int + 1 < 5;",
        "a >> b;",
        "a >= b;",
        "a > b;",
        "a >>= b;",
    ];
    let invalid_samples = [
        "x as Int < 5;",
        "a > > b;",
        "a > = b;",
        "a >> = b;",
        "a < b < c;",
    ];

    let mut expected_sexprs = Vec::new();
    for s in &valid_samples {
        let ll_tree =
            parse_source(&ll, s).unwrap_or_else(|e| panic!("LL rejected valid `{s}`: {e}"));
        let pk_tree =
            parse_source(&pk, s).unwrap_or_else(|e| panic!("Packrat rejected valid `{s}`: {e}"));
        let ll_sexpr = format_sexpr(&ll_tree, &ll.hir, &ll.schema);
        let pk_sexpr = format_sexpr(&pk_tree, &pk.hir, &pk.schema);
        assert_eq!(ll_sexpr, pk_sexpr, "LL vs Packrat CST mismatch on `{s}`");
        expected_sexprs.push(ll_sexpr);
    }
    for bad in &invalid_samples {
        parse_source(&ll, bad).expect_err(&format!("LL should reject `{bad}`"));
        parse_source(&pk, bad).expect_err(&format!("Packrat should reject `{bad}`"));
    }

    let ll_rs = emit_rust(&ll).expect("emit Rust for ll_ext");
    let mut driver = String::from("fn main() {\n    use parser::*;\n");
    for (sample, exp) in valid_samples.iter().zip(expected_sexprs.iter()) {
        driver.push_str(&format!(
            "    let p = parse({s}).expect(\"gen LL accepts valid\");\n    assert_eq!(p.tree().format_sexpr(), {e});\n",
            s = rust_escape(sample),
            e = rust_escape(exp),
        ));
    }
    for bad in &invalid_samples {
        driver.push_str(&format!(
            "    assert!(parse({s}).is_err(), \"gen LL rejects invalid\");\n",
            s = rust_escape(bad),
        ));
    }
    driver.push_str("    println!(\"ok\");\n}\n");
    assert_eq!(compile_and_run_rust(&ll_rs, &driver).trim(), "ok");

    // Non-terminal / multi-token predicates must still be rejected by LL with
    // E_ENGINE_UNSUPPORTED_FEATURE.
    let multi_pred = r#"
skip /[ \t\r\n]+/
IDENT = /[a-z]+/
start s = !(IDENT "=") IDENT | IDENT "=" IDENT
"#;
    let (_, diags) = compile_source(
        "multi_pred",
        "multi_pred.ehwaz",
        multi_pred,
        EngineKind::Ll,
        &provider,
    )
    .expect_err("LL must reject multi-token predicate");
    assert!(
        diags
            .errors()
            .any(|d| d.code == "E_ENGINE_UNSUPPORTED_FEATURE"),
        "expected E_ENGINE_UNSUPPORTED_FEATURE"
    );
}

#[test]
fn conformance_rust_2024_grammar_and_parity() {
    let rs_dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/rust");
    let provider = FsSourceProvider;

    let rs_src = std::fs::read_to_string(rs_dir.join("rust.ehwaz")).expect("read rust.ehwaz");
    let fmt1 = format_source(&rs_src, 100).expect("format rust.ehwaz");
    let fmt2 = format_source(&fmt1, 100).expect("re-format rust.ehwaz");
    assert_eq!(fmt1, fmt2, "rust.ehwaz formatting must be idempotent");
    assert_eq!(
        rs_src, fmt1,
        "rust.ehwaz on disk should match `ehwaz fmt --width 100`"
    );

    let compiled = compile_source(
        "rust",
        rs_dir.join("rust.ehwaz").to_string_lossy().as_ref(),
        &rs_src,
        EngineKind::Ll,
        &provider,
    )
    .unwrap_or_else(|(sm, d)| {
        panic!(
            "rust.ehwaz LL compile failed:\n{}",
            d.render_human(&sm, false)
        )
    });

    let valid_samples = [
        // Inner attributes, nested comments, raw strings, tuple indexing, method on int literal, ranges
        r###"#![allow(dead_code)]
/* outer /* nested */ comment */
const RAW: &str = r##"hello "# world"##;
const BYTES: &[u8] = br#"abc"#;
const CSTR: &core::ffi::CStr = cr"nul";
fn basics(t: ((i32, i32), i32)) -> i32 {
    let a = t.0.1 + 1.abs();
    let r = 1..2;
    let _ = (r, .., 0.., ..=10, ..10);
    a
}
"###,
        // Nested generics `<<`, `>>`, `+=` splitting, casts with generics, `for<'a>` where predicates
        r#"
struct TokenSplit<T: Clone += ()> { t: T }
type Alias<T = Vec<Option<u8>>>=T;
fn with_header<T: Pointee>(p: *mut T) -> &'static WithHeader<<T as Pointee>::Metadata>
where
    for<'a> &'a T: Copy,
    T: [const] Destruct + for<'a> [const] FnOnce(&'a usize) -> (),
{
    let q = p as *mut MaybeUninit<T>;
    let cmp = (q as usize) + 1 < 5 && (q as usize) <= 10;
    let mut x = 16usize;
    x >>= 1;
    x += 2;
    let _ = (cmp, x >> 1, x >= 2, x > 0);
    loop { break; }
}
"#,
        // RFC 3137 let-else, if-let chains, match guards with if-let & unsafe blocks, closures, super let
        r#"#!/usr/bin/env rust
pub impl(self) trait Sealed: Sized {
    final fn share(&self) -> Self;
}
fn control_flow(opt: Option<i32>, c: bool) -> i32 {
    let Some(v) = opt else { return 0; };
    super let _guard = v;
    if let Some(a) = opt && let Some(b) = opt && a < b {
        println! { "brace macro without semi" }
        foo();
    }
    let f = #[cold] |x: i32| -> i32 { x + 1 };
    let _ = (&mut |&x| { x }, &|| f(v), &move || v, const |x| x + 1);
    if !return v {}
    for _ in 0.. {}
    match opt {
        Some(x) if let Some(y) = opt => unsafe { x + y }
        Some(..10) => 1,
        _ => 0,
    }
}
"#,
        // Empty shebang vs multiline inner attribute, extern C-variadic, impl qpath (incl. lifetime bound & `<<`)
        "#!\nfn empty_shebang() {}\nimpl <*const u8>::Assoc {}\nimpl <A as B>::C {}\nimpl <'a + Trait>::AssocTy {}\nimpl <<Type>::AssocTy>::AssocTy {}\ntype Variadic = unsafe extern \"C\" fn(_: *const u8, _: ...) -> i32;\n",
        // Regression checks from AST parity: deref-assign, range/add/sub precedence, dyn Fn() cast, block semi, raw str #, RHS/unary ranges
        r###"fn ast_parity_regressions(target: &mut i32, a: i32, b: i32, c: i32, len: usize) {
    *target = a.to_owned();
    let r = 1 + 2..3 + 4;
    let d = a - b + c;
    let raw_dyn = &mut (|| ()) as &mut dyn Fn() as *mut dyn Fn();
    let sum = Foo { foo: 3 } + ..4;
    let u1 = !..0;
    let u2 = -..0;
    let u3 = *..0;
    unsafe { foo() };
    for _ in 0..len - a as usize {}
    m1!(r#"abc"##);
    m2!(r#"abc"#);
    let _ = (r, d, raw_dyn, sum, u1, u2, u3);
}
"###,
    ];

    let invalid_samples = [
        // Unclosed nested block comment
        "/* outer /* inner */ still open",
        // Cast directly followed by `<` (interpreted as generic args by rustc)
        "fn f(x: i32) -> bool { x as i32 < 5 }",
        // RFC 3137: bare trailing `}` before `else` in `let ... else`
        "fn f(c: bool) { let Some(x) = if c { Some(1) } else { None } else { return }; }",
        // Block expression cannot be followed by `+` in statement position
        "fn f() { { 1 } + 2; }",
        // Chained non-associative comparison in expression
        "fn f() -> bool { (1 < 2 < 3) }",
        // Non-adjacent shift operator
        "fn f(x: i32) -> i32 { x > > 1 }",
        // Reserved keyword as identifier
        "fn f() { let box = 1; }",
    ];

    let mut expected_sexprs = Vec::new();
    for sample in &valid_samples {
        let tree = parse_source(&compiled, sample).unwrap_or_else(|e| {
            panic!("rust.ehwaz interp rejected valid sample:\n{sample}\nerr: {e}")
        });
        expected_sexprs.push(format_sexpr(&tree, &compiled.hir, &compiled.schema));
    }
    for bad in &invalid_samples {
        parse_source(&compiled, bad).expect_err(&format!(
            "rust.ehwaz interp should reject invalid sample: {bad:?}"
        ));
    }

    let rs_gen = emit_rust(&compiled).expect("emit Rust for rust.ehwaz");
    let mut driver = String::from("fn main() {\n    use parser::*;\n");
    for (sample, exp) in valid_samples.iter().zip(expected_sexprs.iter()) {
        driver.push_str(&format!(
            "    let p = parse({s}).expect(\"generated Rust parser accepts valid sample\");\n    assert_eq!(p.tree().format_sexpr(), {e});\n",
            s = rust_escape(sample),
            e = rust_escape(exp),
        ));
    }
    for bad in &invalid_samples {
        driver.push_str(&format!(
            "    assert!(parse({s}).is_err(), \"generated Rust parser rejects invalid sample\");\n",
            s = rust_escape(bad),
        ));
    }
    driver.push_str("    println!(\"ok\");\n}\n");
    assert_eq!(compile_and_run_rust(&rs_gen, &driver).trim(), "ok");
}

#[test]
fn conformance_typescript_6_grammar_and_parity() {
    let ts_dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/typescript");
    let provider = FsSourceProvider;

    for fname in ["typescript_core.ehwaz", "typescript.ehwaz", "tsx.ehwaz"] {
        let src = std::fs::read_to_string(ts_dir.join(fname))
            .unwrap_or_else(|e| panic!("read {fname}: {e}"));
        let fmt1 = format_source(&src, 100).unwrap_or_else(|e| panic!("format {fname}: {e:?}"));
        let fmt2 = format_source(&fmt1, 100).unwrap_or_else(|e| panic!("re-format {fname}: {e:?}"));
        assert_eq!(fmt1, fmt2, "{fname} formatting must be idempotent");
        assert_eq!(
            src, fmt1,
            "{fname} on disk should match `ehwaz fmt --width 100`"
        );
    }

    let ts_src = std::fs::read_to_string(ts_dir.join("typescript.ehwaz")).expect("read ts");
    let ts_compiled = compile_source(
        "typescript",
        ts_dir.join("typescript.ehwaz").to_string_lossy().as_ref(),
        &ts_src,
        EngineKind::Packrat,
        &provider,
    )
    .unwrap_or_else(|(sm, d)| {
        panic!(
            "typescript.ehwaz Packrat compile failed:\n{}",
            d.render_human(&sm, false)
        )
    });

    let ts_valid = [
        // Regex vs division, nested templates with object braces, AFTER_DOT keyword property, ASI & multiline block comment
        r#"#!/usr/bin/env ts-node
const re = !/^[a-z]+\/bar$/gi
const ratio = Math.PI / 180
const propDiv = obj.in / 2
const tmpl = `sum = ${ { a: ratio / 2, b: `${1 + 2}` }.a }`
let x = 1 /*
*/ let y = 2
x <<= 2
x >>= 1
x >>>= 1
"#,
        // Nested generics, angle-bracket cast, infer extends, conditional + indexed access, instantiation expr, this is predicate
        r#"
type Fn = ReturnType<<T>(x: T) => Array<Map<string, T>>>;
type Unwrap<T> = T extends infer U extends number ? T["val"] : (F & { readonly A: A })["type"];
type Mapped<T> = { -readonly [K in keyof T as `get_${string & K}`]-?: T[K] };
interface Guard {
    isLeader: this is (GenericLeadGuard<number>);
    (a: number): typeof a
    <T>(): void
}
const castVal = <readonly number[]>[1, 2, 3];
const inst = obj.fn<number>;
"#,
        // ES2025 + TS 6.0 declarations: decorators, using/await using, import attributes/defer/source, declare global, const enum
        r#"
import defer * as lazy from "./lazy" with { type: "json" };
import source wasmMod from "./mod.wasm";
import { type Foo as Bar, type } from "./types";
declare global {
    interface Window {
        [k: symbol]: string
        [Optional]?: number
    }
}
@sealed
export default class Service<const in out T = unknown> {
    accessor count: number = 0;
    #secret = 42n;
    static { this.init(); }
    static init() {}
    async run(this: Service<T>) {
        await using handle = acquire();
        using lock = acquireSync();
        return handle.read() satisfies Promise<unknown>;
    }
}
export const enum Flag { A = 1 << 0, B = 1 << 1 }
"#,
        // Regression checks from TS 6.0 FR audit & AST parity
        "const ls = \"a\u{2028}b\";\n\
         const tpl = `${source}`;\n\
         @x! class Decorated {}\n\
         const ImplCls = class implements Foo {};\n\
         const isObj = Box<number> instanceof Object;\n\
         const optInst = a<b>?.();\n\
         do {;} while (false) false\n\
         if (a) /re/.test(s);\n\
         const condArrow = x ? y => ({ y }) : z => ({ z });\n\
         type X<T> = T extends (infer U extends number ? 1 : 0) ? 1 : 0;\n\
         const nn = new new Foo()();\n\
         const noArgs = new SS<number>;\n\
         const arrs = [[], [a,], [a,,]];\n\
         function nel() { return\u{0085}0; }\n\
         a ? (b) : c => (d) : e => f;\n\
         a ? (b) : c => (d) : e => f : g;\n",
    ];

    let ts_invalid = [
        "const a = 1 const b = 2;",
        "class C extends A, B {}",
        "let x = /* unclosed comment",
        "type Bad = I<>;",
        "const f = (a: number = 1) => ;",
        "super;",
        "super<T>();",
        "for await (let x in y) {}",
        "a?.b<c>.d;",
    ];

    let mut ts_expected = Vec::new();
    for sample in &ts_valid {
        let tree = parse_source(&ts_compiled, sample).unwrap_or_else(|e| {
            panic!("typescript.ehwaz interp rejected valid sample:\n{sample}\nerr: {e}")
        });
        ts_expected.push(format_sexpr(&tree, &ts_compiled.hir, &ts_compiled.schema));
    }
    for bad in &ts_invalid {
        parse_source(&ts_compiled, bad)
            .expect_err(&format!("typescript.ehwaz interp should reject `{bad}`"));
    }

    // Pin exact ternary arrow-with-return-type nesting (matches tsc parserArrowFunctionExpression10.ts).
    let cond_arrow_1 = parse_source(&ts_compiled, "a ? (b) : c => (d) : e => f")
        .expect("ts interp accepts ternary return-typed arrow 1");
    let cond_arrow_1_sexpr = format_sexpr(&cond_arrow_1, &ts_compiled.hir, &ts_compiled.schema);
    assert!(
        cond_arrow_1_sexpr.contains("(CondThenBranch (AssignExprNoRetArrow (ArrowFnNoRet"),
        "expected ArrowFnNoRet in CondThenBranch, got: {cond_arrow_1_sexpr}"
    );
    assert_eq!(
        cond_arrow_1_sexpr.matches("ArrowFnNoRet").count(),
        1,
        "outer else arrow should be ArrowFn, not ArrowFnNoRet: {cond_arrow_1_sexpr}"
    );
    let cond_arrow_2 = parse_source(&ts_compiled, "a ? (b) : c => (d) : e => f : g")
        .expect("ts interp accepts ternary return-typed arrow 2");
    let cond_arrow_2_sexpr = format_sexpr(&cond_arrow_2, &ts_compiled.hir, &ts_compiled.schema);
    assert_eq!(
        cond_arrow_2_sexpr.matches("ArrowFnNoRet").count(),
        2,
        "both nested return-typed arrows should stay inside CondThenBranch: {cond_arrow_2_sexpr}"
    );

    let ts_rs = emit_rust(&ts_compiled).expect("emit Rust for typescript.ehwaz");
    let mut ts_driver = String::from("fn main() {\n    use parser::*;\n");
    for (sample, exp) in ts_valid.iter().zip(ts_expected.iter()) {
        ts_driver.push_str(&format!(
            "    let p = parse({s}).expect(\"gen TS accepts valid\");\n    assert_eq!(p.tree().format_sexpr(), {e});\n",
            s = rust_escape(sample),
            e = rust_escape(exp),
        ));
    }
    for bad in &ts_invalid {
        ts_driver.push_str(&format!(
            "    assert!(parse({s}).is_err(), \"gen TS rejects invalid\");\n",
            s = rust_escape(bad),
        ));
    }
    ts_driver.push_str("    println!(\"ok\");\n}\n");
    assert_eq!(compile_and_run_rust(&ts_rs, &ts_driver).trim(), "ok");

    // Verify `.tsx` grammar & interpreter == generated Rust parity.
    let tsx_src = std::fs::read_to_string(ts_dir.join("tsx.ehwaz")).expect("read tsx");
    let tsx_compiled = compile_source(
        "tsx",
        ts_dir.join("tsx.ehwaz").to_string_lossy().as_ref(),
        &tsx_src,
        EngineKind::Packrat,
        &provider,
    )
    .unwrap_or_else(|(sm, d)| {
        panic!(
            "tsx.ehwaz Packrat compile failed:\n{}",
            d.render_human(&sm, false)
        )
    });

    let tsx_valid = [
        // Generic arrow vs JSX element, generic JSX component tag, fragments with whitespace/comments/# text, brace comparison, ASI-preceded JSX
        r#"
import { h } from "./jsx"
<h></h>
const id = <T,>(x: T): T => x;
const bounded = <T extends Record<string, number>>(x: T) => x;
const fnTy: <T>(x: T) => T = id;
const view = (
    < /*wrap*/ >
        <Comp<Map<string, number>> title="ok" {...props} flag />
        <div n='m'>{p < q ? a / b : 0}</div>
        </**/span>#</span >
        <   ></   >
    </ /*wrap*/ >
);
const selfExt = <T extends/>;
"#,
    ];
    let tsx_invalid = [
        // Angle-bracket casts are disabled in `.tsx`
        "const x = <number>foo;",
        // Empty JSX type argument list
        "const y = <Comp<> />;",
        // Unclosed JSX tag
        "const z = <div><span></div>;",
    ];

    let mut tsx_expected = Vec::new();
    for sample in &tsx_valid {
        let tree = parse_source(&tsx_compiled, sample).unwrap_or_else(|e| {
            panic!("tsx.ehwaz interp rejected valid sample:\n{sample}\nerr: {e}")
        });
        tsx_expected.push(format_sexpr(&tree, &tsx_compiled.hir, &tsx_compiled.schema));
    }
    for bad in &tsx_invalid {
        parse_source(&tsx_compiled, bad)
            .expect_err(&format!("tsx.ehwaz interp should reject `{bad}`"));
    }

    let tsx_rs = emit_rust(&tsx_compiled).expect("emit Rust for tsx.ehwaz");
    let mut tsx_driver = String::from("fn main() {\n    use parser::*;\n");
    for (sample, exp) in tsx_valid.iter().zip(tsx_expected.iter()) {
        tsx_driver.push_str(&format!(
            "    let p = parse({s}).expect(\"gen TSX accepts valid\");\n    assert_eq!(p.tree().format_sexpr(), {e});\n",
            s = rust_escape(sample),
            e = rust_escape(exp),
        ));
    }
    for bad in &tsx_invalid {
        tsx_driver.push_str(&format!(
            "    assert!(parse({s}).is_err(), \"gen TSX rejects invalid\");\n",
            s = rust_escape(bad),
        ));
    }
    tsx_driver.push_str("    println!(\"ok\");\n}\n");
    assert_eq!(compile_and_run_rust(&tsx_rs, &tsx_driver).trim(), "ok");
}

#[test]
fn conformance_modal_offside_indentation() {
    let grammar = r#"
eof dedent(DEDENT)

skip /[ \t\f]+/
skip /#[^\r\n]*/
skip /\\(?:\r\n|\r|\n)/

NEWLINE = /\r\n|\r|\n/ -> goto(BOL)
LPAREN  = "(" -> push(INSIDE)
RPAREN  = ")" -> pop
IDENT   = /[a-z_][a-z0-9_]*/
INT     = /[0-9]+/

start mode BOL {
    eof dedent(DEDENT)
    skip "\u{FEFF}" -> bof
    skip /[ \t\f]*(?:#[^\r\n]*)?(?:\r\n|\r|\n)/
    skip /[ \t\f]*#[^\r\n]*/
    skip /[ \t\f]+/ -> indent(INDENT, DEDENT) goto(DEFAULT)
    skip /[^ \t\f\r\n#]/ -> keep(0) indent(INDENT, DEDENT) goto(DEFAULT)
}

mode INSIDE : DEFAULT {
    eof error
    NEWLINE = /\r\n|\r|\n/
    skip NEWLINE
    LPAREN = "(" -> push(INSIDE)
    RPAREN = ")" -> pop
}

start program = stmt*

stmt = "if" cond:expr ":" NEWLINE INDENT body:stmt+ DEDENT -> IfStmt
     | name:IDENT "=" value:expr (NEWLINE | &DEDENT | !stmt_start) -> AssignStmt
     | "pass" (NEWLINE | &DEDENT | !stmt_start) -> PassStmt

stmt_start = "if" | "pass" | IDENT | INT | LPAREN | NEWLINE | INDENT | DEDENT

expr = INT
     | IDENT
     | LPAREN expr ("+" expr)* RPAREN
"#;

    let fmt1 = format_source(grammar, 100).expect("format offside grammar");
    let fmt2 = format_source(&fmt1, 100).expect("re-format offside grammar");
    assert_eq!(fmt1, fmt2, "offside grammar formatting must be idempotent");

    let provider = MemorySourceProvider::new();
    let compiled = compile_source(
        "offside",
        "offside.ehwaz",
        grammar,
        EngineKind::Packrat,
        &provider,
    )
    .unwrap_or_else(|(sm, d)| {
        panic!(
            "offside grammar compile failed:\n{}",
            d.render_human(&sm, false)
        )
    });

    let valid_samples = [
        // Leading blank/comment lines, BOM, nested 3-level indent + multi-level dedent at EOF
        "\u{FEFF}# header\n\nif a:\n    if b:\n        if c:\n            pass\nx = 1\n",
        // Blank/comment lines with arbitrary indentation inside a block + implicit line joining + explicit backslash continuation
        "if a:\n  # comment at 2 spaces\n\n    x = (\n        1 +\n        2\n    )\n    y = \\\n        3\n  ",
        // Missing trailing newline at EOF inside nested indented block
        "if a:\n    if b:\n        pass",
        // Pure tabs with 8-column stops
        "if a:\n\tif b:\n\t\tpass\n\tx = 1\n",
        // Form-feed resets column count
        "if a:\n    \x0c    x = 1\n",
        // Trailing comment at EOF without newline
        "if a:\n    pass\n  # eof comment",
    ];

    let invalid_samples = [
        // Leading indentation at top level
        "  x = 1\n",
        // Unindent does not match outer level (IndentationError)
        "if a:\n    x = 1\n  y = 2\n",
        // Mixed tabs and spaces at same visual column 8 (TabError)
        "if a:\n\tx = 1\n        y = 2\n",
        // Mixed spaces (2) then tab (col 8, altcol 1 <= 2) (TabError)
        "if a:\n  if b:\n\tpass\n",
        // Unclosed paren at EOF inside INSIDE mode
        "x = (\n    1 +\n",
    ];

    let mut expected = Vec::new();
    for sample in &valid_samples {
        let tree = parse_source(&compiled, sample)
            .unwrap_or_else(|e| panic!("interp rejected valid offside sample {sample:?}: {e}"));
        expected.push(format_sexpr(&tree, &compiled.hir, &compiled.schema));
    }
    for bad in &invalid_samples {
        parse_source(&compiled, bad).expect_err(&format!(
            "interp should reject invalid offside sample {bad:?}"
        ));
    }

    let gen_rs = emit_rust(&compiled).expect("emit Rust for offside");
    let mut driver = String::from("fn main() {\n    use parser::*;\n");
    for (sample, exp) in valid_samples.iter().zip(expected.iter()) {
        driver.push_str(&format!(
            "    let p = parse({s}).expect(\"gen offside accepts valid\");\n    assert_eq!(p.tree().format_sexpr(), {e});\n",
            s = rust_escape(sample),
            e = rust_escape(exp),
        ));
    }
    for bad in &invalid_samples {
        driver.push_str(&format!(
            "    assert!(parse({s}).is_err(), \"gen offside rejects invalid\");\n",
            s = rust_escape(bad),
        ));
    }
    driver.push_str("    println!(\"ok\");\n}\n");
    assert_eq!(compile_and_run_rust(&gen_rs, &driver).trim(), "ok");
}

#[test]
fn conformance_python_3_14_grammar_and_parity() {
    let py_dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/python");
    let provider = FsSourceProvider;

    let py_src = std::fs::read_to_string(py_dir.join("python.ehwaz")).expect("read python.ehwaz");
    let fmt1 = format_source(&py_src, 100).expect("format python.ehwaz");
    let fmt2 = format_source(&fmt1, 100).expect("re-format python.ehwaz");
    assert_eq!(fmt1, fmt2, "python.ehwaz formatting must be idempotent");
    assert_eq!(
        py_src, fmt1,
        "python.ehwaz on disk should match `ehwaz fmt --width 100`"
    );

    let compiled = compile_source(
        "python",
        py_dir.join("python.ehwaz").to_string_lossy().as_ref(),
        &py_src,
        EngineKind::Packrat,
        &provider,
    )
    .unwrap_or_else(|(sm, d)| {
        panic!(
            "python.ehwaz Packrat compile failed:\n{}",
            d.render_human(&sm, false)
        )
    });

    let valid_samples = [
        // PEP 695 type statement & generic defaults, PEP 634 match/case, soft keywords as identifiers, PEP 758 except A, B:
        r#"#!/usr/bin/env python3
from __future__ import annotations

type Pair[T: int = int, *Ts = *tuple[str], **P = ...] = tuple[T, *Ts]

@decorator(key=1)
async def handle[T](a: T, /, b: int = -2 ** -3, *, match: int = 0) -> Pair[int]:
    type = match + 1
    try:
        async with ctx() as (x, *rest):
            match x, rest:
                case [1, *tail] as whole if (n := len(tail)) > 0:
                    return (type, n)
                case {"k": Point(0, y=v), **extra}:
                    yield from (v, extra)
                case _:
                    pass
    except ValueError, TypeError:
        raise
    try:
        pass
    except* KeyError, IndexError:
        return (0, 0)
"#,
        // PEP 701 arbitrarily nested f-strings, raw f-strings with `\{`, `:=` format spec, `\N{...}`, PEP 750 t-strings
        r###"
def formatting(x: float, tag: str) -> tuple[str, object]:
    nested = f"outer {f"inner {x = !r:>10.{2}f}"}"
    raw_esc = fr"Software\Python\{tag}\{x:03d}"
    padded = f'{x:=10f}'
    named = f"\N{GREEK SMALL LETTER ALPHA}={x}"
    tmpl = t"hello {tag!s} " t"world {x:.2f}"
    multiline = (
        f"""line 1
        { {1: 2, 3: 4}[1] }"""
        + """a""""""b"""
    )
    return (nested + raw_esc + padded + named + multiline, tmpl)
"###,
        // Implicit line joining, backslash continuation, trailing blank/comment at EOF, missing trailing newline
        "def f(a):\n    x = [\n        i * 2\n        for i in range(10)\n        if i % 2 == 0\n    ]\n    y = \\\n        a.b.c[1:5:2]\n    del a.b[0], x\n    return y",
    ];

    let invalid_samples = [
        // Leading indentation at top level
        "  x = 1\n",
        // Unindent mismatch (IndentationError)
        "if True:\n    x = 1\n  y = 2\n",
        // Mixed tabs and spaces (TabError)
        "if True:\n\tx = 1\n        y = 2\n",
        // Cannot assign to function call
        "f(1) = 2\n",
        // Cannot mix t-string and normal string literal concatenation
        "x = t\"a\" \"b\"\n",
        // Unparenthesized lambda inside f-string
        "x = f\"{lambda a: a}\"\n",
        // Unmatched `}` inside f-string
        "x = f\"}\"\n",
        // Leading zero decimal integer literal
        "x = 01\n",
        // Unparenthesized `except A, B as e:` is forbidden in PEP 758
        "try:\n    pass\nexcept ValueError, TypeError as e:\n    pass\n",
        // Cannot mix `except` and `except*` on the same `try`
        "try:\n    pass\nexcept ValueError:\n    pass\nexcept* KeyError:\n    pass\n",
    ];

    let mut expected = Vec::new();
    for sample in &valid_samples {
        let tree = parse_source(&compiled, sample).unwrap_or_else(|e| {
            panic!("python.ehwaz interp rejected valid sample:\n{sample}\nerr: {e}")
        });
        expected.push(format_sexpr(&tree, &compiled.hir, &compiled.schema));
    }
    for bad in &invalid_samples {
        parse_source(&compiled, bad)
            .expect_err(&format!("python.ehwaz interp should reject `{bad:?}`"));
    }

    let py_rs = emit_rust(&compiled).expect("emit Rust for python.ehwaz");
    let mut driver = String::from("fn main() {\n    use parser::*;\n");
    for (sample, exp) in valid_samples.iter().zip(expected.iter()) {
        driver.push_str(&format!(
            "    let p = parse({s}).expect(\"gen Python accepts valid\");\n    assert_eq!(p.tree().format_sexpr(), {e});\n",
            s = rust_escape(sample),
            e = rust_escape(exp),
        ));
    }
    for bad in &invalid_samples {
        driver.push_str(&format!(
            "    assert!(parse({s}).is_err(), \"gen Python rejects invalid\");\n",
            s = rust_escape(bad),
        ));
    }
    driver.push_str("    println!(\"ok\");\n}\n");
    assert_eq!(compile_and_run_rust(&py_rs, &driver).trim(), "ok");
}

#[test]
fn conformance_glr_disambiguation_and_hybrid_collapse() {
    let provider = MemorySourceProvider::new();

    // 1. Dangling else (`@longest(then_body)`), C-like block_item (`@prefer` on Decl vs ExprStmt),
    //    binary-vs-cast (`@prefer` on binary op over cast), plus multi-statement hybrid collapse!
    let grammar = r#"
use std.ascii.IDENT
use std.ws.WHITESPACE

skip WHITESPACE

start program = items:item*

item = decl ";"     -> DeclItem @prefer
     | stmt         -> StmtItem

decl = ty:IDENT "*"? name:IDENT

stmt = "if" "(" cond:expr ")" then_body:stmt "else" else_body:stmt -> IfElse @longest(then_body)
     | "if" "(" cond:expr ")" then_body:stmt                       -> IfOnly @longest(then_body)
     | "{" body:item* "}"                                          -> Block
     | expr ";"                                                    -> ExprStmt

expr = name:IDENT                   -> Var
     | "(" inner:expr ")"           -> Group
     > prefix
       "-" operand:expr             -> Neg
     | "*" operand:expr             -> Deref
     | "(" ty:IDENT ")" operand:expr -> Cast @avoid
     > left
       lhs:expr "*" rhs:expr        -> Mul @prefer
     > left
       lhs:expr "-" rhs:expr        -> Sub @prefer
"#;

    // Formatting idempotency with `@prefer`, `@avoid`, `@longest(field)`
    let fmt1 = format_source(grammar, 100).expect("format GLR disambig grammar");
    let fmt2 = format_source(&fmt1, 100).expect("re-format GLR disambig grammar");
    assert_eq!(fmt1, fmt2, "GLR disambig formatting must be idempotent");

    // Non-GLR engines must reject reachable disambiguation annotations with
    // E_ENGINE_UNSUPPORTED_FEATURE (council C8 / 8A).
    for engine in [
        EngineKind::Ll,
        EngineKind::Lalr,
        EngineKind::Ielr,
        EngineKind::Packrat,
    ] {
        let (_, diags) = compile_source("c_mini", "c_mini.ehwaz", grammar, engine, &provider)
            .expect_err(&format!(
                "engine {engine:?} must reject GLR disambiguation annotations"
            ));
        assert!(
            diags
                .errors()
                .any(|d| d.code == "E_ENGINE_UNSUPPORTED_FEATURE"),
            "engine {engine:?} missing E_ENGINE_UNSUPPORTED_FEATURE; got: {:?}",
            diags.errors().map(|d| d.code).collect::<Vec<_>>()
        );
    }

    let glr = compile_source(
        "c_mini",
        "c_mini.ehwaz",
        grammar,
        EngineKind::Glr,
        &provider,
    )
    .unwrap_or_else(|(sm, d)| panic!("GLR compile failed:\n{}", d.render_human(&sm, false)));

    let samples = [
        // Dangling else: `@longest(then_body)` attaches `else` to INNER `if` (making outer `then_body` longer)!
        "if (a) if (b) x; else y;",
        // C declaration vs multiplication: `@prefer` on DeclItem wins for `T * x;`
        "T * x;",
        // Cast vs binary subtraction: `(a) - b` chooses Sub (`@prefer`) over Cast (`@avoid`)
        "(a) - b;",
        // Unambiguous cast `(T) x;` still parses as Cast (recognition-preserving!)
        "(T) x;",
        // Multi-statement sequence exercising hybrid collapse back to DetFrame between ambiguities
        "T * x; if (a) if (b) (c) - d; else y; { (T) x; if (q) z; }",
    ];

    let mut expected = Vec::new();
    for s in &samples {
        let tree =
            parse_source(&glr, s).unwrap_or_else(|e| panic!("GLR interp failed on `{s}`: {e}"));
        expected.push(format_sexpr(&tree, &glr.hir, &glr.schema));
    }
    // Verify dangling else attached `else` to inner `if`: outer is `IfOnly`, inner is `IfElse`.
    assert!(
        expected[0].starts_with("(Program items=(StmtIfOnly"),
        "expected outer IfOnly for dangling else, got: {}",
        expected[0]
    );
    assert!(
        expected[0].contains("(StmtIfElse"),
        "expected inner IfElse for dangling else, got: {}",
        expected[0]
    );
    // Verify `T * x;` resolved to DeclItem and `(a) - b;` resolved to ExprSub.
    assert!(expected[1].contains("ItemDeclItem"), "got: {}", expected[1]);
    assert!(expected[2].contains("ExprSub"), "got: {}", expected[2]);
    assert!(expected[3].contains("ExprCast"), "got: {}", expected[3]);

    let glr_rs = emit_rust(&glr).expect("emit Rust for c_mini GLR");
    let mut driver = String::from("fn main() {\n    use parser::*;\n");
    for (s, exp) in samples.iter().zip(expected.iter()) {
        driver.push_str(&format!(
            "    let p = parse({s}).expect(\"gen GLR accepts disambiguated\");\n    assert_eq!(p.tree().format_sexpr(), {e});\n",
            s = rust_escape(s),
            e = rust_escape(exp),
        ));
    }
    driver.push_str("    println!(\"ok\");\n}\n");
    assert_eq!(compile_and_run_rust(&glr_rs, &driver).trim(), "ok");

    // 2. Council 6A non-leakage + strict tie rejection + downstream syntax error precedence (C4):
    //    `a`'s `@prefer` MUST NOT leak into unannotated parent `root`; tied `"x"` fails with
    //    E_PARSE_AMBIGUOUS, while `"x !"` fails with E_PARSE_UNEXPECTED (not E_PARSE_AMBIGUOUS)!
    let non_leak = r#"
skip /[ \t]+/
start root = a "y" | b "y"
a = "x" @prefer | "z"
b = "x"
"#;
    let glr_nl = compile_source("nl", "nl.ehwaz", non_leak, EngineKind::Glr, &provider)
        .expect("non_leak compiles");
    let err_tie = parse_source(&glr_nl, "x y").expect_err("equal-rank parent tie must fail");
    assert_eq!(err_tie.code, "E_PARSE_AMBIGUOUS");
    let err_syn = parse_source(&glr_nl, "x z").expect_err("downstream syntax error must win");
    assert_eq!(err_syn.code, "E_PARSE_UNEXPECTED");

    let nl_rs = emit_rust(&glr_nl).expect("emit Rust for non_leak");
    let nl_driver = r#"
fn main() {
    assert_eq!(parser::parse("x y").unwrap_err().code, "E_PARSE_AMBIGUOUS");
    assert_eq!(parser::parse("x z").unwrap_err().code, "E_PARSE_UNEXPECTED");
    println!("ok");
}
"#;
    assert_eq!(compile_and_run_rust(&nl_rs, nl_driver).trim(), "ok");

    // 3. Static epsilon disambiguation + cycle rejection in strict mode + finite fallback in recovery!
    let eps_grammar = r#"
start s = e "x"
e = a @prefer | b
a = ()
b = ()
"#;
    let glr_eps = compile_source("eps", "eps.ehwaz", eps_grammar, EngineKind::Glr, &provider)
        .expect("eps compiles");
    let t_eps = parse_source(&glr_eps, "x").expect("resolved epsilon parses strictly");
    let eps_sexpr = format_sexpr(&t_eps, &glr_eps.hir, &glr_eps.schema);
    assert!(
        eps_sexpr.contains("(A)"),
        "expected preferred A, got {eps_sexpr}"
    );
    let eps_rs = emit_rust(&glr_eps).expect("emit Rust for eps");
    let eps_driver = format!(
        "fn main() {{ let p = parser::parse(\"x\").unwrap(); assert_eq!(p.tree().format_sexpr(), {}); println!(\"ok\"); }}",
        rust_escape(&eps_sexpr)
    );
    assert_eq!(compile_and_run_rust(&eps_rs, &eps_driver).trim(), "ok");

    // Cyclic preferred branch: strict `parse` rejects with E_PARSE_AMBIGUOUS, recovery picks finite fallback!
    let cyc_grammar = r#"
start s = a
a = a @prefer | "x"
"#;
    let glr_cyc = compile_source("cyc", "cyc.ehwaz", cyc_grammar, EngineKind::Glr, &provider)
        .expect("cyc compiles");
    assert_eq!(
        parse_source(&glr_cyc, "x").unwrap_err().code,
        "E_PARSE_AMBIGUOUS"
    );
    let rec_cyc = parse_source_recovering(&glr_cyc, "x", RecoveryOptions::default());
    assert_eq!(rec_cyc.errors.len(), 1);
    assert_eq!(rec_cyc.errors[0].code, "E_PARSE_AMBIGUOUS");
    let cyc_sexpr = format_sexpr(&rec_cyc.tree, &glr_cyc.hir, &glr_cyc.schema);
    let cyc_rs = emit_rust(&glr_cyc).expect("emit Rust for cyc");
    let cyc_driver = format!(
        r#"fn main() {{
    assert_eq!(parser::parse("x").unwrap_err().code, "E_PARSE_AMBIGUOUS");
    let rep = parser::parse_recovering("x", parser::RecoveryOptions::default());
    assert_eq!(rep.errors.len(), 1);
    assert_eq!(rep.errors[0].code, "E_PARSE_AMBIGUOUS");
    assert_eq!(rep.tree().format_sexpr(), {});
    println!("ok");
}}"#,
        rust_escape(&cyc_sexpr)
    );
    assert_eq!(compile_and_run_rust(&cyc_rs, &cyc_driver).trim(), "ok");

    // 4. Single-arm untagged rule preservation (council C3) & E_DISAMBIG_FIELD compile validation (C7):
    let single_arm_if = r#"
skip /[ \t]+/
start s = "if" cond:"x" then_body:s ("else" else_body:s)? @longest(then_body)
        | "a"
"#;
    let glr_sa = compile_source("sa", "sa.ehwaz", single_arm_if, EngineKind::Glr, &provider)
        .expect("single-arm @longest compiles");
    let _ = parse_source(&glr_sa, "if x if x a else a").expect("single-arm dangling else resolves");

    let bad_field = r#"
start s = "a" @longest(missing_field)
"#;
    let (_, bad_diags) = compile_source("bf", "bf.ehwaz", bad_field, EngineKind::Glr, &provider)
        .expect_err("missing field in @longest must fail");
    assert!(bad_diags.errors().any(|d| d.code == "E_DISAMBIG_FIELD"));

    let dup_field = r#"
start s = x:"a" x:"b" @longest(x)
"#;
    let (_, dup_diags) = compile_source("df", "df.ehwaz", dup_field, EngineKind::Glr, &provider)
        .expect_err("multi-slot field in @longest must fail");
    assert!(dup_diags.errors().any(|d| d.code == "E_DISAMBIG_FIELD"));
}

fn compile_c_fixture(name: &str, engine: EngineKind) -> CompiledGrammar {
    let file = format!("{name}.ehwaz");
    let path = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("tests/fixtures/c")
        .join(&file);
    let source = fs::read_to_string(path).unwrap();
    assert_eq!(source, format_source(&source, 100).unwrap(), "{file}");
    let compiled = compile_source(name, &file, &source, engine, &FsSourceProvider)
        .unwrap_or_else(|(sm, d)| panic!("{file}:\n{}", d.render_human(&sm, false)));
    assert!(
        compiled.warnings.is_empty(),
        "{file}:\n{}",
        compiled.warnings.render_human(&compiled.hir.files, false)
    );
    compiled
}

#[test]
fn conformance_c_packrat_and_glr_parity() {
    let packrat = compile_c_fixture("c_packrat", EngineKind::Packrat);
    let glr = compile_c_fixture("c", EngineKind::Glr);
    let postfix = "int f(int x) { return p->a[0].f(x)++; }";

    let valid_samples = [
        // 1. Dangling else, typedef decl vs call, binary vs cast, chained binary vs cast
        r#"
typedef int T;
void free(void *);
int demo(int a, int b, int *p, int (*fn)(int)) {
    T *ptr;
    T (*fp)(int);
    free(*p);
    if (a)
        if (b) a = (a) - b;
        else b = (a) + (b) - 1;
    return (int) -b + (T) b + *(T *) p + (fn)(a);
}
"#,
        // 2. C11 / C17 / C23 features
        r#"
[[nodiscard]] constexpr int N = 4;
static_assert(N == 4, "size check");
enum Color : unsigned char { RED = 1, GREEN, BLUE, };
typeof(int) c23(typeof_unqual(const int) x) {
    _BitInt(12) b = 1'000 + 0b1010u + 0x1a'2bULL;
    int *p = nullptr;
    int arr[4] = {};
    int sel = _Generic(x, int: 1, default: 2);
    int tsel = _Generic(int, int: 1, default: 2);
    _Alignas(16) char buf[16];
    lbl:
    int y = sel + tsel + (int)b + (p == nullptr) + arr[0] + (int)sizeof(buf);
    return y;
end:
}
"#,
        // 3. GNU C extensions + K&R + inline asm + statement expr + computed goto + preprocessor line markers
        r#"
# 1 "gnu_test.c"
__extension__ typedef unsigned long long u64;
int __attribute__((unused)) __cdecl kr_fn(a, b)
    int a;
    int b;
{
    __label__ done;
    void *addr = &&done;
    _Complex double z = 3.0 + 1.0iF;
    double r = __real z + __imag z;
    int y = __extension__ ({ int t = a ?: b; t; });
    int arr[8] = { [0 ... 3] = 1, [4] = 2 };
    switch (y) {
        case 1 ... 10: goto *addr;
        default: break;
    }
    __asm__ volatile ("" : "+r"(y) : "r"(arr[0]) : "memory");
done:
    return y + (int)r;
}
"#,
        // 4. Regression checks from C AST parity: _Float128 typedef and __extension__ assign LHS
        r#"
typedef __float128 _Float128;
_Float128 f128_v;
void ext_assign(void) {
    int j;
    __extension__ j = 10LL;
}
"#,
        // 5. Regression checks for `&&` binary LogAnd vs GNU computed-goto LabelAddr cast
        r#"
int logand_vs_labeladdr(int *pIter, int iOff, int size, int a, int b, int c) {
    void *p = (void *) &&done;
    int r1 = (pIter) && iOff < size;
    int r2 = (a) && b + c;
    int r3 = (a) && (b) && c;
done:
    return r1 + r2 + r3 + (p != 0);
}
"#,
        "enum E { N = 1 }; struct S { enum E : N + 1; };",
        "enum E { N = 1 }; struct S { enum E : N * 2; };",
        "typedef int T; enum E : T; struct S { enum E : N << 2, y : 1; };",
        "typedef int T; int f(int x) { int T = 1; return (T) * x; }",
        "int f(void) { return (T)(void *)&x + (int)(T)y + (a) + (b) - 1; }",
        "static f(a) int a; { return a; }",
        "_Atomic(int) x; int _Atomic y;",
        postfix,
    ];

    let sexpr = |grammar: &CompiledGrammar, sample: &str| {
        let tree = parse_source(grammar, sample).unwrap_or_else(|e| panic!("{sample}: {e}"));
        format_sexpr(&tree, &grammar.hir, &grammar.schema)
    };
    let mut expected_sexprs = Vec::new();
    for sample in valid_samples {
        let expected = sexpr(&glr, sample);
        assert_eq!(sexpr(&packrat, sample), expected, "{sample}");
        expected_sexprs.push(expected);
    }

    // Structural disambiguation assertions on sample 0
    assert!(
        expected_sexprs[0].contains("(SelectionStmtIfOnly")
            && expected_sexprs[0].contains("(SelectionStmtIfElse"),
        "dangling else must attach to inner if: {}",
        expected_sexprs[0]
    );
    assert!(
        expected_sexprs[0].contains("(BlockItemBlockTypedefDecl"),
        "T *ptr; must parse as typedef decl"
    );
    assert!(
        expected_sexprs[0].contains("(BlockItemBlockTypedefParenDecl"),
        "T (*fp)(int); must parse as parenthesized typedef decl"
    );
    assert!(
        expected_sexprs[0].contains("(BinaryExprSub")
            && expected_sexprs[0].contains("(BinaryExprAdd"),
        "(a) - b and (a) + (b) - 1 must parse as binary ops"
    );
    assert_eq!(
        expected_sexprs[0].matches("(CastExprCast").count(),
        3,
        "only the 3 unambiguous casts `(int) -b`, `(T) b`, `(T *) p` must parse as Cast"
    );
    assert!(
        expected_sexprs[3].contains("(UnlabeledStmt (ExprStmt")
            && expected_sexprs[3].contains("(UnaryExprExtCast \"__extension__\"")
            && !expected_sexprs[3].contains("BlockImplicitDecl"),
        "`__extension__ j = 10LL;` must parse as ExprStmt(UnaryExprExtCast), not implicit-int decl: {}",
        expected_sexprs[3]
    );
    assert_eq!(
        expected_sexprs[4].matches("(CastExprCast").count(),
        1,
        "only `(void *) &&done` must parse as CastExprCast in sample 4: {}",
        expected_sexprs[4]
    );
    assert_eq!(
        expected_sexprs[4].matches("(UnaryExprLabelAddr").count(),
        1,
        "only `(void *) &&done` must parse as UnaryExprLabelAddr in sample 4: {}",
        expected_sexprs[4]
    );
    assert!(
        expected_sexprs[4].contains(
            "(CastExprCast \"(\" (TypeName (SpecQualBuiltin (BuiltinTypeSpec \"void\")) (AbstractDeclarator (Pointer \"*\"))) \")\" (UnaryExprLabelAddr \"&&\" \"done\"))"
        ),
        "`(void *) &&done` must parse as CastExprCast + UnaryExprLabelAddr: {}",
        expected_sexprs[4]
    );
    assert!(
        expected_sexprs[4].contains(
            "(Declarator (DirectDeclarator \"r1\")) \"=\" (Initializer (AssignExpr (CondExpr (BinaryExprLogAnd lhs=(PostfixExpr (PrimaryExpr \"(\" (Expr (AssignExpr (CondExpr (PostfixExpr (PrimaryExpr \"pIter\"))))) \")\")) \"&&\" rhs=(BinaryExprLt lhs=(PostfixExpr (PrimaryExpr \"iOff\")) \"<\" rhs=(PostfixExpr (PrimaryExpr \"size\")))))))"
        ),
        "`(pIter) && iOff < size` must parse as BinaryExprLogAnd with BinaryExprLt RHS: {}",
        expected_sexprs[4]
    );
    assert!(
        expected_sexprs[4].contains(
            "(Declarator (DirectDeclarator \"r2\")) \"=\" (Initializer (AssignExpr (CondExpr (BinaryExprLogAnd lhs=(PostfixExpr (PrimaryExpr \"(\" (Expr (AssignExpr (CondExpr (PostfixExpr (PrimaryExpr \"a\"))))) \")\")) \"&&\" rhs=(BinaryExprAdd lhs=(PostfixExpr (PrimaryExpr \"b\")) \"+\" rhs=(PostfixExpr (PrimaryExpr \"c\")))))))"
        ),
        "`(a) && b + c` must parse as BinaryExprLogAnd with BinaryExprAdd RHS: {}",
        expected_sexprs[4]
    );
    assert!(
        expected_sexprs[4].contains(
            "(Declarator (DirectDeclarator \"r3\")) \"=\" (Initializer (AssignExpr (CondExpr (BinaryExprLogAnd lhs=(BinaryExprLogAnd lhs=(PostfixExpr (PrimaryExpr \"(\" (Expr (AssignExpr (CondExpr (PostfixExpr (PrimaryExpr \"a\"))))) \")\")) \"&&\" rhs=(PostfixExpr (PrimaryExpr \"(\" (Expr (AssignExpr (CondExpr (PostfixExpr (PrimaryExpr \"b\"))))) \")\"))) \"&&\" rhs=(PostfixExpr (PrimaryExpr \"c\"))))))"
        ),
        "`(a) && (b) && c` must parse left-associatively as BinaryExprLogAnd: {}",
        expected_sexprs[4]
    );

    let invalid_samples = [
        "int f( { return 1; }",
        "int x = ;",
        "void f(void) { if (a) }",
        "struct S { int x };",
        "while (1) {}",
    ];
    let mut common = String::from("fn main() {\n");
    for (sample, exp) in valid_samples.iter().zip(&expected_sexprs) {
        common.push_str(&format!(
            "assert_eq!(parser::parse({sample:?}).unwrap().tree().format_sexpr(), {exp:?});\n"
        ));
    }
    for sample in invalid_samples {
        let err = parse_source(&glr, sample).unwrap_err();
        let peg = parse_source(&packrat, sample).unwrap_err();
        assert_eq!((peg.start, peg.end), (err.start, err.end), "{sample}");
        common.push_str(&format!(
            "let e = parser::parse({sample:?}).unwrap_err(); assert_eq!((e.start, e.end), ({}, {}));\n",
            err.start, err.end
        ));
    }

    // Walk reachable nodes only: speculative Packrat branches can leave arena entries.
    common.push_str(&format!("let p = parser::parse({postfix:?}).unwrap();\n"));
    common.push_str(
        r#"
    let mut stack = vec![p.root().node()];
    let mut bases = Vec::new();
    while let Some(node) = stack.pop() {
        if let Some(base) = node.child_node(parser::FieldId::Operand) {
            bases.push(base.text());
        }
        stack.extend(node.children());
    }
    assert_eq!(bases, ["p->a[0].f(x)", "p->a[0].f", "p->a[0]", "p->a", "p"]);
"#,
    );

    let mut glr_driver = common.clone();
    let mut packrat_driver = common;
    for (sample, reading) in [
        (
            "enum E { N = 1 }; struct S { enum E : N; };",
            r#"(EnumSpec "enum" "E" ":" (SpecQualTypedef "N"))"#,
        ),
        (
            "int _Atomic (x);",
            r#"(BuiltinTypeSpec "_Atomic" "(" (TypeName (SpecQualTypedef "x")) ")")"#,
        ),
    ] {
        let err = parse_source(&glr, sample).unwrap_err();
        assert_eq!(err.code, "E_PARSE_AMBIGUOUS");
        let chosen = sexpr(&packrat, sample);
        assert!(chosen.contains(reading), "{chosen}");
        glr_driver.push_str(&format!(
            "assert_eq!(parser::parse({sample:?}).unwrap_err().code, \"E_PARSE_AMBIGUOUS\");\n"
        ));
        packrat_driver.push_str(&format!(
            "assert_eq!(parser::parse({sample:?}).unwrap().tree().format_sexpr(), {chosen:?});\n"
        ));
    }
    for (grammar, mut driver) in [(&glr, glr_driver), (&packrat, packrat_driver)] {
        driver.push_str("println!(\"ok\");\n}\n");
        assert_eq!(
            compile_and_run_rust(&emit_rust(grammar).unwrap(), &driver).trim(),
            "ok"
        );
    }
}

#[test]
fn conformance_ci_literals_and_tagged_delimiters() {
    let provider = MemorySourceProvider::new();
    let grammar = r#"
skip /[ \t\r\n]+/

DOLLAR_OPEN = /\$(?:[a-zA-Z_][a-zA-Z0-9_]*)?\$/ -> push(DOLLAR_STR, tag)
IDENT       = /[a-zA-Z_][a-zA-Z0-9_]*/

mode DOLLAR_STR {
    eof error
    DOLLAR_CLOSE = /\$(?:[a-zA-Z_][a-zA-Z0-9_]*)?\$/ -> match_tag(else: skip) pop
    skip /[^$]+/
    skip /\$/
}

start query = "SELECT"i cols:item ("," cols:item)* "FROM"i tbl:IDENT ";"

item = col:IDENT               -> Col
     | DOLLAR_OPEN DOLLAR_CLOSE -> DollarStr
"#;

    let fmt1 = format_source(grammar, 100).expect("format E5 grammar");
    let fmt2 = format_source(&fmt1, 100).expect("re-format E5 grammar");
    assert_eq!(fmt1, fmt2, "E5 formatting must be idempotent");
    assert!(fmt1.contains("\"SELECT\"i"));
    assert!(fmt1.contains("push(DOLLAR_STR, tag)"));
    assert!(fmt1.contains("match_tag(else: skip)"));

    let valid_samples = [
        "SELECT a, $$hello world$$ FROM users;",
        "select x, $fn$ SELECT $$nested$$ and $other$ and $bare $fn$ from T;",
        "SeLeCt col, $tag_1$ body $tag_2$ $tag_1$ FrOm tbl;",
    ];
    let invalid_samples = [
        "SELECT $fn$ unclosed $$ FROM t;",
        "SELECT $a$ wrong tag $b$ FROM t;",
        "SELECT FROM t;",
    ];

    let mut baseline: Option<Vec<String>> = None;
    for engine in [
        EngineKind::Ll,
        EngineKind::Lalr,
        EngineKind::Ielr,
        EngineKind::Glr,
        EngineKind::Packrat,
    ] {
        let compiled = compile_source("pg_mini", "pg_mini.ehwaz", grammar, engine, &provider)
            .unwrap_or_else(|(sm, d)| {
                panic!("engine {engine:?} failed:\n{}", d.render_human(&sm, false))
            });
        let mut sexprs = Vec::new();
        for s in &valid_samples {
            let tree = parse_source(&compiled, s)
                .unwrap_or_else(|e| panic!("interp {engine:?} failed on `{s}`: {e}"));
            sexprs.push(format_sexpr(&tree, &compiled.hir, &compiled.schema));
        }
        for bad in &invalid_samples {
            assert!(
                parse_source(&compiled, bad).is_err(),
                "interp {engine:?} unexpectedly accepted `{bad}`"
            );
        }
        if let Some(ref exp) = baseline {
            assert_eq!(&sexprs, exp, "cross-engine parity mismatch on {engine:?}");
        } else {
            baseline = Some(sexprs.clone());
        }

        // Verify generated Rust parity on LALR and IELR (plus LL)
        if matches!(engine, EngineKind::Ll | EngineKind::Lalr | EngineKind::Ielr) {
            let rs = emit_rust(&compiled).expect("emit Rust for E5");
            let mut driver = String::from("fn main() {\n");
            for (s, exp) in valid_samples.iter().zip(sexprs.iter()) {
                driver.push_str(&format!(
                    "    let p = parser::parse({s}).expect(\"gen E5 accepts\");\n    assert_eq!(p.tree().format_sexpr(), {e});\n",
                    s = rust_escape(s),
                    e = rust_escape(exp),
                ));
            }
            for bad in &invalid_samples {
                driver.push_str(&format!(
                    "    assert!(parser::parse({s}).is_err(), \"gen E5 rejects\");\n",
                    s = rust_escape(bad),
                ));
            }
            driver.push_str("    println!(\"ok\");\n}\n");
            assert_eq!(compile_and_run_rust(&rs, &driver).trim(), "ok");
        }
    }
}

#[test]
fn conformance_postgresql_18_grammar_and_parity() {
    let grammar_path =
        Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/postgresql/postgresql.ehwaz");
    let source = fs::read_to_string(&grammar_path).expect("read postgresql.ehwaz");

    // Formatting idempotency at canonical width 100
    let formatted = format_source(&source, 100).expect("format postgresql.ehwaz");
    assert_eq!(
        source, formatted,
        "postgresql.ehwaz must be canonically formatted at width 100"
    );

    let provider = FsSourceProvider;
    let lalr_compiled = compile_source(
        "postgresql",
        "postgresql.ehwaz",
        &source,
        EngineKind::Lalr,
        &provider,
    )
    .unwrap_or_else(|(sm, d)| {
        panic!(
            "postgresql.ehwaz LALR compile failed:\n{}",
            d.render_human(&sm, false)
        )
    });
    assert!(
        lalr_compiled.warnings.is_empty(),
        "postgresql.ehwaz must compile with zero warnings/conflicts under LALR:\n{}",
        lalr_compiled
            .warnings
            .render_human(&lalr_compiled.hir.files, false)
    );
    let compiled = compile_source(
        "postgresql",
        "postgresql.ehwaz",
        &source,
        EngineKind::Ielr,
        &provider,
    )
    .unwrap_or_else(|(sm, d)| {
        panic!(
            "postgresql.ehwaz IELR compile failed:\n{}",
            d.render_human(&sm, false)
        )
    });
    assert!(
        compiled.warnings.is_empty(),
        "postgresql.ehwaz must compile with zero warnings under IELR:\n{}",
        compiled.warnings.render_human(&compiled.hir.files, false)
    );

    let valid_samples = [
        // 1. Recursive CTE + Window + SQL/JSON + SQL/XML + nested block comment
        r#"
/* outer /* nested */ comment */
WITH RECURSIVE tree(id, depth) AS MATERIALIZED (
    SELECT 1, 0
    UNION ALL
    SELECT id + 1, depth + 1 FROM tree WHERE depth < 5
)
SEARCH DEPTH FIRST BY id SET ord
SELECT
    t.id,
    sum(t.depth) OVER (PARTITION BY t.depth ORDER BY t.id ROWS BETWEEN 1 PRECEDING AND CURRENT ROW) AS running,
    JSON_OBJECT('id': t.id, 'ok': true ABSENT ON NULL WITH UNIQUE KEYS RETURNING jsonb) AS j,
    '{"a":1}' IS JSON OBJECT WITH UNIQUE KEYS AS is_obj,
    XMLELEMENT(NAME row, XMLATTRIBUTES(t.id AS id), t.depth) AS x
FROM tree t
LEFT JOIN generate_series(1, 3) WITH ORDINALITY AS gs(v, ord) ON gs.v = t.id
ORDER BY t.id DESC NULLS LAST
FETCH FIRST 5 ROWS WITH TIES;
"#,
        // 2. PG 18 DML: INSERT ON CONFLICT RETURNING WITH (OLD/NEW), UPDATE multi-assign, MERGE
        r#"
INSERT INTO accounts (id, balance)
VALUES (1, 100), (2, DEFAULT)
ON CONFLICT (id) WHERE balance >= 0
DO UPDATE SET balance = EXCLUDED.balance
RETURNING WITH (OLD AS o, NEW AS n) o.balance, n.balance;

UPDATE accounts SET (balance, updated_at) = (balance + 50, DEFAULT) WHERE id = $1 RETURNING *;

MERGE INTO accounts AS a
USING (VALUES (1, 200)) AS v(id, amt)
ON a.id = v.id
WHEN MATCHED AND v.amt > 0 THEN UPDATE SET balance = a.balance + v.amt
WHEN NOT MATCHED BY SOURCE THEN DELETE
WHEN NOT MATCHED THEN INSERT (id, balance) VALUES (v.id, v.amt)
RETURNING merge_action(), a.id;
"#,
        // 3. PG 18 DDL + tag-matched dollar-quoted function body + temporal PK + virtual generated col + NOT ENFORCED
        r#"
CREATE TABLE IF NOT EXISTS bookings (
    id int GENERATED ALWAYS AS IDENTITY,
    room_id int NOT NULL,
    during daterange NOT NULL,
    summary text GENERATED ALWAYS AS (room_id::text || ':' || during::text) VIRTUAL,
    PRIMARY KEY (room_id, during WITHOUT OVERLAPS),
    CONSTRAINT chk_room CHECK (room_id > 0) NOT ENFORCED
) PARTITION BY RANGE (room_id);

CREATE OR REPLACE FUNCTION calc_fee(a IN int, b OUT int)
RETURNS int
LANGUAGE plpgsql
STABLE
AS $fn$
BEGIN
    /* $$ nested dollar $$ */
    b := a * 2;
    RETURN b;
END;
$fn$;

ALTER TABLE ONLY bookings
    ADD CONSTRAINT fk_room FOREIGN KEY (room_id, PERIOD during) REFERENCES rooms (id, PERIOD active_during),
    ALTER COLUMN id SET GENERATED BY DEFAULT SET INCREMENT BY 2 RESTART;

DROP TABLE IF EXISTS bookings CASCADE;
"#,
        // 4. Transactions, SET/SHOW, GRANT/REVOKE, COPY, EXPLAIN
        r#"
BEGIN TRANSACTION ISOLATION LEVEL SERIALIZABLE READ ONLY DEFERRABLE;
SET LOCAL SESSION AUTHORIZATION 'app_user';
EXPLAIN (ANALYZE, BUFFERS, FORMAT JSON) SELECT * FROM JSON_TABLE(jsonb '[{"a":1}]', '$[*]' COLUMNS (a int PATH '$.a' DEFAULT 0 ON EMPTY));
GRANT SELECT, UPDATE (balance) ON TABLE accounts TO app_role WITH GRANT OPTION;
COPY accounts (id, balance) FROM STDIN WITH (FORMAT csv, HEADER match, NULL '');
COMMIT AND CHAIN;
"#,
        // 5. Legacy two-argument / array-argument json_object(...) function call
        "SELECT json_object('{a,1}');",
    ];

    let invalid_samples = [
        "SELECT 1 + FROM users;",
        "SELECT $fn$ unclosed $$ FROM t;",
        "SELECT /* unclosed /* nested */ comment 1;",
        "CREATE TABLE (id int);",
        "INSERT INTO t VALUES (1, 2) ON CONFLICT DO;",
        "COPY x TO stdout WHERE a = 1;",
        "ALTER TABLE t SET WITH OIDS;",
        "CREATE SCHEMA IF NOT EXISTS s CREATE TABLE t (a int);",
        "ALTER DOMAIN d ADD CONSTRAINT c CHECK (value > 0) NOT ENFORCED;",
    ];

    let mut expected_sexprs = Vec::new();
    for (idx, sample) in valid_samples.iter().enumerate() {
        let tree = parse_source(&compiled, sample)
            .unwrap_or_else(|e| panic!("PG 18 IELR interp failed on sample {idx}: {e}"));
        expected_sexprs.push(format_sexpr(&tree, &compiled.hir, &compiled.schema));
    }

    assert!(
        expected_sexprs[0].contains("(SelectStmt")
            && expected_sexprs[1].contains("(InsertStmt")
            && expected_sexprs[1].contains("(UpdateStmt")
            && expected_sexprs[1].contains("(MergeStmt")
            && expected_sexprs[2].contains("(CreateStmt")
            && expected_sexprs[2].contains("(AlterStmt")
            && expected_sexprs[2].contains("(DropStmt")
            && expected_sexprs[3].contains("(TransactionStmt")
            && expected_sexprs[3].contains("(ExplainStmt")
            && expected_sexprs[3].contains("(GrantStmt")
            && expected_sexprs[3].contains("(CopyStmt")
            && expected_sexprs[4].contains("(JsonObjectAfterAExprLegacyFunc"),
        "expected top-level PostgreSQL statement CST nodes in interpreter output"
    );

    for bad in &invalid_samples {
        assert!(
            parse_source(&compiled, bad).is_err(),
            "PG 18 IELR interp unexpectedly accepted invalid SQL: `{bad}`"
        );
    }

    // Interpreter == generated Rust CST parity (including CombTable compression)
    let rust_src = emit_rust(&compiled).expect("emit Rust for postgresql.ehwaz");
    let mut driver = String::from("fn main() {\n");
    for (sample, exp) in valid_samples.iter().zip(expected_sexprs.iter()) {
        driver.push_str(&format!(
            "    let p = parser::parse({s}).expect(\"gen PG18 IELR accepts valid sample\");\n    assert_eq!(p.tree().format_sexpr(), {e});\n",
            s = rust_escape(sample),
            e = rust_escape(exp),
        ));
    }
    for bad in &invalid_samples {
        driver.push_str(&format!(
            "    assert!(parser::parse({s}).is_err(), \"gen PG18 IELR rejects invalid SQL\");\n",
            s = rust_escape(bad),
        ));
    }
    driver.push_str("    println!(\"ok\");\n}\n");
    assert_eq!(compile_and_run_rust(&rust_src, &driver).trim(), "ok");
}
