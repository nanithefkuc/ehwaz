use std::fs;
use std::process::Command;

const CALC_GRAMMAR: &str = r#"
use std.ascii.IDENT
use std.num.UINT
use std.ws.WHITESPACE

skip WHITESPACE

start program = stmts:stmt*

stmt = "let" name:IDENT "=" value:expr ";" -> Let
     | value:expr ";"                     -> Expr

expr = UINT                               -> Int
     | IDENT                              -> Var
     > right
       lhs:expr "^" rhs:expr              -> Pow
     > prefix
       "-" operand:expr                   -> Neg
     > left
       lhs:expr "*" rhs:expr              -> Mul
     > left
       lhs:expr "+" rhs:expr              -> Add
"#;

#[test]
fn cli_smoke_end_to_end() {
    let dir = tempfile::tempdir().expect("create tempdir");
    let grammar_path = dir.path().join("calc.ehwaz");
    let bad_grammar_path = dir.path().join("bad.ehwaz");
    let unformatted_path = dir.path().join("messy.ehwaz");
    let sample_path = dir.path().join("sample.txt");
    let gen_ll_path = dir.path().join("calc_ll.rs");
    let gen_lr_path = dir.path().join("calc_lr.rs");
    let gen_ielr_path = dir.path().join("calc_ielr.rs");
    let gen_glr_path = dir.path().join("calc_glr.rs");
    let gen_packrat_path = dir.path().join("calc_packrat.rs");

    fs::write(&grammar_path, CALC_GRAMMAR).expect("write calc.ehwaz");
    fs::write(
        &bad_grammar_path,
        "use std.ws.WHITESPACE\nskip WHITESPACE\nstart a = a \"x\" | \"y\"\n",
    )
    .expect("write bad.ehwaz");
    fs::write(
        &unformatted_path,
        "use std.ws.WHITESPACE; skip WHITESPACE; start expr = a:\"x\" -> X | b:\"yy\" -> Y;",
    )
    .expect("write messy.ehwaz");
    fs::write(&sample_path, "let x = -2^2 + 3 * 4; x;").expect("write sample.txt");

    let bin = env!("CARGO_BIN_EXE_ehwaz");

    // 1. ehwaz check --engine ll,lalr,ielr,glr,packrat
    let check_ok = Command::new(bin)
        .args(["check"])
        .arg(&grammar_path)
        .args(["--engine", "ll,lalr,ielr,glr,packrat"])
        .output()
        .expect("run check ok");
    assert!(
        check_ok.status.success(),
        "check ok failed: {}",
        String::from_utf8_lossy(&check_ok.stderr)
    );
    let check_stdout = String::from_utf8_lossy(&check_ok.stdout);
    assert!(check_stdout.contains("checked: ll, lalr, ielr, glr, packrat"));

    // 2. ehwaz check bad.ehwaz --diagnostic-format json
    let check_bad = Command::new(bin)
        .args(["check"])
        .arg(&bad_grammar_path)
        .args(["--diagnostic-format", "json"])
        .output()
        .expect("run check bad json");
    assert!(
        !check_bad.status.success(),
        "left-recursive LL grammar must fail check"
    );
    let bad_stderr = String::from_utf8_lossy(&check_bad.stderr);
    let trimmed = bad_stderr.trim();
    assert!(
        trimmed.starts_with('[') && trimmed.ends_with(']'),
        "expected JSON diagnostic array, got: {trimmed}"
    );
    assert!(trimmed.contains("E_LL_LEFT_RECURSION"));

    // 3. ehwaz fmt --check / --write / --check
    let fmt_check_before = Command::new(bin)
        .args(["fmt"])
        .arg(&unformatted_path)
        .args(["--check"])
        .output()
        .expect("run fmt --check before");
    assert!(!fmt_check_before.status.success());

    let fmt_write = Command::new(bin)
        .args(["fmt"])
        .arg(&unformatted_path)
        .args(["--write"])
        .output()
        .expect("run fmt --write");
    assert!(
        fmt_write.status.success(),
        "fmt --write failed: {}",
        String::from_utf8_lossy(&fmt_write.stderr)
    );

    let fmt_check_after = Command::new(bin)
        .args(["fmt"])
        .arg(&unformatted_path)
        .args(["--check"])
        .output()
        .expect("run fmt --check after");
    assert!(
        fmt_check_after.status.success(),
        "fmt --check after --write failed"
    );

    // 4. ehwaz parse --engine ll --tree vs --engine lalr --tree
    let parse_ll = Command::new(bin)
        .args(["parse"])
        .arg(&grammar_path)
        .arg(&sample_path)
        .args(["--engine", "ll", "--tree"])
        .output()
        .expect("run parse ll");
    assert!(
        parse_ll.status.success(),
        "parse ll failed: {}",
        String::from_utf8_lossy(&parse_ll.stderr)
    );

    let parse_lr = Command::new(bin)
        .args(["parse"])
        .arg(&grammar_path)
        .arg(&sample_path)
        .args(["--engine", "lalr", "--tree"])
        .output()
        .expect("run parse lalr");
    assert!(
        parse_lr.status.success(),
        "parse lalr failed: {}",
        String::from_utf8_lossy(&parse_lr.stderr)
    );
    let parse_ielr = Command::new(bin)
        .args(["parse"])
        .arg(&grammar_path)
        .arg(&sample_path)
        .args(["--engine", "ielr", "--tree"])
        .output()
        .expect("run parse ielr");
    assert!(
        parse_ielr.status.success(),
        "parse ielr failed: {}",
        String::from_utf8_lossy(&parse_ielr.stderr)
    );
    let parse_glr = Command::new(bin)
        .args(["parse"])
        .arg(&grammar_path)
        .arg(&sample_path)
        .args(["--engine", "glr", "--tree"])
        .output()
        .expect("run parse glr");
    assert!(
        parse_glr.status.success(),
        "parse glr failed: {}",
        String::from_utf8_lossy(&parse_glr.stderr)
    );
    let parse_packrat = Command::new(bin)
        .args(["parse"])
        .arg(&grammar_path)
        .arg(&sample_path)
        .args(["--engine", "packrat", "--tree"])
        .output()
        .expect("run parse packrat");
    assert!(
        parse_packrat.status.success(),
        "parse packrat failed: {}",
        String::from_utf8_lossy(&parse_packrat.stderr)
    );
    assert_eq!(parse_ll.stdout, parse_lr.stdout);
    assert_eq!(parse_ll.stdout, parse_ielr.stdout);
    assert_eq!(parse_ll.stdout, parse_glr.stdout);
    assert_eq!(parse_ll.stdout, parse_packrat.stdout);
    let tree_str = String::from_utf8_lossy(&parse_ll.stdout);
    assert!(tree_str.contains("ExprNeg") && tree_str.contains("ExprPow"));

    // 5. ehwaz generate --engine ll/lalr/ielr/glr/packrat --out ... + verify with rustc -D warnings
    for (engine, out_path) in [
        ("ll", &gen_ll_path),
        ("lalr", &gen_lr_path),
        ("ielr", &gen_ielr_path),
        ("glr", &gen_glr_path),
        ("packrat", &gen_packrat_path),
    ] {
        let gen_out = Command::new(bin)
            .args(["generate"])
            .arg(&grammar_path)
            .args(["--engine", engine, "--out"])
            .arg(out_path)
            .output()
            .expect("run generate");
        assert!(
            gen_out.status.success(),
            "generate {engine} failed: {}",
            String::from_utf8_lossy(&gen_out.stderr)
        );
        let rlib = dir.path().join(format!("libcalc_{engine}.rlib"));
        let rustc_out = Command::new("rustc")
            .args(["--edition", "2024", "--crate-type", "lib", "-D", "warnings"])
            .arg(out_path)
            .args(["-o"])
            .arg(&rlib)
            .output()
            .expect("compile generated CLI output");
        assert!(
            rustc_out.status.success(),
            "rustc failed for {engine}: {}",
            String::from_utf8_lossy(&rustc_out.stderr)
        );
    }

    // 6. ehwaz inspect --engine lalr --facts --states --dfa --schema
    let inspect = Command::new(bin)
        .args(["inspect"])
        .arg(&grammar_path)
        .args([
            "--engine", "lalr", "--facts", "--states", "--dfa", "--schema",
        ])
        .output()
        .expect("run inspect");
    assert!(
        inspect.status.success(),
        "inspect failed: {}",
        String::from_utf8_lossy(&inspect.stderr)
    );
    let inspect_stdout = String::from_utf8_lossy(&inspect.stdout);
    for section in ["== Facts ==", "== States ==", "== DFA ==", "== Schema =="] {
        assert!(
            inspect_stdout.contains(section),
            "missing section {section} in:\n{inspect_stdout}"
        );
    }

    // 7. ehwaz inspect --engine ielr --states
    let inspect_ielr = Command::new(bin)
        .args(["inspect"])
        .arg(&grammar_path)
        .args(["--engine", "ielr", "--states"])
        .output()
        .expect("run inspect ielr");
    assert!(
        inspect_ielr.status.success(),
        "inspect ielr failed: {}",
        String::from_utf8_lossy(&inspect_ielr.stderr)
    );
    let inspect_ielr_stdout = String::from_utf8_lossy(&inspect_ielr.stdout);
    assert!(inspect_ielr_stdout.contains("engine: ielr"));
    assert!(inspect_ielr_stdout.contains("split_states:"));

    // 8. ehwaz inspect --engine glr/packrat --states
    let inspect_glr = Command::new(bin)
        .args(["inspect"])
        .arg(&grammar_path)
        .args(["--engine", "glr", "--states"])
        .output()
        .expect("run inspect glr");
    assert!(inspect_glr.status.success());
    let inspect_glr_stdout = String::from_utf8_lossy(&inspect_glr.stdout);
    assert!(inspect_glr_stdout.contains("engine: glr"));
    assert!(inspect_glr_stdout.contains("rn_reductions:"));

    let inspect_packrat = Command::new(bin)
        .args(["inspect"])
        .arg(&grammar_path)
        .args(["--engine", "packrat", "--states"])
        .output()
        .expect("run inspect packrat");
    assert!(inspect_packrat.status.success());
    let inspect_packrat_stdout = String::from_utf8_lossy(&inspect_packrat.stdout);
    assert!(inspect_packrat_stdout.contains("engine: packrat"));
    assert!(inspect_packrat_stdout.contains("warnings:"));
}

#[test]
fn cli_ielr_resolves_lr1_not_lalr1_grammar() {
    let lr1_only_grammar = r#"
use std.ws.WHITESPACE
skip WHITESPACE

start s = "a" a "d" -> S1
        | "b" b "d" -> S2
        | "a" b "e" -> S3
        | "b" a "e" -> S4

a = v:"c"
b = v:"c"
"#;
    let dir = tempfile::tempdir().expect("create tempdir");
    let grammar_path = dir.path().join("lr1_only.ehwaz");
    let sample_path = dir.path().join("sample.txt");
    fs::write(&grammar_path, lr1_only_grammar).expect("write lr1_only.ehwaz");
    fs::write(&sample_path, "a c e").expect("write sample.txt");

    let bin = env!("CARGO_BIN_EXE_ehwaz");

    let lalr_check = Command::new(bin)
        .args(["check"])
        .arg(&grammar_path)
        .args(["--engine", "lalr"])
        .output()
        .expect("run lalr check");
    assert!(
        !lalr_check.status.success(),
        "LALR check must fail on LR(1)\\LALR(1) grammar"
    );

    let ielr_check = Command::new(bin)
        .args(["check"])
        .arg(&grammar_path)
        .args(["--engine", "ielr"])
        .output()
        .expect("run ielr check");
    assert!(
        ielr_check.status.success(),
        "IELR check failed: {}",
        String::from_utf8_lossy(&ielr_check.stderr)
    );

    let parse_out = Command::new(bin)
        .args(["parse"])
        .arg(&grammar_path)
        .arg(&sample_path)
        .args(["--engine", "ielr", "--tree"])
        .output()
        .expect("run ielr parse");
    assert!(
        parse_out.status.success(),
        "IELR parse failed: {}",
        String::from_utf8_lossy(&parse_out.stderr)
    );
    let stdout = String::from_utf8_lossy(&parse_out.stdout);
    assert_eq!(stdout.trim(), "(SS3 \"a\" (B v=\"c\") \"e\")");
}

#[test]
fn cli_glr_and_packrat_unbounded_lookahead() {
    let grammar = r#"
use std.ascii.IDENT
use std.ws.WHITESPACE
skip WHITESPACE

start expr = "(" (params:IDENT ("," params:IDENT)*)? ")" "=>" body:expr -> Arrow
           | "(" items:expr ("," items:expr)* ")"                       -> Tuple
           | name:IDENT                                                 -> Var
"#;
    let dir = tempfile::tempdir().expect("create tempdir");
    let grammar_path = dir.path().join("arrow.ehwaz");
    let sample_path = dir.path().join("sample.txt");
    fs::write(&grammar_path, grammar).expect("write arrow.ehwaz");
    fs::write(&sample_path, "(a, b, c) => c").expect("write sample.txt");

    let bin = env!("CARGO_BIN_EXE_ehwaz");
    for engine in ["ll", "lalr", "ielr"] {
        let chk = Command::new(bin)
            .args(["check"])
            .arg(&grammar_path)
            .args(["--engine", engine])
            .output()
            .expect("run bounded check");
        assert!(
            !chk.status.success(),
            "{engine} should reject unbounded arrow grammar"
        );
    }

    let glr_parse = Command::new(bin)
        .args(["parse"])
        .arg(&grammar_path)
        .arg(&sample_path)
        .args(["--engine", "glr", "--tree"])
        .output()
        .expect("run glr parse");
    assert!(
        glr_parse.status.success(),
        "glr parse failed: {}",
        String::from_utf8_lossy(&glr_parse.stderr)
    );

    let packrat_parse = Command::new(bin)
        .args(["parse"])
        .arg(&grammar_path)
        .arg(&sample_path)
        .args(["--engine", "packrat", "--tree"])
        .output()
        .expect("run packrat parse");
    assert!(
        packrat_parse.status.success(),
        "packrat parse failed: {}",
        String::from_utf8_lossy(&packrat_parse.stderr)
    );

    assert_eq!(glr_parse.stdout, packrat_parse.stdout);
    let tree = String::from_utf8_lossy(&glr_parse.stdout);
    assert!(tree.contains("ExprArrow"));
}

#[test]
fn cli_check_engine_all_and_stderr_warnings() {
    let grammar = r#"
use std.ws.WHITESPACE
skip WHITESPACE

start entry = opt | "tail" ;
opt = "head"? ;
unused = "never" ;
"#;
    let dir = tempfile::tempdir().expect("create tempdir");
    let grammar_path = dir.path().join("warnings.ehwaz");
    fs::write(&grammar_path, grammar).expect("write warnings.ehwaz");

    let bin = env!("CARGO_BIN_EXE_ehwaz");

    let chk_all = Command::new(bin)
        .args(["check"])
        .arg(&grammar_path)
        .args(["--engine", "all"])
        .output()
        .expect("run check --engine all");
    assert!(
        chk_all.status.success(),
        "check --engine all failed: {}",
        String::from_utf8_lossy(&chk_all.stderr)
    );
    let stdout_all = String::from_utf8_lossy(&chk_all.stdout);
    assert!(
        stdout_all.contains("checked: ll, lalr, ielr, glr, packrat"),
        "unexpected stdout: {stdout_all}"
    );
    let stderr_all = String::from_utf8_lossy(&chk_all.stderr);
    assert!(stderr_all.contains("W_GRAMMAR_UNREACHABLE"));
    assert!(stderr_all.contains("W_PEG_SHADOWED_ARM"));

    let chk_json = Command::new(bin)
        .args(["check"])
        .arg(&grammar_path)
        .args(["--engine", "packrat", "--diagnostic-format", "json"])
        .output()
        .expect("run check --diagnostic-format json");
    assert!(chk_json.status.success());
    let stderr_json = String::from_utf8_lossy(&chk_json.stderr);
    assert!(stderr_json.contains("\"W_GRAMMAR_UNREACHABLE\""));
    assert!(stderr_json.contains("\"W_PEG_SHADOWED_ARM\""));

    let gen_pk = Command::new(bin)
        .args(["generate"])
        .arg(&grammar_path)
        .args(["--engine", "packrat"])
        .output()
        .expect("run generate --engine packrat");
    assert!(gen_pk.status.success());
    let gen_stdout = String::from_utf8_lossy(&gen_pk.stdout);
    let gen_stderr = String::from_utf8_lossy(&gen_pk.stderr);
    assert!(gen_stdout.contains("pub fn parse"));
    assert!(!gen_stdout.contains("W_GRAMMAR_UNREACHABLE"));
    assert!(gen_stderr.contains("W_GRAMMAR_UNREACHABLE"));
    assert!(gen_stderr.contains("W_PEG_SHADOWED_ARM"));

    let insp = Command::new(bin)
        .args(["inspect"])
        .arg(&grammar_path)
        .args(["--engine", "packrat", "--states"])
        .output()
        .expect("run inspect --states");
    assert!(insp.status.success());
    let insp_stdout = String::from_utf8_lossy(&insp.stdout);
    assert!(
        insp_stdout.contains("warnings: 2"),
        "unexpected inspect output:\n{insp_stdout}"
    );
    assert!(
        insp_stdout.contains("W_GRAMMAR_UNREACHABLE"),
        "unexpected inspect output:\n{insp_stdout}"
    );
    assert!(
        insp_stdout.contains("W_PEG_SHADOWED_ARM"),
        "unexpected inspect output:\n{insp_stdout}"
    );
}
