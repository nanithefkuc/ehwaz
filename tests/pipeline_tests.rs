use std::fs;
use std::path::PathBuf;
use tempfile::TempDir;

fn make_args(
    input: PathBuf,
    out_dir: PathBuf,
    target: &str,
    lib: bool,
    entry: Option<String>,
) -> ehwaz::cli::Args {
    ehwaz::cli::Args {
        input,
        target: target.to_string(),
        out_dir,
        emit_ir: false,
        lib,
        entry,
        package: "com.ehwaz.generated".to_string(),
        skip_passes: None,
        keep_trivia: false,
    }
}

fn write_grammar(dir: &std::path::Path, name: &str, source: &str) -> PathBuf {
    let path = dir.join(name);
    fs::write(&path, source).expect("write grammar");
    path
}

#[test]
fn unsupported_ast_shape_reports_source_span_before_codegen() {
    let temp = TempDir::new().expect("temp dir");
    let source = "%grammar BadAst\n%start root\nroot = value:ONE | TWO\nONE = \"1\"\nTWO = \"2\"\n";
    let grammar = write_grammar(temp.path(), "bad-ast.ehwaz", source);
    let args = make_args(grammar, temp.path().join("out"), "rust", false, None);

    let error = ehwaz::pipeline::run(&args).expect_err("unsupported AST must fail analysis");
    let message = error.to_string();
    assert!(message.contains("labeled in only some alternatives"));
    assert!(message.contains("bytes 35..44"), "{message}");
    assert!(!temp.path().join("out/parser.rs").exists());
}

#[test]
fn labeled_lalr_ast_is_rejected_for_every_target() {
    let source = "%grammar BadLalr\n%type LALR\n%start root\nroot = value:TOKEN\nTOKEN = \"x\"\n";
    for target in ["rust", "kotlin"] {
        let temp = TempDir::new().expect("temp dir");
        let grammar = write_grammar(temp.path(), "bad-lalr.ehwaz", source);
        let args = make_args(grammar, temp.path().join("out"), target, false, None);

        let error = ehwaz::pipeline::run(&args).expect_err("labeled LALR must fail analysis");
        let message = error.to_string();
        assert!(message.contains("AST fields are not supported for LALR"));
        assert!(message.contains("bytes "), "{message}");
    }
}

#[test]
fn pipeline_run_generates_rust_parser() {
    let temp = TempDir::new().expect("temp dir");
    let grammar = write_grammar(
        temp.path(),
        "arith.ehwaz",
        "%grammar Arith\n%start expr\n%skip WHITESPACE\n@import std.NUMBER\n@import std.WHITESPACE\nexpr = NUMBER\n",
    );
    let out_dir = temp.path().join("out");
    let args = make_args(grammar, out_dir.clone(), "rust", false, None);

    ehwaz::pipeline::run(&args).expect("pipeline run");

    assert!(out_dir.join("parser.rs").exists());
    assert!(out_dir.join("manifest.json").exists());
    assert!(out_dir.join("ir.json").exists());
}

#[test]
fn pipeline_run_generates_kotlin_parser() {
    let temp = TempDir::new().expect("temp dir");
    let grammar = write_grammar(
        temp.path(),
        "arith.ehwaz",
        "%grammar Arith\n%start expr\n%skip WHITESPACE\n@import std.NUMBER\n@import std.WHITESPACE\nexpr = NUMBER\n",
    );
    let out_dir = temp.path().join("out");
    let args = make_args(grammar, out_dir.clone(), "kotlin", false, None);

    ehwaz::pipeline::run(&args).expect("pipeline run");

    assert!(out_dir.join("Parser.kt").exists());
    assert!(out_dir.join("manifest.json").exists());
    assert!(out_dir.join("ir.json").exists());
}

#[test]
fn pipeline_run_with_lib_mode_skips_parse_entry() {
    let temp = TempDir::new().expect("temp dir");
    let grammar = write_grammar(
        temp.path(),
        "lib.ehwaz",
        "%grammar Lib\nNUMBER = /[0-9]+/\n",
    );
    let out_dir = temp.path().join("out");
    let args = make_args(grammar, out_dir.clone(), "rust", true, None);

    ehwaz::pipeline::run(&args).expect("pipeline run");

    let parser_rs = fs::read_to_string(out_dir.join("parser.rs")).expect("read parser.rs");
    assert!(
        !parser_rs.contains("pub fn parse(&mut self)"),
        "lib mode should not include top-level parse() entry"
    );
}

#[test]
fn pipeline_run_with_entry_override() {
    let temp = TempDir::new().expect("temp dir");
    let grammar = write_grammar(
        temp.path(),
        "multi.ehwaz",
        "%grammar Multi\n%start a\n%skip WHITESPACE\n@import std.WHITESPACE\na = \"a\"\nb = \"b\"\n",
    );
    let out_dir = temp.path().join("out");
    let args = make_args(
        grammar,
        out_dir.clone(),
        "rust",
        false,
        Some("b".to_string()),
    );

    ehwaz::pipeline::run(&args).expect("pipeline run");

    let parser_rs = fs::read_to_string(out_dir.join("parser.rs")).expect("read parser.rs");
    assert!(
        parser_rs.contains("pub fn parse(&mut self)"),
        "entry override should generate parse() entry"
    );
}

#[test]
fn pipeline_run_with_skip_passes_canonicalizer() {
    let temp = TempDir::new().expect("temp dir");
    let grammar = write_grammar(
        temp.path(),
        "arith.ehwaz",
        "%grammar Arith\n%start expr\n%skip WHITESPACE\n@import std.NUMBER\n@import std.WHITESPACE\nexpr = NUMBER\n",
    );
    let out_dir = temp.path().join("out");
    let mut args = make_args(grammar, out_dir.clone(), "rust", false, None);
    args.skip_passes = Some("C".to_string());

    ehwaz::pipeline::run(&args).expect("pipeline run");
    assert!(out_dir.join("parser.rs").exists());
}

#[test]
fn pipeline_run_with_skip_passes_analyzer() {
    let temp = TempDir::new().expect("temp dir");
    let grammar = write_grammar(
        temp.path(),
        "arith.ehwaz",
        "%grammar Arith\n%start expr\n%skip WHITESPACE\n@import std.NUMBER\n@import std.WHITESPACE\nexpr = NUMBER\n",
    );
    let out_dir = temp.path().join("out");
    let mut args = make_args(grammar, out_dir.clone(), "rust", false, None);
    args.skip_passes = Some("A".to_string());

    ehwaz::pipeline::run(&args).expect("pipeline run");
    assert!(out_dir.join("parser.rs").exists());
}

#[test]
fn pipeline_run_with_skip_passes_lowerer() {
    let temp = TempDir::new().expect("temp dir");
    let grammar = write_grammar(
        temp.path(),
        "arith.ehwaz",
        "%grammar Arith\n%start expr\n%skip WHITESPACE\n@import std.NUMBER\n@import std.WHITESPACE\nexpr = NUMBER\n",
    );
    let out_dir = temp.path().join("out");
    let mut args = make_args(grammar, out_dir.clone(), "rust", false, None);
    args.skip_passes = Some("L".to_string());

    ehwaz::pipeline::run(&args).expect("pipeline run");
    assert!(out_dir.join("parser.rs").exists());
}

#[test]
fn pipeline_run_with_all_skip_passes() {
    let temp = TempDir::new().expect("temp dir");
    let grammar = write_grammar(
        temp.path(),
        "arith.ehwaz",
        "%grammar Arith\n%start expr\n%skip WHITESPACE\n@import std.NUMBER\n@import std.WHITESPACE\nexpr = NUMBER\n",
    );
    let out_dir = temp.path().join("out");
    let mut args = make_args(grammar, out_dir.clone(), "rust", false, None);
    args.skip_passes = Some("C,A,L".to_string());

    ehwaz::pipeline::run(&args).expect("pipeline run");
    assert!(out_dir.join("parser.rs").exists());
}

#[test]
fn pipeline_run_fails_on_left_recursion() {
    let temp = TempDir::new().expect("temp dir");
    let grammar = write_grammar(
        temp.path(),
        "left.ehwaz",
        "%grammar Left\n%start expr\nexpr = expr NUMBER | NUMBER\nNUMBER = /[0-9]+/\n",
    );
    let out_dir = temp.path().join("out");
    let args = make_args(grammar, out_dir, "rust", false, None);

    let result = ehwaz::pipeline::run(&args);
    assert!(result.is_err());
}

#[test]
fn pipeline_run_fails_on_unknown_entry() {
    let temp = TempDir::new().expect("temp dir");
    let grammar = write_grammar(
        temp.path(),
        "test.ehwaz",
        "%grammar Test\n%start expr\n%skip WHITESPACE\n@import std.WHITESPACE\nexpr = \"a\"\nWHITESPACE = /[ \\t\\n]+/\n",
    );
    let out_dir = temp.path().join("out");
    let args = make_args(
        grammar,
        out_dir,
        "rust",
        false,
        Some("nonexistent".to_string()),
    );

    let result = ehwaz::pipeline::run(&args);
    assert!(result.is_err());
}

#[test]
fn pipeline_run_emits_warning_for_no_start_without_lib() {
    let temp = TempDir::new().expect("temp dir");
    let grammar = write_grammar(
        temp.path(),
        "std.ehwaz",
        "%grammar Std\nNUMBER = /[0-9]+/\n",
    );
    let out_dir = temp.path().join("out");
    let args = make_args(grammar, out_dir, "rust", false, None);

    // This should succeed but emit a warning to stderr.
    ehwaz::pipeline::run(&args).expect("pipeline run");
}

#[test]
fn pipeline_run_with_keep_trivia_flag() {
    let temp = TempDir::new().expect("temp dir");
    let grammar = write_grammar(
        temp.path(),
        "arith.ehwaz",
        "%grammar Arith\n%start expr\n%skip WHITESPACE\n@import std.NUMBER\n@import std.WHITESPACE\nexpr = NUMBER\n",
    );
    let out_dir = temp.path().join("out");
    let mut args = make_args(grammar, out_dir, "rust", false, None);
    args.keep_trivia = true;

    ehwaz::pipeline::run(&args).expect("pipeline run");
}

#[test]
fn pipeline_run_with_custom_package() {
    let temp = TempDir::new().expect("temp dir");
    let grammar = write_grammar(
        temp.path(),
        "arith.ehwaz",
        "%grammar Arith\n%start expr\n%skip WHITESPACE\n@import std.NUMBER\n@import std.WHITESPACE\nexpr = NUMBER\n",
    );
    let out_dir = temp.path().join("out");
    let mut args = make_args(grammar, out_dir.clone(), "kotlin", false, None);
    args.package = "com.example.custom".to_string();

    ehwaz::pipeline::run(&args).expect("pipeline run");
    assert!(out_dir.join("Parser.kt").exists());
}

#[test]
fn pipeline_run_creates_out_dir_if_missing() {
    let temp = TempDir::new().expect("temp dir");
    let grammar = write_grammar(
        temp.path(),
        "arith.ehwaz",
        "%grammar Arith\n%start expr\n%skip WHITESPACE\n@import std.NUMBER\n@import std.WHITESPACE\nexpr = NUMBER\n",
    );
    let out_dir = temp.path().join("nested").join("out");
    let args = make_args(grammar, out_dir.clone(), "rust", false, None);

    ehwaz::pipeline::run(&args).expect("pipeline run");
    assert!(out_dir.join("parser.rs").exists());
}

#[test]
fn pipeline_run_fails_on_missing_input_file() {
    let temp = TempDir::new().expect("temp dir");
    let out_dir = temp.path().join("out");
    let args = make_args(
        PathBuf::from("/nonexistent/file.ehwaz"),
        out_dir,
        "rust",
        false,
        None,
    );

    let result = ehwaz::pipeline::run(&args);
    assert!(result.is_err());
}

#[test]
fn pipeline_run_fails_on_unsupported_target() {
    let temp = TempDir::new().expect("temp dir");
    let grammar = write_grammar(
        temp.path(),
        "arith.ehwaz",
        "%grammar Arith\n%start expr\n%skip WHITESPACE\n@import std.NUMBER\n@import std.WHITESPACE\nexpr = NUMBER\n",
    );
    let out_dir = temp.path().join("out");
    let args = make_args(grammar, out_dir, "python", false, None);

    let result = ehwaz::pipeline::run(&args);
    assert!(result.is_err());
}

#[test]
fn pipeline_run_with_lib_and_entry_succeeds() {
    // Note: validate_args() rejects --lib + --entry, but pipeline::run() itself
    // does not validate. This test documents the pipeline's behavior.
    let temp = TempDir::new().expect("temp dir");
    let grammar = write_grammar(
        temp.path(),
        "arith.ehwaz",
        "%grammar Arith\n%start expr\n%skip WHITESPACE\n@import std.NUMBER\n@import std.WHITESPACE\nexpr = NUMBER\n",
    );
    let out_dir = temp.path().join("out");
    let args = make_args(grammar, out_dir, "rust", true, Some("expr".to_string()));

    // Pipeline doesn't validate args; it just runs.
    ehwaz::pipeline::run(&args).expect("pipeline run");
}

#[test]
fn pipeline_lalr_grammar_emits_lr_table_in_ir() {
    // A `%type LALR` grammar should produce an `ir.json` with a non-empty
    // `lr` section (action/goto tables), and no error diagnostics. The
    // generated parser.rs will not yet be a table-driven driver (Stage 4),
    // so we only assert on the IR here.
    let temp = TempDir::new().expect("temp dir");
    let grammar = write_grammar(
        temp.path(),
        "lalr-arith.ehwaz",
        "%grammar LalrArith\n%type LALR\n%start expr\n%skip WHITESPACE\n\
         @import std.NUMBER\n@import std.WHITESPACE\n\
         expr = term ((\"+\" | \"-\") term)*\n\
         term = factor ((\"*\" | \"/\") factor)*\n\
         factor = NUMBER | \"(\" expr \")\"\n",
    );
    let out_dir = temp.path().join("out");
    let args = make_args(grammar, out_dir.clone(), "rust", false, None);

    // The pipeline still runs the lowerer + Rust backend (Stage 3/4 are not
    // done yet), which emit an empty `ParserSection` and a stub parser.rs.
    // The analyzer's LALR path is what we're verifying here, so we assert on
    // the IR JSON.
    ehwaz::pipeline::run(&args).expect("pipeline run");

    let ir_json = fs::read_to_string(out_dir.join("ir.json")).expect("read ir.json");
    assert!(
        ir_json.contains("\"lr\""),
        "LALR grammar should populate the `lr` field in ir.json"
    );
    assert!(
        ir_json.contains("\"action\""),
        "lr table should have an action table"
    );
    assert!(
        ir_json.contains("\"goto\""),
        "lr table should have a goto table"
    );
    assert!(
        ir_json.contains("\"productions\""),
        "lr table should have a productions list"
    );
    // Grammar class family should be LALR.
    assert!(
        ir_json.contains("\"family\": \"LALR\""),
        "grammar_class.family should be LALR"
    );
}

#[test]
fn pipeline_lalr_grammar_with_unresolvable_conflict_reports_error() {
    // The classic dangling-else grammar is shift/reduce ambiguous under LALR
    // without %op precedence (Stage 5); the pipeline should fail with an
    // lr_*_conflict diagnostic.
    let temp = TempDir::new().expect("temp dir");
    let grammar = write_grammar(
        temp.path(),
        "dangling-else.ehwaz",
        "%grammar DanglingElse\n%type LALR\n%start s\n\
         s = \"if\" e \"then\" s | \"if\" e \"then\" s \"else\" s | \"x\"\n\
         e = \"e\"\n",
    );
    let out_dir = temp.path().join("out");
    let args = make_args(grammar, out_dir, "rust", false, None);

    let result = ehwaz::pipeline::run(&args);
    assert!(result.is_err(), "dangling-else should fail with a conflict");
    let msg = format!("{}", result.unwrap_err());
    assert!(
        msg.contains("lr_shift_reduce_conflict"),
        "expected an shift/reduce conflict diagnostic, got: {msg}"
    );
}
