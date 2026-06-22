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
