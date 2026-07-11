use std::fs;
use std::process::Command;
use tempfile::TempDir;

fn run_ehwaz(args: &[&str]) -> std::process::Output {
    Command::new("cargo")
        .args(args)
        .current_dir(env!("CARGO_MANIFEST_DIR"))
        .output()
        .expect("failed to execute cargo")
}

fn assert_success(output: &std::process::Output, context: &str) {
    assert!(
        output.status.success(),
        "{context}\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
}

fn run_generated_parser_harness(parser_path: &std::path::Path, sample: &str) {
    let temp = TempDir::new().expect("failed to create harness temp dir");
    let harness_dir = temp.path().join("harness");
    fs::create_dir_all(harness_dir.join("src")).expect("failed to create harness src");

    fs::write(
        harness_dir.join("Cargo.toml"),
        r#"[package]
name = "generated-parser-harness"
version = "0.1.0"
edition = "2024"
"#,
    )
    .expect("failed to write harness Cargo.toml");

    let escaped_sample = sample.replace('\\', "\\\\").replace('"', "\\\"");
    let main_source = format!(
        "mod generated {{ include!(r#\"{}\"#); }}

fn main() {{
    let mut parser = generated::Parser::from_source(\"{}\").expect(\"lex+init parser failed\");
    let cst = parser.parse().expect(\"parse failed\");
    assert!(cst.node(cst.root()).child_count() > 0, \"expected CST children\");
}}
",
        parser_path.display(),
        escaped_sample
    );

    fs::write(harness_dir.join("src/main.rs"), main_source).expect("failed to write harness main");

    let harness_output = Command::new("cargo")
        .args(["run", "--quiet"])
        .current_dir(&harness_dir)
        .output()
        .expect("failed to run generated parser harness");

    assert_success(&harness_output, "harness run failed");
}

#[test]
fn cli_runs_without_error() {
    let output = run_ehwaz(&["run", "--", "tests/fixtures/arith.ehwaz", "--emit-ir"]);
    assert_success(&output, "cli run failed");
}

#[test]
fn generated_arith_parser_compiles_and_parses_expression() {
    let temp = TempDir::new().expect("failed to create temp dir");
    let out_dir = temp.path().join("generated-arith");
    let out_dir_string = out_dir.to_string_lossy().to_string();

    let output = run_ehwaz(&[
        "run",
        "--",
        "tests/fixtures/arith.ehwaz",
        "--out-dir",
        &out_dir_string,
    ]);
    assert_success(&output, "arith generation failed");

    let parser_path = out_dir.join("parser.rs");
    assert!(parser_path.exists());
    assert!(out_dir.join("manifest.json").exists());
    assert!(out_dir.join("ir.json").exists());

    run_generated_parser_harness(&parser_path, "1 + 2 * 3");
}

#[test]
fn generated_json_parser_compiles_and_parses_sample() {
    let temp = TempDir::new().expect("failed to create temp dir");
    let out_dir = temp.path().join("generated-json");
    let out_dir_string = out_dir.to_string_lossy().to_string();

    let output = run_ehwaz(&[
        "run",
        "--",
        "tests/fixtures/json.ehwaz",
        "--out-dir",
        &out_dir_string,
    ]);
    assert_success(&output, "json generation failed");

    let parser_path = out_dir.join("parser.rs");
    assert!(parser_path.exists());
    run_generated_parser_harness(&parser_path, "{\"a\": [1, 2, 3], \"ok\": true}");
}

#[test]
fn generated_case_insensitive_regex_parser_parses_input() {
    let temp = TempDir::new().expect("failed to create temp dir");
    let out_dir = temp.path().join("generated-flags");
    let grammar_path = temp.path().join("flags.ehwaz");

    fs::write(
        &grammar_path,
        "%grammar Flags\n%start expr\n%skip WHITESPACE\nexpr = SELECT\nSELECT = /select/i\nWHITESPACE = /[ \\t\\n]+/\n",
    )
    .expect("failed to write grammar");

    let output = run_ehwaz(&[
        "run",
        "--",
        &grammar_path.to_string_lossy(),
        "--out-dir",
        &out_dir.to_string_lossy(),
    ]);
    assert_success(&output, "flags generation failed");

    let parser_path = out_dir.join("parser.rs");
    assert!(parser_path.exists());
    run_generated_parser_harness(&parser_path, "SELECT");
}

#[test]
fn generated_ll2_parser_compiles_and_parses_sample() {
    let temp = TempDir::new().expect("failed to create temp dir");
    let out_dir = temp.path().join("generated-ll2");
    let grammar_path = temp.path().join("ll2.ehwaz");

    fs::write(
        &grammar_path,
        "%grammar Two\n%start s\n%skip WHITESPACE\ns = \"a\" \"a\" \"b\" | \"a\" \"b\" \"c\"\nWHITESPACE = /[ \\t\\n]+/\n",
    )
    .expect("failed to write grammar");

    let output = run_ehwaz(&[
        "run",
        "--",
        &grammar_path.to_string_lossy(),
        "--out-dir",
        &out_dir.to_string_lossy(),
    ]);
    assert_success(&output, "ll2 generation failed");

    let parser_path = out_dir.join("parser.rs");
    assert!(parser_path.exists());

    // Verify the generated parser uses multi-token lookahead.
    let parser_rs = fs::read_to_string(&parser_path).expect("read parser.rs");
    assert!(
        parser_rs.contains("peek_kind_at"),
        "expected peek_kind_at in generated parser"
    );

    run_generated_parser_harness(&parser_path, "a a b");
    run_generated_parser_harness(&parser_path, "a b c");
}

#[test]
fn left_recursive_grammar_fails_with_diagnostic() {
    let temp = TempDir::new().expect("failed to create temp dir");
    let grammar_path = temp.path().join("left_recursive.ehwaz");
    let out_dir = temp.path().join("generated-left-recursive");

    fs::write(
        &grammar_path,
        "%grammar LeftRecursive\n%start expr\nexpr = expr NUMBER | NUMBER\nNUMBER = /[0-9]+/\n",
    )
    .expect("failed to write grammar");

    let output = run_ehwaz(&[
        "run",
        "--",
        &grammar_path.to_string_lossy(),
        "--out-dir",
        &out_dir.to_string_lossy(),
    ]);

    assert!(
        !output.status.success(),
        "expected generation to fail\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );

    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(
        stderr.contains("analysis failed with diagnostics"),
        "missing analysis failure summary in stderr: {stderr}"
    );
    assert!(
        stderr.contains("Left-recursive cycle detected"),
        "missing left recursion diagnostic in stderr: {stderr}"
    );
}

#[test]
fn no_start_without_lib_emits_warning_and_no_parse_entry() {
    let temp = TempDir::new().expect("failed to create temp dir");
    let out_dir = temp.path().join("generated-std");

    let output = run_ehwaz(&[
        "run",
        "--",
        "tests/fixtures/std.ehwaz",
        "--out-dir",
        &out_dir.to_string_lossy(),
    ]);
    assert_success(&output, "std generation failed");

    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(
        stderr.contains("warning: grammar has no %start rule"),
        "expected missing-start warning in stderr: {stderr}"
    );

    let parser_rs = fs::read_to_string(out_dir.join("parser.rs")).expect("read parser.rs");
    assert!(
        !parser_rs.contains("pub fn parse(&mut self)"),
        "library generation should not include top-level parse() entry"
    );
}
