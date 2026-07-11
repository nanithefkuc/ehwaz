use std::fmt::Write as _;
use std::fs;
use std::path::{Path, PathBuf};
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
        "{}\nstdout: {}\nstderr: {}",
        context,
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
}

fn kotlin_available() -> bool {
    let available = Command::new("kotlinc")
        .arg("-version")
        .output()
        .map(|output| output.status.success())
        .unwrap_or(false);
    assert!(
        available || std::env::var("EHWAZ_REQUIRE_KOTLIN").as_deref() != Ok("1"),
        "kotlinc is required when EHWAZ_REQUIRE_KOTLIN=1"
    );
    available
}

fn serialize_cst_rust() -> &'static str {
    r#"
fn serialize_cst(cst: &generated::Cst) -> String {
    fn serialize_node(cst: &generated::Cst, id: generated::NodeId) -> String {
        let node = cst.node(id);
        match node.data {
            generated::CstNodeData::Leaf { token } => {
                format!("{{\"kind\":\"{}\",\"text\":\"{}\"}}", token.kind.as_str(), token.text.replace("\\", "\\\\").replace("\"", "\\\""))
            }
            generated::CstNodeData::Branch { .. } => {
                let children: Vec<String> = cst.children(id).map(|child| serialize_node(cst, child)).collect();
                format!("{{\"kind\":\"{}\",\"children\":[{}]}}", node.kind.as_str(), children.join(","))
            }
        }
    }
    serialize_node(cst, cst.root())
}
"#
}

fn serialize_ast_rust() -> &'static str {
    r#"
fn serialize_ast(ast: &generated::AstNode) -> String {
    format!("{:?}", ast)
}
"#
}

fn serialize_cst_kotlin() -> &'static str {
    r#"
fun serializeCst(cst: Cst, input: String): String {
    fun serializeNode(id: NodeId): String {
        val node = cst.node(id)
        return when (val data = node.data) {
            is CstNodeData.Leaf -> {
                val text = data.token.text(input).replace("\\", "\\\\").replace("\"", "\\\"")
                "{\"kind\":\"${data.token.kind.asStr()}\",\"text\":\"$text\"}"
            }
            is CstNodeData.Branch -> {
                val children = cst.children(id).map { serializeNode(it) }.joinToString(",")
                "{\"kind\":\"${node.kind.asStr()}\",\"children\":[$children]}"
            }
        }
    }
    return serializeNode(cst.root)
}
"#
}

fn fixture_payloads(fixture: &str) -> Vec<(String, String)> {
    let directory = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("tests/payloads")
        .join(fixture);
    let mut paths: Vec<PathBuf> = fs::read_dir(&directory)
        .unwrap_or_else(|_| panic!("payload directory missing: {}", directory.display()))
        .filter_map(|entry| entry.ok().map(|entry| entry.path()))
        .filter(|path| {
            path.extension()
                .is_some_and(|extension| extension == "txt" || extension == "json")
        })
        .collect();
    paths.sort();
    paths
        .into_iter()
        .map(|path| {
            let name = path.file_stem().unwrap().to_string_lossy().into_owned();
            let payload = fs::read_to_string(&path).expect("read payload");
            (name, payload)
        })
        .collect()
}

fn generate_parser(fixture: &str, target: &str) -> TempDir {
    let temp = TempDir::new().expect("temp dir");
    let out_dir = temp.path().join("generated");
    let fixture_path = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("tests/fixtures")
        .join(format!("{fixture}.ehwaz"));
    let output = run_ehwaz(&[
        "run",
        "--",
        &fixture_path.to_string_lossy(),
        "--out-dir",
        &out_dir.to_string_lossy(),
        "--target",
        target,
    ]);
    assert_success(&output, &format!("{fixture} generation failed"));
    temp
}

fn run_rust_fixture(parser_path: &Path, payloads: &[(String, String)], with_ast: bool) -> String {
    let temp = TempDir::new().expect("failed to create Rust harness temp dir");
    let harness_dir = temp.path().join("harness");
    fs::create_dir_all(harness_dir.join("src")).expect("failed to create Rust harness src");
    fs::write(
        harness_dir.join("Cargo.toml"),
        "[package]\nname = \"generated-parser-harness\"\nversion = \"0.1.0\"\nedition = \"2024\"\n",
    )
    .expect("failed to write Rust harness Cargo.toml");

    let mut cases = String::new();
    for (name, payload) in payloads {
        writeln!(
            cases,
            "    {{\n        let input = {payload:?};\n        let mut parser = generated::Parser::from_source(input).expect(\"lexing failed\");\n        let cst = parser.parse().expect(\"parsing failed\");\n        println!({label:?}, serialize_cst(&cst));",
            label = format!("{name}.cst={{}}"),
        )
        .unwrap();
        if with_ast {
            writeln!(
                cases,
                "        let ast = generated::cst_to_ast(&cst).expect(\"AST conversion failed\");\n        println!({label:?}, serialize_ast(&ast));",
                label = format!("{name}.ast={{}}"),
            )
            .unwrap();
        }
        cases.push_str("    }\n");
    }

    let source = format!(
        "mod generated {{ include!(r#\"{}\"#); }}\n{}{}\nfn main() {{\n{cases}}}\n",
        parser_path.display(),
        serialize_cst_rust(),
        if with_ast { serialize_ast_rust() } else { "" },
    );
    fs::write(harness_dir.join("src/main.rs"), source).expect("write Rust harness main");
    let output = Command::new("cargo")
        .args(["run", "--quiet"])
        .current_dir(&harness_dir)
        .output()
        .expect("failed to run Rust harness");
    assert_success(&output, "Rust generated-parser harness failed");
    String::from_utf8_lossy(&output.stdout).trim().to_string()
}

fn kotlin_string_literal(value: &str) -> String {
    let mut escaped = String::with_capacity(value.len() + 2);
    escaped.push('"');
    for character in value.chars() {
        match character {
            '\\' => escaped.push_str("\\\\"),
            '"' => escaped.push_str("\\\""),
            '\n' => escaped.push_str("\\n"),
            '\r' => escaped.push_str("\\r"),
            '\t' => escaped.push_str("\\t"),
            '$' => escaped.push_str("\\$"),
            character => escaped.push(character),
        }
    }
    escaped.push('"');
    escaped
}

fn run_kotlin_fixture(parser_path: &Path, payloads: &[(String, String)], with_ast: bool) -> String {
    let temp = TempDir::new().expect("failed to create Kotlin harness temp dir");
    let harness_dir = temp.path().join("harness");
    fs::create_dir_all(&harness_dir).expect("failed to create Kotlin harness dir");
    fs::copy(parser_path, harness_dir.join("Parser.kt")).expect("copy generated Parser.kt");

    let mut cases = String::new();
    for (name, payload) in payloads {
        writeln!(
            cases,
            "    run {{\n        val input = {}\n        val parser = Parser.fromSource(input).getOrElse {{ error(it.message) }}\n        val cst = parser.parse().getOrElse {{ error(it.message) }}\n        println(\"{}.cst=${{serializeCst(cst, input)}}\")",
            kotlin_string_literal(payload),
            name,
        )
        .unwrap();
        if with_ast {
            writeln!(
                cases,
                "        val ast = cstToAst(cst, input)\n        println(\"{}.ast=$ast\")",
                name,
            )
            .unwrap();
        }
        cases.push_str("    }\n");
    }

    let ast_import = if with_ast {
        "import com.ehwaz.generated.cstToAst\n"
    } else {
        ""
    };
    let source = format!(
        "import com.ehwaz.generated.Parser\n\
         import com.ehwaz.generated.Cst\n\
         import com.ehwaz.generated.CstNodeData\n\
         import com.ehwaz.generated.NodeId\n\
         import com.ehwaz.generated.getOrElse\n\
         {ast_import}\n{}\nfun main() {{\n{cases}}}\n",
        serialize_cst_kotlin(),
    );
    fs::write(harness_dir.join("Main.kt"), source).expect("write Kotlin harness main");
    let compile = Command::new("kotlinc")
        .args([
            "-include-runtime",
            "-d",
            "harness.jar",
            "Parser.kt",
            "Main.kt",
        ])
        .current_dir(&harness_dir)
        .output()
        .expect("failed to compile Kotlin harness");
    assert_success(
        &compile,
        "Kotlin generated-parser harness compilation failed",
    );
    let output = Command::new("kotlin")
        .args(["-classpath", "harness.jar", "MainKt"])
        .current_dir(&harness_dir)
        .output()
        .expect("failed to run Kotlin harness");
    assert_success(&output, "Kotlin generated-parser harness failed");
    String::from_utf8_lossy(&output.stdout).trim().to_string()
}

fn run_fixture(fixture: &str, target: &str, with_ast: bool) -> String {
    let payloads = fixture_payloads(fixture);
    assert!(!payloads.is_empty(), "no payloads for {fixture}");
    let generated = generate_parser(fixture, target);
    let parser_path = generated
        .path()
        .join("generated")
        .join(if target == "rust" {
            "parser.rs"
        } else {
            "Parser.kt"
        });
    assert!(parser_path.exists(), "generated parser file missing");
    if target == "rust" {
        run_rust_fixture(&parser_path, &payloads, with_ast)
    } else {
        run_kotlin_fixture(&parser_path, &payloads, with_ast)
    }
}

macro_rules! define_fixture_test {
    ($fixture:literal, $target:literal, $with_ast:literal) => {
        paste::paste! {
            #[test]
            fn [<integration_ $fixture _ $target>]() {
                if $target == "kotlin" && !kotlin_available() {
                    eprintln!("skipping Kotlin test: kotlinc not found");
                    return;
                }
                let output = run_fixture($fixture, $target, $with_ast);
                insta::assert_snapshot!(format!("{}_{}", $fixture, $target), output);
            }
        }
    };
}

// Representative matrix: labeled LL grammar, recursive JSON, Pratt, and LALR.
define_fixture_test!("language", "rust", true);
define_fixture_test!("language", "kotlin", true);
define_fixture_test!("json", "rust", false);
define_fixture_test!("json", "kotlin", false);
define_fixture_test!("pratt-expr", "rust", false);
define_fixture_test!("pratt-expr", "kotlin", false);
define_fixture_test!("lalr-prec-expr", "rust", false);
define_fixture_test!("lalr-prec-expr", "kotlin", false);

#[test]
fn generated_ast_schema_is_equivalent_across_backends() {
    let rust = run_fixture("ast-schema", "rust", true);
    assert!(rust.contains("RootNode"));
    assert!(rust.contains("ItemNode"));
    assert!(rust.contains("hello"));

    if kotlin_available() {
        let kotlin = run_fixture("ast-schema", "kotlin", true);
        assert!(kotlin.contains("RootNode"));
        assert!(kotlin.contains("ItemNode"));
        assert!(kotlin.contains("hello"));
    }
}

#[test]
fn generated_rust_compiles_hostile_identifiers() {
    let output = run_fixture("identifier-hygiene", "rust", true);
    assert!(output.contains("alpha"));
    assert!(output.contains("beta"));
    assert!(output.contains("gamma"));
    assert!(output.contains("delta"));
}

#[test]
fn generated_kotlin_compiles_hostile_identifiers() {
    if !kotlin_available() {
        eprintln!("skipping Kotlin test: kotlinc not found");
        return;
    }
    let output = run_fixture("identifier-hygiene", "kotlin", true);
    assert!(output.contains("alpha"));
    assert!(output.contains("beta"));
    assert!(output.contains("gamma"));
    assert!(output.contains("delta"));
}

#[test]
fn generated_operator_groups_resolve_every_precedence_level() {
    let generated = generate_parser("pratt-expr", "rust");
    let parser_path = generated.path().join("generated/parser.rs");
    let harness = generated.path().join("operator_rust");
    fs::create_dir_all(harness.join("src")).expect("create operator harness");
    fs::write(
        harness.join("Cargo.toml"),
        "[package]\nname = \"operator-resolution\"\nversion = \"0.1.0\"\nedition = \"2024\"\n",
    )
    .expect("write operator Cargo.toml");
    fs::write(
        harness.join("src/main.rs"),
        format!(
            "include!(r#\"{}\"#);\nfn main() {{\n    assert_eq!(resolve_op(\"op-group:PrattExpr.infix.1\", \"+\"), Some(ResolvedOp::InfixOp(InfixOp::Add)));\n    assert_eq!(resolve_op(\"op-group:PrattExpr.infix.2\", \"*\"), Some(ResolvedOp::InfixOp2(InfixOp2::Mul)));\n    assert_eq!(resolve_op(\"op-group:PrattExpr.infix.3\", \"^\"), Some(ResolvedOp::InfixOp3(InfixOp3::Pow)));\n}}\n",
            parser_path.display()
        ),
    )
    .expect("write operator Rust harness");
    let rust = Command::new("cargo")
        .args(["run", "--quiet"])
        .current_dir(&harness)
        .output()
        .expect("run operator Rust harness");
    assert_success(&rust, "Rust operator resolution failed");
    assert!(
        !String::from_utf8_lossy(&rust.stderr).contains("unreachable pattern"),
        "generated Rust operator resolver contains unreachable arms"
    );

    if kotlin_available() {
        let generated = generate_parser("pratt-expr", "kotlin");
        let harness = generated.path().join("operator_kotlin");
        fs::create_dir_all(&harness).expect("create Kotlin operator harness");
        fs::copy(
            generated.path().join("generated/Parser.kt"),
            harness.join("Parser.kt"),
        )
        .expect("copy Kotlin parser");
        fs::write(
            harness.join("Main.kt"),
            "import com.ehwaz.generated.*\nfun main() {\n    check(resolveOp(\"op-group:PrattExpr.infix.1\", \"+\") == ResolvedOp.ResolvedInfixOp(InfixOp.Add))\n    check(resolveOp(\"op-group:PrattExpr.infix.2\", \"*\") == ResolvedOp.ResolvedInfixOp2(InfixOp2.Mul))\n    check(resolveOp(\"op-group:PrattExpr.infix.3\", \"^\") == ResolvedOp.ResolvedInfixOp3(InfixOp3.Pow))\n}\n",
        )
        .expect("write Kotlin operator harness");
        let compile = Command::new("kotlinc")
            .args([
                "-include-runtime",
                "-d",
                "operators.jar",
                "Parser.kt",
                "Main.kt",
            ])
            .current_dir(&harness)
            .output()
            .expect("compile Kotlin operator harness");
        assert_success(&compile, "Kotlin operator resolution compilation failed");
        assert!(
            !String::from_utf8_lossy(&compile.stderr).contains("duplicate branch condition"),
            "generated Kotlin operator resolver contains duplicate branches"
        );
        let kotlin = Command::new("kotlin")
            .args(["-classpath", "operators.jar", "MainKt"])
            .current_dir(&harness)
            .output()
            .expect("run Kotlin operator harness");
        assert_success(&kotlin, "Kotlin operator resolution failed");
    }
}

#[test]
fn generated_lalr_parsers_recover_and_report_errors() {
    let generated = generate_parser("lalr-prec-expr", "rust");
    let parser_path = generated.path().join("generated/parser.rs");
    let harness = generated.path().join("recovery_rust");
    fs::create_dir_all(harness.join("src")).expect("create Rust recovery harness");
    fs::write(
        harness.join("Cargo.toml"),
        "[package]\nname = \"lalr-recovery\"\nversion = \"0.1.0\"\nedition = \"2024\"\n",
    )
    .expect("write recovery Cargo.toml");
    fs::write(
        harness.join("src/main.rs"),
        format!(
            r##"mod generated {{ include!(r#"{}"#); }}
fn main() {{
    let mut strict = generated::Parser::from_source("1 + * 2").unwrap();
    let strict_error = strict.parse().expect_err("strict parsing must remain fail-fast");
    assert_eq!(strict_error.code, "EHWAZ_PARSE_UNEXPECTED_TOKEN");
    assert!(strict_error.found.is_some());

    let mut recovering = generated::Parser::from_source("1 + * 2").unwrap();
    let report = recovering.parse_recovering(generated::RecoveryOptions::default()).unwrap();
    assert_eq!(report.errors.len(), 1);
    assert_eq!(report.errors[0].span, strict_error.span);
    let _ = report.cst.node(report.cst.root());

    let mut multiple = generated::Parser::from_source("1 + * / 2").unwrap();
    let report = multiple.parse_recovering(generated::RecoveryOptions::default()).unwrap();
    assert_eq!(report.errors.len(), 2);

    let mut capped = generated::Parser::from_source("1 + * / 2").unwrap();
    assert!(capped.parse_recovering(generated::RecoveryOptions {{ max_errors: 1 }}).is_err());

    let mut incomplete = generated::Parser::from_source("1 +").unwrap();
    let report = incomplete.parse_recovering(generated::RecoveryOptions::default()).unwrap();
    assert_eq!(report.errors.len(), 1);
    assert_eq!(report.errors[0].found, Some(generated::TokenKind::Eof));
    let _ = report.cst.node(report.cst.root());
}}
"##,
            parser_path.display()
        ),
    )
    .expect("write Rust recovery harness");
    let rust = Command::new("cargo")
        .args(["run", "--quiet"])
        .current_dir(&harness)
        .output()
        .expect("run Rust recovery harness");
    assert_success(&rust, "Rust LALR recovery harness failed");

    if kotlin_available() {
        let generated = generate_parser("lalr-prec-expr", "kotlin");
        let harness = generated.path().join("recovery_kotlin");
        fs::create_dir_all(&harness).expect("create Kotlin recovery harness");
        fs::copy(
            generated.path().join("generated/Parser.kt"),
            harness.join("Parser.kt"),
        )
        .expect("copy Kotlin parser");
        fs::write(
            harness.join("Main.kt"),
            r#"import com.ehwaz.generated.*
fun main() {
    val strict = Parser.fromSource("1 + * 2").getOrElse { error(it.message) }
    val strictResult = strict.parse()
    check(strictResult is ParseResult.Err)
    val strictError = strictResult.error
    check(strictError.code == "EHWAZ_PARSE_UNEXPECTED_TOKEN")
    check(strictError.found != null)

    val recovering = Parser.fromSource("1 + * 2").getOrElse { error(it.message) }
    val report = recovering.parseRecovering().getOrElse { error(it.message) }
    check(report.errors.size == 1)
    check(report.errors[0].span == strictError.span)
    report.cst.node(report.cst.root)

    val multiple = Parser.fromSource("1 + * / 2").getOrElse { error(it.message) }
    val multipleReport = multiple.parseRecovering().getOrElse { error(it.message) }
    check(multipleReport.errors.size == 2)

    val capped = Parser.fromSource("1 + * / 2").getOrElse { error(it.message) }
    check(capped.parseRecovering(RecoveryOptions(maxErrors = 1)) is ParseResult.Err)

    val incomplete = Parser.fromSource("1 +").getOrElse { error(it.message) }
    val eofReport = incomplete.parseRecovering().getOrElse { error(it.message) }
    check(eofReport.errors.size == 1)
    check(eofReport.errors[0].found == TokenKind.Eof)
    eofReport.cst.node(eofReport.cst.root)
}
"#,
        )
        .expect("write Kotlin recovery harness");
        let compile = Command::new("kotlinc")
            .args([
                "-include-runtime",
                "-d",
                "recovery.jar",
                "Parser.kt",
                "Main.kt",
            ])
            .current_dir(&harness)
            .output()
            .expect("compile Kotlin recovery harness");
        assert_success(&compile, "Kotlin LALR recovery compilation failed");
        let kotlin = Command::new("kotlin")
            .args(["-classpath", "recovery.jar", "MainKt"])
            .current_dir(&harness)
            .output()
            .expect("run Kotlin recovery harness");
        assert_success(&kotlin, "Kotlin LALR recovery harness failed");
    }
}

#[test]
fn rust_cst_node_size_below_threshold() {
    let temp = generate_parser("language", "rust");
    let parser_path = temp.path().join("generated/parser.rs");
    let harness_dir = temp.path().join("size_harness");
    fs::create_dir_all(harness_dir.join("src")).expect("create size harness src");
    fs::write(
        harness_dir.join("Cargo.toml"),
        "[package]\nname = \"cst-size-harness\"\nversion = \"0.1.0\"\nedition = \"2024\"\n",
    )
    .expect("write size harness Cargo.toml");
    let source = format!(
        "mod generated {{ include!(r#\"{}\"#); }}\nfn main() {{\n    const MAX_CST_NODE_SIZE: usize = 48;\n    let size = std::mem::size_of::<generated::CstNode<'static>>();\n    println!(\"{{}}\", size);\n    assert!(size <= MAX_CST_NODE_SIZE, \"CstNode grew to {{}} bytes\", size);\n}}\n",
        parser_path.display(),
    );
    fs::write(harness_dir.join("src/main.rs"), source).expect("write size harness main");
    let output = Command::new("cargo")
        .args(["run", "--quiet"])
        .current_dir(&harness_dir)
        .output()
        .expect("run size harness");
    assert_success(&output, "CST node size harness failed");
    let size: usize = String::from_utf8_lossy(&output.stdout)
        .trim()
        .parse()
        .expect("size harness printed non-integer");
    assert!(size <= 48, "CstNode size {size} exceeds 48-byte threshold");
}
