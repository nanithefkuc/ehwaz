use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use tempfile::TempDir;

/// Run `cargo run` with the given args from the project root.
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

/// Check whether the Kotlin compiler is available on PATH.
fn kotlin_available() -> bool {
    Command::new("kotlinc")
        .arg("-version")
        .output()
        .map(|o| o.status.success())
        .unwrap_or(false)
}

/// Serialize a CST to a compact, stable JSON-like string.
fn serialize_cst_rust() -> &'static str {
    r#"
fn serialize_cst(cst: &generated::Cst) -> String {
    fn serialize_node(cst: &generated::Cst, id: generated::NodeId) -> String {
        let node = cst.node(id);
        match node.data {
            generated::CstNodeData::Leaf { token } => {
                return format!("{{\"kind\":\"{}\",\"text\":\"{}\"}}", token.kind.as_str(), token.text.replace("\\", "\\\\").replace("\"", "\\\""));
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

/// Build a Rust harness project, run it, and return stdout.
fn run_rust_harness(parser_path: &Path, payload: &str, with_ast: bool) -> String {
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

    let escaped_payload = payload.replace('\\', "\\\\").replace('"', "\\\"");
    let cst_serializer = serialize_cst_rust();
    let ast_serializer = serialize_ast_rust();

    let ast_code = if with_ast {
        format!(
            "let ast = generated::cst_to_ast(&cst).expect(\"cst_to_ast failed\");\n    println!(\"{{}}\", serialize_ast(&ast));"
        )
    } else {
        "println!(\"{}\", serialize_cst(&cst));".to_string()
    };

    let main_source = format!(
        "mod generated {{ include!(r#\"{}\"#); }}\n\n\
         {}{}\n\
         fn main() {{\n\
             let mut parser = generated::Parser::from_source(\"{}\").expect(\"lex+init parser failed\");\n\
             let cst = parser.parse().expect(\"parse failed\");\n\
             {}\n\
         }}\n",
        parser_path.display(),
        cst_serializer,
        if with_ast { ast_serializer } else { "" },
        escaped_payload,
        ast_code
    );

    fs::write(harness_dir.join("src/main.rs"), main_source).expect("failed to write harness main");

    let harness_output = Command::new("cargo")
        .args(["run", "--quiet"])
        .current_dir(&harness_dir)
        .output()
        .expect("failed to run generated parser harness");

    assert_success(&harness_output, "harness run failed");
    String::from_utf8_lossy(&harness_output.stdout)
        .trim()
        .to_string()
}

/// Build a Kotlin harness project, run it, and return stdout.
fn run_kotlin_harness(parser_path: &Path, payload: &str, with_ast: bool) -> String {
    let temp = TempDir::new().expect("failed to create harness temp dir");
    let harness_dir = temp.path().join("harness");
    fs::create_dir_all(&harness_dir).expect("failed to create harness dir");

    // Escape payload for Kotlin triple-quoted string.
    let escaped_payload = payload.replace('$', "$$");

    // Copy the generated parser into the harness directory.
    let parser_kt = fs::read_to_string(parser_path).expect("read generated Parser.kt");
    fs::write(harness_dir.join("Parser.kt"), parser_kt).expect("write Parser.kt");

    let cst_serializer = r#"
fun serializeCst(cst: Cst, input: String): String {
    fun serializeNode(cst: Cst, id: NodeId): String {
        val node = cst.node(id)
        when (val d = node.data) {
            is CstNodeData.Leaf -> {
                val text = d.token.text(input).replace("\\", "\\\\").replace("\"", "\\\"")
                return "{\"kind\":\"${d.token.kind.asStr()}\",\"text\":\"$text\"}"
            }
            is CstNodeData.Branch -> {
                val children = cst.children(id).map { serializeNode(cst, it) }.joinToString(",")
                return "{\"kind\":\"${node.kind.asStr()}\",\"children\":[$children]}"
            }
        }
    }
    return serializeNode(cst, cst.root)
}
"#;

    let ast_serializer = r#"
fun serializeAst(ast: AstNode?): String {
    return ast.toString()
}
"#;

    let main_code = if with_ast {
        format!("val ast = cstToAst(cst, payload)\n    println(serializeAst(ast))")
    } else {
        "println(serializeCst(cst, payload))".to_string()
    };

    let ast_import = if with_ast {
        "import com.ehwaz.generated.AstNode\nimport com.ehwaz.generated.cstToAst\n"
    } else {
        ""
    };

    let main_source = format!(
        "import com.ehwaz.generated.Parser\n\
         import com.ehwaz.generated.Cst\n\
         import com.ehwaz.generated.CstNodeData\n\
         import com.ehwaz.generated.NodeId\n\
         import com.ehwaz.generated.ParseResult\n\
         import com.ehwaz.generated.getOrElse\n\
         {}\n\
         {}{}\n\
         fun main() {{\n\
             val payload = \"\"\"{}\"\"\"\n\
             val parser = Parser.fromSource(payload).getOrElse {{ throw RuntimeException(it.message) }}\n\
             val cst = parser.parse().getOrElse {{ throw RuntimeException(it.message) }}\n\
             {}\n\
         }}\n",
        ast_import,
        cst_serializer,
        if with_ast { ast_serializer } else { "" },
        escaped_payload,
        main_code
    );

    fs::write(harness_dir.join("Main.kt"), main_source).expect("failed to write Main.kt");

    let compile_output = Command::new("kotlinc")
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

    assert_success(&compile_output, "kotlin harness compilation failed");

    let run_output = Command::new("kotlin")
        .args(["-classpath", "harness.jar", "MainKt"])
        .current_dir(&harness_dir)
        .output()
        .expect("failed to run Kotlin harness");

    assert_success(&run_output, "kotlin harness run failed");
    String::from_utf8_lossy(&run_output.stdout)
        .trim()
        .to_string()
}

/// Discover payload files for a given fixture.
fn payload_files(fixture_name: &str) -> Vec<PathBuf> {
    let dir = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("tests/payloads")
        .join(fixture_name);
    let mut files: Vec<PathBuf> = fs::read_dir(&dir)
        .unwrap_or_else(|_| panic!("payload directory missing: {}", dir.display()))
        .filter_map(|e| e.ok().map(|e| e.path()))
        .filter(|p| {
            p.extension()
                .map(|e| e == "txt" || e == "json")
                .unwrap_or(false)
        })
        .collect();
    files.sort();
    files
}

/// Generate the parser for a fixture into a temp directory, returning the out_dir.
fn generate_parser(fixture: &str, target: &str) -> TempDir {
    let temp = TempDir::new().expect("temp dir");
    let out_dir = temp.path().join("generated");
    let fixture_path = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("tests/fixtures")
        .join(format!("{}.ehwaz", fixture));

    let output = run_ehwaz(&[
        "run",
        "--",
        &fixture_path.to_string_lossy(),
        "--out-dir",
        &out_dir.to_string_lossy(),
        "--target",
        target,
    ]);
    assert_success(&output, &format!("{} generation failed", fixture));

    temp
}

/// Whether a fixture produces AST nodes (has labels).
#[allow(dead_code)]
fn fixture_has_ast(fixture: &str) -> bool {
    let fixture_path = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("tests/fixtures")
        .join(format!("{}.ehwaz", fixture));
    let source = fs::read_to_string(&fixture_path).expect("read fixture");
    source.contains(':')
}

/// Run a single integration case and return the CST output.
fn run_case(fixture: &str, payload_path: &Path, target: &str) -> String {
    let temp = generate_parser(fixture, target);
    let out_dir = temp.path().join("generated");
    let parser_file = if target == "rust" {
        out_dir.join("parser.rs")
    } else {
        out_dir.join("Parser.kt")
    };
    assert!(parser_file.exists(), "generated parser file missing");

    let payload = fs::read_to_string(payload_path).expect("read payload");

    let output = if target == "rust" {
        run_rust_harness(&parser_file, &payload, false)
    } else {
        run_kotlin_harness(&parser_file, &payload, false)
    };

    output
}

/// Run a single integration case and return the AST output.
fn run_ast_case(fixture: &str, payload_path: &Path, target: &str) -> String {
    let temp = generate_parser(fixture, target);
    let out_dir = temp.path().join("generated");
    let parser_file = if target == "rust" {
        out_dir.join("parser.rs")
    } else {
        out_dir.join("Parser.kt")
    };
    assert!(parser_file.exists(), "generated parser file missing");

    let payload = fs::read_to_string(payload_path).expect("read payload");

    let output = if target == "rust" {
        run_rust_harness(&parser_file, &payload, true)
    } else {
        run_kotlin_harness(&parser_file, &payload, true)
    };

    output
}

// ---------------------------------------------------------------------------
// Parameterized tests
// ---------------------------------------------------------------------------

macro_rules! define_fixture_tests {
    ($fixture:literal, $target:literal) => {
        paste::paste! {
            #[test]
            fn [<integration_ $fixture _ $target>]() {
                let fixture = $fixture;
                let target = $target;
                if target == "kotlin" && !kotlin_available() {
                    eprintln!("skipping Kotlin test: kotlinc not found");
                    return;
                }

                let payloads = payload_files(fixture);
                assert!(!payloads.is_empty(), "no payloads for {}", fixture);

                for payload_path in payloads {
                    let payload_name = payload_path.file_stem().unwrap().to_string_lossy();
                    let output = run_case(fixture, &payload_path, target);

                    let snapshot_name = format!("{}_{}_{}", fixture, target, payload_name);
                    insta::assert_snapshot!(snapshot_name, output);
                }
            }
        }
    };
}

macro_rules! define_ast_fixture_tests {
    ($fixture:literal, $target:literal) => {
        paste::paste! {
            #[test]
            fn [<integration_ast_ $fixture _ $target>]() {
                let fixture = $fixture;
                let target = $target;
                if target == "kotlin" && !kotlin_available() {
                    eprintln!("skipping Kotlin AST test: kotlinc not found");
                    return;
                }

                let payloads = payload_files(fixture);
                assert!(!payloads.is_empty(), "no payloads for {}", fixture);

                for payload_path in payloads {
                    let payload_name = payload_path.file_stem().unwrap().to_string_lossy();
                    let output = run_ast_case(fixture, &payload_path, target);

                    let snapshot_name = format!("ast_{}_{}_{}", fixture, target, payload_name);
                    insta::assert_snapshot!(snapshot_name, output);
                }
            }
        }
    };
}

// Rust backend CST tests for all fixtures.
define_fixture_tests!("arith", "rust");
define_fixture_tests!("arith-labeled", "rust");
define_fixture_tests!("json", "rust");
define_fixture_tests!("list", "rust");
define_fixture_tests!("optional", "rust");
define_fixture_tests!("pratt-expr", "rust");
define_fixture_tests!("lalr-arith", "rust");
define_fixture_tests!("lalr-prec-expr", "rust");
define_fixture_tests!("lalr-arith", "kotlin");
define_fixture_tests!("lalr-prec-expr", "kotlin");

// Kotlin backend CST tests for all fixtures.
define_fixture_tests!("arith", "kotlin");
define_fixture_tests!("arith-labeled", "kotlin");
define_fixture_tests!("json", "kotlin");
define_fixture_tests!("list", "kotlin");
define_fixture_tests!("optional", "kotlin");
define_fixture_tests!("pratt-expr", "kotlin");

// Rust backend AST tests for labeled fixtures only.
define_ast_fixture_tests!("arith-labeled", "rust");
define_ast_fixture_tests!("list", "rust");
define_ast_fixture_tests!("optional", "rust");

// Kotlin backend AST tests for labeled fixtures only.
define_ast_fixture_tests!("arith-labeled", "kotlin");
define_ast_fixture_tests!("list", "kotlin");
define_ast_fixture_tests!("optional", "kotlin");

// ---------------------------------------------------------------------------
// CST node representation invariants
// ---------------------------------------------------------------------------

/// Compile a generated Rust parser and print `size_of::<CstNode>()`.
///
/// `CstNode` packs a `NodeKind` (u16) and a `CstNodeData` enum whose largest
/// variant is the leaf (carrying a `Token`). The threshold leaves headroom
/// above the theoretical minimum so platform-specific alignment differences
/// don't make the test flaky while still catching regressions (e.g. re-adding
/// a `&'static str` kind or an `Option<Token>` would blow past it).
#[test]
fn rust_cst_node_size_below_threshold() {
    let temp = generate_parser("arith", "rust");
    let parser_path = temp.path().join("generated/parser.rs");
    assert!(parser_path.exists(), "generated parser file missing");

    let harness_dir = temp.path().join("size_harness");
    fs::create_dir_all(harness_dir.join("src")).expect("failed to create harness src");
    fs::write(
        harness_dir.join("Cargo.toml"),
        r#"[package]
name = "cst-size-harness"
version = "0.1.0"
edition = "2024"
"#,
    )
    .expect("failed to write harness Cargo.toml");

    let main_source = format!(
        "mod generated {{ include!(r#\"{}\"#); }}\n\n\
         fn main() {{\n\
             // NodeKind is a u16; CstNodeData's largest variant carries a Token.\n\
             // Documented threshold: 48 bytes on 64-bit (kind + padding + enum).\n\
             const MAX_CST_NODE_SIZE: usize = 48;\n\
             let size = std::mem::size_of::<generated::CstNode<'static>>();\n\
             println!(\"{{}}\", size);\n\
             assert!(\n\
                 size <= MAX_CST_NODE_SIZE,\n\
                 \"CstNode grew to {{}} bytes (threshold {{}}): regressed CST node representation\",\n\
                 size,\n\
                 MAX_CST_NODE_SIZE,\n\
             );\n\
         }}\n",
        parser_path.display(),
    );
    fs::write(harness_dir.join("src/main.rs"), main_source).expect("failed to write harness main");

    let output = Command::new("cargo")
        .args(["run", "--quiet"])
        .current_dir(&harness_dir)
        .output()
        .expect("failed to run size harness");
    assert_success(&output, "cst node size harness failed");
    let size: usize = String::from_utf8_lossy(&output.stdout)
        .trim()
        .parse()
        .expect("size harness printed non-integer");
    assert!(size <= 48, "CstNode size {size} exceeds 48-byte threshold");
}
