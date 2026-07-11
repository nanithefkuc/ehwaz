//! Build script for `ehwaz-bench`.
//!
//! Regenerates benchmark parsers from fixtures in the workspace root
//! whenever a grammar or codegen-relevant source file changes. Two parsers
//! are generated:
//!
//! - `generated_parser.rs` — LL recursive-descent from `javascript.ehwaz`.
//! - `generated_lalr_parser.rs` — LALR(1) table-driven from `javascript-lalr.ehwaz`.
//!
//! Both cover the same JavaScript-subset language, enabling direct LL vs
//! LALR performance comparison. The generated parsers are written to
//! `OUT_DIR` and `include!`d by `benches/parser.rs`.

use std::env;
use std::fs;
use std::path::PathBuf;

use ehwaz::analyze::analyzer::Analyzer;
use ehwaz::backend::rust::generate::RustBackend;
use ehwaz::canonical::canonicalizer::Canonicalizer;
use ehwaz::lower::lower::Lowerer;
use ehwaz::parser::parser::Parser as SurfaceParser;

fn main() {
    // The workspace root is the parent of this crate's directory.
    let workspace_root =
        PathBuf::from(env::var("CARGO_MANIFEST_DIR").expect("CARGO_MANIFEST_DIR")).join("..");

    let ll_fixture = workspace_root.join("tests/fixtures/javascript.ehwaz");
    let lalr_fixture = workspace_root.join("tests/fixtures/javascript-lalr.ehwaz");

    // Re-run if the fixtures or any codegen-relevant source changes.
    println!("cargo:rerun-if-changed={}", ll_fixture.display());
    println!("cargo:rerun-if-changed={}", lalr_fixture.display());
    rerun_if_changed_dir(&workspace_root.join("src/backend/rust"));
    rerun_if_changed_dir(&workspace_root.join("src/canonical"));
    rerun_if_changed_dir(&workspace_root.join("src/analyze"));
    rerun_if_changed_dir(&workspace_root.join("src/lower"));
    rerun_if_changed_dir(&workspace_root.join("src/parser"));
    rerun_if_changed_dir(&workspace_root.join("src/dfa_compiler"));
    rerun_if_changed_dir(&workspace_root.join("src/util"));
    rerun_if_changed_dir(&workspace_root.join("src/lr"));

    // Generate the LL (recursive-descent) parser.
    generate_parser(&ll_fixture, "generated_parser.rs", &workspace_root);

    // Generate the LALR(1) table-driven parser.
    generate_parser(&lalr_fixture, "generated_lalr_parser.rs", &workspace_root);
}

fn generate_parser(
    fixture_path: &std::path::Path,
    out_name: &str,
    workspace_root: &std::path::Path,
) {
    let source = fs::read_to_string(fixture_path).unwrap_or_else(|e| {
        panic!(
            "build.rs: failed to read benchmark fixture {}: {e}",
            fixture_path.display()
        )
    });

    let mut surface_parser = SurfaceParser::new();
    let surface = surface_parser.parse(&source).unwrap_or_else(|e| {
        panic!("build.rs: failed to parse benchmark fixture {fixture_path:?}: {e:?}")
    });

    let canonicalizer = Canonicalizer::new(fixture_path, &source);
    let ir = canonicalizer
        .canonicalize(surface)
        .unwrap_or_else(|e| panic!("build.rs: canonicalize failed for {fixture_path:?}: {e}"));

    let ir = Analyzer::new().analyze(ir);
    let ir = Lowerer::new().lower(ir);

    let generated = RustBackend::new(None, false, false).generate(&ir);

    let out_dir = PathBuf::from(env::var("OUT_DIR").expect("OUT_DIR"));
    let out_path = out_dir.join(out_name);
    fs::write(&out_path, &generated.source)
        .unwrap_or_else(|e| panic!("build.rs: failed to write {}: {e}", out_path.display()));

    // Suppress unused warning for workspace_root when not in test mode.
    let _ = workspace_root;
}

fn rerun_if_changed_dir(dir: &std::path::Path) {
    let Ok(entries) = fs::read_dir(dir) else {
        return;
    };
    for entry in entries.flatten() {
        let path = entry.path();
        if path.is_file() && path.extension().is_some_and(|ext| ext == "rs") {
            println!("cargo:rerun-if-changed={}", path.display());
        } else if path.is_dir() {
            rerun_if_changed_dir(&path);
        }
    }
}
