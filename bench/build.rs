//! Build script for `ehwaz-bench`.
//!
//! Regenerates the benchmark parser from `tests/fixtures/javascript.ehwaz` (in the
//! workspace root) whenever the grammar or any codegen-relevant source file changes.
//! The generated parser is written to `OUT_DIR/generated_parser.rs` and `include!`d
//! by `benches/parser.rs`.
//!
//! This guarantees the benchmark always measures current codegen rather than a stale
//! checked-in snapshot, without introducing a cyclic dependency on the `ehwaz` crate.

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

    let fixture_path = workspace_root.join("tests/fixtures/javascript.ehwaz");

    // Re-run if the fixture or any codegen-relevant source changes.
    println!("cargo:rerun-if-changed={}", fixture_path.display());
    rerun_if_changed_dir(&workspace_root.join("src/backend/rust"));
    rerun_if_changed_dir(&workspace_root.join("src/canonical"));
    rerun_if_changed_dir(&workspace_root.join("src/analyze"));
    rerun_if_changed_dir(&workspace_root.join("src/lower"));
    rerun_if_changed_dir(&workspace_root.join("src/parser"));
    rerun_if_changed_dir(&workspace_root.join("src/dfa_compiler"));
    rerun_if_changed_dir(&workspace_root.join("src/util"));

    let source = fs::read_to_string(&fixture_path).unwrap_or_else(|e| {
        panic!(
            "build.rs: failed to read benchmark fixture {}: {e}",
            fixture_path.display()
        )
    });

    let mut surface_parser = SurfaceParser::new();
    let surface = surface_parser
        .parse(&source)
        .unwrap_or_else(|e| panic!("build.rs: failed to parse benchmark fixture: {e:?}"));

    let canonicalizer = Canonicalizer::new(&fixture_path, &source);
    let ir = canonicalizer
        .canonicalize(surface)
        .unwrap_or_else(|e| panic!("build.rs: canonicalize failed: {e}"));

    let ir = Analyzer::new().analyze(ir);
    let ir = Lowerer::new().lower(ir);

    let generated = RustBackend::new(None, false, false).generate(&ir);

    let out_dir = PathBuf::from(env::var("OUT_DIR").expect("OUT_DIR"));
    let out_path = out_dir.join("generated_parser.rs");
    fs::write(&out_path, &generated.source)
        .unwrap_or_else(|e| panic!("build.rs: failed to write {}: {e}", out_path.display()));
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
