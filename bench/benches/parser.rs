//! Criterion benchmarks for the generated Rust parser.
//!
//! Two parsers are benchmarked on the same JavaScript-subset payload:
//!
//! - `generated` — LL recursive-descent parser from `javascript.ehwaz`.
//! - `generated_lalr` — LALR(1) table-driven parser from `javascript-lalr.ehwaz`.
//!
//! Both parsers are regenerated at build time by `bench/build.rs`, guaranteeing
//! the benchmark always measures current codegen.
//!
//! Run with:
//!     cargo bench -p ehwaz-bench
//!     cargo bench -p ehwaz-bench -- --save-baseline <name>
//!     cargo bench -p ehwaz-bench -- --baseline <name>

use criterion::{Criterion, Throughput, black_box, criterion_group, criterion_main};
use std::fs;

// The LL recursive-descent parser, generated from javascript.ehwaz.
mod generated {
    #![allow(
        dead_code,
        non_camel_case_types,
        non_snake_case,
        unused_imports,
        unused_mut,
        unused_variables,
        clippy::all
    )]
    include!(concat!(env!("OUT_DIR"), "/generated_parser.rs"));
}

// The LALR(1) table-driven parser, generated from javascript-lalr.ehwaz.
mod generated_lalr {
    #![allow(
        dead_code,
        non_camel_case_types,
        non_snake_case,
        unused_imports,
        unused_mut,
        unused_variables,
        clippy::all
    )]
    include!(concat!(env!("OUT_DIR"), "/generated_lalr_parser.rs"));
}

/// Resolve the path to a payload file in the workspace's `tests/payloads/` directory.
fn payload_path(name: &str) -> String {
    let manifest_dir = env!("CARGO_MANIFEST_DIR");
    format!("{manifest_dir}/../tests/payloads/javascript/{name}")
}

/// Load the benchmark payload, optionally replicated to a target size.
fn load_payload(replication: usize) -> String {
    let path = payload_path("sample_payload.js");
    let base = fs::read_to_string(&path).unwrap_or_else(|e| panic!("failed to read {path}: {e}"));
    if replication <= 1 {
        return base;
    }
    let mut out = String::with_capacity(base.len() * replication + replication);
    for _ in 0..replication {
        out.push_str(&base);
        out.push('\n');
    }
    out
}

/// Lexing only: tokenize the payload (LL and LALR share the same lexer codegen,
/// so this is the same for both).
fn bench_lex(c: &mut Criterion) {
    let payload = load_payload(100);
    let payload_bytes = payload.len() as u64;

    let mut group = c.benchmark_group("lex");
    group.throughput(Throughput::Bytes(payload_bytes));
    group.bench_function("tokenize", |b| {
        b.iter(|| {
            let _ = black_box(
                generated::Lexer::new(black_box(&payload))
                    .tokenize()
                    .unwrap(),
            );
        });
    });
    group.finish();
}

/// Parsing only: pre-lex once, then measure parse on cloned tokens.
/// Compares LL recursive-descent vs LALR table-driven.
fn bench_parse(c: &mut Criterion) {
    let payload = load_payload(100);
    // Each parser has its own Token/TokenKind types (separate codegen), so
    // each needs its own lex pass.
    let ll_tokens = generated::Lexer::new(&payload).tokenize().unwrap();
    let lalr_tokens = generated_lalr::Lexer::new(&payload).tokenize().unwrap();
    let token_count = ll_tokens.len() as u64;

    let mut group = c.benchmark_group("parse");
    group.throughput(Throughput::Elements(token_count));
    group.bench_function("ll_recursive_descent", |b| {
        b.iter(|| {
            let mut parser = generated::Parser::new(black_box(ll_tokens.clone()));
            let _ = black_box(parser.parse().unwrap());
        });
    });
    group.bench_function("lalr_table_driven", |b| {
        b.iter(|| {
            let mut parser = generated_lalr::Parser::new(black_box(lalr_tokens.clone()));
            let _ = black_box(parser.parse().unwrap());
        });
    });
    group.finish();
}

/// Full pipeline: lex + parse from source. Compares LL vs LALR end-to-end.
fn bench_pipeline(c: &mut Criterion) {
    let payload = load_payload(100);
    let payload_bytes = payload.len() as u64;

    let mut group = c.benchmark_group("pipeline");
    group.throughput(Throughput::Bytes(payload_bytes));
    group.bench_function("ll_recursive_descent", |b| {
        b.iter(|| {
            let mut parser =
                generated::Parser::from_source(black_box(&payload)).expect("lex+parse init failed");
            let _ = black_box(parser.parse().unwrap());
        });
    });
    group.bench_function("lalr_table_driven", |b| {
        b.iter(|| {
            let mut parser = generated_lalr::Parser::from_source(black_box(&payload))
                .expect("lex+parse init failed");
            let _ = black_box(parser.parse().unwrap());
        });
    });
    group.finish();
}

/// Smaller-payload variants for tighter per-op measurement.
/// Useful for isolating codegen changes that affect per-token overhead.
fn bench_small(c: &mut Criterion) {
    let payload = load_payload(1);
    let payload_bytes = payload.len() as u64;
    let ll_tokens = generated::Lexer::new(&payload).tokenize().unwrap();
    let lalr_tokens = generated_lalr::Lexer::new(&payload).tokenize().unwrap();
    let token_count = ll_tokens.len() as u64;

    let mut group = c.benchmark_group("small");

    group.throughput(Throughput::Bytes(payload_bytes));
    group.bench_function("lex", |b| {
        b.iter(|| {
            let _ = black_box(
                generated::Lexer::new(black_box(&payload))
                    .tokenize()
                    .unwrap(),
            );
        });
    });

    group.bench_function("ll_pipeline", |b| {
        b.iter(|| {
            let mut parser =
                generated::Parser::from_source(black_box(&payload)).expect("lex+parse init failed");
            let _ = black_box(parser.parse().unwrap());
        });
    });

    group.bench_function("lalr_pipeline", |b| {
        b.iter(|| {
            let mut parser = generated_lalr::Parser::from_source(black_box(&payload))
                .expect("lex+parse init failed");
            let _ = black_box(parser.parse().unwrap());
        });
    });

    // Switch throughput to elements for the parse benchmarks.
    group.throughput(Throughput::Elements(token_count));
    group.bench_function("ll_parse", |b| {
        b.iter(|| {
            let mut parser = generated::Parser::new(black_box(ll_tokens.clone()));
            let _ = black_box(parser.parse().unwrap());
        });
    });
    group.bench_function("lalr_parse", |b| {
        b.iter(|| {
            let mut parser = generated_lalr::Parser::new(black_box(lalr_tokens.clone()));
            let _ = black_box(parser.parse().unwrap());
        });
    });

    group.finish();
}

criterion_group! {
    name = benches;
    config = Criterion::default()
        .noise_threshold(0.05)
        .sample_size(20);
    targets = bench_lex, bench_parse, bench_pipeline, bench_small
}
criterion_main!(benches);
