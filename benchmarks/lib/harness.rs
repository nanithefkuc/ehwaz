// Unified benchmark harness for Ehwaz.
//
// Supports multiple modes (lex-only, parse-only, full-pipeline) and multiple
// lexer backends (DFA, DFA-no-alloc, peg).  The __DFA_PARSER_PATH__ placeholder
// is substituted by the shell orchestrator before compilation.
//
// re2c, ANTLR, and bison are external tools built separately and invoked
// directly from the shell orchestrator — they do not go through this harness.
//
// Usage:
//   ehwaz-bench-harness --mode <lex|parse|pipeline> \
//                       --lexer <dfa|dfa-no-alloc|peg> \
//                       --payload <path> \
//                       --iterations <n> --warmup <n> --cooldown-ms <n>

use std::env;
use std::fs;
use std::hint::black_box;
use std::time::{Duration, Instant};

// ---------------------------------------------------------------------------
// Generated parser – inlined at crate root so all items (including private
// DFA tables) are accessible to the no-alloc lexer below.
// ---------------------------------------------------------------------------

include!(r#"__DFA_PARSER_PATH__"#);

// ---------------------------------------------------------------------------
// DFA-no-alloc lexer – reimplements the match loop without Vec<Token>.
// Defined at crate root so it can access private generated items.
// ---------------------------------------------------------------------------

fn lex_count_only(input: &str) -> Result<usize, String> {
    let specs: [TermSpec; 12] = [
        TermSpec::regex(TokenKind::Number, &DFA_term_Json_NUMBER, 100, 0, false),
        TermSpec::regex(
            TokenKind::Whitespace,
            &DFA_term_Json_WHITESPACE,
            100,
            1,
            true,
        ),
        TermSpec::regex(TokenKind::String, &DFA_term_Json_STRING, 100, 2, false),
        TermSpec::literal(TokenKind::LitComma, ",", 200, 3, false),
        TermSpec::literal(TokenKind::LitColon, ":", 200, 4, false),
        TermSpec::literal(TokenKind::LitLbracket, "[", 200, 5, false),
        TermSpec::literal(TokenKind::LitRbracket, "]", 200, 6, false),
        TermSpec::literal(TokenKind::LitFalse, "false", 200, 7, false),
        TermSpec::literal(TokenKind::LitNull, "null", 200, 8, false),
        TermSpec::literal(TokenKind::LitTrue, "true", 200, 9, false),
        TermSpec::literal(TokenKind::LitLbrace, "{", 200, 10, false),
        TermSpec::literal(TokenKind::LitRbrace, "}", 200, 11, false),
    ];

    let mut pos = 0usize;
    let mut count = 0usize;

    while pos < input.len() {
        let rest = &input[pos..];
        let mut best_len = 0usize;
        let mut best_skip = false;
        let mut best_priority = 0u32;
        let mut best_order = 99usize;

        for (order, spec) in specs.iter().enumerate() {
            let matched = match &spec.matcher {
                MatchKind::Literal(value) => {
                    if rest.starts_with(value) {
                        Some(value.len())
                    } else {
                        None
                    }
                }
                MatchKind::Dfa(dfa) => match_dfa(dfa, rest.as_bytes()),
            };
            if let Some(len) = matched {
                if len == 0 {
                    continue;
                }
                let better = len > best_len
                    || (len == best_len && spec.priority > best_priority)
                    || (len == best_len && spec.priority == best_priority && order < best_order);
                if better {
                    best_len = len;
                    best_priority = spec.priority;
                    best_order = order;
                    best_skip = spec.skip;
                }
            }
        }

        if best_len == 0 {
            return Err(format!("unexpected char at pos {}", pos));
        }

        if !best_skip {
            count += 1;
        }
        pos += best_len;
    }

    Ok(count)
}

// ---------------------------------------------------------------------------
// PEG JSON parser – scannerless, for comparison.
// ---------------------------------------------------------------------------

peg::parser! {
    grammar peg_json() for str {
        rule ws()
            = [' ' | '\t' | '\r' | '\n']*

        rule hex_digit()
            = ['0'..='9' | 'a'..='f' | 'A'..='F']

        rule unicode_escape() -> usize
            = "u" hex_digit() hex_digit() hex_digit() hex_digit()
            { 1 }

        rule escape_sequence() -> usize
            = "\\" ['"' | '\\' | '/' | 'b' | 'f' | 'n' | 'r' | 't'] { 1 }
            / "\\" unicode_escape() { 1 }

        rule string_char() -> usize
            = e:escape_sequence() { e }
            / !("\"" / "\\") [_] { 1 }

        rule string() -> usize
            = "\"" chars:string_char()* "\"" { 1 + chars.into_iter().sum::<usize>() }

        rule int_part()
            = "0" / ['1'..='9'] ['0'..='9']*

        rule frac_part()
            = "." ['0'..='9']+

        rule exp_part()
            = ['e' | 'E'] ['+' | '-']? ['0'..='9']+

        rule number() -> usize
            = _:$("-"? int_part() frac_part()? exp_part()?) { 1 }

        rule array() -> usize
            = "[" ws() elems:(value() ** (ws() "," ws()))? ws() "]" {
                1 + elems.map(|v| v.into_iter().sum::<usize>()).unwrap_or(0)
            }

        rule member() -> usize
            = k:string() ws() ":" ws() v:value() { 1 + k + v }

        rule object() -> usize
            = "{" ws() members:(member() ** (ws() "," ws()))? ws() "}" {
                1 + members.map(|v| v.into_iter().sum::<usize>()).unwrap_or(0)
            }

        rule value() -> usize
            = ws() v:value_inner() ws() { v }

        rule value_inner() -> usize
            = o:object() { o }
            / a:array() { a }
            / s:string() { s }
            / n:number() { n }
            / "true" { 1 }
            / "false" { 1 }
            / "null" { 1 }

        pub rule json() -> usize
            = ws() v:value_inner() ws() ![_] { v }
    }
}

// ---------------------------------------------------------------------------
// Benchmark runners
// ---------------------------------------------------------------------------

fn run_lex_dfa(input: &str) -> Result<(), String> {
    let lexer = Lexer::new(input);
    let tokens = lexer
        .tokenize()
        .map_err(|e| format!("lex failed: {}", e.message))?;
    black_box(tokens);
    Ok(())
}

fn run_lex_dfa_no_alloc(input: &str) -> Result<(), String> {
    let count = lex_count_only(input).map_err(|e| format!("lex failed: {}", e))?;
    black_box(count);
    Ok(())
}

fn run_lex_peg(input: &str) -> Result<(), String> {
    let count = peg_json::json(input).map_err(|_| "peg parse failed".to_string())?;
    black_box(count);
    Ok(())
}

fn run_parse_dfa(input: &str) -> Result<(), String> {
    let mut parser =
        Parser::from_source(input).map_err(|e| format!("parser init failed: {}", e.message))?;
    let cst = parser
        .parse()
        .map_err(|e| format!("parse failed: {:?}", e))?;
    black_box(cst);
    Ok(())
}

fn run_parse_peg(input: &str) -> Result<(), String> {
    let count = peg_json::json(input).map_err(|_| "peg parse failed".to_string())?;
    black_box(count);
    Ok(())
}

// ---------------------------------------------------------------------------
// CLI
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Mode {
    Lex,
    Parse,
    Pipeline,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Backend {
    Dfa,
    DfaNoAlloc,
    Peg,
}

fn main() {
    let args: Vec<String> = env::args().collect();

    let mut mode = Mode::Lex;
    let mut backend = Backend::Dfa;
    let mut payload_path = String::new();
    let mut iterations = 0usize;
    let mut warmup = 0usize;
    let mut cooldown_ms = 0u64;

    let mut i = 1;
    while i < args.len() {
        match args[i].as_str() {
            "--mode" => {
                i += 1;
                mode = match args[i].as_str() {
                    "lex" => Mode::Lex,
                    "parse" => Mode::Parse,
                    "pipeline" => Mode::Pipeline,
                    other => {
                        eprintln!("unknown mode: {other}");
                        std::process::exit(2);
                    }
                };
            }
            "--lexer" => {
                i += 1;
                backend = match args[i].as_str() {
                    "dfa" => Backend::Dfa,
                    "dfa-no-alloc" => Backend::DfaNoAlloc,
                    "peg" => Backend::Peg,
                    other => {
                        eprintln!("unknown lexer: {other}");
                        std::process::exit(2);
                    }
                };
            }
            "--payload" => {
                i += 1;
                payload_path = args[i].clone();
            }
            "--iterations" => {
                i += 1;
                iterations = args[i].parse().unwrap_or(30);
            }
            "--warmup" => {
                i += 1;
                warmup = args[i].parse().unwrap_or(5);
            }
            "--cooldown-ms" => {
                i += 1;
                cooldown_ms = args[i].parse().unwrap_or(0);
            }
            _ => {}
        }
        i += 1;
    }

    if payload_path.is_empty() {
        eprintln!(
            "usage: --mode <lex|parse|pipeline> --lexer <dfa|dfa-no-alloc|peg> --payload <path> --iterations <n> --warmup <n> --cooldown-ms <n>"
        );
        std::process::exit(2);
    }

    let input = fs::read_to_string(&payload_path).expect("read payload");

    let run: fn(&str) -> Result<(), String> = match (mode, backend) {
        (Mode::Lex, Backend::Dfa) => run_lex_dfa,
        (Mode::Lex, Backend::DfaNoAlloc) => run_lex_dfa_no_alloc,
        (Mode::Lex, Backend::Peg) => run_lex_peg,
        (Mode::Parse, Backend::Dfa) => run_parse_dfa,
        (Mode::Parse, Backend::DfaNoAlloc) => {
            eprintln!("dfa-no-alloc is only valid for lex mode");
            std::process::exit(2);
        }
        (Mode::Parse, Backend::Peg) => run_parse_peg,
        (Mode::Pipeline, Backend::Dfa) => run_parse_dfa,
        (Mode::Pipeline, Backend::Peg) => run_parse_peg,
        (Mode::Pipeline, Backend::DfaNoAlloc) => {
            eprintln!("dfa-no-alloc is only valid for lex mode");
            std::process::exit(2);
        }
    };

    // Warmup.
    for _ in 0..warmup {
        let _ = run(&input);
    }

    // Measured iterations.
    for idx in 0..iterations {
        let start = Instant::now();
        let _ = run(&input);
        let elapsed_ms = start.elapsed().as_secs_f64() * 1000.0;
        println!("{elapsed_ms:.6}");

        if cooldown_ms > 0 && (idx + 1) < iterations {
            std::thread::sleep(Duration::from_millis(cooldown_ms));
        }
    }
}
