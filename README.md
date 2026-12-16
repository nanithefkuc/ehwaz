# Ehwaz

Ehwaz v2 is an **engine-independent EBNF parser generator** written in Rust. A single `.ehwaz` grammar compiles to **LL(k) + Pratt**, **LALR(1)**, **IELR(1)**, **RNGLR**, or **Packrat + Pratt** parsers, producing **identical concrete syntax trees (CSTs)** on unambiguous valid inputs and **zero-copy borrowed typed ASTs** with zero runtime dependencies.

## Highlights

- **One grammar, five engines**: Switch between `--engine ll` (auto-`k` LL up to `k = 4` with Pratt operator precedence), `--engine lalr` (direct DeRemer/Pennello LALR(1)), `--engine ielr` (Denny & Malloy minimal LR(1) state splitting), `--engine glr` (right-nulled GLR over IELR(1)), and `--engine packrat` (ordered-choice memoized PEG + Pratt) without rewriting AST types.
- **Zero-dependency generated Rust**: Emits a single self-contained Rust Edition 2024 module with a byte-class DFA lexer, compact flat CST, zero-copy borrowed typed AST wrappers, and both fail-fast (`parse`) and error-recovering (`parse_recovering`) entry points.
- **Built-in interpreter & tooling**: Check grammars across engines (`ehwaz check --engine all`), parse sample files immediately without codegen (`ehwaz parse --tree`), inspect facts/states/DFA/schema (`ehwaz inspect`), and format grammars idempotently (`ehwaz fmt`). Compile warnings (such as unreachable rules or shadowed PEG arms) are reported on `stderr`.
- **First-class precedence & templates**: Express prefix, postfix, left-, right-, and non-associative binary/ternary operators inline using `>` tiers, and reuse parameterized grammar templates such as `std.sep_by<T, SEP>`.

## Requirements

- **Rust 1.88+** (Edition 2024)

## Quick start

Build and run the CLI from the repository root (or install `ehwaz-cli` with `cargo install --path crates/ehwaz-cli`):

```sh
# 1. Check a grammar against default engines (ll,lalr) or all five engines
cargo run -p ehwaz-cli -- check my_lang.ehwaz --engine all

# 2. Format the grammar in place
cargo run -p ehwaz-cli -- fmt my_lang.ehwaz --write

# 3. Parse a sample file directly with any built-in interpreter
cargo run -p ehwaz-cli -- parse my_lang.ehwaz sample.txt --engine ll --tree
cargo run -p ehwaz-cli -- parse my_lang.ehwaz sample.txt --engine lalr --tree
cargo run -p ehwaz-cli -- parse my_lang.ehwaz sample.txt --engine packrat --tree

# 4. Inspect grammar facts, states, lexer DFA, and inferred AST schema
cargo run -p ehwaz-cli -- inspect my_lang.ehwaz --engine lalr

# 5. Generate a standalone Rust parser module
cargo run -p ehwaz-cli -- generate my_lang.ehwaz --engine lalr --out generated/my_lang.rs
```

### A complete Ehwaz v2 grammar

```ehwaz
use std.ascii.IDENT
use std.num.UINT
use std.ws.WHITESPACE
use std.comment.C_LINE

skip WHITESPACE
trivia C_LINE

start program = stmts:stmt*

stmt = "let" name:IDENT "=" value:expr ";" -> Let
     | value:expr ";"                      -> Expr

expr = val:UINT                  -> Int
     | name:IDENT                -> Var
     | "(" inner:expr ")"        -> Paren
     > postfix
       callee:expr "(" (args:expr ("," args:expr)*)? ")" -> Call
     > right
       lhs:expr "^" rhs:expr     -> Pow
     > prefix
       "-" operand:expr          -> Neg
     > left
       lhs:expr "*" rhs:expr     -> Mul
     | lhs:expr "/" rhs:expr     -> Div
     > left
       lhs:expr "+" rhs:expr     -> Add
     | lhs:expr "-" rhs:expr     -> Sub
     > nonassoc
       lhs:expr "<" rhs:expr     -> Lt
     > right
       cond:expr "?" then_val:expr ":" else_val:expr -> Cond
```

### Using the generated Rust parser

Include or declare the emitted file as a regular Rust module—no external crates are required:

```rust
mod my_lang;

use my_lang::{ExprKind, RecoveryOptions, StmtKind, parse, parse_recovering};

fn main() {
    let source = "let x = -2^2 + 3 * 4; // comment\n";
    let parsed = parse(source).expect("valid input");

    for stmt in parsed.root().stmts() {
        match stmt.kind() {
            StmtKind::Let(let_stmt) => {
                println!("let {} = {}", let_stmt.name(), let_stmt.value().text());
                if let ExprKind::Add(add) = let_stmt.value().kind() {
                    println!("  lhs={}, rhs={}", add.lhs().text(), add.rhs().text());
                }
            }
            StmtKind::Expr(expr_stmt) => {
                println!("expr: {}", expr_stmt.value().text());
            }
            StmtKind::ErrorVariant(node) => {
                println!("error node: {}", node.text());
            }
        }
    }

    // Canonical S-expression CST (identical across all accepting engines)
    println!("{}", parsed.tree().format_sexpr());

    // Best-effort error recovery
    let report = parse_recovering("let x = ; 1 < 2 < 3;", RecoveryOptions::default());
    for err in report.errors() {
        let (line, col) = err.line_col("let x = ; 1 < 2 < 3;");
        eprintln!("{line}:{col}: {err}");
    }
}
```

### Using the `ehwaz` library crate

```rust
use ehwaz::{
    EngineKind, MemorySourceProvider, compile_source, emit_rust, format_sexpr, parse_source,
};

let grammar = r#"
    use std.ws.WHITESPACE
    use std.num.UINT
    skip WHITESPACE
    start expr = val:UINT -> Int
               > left lhs:expr "+" rhs:expr -> Add
"#;

let compiled = compile_source(
    "calc",
    "calc.ehwaz",
    grammar,
    EngineKind::Lalr,
    &MemorySourceProvider::new(),
)
.expect("grammar compiles");

let tree = parse_source(&compiled, "1 + 2 + 3").expect("valid expression");
println!("{}", format_sexpr(&tree, &compiled.hir, &compiled.schema));

let rust_module = emit_rust(&compiled).expect("emit Rust parser");
assert!(rust_module.contains("pub fn parse"));
```

## Choosing a parser engine

| Aspect | `--engine ll` (LL(k) + Pratt) | `--engine lalr` (LALR(1)) | `--engine ielr` (IELR(1)) | `--engine glr` (RNGLR) | `--engine packrat` (Packrat + Pratt) |
|---|---|---|---|---|---|
| Lookahead / Splitting | Per-decision auto-`k` (`k` in `1..=4`) | Strict 1-token LALR(1) | Minimal LR(1) state splitting | Unbounded across parallel GSS heads over IELR(1) | Unbounded ordered-choice backtracking (memoized `O(n)`) |
| Left recursion | Rejected outside `>` operator tiers | Direct & mutual left recursion supported | Direct & mutual left recursion supported | Arbitrary left, right & hidden left recursion | Rejected outside `>` operator tiers |
| Operator precedence | Pratt parser with `u8` binding powers | Structural precedence stratification | Structural precedence stratification | Structural precedence stratification | Pratt parser with `u8` binding powers |
| Repeats (`*`, `+`) | Iterative loops | Left-recursive BNF (`O(1)` stack depth) | Left-recursive BNF (`O(1)` stack depth) | Right-nulled BNF / SPPF | Iterative greedy loops |
| Conflicts / Ambiguity | Compile error at `k = 4` (`E_LL_CONFLICT`) | Compile error (`E_LR_CONFLICT`) | Splits LALR-inadequate LR(1) states; fails only if non-LR(1) | Compiles general CFG; strict runtime `E_PARSE_AMBIGUOUS` on multi-parse inputs | Ordered-choice resolution (warns on unreachable arms `W_PEG_SHADOWED_ARM`) |
| CST & AST output | **Identical on valid unambiguous inputs** | **Identical on valid unambiguous inputs** | **Identical on valid unambiguous inputs** | **Identical on valid unambiguous inputs** | **Identical when ordered choice agrees with CFG** |

## CLI at a glance

| Command | Purpose |
|---|---|
| `ehwaz generate <INPUT> --engine <ll\|lalr\|ielr\|glr\|packrat> [--target rust] [--out <FILE> \| --out-dir <DIR>] [--name <NAME>]` | Compile a grammar and emit parser source code (warnings on `stderr`) |
| `ehwaz check <INPUT> [--engine ll,lalr\|...\|all] [--diagnostic-format human\|json]` | Validate a grammar across selected engines (warnings and errors on `stderr`) |
| `ehwaz fmt <INPUT> [--check \| --write] [--width 100]` | Format an `.ehwaz` grammar file |
| `ehwaz parse <INPUT> <SAMPLE> [--engine <ll\|lalr\|ielr\|glr\|packrat>] [--tree] [--recover]` | Interpret a grammar directly against a sample input |
| `ehwaz inspect <INPUT> [--engine <ll\|lalr\|ielr\|glr\|packrat>] [--facts] [--states] [--dfa] [--schema]` | Dump grammar facts, parser tables/warnings, lexer DFA, and inferred AST schema |

## Verification

```sh
cargo fmt --all -- --check
cargo clippy --workspace --all-targets --all-features --locked -- -D warnings
RUSTDOCFLAGS="-D warnings" cargo doc --workspace --no-deps --locked
cargo test --workspace --all-targets --locked
```

## Documentation

- [Grammar Reference & Conventions](docs/grammar.md) — `.ehwaz` v2 syntax, standard library, fragments, templates, channels, variants, operator precedence tiers, and formatting conventions
- [CLI, Library & Generated API Reference](docs/cli-and-api.md) — all CLI commands, `ehwaz` crate entry points, and the generated Rust parser/CST/AST API
- [Architecture, Pipeline & IR](docs/architecture.md) — compiler stages, arena IDs, `Hir`, `LexPlan`, `Schema`, `TreePlan`, `EnginePlan`, and diagnostic codes
- [Developing Parser Strategies](docs/parser-strategies.md) — internals of LL(k)+Pratt, LALR(1), IELR(1), RNGLR, and Packrat+Pratt, CST parity invariants, and a guide to adding new strategies
- [Implementing a New Language Backend](docs/implementing-a-backend.md) — complete guide to building a new target code generator (identifier hygiene, lexer DFA, CST builder, engine emitters, typed ASTs, and conformance testing)
- [Limitations, Guarantees & Conventions](docs/limitations-and-conventions.md) — hard capacity bounds, lexer/grammar/strategy/backend limitations, and repository engineering conventions

## License

Licensed under the [MIT License](LICENSE).
