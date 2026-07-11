# Ehwaz state review and roadmap

Reviewed on 2026-07-11 against `v1/main` after the LALR merge.

## Executive assessment

Ehwaz has moved beyond a prototype compiler architecture: it has a canonical IR, separate analysis/lowering stages, deterministic code generation, two target languages, three useful parsing modes, and generated-parser integration tests. The LALR implementation is already materially faster than recursive descent on the JavaScript benchmark.

The main release risk is no longer parser breadth. It is **generated API correctness and polish at grammar edge cases**: identifier hygiene, AST type inference, operator metadata, warning-free output, CI portability, and richer diagnostics. Those should be addressed before adding another parser family.

### Current scorecard

| Area | State | Assessment |
|---|---|---|
| Grammar frontend | Functional EBNF, imports, labels, operators | Strong base; ASI and advanced AST annotations need usability testing |
| LL(k) | Predictive codegen with automatic lookahead when `%type` is omitted | Mature core |
| Pratt | Useful infix precedence/associativity path | Promising; operator metadata/codegen needs cleanup |
| LALR(1) | LR construction, merge, precedence resolution, Rust/Kotlin drivers | Functional and fast; source/table size and AST parity need work |
| Lexer | Combined DFA, longest match, literal priority | Correctly structured; throughput is now the full-pipeline bottleneck |
| Errors | Message plus byte span; LALR expected-token sets | Good minimum, not yet IDE-grade; no recovery or source renderer |
| Rust backend | Compiles and runs representative generated parsers | Functional; generated naming/warnings are release blockers |
| Kotlin backend | Compiles and runs the same representative matrix | Functional; portability depends on modern Kotlin/`UInt` |
| Tests | 622 unit, 9 generated-parser integration, 19 pipeline tests | Broad and much faster; no hosted CI or fuzzing found |
| Documentation | Strategy/API-focused README and references | Significantly improved; should be versioned with releases |

## Evidence collected

### Correctness and test signal

`cargo test --workspace --all-targets` passes:

- 622 library unit tests;
- 9 generated-parser integration tests covering Rust/Kotlin, LL+AST, recursive JSON, Pratt, and LALR;
- 19 pipeline tests;
- 2 IR/lexer snapshots;
- all benchmark smoke cases.

The integration refactor reduced that suite's generated-parser section from roughly 54.8 seconds to 13.0 seconds on the review machine by compiling once per fixture/backend.

### Performance snapshot

Criterion, JavaScript-subset fixture, 20 samples:

| Benchmark | Median/estimate | Throughput |
|---|---:|---:|
| Lexer only | ~1.70 ms | ~24.1 MiB/s |
| LL parse only | ~4.94 ms | ~2.29 M tokens/s |
| LALR parse only | ~0.584 ms | ~19.3 M tokens/s |
| LL lex+parse | ~6.67 ms | ~6.15 MiB/s |
| LALR lex+parse | ~2.38 ms | ~17.2 MiB/s |
| Small LL parse | ~28.1 µs | ~4.06 M tokens/s |
| Small LALR parse | ~4.85 µs | ~23.5 M tokens/s |

On this workload LALR parsing is approximately **8.4× faster** than LL parsing, and its full pipeline is approximately **2.8× faster**. Once LALR is selected, lexing dominates end-to-end time.

The current Criterion comparison also reports a ~10–13% regression for the large LALR parse/pipeline against its local prior baseline. Treat that as a prompt for controlled profiling, not a definitive regression: pin CPU settings, commit named baselines, and separate error-table changes from parser hot-path changes.

### Generated size

JavaScript benchmark output:

| Output | Bytes | Lines |
|---|---:|---:|
| LL Rust parser | 92,824 | 2,240 |
| LALR Rust parser | 192,934 | 7,183 |

LALR source is about **2.1× larger by bytes** and **3.2× larger by lines**. Dense ACTION/GOTO arrays and the duplicated expected-token rows are the main likely contributors.

The optimized Ehwaz CLI binary is approximately 7.5 MB on the review Linux host.

### Quality signal

`cargo clippy --workspace --all-targets` succeeds but reports 36 library warnings (61 when test duplicates are included), plus generated benchmark warnings. Important generated warnings include:

- unreachable operator-resolution match arms for repeated `infix` groups;
- non-uppercase LALR table constants;
- non-idiomatic Rust AST type/variant names;
- avoidable Kotlin casts/safe calls and dead generated helpers.

No hosted CI configuration was present in the repository at review time.

## Highest-priority findings

### P0: generated identifier hygiene

A label named `type` caused Rust code generation to panic while parsing its own generated source. Generated Rust AST names such as `moduleNode` also violate Rust naming conventions.

**Recommendation**

Create one backend-independent symbol-allocation pass with per-language policies:

- reserved-word escaping (`r#type` in Rust, backticks or stable renaming in Kotlin);
- PascalCase type/variant names and snake/camel field names;
- deterministic collision suffixes after normalization;
- diagnostics when two source names collapse to the same target symbol;
- snapshot tests for every target's keyword list and punctuation-heavy literals.

**Release criterion:** arbitrary legal Ehwaz labels/rule names never make a backend panic or emit uncompilable identifiers.

### P0: AST shape inference and backend parity

Labels across alternatives/unlabeled rules exposed unresolved Kotlin types and an unreachable Rust conversion path. LALR constructs CST nodes but does not yet capture labeled fields with LL-equivalent semantics.

**Recommendation**

Replace ad-hoc backend inference with a typed AST schema finalized before code generation. Each field should have an explicit resolved target:

```text
FieldType = TokenText | Node(NodeId) | Optional(T) | List(T) | Sum([T...])
```

Validate incompatible labels during analysis and emit a grammar diagnostic rather than backend code that later fails. Define whether LALR reductions carry field actions; either implement parity or reject labeled LALR AST generation explicitly.

**Release criterion:** the same supported AST schema compiles and produces equivalent values in Rust and Kotlin; unsupported shapes fail during analysis with a source span.

### P0: operator-group correctness

Generated Rust currently emits unreachable resolution arms when several precedence levels use the same `infix` group name. This is both noisy and a potential semantic ambiguity for AST operator resolution.

**Recommendation**

Separate **fixity** (`prefix`, `infix`, `postfix`) from a stable operator-group identity. Resolve operators by token ID/spelling plus group ID rather than matching repeated display names. Add tests that inspect AST operator values across every precedence level, not only parse-tree shape.

**Release criterion:** the JavaScript LALR/Pratt fixtures compile warning-free and every declared operator maps to the intended generated enum value.

### P0: continuous integration

Local breadth is good, but there is no automated guarantee that Kotlin is installed or that non-Linux behavior remains valid.

**Recommendation**

Add CI jobs for:

- Linux: fmt, clippy with warnings denied, full Rust+Kotlin suite;
- macOS and Windows: build plus Rust generated-parser integration;
- stable Rust and a documented MSRV;
- at least one pinned Kotlin compiler/JDK pair;
- generated output cleanliness (`rustc -D warnings` where practical and Kotlin warnings tracked).

## Diagnostics and recovery

The LALR error improvement now reaches LL-level token detail, but `ParseError` is still only `{ message, span }`.

### Near-term diagnostic model

Use structured fields and render text at the API boundary:

```text
ParseError {
  code,
  span,
  found: Option<TokenKind>,
  expected: Vec<TokenKind>,
  rule_or_state_context,
  message_override,
}
```

Add:

1. byte offset to line/column conversion;
2. a source excerpt with caret/range;
3. stable machine-readable codes;
4. token display labels distinct from internal terminal IDs;
5. optional rule stack for LL and state/nonterminal context for LALR.

### Error recovery

Keep fail-fast as the default API, then add opt-in recovery:

- LL: panic-mode synchronization from `%sync`/FOLLOW sets;
- LALR: yacc-style `error` transitions or synchronization token sets;
- cap cascading errors and mark recovered/synthetic CST nodes;
- return `ParseReport { cst, errors }` separately from strict `parse()`.

Do not add recovery before structured errors and source rendering are stable.

## Performance roadmap

### 1. Compact LALR tables and error metadata

The generated LALR source is the clearest size issue. The expected-token table duplicates information already encoded in ACTION and is used only on failure.

Evaluate, in order:

1. derive expected tokens by scanning the current ACTION row only on error;
2. represent valid columns as per-state bitsets;
3. sparse rows with a default action;
4. row displacement/table compression for ACTION and GOTO;
5. emit numeric flat arrays rather than deeply formatted nested source arrays.

Track generated bytes, compile time, parse time, and error-path time independently. Avoid optimizing only runtime while making downstream compilation significantly worse.

### 2. Profile the lexer

At ~24 MiB/s, lexing dominates the LALR pipeline. Use `perf`, callgrind, or samply to separate:

- byte-class lookup and bounds checks;
- token allocation/vector growth;
- skip/trivia handling;
- UTF-8 boundary checks;
- literal matching versus combined DFA matching.

Likely experiments:

- preallocate tokens from input-size heuristics;
- use flat immutable tables with narrower integer widths where safe;
- remove duplicated literal/regex dispatch work;
- expose a streaming/token-cursor mode so callers can avoid materializing all tokens;
- benchmark ASCII source and Unicode-heavy source separately.

### 3. Reduce CST construction overhead

Parsing benchmarks include CST allocation. Add separate modes/benchmarks for:

- recognize only;
- CST without field metadata;
- CST+fields;
- CST→AST conversion.

This will show whether LL's gap is dispatch cost, node bookkeeping, or both. Consider arena capacity estimates from token count and compact field storage shared across backends.

### 4. Generation and compile time

Add benchmarks for grammar compilation itself:

- canonicalization/regex compilation;
- FIRST/FOLLOW and LL(k);
- LR(1) construction and LALR merge;
- source formatting;
- downstream `rustc`/`kotlinc` compile time.

For large grammars, cache compiled terminal DFAs and stable IR sections by fingerprint only after correctness tests prove cache invalidation.

## User ergonomics and syntax

### CLI

High-value additions:

- typed Clap enum for `--target` with shell completion;
- `ehwaz check grammar.ehwaz` (analyze without writing generated code);
- `--stdout` for one generated source file;
- `--diagnostic-format human|json`;
- `--deny-warnings` for CI;
- explicit overwrite/check mode for generated regions;
- print a concise success summary listing files and selected parser strategy.

Clarify installation and versioning before publishing: binary name, MSRV, Kotlin/JDK support, and IR compatibility policy should be part of release metadata.

### Grammar readability

The core EBNF is readable. Areas to improve:

- make parser strategy defaults visible through `ehwaz check` output;
- provide first-class separated-list syntax or make `@list` affect parsing, not only metadata;
- improve operator syntax so fixity, precedence level, and semantic group are distinct;
- add aliases/display names for literal token diagnostics;
- provide an official formatter to remove ASI/indentation ambiguity;
- emit a warning for labels whose inferred AST cardinality/type is surprising;
- document and test import namespace/collision rules.

Avoid adding many annotations until the existing `@node`, `@field`, `@list`, `@trivia`, and `@op` semantics are fully enforced in both backends.

## More parser families

### Recommended order

1. **IELR(1) or stronger LR table construction** — best incremental extension if LALR state merging creates avoidable conflicts in real grammars. It reuses most of the current LR pipeline and generated driver.
2. **GLR** — valuable for genuinely ambiguous programming-language grammars and partial/incomplete editor input. Requires a graph-structured stack, packed parse forest, ambiguity API, and careful memory controls.
3. **PEG/packrat** — useful if ordered choice, syntactic predicates, and scannerless-style ergonomics become product goals. It has different semantics from the current context-free alternatives and should be an explicit grammar family, not an LL fallback.
4. **Earley** — broad CFG support and good diagnostic/reference value, but likely lower priority than GLR for production code generation.

Do not add all four. Gather failing real-world grammars and select the next family based on conflict/ambiguity data. A stronger LR variant likely offers the best implementation leverage today.

## Portability

### Generated runtimes

- Define a Rust MSRV and decide whether generated code targets edition 2021 or 2024.
- Consider a `no_std + alloc` Rust mode by isolating formatting/error rendering from the parser core.
- Pin supported Kotlin/JDK versions; evaluate replacing public `UInt` indices with `Int` for broader Java interop unless unsigned ranges are required.
- Add 32-bit target checks because node/table indices use `u32`/`UInt` while host indexing uses `usize`/`Int`.
- Test big-endian assumptions if serialized tables are introduced.

### Compiler distribution

The compiler is a good candidate for:

- prebuilt Linux/macOS/Windows binaries;
- `cargo install` publication;
- a WASI/WebAssembly build for browser/editor grammar checking, provided filesystem imports are abstracted;
- a library API with virtual file/input providers rather than direct path-only imports.

### Additional codegen targets

Prioritize based on users, but likely candidates are:

1. TypeScript for web tooling and editor integrations;
2. C/C++ for embedding and broad FFI portability;
3. Swift if Apple tooling is a target.

Before a third backend, extract and test a backend conformance contract (tokenization, CST shape, AST values, errors) so parity is measurable rather than manual.

## Testing beyond examples

Add the following in priority order:

1. differential tests: equivalent LL and LALR grammars must tokenize and produce normalized CSTs identically;
2. backend conformance: Rust and Kotlin outputs must agree on tokens, CST, AST, and structured errors;
3. negative generated-parser tests for invalid payloads and exact spans/expected sets;
4. fuzz the `.ehwaz` lexer/parser and ensure no panic;
5. fuzz generated lexers against `regex-automata` reference matching;
6. property tests for FIRST/FOLLOW, LR closure/goto, and table invariants;
7. corpus tests with medium real grammars, not only expression grammars;
8. deterministic generation tests across repeated runs and platforms.

## Proposed delivery phases

### Phase 0 — release hardening

- identifier hygiene and keyword escaping;
- typed AST-schema validation;
- operator-group correctness;
- LALR AST behavior explicitly implemented or rejected;
- hosted CI and warning budget;
- structured negative parser tests.

### Phase 1 — diagnostics and ergonomics

- structured errors, line/column excerpts, JSON diagnostics;
- `check` command and formatter groundwork;
- backend conformance contract;
- installation/version compatibility policy.

### Phase 2 — performance and scale

- compressed LALR tables/expected sets;
- lexer and CST profiling;
- generation/downstream compile benchmarks;
- medium and large grammar corpus.

### Phase 3 — portability and new capabilities

- MSRV/JDK/32-bit matrix;
- optional `no_std + alloc` generated Rust runtime;
- virtual filesystem/WASM compiler API;
- decide between IELR and GLR from corpus evidence;
- only then evaluate a third codegen backend.

## Suggested release gate

Call the next release candidate ready when:

- all supported generated outputs compile warning-free on CI;
- no legal source identifier can crash code generation;
- unsupported AST shapes fail during analysis with a useful span;
- Rust/Kotlin conformance covers valid and invalid payloads for LL, Pratt, and LALR;
- LALR table size is tracked and expected-token diagnostics add negligible hot-path cost;
- README quick-start commands are exercised in CI;
- parser strategy, compiler version, and compatibility requirements are printed/documented consistently.
