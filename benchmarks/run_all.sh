#!/usr/bin/env bash
# ---------------------------------------------------------------------------
# run_all.sh — unified Ehwaz benchmark suite
#
# Single entry point.  Generates parsers, runs lexing / parsing / full-pipeline
# benchmarks across all payloads, saves per-commit historical data, and
# produces a markdown report.
#
# Internal backends:   ehwaz-dfa, ehwaz-dfa-no-alloc, peg
# External lexer:      re2c
# External parsers:    ANTLR (JVM), bison+flex (C)
#
# Usage:
#   bash benchmarks/run_all.sh [--iterations 30] [--warmup 5] [--cooldown-ms 500] [--cpu-core 0] [--all-payloads]
# ---------------------------------------------------------------------------

set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
source "$SCRIPT_DIR/lib/common.sh"

# ---------------------------------------------------------------------------
# CLI overrides
# ---------------------------------------------------------------------------

ITERATIONS="$DEFAULT_ITERATIONS"
WARMUP="$DEFAULT_WARMUP"
COOLDOWN_MS="$DEFAULT_COOLDOWN_MS"
CPU_CORE="$DEFAULT_CPU_CORE"
ALL_PAYLOADS=0
MAX_PAYLOAD_MB=5

while [[ $# -gt 0 ]]; do
    case "$1" in
        --iterations)   ITERATIONS="$2"; shift 2 ;;
        --warmup)       WARMUP="$2";     shift 2 ;;
        --cpu-core)     CPU_CORE="$2";    shift 2 ;;
        --cooldown-ms)  COOLDOWN_MS="$2"; shift 2 ;;
        --all-payloads) ALL_PAYLOADS=1;    shift   ;;
        *) die "Unknown argument: $1" ;;
    esac
done

# ---------------------------------------------------------------------------
# Pre-flight checks
# ---------------------------------------------------------------------------

need_cmd cargo
need_cmd python3
need_cmd git

if [[ ! -f "$PROJECT_DIR/Cargo.toml" ]]; then
    die "Cargo.toml not found at $PROJECT_DIR"
fi

# ---------------------------------------------------------------------------
# Collect metadata
# ---------------------------------------------------------------------------

COMMIT=$(git -C "$PROJECT_DIR" rev-parse HEAD 2>/dev/null || echo "unknown")
TIMESTAMP=$(date -u +"%Y-%m-%dT%H:%M:%SZ")
COMMIT_SUMMARY=$(git -C "$PROJECT_DIR" log -1 --pretty=%s 2>/dev/null || echo "unknown")
RESULTS_DIR="$BENCH_DIR/results/$COMMIT"
TASKSET_USED=0
if has_cmd taskset; then
    TASKSET_USED=1
fi

header "Ehwaz Benchmark Suite"
echo "  commit:     $COMMIT"
echo "  summary:    $COMMIT_SUMMARY"
echo "  iterations: $ITERATIONS (warmup $WARMUP)"
echo "  cooldown:   ${COOLDOWN_MS} ms"
echo "  cpu core:   $CPU_CORE"
echo "  taskset:    $([[ "$TASKSET_USED" -eq 1 ]] && echo yes || echo no)"

# ---------------------------------------------------------------------------
# Discover payloads
# ---------------------------------------------------------------------------

mapfile -t PAYLOAD_FILES < <(list_payloads)

if [[ ${#PAYLOAD_FILES[@]} -eq 0 ]]; then
    die "No payloads found in $PAYLOADS_DIR"
fi

# Filter large payloads unless --all-payloads is set.
if [[ "$ALL_PAYLOADS" -eq 0 ]]; then
    FILTERED=()
    MAX_BYTES=$((MAX_PAYLOAD_MB * 1024 * 1024))
    for pf in "${PAYLOAD_FILES[@]}"; do
        size=$(payload_size "$PAYLOADS_DIR/$pf")
        if [[ "$size" -le "$MAX_BYTES" ]]; then
            FILTERED+=("$pf")
        else
            echo "  skipping $pf ($(python3 -c "print(f'{int($size)/1024/1024:.1f}')") MiB > ${MAX_PAYLOAD_MB} MiB limit)"
        fi
    done
    PAYLOAD_FILES=("${FILTERED[@]}")
fi

echo "  payloads:   ${#PAYLOAD_FILES[@]} files"

# ---------------------------------------------------------------------------
# Group payloads by grammar, generate Ehwaz parsers, build harnesses
# ---------------------------------------------------------------------------

mkdir -p "$GENERATED_PARSERS_DIR"

declare -A GRAMMARS
for pf in "${PAYLOAD_FILES[@]}"; do
    grammar=$(grammar_for_payload "$pf")
    GRAMMARS["$grammar"]=1
done

declare -A DFA_PARSERS

header "Generating Ehwaz parsers (DFA)"
for grammar in "${!GRAMMARS[@]}"; do
    grammar_name=$(basename "$grammar" .ehwaz)
    step "Grammar: $grammar_name"

    dfa_parser=$(generate_parser "$grammar" "${grammar_name}-dfa")
    DFA_PARSERS["$grammar"]="$dfa_parser"
done

declare -A HARNESS_BINS
header "Building Rust harnesses"
for grammar in "${!GRAMMARS[@]}"; do
    grammar_name=$(basename "$grammar" .ehwaz)
    dfa_parser="${DFA_PARSERS[$grammar]}"
    dfa_parser_abs=$(resolve_path "$dfa_parser")

    harness_bin=$(build_harness "$grammar_name" "$dfa_parser_abs")
    HARNESS_BINS["$grammar"]="$harness_bin"
done

# ---------------------------------------------------------------------------
# Build external tools (best-effort, skipped if tooling not installed)
# ---------------------------------------------------------------------------

mkdir -p "$EXTERNAL_TOOLS_DIR"

header "Building external tools"

RE2C_BIN=$(build_re2c_lexer)
FLEX_BIN=$(build_flex_lexer)
ANTLR_BIN=$(build_antlr_parser)
BISON_BIN=$(build_bison_parser)

if [[ -n "$RE2C_BIN" ]]; then
    echo "  re2c:   ✓  $RE2C_BIN"
fi
if [[ -n "$FLEX_BIN" ]]; then
    echo "  flex:   ✓  $FLEX_BIN"
fi
if [[ -n "$ANTLR_BIN" ]]; then
    echo "  ANTLR:  ✓  $ANTLR_BIN"
fi
if [[ -n "$BISON_BIN" ]]; then
    echo "  bison:  ✓  $BISON_BIN"
fi

# ---------------------------------------------------------------------------
# Run benchmarks
# ---------------------------------------------------------------------------

mkdir -p "$RESULTS_DIR"

header "Running benchmarks"

declare -A MODES
MODES["lexing"]="lex"
MODES["parsing"]="parse"
MODES["pipeline"]="pipeline"

# Internal backends tested inside the Rust harness.
LEXERS_LEX="dfa dfa-no-alloc peg"
LEXERS_PARSE="dfa peg"
LEXERS_PIPELINE="dfa peg"

for pf in "${PAYLOAD_FILES[@]}"; do
    payload_path="$PAYLOADS_DIR/$pf"
    payload_label=$(payload_label "$pf")
    grammar=$(grammar_for_payload "$pf")
    harness_bin="${HARNESS_BINS[$grammar]}"
    size_bytes=$(payload_size "$payload_path")

    echo ""
    echo "  ── Payload: $payload_label ($(python3 -c "print(f'{int($size_bytes)/1024/1024:.2f}')") MiB) ──"

    # ---- Lexing ----
    step "lexing"

    for lexer in $LEXERS_LEX; do
        # dfa-no-alloc uses JSON-specific DFA tables.
        if [[ "$lexer" == "dfa-no-alloc" && "$pf" != json-* ]]; then
            continue
        fi
        raw_file="$RESULTS_DIR/${payload_label}_lexing_${lexer}.txt"
        printf '    %-20s' "$lexer"
        run_bench "$harness_bin" "lex" "$lexer" "$payload_path" \
            "$ITERATIONS" "$WARMUP" "$COOLDOWN_MS" "$raw_file"
        echo "  ✓  ($(wc -l < "$raw_file") iterations)"
    done

    # External lexer: re2c (JSON only).
    if [[ -n "$RE2C_BIN" && "$pf" == json-* ]]; then
        raw_file="$RESULTS_DIR/${payload_label}_lexing_re2c.txt"
        printf '    %-20s' "re2c"
        run_external_bench "$RE2C_BIN" "$payload_path" \
            "$ITERATIONS" "$WARMUP" "$COOLDOWN_MS" "$raw_file"
        echo "  ✓  ($(wc -l < "$raw_file") iterations)"
    fi

    # External lexer: flex (JSON only).
    if [[ -n "$FLEX_BIN" && "$pf" == json-* ]]; then
        raw_file="$RESULTS_DIR/${payload_label}_lexing_flex.txt"
        printf '    %-20s' "flex"
        run_external_bench "$FLEX_BIN" "$payload_path" \
            "$ITERATIONS" "$WARMUP" "$COOLDOWN_MS" "$raw_file"
        echo "  ✓  ($(wc -l < "$raw_file") iterations)"
    fi

    # ---- Parsing ----
    step "parsing"

    for lexer in $LEXERS_PARSE; do
        raw_file="$RESULTS_DIR/${payload_label}_parsing_${lexer}.txt"
        printf '    %-20s' "$lexer"
        run_bench "$harness_bin" "parse" "$lexer" "$payload_path" \
            "$ITERATIONS" "$WARMUP" "$COOLDOWN_MS" "$raw_file"
        echo "  ✓  ($(wc -l < "$raw_file") iterations)"
    done

    # External parsers: ANTLR, bison (JSON only).
    if [[ -n "$ANTLR_BIN" && "$pf" == json-* ]]; then
        raw_file="$RESULTS_DIR/${payload_label}_parsing_antlr.txt"
        printf '    %-20s' "antlr"
        run_external_bench "$ANTLR_BIN" "$payload_path" \
            "$ITERATIONS" "$WARMUP" "$COOLDOWN_MS" "$raw_file"
        echo "  ✓  ($(wc -l < "$raw_file") iterations)"
    fi

    if [[ -n "$BISON_BIN" && "$pf" == json-* ]]; then
        raw_file="$RESULTS_DIR/${payload_label}_parsing_bison.txt"
        printf '    %-20s' "bison"
        run_external_bench "$BISON_BIN" "$payload_path" \
            "$ITERATIONS" "$WARMUP" "$COOLDOWN_MS" "$raw_file"
        echo "  ✓  ($(wc -l < "$raw_file") iterations)"
    fi

    # ---- Full pipeline ----
    step "pipeline"

    for lexer in $LEXERS_PIPELINE; do
        raw_file="$RESULTS_DIR/${payload_label}_pipeline_${lexer}.txt"
        printf '    %-20s' "$lexer"
        run_bench "$harness_bin" "pipeline" "$lexer" "$payload_path" \
            "$ITERATIONS" "$WARMUP" "$COOLDOWN_MS" "$raw_file"
        echo "  ✓  ($(wc -l < "$raw_file") iterations)"
    done

    # External full-pipeline: ANTLR, bison (same as parse for these tools).
    if [[ -n "$ANTLR_BIN" && "$pf" == json-* ]]; then
        raw_file="$RESULTS_DIR/${payload_label}_pipeline_antlr.txt"
        printf '    %-20s' "antlr"
        run_external_bench "$ANTLR_BIN" "$payload_path" \
            "$ITERATIONS" "$WARMUP" "$COOLDOWN_MS" "$raw_file"
        echo "  ✓  ($(wc -l < "$raw_file") iterations)"
    fi

    if [[ -n "$BISON_BIN" && "$pf" == json-* ]]; then
        raw_file="$RESULTS_DIR/${payload_label}_pipeline_bison.txt"
        printf '    %-20s' "bison"
        run_external_bench "$BISON_BIN" "$payload_path" \
            "$ITERATIONS" "$WARMUP" "$COOLDOWN_MS" "$raw_file"
        echo "  ✓  ($(wc -l < "$raw_file") iterations)"
    fi
done

# ---------------------------------------------------------------------------
# Aggregate results into JSON
# ---------------------------------------------------------------------------

header "Aggregating results"

RECORD="$HISTORICAL_DATA/$COMMIT.json"
CONFIG_JSON="$RESULTS_DIR/config.json"

python3 - "$CONFIG_JSON" "$TASKSET_USED" "$CPU_CORE" "$ITERATIONS" "$WARMUP" "$COOLDOWN_MS" "$ALL_PAYLOADS" "$MAX_PAYLOAD_MB" <<'PYEOF'
import json
import sys

out_path = sys.argv[1]
config = {
    "taskset_used": bool(int(sys.argv[2])),
    "cpu_core": sys.argv[3],
    "iterations": int(sys.argv[4]),
    "warmup": int(sys.argv[5]),
    "cooldown_ms": int(sys.argv[6]),
    "all_payloads": bool(int(sys.argv[7])),
    "max_payload_mb": int(sys.argv[8]),
}
with open(out_path, "w", encoding="utf-8") as f:
    json.dump(config, f)
PYEOF

python3 "$BENCH_DIR/lib/report.py" aggregate \
    "$RESULTS_DIR" \
    "$PAYLOADS_DIR" \
    "$COMMIT" \
    "$TIMESTAMP" \
    "$COMMIT_SUMMARY" \
    "$RECORD" \
    "$CONFIG_JSON" \
    "${PAYLOAD_FILES[@]}"

echo "  saved: $RECORD"

# ---------------------------------------------------------------------------
# Generate historical report
# ---------------------------------------------------------------------------

header "Generating historical report"

generate_report

# ---------------------------------------------------------------------------
# Print quick summary
# ---------------------------------------------------------------------------

header "Quick Summary (lexing, largest payload)"

largest_payload=""
largest_size=0
for pf in "${PAYLOAD_FILES[@]}"; do
    sz=$(payload_size "$PAYLOADS_DIR/$pf")
    if [[ "$sz" -gt "$largest_size" ]]; then
        largest_size="$sz"
        largest_payload="$pf"
    fi
done

largest_label=$(payload_label "$largest_payload")
echo "  payload: $largest_payload"

for lexer in dfa dfa-no-alloc peg re2c flex; do
    raw_file="$RESULTS_DIR/${largest_label}_lexing_${lexer}.txt"
    if [[ -f "$raw_file" ]]; then
        stats=$(summarize_times "$raw_file" "$largest_size")
        mean=$(echo "$stats" | python3 -c 'import json,sys; d=json.load(sys.stdin); print(d.get("mean_ms", 0.0))')
        mibs=$(echo "$stats" | python3 -c 'import json,sys; print(json.load(sys.stdin)["mib_s"])')
        printf "  %-20s  %s ms  (%s MiB/s)\n" "$lexer" "$mean" "$mibs"
    fi
done

echo ""
header "Done"
echo "  Results:     $RESULTS_DIR"
echo "  Record:      $RECORD"
echo "  Report:      $BENCH_DIR/historical/report.md"
