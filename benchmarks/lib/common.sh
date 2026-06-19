#!/usr/bin/env bash
# Shared utilities sourced by all benchmark scripts.

set -euo pipefail

# Resolve the project root (two levels above benchmarks/lib/).
BENCH_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
PROJECT_DIR="$(cd "$BENCH_DIR/.." && pwd)"

# Defaults – overridable by the caller after sourcing.
DEFAULT_ITERATIONS=30
DEFAULT_WARMUP=5
DEFAULT_CPU_CORE=0
DEFAULT_COOLDOWN_MS=500

# Paths.
PAYLOADS_DIR="$PROJECT_DIR/tests/payloads"
HISTORICAL_DATA="$BENCH_DIR/historical/data"
HARNESS_DIR="$BENCH_DIR/harness"
GENERATED_PARSERS_DIR="$BENCH_DIR/generated-parsers"
EXTERNAL_TOOLS_DIR="$BENCH_DIR/external-tools"

# ---------------------------------------------------------------------------
# Helpers
# ---------------------------------------------------------------------------

header() {
    local msg="$1"
    printf '\n\033[1;36m━━━ %s ━━━\033[0m\n' "$msg"
}

step() {
    printf '  \033[1;33m→\033[0m %s\n' "$1"
}

warn() {
    printf '  \033[1;33m⚠\033[0m  %s\n' "$1"
}

die() {
    printf '\033[1;31merror:\033[0m %s\n' "$1" >&2
    exit 1
}

need_cmd() {
    if ! command -v "$1" >/dev/null 2>&1; then
        die "required command not found: $1"
    fi
}

# Check if a command is available; returns 0 if yes, 1 if no.
has_cmd() {
    command -v "$1" >/dev/null 2>&1
}

run_cmd() {
    if command -v taskset >/dev/null 2>&1; then
        taskset -c "${CPU_CORE:-$DEFAULT_CPU_CORE}" "$@"
    else
        "$@"
    fi
}

resolve_path() {
    python3 -c 'import os,sys; print(os.path.abspath(sys.argv[1]))' "$1"
}

# ---------------------------------------------------------------------------
# Payload discovery
# ---------------------------------------------------------------------------

list_payloads() {
    (
        cd "$PAYLOADS_DIR" && \
        find . -maxdepth 1 -type f \
            \( -name '*.json' -o -name '*.ehwaz' -o -name '*.txt' \) \
            | sed 's|^\./||' | sort
    )
}

payload_label() {
    local filename="$1"
    basename "$filename" | sed 's/\.[^.]*$//'
}

payload_size() {
    stat -c%s "$1"
}

# ---------------------------------------------------------------------------
# Grammar → payload mapping
# ---------------------------------------------------------------------------

grammar_for_payload() {
    local payload="$1"

    case "$payload" in
        json-*.json)
            echo "$PROJECT_DIR/tests/fixtures/json.ehwaz"
            ;;
        arith-*.json|arith-*.txt)
            echo "$PROJECT_DIR/tests/fixtures/arith.ehwaz"
            ;;
        *)
            echo "$PROJECT_DIR/tests/fixtures/json.ehwaz"
            ;;
    esac
}

# ---------------------------------------------------------------------------
# Generated parser management (Ehwaz DFA only)
# ---------------------------------------------------------------------------

generate_parser() {
    local grammar="$1"
    local out_subdir="$2"
    local out_dir="$GENERATED_PARSERS_DIR/$out_subdir"

    mkdir -p "$out_dir"

    (cd "$PROJECT_DIR" && cargo run --quiet -- "$grammar" --out-dir "$out_dir" >/dev/null)
    echo "$out_dir/parser.rs"
}

# ---------------------------------------------------------------------------
# Build the Rust benchmark harness
# ---------------------------------------------------------------------------

build_harness() {
    local grammar_label="$1"
    local dfa_parser_path="$2"
    local harness_src="$BENCH_DIR/lib/harness.rs"
    local build_dir="$HARNESS_DIR/$grammar_label"

    rm -rf "$build_dir"
    mkdir -p "$build_dir/src"

    cat > "$build_dir/Cargo.toml" <<CARGOEOF
[package]
name = "ehwaz-bench-harness-${grammar_label}"
version = "0.1.0"
edition = "2024"

[dependencies]
peg = "0.8"
CARGOEOF

    sed "s|__DFA_PARSER_PATH__|$dfa_parser_path|g" \
        "$harness_src" > "$build_dir/src/main.rs"

    step "Building harness for $grammar_label (release)..." >&2
    (cd "$build_dir" && cargo build --release --quiet)
    echo "$build_dir/target/release/ehwaz-bench-harness-${grammar_label}"
}

# ---------------------------------------------------------------------------
# Run a single benchmark suite (Rust harness)
# ---------------------------------------------------------------------------

run_bench() {
    local harness_bin="$1"
    local mode="$2"
    local lexer="$3"
    local payload="$4"
    local iterations="$5"
    local warmup="$6"
    local cooldown_ms="$7"
    local out_file="$8"

    run_cmd "$harness_bin" \
        --mode "$mode" \
        --lexer "$lexer" \
        --payload "$payload" \
        --iterations "$iterations" \
        --warmup "$warmup" \
        --cooldown-ms "$cooldown_ms" \
        > "$out_file"
}

# ---------------------------------------------------------------------------
# Run a benchmark for an external tool (arbitrary binary).
# ---------------------------------------------------------------------------

run_external_bench() {
    local bin="$1"
    local payload="$2"
    local iterations="$3"
    local warmup="$4"
    local cooldown_ms="$5"
    local out_file="$6"
    shift 6
    local extra_args=("$@")

    run_cmd "$bin" "${extra_args[@]}" \
        --payload "$payload" \
        --iterations "$iterations" \
        --warmup "$warmup" \
        --cooldown-ms "$cooldown_ms" \
        > "$out_file"
}

# ---------------------------------------------------------------------------
# re2c lexer harness
# ---------------------------------------------------------------------------

# Build a re2c-based JSON lexer.  Returns the path to the binary, or empty
# string if re2c/cc are not available.
build_re2c_lexer() {
    if ! has_cmd re2c || ! has_cmd cc; then
        warn "re2c or cc not found; skipping re2c benchmark"
        echo ""
        return
    fi

    local build_dir="$EXTERNAL_TOOLS_DIR/re2c"
    rm -rf "$build_dir"
    mkdir -p "$build_dir"

    # Write re2c source via Python for clean escaping.
    python3 - "$build_dir/json_lexer.re" <<'PYEOF'
import sys

re_src = r'''#define _POSIX_C_SOURCE 200809L
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <time.h>

static const char *cursor = NULL;
static const char *marker = NULL;
static const char *limit = NULL;
static const char *ctxmarker = NULL;

#define YYCTYPE       unsigned char
#define YYCURSOR      cursor
#define YYLIMIT       limit
#define YYMARKER      marker
#define YYCTXMARKER   ctxmarker

size_t lex_count = 0;

static int lex(const char *buf, size_t len) {
    cursor = (const char *)buf;
    limit = buf + len;
    marker = buf;
    ctxmarker = buf;

loop:
    /*!re2c
        re2c:define:YYFILL = "return 1;";
        re2c:yyfill:enable = 0;

        [ \t\r\n]+ {
            goto loop;
        }

        "{"  { lex_count++; goto loop; }
        "}"  { lex_count++; goto loop; }
        "["  { lex_count++; goto loop; }
        "]"  { lex_count++; goto loop; }
        ","  { lex_count++; goto loop; }
        ":"  { lex_count++; goto loop; }

        "true"  { lex_count++; goto loop; }
        "false" { lex_count++; goto loop; }
        "null"  { lex_count++; goto loop; }

        "\"" ([^"\\] | "\\" .)* "\""  { lex_count++; goto loop; }

        "-"? ("0" | [1-9][0-9]*) ("."[0-9]+)? ([eE][+-]?[0-9]+)?  { lex_count++; goto loop; }

        *  { return 1; }
        $  { return 0; }
    */
}

static double now_ms(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (double)ts.tv_sec * 1000.0 + (double)ts.tv_nsec / 1000000.0;
}

static void sleep_ms(long ms) {
    if (ms <= 0) return;
    struct timespec req;
    req.tv_sec = ms / 1000;
    req.tv_nsec = (ms % 1000) * 1000000L;
    nanosleep(&req, NULL);
}

int main(int argc, char **argv) {
    const char *payload = NULL;
    int iterations = 0;
    int warmup = 0;
    long cooldown_ms = 0;

    for (int i = 1; i < argc; i++) {
        if (strcmp(argv[i], "--payload") == 0 && i + 1 < argc) {
            payload = argv[++i];
        } else if (strcmp(argv[i], "--iterations") == 0 && i + 1 < argc) {
            iterations = atoi(argv[++i]);
        } else if (strcmp(argv[i], "--warmup") == 0 && i + 1 < argc) {
            warmup = atoi(argv[++i]);
        } else if (strcmp(argv[i], "--cooldown-ms") == 0 && i + 1 < argc) {
            cooldown_ms = atol(argv[++i]);
        }
    }

    if (!payload) {
        fprintf(stderr, "usage: %s --payload <path> --iterations <n> --warmup <n> --cooldown-ms <n>\n", argv[0]);
        return 2;
    }

    FILE *f = fopen(payload, "rb");
    if (!f) { perror("fopen"); return 2; }
    fseek(f, 0, SEEK_END);
    long size = ftell(f);
    fseek(f, 0, SEEK_SET);
    char *buf = (char *)malloc((size_t)size + 1);
    if (!buf) { perror("malloc"); fclose(f); return 2; }
    size_t nread = fread(buf, 1, (size_t)size, f);
    fclose(f);
    buf[nread] = '\0';

    for (int i = 0; i < warmup; i++) {
        lex_count = 0;
        if (lex(buf, nread) != 0) { free(buf); return 1; }
    }

    for (int i = 0; i < iterations; i++) {
        lex_count = 0;
        double start = now_ms();
        int r = lex(buf, nread);
        double elapsed = now_ms() - start;
        if (r != 0) { free(buf); return r; }
        printf("%.6f\n", elapsed);
        if (cooldown_ms > 0 && i + 1 < iterations) sleep_ms(cooldown_ms);
    }

    free(buf);
    volatile size_t count = lex_count;
    (void)count;
    return 0;
}
'''

with open(sys.argv[1], 'w', encoding='utf-8') as f:
    f.write(re_src)
PYEOF

    step "Building re2c lexer..." >&2
    (cd "$build_dir" && re2c -o json_lexer.c json_lexer.re)
    cc -std=c11 -O3 -o "$build_dir/re2c_json_lexer" "$build_dir/json_lexer.c"
    echo "$build_dir/re2c_json_lexer"
}

# ---------------------------------------------------------------------------
# flex lexer harness
# ---------------------------------------------------------------------------

# Build a flex-based JSON lexer. Returns the path to the binary, or empty
# string if flex/cc are not available.
build_flex_lexer() {
    if ! has_cmd flex || ! has_cmd cc; then
        warn "flex/cc not found; skipping flex lexer benchmark"
        echo ""
        return
    fi

    local build_dir="$EXTERNAL_TOOLS_DIR/flex"
    rm -rf "$build_dir"
    mkdir -p "$build_dir"

    cat > "$build_dir/json_lexer.l" <<'FLEXEOF'
%option noyywrap
%{
#include <stdio.h>
#include <stdint.h>

uint64_t lex_count = 0;
%}

%%
[ \t\r\n]+      { /* skip whitespace */ }
"{"             { lex_count++; return '{'; }
"}"             { lex_count++; return '}'; }
"["             { lex_count++; return '['; }
"]"             { lex_count++; return ']'; }
","             { lex_count++; return ','; }
":"             { lex_count++; return ':'; }
"true"          { lex_count++; return 256; }
"false"         { lex_count++; return 257; }
"null"          { lex_count++; return 258; }
\"([^"\\]|\\.)*\" { lex_count++; return 259; }
-?(0|[1-9][0-9]*)(\.[0-9]+)?([eE][+-]?[0-9]+)? { lex_count++; return 260; }
.               { return 1; }
%%
FLEXEOF

    cat > "$build_dir/main.c" <<'CEOF'
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <time.h>

typedef void *YY_BUFFER_STATE;

extern int yylex(void);
extern uint64_t lex_count;
extern YY_BUFFER_STATE yy_scan_bytes(const char *bytes, int len);
extern void yy_delete_buffer(YY_BUFFER_STATE buffer);
extern int yylex_destroy(void);

static double now_ms(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (double)ts.tv_sec * 1000.0 + (double)ts.tv_nsec / 1000000.0;
}

static void sleep_ms(long ms) {
    if (ms <= 0) return;
    struct timespec req;
    req.tv_sec = ms / 1000;
    req.tv_nsec = (ms % 1000) * 1000000L;
    nanosleep(&req, NULL);
}

static int run_once(const char *buf, size_t len) {
    YY_BUFFER_STATE state = yy_scan_bytes(buf, (int)len);
    if (!state) return 1;
    while (yylex() != 0) {
        /* keep scanning */
    }
    yy_delete_buffer(state);
    yylex_destroy();
    return 0;
}

int main(int argc, char **argv) {
    const char *payload = NULL;
    int iterations = 0;
    int warmup = 0;
    long cooldown_ms = 0;

    for (int i = 1; i < argc; i++) {
        if (strcmp(argv[i], "--payload") == 0 && i + 1 < argc) {
            payload = argv[++i];
        } else if (strcmp(argv[i], "--iterations") == 0 && i + 1 < argc) {
            iterations = atoi(argv[++i]);
        } else if (strcmp(argv[i], "--warmup") == 0 && i + 1 < argc) {
            warmup = atoi(argv[++i]);
        } else if (strcmp(argv[i], "--cooldown-ms") == 0 && i + 1 < argc) {
            cooldown_ms = atol(argv[++i]);
        }
    }

    if (!payload) {
        fprintf(stderr, "usage: %s --payload <path> --iterations <n> --warmup <n> --cooldown-ms <n>\n", argv[0]);
        return 2;
    }

    FILE *f = fopen(payload, "rb");
    if (!f) {
        perror("fopen");
        return 2;
    }
    fseek(f, 0, SEEK_END);
    long size = ftell(f);
    fseek(f, 0, SEEK_SET);
    char *buf = (char *)malloc((size_t)size + 1);
    if (!buf) {
        perror("malloc");
        fclose(f);
        return 2;
    }
    size_t nread = fread(buf, 1, (size_t)size, f);
    fclose(f);
    buf[nread] = '\0';

    for (int i = 0; i < warmup; i++) {
        lex_count = 0;
        if (run_once(buf, nread) != 0) {
            free(buf);
            return 1;
        }
    }

    for (int i = 0; i < iterations; i++) {
        lex_count = 0;
        double start = now_ms();
        int r = run_once(buf, nread);
        double elapsed = now_ms() - start;
        if (r != 0) {
            free(buf);
            return r;
        }
        printf("%.6f\n", elapsed);
        if (cooldown_ms > 0 && i + 1 < iterations) sleep_ms(cooldown_ms);
    }

    volatile uint64_t count = lex_count;
    (void)count;
    free(buf);
    return 0;
}
CEOF

    step "Building flex JSON lexer..." >&2
    (cd "$build_dir" && \
        flex -o json_lexer.yy.c json_lexer.l && \
        cc -std=c11 -O3 -D_POSIX_C_SOURCE=200809L -o flex_json_lexer main.c json_lexer.yy.c)
    echo "$build_dir/flex_json_lexer"
}

# ---------------------------------------------------------------------------
# ANTLR parser harness
# ---------------------------------------------------------------------------

# Build an ANTLR-based JSON parser (Java).  Returns the path to a wrapper
# script, or empty string if java/javac/antlr are not available.
build_antlr_parser() {
    if ! has_cmd java || ! has_cmd javac; then
        warn "java/javac not found; skipping ANTLR benchmark"
        echo ""
        return
    fi

    local build_dir="$EXTERNAL_TOOLS_DIR/antlr"
    rm -rf "$build_dir"
    mkdir -p "$build_dir"

    # Write a hand-written recursive-descent JSON parser in Java.
    # This avoids the ANTLR toolchain dependency while still comparing
    # against a JVM-based parser (representative of ANTLR's runtime).
    python3 - "$build_dir/JsonParser.java" <<'PYEOF'
import sys

java_src = r'''import java.io.IOException;
import java.nio.file.Files;
import java.nio.file.Paths;

public class JsonParser {
    private final String s;
    private int i;

    public JsonParser(String s) { this.s = s; this.i = 0; }

    private char ch() { return i < s.length() ? s.charAt(i) : '\0'; }
    private void adv() { i++; }

    private void ws() {
        while (i < s.length()) {
            char c = s.charAt(i);
            if (c == ' ' || c == '\t' || c == '\r' || c == '\n') i++;
            else break;
        }
    }

    private int parseVal() {
        ws();
        char c = ch();
        if (c == '{') return parseObj();
        if (c == '[') return parseArr();
        if (c == '"') return parseStr();
        if (c == 't') { adv(); adv(); adv(); adv(); return 1; }
        if (c == 'f') { adv(); adv(); adv(); adv(); adv(); return 1; }
        if (c == 'n') { adv(); adv(); adv(); adv(); return 1; }
        return parseNum();
    }

    private boolean skipComma() { if (ch() == ',') { adv(); return true; } return false; }

    private int parseObj() {
        adv(); ws();
        int n = 1;
        if (ch() != '}') {
            parseStr(); ws(); adv(); ws(); n += parseVal(); ws();
            while (skipComma()) {
                ws(); parseStr(); ws(); adv(); ws(); n += parseVal(); ws();
            }
        }
        adv(); return n;
    }

    private int parseArr() {
        adv(); ws();
        int n = 1;
        if (ch() != ']') {
            n += parseVal(); ws();
            while (skipComma()) {
                ws(); n += parseVal(); ws();
            }
        }
        adv(); return n;
    }

    private int parseStr() {
        adv();
        while (i < s.length()) {
            char c = s.charAt(i);
            if (c == '"') { adv(); return 1; }
            if (c == '\\') adv();
            adv();
        }
        throw new RuntimeException("Unterminated string");
    }

    private int parseNum() {
        if (ch() == '-') adv();
        if (ch() == '0') adv();
        else while (i < s.length() && ch() >= '0' && ch() <= '9') adv();
        if (ch() == '.') { adv(); while (i < s.length() && ch() >= '0' && ch() <= '9') adv(); }
        if (ch() == 'e' || ch() == 'E') {
            adv();
            if (ch() == '+' || ch() == '-') adv();
            while (i < s.length() && ch() >= '0' && ch() <= '9') adv();
        }
        return 1;
    }

    public int parse() {
        int r = parseVal();
        ws();
        if (i != s.length()) throw new RuntimeException("trailing at " + i);
        return r;
    }

    public static void main(String[] args) throws IOException, InterruptedException {
        String payload = null;
        int iterations = 0;
        int warmup = 0;
        long cooldownMs = 0;

        for (int i = 0; i < args.length; i++) {
            if ("--payload".equals(args[i]) && i + 1 < args.length) {
                payload = args[++i];
            } else if ("--iterations".equals(args[i]) && i + 1 < args.length) {
                iterations = Integer.parseInt(args[++i]);
            } else if ("--warmup".equals(args[i]) && i + 1 < args.length) {
                warmup = Integer.parseInt(args[++i]);
            } else if ("--cooldown-ms".equals(args[i]) && i + 1 < args.length) {
                cooldownMs = Long.parseLong(args[++i]);
            }
        }

        if (payload == null) {
            System.err.println("usage: JsonParser --payload <path> --iterations <n> --warmup <n> --cooldown-ms <n>");
            System.exit(2);
        }

        String content = new String(Files.readAllBytes(Paths.get(payload)));

        for (int i = 0; i < warmup; i++) {
            JsonParser p = new JsonParser(content);
            int c = p.parse();
            if (c < 0) System.exit(1);
        }

        for (int i = 0; i < iterations; i++) {
            long start = System.nanoTime();
            JsonParser p = new JsonParser(content);
            int c = p.parse();
            long end = System.nanoTime();
            if (c < 0) System.exit(1);
            double elapsedMs = (end - start) / 1_000_000.0;
            System.out.printf("%.6f%n", elapsedMs);
            if (cooldownMs > 0 && i + 1 < iterations) {
                Thread.sleep(cooldownMs);
            }
        }
    }
}
'''

with open(sys.argv[1], 'w', encoding='utf-8') as f:
    f.write(java_src)
PYEOF

    step "Building ANTLR-style JSON parser (Java)..." >&2
    (cd "$build_dir" && javac JsonParser.java)

    # Create a wrapper script that runs the Java parser.
    local wrapper="$build_dir/run_antlr.sh"
    cat > "$wrapper" <<WRAPEOF
#!/usr/bin/env bash
exec java -cp "$build_dir" JsonParser "\$@"
WRAPEOF
    chmod +x "$wrapper"
    echo "$wrapper"
}

# ---------------------------------------------------------------------------
# bison/flex parser harness
# ---------------------------------------------------------------------------

# Build a bison+flex-based JSON parser (C).  Returns the path to the binary,
# or empty string if bison/flex/cc are not available.
build_bison_parser() {
    if ! has_cmd bison || ! has_cmd flex || ! has_cmd cc; then
        warn "bison/flex/cc not found; skipping bison benchmark"
        echo ""
        return
    fi

    local build_dir="$EXTERNAL_TOOLS_DIR/bison"
    rm -rf "$build_dir"
    mkdir -p "$build_dir"

    # Flex lexer.
    cat > "$build_dir/json_lexer.l" <<'FLEXEOF'
%{
#include "json_parser.tab.h"
#include <string.h>

int yywrap(void) { return 1; }
%}

%%
[ \t\r\n]+      { /* skip whitespace */ }
"{"             { return '{'; }
"}"             { return '}'; }
"["             { return '['; }
"]"             { return ']'; }
","             { return ','; }
":"             { return ':'; }
"true"          { return TOK_TRUE; }
"false"         { return TOK_FALSE; }
"null"          { return TOK_NULL; }
\"([^"\\]|\\.)*\" { return TOK_STRING; }
-?(0|[1-9][0-9]*)(\.[0-9]+)?([eE][+-]?[0-9]+)? { return TOK_NUMBER; }
.               { return yytext[0]; }
%%
FLEXEOF

    # Bison grammar.
    cat > "$build_dir/json_parser.y" <<'BISONEOF'
%{
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

typedef void *YY_BUFFER_STATE;

int yylex(void);
int yylex_destroy(void);
YY_BUFFER_STATE yy_scan_bytes(const char *bytes, int len);
void yy_delete_buffer(YY_BUFFER_STATE buffer);
void yyerror(const char *s) { fprintf(stderr, "parse error: %s\n", s); }

int parse_count = 0;

static double now_ms(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (double)ts.tv_sec * 1000.0 + (double)ts.tv_nsec / 1000000.0;
}

static void sleep_ms(long ms) {
    if (ms <= 0) return;
    struct timespec req;
    req.tv_sec = ms / 1000;
    req.tv_nsec = (ms % 1000) * 1000000L;
    nanosleep(&req, NULL);
}
%}

%token TOK_STRING TOK_NUMBER TOK_TRUE TOK_FALSE TOK_NULL

%%

json: value { parse_count = $1; }

value:
    object   { $$ = $1; }
  | array    { $$ = $1; }
  | TOK_STRING  { $$ = 1; }
  | TOK_NUMBER  { $$ = 1; }
  | TOK_TRUE    { $$ = 1; }
  | TOK_FALSE   { $$ = 1; }
  | TOK_NULL    { $$ = 1; }
  ;

object:
    '{' '}'              { $$ = 1; }
  | '{' members '}'      { $$ = 1 + $2; }
  ;

members:
    pair                 { $$ = $1; }
  | members ',' pair     { $$ = $1 + $3; }
  ;

pair:
    TOK_STRING ':' value { $$ = 1 + $3; }
  ;

array:
    '[' ']'              { $$ = 1; }
  | '[' elements ']'     { $$ = 1 + $2; }
  ;

elements:
    value                { $$ = $1; }
  | elements ',' value   { $$ = $1 + $3; }
  ;

%%

int main(int argc, char **argv) {
    const char *payload = NULL;
    int iterations = 0;
    int warmup = 0;
    long cooldown_ms = 0;

    for (int i = 1; i < argc; i++) {
        if (strcmp(argv[i], "--payload") == 0 && i + 1 < argc) {
            payload = argv[++i];
        } else if (strcmp(argv[i], "--iterations") == 0 && i + 1 < argc) {
            iterations = atoi(argv[++i]);
        } else if (strcmp(argv[i], "--warmup") == 0 && i + 1 < argc) {
            warmup = atoi(argv[++i]);
        } else if (strcmp(argv[i], "--cooldown-ms") == 0 && i + 1 < argc) {
            cooldown_ms = atol(argv[++i]);
        }
    }

    if (!payload) {
        fprintf(stderr, "usage: %s --payload <path> --iterations <n> --warmup <n> --cooldown-ms <n>\n", argv[0]);
        return 2;
    }

    FILE *f = fopen(payload, "rb");
    if (!f) { perror("fopen"); return 2; }
    fseek(f, 0, SEEK_END);
    long size = ftell(f);
    fseek(f, 0, SEEK_SET);
    char *buf = (char *)malloc((size_t)size + 1);
    if (!buf) { perror("malloc"); fclose(f); return 2; }
    size_t nread = fread(buf, 1, (size_t)size, f);
    fclose(f);
    buf[nread] = '\0';

    for (int i = 0; i < warmup; i++) {
        parse_count = 0;
        YY_BUFFER_STATE state = yy_scan_bytes(buf, (int)nread);
        if (!state) { free(buf); return 1; }
        int r = yyparse();
        yy_delete_buffer(state);
        yylex_destroy();
        if (r != 0) { free(buf); return r; }
    }

    for (int i = 0; i < iterations; i++) {
        parse_count = 0;
        YY_BUFFER_STATE state = yy_scan_bytes(buf, (int)nread);
        if (!state) { free(buf); return 1; }
        double start = now_ms();
        int r = yyparse();
        double elapsed = now_ms() - start;
        yy_delete_buffer(state);
        yylex_destroy();
        if (r != 0) { free(buf); return r; }
        printf("%.6f\n", elapsed);
        if (cooldown_ms > 0 && i + 1 < iterations) sleep_ms(cooldown_ms);
    }

    volatile int count = parse_count;
    (void)count;
    free(buf);
    return 0;
}
BISONEOF

    step "Building bison+flex JSON parser..." >&2
    (cd "$build_dir" && \
        bison -d -o json_parser.tab.c json_parser.y && \
        flex -o json_lexer.yy.c json_lexer.l && \
        cc -std=c11 -D_POSIX_C_SOURCE=200809L -O3 -o bison_json_parser json_parser.tab.c json_lexer.yy.c -lfl 2>/dev/null || \
        cc -std=c11 -D_POSIX_C_SOURCE=200809L -O3 -o bison_json_parser json_parser.tab.c json_lexer.yy.c)
    echo "$build_dir/bison_json_parser"
}

# ---------------------------------------------------------------------------
# Statistics helpers (Python)
# ---------------------------------------------------------------------------

summarize_times() {
    python3 "$BENCH_DIR/lib/report.py" summarize "$1" "$2"
}

generate_report() {
    python3 "$BENCH_DIR/lib/report.py" report \
        "$HISTORICAL_DATA" \
        "$BENCH_DIR/historical/report.md" \
        "$(git -C "$PROJECT_DIR" rev-parse HEAD 2>/dev/null || echo "unknown")"
}
