#!/bin/sh
set -eu

root=$(CDPATH= cd -- "$(dirname -- "$0")/../.." && pwd)
tmp=$(mktemp -d "${TMPDIR:-/tmp}/ehwaz-generated.XXXXXX")
trap 'rm -rf "$tmp"' EXIT HUP INT TERM

fixtures="language identifier-hygiene ast-schema pratt-expr lalr-prec-expr"

for fixture in $fixtures; do
    rust_out="$tmp/$fixture-rust"
    cargo run --quiet --locked --manifest-path "$root/Cargo.toml" -- \
        "$root/tests/fixtures/$fixture.ehwaz" \
        --target rust \
        --out-dir "$rust_out"
    rustc \
        --edition 2024 \
        --crate-type lib \
        -D warnings \
        -A dead-code \
        -A unused-imports \
        -A unused-mut \
        -A unused-variables \
        "$rust_out/parser.rs" \
        -o "$rust_out/parser.rlib"

    kotlin_out="$tmp/$fixture-kotlin"
    cargo run --quiet --locked --manifest-path "$root/Cargo.toml" -- \
        "$root/tests/fixtures/$fixture.ehwaz" \
        --target kotlin \
        --out-dir "$kotlin_out"
    kotlinc -Werror "$kotlin_out/Parser.kt" -d "$kotlin_out/parser.jar"
done

# The benchmark build generates both JavaScript LL and LALR parsers. Clippy's
# denied warnings apply to those included generated sources as well.
cargo clippy \
    --manifest-path "$root/Cargo.toml" \
    --locked \
    -p ehwaz-bench \
    --bench parser \
    -- -D warnings
