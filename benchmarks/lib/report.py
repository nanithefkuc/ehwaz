#!/usr/bin/env python3
"""
Benchmark report generator for Ehwaz.

Three subcommands:

  summarize <raw-file> <payload-size-bytes>
      Reads a file of per-iteration timings, computes summary statistics, and
      prints a JSON object to stdout.

  aggregate <results-dir> <payloads-dir> <commit> <timestamp> <summary> <out-json> <config-json> <payload>...
      Reads raw timing files, combines them into a per-commit JSON record.

  report <data-dir> <output-md> <current-commit>
      Reads all historical JSON files from <data-dir>, generates a markdown
      report comparing the current commit against previous commits and external
      tools, and writes it to <output-md>.
"""

import json
import os
import sys
from datetime import datetime, timezone
from statistics import mean, median, stdev
from typing import Any


def load_times(path: str) -> list[float]:
    """Load per-iteration timings from a file (one float per line)."""
    with open(path, encoding="utf-8") as f:
        content = f.read().strip()
    if content == "SKIPPED":
        return []
    return [float(line.strip()) for line in content.splitlines() if line.strip()]


def summarize_times(times: list[float], payload_size_bytes: int) -> dict[str, Any]:
    """Compute summary statistics from a list of timing values in milliseconds."""
    if not times:
        return {
            "count": 0,
            "mean_ms": 0.0,
            "median_ms": 0.0,
            "stddev_ms": 0.0,
            "min_ms": 0.0,
            "max_ms": 0.0,
            "mib_s": 0.0,
        }

    m_ms = mean(times)
    payload_mib = payload_size_bytes / (1024 * 1024)
    return {
        "count": len(times),
        "mean_ms": round(m_ms, 6),
        "median_ms": round(median(times), 6),
        "stddev_ms": round(stdev(times) if len(times) > 1 else 0.0, 6),
        "min_ms": round(min(times), 6),
        "max_ms": round(max(times), 6),
        "mib_s": round(payload_mib / (m_ms / 1000.0), 2) if m_ms > 0 else 0.0,
    }


# ---------------------------------------------------------------------------
# subcommand: summarize
# ---------------------------------------------------------------------------


def cmd_summarize(raw_file: str, payload_size_bytes: int) -> None:
    times = load_times(raw_file)
    stats = summarize_times(times, payload_size_bytes)
    print(json.dumps(stats))


# ---------------------------------------------------------------------------
# subcommand: aggregate
# ---------------------------------------------------------------------------


def cmd_aggregate(
    results_dir: str,
    payloads_dir: str,
    commit: str,
    timestamp: str,
    summary: str,
    out_json: str,
    config_json: str,
    payload_files: list[str],
) -> None:
    """Read raw timing files and produce a per-commit JSON record."""
    configuration: dict[str, Any] = {}
    if config_json and os.path.isfile(config_json):
        try:
            with open(config_json, encoding="utf-8") as f:
                configuration = json.load(f)
        except (OSError, json.JSONDecodeError):
            configuration = {}

    record: dict[str, Any] = {
        "commit": commit,
        "timestamp": timestamp,
        "summary": summary,
        "configuration": configuration,
        "payloads": {},
        "external_tools": {},
    }

    for pf in payload_files:
        plabel = pf.rsplit(".", 1)[0]
        payload_path = os.path.join(payloads_dir, pf)
        try:
            size_bytes = os.path.getsize(payload_path)
        except OSError:
            size_bytes = 0

        pdata: dict[str, Any] = {
            "size_bytes": size_bytes,
            "lexing": {},
            "parsing": {},
            "pipeline": {},
        }

        # Internal Ehwaz backends.
        for stage in ["lexing", "parsing", "pipeline"]:
            if stage == "lexing":
                lexers = ["dfa", "dfa-no-alloc", "peg"]
            else:
                lexers = ["dfa", "peg"]

            for lexer in lexers:
                raw_file = os.path.join(results_dir, f"{plabel}_{stage}_{lexer}.txt")
                if not os.path.isfile(raw_file):
                    continue
                times = load_times(raw_file)
                stats = summarize_times(times, size_bytes)
                key = "peg" if lexer == "peg" else f"ehwaz-{lexer}"
                pdata[stage][key] = stats

        # External tools.
        for tool_name in ["re2c", "flex", "antlr", "bison"]:
            for stage in ["lexing", "parsing", "pipeline"]:
                raw_file = os.path.join(
                    results_dir, f"{plabel}_{stage}_{tool_name}.txt"
                )
                if not os.path.isfile(raw_file):
                    continue
                times = load_times(raw_file)
                if not times:
                    continue
                stats = summarize_times(times, size_bytes)
                pdata[stage][tool_name] = stats

        record["payloads"][plabel] = pdata

    # Build external_tools summary for the report header using the largest
    # payload available for each tool (more representative than tiny payloads).
    for tool_name in ["re2c", "flex", "antlr", "bison"]:
        best: dict[str, Any] | None = None
        for pf in payload_files:
            plabel = pf.rsplit(".", 1)[0]
            payload_path = os.path.join(payloads_dir, pf)
            try:
                size_bytes = os.path.getsize(payload_path)
            except OSError:
                size_bytes = 0

            for stage in ["lexing", "parsing", "pipeline"]:
                raw_file = os.path.join(
                    results_dir, f"{plabel}_{stage}_{tool_name}.txt"
                )
                if not os.path.isfile(raw_file):
                    continue
                times = load_times(raw_file)
                if not times:
                    continue

                stats = summarize_times(times, size_bytes)
                candidate = {
                    "version": "?",
                    "stage": stage,
                    "mean_ms": stats["mean_ms"],
                    "median_ms": stats["median_ms"],
                    "mib_s": stats["mib_s"],
                    "payload": plabel,
                    "size_bytes": size_bytes,
                }
                if best is None or candidate["size_bytes"] > best["size_bytes"]:
                    best = candidate

        if best is not None:
            record["external_tools"][tool_name] = best

    os.makedirs(os.path.dirname(out_json), exist_ok=True)
    with open(out_json, "w", encoding="utf-8") as f:
        json.dump(record, f, indent=2)

    print(f"Aggregated record written to {out_json}", file=sys.stderr)


# ---------------------------------------------------------------------------
# subcommand: report
# ---------------------------------------------------------------------------


def load_historical(data_dir: str) -> list[dict[str, Any]]:
    """Load all historical JSON records, sorted by timestamp descending."""
    records = []
    if not os.path.isdir(data_dir):
        return records
    for fname in sorted(os.listdir(data_dir)):
        if not fname.endswith(".json"):
            continue
        path = os.path.join(data_dir, fname)
        try:
            with open(path, encoding="utf-8") as f:
                records.append(json.load(f))
        except (json.JSONDecodeError, OSError):
            continue
    records.sort(key=lambda r: r.get("timestamp", ""), reverse=True)
    return records


def fmt_ms(val: float) -> str:
    return f"{val:.6f}"


def fmt_pct(val: float) -> str:
    return f"{val:+.2f}%"


def fmt_thr(val: float) -> str:
    return f"{val:.2f}"


def get_mean_ms(stats: dict[str, Any]) -> float:
    if "mean_ms" in stats:
        return float(stats.get("mean_ms", 0.0))
    if "mean_s" in stats:
        return float(stats.get("mean_s", 0.0)) * 1000.0
    return 0.0


def get_median_ms(stats: dict[str, Any]) -> float:
    if "median_ms" in stats:
        return float(stats.get("median_ms", 0.0))
    if "median_s" in stats:
        return float(stats.get("median_s", 0.0)) * 1000.0
    return 0.0


def delta_pct(current: float, baseline: float) -> float:
    if baseline == 0:
        return 0.0
    return (current - baseline) / baseline * 100.0


def get_stage_tool_stats(stage_data: dict[str, Any], col_id: str) -> dict[str, Any]:
    """Fetch stage stats with backward-compat aliases for historical records."""
    stats = stage_data.get(col_id, {})
    if stats:
        return stats

    if col_id == "peg":
        return stage_data.get("ehwaz-peg", {})

    return {}


def build_stage_median_table(
    out: Any,
    current: dict[str, Any],
    previous: dict[str, Any] | None,
    stage: str,
    labels: list[tuple[str, str]],  # (column_id, display_name)
) -> None:
    """Write median-time table for one stage across all payloads."""
    payloads = current.get("payloads", {})
    if not payloads:
        return

    out.write(f"#### Median Time (ms)\n\n")

    header = "| Payload | Size |"
    for _, name in labels:
        header += f" {name} Median (ms) |"
    if previous:
        for _, name in labels:
            header += f" {name} Δ |"
    header += "\n"

    sep = "|---:|---:|"
    for _ in labels:
        sep += "---:|"
    if previous:
        for _ in labels:
            sep += "---:|"
    sep += "\n"

    out.write(header)
    out.write(sep)

    for pname in sorted(payloads.keys()):
        pdata = current["payloads"][pname]
        stage_data = pdata.get(stage, {})
        prev_pdata = (previous or {}).get("payloads", {}).get(pname, {})
        prev_stage = prev_pdata.get(stage, {})

        size_bytes = pdata.get("size_bytes", 0)
        size_label = format_size(size_bytes)

        row = f"| {pname} | {size_label} |"
        for col_id, _ in labels:
            s = get_stage_tool_stats(stage_data, col_id)
            row += f" {fmt_ms(get_median_ms(s))} |"
        if previous:
            for col_id, _ in labels:
                cur_med = get_median_ms(get_stage_tool_stats(stage_data, col_id))
                prev_med = get_median_ms(get_stage_tool_stats(prev_stage, col_id))
                d = delta_pct(cur_med, prev_med)
                row += f" {fmt_pct(d)} |"
        row += "\n"
        out.write(row)

    out.write("\n")


def build_stage_throughput_table(
    out: Any,
    current: dict[str, Any],
    previous: dict[str, Any] | None,
    stage: str,
    labels: list[tuple[str, str]],  # (column_id, display_name)
) -> None:
    """Write throughput table for one stage across all payloads."""
    payloads = current.get("payloads", {})
    if not payloads:
        return

    out.write(f"#### Throughput (MiB/s)\n\n")

    header = "| Payload | Size |"
    for _, name in labels:
        header += f" {name} MiB/s |"
    if previous:
        for _, name in labels:
            header += f" {name} Δ |"
    header += "\n"

    sep = "|---:|---:|"
    for _ in labels:
        sep += "---:|"
    if previous:
        for _ in labels:
            sep += "---:|"
    sep += "\n"

    out.write(header)
    out.write(sep)

    for pname in sorted(payloads.keys()):
        pdata = current["payloads"][pname]
        stage_data = pdata.get(stage, {})
        prev_pdata = (previous or {}).get("payloads", {}).get(pname, {})
        prev_stage = prev_pdata.get(stage, {})

        size_bytes = pdata.get("size_bytes", 0)
        size_label = format_size(size_bytes)

        row = f"| {pname} | {size_label} |"
        for col_id, _ in labels:
            s = get_stage_tool_stats(stage_data, col_id)
            row += f" {fmt_thr(s.get('mib_s', 0))} |"
        if previous:
            for col_id, _ in labels:
                cur_thr = float(
                    get_stage_tool_stats(stage_data, col_id).get("mib_s", 0.0)
                )
                prev_thr = float(
                    get_stage_tool_stats(prev_stage, col_id).get("mib_s", 0.0)
                )
                d = delta_pct(cur_thr, prev_thr)
                row += f" {fmt_pct(d)} |"
        row += "\n"
        out.write(row)

    out.write("\n")


def build_stage_section(
    out: Any,
    current: dict[str, Any],
    previous: dict[str, Any] | None,
    stage: str,
    labels: list[tuple[str, str]],
) -> None:
    payloads = current.get("payloads", {})
    if not payloads:
        return

    out.write(f"### {stage.capitalize()}\n\n")
    build_stage_median_table(out, current, previous, stage, labels)
    build_stage_throughput_table(out, current, previous, stage, labels)


def build_external_summary(
    out: Any,
    current: dict[str, Any],
) -> None:
    """Write a summary table comparing Ehwaz against external tools."""
    external = current.get("external_tools", {})
    if not external:
        return

    out.write("## External Tool Comparison\n\n")

    out.write("| Tool | Stage | Median (ms) | MiB/s | vs Ehwaz DFA (same payload) |\n")
    out.write("|---|---:|---:|---:|---:|\n")

    payloads = current.get("payloads", {})

    for tool_name, tool_info in sorted(external.items()):
        stage = tool_info.get("stage", "?")
        payload_name = tool_info.get("payload", "")
        median_ms = get_median_ms(tool_info)
        mib_s = tool_info.get("mib_s", 0)

        ehwaz_ref = payloads.get(payload_name, {}).get(stage, {}).get("ehwaz-dfa", {})
        ehwaz_median_ms = get_median_ms(ehwaz_ref)
        d = delta_pct(median_ms, ehwaz_median_ms) if ehwaz_median_ms > 0 else 0

        out.write(
            f"| {tool_name} | {stage} | {fmt_ms(median_ms)} | {fmt_thr(mib_s)} | {fmt_pct(d)} |\n"
        )

    out.write("\n")


def format_size(num_bytes: int) -> str:
    if num_bytes >= 1024 * 1024:
        return f"{num_bytes / (1024 * 1024):.1f} MiB"
    if num_bytes >= 1024:
        return f"{num_bytes / 1024:.1f} KiB"
    return f"{num_bytes} B"


# Column definitions for each stage.
LEXING_LABELS = [
    ("ehwaz-dfa", "ehwaz-dfa"),
    ("ehwaz-dfa-no-alloc", "ehwaz-noalloc"),
    ("peg", "peg"),
    ("re2c", "re2c"),
    ("flex", "flex"),
]

PARSING_LABELS = [
    ("ehwaz-dfa", "ehwaz-dfa"),
    ("peg", "peg"),
    ("antlr", "antlr"),
    ("bison", "bison"),
]

PIPELINE_LABELS = [
    ("ehwaz-dfa", "ehwaz-dfa"),
    ("peg", "peg"),
    ("antlr", "antlr"),
    ("bison", "bison"),
]

INTERNAL_LEXERS = ["ehwaz-dfa", "ehwaz-dfa-no-alloc", "peg"]


def cmd_report(data_dir: str, output_md: str, current_commit: str) -> None:
    records = load_historical(data_dir)

    if not records:
        print("No historical data found.", file=sys.stderr)
        return

    current = records[0]
    previous = records[1] if len(records) > 1 else None

    with open(output_md, "w", encoding="utf-8") as out:
        out.write("# Ehwaz Performance Benchmark Report\n\n")

        config = current.get("configuration", {})
        out.write("## Configuration\n\n")
        out.write("| Setting | Value |\n")
        out.write("|---|---:|\n")
        out.write(
            f"| taskset used | {'yes' if config.get('taskset_used', False) else 'no'} |\n"
        )
        out.write(f"| cpu core | {config.get('cpu_core', 'unknown')} |\n")
        out.write(f"| iterations | {config.get('iterations', 'unknown')} |\n")
        out.write(f"| warmup iterations | {config.get('warmup', 'unknown')} |\n")
        out.write(
            f"| cooldown between runs | {config.get('cooldown_ms', 'unknown')} ms |\n"
        )
        out.write(
            f"| all payloads enabled | {'yes' if config.get('all_payloads', False) else 'no'} |\n"
        )
        out.write(
            f"| max payload (MiB) | {config.get('max_payload_mb', 'unknown')} |\n\n"
        )

        out.write("## Run Metadata\n\n")
        ts = current.get("timestamp", "unknown")
        commit = current.get("commit", "unknown")[:8]
        _summary = current.get("summary", "")
        out.write(f"**Current commit:** `{commit}` ({ts})\n")
        if _summary:
            out.write(f"\n> {_summary}\n")
        out.write("\n")

        if previous:
            prev_commit = previous.get("commit", "unknown")[:8]
            prev_ts = previous.get("timestamp", "unknown")
            out.write(f"**Compared against:** `{prev_commit}` ({prev_ts})\n\n")

        # Per-stage tables.
        build_stage_section(out, current, previous, "lexing", LEXING_LABELS)
        build_stage_section(out, current, previous, "parsing", PARSING_LABELS)
        build_stage_section(out, current, previous, "pipeline", PIPELINE_LABELS)

        # External tool summary.
        build_external_summary(out, current)

        # Historical trend.
        if len(records) > 2:
            out.write("## Historical Trend\n\n")
            out.write("| Commit | Date |")
            for lexer in INTERNAL_LEXERS:
                out.write(f" {lexer} (MiB/s) |")
            out.write("\n")
            out.write("|---:|---:|")
            for _ in INTERNAL_LEXERS:
                out.write("---:|")
            out.write("\n")

            for rec in records[:20]:
                c = rec.get("commit", "?")[:8]
                t = rec.get("timestamp", "?")[:10]
                row = f"| `{c}` | {t} |"
                payloads = rec.get("payloads", {})
                first_payload = next(iter(payloads.values()), {})
                lex_data = first_payload.get("lexing", {})
                for lexer in INTERNAL_LEXERS:
                    mib_s = get_stage_tool_stats(lex_data, lexer).get("mib_s", 0)
                    row += f" {fmt_thr(mib_s)} |"
                row += "\n"
                out.write(row)

            out.write("\n")

        # Methodology.
        out.write("## Methodology\n\n")
        out.write("- All timings are recorded in **milliseconds (ms)**.\n")
        out.write(
            "- All benchmarks run with CPU pinning (`taskset -c <core>`) where available.\n"
        )
        out.write(
            "- Each configuration runs warmup iterations before measured iterations, with configurable cooldown between measured runs.\n"
        )
        out.write("- **Lexing**: tokenization only (lexer → token stream).\n")
        out.write(
            "- **Parsing**: lex + parse to CST (parser → concrete syntax tree).\n"
        )
        out.write(
            "- **Pipeline**: lex + parse + canonicalize + analyze + lower + codegen.\n\n"
        )
        out.write("### Backends\n\n")
        out.write(
            "- **ehwaz-dfa**: Portable DFA-based lexer, Ehwaz-generated parser.\n"
        )
        out.write(
            "- **ehwaz-noalloc**: Same DFA match loop, counts tokens without `Vec<Token>` allocation.\n"
        )
        out.write("- **peg**: Scannerless Rust PEG parser (`peg` crate).\n")
        out.write("- **re2c**: C-based lexer generator (lexing only).\n")
        out.write("- **flex**: Standalone C lexer generated with flex (lexing only).\n")
        out.write(
            "- **antlr**: Hand-written recursive-descent JSON parser in Java (representative of ANTLR/JVM runtime).\n"
        )
        out.write("- **bison**: Bison LALR(1) parser + flex lexer in C.\n")
        out.write(
            "\n*Report generated by `benchmarks/lib/report.py` at "
            f"{datetime.now(timezone.utc).isoformat()}*\n"
        )

    print(f"Report written to {output_md}", file=sys.stderr)


# ---------------------------------------------------------------------------
# main
# ---------------------------------------------------------------------------


def main() -> None:
    if len(sys.argv) < 2:
        print("usage: report.py <summarize|aggregate|report> ...", file=sys.stderr)
        sys.exit(2)

    subcommand = sys.argv[1]

    if subcommand == "summarize":
        if len(sys.argv) != 4:
            print(
                "usage: report.py summarize <raw-file> <payload-size-bytes>",
                file=sys.stderr,
            )
            sys.exit(2)
        raw_file = sys.argv[2]
        payload_size = int(sys.argv[3])
        cmd_summarize(raw_file, payload_size)

    elif subcommand == "aggregate":
        if len(sys.argv) < 9:
            print(
                "usage: report.py aggregate <results-dir> <payloads-dir> <commit> <timestamp> <summary> <out-json> <config-json> <payload>...",
                file=sys.stderr,
            )
            sys.exit(2)
        results_dir = sys.argv[2]
        payloads_dir = sys.argv[3]
        commit = sys.argv[4]
        timestamp = sys.argv[5]
        summary = sys.argv[6]
        out_json = sys.argv[7]
        config_json = sys.argv[8]
        payload_files = sys.argv[9:]
        cmd_aggregate(
            results_dir,
            payloads_dir,
            commit,
            timestamp,
            summary,
            out_json,
            config_json,
            payload_files,
        )

    elif subcommand == "report":
        if len(sys.argv) != 5:
            print(
                "usage: report.py report <data-dir> <output-md> <current-commit>",
                file=sys.stderr,
            )
            sys.exit(2)
        data_dir = sys.argv[2]
        output_md = sys.argv[3]
        current_commit = sys.argv[4]
        cmd_report(data_dir, output_md, current_commit)

    else:
        print(f"unknown subcommand: {subcommand}", file=sys.stderr)
        sys.exit(2)


if __name__ == "__main__":
    main()
