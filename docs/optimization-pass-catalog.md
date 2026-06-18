---
title: Ehwaz Canonical IR — Optimization Pass Catalog
version: 0.1
revision: r2
date: 2026-06-18
---

# Ehwaz Canonical IR — Optimization Pass Catalog

This document catalogs every optimization that applies at or above the
canonical IR layer: transformations that are expressed in terms of the
`Expr`, `Decision`, `IrDocument`, or `ParserOp` data structures and are
therefore backend-neutral — any target language benefits from them.

Each entry specifies:

- **Handler** — the pipeline component responsible for the pass.
- **Description** — formal statement of the rewrite.
- **Heuristic** — the detection rule that determines when the rewrite fires.

Passes are listed in **global execution order** — the order in which they
fire across the whole `canonicalize → analyze → lower` pipeline. The
`C` / `A` / `L` identifiers are retained from r1 for cross-reference, so
the numeric labels are intentionally **non-monotonic** where the corrected
execution order differs from the original numbering (for example, the
canonicalizer runs C4, C1, C3, C2 in that order).

---

## 0. Prerequisites

These are shared requirements that several passes depend on. They must be
in place before the passes that reference them can be implemented
correctly.

- [x] ### Structural equality for `Expr`

Several passes need to decide whether two `Expr` subtrees are *the same
expression* (C4's spirit, and critically A2's common-prefix detection and
L4's body-pattern matching). The canonical `Expr` type
(`canonical/ir.rs`) derives only
`Debug, Clone, Serialize, Deserialize, Default` — it has **no
`PartialEq`** — and even if it did, the derived comparison would be wrong
for this purpose:

- Every `Expr` node is assigned a **unique `id`** by
  `Context::next_expr_id`. Two structurally identical subtrees (e.g., the
  shared prefix `"a"` in `A = "a" b | "a" c`) always have different `id`
  values.

Therefore a dedicated **structural-equality helper** is required, with the
following contract:

- **Ignore** the `id` field entirely.
- **Compare** `kind`, `ref_id`, `ordered`, `min`, `max`, the
  `annotation` (name + args), and recursively compare `items`, `arms`,
  and `body` in order.

This helper is a hard prerequisite for **A2** and **L4**, and is the
correct basis for any future deduplication pass. Implement and unit-test
it before those passes. C1/C2/C3 do **not** need it (they branch on
`kind` alone), and C4 keys on literal text rather than `Expr` identity.

- [x] ### Fingerprint and dependency freeze point

`build_dependencies` and `compute_fingerprints` run once, at the end of
`Canonicalizer::canonicalize`, over the final tree. Today the analyzer
only *reads* `syntax.rules`, so fingerprints and dependencies stay
consistent purely because nothing mutates the tree afterward.

Any pass that **rewrites an `Expr` tree, removes a rule, or changes call
sites** (C1–C3, A1, A2, A4, A5) invalidates `rule.fingerprint`,
`doc.fingerprints`, and `doc.dependencies`. The chosen strategy is:

- A single shared `finalize(&mut IrDocument)` step performs a **full**
  recompute of dependencies and fingerprints (not an incremental,
  "affected-rules-only" recompute — that invalidation closure is a silent
  correctness trap and buys no measurable speedup here).
- Structural rewrites run **before** their tier's `finalize`/analysis so
  that fingerprints always reflect the post-optimization tree.

Annotation-only passes (A3) and lowerer-local passes that do not touch the
canonical tree do not require a tree-fingerprint recompute.

---

## 1. Canonicalizer Passes

These passes run inside `Canonicalizer::canonicalize`. C4 fires earliest
(during literal collection, before `process_rules`); the tree-shape passes
C1/C3/C2 run after `process_rules` and before `build_dependencies` /
`compute_fingerprints`.

- [ ] ### Pass C4 — Identical Literal Deduplication

**Handler:** `canonical::canonicalizer` (already implemented in
`collect_anonymous_literals`; runs *before* `process_rules`).

**Description:**

When string literals like `"if"`, `"{"`, or `"+"` appear in multiple rule
bodies, promote each distinct literal value to exactly one anonymous
`TerminalDef`. All `Expr` nodes of `kind = "terminal"` that reference the
same literal value share the same `ref_id`.

**Heuristic:**

The existing implementation collects all string literals from rule bodies
into a `BTreeSet<String>` keyed by the literal text, then emits one
`TerminalDef` per distinct value. Verification: ensure
`collect_anonymous_literals` is called before `process_rules` (it already
is, at line 93 of `canonicalizer.rs`).

*Execution-order note:* This is the **earliest** optimization in the
pipeline — it executes during literal collection, before the normalized
`Expr` tree exists. It is listed first here to reflect true execution
order even though it is a verification item rather than new work.

*Motivation:* Without dedup, `"}"` appearing in an `object` rule and a
`block` rule would produce two distinct terminals with identical match
behavior, duplicating lexer entries and DFA states.

---

- [ ] ### Pass C1 — Empty Node Elimination

**Handler:** `canonical::canonicalizer` (post-processing pass after
`process_rules`).

**Description:**

- For every `Expr` with `kind = "sequence"` whose `items` list contains any
  `kind = "empty"` entry, strip those entries from `items`.
- If after stripping `items` is empty, replace the sequence with
  `Expr::empty(new_id)`.
- If after stripping `items` contains exactly one element, replace the
  sequence with that element.

**Heuristic:**

Traverse every `RuleDef.expr` and every descendant `Expr`. For each node
where `kind == "sequence"`:

1. `has_empty = items.iter().any(|e| e.kind == "empty")`
2. If `has_empty`, build `pruned = items.filter(|e| e.kind != "empty")`.
3. If `pruned == []` → replace with `Expr::empty(new_id)`.
4. Else if `pruned.len() == 1` → replace with `pruned[0]`.
5. Else → replace `items` with `pruned`.

*Motivation:* The canonicalizer emits empty expressions for epsilon
transitions during normalization. Sequences like `seq("+", empty, term)`
produce no-ops in the lowered IR — stripping them early saves work in
every subsequent pass.

*Verification before implementing:* confirm that `normalize_expr` actually
produces `empty` nodes inside sequences for the surface grammars in use;
if it does not, C1 is dead code.

---

- [ ] ### Pass C3 — Nested Sequence Flattening

**Handler:** `canonical::canonicalizer` (post-processing pass after
`process_rules`).

**Description:**

For every `Expr` with `kind = "sequence"` where any item is also a
sequence, merge the inner sequence's items into the outer sequence.

**Heuristic:**

Traverse every `RuleDef.expr` and every descendant `Expr`. For each node
where `kind == "sequence"`:

1. `has_nested = items.iter().any(|e| e.kind == "sequence")`
2. If `has_nested`, build `flattened` by iterating over `items`:
   - If `item.kind == "sequence"` → extend `flattened` with
     `item.items`.
   - Else → push `item` onto `flattened`.
3. Replace `items` with `flattened`.

*Motivation:* Grouping parentheses `(A B) C` produce nested sequences
`seq(seq(A, B), C)`. Flattening to `seq(A, B, C)` reduces tree depth,
simplifies the subsequent analysis passes, and lets the lowerer emit a
single flat sequence of ops.

---

- [ ] ### Pass C2 — Singleton Alternative Unwrap

**Handler:** `canonical::canonicalizer` (post-processing pass after
`process_rules`).

**Description:**

For every `Expr` with `kind = "alternative"` and exactly one arm, replace
the alternative node with that single arm.

**Heuristic:**

Traverse every `RuleDef.expr` and every descendant `Expr`. For each node
where `kind == "alternative"` and `arms.len() == 1`:

- Replace the node with `arms[0]`.

*Execution-order note:* C2 runs **after** C3 because flattening can expose
new singleton alternatives — e.g., `alt(seq(seq(A)))` flattens (C3) to a
shape whose alternative ends up with a single arm, which C2 then unwraps.

*Motivation:* The canonicalizer wraps the arms of EBNF `|` in an
alternative even when the surface expression is a single path (e.g., a
rule body with no `|` that goes through a choice-point normalization).
An unnecessary `choice` ParserOp inflates the generated parser with
degenerate if/else branches.

---

> **Fixpoint requirement (C1 → C3 → C2):** These three passes interact:
> C1 can collapse a sequence to a single element, C3 can flatten nested
> sequences exposing new singletons, and C2 unwraps single-arm
> alternatives. A single linear pass in the order C1 → C3 → C2 does not
> always reach a stable tree. Run the trio to a **fixpoint** (iterate
> until no node changes; this typically converges in one or two
> iterations) before invoking `finalize` (`build_dependencies` +
> `compute_fingerprints`).

---

## 2. Analyzer Passes

These passes run within `Analyzer::analyze`. The tree-rewriting passes
(A1, A2, A4, A5) mutate `syntax.rules`; A3 only annotates `Decision`
structures. Tree rewrites that change expression shape require FIRST/FOLLOW
and decision re-computation, and a `finalize` recompute of dependencies and
fingerprints (see §0). A3 runs **last** so it observes the final,
fully-rewritten shape.

> **Reality check on incremental re-analysis:** The current analyzer
> computes everything globally — `FirstFollow::compute` over all rules,
> then `build_decisions_with_k_bumping` rebuilds *all* decisions in a
> k-bumping loop. There is no per-rule incremental path. "Re-run on
> affected rules" below should be read as "re-run the global analysis";
> chasing an affected-rules closure is not worth the fragility.

- [ ] ### Pass A1 — Dead Arm Pruning

**Handler:** `analyze::analyzer` (after `build_decisions_with_k_bumping`,
before `compute_reachable_rules`).

**Description:**

For every `Decision` with `kind = "alternative"`, if any arm's
`lookahead` set is empty and that arm's expression is not nullable,
remove the arm from both the `Decision` and the corresponding
`Expr::alternative` node in `syntax.rules`. Emit a `severity = "warning"`
diagnostic for each pruned arm.

If after pruning only one arm remains, apply **Pass C2 (singleton
alternative unwrap)** on the now-single-arm `Expr` node and remove the
decision entry from the decision set entirely.

**Heuristic:**

1. For each `Decision` where `kind == "alternative"`:
   - For each `DecisionArm` at index `i`:
     - Compute `is_nullable` for the arm's expression via
       `FirstFollow::expr_facts(arm_expr).nullable`.
     - If `arm.lookahead.is_empty() && !is_nullable`:
       - Record arm `i` as dead.
   - If dead arms exist:
     - Emit a `Diagnostic` with `kind = "dead_arm"`, `severity = "warning"`.
     - Remove dead arms from `Decision.arms`.
     - Remove the corresponding `Expr` arm from the alternative node's
       `arms` list (matched by `arm.expr` → `Expr.id`).
     - If `Decision.arms.len() == 1`, apply C2 unwrap and drop the decision.

*Scope note:* The original motivating example — an arm referencing an
undefined `IDENT` — cannot reach the analyzer, because `normalize_expr`
returns `UndefinedSymbol` (a hard canonicalization error) for undefined
terminals and rules. A1 therefore applies only to the narrower case of an
arm that is defined but whose lookahead set is empty. Value is lower than
the example implies; prioritize accordingly.

*Motivation:* Pruning a provably dead arm prevents spurious conflict
reports and reduces generated code.

---

- [ ] ### Pass A2 — Common Prefix Factoring

**Handler:** `analyze::analyzer` (rewrites `Expr` trees; requires
re-analysis afterward).

**Prerequisite:** the structural-equality helper from §0.

**Description:**

For every `Expr` with `kind = "alternative"`, if two or more arms share a
common prefix of terminal or rule references, extract the shared prefix
into a sequence and nest the divergent suffixes under a new alternative.

Formally, given:

```
alt(
  seq(T₁, T₂, ..., Tₙ, A₁, A₂, ...),
  seq(T₁, T₂, ..., Tₙ, B₁, B₂, ...),
  C, D, ...
)
```

Rewrite to:

```
seq(
  T₁, T₂, ..., Tₙ,
  alt(
    seq(A₁, A₂, ...),
    seq(B₁, B₂, ...),
    C, D, ...
  )
)
```

**Heuristic:**

1. For each alternative node, collect the arms as `Vec<&Expr>`.
2. For each arm, expand rule references inline to a fixed depth of 1
   (i.e., if the arm is `kind = "rule"`, look up the referenced rule's
   top-level expression). If the arm is a sequence, treat its items as
   the prefix candidates; otherwise treat the single arm as a 1-element
   prefix.
3. Find the longest common prefix across **all** expanded arms (longest
   prefix length `p` such that the first `p` elements are
   **structurally identical** — per the §0 helper, ignoring `id` — across
   all arms). A minimum prefix length of 1 is required to trigger.
4. If `p ≥ 1`:
   - Extract the common `p` prefix elements as a new `Expr::sequence`
     (with fresh `id`s from `next_expr_id`).
   - Build a new `Expr::alternative` containing the suffix portions.
   - Replace the original alternative with the new
     `seq(prefix, new_alt)` structure.
   - Re-run FIRST/FOLLOW and decision computation (since the expression
     shape changed).

*Limitation for MVP:* Only factor when the prefix consists entirely of
`kind = "terminal"` nodes, which are unambiguous to compare by `ref_id`.
Rule-reference prefixes require stronger equivalence checks and are
deferred.

*Motivation:* This directly reduces the lookahead requirement. Given
`A = "a" b | "a" c`, the LL(1) parser sees `"a"` for both arms and
needs k=2. After factoring to `A = "a" (b | c)`, the parser can match
`"a"` at k=1, then a 1-arm decision on `b` vs `c` — reducing overall
lookahead and simplifying branch prediction.

---

- [ ] ### Pass A4 — Tail-Call to Loop Conversion

**Handler:** `analyze::analyzer` (rewrites `Expr` trees; requires
re-analysis afterward).

**Description:**

Detect right-recursive rules that encode repetition and rewrite them
into `Expr::repeat`. Given:

```
list = item tail
tail = "," item tail | ε
```

Or equivalently:

```
list = item ("," item)*
```

Detect the right-recursive pattern:

```
R = alt(seq(prefix..., call(R)), base)
```

and rewrite to:

```
R = seq(base, repeat(prefix..., min=0, max=None))
```

**Heuristic:**

1. For each rule `R` with body `alt(A, B)` where:
   - One arm (the recursive arm) is a `sequence` whose last item is
     `kind = "rule"` with `ref_id == R.id`.
   - The other arm (the base arm) does not reference `R`.
2. In the recursive arm, extract `prefix` = all items before the
   self-call.
3. If any item in `prefix` references `R.id`, abort (mutual recursion
   pattern; not handled).
4. Rewrite body: `Expr::repeat(id, 0, None, Expr::sequence(prefix...))`.
   The rule body becomes `seq(base, repeat(...))`.
5. Since the rule no longer has an alternative, remove any associated
   decision records. Re-run FIRST/FOLLOW for the rewritten rule.

*Limitation for MVP:* Only convert the direct-pattern case. Mutual
recursion and nested right-recursion patterns are deferred.

*Motivation:* Right-recursive list rules cause deep call stacks proportional
to list length. A `repeat` loop runs in constant stack space and avoids
function-call overhead per element.

---

- [ ] ### Pass A5 — Trivial Rule Inlining

**Handler:** `analyze::analyzer` (rewrites call sites and removes rules;
requires a dependency + fingerprint recompute afterward).

**Description:**

When a rule body is a single terminal reference, replace every caller of
that rule with a direct terminal reference.

**Heuristic:**

1. Build a set of "trivial rules":
   - For each `RuleDef` where `expr.kind == "terminal"` and
     `expr.ref_id.is_some()`:
     - If the rule is the start rule, skip.
     - If the rule is referenced by more than `MAX_INLINE_CALLERS` (default 5),
       skip (to avoid code-size explosion).
     - Insert `(rule.id, expr.ref_id)` into `trivial_rules`.
2. Walk all `Expr` nodes in all rules. For each `kind = "rule"` node
   whose `ref_id` is a key in `trivial_rules`:
   - Replace with `Expr::terminal(new_id, trivial_rules[ref_id])`.
3. Remove the inlined `RuleDef` from `syntax.rules` and its symbol from
   `symbols`.

*Execution-order note:* A5 runs after A4 because tail-call conversion may
turn a base arm into a trivial terminal, creating new inlining
opportunities.

*Observable-output caveat:* Removing a `RuleDef` removes the CST nesting
level that rule produced. Under `cst_by_default`, that is an observable
change to the parse tree, not a transparent optimization. Gate behind the
same policy as L3/L4 if CST shape must be preserved.

*Side effect:* A rule inlined away no longer produces a `ParserUnit`,
reducing generated function count. The dependency graph and fingerprints
must be recomputed for affected callers (via `finalize`).

*Motivation:* `semicolon = ";"` generates one function per rule that
calls it. Inlining replaces the `call(";")` ParserOp overhead with
a direct `expect(TokenKind::Semicolon)` — removing both the function
call and the rule method body.

---

- [ ] ### Pass A3 — Single-Token Switch Annotation

**Handler:** `analyze::analyzer` (annotation only; runs **last**, after
all tree rewrites).

**Description:**

For every `Decision` with `kind = "alternative"`, if the effective
lookahead `k == 1` and every arm's `lookahead` set consists entirely of
singleton token sequences, upgrade the decision kind from `"alternative"`
to `"switch"`.

**Heuristic:**

1. For each `Decision` where `kind == "alternative"` and
   `lookahead_k == 1`:
   - Check: for every arm, for every `TokenSeq` in
     `arm.lookahead`, `seq.len() == 1`.
   - If all arms satisfy this:
     - Set `decision.kind = "switch"`.
2. No expression tree changes. The lowerer and backends inspect
   `decision.kind` to choose emission strategy.

*Execution-order note:* A3 runs after A1, A2, A4, and A5 so it classifies
the final decision shape — factoring (A2) can turn k=2 into k=1, and
inlining (A5) can turn a rule-ref arm into a terminal arm, both unlocking
switch classification.

*Currently inert:* `decision.kind` is a plain `String` (serialization-safe
to extend), but `lower_alternative` does not propagate it and the Rust
backend's `emit_choice_op` does not read it. A3 is a no-op for performance
until the lowerer and backend consume `"switch"`. It is safe to land as a
forward-looking annotation.

*Effect on backend (once consumed):* When the lowerer produces a `choice`
op whose decision has `kind = "switch"`, the backend may emit a
`match`/`switch` statement over `TokenKind` instead of a general if-else
chain. This directly maps to a jump table or binary search in the target
language.

*Motivation:* LL(1) grammars are the common case and most alternatives
dispatch on a single terminal token. A match/switch is materially faster
than chained `if self.peek(0) == ...` comparisons.

---

## 3. Lowerer Passes

These passes run within `Lowerer::lower`, transforming the analyzed
`IrDocument` into the executable `ParserSection`. They produce
`ParserOp` sequences. L1–L3 are local decisions made during per-rule
lowering; L4 is a global post-pass that runs after every `ParserUnit` body
exists.

- [ ] ### Pass L1 — Fused Token Operations

**Handler:** `lower::lower` (within `lower_expr`).

**Description:**

When lowering an `Expr` with `kind = "terminal"`, instead of emitting the
pair `[emit_token(id), expect(id)]`, emit a single op:

```
ParserOp { op: "match_token", terminal: Some(id), .. }
```

The backends interpret `match_token` as: append the current token to the
CST buffer and advance the token stream (i.e., combine the emit and
consume steps).

**Heuristic:**

Always applied. In `lower_expr`, the `"terminal"` match arm currently
returns `vec![emit_token, expect]`. Instead, return
`vec![ParserOp::match_token(ref_id)]` where `match_token` is a new op
variant with `op = "match_token"`.

*IR impact:* A new `ParserOp` kind `"match_token"` must be added to
`ParserOp` (constructor + serialization). Backends must handle it. This is
the one catalog entry that requires a deliberate IR/protocol change.

*Benefit caveat:* In the current Rust backend, `emit_token` is already a
no-op method body; the real work is in `expect`. Fusing therefore removes
a call to an empty function rather than a hot-path virtual dispatch — the
practical gain is IR tidiness more than speed. Treat as low priority unless
the IR is being changed anyway.

*Motivation:* `emit_token` and `expect` are always adjacent for terminal
references. Fusing keeps the executable IR compact and removes one op per
terminal consumed.

---

- [ ] ### Pass L2 — Redundant Error Elimination

**Handler:** `lower::lower` (within `lower_alternative`).

**Description:**

When lowering an alternative into a `choice` + `error` pair, if the
`choice` arms collectively cover every possible terminal token (or
cover all terminals and none of the arms are nullable-open), omit the
trailing `error` op.

**Heuristic:**

At the point where `lower_alternative` appends
`ParserOp::error(expected, message)` at line 149:

1. Collect the set of all known terminal IDs from `ir.lexicon.terminals`.
   Call this `ALL_TERMINALS`.
2. Compute `COVERAGE = union of when sets across all DecisionArm items`
   (flattened to individual token IDs).
3. If `COVERAGE == ALL_TERMINALS`:
   - Emit only `[choice_op]` — skip the error op.
   - If there is any nullable arm (lookahead includes `ε`), the coverage
     is not fully exclusive; do not skip.

*Limitation:* Only applies when the grammar's terminal set is closed
(i.e., all terminals are declared, no open-ended token streams). For
open token sets this optimization is skipped.

*Safety note:* This is the safest non-trivial pass in the catalog —
lowerer-local, no tree rewrite, no cross-rule state. Good candidate to
implement first.

*Motivation:* A fully-covered `choice` with an error fallback generates
dead code in the backend — the error path is statically unreachable.

---

- [x] ### Pass L3 — Empty-Rule Skip

**Handler:** `lower::lower` (within `lower_rule`).

**Description:**

When a rule's lowered body contains zero substantive operations
(i.e., `lower_expr(rule.expr)` returns an empty `Vec`), omit
`start_node` and `finish_node` from the rule's `ParserUnit.body`,
and mark the unit with an `empty` strategy annotation so that callers
can skip the call entirely.

**Heuristic:**

In `lower_rule`:

1. `body_ops = lower_expr(&rule.expr, decision_map, ir)`.
2. If `body_ops.is_empty()`:
   - Set `unit.body = Vec::new()` (no `start_node`, no `finish_node`).
   - Set `unit.fingerprint` to a constant empty-body fingerprint.
3. Additionally, propagate the "emptiness" so that pass L4 can collapse
   callers.

*Observable-output caveat:* Removing `start_node`/`finish_node` changes the
CST, which under `cst_by_default` is the product the user consumes. This
should be opt-in (a "lossy CST" / "flatten transparent rules" flag), not a
silent default.

*Motivation:* A rule like `epsilon = ` (empty body) produces
`start_node("epsilon"); finish_node()` ops that create zero-content
CST nodes. Skipping them removes noise from the parse tree and avoids
useless function entry/exit overhead.

---

- [ ] ### Pass L4 — Adjacent CST Node Collapse

**Handler:** `lower::lower` (global post-pass after all units are lowered).

**Prerequisite:** the structural-equality helper from §0 (for body-pattern
matching).

**Description:**

When a rule body lowers to the pattern:

```
start_node(R)
call(S)
finish_node()
```

and rule `S`, after all prior lowering passes, has a body of:

```
start_node(S)
<ops>
finish_node()
```

where `S` is referenced exactly once (from `R`), merge the two CST nodes
into a single node for `R`.

**Heuristic:**

1. After all per-rule lowering is complete, examine each `ParserUnit`.
2. If `unit.body` matches:
   ```
   [start_node(R_name), call(S_id), finish_node()]
   ```
   and the called unit's body matches:
   ```
   [start_node(S_name), ..., finish_node()]
   ```
   and the call graph shows `S_id` has exactly one incoming call:
   - Replace `R`'s body with `[start_node(R_name), <ops from S>, finish_node()]`.
   - Remove `S`'s `ParserUnit` from `ir.parser.units`.
   - Adjust the dependency graph.

*Execution-order note:* L4 must run **last** — it requires the complete set
of `ParserUnit` bodies so it can inspect callee bodies and the cross-rule
call graph to decide whether a collapse is legal.

*Observable-output caveat:* Like L3, this changes the CST and should be
gated behind an explicit flag rather than applied silently.

*Limitation:* Only applies when `S` has no other callers and `S`'s body
consists solely of a single `start_node`/`finish_node` wrapper (no
choices or alternatives inside `S` that would break the collapse).

*Motivation:* Grammar authors often split rules for readability
(`primary = number | string; atom = primary`) even though the split
is semantically flat. Collapsing avoids an unnecessary CST nesting
level and one function call per invocation.

---

## 4. Pass Execution Order

The complete global execution order across the pipeline:

```
Canonicalizer (Canonicalizer::canonicalize)
  C4 — Identical Literal Dedup        (during collect_anonymous_literals; already implemented)
  ── process_rules ──
  C1 — Empty Node Elimination         ┐
  C3 — Nested Sequence Flattening     ├─ iterate to fixpoint
  C2 — Singleton Alternative Unwrap   ┘
  ── finalize: build_dependencies(), compute_fingerprints() ──

Analyzer (Analyzer::analyze)
  ── FIRST/FOLLOW, decisions ──
  A1 — Dead Arm Pruning                (prunes decisions + Expr tree)
  A2 — Common Prefix Factoring         (rewrites Expr trees → re-analyze)
  A4 — Tail-Call to Loop Conversion    (rewrites Expr trees → re-analyze)
  A5 — Trivial Rule Inlining           (rewrites call sites, removes rules → finalize)
  A3 — Single-Token Switch Annotation  (annotates decisions only; last)

Lowerer (Lowerer::lower)
  L1 — Fused Token Operations          (during lower_expr)
  L2 — Redundant Error Elimination     (during lower_alternative)
  L3 — Empty-Rule Skip                 (during lower_rule)
  L4 — Adjacent CST Node Collapse      (global post-pass; last)
```

> **Re-analysis / finalize requirement:** A1 may change nullable status;
> A2 and A4 change expression shape; A5 changes call sites and the rule
> set. Each of these requires the relevant analysis to be re-run (globally,
> per §0) and dependencies/fingerprints recomputed via `finalize` before
> subsequent passes inspect the result. A3 makes no tree changes and runs
> after all rewrites. L4 needs the complete cross-rule call graph and runs
> after all units are lowered.

---

## 5. Interactions and Constraints

### Pass ordering invariants

| Invariant | Rationale |
|-----------|-----------|
| C4 before `process_rules` | Literal dedup assigns the shared `ref_id`s that normalized terminals reference. |
| C1 → C3 → C2 run to a fixpoint, before fingerprinting | The three interact; a single linear pass may not stabilize. Fingerprints must reflect the final optimized tree. |
| A1 before A3 | Dead arms must be pruned before switch detection so a dead arm doesn't prevent switch classification. |
| A2 before A3 | Factoring can turn k=2 alternatives into k=1, unlocking switch detection. |
| A4 before A5 | Tail-call conversion may create new inlining opportunities (the base arm may become a trivial terminal). |
| A5 before A3 | Inlining can turn a rule-ref arm into a terminal arm, unlocking switch detection. |
| Every analyzer tree rewrite before A3 | A3 must observe the final decision shape. |
| L1–L3 during per-rule lowering, L4 after | L4 needs the cross-rule call graph. |

### Shared prerequisites

| Requirement | Used by |
|-------------|---------|
| Structural-equality helper for `Expr` (ignores `id`; §0) | A2 (common-prefix detection), L4 (body-pattern matching) |
| `finalize(&mut IrDocument)` full recompute of deps + fingerprints (§0) | C1–C3, A2, A4, A5 |

### What must NOT be optimized

| Constraint | Reason |
|-----------|--------|
| Do not remove rules referenced in `grammar.start_rule` | The entry point must exist for code generation. |
| Do not inline rules referenced by multiple grammars after future `@import rule` support | Shared rules must remain callable from all importing grammars. |
| Do not collapse CST nodes (L3/L4) or inline rules (A5) when `annotations_enabled == true`, or unless an explicit "lossy CST" flag is set | AST annotations and CST consumers may rely on the original node structure. |
| Do not eliminate the `error` op when `ir.analysis.diagnostics` contains error-severity entries | The parser may be used for error-tolerant parsing where the error fallback is meaningful. |

---

## 6. Future Extensions (Post-MVP)

These optimizations are noted for future work but are not part of the
initial pass catalog:

| Optimization | Rationale for deferral |
|-------------|----------------------|
| **Regex DFA equivalence merging** (A6) | Requires deep DFA comparison; high complexity for marginal gain in typical grammars. |
| **Lookahead jump-table construction** (A7) | Requires global analysis of all decisions to build a single dispatch table; overlaps with backend codegen decisions. |
| **Inlining across imports** (A8) | Depends on multi-file IR support; trivial rules from an imported module could be inlined, but this requires cross-file symbol resolution. |
| **Loop unrolling for bounded repeats** (L5) | `repeat(min=N, max=N)` could be unrolled to N sequential copies, but the code-size trade-off is backend-specific. |
| **Peephole op merging** (L6) | Adjacent `start_node`/`finish_node` with no intervening ops could be eliminated entirely post-L4. |
