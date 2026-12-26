# PostgreSQL 18 SQL Grammar Fixture

This fixture is a stress-test grammar for Ehwaz v2 targeting **both LALR(1) and IELR(1)** (`--engine lalr` / `--engine ielr`) — conflict-free under both engines just like PostgreSQL's official `gram.y` (`%expect 0`) — with ASCII case-insensitive keyword literals (`"SELECT"i`), tag-matched modal dollar-quoted string delimiters (`push(DOLLAR_STR, tag)` / `match_tag(else: skip) pop`), nested `/* /* ... */ */` block comments, and exact row-deduplicated CombTable compression.

## Scope

`postgresql.ehwaz` covers the full PostgreSQL 18 (`REL_18_STABLE`) SQL dialect as verified against `libpg_query 18.1.0` and PostgreSQL's own `src/test/regress/sql/` regression suite:

- **Lexical features**:
  - Case-insensitive ASCII SQL keywords (`"SELECT"i`, `"RETURNING"i`, etc.) partitioned faithfully against PostgreSQL 18's `src/include/parser/kwlist.h` (`UNRESERVED_KEYWORD`, `COL_NAME_KEYWORD`, `TYPE_FUNC_NAME_KEYWORD`, `RESERVED_KEYWORD`, and `BARE_LABEL`).
  - Tag-matched dollar-quoted strings (`$$...$$`, `$fn$...$fn$`) via `push(DOLLAR_STR, tag)` and `match_tag(else: skip) pop`.
  - Modal nested block comments (`/* ... /* ... */ ... */`) and `--` line comments.
  - Standard, `E'...'` escape, `U&'...' [UESCAPE '...']` Unicode, `N'...'`, `B'...'`/`X'...'` bit/hex strings with newline-separated continuation, numeric underscore digit separators (`1_000_000`, `0x1_ff`, `0o7_7`, `0b10_10`), `$1` positional parameters, quoted/Unicode identifiers, PostgreSQL generic custom operators (`OP`), and multi-word lookahead tokens (`WITH_TIME_ZONE`, `WITHOUT_TIME_ZONE`, `WITH_ORDINALITY`, `WITH_UNIQUE`, `WITHOUT_UNIQUE`, `SIMILAR_TO`) mirroring PostgreSQL's `parser.c` `WITH_LA`/`WITHOUT_LA` lookahead filter.
- **Queries & DML**:
  - Full `SELECT`, `VALUES`, `TABLE`, recursive & `MATERIALIZED`/`NOT MATERIALIZED` CTEs with `SEARCH` and `CYCLE` clauses, `UNION` / `EXCEPT` / `INTERSECT` precedence, `DISTINCT ON`, `LATERAL`, `TABLESAMPLE`, `ROWS FROM (...) WITH ORDINALITY`, `GROUPING SETS` / `ROLLUP` / `CUBE`, full `WINDOW` frame clauses (`RANGE`/`ROWS`/`GROUPS`, `EXCLUDE`), `ORDER BY ... USING op NULLS FIRST/LAST`, `LIMIT`/`OFFSET`/`FETCH FIRST ... WITH TIES`, `FOR UPDATE`/`NO KEY UPDATE`/`SHARE`/`KEY SHARE` (`NOWAIT`/`SKIP LOCKED`), and unparenthesized nested `JOIN` chains.
  - `INSERT ... OVERRIDING ... ON CONFLICT ... RETURNING [WITH (OLD AS ..., NEW AS ...)]` (PostgreSQL 18 `OLD`/`NEW` returning aliases), `UPDATE` (including multi-column `(a, b) = (..., DEFAULT)` and `WHERE CURRENT OF`), `DELETE ... USING ... RETURNING`, `MERGE ... WHEN [NOT] MATCHED [BY SOURCE|TARGET] ... RETURNING`, and `EXPLAIN`.
  - SQL:2023 / PostgreSQL 18 **SQL/JSON** (`JSON`, `JSON_SCALAR`, `JSON_SERIALIZE`, `JSON_OBJECT`, `JSON_ARRAY`, `JSON_VALUE`, `JSON_QUERY`, `JSON_EXISTS`, `JSON_OBJECTAGG`, `JSON_ARRAYAGG`, `JSON_TABLE` with `NESTED PATH` and `EXISTS`, `IS [NOT] JSON [VALUE|ARRAY|OBJECT|SCALAR] [WITH|WITHOUT UNIQUE [KEYS]]`) and **SQL/XML** (`XMLELEMENT`, `XMLATTRIBUTES`, `XMLFOREST`, `XMLCONCAT`, `XMLEXISTS`, `XMLPARSE`, `XMLPI`, `XMLROOT`, `XMLSERIALIZE`, `XMLTABLE`).
- **Full DDL (`CREATE` / `ALTER` / `DROP`)**:
  - `TABLE` (typed `OF`, declarative partitioning `PARTITION BY`/`PARTITION OF`/`ATTACH`/`DETACH`, inheritance, `LIKE`, `CREATE TABLE AS`, PostgreSQL 18 `GENERATED ALWAYS AS (...) VIRTUAL|STORED`, `WITHOUT OVERLAPS` temporal `PRIMARY KEY`/`UNIQUE` and `PERIOD` foreign keys, `[NOT] ENFORCED`, `NOT NULL ... NO INHERIT`, `NOT VALID`), `INDEX` (`CONCURRENTLY`, `INCLUDE`, `NULLS NOT DISTINCT`, opclass `reloptions`), `VIEW`, `MATERIALIZED VIEW`, `SEQUENCE`, `SCHEMA`, `FUNCTION`/`PROCEDURE` (including SQL-standard `RETURN expr` / `BEGIN ATOMIC ... END` bodies, `%TYPE`, and named `IN`/`OUT`/`INOUT`/`VARIADIC` modes), `TRIGGER`, `EVENT TRIGGER`, `RULE`, `POLICY`, `TYPE` (composite, `ENUM`, `RANGE`, base), `DOMAIN`, `ROLE`/`USER`/`GROUP`, `DATABASE`, `EXTENSION`, `PUBLICATION`, `SUBSCRIPTION`, `STATISTICS`, `AGGREGATE` (modern and legacy syntax), `OPERATOR` / `OPERATOR CLASS` / `OPERATOR FAMILY`, `COLLATION`, `CONVERSION`, `CAST`, `TRANSFORM`, `FOREIGN DATA WRAPPER` / `SERVER` / `FOREIGN TABLE` / `USER MAPPING`, `ACCESS METHOD`, `TABLESPACE`, `TEXT SEARCH`, `LANGUAGE`, and `ALTER DEFAULT PRIVILEGES`.
- **Transactions & Utility/Session Statements**:
  - `BEGIN`/`START TRANSACTION`/`COMMIT`/`END`/`ROLLBACK`/`ABORT`/`SAVEPOINT`/`RELEASE`/`PREPARE TRANSACTION`/`COMMIT|ROLLBACK PREPARED`, `SET`/`RESET`/`SHOW` (`LOCAL`/`SESSION`, `TIME ZONE`, `AUTHORIZATION`, `CONSTRAINTS`), `VACUUM`/`ANALYZE`/`REINDEX`/`CLUSTER`/`REFRESH MATERIALIZED VIEW`, `COPY` (legacy and generic `WITH (...)` options, `PROGRAM`, `WHERE`), `TRUNCATE`, `LOCK`, `GRANT`/`REVOKE`, `COMMENT`/`SECURITY LABEL`, `DECLARE`/`FETCH`/`MOVE`/`CLOSE`, `PREPARE`/`EXECUTE`/`DEALLOCATE`, `DO`/`CALL`, `LISTEN`/`UNLISTEN`/`NOTIFY`, `DISCARD`, `CHECKPOINT`, `LOAD`, `REASSIGN OWNED`, and `IMPORT FOREIGN SCHEMA`.

## Grammar & Engine Metrics

- **File**: `postgresql.ehwaz` (`583` rules, `530` terminals; width-100 formatted, zero diagnostics under both `--engine lalr` and `--engine ielr`)
- **LALR(1) & IELR(1) — Conflict-Free Parity with `gram.y` (`%expect 0`)**:
  - Sharing `unreserved_keyword_shared` / `unreserved_keyword_shared_not_if` between `col_id` and `type_func_name` (fixing 13,370 R/R conflicts), factoring `function_with_argtypes` / `if_exists_func_list` and 6 `qualified_name` callers per `gram.y:8440–8470` (fixing 76 R/R conflicts), and matching `old_aggr_def` / `aggr_arg_types` per `gram.y:6560` (fixing 72 R/R conflicts) eliminated all **13,518** prior LALR(1) conflicts.
  - `--engine lalr`: **0 conflicts, 0 warnings** (`7,981` states, `531` terminal columns, `1,723` nonterminals).
  - `--engine ielr`: **0 conflicts, 0 warnings** (`7,981` states, **`split_states: 0`**).
- **Exact CombTable compression (`emit::rust::lr_compress`)**:
  - Combined static tables shrink **7.9×** (`44.45 MB` dense -> `5.62 MB` comb; `GOTO` `38,771` data cells), cutting generated `pg_parser.rs` in half (`28 MB` -> `14 MB`).

## Oracle Verification & Deep AST Parity

Verified against **`libpg_query 18.1.0`** (`pg_query = "18.1.0"` crate, compiled from PostgreSQL 18.1's real C Bison/Flex parser) across all **237** SQL regression test files in **`postgres/postgres` `REL_18_STABLE`** (commit `aafb084`, `src/test/regress/sql/*.sql`): **52,275** extracted SQL statements (`4.45 MB`), classified by `libpg_query 18.1.0` into **51,555 valid** and **720 invalid** statements across **106** statement kinds.

| Metric | Result |
| --- | --- |
| Total statements (`src/test/regress/sql/*.sql`) | **52,275** (`4.45 MB`, 237 files) |
| Confusion Matrix (`TP` / `TN` / `FR` / `FA`) | `51,551` / `664` / `4` / `56` |
| Precision / Recall / Specificity (TNR) / F1 | **99.89%** / **99.99%** / **92.22%** / **99.94%** |
| Overall agreement (`both_ok + both_err`) | **52,215 / 52,275 (99.89%)** |
| Ehwaz LALR(1) generated Rust parse time | **`0.121s` (`36.88 MB/s`)** (`~4×` faster than C `libpg_query`) |
| Top-level statement kind parity (all 106 PG kinds) | **51,551 / 51,551 (100.00%)** |
| **Deep CST-to-AST Skeleton Parity (`both_ok`)** | **51,381 / 51,551 (99.67%)** (`PG=339,507`, `EH=339,474` nodes) |

- **Deep AST parity breakdown by category**: `SelectStmt` `17,984 / 18,132 (99.18%)`, `DML` `7,436 / 7,442 (99.92%)`, `DDL` `16,505 / 16,505 (100.00%)`, `Other` `9,456 / 9,472 (99.83%)` — covering `Select=29,924`, `SetOp=586`, `WithCTE=389`, `Join=1,698`, `SubLink=631`, `Explain=2,213`, `Bin=12,675`, `Bool=1,587`, `Not=228`, `Is=568`, `Unary=174`, `TypeCast=8,850`, `FuncCall=13,599`, `Case=118`, `Insert=5,805`, `Update=1,020`, `Delete=506`, `Merge=301`, `CreateTable=4,407`, `AlterTable=2,318`, `Drop=3,297`.
- **Exhaustive classification of all 170 remaining deep AST mismatches (0 genuine grammar bugs)**:
  - `133`: `libpg_query` lexer promotes integer literals `> i32::MAX` to `AConst(Float)`.
  - `20`: `gram.y` lowers `x NOT IN (SELECT ...)` to `Not(SubLink(Any, x, q))`.
  - `14`: `gram.y` wraps unescaped `SIMILAR TO pat` in `similar_to_escape(pat)`.
  - `2`: `gram.y` unwraps double-parenthesized subqueries in `= ANY((SELECT ...))` / `IN ((VALUES ...))` to `SubLink(Any)`.
  - `1`: projector diff (`U&"real\00A7_name"` Unicode escape decoding omitted in `norm_ident`, `encoding.sql:74`).
- *(Normalizations: transparent parens unwrap, unquoted ident lowercasing / quoted unescaping, associative `AND`/`OR` flattening, `!=` -> `<>` and `pg_catalog.` stripping, `TABLE r` -> `SimpleSelect`, `DROP` default `Restrict`, `PARTITION OF` `inh=1`, `doNegate()` numeric sign folding, PG special-form rewrites for `AT TIME ZONE`/`POSITION`/`SUBSTRING`/`TRIM`/`OVERLAPS`/`LIKE ESCAPE`/`SIMILAR TO ESCAPE`/`IS NORMALIZED`, typed string literals -> `TypeCast(Lit Str)`, subscript `Indir`, `ALTER ... OWNER TO`/`SET LOGGED` -> `AlterTableStmt`, `CROSS JOIN` normalization, plain `GROUP BY` unwrap.)*
- Per-statement-kind recall reaches **100.00%** on **105 of 106** PostgreSQL statement kinds and **99.98%** (`18,132 / 18,136`) on `SelectStmt`.

## Documented Syntactic vs. Hand-Coded C Boundaries

- **The 4 `libpg_query`-valid misses (out of 51,555)**:
  1. `create_operator.sql:14` (`SELECT 2 !=/**/ 1`) and `create_operator.sql:15` (`SELECT 2 !=-- comment ...`): PostgreSQL's `scan.l` runs a C `yyless()` hook to split `/*` and `--` off the end of an operator token after maximal-munch scanning; a pure lookahead-free byte DFA must preserve valid operators ending in `/` or `-` (e.g., `#-`, `|/`, `||/`, `?-`, `-|-`, `||//`), so maximal munch matches `!=/` or `!=-` as an `OP` token.
  2. `subselect.sql:8` (`SELECT ((SELECT 2) UNION SELECT 2)`) and `subselect.sql:9` (`SELECT (((SELECT 2)) UNION SELECT 2)`): PostgreSQL's `gram.y` (lines 12803–12814, 15557) resolves the conflict between scalar `(expr)` and parenthesized set-op `((SELECT ...) UNION ...)` via a `%prec UMINUS` precedence override on `)` inside `c_expr`. Attempting to add `LPAREN select_parens_head select_parens_tail RPAREN` inside `c_expr` without precedence overrides produces LALR(1) reduce/reduce conflicts in states 3463 and 4428 on `)` (`reduce c_expr::opt_752 -> ε` vs `reduce select_parens_head -> "(" select_no_leading_parens ")"`, shortest witnesses `"SELECT" "(" "(" "SELECT" ")"` and `"SELECT" "(" "(" "(" "SELECT" ")"`).
- **The 56 `ehwaz_only_ok` negative tests (out of 720, down from 66 after tightening `COPY`, `ALTER TABLE SET WITH OIDS`, `CREATE SCHEMA IF NOT EXISTS`, `ALTER DOMAIN`, `PUBLICATION`, and `JSON_TABLE EXISTS`)**: Mostly semantic/validation errors enforced in C inside PostgreSQL's `gram.y` semantic actions or `scan.l` C hooks rather than the CFG itself (e.g., `PARTITION BY MAGIC`, `ALTER INDEX ... ALTER COLUMN 0`, `ENFORCED NOT ENFORCED`, `SKIP LOCKED` combined with `WITH TIES`, and unspaced trailing identifier after numeric literal `123abc` / `0x0o`).
