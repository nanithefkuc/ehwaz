# PostgreSQL 18 SQL Grammar Fixture

This fixture is a stress-test grammar for Ehwaz v2 targeting the **IELR(1)** engine (`--engine ielr`) — demonstrating real-world **LR(1) \ LALR(1)** state splitting, ASCII case-insensitive keyword literals (`"SELECT"i`), tag-matched modal dollar-quoted string delimiters (`push(DOLLAR_STR, tag)` / `match_tag(else: skip) pop`), nested `/* /* ... */ */` block comments, and exact row-deduplicated CombTable compression.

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

- **File**: `postgresql.ehwaz` (575 rules, 530 terminals; width-100 formatted, zero diagnostics under `--engine ielr`)
- **IELR(1) vs. LALR(1)**:
  - `--engine lalr`: **13,518** `LR(1) \ LALR(1)` conflicts (due to shared keyword subsets like `col_id`, `type_func_name`, and `col_label` appearing in distinct DDL/DML lookahead contexts).
  - `--engine ielr`: **0 conflicts, 0 warnings** (`11,561` states, `531` terminal columns, `1,701` nonterminals).
- **Exact CombTable compression (`emit::rust::lr_compress`)**:
  - `ACTION`: `6,138,891` dense cells (`24.56 MB`) -> `10,371` unique rows, `1,549,501` comb cells (`9.36 MB`, **2.6× smaller**).
  - `GOTO`: `19,665,261` dense cells (`39.33 MB`) -> `2,049` unique rows, `39,268` comb cells (`0.19 MB`, **208.8× smaller**).
  - **Combined static tables**: `63.89 MB` -> **`9.55 MB`** (**6.7× smaller**).
- **Compile times**: `0.53s` (`ehwaz check --engine ielr`), `1.28s` (`ehwaz generate --engine ielr`), `4.31s` (`rustc --release` under `#![deny(warnings)]`).

## Oracle Verification

Verified against **`libpg_query 18.1.0`** (`pg_query = "18.1.0"` crate, compiled from PostgreSQL 18.1's real C Bison/Flex parser) across all **237** SQL regression test files in **`postgres/postgres` `REL_18_STABLE`** (commit `aafb084`, `src/test/regress/sql/*.sql`): **52,275** extracted SQL statements (`4.45 MB`), classified by `libpg_query 18.1.0` into **51,555 valid** and **720 invalid** statements across **106** statement kinds.

| Metric | Result |
| --- | --- |
| Total statements (`src/test/regress/sql/*.sql`) | **52,275** (`4.45 MB`, 237 files) |
| Oracle (`libpg_query 18.1.0`) classification time | `0.469s` (`9.50 MB/s`) |
| Ehwaz IELR(1) generated Rust parse time | **`0.115s` (`38.75 MB/s`, 4.1× faster than `libpg_query`)** |
| **Recall on `libpg_query`-valid statements** | **51,551 / 51,555 (99.99%)** |
| **Negative rejection on `libpg_query`-invalid statements** | **654 / 720 (90.83%)** |
| **Overall agreement (`both_ok + both_err`)** | **52,205 / 52,275 (99.87%)** |
| **Top-level structural AST kind parity vs. `libpg_query`** | **51,428 / 51,428 (100.00%)** |

Per-statement-kind recall reaches **100.00%** on **105 of 106** PostgreSQL statement kinds (including `InsertStmt` 5,737/5,737, `CreateStmt` 4,407/4,407, `DropStmt` 3,297/3,297, `AlterTableStmt` 2,567/2,567, `VariableSetStmt` 2,459/2,459, `ExplainStmt` 2,213/2,213, `TransactionStmt` 1,739/1,739, `CreateFunctionStmt` 1,047/1,047, `UpdateStmt` 958/958, `IndexStmt` 818/818, `VacuumStmt` 502/502, `ViewStmt` 478/478, `DeleteStmt` 475/475, `GrantStmt` 404/404, `CreateTrigStmt` 386/386, `DefineStmt` 350/350, `CopyStmt` 308/308, `FetchStmt` 291/291, and `MergeStmt` 272/272) and **99.98%** (`18,132 / 18,136`) on `SelectStmt`.

## Documented Syntactic vs. Hand-Coded C Boundaries

- **The 4 `libpg_query`-valid misses (out of 51,555)**:
  1. `create_operator.sql:14` (`SELECT 2 !=/**/ 1`) and `create_operator.sql:15` (`SELECT 2 !=-- comment ...`): PostgreSQL's `scan.l` runs a C `yyless()` hook to split `/*` and `--` off the end of an operator token after maximal-munch scanning; a pure lookahead-free byte DFA matches `!=/` or `!=-` as an `OP` token.
  2. `subselect.sql:8` (`SELECT ((SELECT 2) UNION SELECT 2)`) and `subselect.sql:9` (`SELECT (((SELECT 2)) UNION SELECT 2)`): PostgreSQL's `gram.y` (lines 12798–12814) resolves the shift/reduce conflict between scalar `(expr)` and parenthesized set-op `((SELECT ...) UNION ...)` via a `%prec UMINUS` precedence override on `)` inside `c_expr`.
- **The 66 `ehwaz_only_ok` negative tests (out of 720)**: Mostly semantic/validation errors enforced in C inside PostgreSQL's `gram.y` semantic actions or `scan.l` C hooks rather than the CFG itself (e.g., `PARTITION BY MAGIC`, `SET WITH OIDS`, `ALTER INDEX ... ALTER COLUMN 0`, `ENFORCED NOT ENFORCED`, `SKIP LOCKED` combined with `WITH TIES`, `COPY ... TO stdout WHERE ...`, `CREATE SCHEMA IF NOT EXISTS ... CREATE TABLE ...`, and unspaced trailing identifier after numeric literal `123abc` / `0x0o`).
