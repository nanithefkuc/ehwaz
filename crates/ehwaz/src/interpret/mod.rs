pub mod types;

mod glr;
mod lex;
mod ll;
mod lr;
mod packrat;

pub use types::{ParseError, ParseReport, RecoveryOptions};

use crate::arena::{FieldId, NodeKindId, RuleId};
use crate::cst::{Token, Tree, TreeBuilder};
use crate::plan::{CompiledGrammar, EnginePlan, LookaheadSym};

pub fn parse<'src>(
    compiled: &CompiledGrammar,
    source: &'src str,
) -> Result<Tree<'src>, ParseError> {
    let lex_out = lex::lex_strict(compiled, source)?;
    match &compiled.engine {
        EnginePlan::Predictive(plan) => ll::parse_ll(compiled, plan, source, lex_out),
        EnginePlan::Lr(plan) => lr::parse_lr(compiled, plan, source, lex_out),
        EnginePlan::Glr(plan) => glr::parse_glr(compiled, plan, source, lex_out),
        EnginePlan::Packrat(plan) => packrat::parse_packrat(compiled, plan, source, lex_out),
    }
}

pub fn parse_recovering<'src>(
    compiled: &CompiledGrammar,
    source: &'src str,
    options: RecoveryOptions,
) -> ParseReport<'src> {
    let max_errors = options.max_errors;
    let lex_out = lex::lex_recovering(compiled, source, max_errors);
    match &compiled.engine {
        EnginePlan::Predictive(plan) => {
            ll::parse_ll_recovering(compiled, plan, source, lex_out, max_errors)
        }
        EnginePlan::Lr(plan) => {
            lr::parse_lr_recovering(compiled, plan, source, lex_out, max_errors)
        }
        EnginePlan::Glr(plan) => {
            glr::parse_glr_recovering(compiled, plan, source, lex_out, max_errors)
        }
        EnginePlan::Packrat(plan) => {
            packrat::parse_packrat_recovering(compiled, plan, source, lex_out, max_errors)
        }
    }
}

pub(crate) fn format_term_kind(compiled: &CompiledGrammar, kind: u16) -> String {
    if kind == compiled.lex.eof_kind {
        return "EOF".to_string();
    }
    compiled
        .lex
        .terminals
        .get(kind as usize)
        .map(|t| {
            if !t.display.is_empty() {
                t.display.clone()
            } else {
                t.name.clone()
            }
        })
        .unwrap_or_else(|| format!("token#{kind}"))
}

pub(crate) fn format_lookahead_sym(compiled: &CompiledGrammar, sym: LookaheadSym) -> String {
    match sym {
        LookaheadSym::Term(tid) => format_term_kind(compiled, tid.0 as u16),
        LookaheadSym::Eof => "EOF".to_string(),
    }
}

pub(crate) fn current_error_location(
    source: &str,
    tokens: &[Token],
    non_trivia: &[u32],
    pos: usize,
) -> (u32, u32, Option<String>) {
    if let Some(&tok_idx) = non_trivia.get(pos)
        && let Some(tok) = tokens.get(tok_idx as usize)
    {
        return (tok.start, tok.end, Some(tok.text(source).to_string()));
    }
    let eof = source.len() as u32;
    (eof, eof, None)
}

pub(crate) fn rule_names_from_ids(compiled: &CompiledGrammar, ids: &[RuleId]) -> Vec<String> {
    ids.iter()
        .filter_map(|&rid| compiled.hir.rules.get(rid).map(|r| r.name.clone()))
        .collect()
}

pub(crate) fn wrap_remaining_tokens_as_error(
    builder: &mut TreeBuilder<'_>,
    non_trivia: &[u32],
    pos: &mut usize,
) {
    if *pos < non_trivia.len() {
        let err_mark = builder.mark();
        while *pos < non_trivia.len() {
            builder.push_token(non_trivia[*pos], FieldId::NONE);
            *pos += 1;
        }
        builder.wrap(err_mark, NodeKindId(0));
    }
}

pub(crate) fn finalize_recovering_builder<'src>(mut builder: TreeBuilder<'src>) -> Tree<'src> {
    if builder.pending_len() != 1 {
        builder.wrap(0, NodeKindId(0));
    }
    builder.finish_top()
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::arena::Idx;
    use crate::cst::format_sexpr;
    use crate::hir::{Hir, TokenChannel};
    use crate::plan::{
        DecisionKind, EngineKind, EnginePlan, LexPlan, LexTerminalInfo, LlArm, LlDecision, LlOp,
        LlRulePlan, LookaheadSym, ModeDfa, PredictivePlan,
    };
    use crate::schema::{NodeKindInfo, NodeOrigin, Schema, TreePlan};
    use crate::span::{MemorySourceProvider, SourceMap};

    const FULL_PREC_GRAMMAR: &str = r#"
use std.ascii.IDENT
use std.num.UINT
use std.ws.WHITESPACE
use std.comment.C_BLOCK

skip WHITESPACE
trivia C_BLOCK

start expr = UINT                               -> Int
           | IDENT                              -> Var
           | "(" inner:expr ")"                 -> Paren
           > postfix
             callee:expr "(" (args:expr ("," args:expr)*)? ")" -> Call
           | arr:expr "[" idx:expr "]"          -> Index
           > right
             lhs:expr "^" rhs:expr              -> Pow
           > prefix
             "-" operand:expr                   -> Neg
           > left
             lhs:expr "*" rhs:expr              -> Mul
           | lhs:expr "/" rhs:expr              -> Div
           > left
             lhs:expr "+" rhs:expr              -> Add
           | lhs:expr "-" rhs:expr              -> Sub
           > nonassoc
             lhs:expr "<" rhs:expr              -> Lt
           | lhs:expr "<=" rhs:expr             -> Le
           > right
             cond:expr "?" then_val:expr ":" else_val:expr -> Ternary
"#;

    const STMT_PREC_GRAMMAR: &str = r#"
use std.ascii.IDENT
use std.num.UINT
use std.ws.WHITESPACE
use std.comment.C_BLOCK

skip WHITESPACE
trivia C_BLOCK

start program = stmts:stmt*

stmt = "let" name:IDENT "=" value:expr ";" -> Let
     | value:expr ";"                     -> Expr

expr = UINT                               -> Int
     | IDENT                              -> Var
     | "(" inner:expr ")"                 -> Paren
     > postfix
       callee:expr "(" (args:expr ("," args:expr)*)? ")" -> Call
     | arr:expr "[" idx:expr "]"          -> Index
     > right
       lhs:expr "^" rhs:expr              -> Pow
     > prefix
       "-" operand:expr                   -> Neg
     > left
       lhs:expr "*" rhs:expr              -> Mul
     | lhs:expr "/" rhs:expr              -> Div
     > left
       lhs:expr "+" rhs:expr              -> Add
     | lhs:expr "-" rhs:expr              -> Sub
     > nonassoc
       lhs:expr "<" rhs:expr              -> Lt
     | lhs:expr "<=" rhs:expr             -> Le
     > right
       cond:expr "?" then_val:expr ":" else_val:expr -> Ternary
"#;

    fn compile_pair(grammar_src: &str) -> (CompiledGrammar, CompiledGrammar) {
        let provider = MemorySourceProvider::new();
        let ll =
            crate::compile_source("test", "test.ehwaz", grammar_src, EngineKind::Ll, &provider)
                .unwrap_or_else(|(sm, d)| {
                    panic!("LL compile failed:\n{}", d.render_human(&sm, false))
                });
        let lr = crate::compile_source(
            "test",
            "test.ehwaz",
            grammar_src,
            EngineKind::Lalr,
            &provider,
        )
        .unwrap_or_else(|(sm, d)| panic!("LALR compile failed:\n{}", d.render_human(&sm, false)));
        (ll, lr)
    }

    fn assert_both_equal(ll: &CompiledGrammar, lr: &CompiledGrammar, input: &str) -> String {
        let ll_tree = parse(ll, input).unwrap_or_else(|e| panic!("LL failed on `{input}`: {e}"));
        let lr_tree = parse(lr, input).unwrap_or_else(|e| panic!("LR failed on `{input}`: {e}"));
        let ll_sexpr = format_sexpr(&ll_tree, &ll.hir, &ll.schema);
        let lr_sexpr = format_sexpr(&lr_tree, &lr.hir, &lr.schema);
        assert_eq!(
            ll_sexpr, lr_sexpr,
            "LL vs LR CST mismatch for input `{input}`"
        );
        ll_sexpr
    }

    fn assert_both_reject(
        ll: &CompiledGrammar,
        lr: &CompiledGrammar,
        input: &str,
    ) -> (ParseError, ParseError) {
        let ll_err = parse(ll, input).expect_err(&format!("LL should reject `{input}`"));
        let lr_err = parse(lr, input).expect_err(&format!("LR should reject `{input}`"));
        (ll_err, lr_err)
    }

    #[test]
    fn ll_and_lalr_conformance_on_full_precedence_grammar() {
        let (ll, lr) = compile_pair(FULL_PREC_GRAMMAR);

        let add_mul = assert_both_equal(&ll, &lr, "2+3*4");
        assert_eq!(
            add_mul,
            "(ExprAdd lhs=(ExprInt \"2\") \"+\" rhs=(ExprMul lhs=(ExprInt \"3\") \"*\" rhs=(ExprInt \"4\")))"
        );

        let mul_add = assert_both_equal(&ll, &lr, "2*3+4");
        assert_eq!(
            mul_add,
            "(ExprAdd lhs=(ExprMul lhs=(ExprInt \"2\") \"*\" rhs=(ExprInt \"3\")) \"+\" rhs=(ExprInt \"4\"))"
        );

        let sub_left = assert_both_equal(&ll, &lr, "2-3-4");
        assert_eq!(
            sub_left,
            "(ExprSub lhs=(ExprSub lhs=(ExprInt \"2\") \"-\" rhs=(ExprInt \"3\")) \"-\" rhs=(ExprInt \"4\"))"
        );

        let pow_right = assert_both_equal(&ll, &lr, "2^3^4");
        assert_eq!(
            pow_right,
            "(ExprPow lhs=(ExprInt \"2\") \"^\" rhs=(ExprPow lhs=(ExprInt \"3\") \"^\" rhs=(ExprInt \"4\")))"
        );

        let neg_pow = assert_both_equal(&ll, &lr, "-2^2");
        assert_eq!(
            neg_pow,
            "(ExprNeg \"-\" operand=(ExprPow lhs=(ExprInt \"2\") \"^\" rhs=(ExprInt \"2\")))"
        );

        let pow_neg = assert_both_equal(&ll, &lr, "2^-3");
        assert_eq!(
            pow_neg,
            "(ExprPow lhs=(ExprInt \"2\") \"^\" rhs=(ExprNeg \"-\" operand=(ExprInt \"3\")))"
        );

        let neg_pow_neg_pow = assert_both_equal(&ll, &lr, "-2^-3^4");
        assert_eq!(
            neg_pow_neg_pow,
            "(ExprNeg \"-\" operand=(ExprPow lhs=(ExprInt \"2\") \"^\" rhs=(ExprNeg \"-\" operand=(ExprPow lhs=(ExprInt \"3\") \"^\" rhs=(ExprInt \"4\")))))"
        );

        let paren_lt = assert_both_equal(&ll, &lr, "(a<b)<c");
        assert_eq!(
            paren_lt,
            "(ExprLt lhs=(ExprParen \"(\" inner=(ExprLt lhs=(ExprVar \"a\") \"<\" rhs=(ExprVar \"b\")) \")\") \"<\" rhs=(ExprVar \"c\"))"
        );

        let (ll_nonassoc1, _lr_nonassoc1) = assert_both_reject(&ll, &lr, "a<b<c");
        assert_eq!(ll_nonassoc1.code, "E_PARSE_NONASSOC");

        let (ll_nonassoc2, _lr_nonassoc2) = assert_both_reject(&ll, &lr, "a<b<=c");
        assert_eq!(ll_nonassoc2.code, "E_PARSE_NONASSOC");

        let call_chain = assert_both_equal(&ll, &lr, "f()()");
        assert_eq!(
            call_chain,
            "(ExprCall callee=(ExprCall callee=(ExprVar \"f\") \"(\" \")\") \"(\" \")\")"
        );

        let call_index = assert_both_equal(&ll, &lr, "f(a,b)[i]");
        assert_eq!(
            call_index,
            "(ExprIndex arr=(ExprCall callee=(ExprVar \"f\") \"(\" args=(ExprVar \"a\") \",\" args=(ExprVar \"b\") \")\") \"[\" idx=(ExprVar \"i\") \"]\")"
        );

        let ternary = assert_both_equal(&ll, &lr, "a?b:c?d:e");
        assert_eq!(
            ternary,
            "(ExprTernary cond=(ExprVar \"a\") \"?\" then_val=(ExprVar \"b\") \":\" else_val=(ExprTernary cond=(ExprVar \"c\") \"?\" then_val=(ExprVar \"d\") \":\" else_val=(ExprVar \"e\")))"
        );

        let two_minus_three = assert_both_equal(&ll, &lr, "2-3");
        assert_eq!(
            two_minus_three,
            "(ExprSub lhs=(ExprInt \"2\") \"-\" rhs=(ExprInt \"3\"))"
        );

        // Additional cross-engine conformance checks
        assert_both_equal(&ll, &lr, "2^-3*4");
        assert_both_equal(&ll, &lr, "a<b?c<d:e<f");
        assert_both_equal(&ll, &lr, "f(1+2,g(3))[a?0:1]");
    }

    #[test]
    fn keyword_let_vs_ident_letter_and_trivia_channels() {
        let (ll, lr) = compile_pair(STMT_PREC_GRAMMAR);

        let input = "/* c1 */ let x = 2-3; /* c2 */ letter;";
        let sexpr = assert_both_equal(&ll, &lr, input);
        assert_eq!(
            sexpr,
            "(Program stmts=(StmtLet \"let\" name=\"x\" \"=\" value=(ExprSub lhs=(ExprInt \"2\") \"-\" rhs=(ExprInt \"3\")) \";\") stmts=(StmtExpr value=(ExprVar \"letter\") \";\"))"
        );

        // Verify trivia is retained in Tree::tokens / Tree::trivia_mask while Skip whitespace is dropped.
        for compiled in [&ll, &lr] {
            let tree = crate::parse_source(compiled, input).expect("should parse");
            assert_eq!(
                tree.trivia_mask,
                vec![
                    true,  // /* c1 */
                    false, // let
                    false, // x
                    false, // =
                    false, // 2
                    false, // -
                    false, // 3
                    false, // ;
                    true,  // /* c2 */
                    false, // letter
                    false, // ;
                ]
            );
            assert_eq!(tree.token_text(0), "/* c1 */");
            assert_eq!(tree.token_text(1), "let");
            assert_eq!(tree.token_text(8), "/* c2 */");
            assert_eq!(tree.token_text(9), "letter");
        }
    }

    #[test]
    fn strict_errors_and_utf8_emoji_span_line_col() {
        let (ll, lr) = compile_pair(FULL_PREC_GRAMMAR);

        let (ll_err, lr_err) = assert_both_reject(&ll, &lr, "1 + * 2");
        assert_eq!(ll_err.code, "E_PARSE_UNEXPECTED");
        assert_eq!(lr_err.code, "E_PARSE_UNEXPECTED");
        assert_eq!((ll_err.start, ll_err.end), (4, 5));
        assert_eq!((lr_err.start, lr_err.end), (4, 5));
        assert_eq!(ll_err.found.as_deref(), Some("*"));
        assert_eq!(lr_err.found.as_deref(), Some("*"));
        assert_eq!(ll_err.line_col("1 + * 2"), (1, 5));
        assert_eq!(lr_err.line_col("1 + * 2"), (1, 5));
        assert!(!ll_err.expected.is_empty());
        assert!(!lr_err.expected.is_empty());
        assert!(!ll_err.rules.is_empty());
        assert!(!lr_err.rules.is_empty());

        for compiled in [&ll, &lr] {
            let err = parse(compiled, "1 + 🚀").expect_err("emoji should fail lexing");
            assert_eq!(err.code, "E_LEX_UNEXPECTED");
            assert_eq!(err.start, 4);
            assert_eq!(err.end, 8);
            assert!("1 + 🚀".is_char_boundary(err.start as usize));
            assert!("1 + 🚀".is_char_boundary(err.end as usize));
            assert_eq!(err.found.as_deref(), Some("🚀"));
            assert_eq!(err.line_col("1 + 🚀"), (1, 5));

            let err_nl = parse(compiled, "1 +\n🚀").expect_err("emoji on line 2");
            assert_eq!(err_nl.code, "E_LEX_UNEXPECTED");
            assert_eq!((err_nl.start, err_nl.end), (4, 8));
            assert_eq!(err_nl.line_col("1 +\n🚀"), (2, 1));
        }
    }

    #[test]
    fn recovering_parse_handles_malformed_inputs_without_panicking() {
        let (ll, lr) = compile_pair(FULL_PREC_GRAMMAR);

        let cases = [
            "",
            "1 + * 2",
            "1 + 🚀",
            "🚀",
            "1 2",
            "(1 + 2",
            ") 1 + 2",
            "1 +",
            "a < b < c",
            "a < b <= c",
            "a ? : b",
            "f(a, , b)",
            "/* kept */ 1 + * 2 /* tail */",
        ];

        for compiled in [&ll, &lr] {
            for input in cases {
                let report =
                    crate::parse_source_recovering(compiled, input, RecoveryOptions::default());
                assert!(
                    !report.errors.is_empty(),
                    "expected errors for malformed `{input}`"
                );
                // Tree must be structurally valid and format without panic.
                let sexpr = format_sexpr(&report.tree, &compiled.hir, &compiled.schema);
                assert!(sexpr.starts_with('(') && sexpr.ends_with(')'));
                assert!(sexpr.contains("Error"));
                for err in &report.errors {
                    let (line, col) = err.line_col(input);
                    assert!(line >= 1 && col >= 1);
                }
            }

            // Trivia is retained on recovery too.
            let triv_report = parse_recovering(
                compiled,
                "/* kept */ 1 + * 2 /* tail */",
                RecoveryOptions::default(),
            );
            assert_eq!(triv_report.tree.token_text(0), "/* kept */");
            assert_eq!(triv_report.tree.trivia_mask.first().copied(), Some(true));
            assert_eq!(triv_report.tree.trivia_mask.last().copied(), Some(true));
        }

        // max_errors = 0 suppresses recording errors (matching generated Rust), while non-zero bounds are respected.
        for compiled in [&ll, &lr] {
            let r0 = parse_recovering(compiled, "🚀 @ # $", RecoveryOptions { max_errors: 0 });
            assert!(r0.errors.is_empty(), "expected 0 errors when max_errors=0");

            let r2 = parse_recovering(compiled, "🚀 @ # $", RecoveryOptions { max_errors: 2 });
            assert_eq!(r2.errors.len(), 2);

            let r1_mix = parse_recovering(compiled, "1 + 🚀", RecoveryOptions { max_errors: 1 });
            assert_eq!(r1_mix.errors.len(), 1);
            assert_eq!(r1_mix.errors[0].code, "E_LEX_UNEXPECTED");
        }
    }

    #[test]
    fn ll_k2_short_eof_tuples_and_empty_choice_fallback() {
        // Test LL(2) grammar where short tuple `[IDENT, Eof]` and `[Eof]` must match!
        let src = r#"
use std.ascii.IDENT
use std.ws.WHITESPACE
skip WHITESPACE

start entry = ("a" "b") | ("a" "c") | "d"?
"#;
        let provider = MemorySourceProvider::new();
        let ll = crate::compile_source("ll2", "ll2.ehwaz", src, EngineKind::Ll, &provider)
            .expect("LL(2) compiles");
        let lr = crate::compile_source("ll2", "ll2.ehwaz", src, EngineKind::Lalr, &provider)
            .expect("LALR compiles");

        for input in ["", "a b", "a c", "d"] {
            assert_both_equal(&ll, &lr, input);
        }

        // Colliding prefix `"a"` expands to k=2 (`["a", "b"]` / `["a", "c"]`), so `"a d"`
        // fails at the choice (`E_PARSE_UNEXPECTED`), whereas non-colliding `"d"` dispatches
        // at k=1 (avoiding Cartesian blowup) and rejects `"d d"` / `"a b d"` at EOF.
        let ll2_err = parse(&ll, "a d").expect_err("LL(2) choice must fail on `a d`");
        assert_eq!(ll2_err.code, "E_PARSE_UNEXPECTED");
        let dd_err = parse(&ll, "d d").expect_err("trailing token must fail on `d d`");
        assert_eq!(dd_err.code, "E_PARSE_TRAILING");
        let trail = parse(&ll, "a b d").expect_err("trailing token must fail");
        assert_eq!(trail.code, "E_PARSE_TRAILING");
        assert_eq!(trail.expected, vec!["EOF".to_string()]);

        // Direct unit test for Choice arm having an empty tuple `[]` fallback alongside non-empty tuple `[Term(a)]`.
        let mut hir = Hir::new("empty_arm", SourceMap::new());
        let term_a = hir.terminals.alloc_with(|id| crate::hir::Terminal {
            id,
            name: "A".to_string(),
            display: "\"a\"".to_string(),
            kind: crate::hir::TerminalKind::Literal("a".to_string()),
            priority: 100,
            channel: TokenChannel::Normal,
            anonymous: false,
            span: crate::span::Span::dummy(),
        });
        let r_start = crate::arena::RuleId::from_index(0);
        let dummy_expr = hir.exprs.alloc(crate::hir::Expr {
            kind: crate::hir::ExprKind::Empty,
            span: crate::span::Span::dummy(),
        });
        hir.rules.alloc(crate::hir::Rule {
            id: r_start,
            name: "entry".to_string(),
            visibility: crate::hir::RuleVisibility::Normal,
            body: crate::hir::RuleBody::Ebnf(dummy_expr),
            single_arm_disambig: crate::hir::ArmDisambig::default(),
            span: crate::span::Span::dummy(),
        });
        hir.start_rule = r_start;

        let mut schema = Schema::default();
        let nk_err = schema.node_kinds.alloc_with(|id| NodeKindInfo {
            id,
            name: "Error".to_string(),
            origin: NodeOrigin::Error,
        });
        assert_eq!(nk_err, NodeKindId(0));
        let nk_entry = schema.node_kinds.alloc_with(|id| NodeKindInfo {
            id,
            name: "Entry".to_string(),
            origin: NodeOrigin::Rule(r_start),
        });

        let lex_plan = crate::lex::compile_lex_plan(&hir).expect("lex compiles");
        let mut decisions = crate::arena::Arena::new();
        let dec_id = decisions.alloc(LlDecision {
            owner: r_start,
            k: 1,
            kind: DecisionKind::Alternative,
            arms: vec![vec![vec![]], vec![vec![LookaheadSym::Term(term_a)]]],
            expected_first: vec![LookaheadSym::Term(term_a)],
        });
        let mut rules = crate::arena::Arena::new();
        rules.alloc(Some(LlRulePlan {
            rule: r_start,
            node_kind: Some(nk_entry),
            body: vec![
                LlOp::StartNode(nk_entry),
                LlOp::Choice {
                    decision: dec_id,
                    arms: vec![
                        // Put empty tuple arm FIRST intentionally to verify non-empty arms are checked first!
                        LlArm {
                            lookahead: vec![vec![]],
                            ops: vec![],
                        },
                        LlArm {
                            lookahead: vec![vec![LookaheadSym::Term(term_a)]],
                            ops: vec![LlOp::Expect(term_a)],
                        },
                    ],
                },
                LlOp::FinishNode,
            ],
        }));

        let compiled = CompiledGrammar {
            name: "empty_arm".to_string(),
            hir,
            lex: lex_plan,
            schema,
            trees: TreePlan::default(),
            engine: EnginePlan::Predictive(PredictivePlan {
                start: r_start,
                max_k: 1,
                rules,
                decisions,
                pratt: crate::arena::Arena::new(),
            }),
            warnings: crate::Diagnostics::new(),
        };

        let t_a = parse(&compiled, "a").expect("should match non-empty tuple arm first");
        assert_eq!(
            format_sexpr(&t_a, &compiled.hir, &compiled.schema),
            "(Entry \"a\")"
        );
        let t_empty = parse(&compiled, "").expect("should fall back to empty tuple arm");
        assert_eq!(
            format_sexpr(&t_empty, &compiled.hir, &compiled.schema),
            "(Entry)"
        );
    }

    #[test]
    fn handles_non_utf8_boundary_offsets_safely() {
        // Construct a synthetic ModeDfa that accepts a single lead byte 0xF0 (mid-UTF-8 of "🚀")
        // so the subsequent scan starts at byte offset 1 (NOT a UTF-8 char boundary).
        let mut hir = Hir::new("utf8_edge", SourceMap::new());
        let tid = hir.terminals.alloc_with(|id| crate::hir::Terminal {
            id,
            name: "BYTE".to_string(),
            display: "BYTE".to_string(),
            kind: crate::hir::TerminalKind::Literal("x".to_string()),
            priority: 100,
            channel: TokenChannel::Normal,
            anonymous: false,
            span: crate::span::Span::dummy(),
        });
        let r_start = crate::arena::RuleId::from_index(0);
        let e = hir.exprs.alloc(crate::hir::Expr {
            kind: crate::hir::ExprKind::Term(tid),
            span: crate::span::Span::dummy(),
        });
        hir.rules.alloc(crate::hir::Rule {
            id: r_start,
            name: "entry".to_string(),
            visibility: crate::hir::RuleVisibility::Normal,
            body: crate::hir::RuleBody::Ebnf(e),
            single_arm_disambig: crate::hir::ArmDisambig::default(),
            span: crate::span::Span::dummy(),
        });
        hir.start_rule = r_start;

        let mut schema = Schema::default();
        schema.node_kinds.alloc_with(|id| NodeKindInfo {
            id,
            name: "Error".to_string(),
            origin: NodeOrigin::Error,
        });
        let nk_entry = schema.node_kinds.alloc_with(|id| NodeKindInfo {
            id,
            name: "Entry".to_string(),
            origin: NodeOrigin::Rule(r_start),
        });

        let mut classes = [0u8; 256];
        classes[0xF0] = 1;
        let dfa = ModeDfa {
            name: "DEFAULT".to_string(),
            eof_action: crate::plan::LexEofAction::None,
            classes,
            class_count: 2,
            start: 1,
            start_bof: 1,
            dead: 0,
            // state 0: [0, 0]; state 1: [0, 2]; state 2: [0, 0]
            transitions: vec![0, 0, 0, 2, 0, 0],
            accept: vec![0, 0, 1],
            outcomes: Vec::new(),
        };
        let lex_plan = LexPlan {
            modes: vec![dfa],
            start_mode: 0,
            terminals: vec![LexTerminalInfo {
                id: tid,
                name: "BYTE".to_string(),
                display: "BYTE".to_string(),
                channel: TokenChannel::Normal,
            }],
            eof_kind: 1,
        };

        let mut rules = crate::arena::Arena::new();
        rules.alloc(Some(LlRulePlan {
            rule: r_start,
            node_kind: Some(nk_entry),
            body: vec![
                LlOp::StartNode(nk_entry),
                LlOp::Expect(tid),
                LlOp::FinishNode,
            ],
        }));

        let compiled = CompiledGrammar {
            name: "utf8_edge".to_string(),
            hir,
            lex: lex_plan,
            schema,
            trees: TreePlan::default(),
            engine: EnginePlan::Predictive(PredictivePlan {
                start: r_start,
                max_k: 1,
                rules,
                decisions: crate::arena::Arena::new(),
                pratt: crate::arena::Arena::new(),
            }),
            warnings: crate::Diagnostics::new(),
        };

        let err = parse(&compiled, "🚀").expect_err("mid-UTF8 continuation fails");
        assert_eq!(err.code, "E_LEX_UNEXPECTED");
        assert_eq!(err.line_col("🚀"), (1, 1));

        let report = parse_recovering(&compiled, "🚀", RecoveryOptions::default());
        assert!(!report.errors.is_empty());
        let _ = format_sexpr(&report.tree, &compiled.hir, &compiled.schema);
    }

    #[test]
    fn stmt_recovery_recovers_missing_semicolon_and_bad_initializer() {
        let (ll, lr) = compile_pair(STMT_PREC_GRAMMAR);
        for compiled in [&ll, &lr] {
            let r1 = parse_recovering(compiled, "let x = ; let y = 2;", RecoveryOptions::default());
            assert_eq!(r1.errors.len(), 1, "unexpected errors: {:?}", r1.errors);
            let s1 = format_sexpr(&r1.tree, &compiled.hir, &compiled.schema);
            assert!(s1.contains("StmtLet"), "got: {s1}");
            assert!(s1.contains("Error"), "got: {s1}");
            assert!(s1.contains("\"y\""), "got: {s1}");

            let r2 = parse_recovering(compiled, "let = 1;", RecoveryOptions::default());
            assert_eq!(r2.errors.len(), 1, "unexpected errors: {:?}", r2.errors);
            let s2 = format_sexpr(&r2.tree, &compiled.hir, &compiled.schema);
            assert!(s2.contains("StmtLet"), "got: {s2}");
            assert!(s2.contains("Error"), "got: {s2}");
            assert!(s2.contains("\"1\""), "got: {s2}");

            let r3 = parse_recovering(compiled, "let x = 1 let y = 2;", RecoveryOptions::default());
            assert!(!r3.errors.is_empty());
            let s3 = format_sexpr(&r3.tree, &compiled.hir, &compiled.schema);
            assert!(s3.contains("Error"), "got: {s3}");
            assert!(s3.contains("\"y\""), "got: {s3}");
        }
    }

    #[test]
    fn repeat_conformance_plus_star_and_hir_bounded_repeat() {
        let rep_grammar = r#"
use std.ws.WHITESPACE
skip WHITESPACE

start seq = items:"a"+ tail:"b"*
"#;
        let (ll, lr) = compile_pair(rep_grammar);
        for input in ["a", "a a", "a a b b", "a b"] {
            assert_both_equal(&ll, &lr, input);
        }
        assert_both_reject(&ll, &lr, "");
        assert_both_reject(&ll, &lr, "b");

        for compiled in [&ll, &lr] {
            let r = parse_recovering(compiled, "b", RecoveryOptions::default());
            assert!(!r.errors.is_empty());
            let s = format_sexpr(&r.tree, &compiled.hir, &compiled.schema);
            assert!(s.contains("Error"), "got: {s}");
        }

        // Also exercise HIR bounded repeat `{min: 2, max: Some(3)}` on both LL and LR plans.
        let mut hir = crate::hir::lower_grammar(
            "bounded",
            "bounded.ehwaz",
            "use std.ws.WHITESPACE\nskip WHITESPACE\nstart seq = \"a\"+ \"b\"*\n",
            &MemorySourceProvider::new(),
        )
        .expect("lower");
        let seq_expr = match hir.rules[hir.start_rule].body {
            crate::hir::RuleBody::Ebnf(e) => e,
            _ => unreachable!(),
        };
        if let crate::hir::ExprKind::Seq(items) = &hir.exprs[seq_expr].kind {
            let rep_id = items[0];
            if let crate::hir::ExprKind::Repeat { min, max, .. } = &mut hir.exprs[rep_id].kind {
                *min = 2;
                *max = Some(3);
            }
        }
        let lex_plan = crate::lex::compile_lex_plan(&hir).expect("lex");
        let facts = crate::analysis::compute_facts(&hir);
        let (schema, trees) = crate::schema::infer_schema(&hir).expect("schema");
        let ll_analysis =
            crate::analysis::analyze_ll(&hir, &facts, crate::DEFAULT_MAX_K).expect("ll analysis");
        let ll_plan = crate::engine::ll::build_ll_plan(&hir, &facts, &ll_analysis, &schema, &trees)
            .expect("ll plan");
        let lr_plan = crate::engine::lr::build_lr_plan(&hir, &schema, &trees).expect("lr plan");

        let ll_compiled = CompiledGrammar {
            name: hir.name.clone(),
            hir: hir.clone(),
            lex: lex_plan.clone(),
            schema: schema.clone(),
            trees: trees.clone(),
            engine: EnginePlan::Predictive(ll_plan),
            warnings: crate::Diagnostics::new(),
        };
        let lr_compiled = CompiledGrammar {
            name: hir.name.clone(),
            hir,
            lex: lex_plan,
            schema,
            trees,
            engine: EnginePlan::Lr(lr_plan),
            warnings: crate::Diagnostics::new(),
        };

        for input in ["a a", "a a a", "a a b b", "a a a b"] {
            assert_both_equal(&ll_compiled, &lr_compiled, input);
        }
        assert_both_reject(&ll_compiled, &lr_compiled, "a");
        assert_both_reject(&ll_compiled, &lr_compiled, "a a a a");

        for compiled in [&ll_compiled, &lr_compiled] {
            let r = parse_recovering(compiled, "a", RecoveryOptions::default());
            assert!(!r.errors.is_empty());
            let s = format_sexpr(&r.tree, &compiled.hir, &compiled.schema);
            assert!(s.contains("Error"), "got: {s}");
        }
    }
}
