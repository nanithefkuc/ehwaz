//! Generate a C parser with --target rust and --engine glr or packrat on a
//! branch supporting parse_with for that engine. From the repository root:
//! EHWAZ_PARSER=/absolute/path/to/parser.rs rustc --edition 2024 -O bench/direct_reducer.rs -o /tmp/direct
//! /tmp/direct check < paths.txt
//! /tmp/direct plain < paths.txt   # also: compact, reserve, both
//! Input: one preprocessed source path per line. Only parsing, AST construction
//! and destruction are timed. GLR uses bounded lookahead in every mode.

mod parser {
    include!(env!("EHWAZ_PARSER"));
}

use parser::{Edge, FieldId, NodeKind, ParseError, Reducer, Span, Token, Tree, parse, parse_with};
use std::{env, fs, hint::black_box, io, time::Instant};

struct Item {
    kind: NodeKind,
    span: Span,
    first: u32,
    len: u32,
}

// For an unlabelled unary child, `first` holds its ID instead of a link offset.
const SINGLE: u32 = u32::MAX;

struct Ast {
    items: Vec<Item>,
    links: Vec<(FieldId, u32)>,
    root: u32,
}

// Append-only even for speculative matches: a memo hit can reuse a child
// after it has already been passed to a different parent.
struct Build<const COMPACT: bool, const RESERVE: bool>(Ast);

impl<const COMPACT: bool, const RESERVE: bool> Reducer for Build<COMPACT, RESERVE> {
    type Output<'s> = Ast;
    const LOOKAHEAD: bool = true;

    fn new(n: usize) -> Self {
        Self(Ast {
            items: Vec::with_capacity(n * (1 + RESERVE as usize) + 16),
            links: Vec::with_capacity(if COMPACT { n / 2 + 16 } else { n + 16 }),
            root: 0,
        })
    }

    #[inline]
    fn reduce(&mut self, _: &str, tokens: &[Token], kind: NodeKind, rhs: &[Edge]) -> u32 {
        let ast = &mut self.0;
        let id = ast.items.len() as u32;
        if COMPACT
            && let [edge] = rhs
            && edge.child.is_node()
            && edge.field.is_none()
        {
            let child = edge.child.index();
            ast.items.push(Item {
                kind,
                span: ast.items[child].span,
                first: child as u32,
                len: SINGLE,
            });
            return id;
        }
        let first = ast.links.len() as u32;
        let (mut start, mut end) = (u32::MAX, 0);
        for edge in rhs {
            let i = edge.child.index();
            let span = if edge.child.is_node() {
                ast.links.push((edge.field, i as u32));
                ast.items[i].span
            } else {
                tokens[i].span()
            };
            if span.end != 0 {
                start = start.min(span.start);
                end = end.max(span.end);
            }
        }
        ast.items.push(Item {
            kind,
            span: Span::new(start.min(end), end),
            first,
            len: ast.links.len() as u32 - first,
        });
        id
    }

    fn finish(mut self, _: &str, _: Vec<Token>, _: Vec<bool>, root: u32) -> Ast {
        self.0.root = root;
        self.0
    }
}

impl Ast {
    fn verify(&self, tree: &Tree) {
        assert_eq!((self.items.len(), self.root), (tree.nodes.len(), tree.root));
        for (i, item) in self.items.iter().enumerate() {
            let node = tree.node(i as u32);
            assert_eq!((item.kind, item.span), (node.kind, node.span));
            let mut children = tree
                .node_edges(i as u32)
                .iter()
                .filter(|e| e.child.is_node());
            if item.len == SINGLE {
                let edge = children.next().unwrap();
                assert!(edge.field.is_none());
                assert_eq!(edge.child.index(), item.first as usize);
            } else {
                let start = item.first as usize;
                for &link in &self.links[start..start + item.len as usize] {
                    let edge = children.next().unwrap();
                    assert_eq!(link, (edge.field, edge.child.index() as u32));
                }
            }
            assert!(children.next().is_none());
        }
    }
}

fn run(mode: &str, source: &str) -> Result<Ast, ParseError> {
    match mode {
        "plain" => parse_with::<Build<false, false>>(source),
        "reserve" => parse_with::<Build<false, true>>(source),
        "compact" => parse_with::<Build<true, false>>(source),
        "both" => parse_with::<Build<true, true>>(source),
        _ => unreachable!(),
    }
}

fn main() -> io::Result<()> {
    let modes = ["plain", "reserve", "compact", "both"];
    let mode = env::args().nth(1).unwrap_or_else(|| "check".into());
    assert!(
        mode == "check" || modes.contains(&mode.as_str()),
        "expected check, plain, reserve, compact or both"
    );
    let mut inputs = Vec::new();
    let (mut files, mut rejected) = (0, 0);
    for path in io::stdin().lines() {
        let path = path?;
        let source = fs::read_to_string(&path)?;
        files += 1;
        if mode == "check" {
            let reference = parse(&source);
            rejected += usize::from(reference.is_err());
            for candidate in modes {
                match (&reference, run(candidate, &source)) {
                    (Ok(parsed), Ok(ast)) => ast.verify(parsed.tree()),
                    (Err(x), Err(y)) => assert_eq!(x, &y, "{path}: {candidate}"),
                    _ => panic!("{path}: {candidate} acceptance differs from CST"),
                }
            }
        } else {
            inputs.push(source);
        }
    }
    assert!(files > 0, "expected source paths on stdin");
    if mode != "check" {
        let start = Instant::now();
        for source in &inputs {
            rejected += usize::from(black_box(run(&mode, black_box(source))).is_err());
        }
        print!("{:.3} ms, ", start.elapsed().as_secs_f64() * 1000.0);
    }
    println!("{mode}: {files} files, {rejected} rejected");
    Ok(())
}
