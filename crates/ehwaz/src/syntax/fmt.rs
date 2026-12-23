use crate::arena::{FileId, Idx};
use crate::diagnostic::Diagnostics;
use crate::syntax::ast::{
    Arm, ArmDisambigAst, ChannelDecl, ChannelKind, ChannelTarget, Comment, CommentKind,
    CountExprAst, EofActionAst, EofDecl, ExtentDir, FallbackTargetAst, GrammarFile, Item,
    LexActionAst, MatchTrimAst, ModeDecl, ModeItem, ModeTransitionAst, PrecTier, RepeatKind,
    RuleBody, RuleDecl, SurfaceExpr, TerminalDecl, TerminalValue, TierFixity, UseDecl, UseTarget,
};
use std::fmt::Write;

const MAX_ALIGN_GAP: usize = 24;
const MAX_ALIGN_COL: usize = 48;

pub fn format(source: &str, width: usize) -> Result<String, Diagnostics> {
    let grammar = crate::syntax::parse_grammar(FileId::from_index(0), source)?;
    let width = width.max(20);
    let mut formatter = Formatter::new(source, width, &grammar);
    formatter.format_file(&grammar);
    Ok(formatter.out)
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum ItemGroup {
    Use,
    Channel,
    Terminal,
    Mode,
    Rule,
}

impl ItemGroup {
    fn of(item: &Item) -> Self {
        match item {
            Item::Use(_) => ItemGroup::Use,
            Item::Channel(_) | Item::Eof(_) => ItemGroup::Channel,
            Item::Terminal(_) => ItemGroup::Terminal,
            Item::Mode(_) => ItemGroup::Mode,
            Item::Rule(_) => ItemGroup::Rule,
        }
    }
}

struct Formatter<'a> {
    source: &'a str,
    width: usize,
    comments: &'a [Comment],
    next_comment: usize,
    out: String,
    col: usize,
}

impl<'a> Formatter<'a> {
    fn new(source: &'a str, width: usize, grammar: &'a GrammarFile) -> Self {
        Self {
            source,
            width,
            comments: &grammar.comments,
            next_comment: 0,
            out: String::with_capacity(source.len()),
            col: 0,
        }
    }

    fn push_str(&mut self, s: &str) {
        self.out.push_str(s);
        if let Some(last_nl) = s.rfind('\n') {
            self.col = s[last_nl + 1..].chars().count();
        } else {
            self.col += s.chars().count();
        }
    }

    fn push_char(&mut self, ch: char) {
        self.out.push(ch);
        if ch == '\n' {
            self.col = 0;
        } else {
            self.col += 1;
        }
    }

    fn push_spaces(&mut self, count: usize) {
        for _ in 0..count {
            self.out.push(' ');
        }
        self.col += count;
    }

    fn newline(&mut self) {
        self.out.push('\n');
        self.col = 0;
    }

    fn slice(&self, start: u32, end: u32) -> &str {
        let s = (start as usize).min(self.source.len());
        let e = (end as usize).clamp(s, self.source.len());
        &self.source[s..e]
    }

    fn has_newline_between(&self, a: u32, b: u32) -> bool {
        self.slice(a, b).contains('\n')
    }

    fn has_blank_line_between(&self, a: u32, b: u32) -> bool {
        let mut nl_count = 0usize;
        for byte in self.slice(a, b).bytes() {
            if byte == b'\n' {
                nl_count += 1;
                if nl_count >= 2 {
                    return true;
                }
            }
        }
        false
    }

    fn slice_contains(&self, a: u32, b: u32, ch: char) -> bool {
        self.slice(a, b).contains(ch)
    }

    fn emit_trailing_comments(&mut self, after_byte: u32, stop_before: u32) -> u32 {
        let mut end = after_byte;
        while let Some(c) = self.comments.get(self.next_comment) {
            if c.span.start >= stop_before {
                break;
            }
            if self.has_newline_between(end, c.span.start) {
                break;
            }
            self.push_char(' ');
            self.push_str(&c.text);
            end = c.span.end;
            self.next_comment += 1;
            if c.kind == CommentKind::Line {
                break;
            }
        }
        end
    }

    fn emit_top_level_comments_before(
        &mut self,
        target_start: u32,
        prev_end: &mut u32,
        has_emitted: &mut bool,
        prev_was_comment_kind: &mut Option<CommentKind>,
    ) {
        while let Some(c) = self.comments.get(self.next_comment) {
            if c.span.end > target_start {
                break;
            }
            if *has_emitted {
                let blank = self.has_blank_line_between(*prev_end, c.span.start);
                let nl = self.has_newline_between(*prev_end, c.span.start);
                if blank {
                    self.newline();
                    self.newline();
                } else if nl || *prev_was_comment_kind == Some(CommentKind::Line) {
                    self.newline();
                } else if prev_was_comment_kind.is_some() {
                    self.push_char(' ');
                } else {
                    self.newline();
                }
            }
            self.push_str(&c.text);
            *prev_end = c.span.end;
            *has_emitted = true;
            *prev_was_comment_kind = Some(c.kind);
            self.next_comment += 1;
        }
    }

    fn emit_item_separator(
        &mut self,
        target_start: u32,
        prev_end: u32,
        has_emitted: bool,
        prev_was_comment_kind: Option<CommentKind>,
        prev_group: Option<ItemGroup>,
        cur_group: ItemGroup,
    ) {
        if !has_emitted {
            return;
        }
        if prev_was_comment_kind.is_some() {
            if self.has_blank_line_between(prev_end, target_start) {
                self.newline();
                self.newline();
            } else {
                self.newline();
            }
            return;
        }
        let force_blank = prev_group == Some(ItemGroup::Rule)
            || cur_group == ItemGroup::Rule
            || prev_group == Some(ItemGroup::Mode)
            || cur_group == ItemGroup::Mode
            || prev_group != Some(cur_group);
        if force_blank || self.has_blank_line_between(prev_end, target_start) {
            self.newline();
            self.newline();
        } else {
            self.newline();
        }
    }

    fn format_file(&mut self, grammar: &GrammarFile) {
        let items = &grammar.items;
        let mut idx = 0usize;
        let mut prev_end = 0u32;
        let mut has_emitted = false;
        let mut prev_comment_kind: Option<CommentKind> = None;
        let mut prev_group: Option<ItemGroup> = None;

        while idx < items.len() {
            let item = &items[idx];
            let item_start = item_span(item).start;

            self.emit_top_level_comments_before(
                item_start,
                &mut prev_end,
                &mut has_emitted,
                &mut prev_comment_kind,
            );

            let cur_group = ItemGroup::of(item);
            self.emit_item_separator(
                item_start,
                prev_end,
                has_emitted,
                prev_comment_kind,
                prev_group,
                cur_group,
            );

            if let Item::Terminal(_) = item {
                // Collect contiguous terminal block (split only on blank lines).
                let block_start = idx;
                let mut block_end = idx + 1;
                while block_end < items.len() {
                    let Item::Terminal(_) = &items[block_end] else {
                        break;
                    };
                    let a_end = item_span(&items[block_end - 1]).end;
                    let b_start = item_span(&items[block_end]).start;
                    if self.has_blank_line_between(a_end, b_start) {
                        break;
                    }
                    block_end += 1;
                }

                let max_lhs = items[block_start..block_end]
                    .iter()
                    .map(|it| match it {
                        Item::Terminal(t) => terminal_lhs_len(t),
                        _ => 0,
                    })
                    .max()
                    .unwrap_or(0)
                    .min(40);

                for (offset, it) in items[block_start..block_end].iter().enumerate() {
                    let Item::Terminal(term) = it else {
                        unreachable!();
                    };
                    if offset > 0 {
                        self.emit_top_level_comments_before(
                            term.span.start,
                            &mut prev_end,
                            &mut has_emitted,
                            &mut prev_comment_kind,
                        );
                        self.newline();
                    }
                    self.format_terminal(term, max_lhs);
                    let next_limit = items
                        .get(block_start + offset + 1)
                        .map_or(u32::MAX, |n| item_span(n).start);
                    prev_end = self.emit_trailing_comments(term.span.end, next_limit);
                    has_emitted = true;
                    prev_comment_kind = None;
                    prev_group = Some(ItemGroup::Terminal);
                }

                idx = block_end;
                continue;
            }

            let next_limit = items.get(idx + 1).map_or(u32::MAX, |n| item_span(n).start);
            match item {
                Item::Use(u) => self.format_use(u),
                Item::Channel(c) => self.format_channel(c),
                Item::Eof(e) => self.format_eof(e),
                Item::Mode(m) => self.format_mode(m),
                Item::Rule(r) => self.format_rule(r),
                Item::Terminal(_) => unreachable!(),
            }
            prev_end = self.emit_trailing_comments(item_span(item).end, next_limit);
            has_emitted = true;
            prev_comment_kind = None;
            prev_group = Some(cur_group);
            idx += 1;
        }

        // Flush trailing file comments.
        self.emit_top_level_comments_before(
            u32::MAX,
            &mut prev_end,
            &mut has_emitted,
            &mut prev_comment_kind,
        );

        if has_emitted && !self.out.ends_with('\n') {
            self.newline();
        }
    }

    fn emit_inline_comments_before(&mut self, limit: u32) {
        while let Some(c) = self.comments.get(self.next_comment) {
            if c.span.end > limit {
                break;
            }
            self.push_str(&c.text);
            if c.kind == CommentKind::Line {
                self.newline();
            } else {
                self.push_char(' ');
            }
            self.next_comment += 1;
        }
    }

    fn format_use(&mut self, decl: &UseDecl) {
        self.push_str("use ");
        match &decl.target {
            UseTarget::File { path, path_span } => {
                self.emit_inline_comments_before(path_span.start);
                self.push_str(&format_string_literal(path));
            }
            UseTarget::Module { prefix, names } => {
                let mut prefix_str = String::new();
                for (i, seg) in prefix.iter().enumerate() {
                    if i > 0 {
                        prefix_str.push('.');
                    }
                    prefix_str.push_str(&seg.name);
                }
                if names.len() == 1 {
                    let single = format!("{prefix_str}.{}", names[0].name);
                    if !self.has_comments_in(decl.span.start, decl.span.end) {
                        self.push_str(&single);
                        return;
                    }
                    for seg in prefix {
                        self.emit_inline_comments_before(seg.span.start);
                        self.push_str(&seg.name);
                        self.push_char('.');
                    }
                    self.emit_inline_comments_before(names[0].span.start);
                    self.push_str(&names[0].name);
                } else {
                    let single_names: Vec<&str> = names.iter().map(|n| n.name.as_str()).collect();
                    let single = format!("{prefix_str}.{{{}}}", single_names.join(", "));
                    if !self.has_comments_in(decl.span.start, decl.span.end)
                        && self.col + single.chars().count() <= self.width
                    {
                        self.push_str(&single);
                    } else {
                        for seg in prefix {
                            self.emit_inline_comments_before(seg.span.start);
                            self.push_str(&seg.name);
                            self.push_char('.');
                        }
                        self.push_str("{\n");
                        for (i, name) in names.iter().enumerate() {
                            self.emit_indented_comments_before(name.span.start, 4);
                            self.push_spaces(4);
                            self.push_str(&name.name);
                            self.push_char(',');
                            let next_lim = names.get(i + 1).map_or(decl.span.end, |n| n.span.start);
                            let _ = self.emit_trailing_comments(name.span.end, next_lim);
                            self.newline();
                        }
                        self.emit_indented_comments_before(decl.span.end, 4);
                        self.push_char('}');
                    }
                }
            }
        }
    }

    fn format_channel(&mut self, decl: &ChannelDecl) {
        let kw = match decl.kind {
            ChannelKind::Skip => "skip",
            ChannelKind::Trivia => "trivia",
        };
        self.push_str(kw);
        self.push_char(' ');

        let target_texts: Vec<String> = decl
            .targets
            .iter()
            .map(|t| match t {
                ChannelTarget::Ident(id) => id.name.clone(),
                ChannelTarget::Literal {
                    value,
                    case_insensitive,
                    ..
                } => format_string_literal_ci(value, *case_insensitive),
                ChannelTarget::Regex { pattern, flags, .. } => format!("/{pattern}/{flags}"),
            })
            .collect();

        let action_str = decl.action.as_ref().map(format_lex_action);
        let single = match &action_str {
            Some(act) => format!("{} -> {act}", target_texts.join(", ")),
            None => target_texts.join(", "),
        };
        if !self.has_comments_in(decl.span.start, decl.span.end)
            && self.col + single.chars().count() <= self.width
        {
            self.push_str(&single);
            return;
        }

        let start_col = self.col;
        for (i, (target, text)) in decl.targets.iter().zip(target_texts.iter()).enumerate() {
            let t_span = match target {
                ChannelTarget::Ident(id) => id.span,
                ChannelTarget::Literal { span, .. } | ChannelTarget::Regex { span, .. } => *span,
            };
            self.emit_inline_comments_before(t_span.start);
            if i > 0 {
                let extra = text.chars().count() + usize::from(i + 1 < decl.targets.len());
                if self.col + 1 + extra > self.width {
                    self.newline();
                    self.push_spaces(start_col);
                } else {
                    self.push_char(' ');
                }
            }
            self.push_str(text);
            if i + 1 < decl.targets.len() {
                self.push_char(',');
            }
        }
        if let Some(act) = action_str {
            self.push_str(" -> ");
            self.push_str(&act);
        }
    }

    fn format_eof(&mut self, decl: &EofDecl) {
        self.format_eof_action(&decl.action);
    }

    fn format_eof_action(&mut self, action: &EofActionAst) {
        match action {
            EofActionAst::None => {}
            EofActionAst::Error(_) => self.push_str("eof error"),
            EofActionAst::Dedent { term, .. } => {
                self.push_str("eof dedent(");
                self.push_str(&term.name);
                self.push_char(')');
            }
        }
    }

    fn format_mode(&mut self, decl: &ModeDecl) {
        if decl.is_start {
            self.push_str("start ");
        }
        self.push_str("mode ");
        self.push_str(&decl.name.name);
        if let Some(parent) = &decl.parent {
            self.push_str(" : ");
            self.push_str(&parent.name);
        }
        self.push_str(" {");
        if matches!(decl.eof_action, EofActionAst::None) && decl.items.is_empty() {
            self.push_char('}');
            return;
        }
        self.newline();
        if !matches!(decl.eof_action, EofActionAst::None) {
            self.push_spaces(4);
            self.format_eof_action(&decl.eof_action);
            self.newline();
        }
        let max_lhs = decl
            .items
            .iter()
            .filter_map(|it| match it {
                ModeItem::Terminal(t) => Some(terminal_lhs_len(t)),
                ModeItem::Channel(_) => None,
            })
            .max()
            .unwrap_or(0)
            .min(40);
        for item in &decl.items {
            let sp = match item {
                ModeItem::Channel(c) => c.span,
                ModeItem::Terminal(t) => t.span,
            };
            self.emit_indented_comments_before(sp.start, 4);
            self.push_spaces(4);
            match item {
                ModeItem::Channel(c) => self.format_channel(c),
                ModeItem::Terminal(t) => self.format_terminal(t, max_lhs),
            }
            self.newline();
        }
        self.emit_indented_comments_before(decl.span.end, 4);
        self.push_char('}');
    }

    fn format_terminal(&mut self, decl: &TerminalDecl, max_lhs: usize) {
        if decl.is_fragment {
            self.push_str("fragment ");
        }
        self.emit_inline_comments_before(decl.name.span.start);
        self.push_str(&decl.name.name);

        let lhs_len = terminal_lhs_len(decl);
        let pad = max_lhs.saturating_sub(lhs_len);
        self.push_spaces(pad);

        let val_span = match &decl.value {
            TerminalValue::Regex { span, .. } | TerminalValue::Literal { span, .. } => *span,
        };
        self.emit_comments_before_token(decl.name.span.end, val_span.start, '=', 0);

        self.push_str(" =");
        let val_col = self.col + 1;

        let mut had_nl_after_eq = false;
        let mut first_after_eq = true;
        while let Some(c) = self.comments.get(self.next_comment) {
            if c.span.end > val_span.start {
                break;
            }
            if first_after_eq && !self.has_newline_between(decl.name.span.end, c.span.start) {
                self.push_char(' ');
                self.push_str(&c.text);
                if c.kind == CommentKind::Line {
                    had_nl_after_eq = true;
                }
            } else {
                self.newline();
                self.push_spaces(val_col);
                self.push_str(&c.text);
                had_nl_after_eq = true;
            }
            first_after_eq = false;
            self.next_comment += 1;
        }

        if had_nl_after_eq {
            self.newline();
            self.push_spaces(val_col);
        } else {
            self.push_char(' ');
        }

        match &decl.value {
            TerminalValue::Regex { pattern, flags, .. } => {
                self.push_char('/');
                self.push_str(pattern);
                self.push_char('/');
                self.push_str(flags);
            }
            TerminalValue::Literal {
                value,
                case_insensitive,
                ..
            } => {
                self.push_str(&format_string_literal_ci(value, *case_insensitive));
            }
        }
        if let Some(ref action) = decl.action {
            self.push_str(" -> ");
            self.push_str(&format_lex_action(action));
        }
    }

    fn emit_comments_before_token(
        &mut self,
        prev_end: u32,
        next_start: u32,
        token_ch: char,
        indent: usize,
    ) {
        while let Some(c) = self.comments.get(self.next_comment) {
            if c.span.end > next_start {
                break;
            }
            if self.slice_contains(prev_end, c.span.start, token_ch) {
                break;
            }
            if c.kind == CommentKind::Line || self.has_newline_between(prev_end, c.span.start) {
                self.newline();
                self.push_spaces(indent);
                self.push_str(&c.text);
                self.newline();
                self.push_spaces(indent);
            } else {
                self.push_char(' ');
                self.push_str(&c.text);
            }
            self.next_comment += 1;
        }
    }

    fn format_rule(&mut self, rule: &RuleDecl) {
        let mut header = String::new();
        if rule.is_start {
            header.push_str("start ");
        }
        if rule.is_inline {
            header.push_str("inline ");
        }
        header.push_str(&rule.name.name);
        if !rule.params.is_empty() {
            header.push('<');
            for (i, p) in rule.params.iter().enumerate() {
                if i > 0 {
                    header.push_str(", ");
                }
                header.push_str(&p.name);
            }
            header.push('>');
        }

        let header_len = header.chars().count();
        let header_end = rule
            .params
            .last()
            .map_or(rule.name.span.end, |p| p.span.end);

        if rule.is_start {
            self.push_str("start ");
        }
        if rule.is_inline {
            self.push_str("inline ");
        }
        self.emit_inline_comments_before(rule.name.span.start);
        self.push_str(&rule.name.name);
        if !rule.params.is_empty() {
            self.push_char('<');
            for (i, p) in rule.params.iter().enumerate() {
                if i > 0 {
                    self.push_str(", ");
                }
                self.emit_inline_comments_before(p.span.start);
                self.push_str(&p.name);
            }
            self.push_char('>');
        }

        let first_arm_start = match &rule.body {
            RuleBody::Arms(arms) => arms.first().map_or(rule.span.end, |a| a.span.start),
            RuleBody::Precedence { atoms, tiers } => atoms
                .first()
                .map(|a| a.span.start)
                .or_else(|| tiers.first().map(|t| t.span.start))
                .unwrap_or(rule.span.end),
        };

        self.emit_comments_before_token(header_end, first_arm_start, '=', 0);

        let wrapped_header = header_len + 3 + 16 > self.width;
        let is_single_arm = matches!(&rule.body, RuleBody::Arms(arms) if arms.len() == 1);
        let (eq_col, arm_col, mut arm0_on_new_line) = if wrapped_header {
            self.push_str(" =");
            if is_single_arm {
                (4usize, 4usize, true)
            } else {
                (4usize, 6usize, true)
            }
        } else {
            self.push_str(" =");
            (header_len + 1, header_len + 3, false)
        };

        let mut had_comment_after_eq = false;
        while let Some(c) = self.comments.get(self.next_comment) {
            if c.span.end > first_arm_start {
                break;
            }
            if !had_comment_after_eq && !self.has_newline_between(header_end, c.span.start) {
                self.push_char(' ');
                self.push_str(&c.text);
                if c.kind == CommentKind::Line {
                    arm0_on_new_line = true;
                }
            } else {
                self.newline();
                self.push_spaces(arm_col);
                self.push_str(&c.text);
                arm0_on_new_line = true;
            }
            had_comment_after_eq = true;
            self.next_comment += 1;
        }

        if arm0_on_new_line {
            self.newline();
            self.push_spaces(arm_col);
        } else {
            self.push_char(' ');
        }

        match &rule.body {
            RuleBody::Arms(arms) => {
                let _ = self.format_arm_group(arms, eq_col, arm_col, true, rule.span.end);
            }
            RuleBody::Precedence { atoms, tiers } => {
                let first_tier_start = tiers.first().map_or(rule.span.end, |t| t.span.start);
                let mut prev_end =
                    self.format_arm_group(atoms, eq_col, arm_col, true, first_tier_start);
                if atoms.is_empty() {
                    prev_end = header_end;
                }
                for (ti, tier) in tiers.iter().enumerate() {
                    let next_limit = tiers.get(ti + 1).map_or(rule.span.end, |t| t.span.start);
                    prev_end = self.format_prec_tier(tier, eq_col, arm_col, prev_end, next_limit);
                }
            }
        }
    }

    fn format_prec_tier(
        &mut self,
        tier: &PrecTier,
        eq_col: usize,
        arm_col: usize,
        prev_end: u32,
        next_limit: u32,
    ) -> u32 {
        let first_arm_start = tier.arms.first().map_or(next_limit, |a| a.span.start);

        while let Some(c) = self.comments.get(self.next_comment) {
            if c.span.end > tier.fixity_span.start {
                break;
            }
            if self.slice_contains(prev_end, c.span.start, '>') {
                break;
            }
            self.newline();
            self.push_spaces(eq_col);
            self.push_str(&c.text);
            self.next_comment += 1;
        }

        self.newline();
        self.push_spaces(eq_col);
        self.push_str("> ");

        self.emit_inline_comments_before(tier.fixity_span.start);

        self.push_str(match tier.fixity {
            TierFixity::Prefix => "prefix",
            TierFixity::Postfix => "postfix",
            TierFixity::Left => "left",
            TierFixity::Right => "right",
            TierFixity::Nonassoc => "nonassoc",
        });

        let after_fixity = self.emit_trailing_comments(tier.fixity_span.end, first_arm_start);
        while let Some(c) = self.comments.get(self.next_comment) {
            if c.span.end > first_arm_start {
                break;
            }
            if self.slice_contains(after_fixity, c.span.start, '|') {
                break;
            }
            self.newline();
            self.push_spaces(arm_col);
            self.push_str(&c.text);
            self.next_comment += 1;
        }

        if tier.arms.is_empty() {
            return after_fixity;
        }
        self.newline();
        self.push_spaces(arm_col);
        self.format_arm_group(&tier.arms, eq_col, arm_col, false, next_limit)
    }

    fn format_arm_group(
        &mut self,
        arms: &[Arm],
        eq_col: usize,
        arm_col: usize,
        is_first_arm_inline: bool,
        group_limit: u32,
    ) -> u32 {
        if arms.is_empty() {
            return 0;
        }

        let single_lines: Vec<Option<(String, usize)>> = arms
            .iter()
            .map(|arm| self.try_single_line_arm(arm, arm_col))
            .collect();
        let align_targets = compute_align_targets(arms, &single_lines, arm_col, self.width);

        let mut prev_end = arms[0].span.start;

        for (i, arm) in arms.iter().enumerate() {
            let next_limit = arms.get(i + 1).map_or(group_limit, |a| a.span.start);

            if i > 0 || !is_first_arm_inline {
                if i > 0 {
                    while let Some(c) = self.comments.get(self.next_comment) {
                        if c.span.end > arm.span.start {
                            break;
                        }
                        if self.slice_contains(prev_end, c.span.start, '|') {
                            break;
                        }
                        self.newline();
                        self.push_spaces(eq_col);
                        self.push_str(&c.text);
                        prev_end = c.span.end;
                        self.next_comment += 1;
                    }
                    self.newline();
                    self.push_spaces(eq_col);
                    self.push_str("| ");
                }

                let expr_start = arm.expr.span().start;
                while let Some(c) = self.comments.get(self.next_comment) {
                    if c.span.end > expr_start {
                        break;
                    }
                    if c.kind == CommentKind::Line
                        || self.has_newline_between(prev_end.min(c.span.start), c.span.start)
                    {
                        self.push_str(&c.text);
                        self.newline();
                        self.push_spaces(arm_col);
                    } else {
                        self.push_str(&c.text);
                        self.push_char(' ');
                    }
                    prev_end = c.span.end;
                    self.next_comment += 1;
                }
            }

            if let Some((expr_str, next_c_idx)) = &single_lines[i]
                && self.col == arm_col
            {
                self.push_str(expr_str);
                self.next_comment = *next_c_idx;
                if let Some(variant) = &arm.variant {
                    let expr_len = expr_str.chars().count();
                    let target = align_targets[i];
                    if expr_str.is_empty() {
                        if target > 0 {
                            let max_allowed = self
                                .width
                                .saturating_sub(arm_col + 4 + variant.name.chars().count());
                            let pad = target.min(max_allowed);
                            self.push_spaces(pad);
                            self.push_str(" -> ");
                        } else {
                            self.push_str("-> ");
                        }
                    } else {
                        let pad = if target > expr_len {
                            let max_allowed = self
                                .width
                                .saturating_sub(arm_col + 4 + variant.name.chars().count());
                            target.min(max_allowed).saturating_sub(expr_len)
                        } else {
                            0
                        };
                        self.push_spaces(pad);
                        self.push_str(" -> ");
                    }
                    self.push_str(&variant.name);
                }
                if let Some(disambig) = &arm.disambig {
                    let dis_str = format_arm_disambig(disambig);
                    if !dis_str.is_empty() {
                        if !expr_str.is_empty() || arm.variant.is_some() {
                            self.push_char(' ');
                        }
                        self.push_str(&dis_str);
                    }
                }
            } else {
                self.format_arm_multiline(arm, arm_col, arm_col + 4);
            }

            prev_end = self.emit_trailing_comments(arm.span.end, next_limit);
        }

        prev_end
    }

    fn try_single_line_arm(&self, arm: &Arm, arm_col: usize) -> Option<(String, usize)> {
        if let Some(variant) = &arm.variant
            && self.has_comments_in(arm.expr.span().end, variant.span.start)
        {
            return None;
        }
        if let Some(disambig) = &arm.disambig {
            let after = arm
                .variant
                .as_ref()
                .map_or(arm.expr.span().end, |v| v.span.end);
            if self.has_comments_in(after, disambig.span.end) {
                return None;
            }
        }
        let (expr_str, next_idx) = if matches!(arm.expr, SurfaceExpr::Empty(_))
            && (arm.variant.is_some() || arm.disambig.is_some())
        {
            (
                String::new(),
                self.next_comment_after(arm.expr.span().start),
            )
        } else {
            self.try_single_line_expr(&arm.expr, self.next_comment_after(arm.expr.span().start))?
        };
        let dis_len = arm.disambig.as_ref().map_or(0, |d| {
            let s = format_arm_disambig(d);
            if s.is_empty() {
                0
            } else if expr_str.is_empty() && arm.variant.is_none() {
                s.chars().count()
            } else {
                1 + s.chars().count()
            }
        });
        let total = arm_col
            + expr_str.chars().count()
            + arm.variant.as_ref().map_or(0, |v| {
                let prefix_space = if expr_str.is_empty() { 3 } else { 4 };
                prefix_space + v.name.chars().count()
            })
            + dis_len;
        if total <= self.width {
            Some((expr_str, next_idx))
        } else {
            None
        }
    }

    fn next_comment_after(&self, byte: u32) -> usize {
        let mut idx = self.next_comment;
        while let Some(c) = self.comments.get(idx) {
            if c.span.end > byte {
                break;
            }
            idx += 1;
        }
        idx
    }

    fn has_comments_in(&self, start: u32, end: u32) -> bool {
        self.comments
            .iter()
            .any(|c| c.span.start >= start && c.span.end <= end)
    }

    fn try_single_line_expr(
        &self,
        expr: &SurfaceExpr,
        comment_idx: usize,
    ) -> Option<(String, usize)> {
        let mut out = String::new();
        let next_idx = self.write_single_line_expr(expr, comment_idx, &mut out)?;
        Some((out, next_idx))
    }

    fn flush_single_line_comments(
        &self,
        prev_end: u32,
        limit: u32,
        mut idx: usize,
        out: &mut String,
        space_before: bool,
        space_after: bool,
    ) -> Option<usize> {
        let mut first = true;
        while let Some(c) = self.comments.get(idx) {
            if c.span.end > limit {
                break;
            }
            if c.kind == CommentKind::Line
                || c.text.contains('\n')
                || self.has_newline_between(prev_end, c.span.start)
            {
                return None;
            }
            if (first && space_before) || !first {
                out.push(' ');
            }
            out.push_str(&c.text);
            if space_after {
                out.push(' ');
            }
            first = false;
            idx += 1;
        }
        Some(idx)
    }

    fn write_single_line_expr(
        &self,
        expr: &SurfaceExpr,
        mut idx: usize,
        out: &mut String,
    ) -> Option<usize> {
        match expr {
            SurfaceExpr::Empty(_) => {
                out.push_str("()");
                Some(idx)
            }
            SurfaceExpr::Adjacent(_) => {
                out.push('~');
                Some(idx)
            }
            SurfaceExpr::And { inner, span } => {
                out.push('&');
                idx = self.flush_single_line_comments(
                    span.start,
                    inner.span().start,
                    idx,
                    out,
                    false,
                    false,
                )?;
                self.write_single_line_expr(inner, idx, out)
            }
            SurfaceExpr::Not { inner, span } => {
                out.push('!');
                idx = self.flush_single_line_comments(
                    span.start,
                    inner.span().start,
                    idx,
                    out,
                    false,
                    false,
                )?;
                self.write_single_line_expr(inner, idx, out)
            }
            SurfaceExpr::Literal {
                value,
                case_insensitive,
                ..
            } => {
                out.push_str(&format_string_literal_ci(value, *case_insensitive));
                Some(idx)
            }
            SurfaceExpr::Regex { pattern, flags, .. } => {
                write!(out, "/{pattern}/{flags}").ok();
                Some(idx)
            }
            SurfaceExpr::Ident { name, args, span } => {
                out.push_str(&name.name);
                if !args.is_empty() {
                    out.push('<');
                    let mut prev = name.span.end;
                    for (i, arg) in args.iter().enumerate() {
                        idx = self.flush_single_line_comments(
                            prev,
                            arg.span().start,
                            idx,
                            out,
                            false,
                            true,
                        )?;
                        idx = self.write_single_line_expr(arg, idx, out)?;
                        prev = arg.span().end;
                        if i + 1 < args.len() {
                            out.push_str(", ");
                        }
                    }
                    idx = self.flush_single_line_comments(prev, span.end, idx, out, true, false)?;
                    out.push('>');
                }
                Some(idx)
            }
            SurfaceExpr::Label {
                name, expr: inner, ..
            } => {
                out.push_str(&name.name);
                out.push(':');
                idx = self.flush_single_line_comments(
                    name.span.end,
                    inner.span().start,
                    idx,
                    out,
                    false,
                    false,
                )?;
                self.write_single_line_expr(inner, idx, out)
            }
            SurfaceExpr::Repeat { inner, kind, span } => {
                idx = self.write_single_line_expr(inner, idx, out)?;
                idx = self.flush_single_line_comments(
                    inner.span().end,
                    span.end,
                    idx,
                    out,
                    false,
                    false,
                )?;
                out.push(match kind {
                    RepeatKind::Optional => '?',
                    RepeatKind::ZeroOrMore => '*',
                    RepeatKind::OneOrMore => '+',
                });
                Some(idx)
            }
            SurfaceExpr::Group { inner, span } => {
                out.push('(');
                idx = self.flush_single_line_comments(
                    span.start,
                    inner.span().start,
                    idx,
                    out,
                    false,
                    true,
                )?;
                idx = self.write_single_line_expr(inner, idx, out)?;
                idx = self.flush_single_line_comments(
                    inner.span().end,
                    span.end,
                    idx,
                    out,
                    true,
                    false,
                )?;
                out.push(')');
                Some(idx)
            }
            SurfaceExpr::Seq { items, .. } => {
                let mut prev = items[0].span().start;
                for (i, item) in items.iter().enumerate() {
                    if i > 0 {
                        idx = self.flush_single_line_comments(
                            prev,
                            item.span().start,
                            idx,
                            out,
                            true,
                            false,
                        )?;
                        out.push(' ');
                    }
                    idx = self.write_single_line_expr(item, idx, out)?;
                    prev = item.span().end;
                }
                Some(idx)
            }
            SurfaceExpr::Alt { arms, .. } => {
                let mut prev = arms[0].span().start;
                for (i, arm) in arms.iter().enumerate() {
                    if i > 0 {
                        idx = self.flush_single_line_comments(
                            prev,
                            arm.span().start,
                            idx,
                            out,
                            true,
                            false,
                        )?;
                        out.push_str(" | ");
                    }
                    idx = self.write_single_line_expr(arm, idx, out)?;
                    prev = arm.span().end;
                }
                Some(idx)
            }
        }
    }

    fn format_arm_multiline(&mut self, arm: &Arm, base_indent: usize, cont_indent: usize) {
        if matches!(arm.expr, SurfaceExpr::Empty(_))
            && (arm.variant.is_some() || arm.disambig.is_some())
        {
            if let Some(variant) = &arm.variant {
                self.push_str("-> ");
                self.push_str(&variant.name);
            }
            if let Some(disambig) = &arm.disambig {
                let dis_str = format_arm_disambig(disambig);
                if !dis_str.is_empty() {
                    if arm.variant.is_some() {
                        self.push_char(' ');
                    }
                    self.push_str(&dis_str);
                }
            }
            return;
        }

        let start_len = self.out.len();
        let dis_reserve = arm
            .disambig
            .as_ref()
            .map_or(0, |d| format_arm_disambig(d).chars().count() + 1);
        let reserve = arm
            .variant
            .as_ref()
            .map_or(0, |v| 4 + v.name.chars().count())
            + dis_reserve;
        self.format_expr_multiline(&arm.expr, base_indent, cont_indent, arm.span.end, reserve);
        let expr_wrapped = self.out[start_len..].contains('\n');

        if let Some(variant) = &arm.variant {
            let mut prev = arm.expr.span().end;
            let mut broke_before_arrow = false;
            while let Some(c) = self.comments.get(self.next_comment) {
                if c.span.end > variant.span.start {
                    break;
                }
                if self.slice_contains(prev, c.span.start, '-') {
                    break;
                }
                if c.kind == CommentKind::Line || self.has_newline_between(prev, c.span.start) {
                    self.push_char(' ');
                    self.push_str(&c.text);
                    self.newline();
                    self.push_spaces(cont_indent);
                    broke_before_arrow = true;
                } else {
                    self.push_char(' ');
                    self.push_str(&c.text);
                }
                prev = c.span.end;
                self.next_comment += 1;
            }

            let variant_len = 4 + variant.name.chars().count();
            if broke_before_arrow {
                self.push_str("-> ");
            } else if expr_wrapped || self.col + variant_len > self.width {
                self.newline();
                self.push_spaces(cont_indent);
                self.push_str("-> ");
            } else {
                self.push_str(" -> ");
            }

            self.emit_inline_comments_before(variant.span.start);
            self.push_str(&variant.name);
        }

        if let Some(disambig) = &arm.disambig {
            let dis_str = format_arm_disambig(disambig);
            if !dis_str.is_empty() {
                self.emit_inline_comments_before(disambig.span.start);
                if self.col + 1 + dis_str.chars().count() > self.width {
                    self.newline();
                    self.push_spaces(cont_indent);
                } else {
                    self.push_char(' ');
                }
                self.push_str(&dis_str);
            }
        }
    }

    fn format_expr_multiline(
        &mut self,
        expr: &SurfaceExpr,
        base_indent: usize,
        cont_indent: usize,
        parent_limit: u32,
        trailing_reserve: usize,
    ) {
        let eff_width = self.width.saturating_sub(trailing_reserve);
        match expr {
            SurfaceExpr::Empty(_) => self.push_str("()"),
            SurfaceExpr::Adjacent(_) => self.push_char('~'),
            SurfaceExpr::And { inner, .. } => {
                self.push_char('&');
                self.emit_inline_comments_before(inner.span().start);
                self.format_expr_multiline(
                    inner,
                    base_indent,
                    cont_indent,
                    parent_limit,
                    trailing_reserve,
                );
            }
            SurfaceExpr::Not { inner, .. } => {
                self.push_char('!');
                self.emit_inline_comments_before(inner.span().start);
                self.format_expr_multiline(
                    inner,
                    base_indent,
                    cont_indent,
                    parent_limit,
                    trailing_reserve,
                );
            }
            SurfaceExpr::Literal {
                value,
                case_insensitive,
                ..
            } => self.push_str(&format_string_literal_ci(value, *case_insensitive)),
            SurfaceExpr::Regex { pattern, flags, .. } => {
                self.push_char('/');
                self.push_str(pattern);
                self.push_char('/');
                self.push_str(flags);
            }
            SurfaceExpr::Ident { name, args, span } => {
                self.push_str(&name.name);
                if args.is_empty() {
                    return;
                }
                if let Some((single, next_idx)) = self.try_single_line_expr(expr, self.next_comment)
                    && self.col + single.chars().count() - name.name.chars().count() <= eff_width
                {
                    let suffix = &single[name.name.len()..];
                    self.push_str(suffix);
                    self.next_comment = next_idx;
                    return;
                }
                self.push_str("<\n");
                let inner_indent = base_indent + 4;
                self.push_spaces(inner_indent);
                for (i, arg) in args.iter().enumerate() {
                    if i > 0 {
                        self.newline();
                        self.push_spaces(inner_indent);
                    }
                    self.emit_indented_comments_before(arg.span().start, inner_indent);
                    let arg_reserve = usize::from(i + 1 < args.len());
                    self.format_expr_multiline(
                        arg,
                        inner_indent,
                        inner_indent + 4,
                        span.end,
                        arg_reserve,
                    );
                    if i + 1 < args.len() {
                        self.push_char(',');
                    }
                    let next_lim = args.get(i + 1).map_or(span.end, |a| a.span().start);
                    let _ = self.emit_trailing_comments(arg.span().end, next_lim);
                }
                self.emit_indented_comments_before(span.end, inner_indent);
                self.newline();
                self.push_spaces(base_indent);
                self.push_char('>');
            }
            SurfaceExpr::Label {
                name, expr: inner, ..
            } => {
                self.push_str(&name.name);
                self.push_char(':');
                self.emit_inline_comments_before(inner.span().start);
                self.format_expr_multiline(
                    inner,
                    base_indent,
                    cont_indent,
                    parent_limit,
                    trailing_reserve,
                );
            }
            SurfaceExpr::Repeat { inner, kind, span } => {
                self.format_expr_multiline(
                    inner,
                    base_indent,
                    cont_indent,
                    span.end,
                    trailing_reserve + 1,
                );
                self.emit_inline_comments_before(span.end);
                self.push_char(match kind {
                    RepeatKind::Optional => '?',
                    RepeatKind::ZeroOrMore => '*',
                    RepeatKind::OneOrMore => '+',
                });
            }
            SurfaceExpr::Group { inner, span } => {
                if let Some((single, next_idx)) = self.try_single_line_expr(expr, self.next_comment)
                    && self.col + single.chars().count() <= eff_width
                {
                    self.push_str(&single);
                    self.next_comment = next_idx;
                    return;
                }
                self.push_char('(');
                let inner_indent = base_indent + 4;
                self.newline();
                self.push_spaces(inner_indent);
                self.emit_indented_comments_before(inner.span().start, inner_indent);
                self.format_expr_multiline(inner, inner_indent, inner_indent + 4, span.end, 0);
                let _ = self.emit_trailing_comments(inner.span().end, span.end);
                self.emit_indented_comments_before(span.end, inner_indent);
                self.newline();
                self.push_spaces(base_indent);
                self.push_char(')');
            }
            SurfaceExpr::Seq { items, span } => {
                let mut must_break_next = false;
                let mut prev_end = items[0].span().start;

                for (i, item) in items.iter().enumerate() {
                    let next_limit = items
                        .get(i + 1)
                        .map_or(parent_limit.max(span.end), |n| n.span().start);

                    let mut on_fresh_line = i == 0 && self.col <= base_indent;
                    let mut emitted_inline_space = false;
                    while let Some(c) = self.comments.get(self.next_comment) {
                        if c.span.end > item.span().start {
                            break;
                        }
                        if c.kind == CommentKind::Line
                            || self.has_newline_between(prev_end, c.span.start)
                        {
                            if !on_fresh_line {
                                self.newline();
                                self.push_spaces(cont_indent);
                            }
                            self.push_str(&c.text);
                            self.newline();
                            self.push_spaces(cont_indent);
                            on_fresh_line = true;
                            must_break_next = false;
                            emitted_inline_space = false;
                        } else {
                            if must_break_next {
                                self.newline();
                                self.push_spaces(cont_indent);
                                must_break_next = false;
                            } else if i > 0 && !on_fresh_line && !emitted_inline_space {
                                self.push_char(' ');
                            }
                            self.push_str(&c.text);
                            self.push_char(' ');
                            emitted_inline_space = true;
                            on_fresh_line = false;
                        }
                        prev_end = c.span.end;
                        self.next_comment += 1;
                    }

                    let item_reserve = if i + 1 == items.len() {
                        trailing_reserve
                    } else {
                        0
                    };
                    if let Some((single, next_idx)) =
                        self.try_single_line_expr(item, self.next_comment)
                    {
                        let single_len = single.chars().count();
                        let fits_current = if on_fresh_line || emitted_inline_space || i == 0 {
                            self.col + single_len <= self.width
                        } else {
                            !must_break_next && self.col + 1 + single_len <= self.width
                        };
                        let line_indent = if i == 0 && on_fresh_line {
                            base_indent
                        } else {
                            cont_indent
                        };
                        let fits_wrapped = line_indent + single_len <= self.width;

                        if fits_current {
                            if !on_fresh_line && !emitted_inline_space && i > 0 {
                                self.push_char(' ');
                            }
                            self.push_str(&single);
                            self.next_comment = next_idx;
                        } else if fits_wrapped || !is_wrappable_expr(item) {
                            if !on_fresh_line && (i > 0 || must_break_next) {
                                self.newline();
                                self.push_spaces(cont_indent);
                            }
                            self.push_str(&single);
                            self.next_comment = next_idx;
                        } else {
                            if !on_fresh_line && (must_break_next || i > 0) {
                                self.newline();
                                self.push_spaces(cont_indent);
                            }
                            self.format_expr_multiline(
                                item,
                                line_indent,
                                line_indent + 4,
                                next_limit,
                                item_reserve,
                            );
                        }
                    } else {
                        if !on_fresh_line && (must_break_next || i > 0) {
                            self.newline();
                            self.push_spaces(cont_indent);
                        }
                        let cur_indent = if i == 0 && self.col <= base_indent {
                            base_indent
                        } else {
                            cont_indent
                        };
                        self.format_expr_multiline(
                            item,
                            cur_indent,
                            cur_indent + 4,
                            next_limit,
                            item_reserve,
                        );
                    }

                    must_break_next = false;
                    let after = self.emit_trailing_comments(item.span().end, next_limit);
                    if after > item.span().end
                        && (self
                            .comments
                            .get(self.next_comment.saturating_sub(1))
                            .is_some_and(|c| c.kind == CommentKind::Line)
                            || self.has_newline_between(after, next_limit))
                    {
                        must_break_next = true;
                    }
                    prev_end = after;
                }
            }
            SurfaceExpr::Alt { arms, span } => {
                if let Some((single, next_idx)) = self.try_single_line_expr(expr, self.next_comment)
                    && self.col + single.chars().count() <= eff_width
                {
                    self.push_str(&single);
                    self.next_comment = next_idx;
                    return;
                }
                let mut prev_end = arms[0].span().start;
                for (i, arm) in arms.iter().enumerate() {
                    let next_limit = arms.get(i + 1).map_or(span.end, |a| a.span().start);
                    if i > 0 {
                        while let Some(c) = self.comments.get(self.next_comment) {
                            if c.span.end > arm.span().start {
                                break;
                            }
                            if self.slice_contains(prev_end, c.span.start, '|') {
                                break;
                            }
                            self.newline();
                            self.push_spaces(base_indent);
                            self.push_str(&c.text);
                            prev_end = c.span.end;
                            self.next_comment += 1;
                        }
                        self.newline();
                        self.push_spaces(base_indent);
                        self.push_str("| ");
                    }
                    self.emit_indented_comments_before(arm.span().start, base_indent + 2);
                    self.format_expr_multiline(
                        arm,
                        base_indent + 2,
                        base_indent + 4,
                        next_limit,
                        0,
                    );
                    prev_end = self.emit_trailing_comments(arm.span().end, next_limit);
                }
            }
        }
    }

    fn emit_indented_comments_before(&mut self, limit: u32, indent: usize) {
        while let Some(c) = self.comments.get(self.next_comment) {
            if c.span.end > limit {
                break;
            }
            self.push_str(&c.text);
            if c.kind == CommentKind::Line {
                self.newline();
                self.push_spaces(indent);
            } else {
                self.push_char(' ');
            }
            self.next_comment += 1;
        }
    }
}

fn compute_align_targets(
    arms: &[Arm],
    single_lines: &[Option<(String, usize)>],
    arm_col: usize,
    width: usize,
) -> Vec<usize> {
    let mut targets = vec![0usize; arms.len()];
    let mut i = 0usize;
    while i < arms.len() {
        if single_lines[i].is_none() {
            i += 1;
            continue;
        }
        let run_start = i;
        while i < arms.len() && single_lines[i].is_some() {
            i += 1;
        }
        let run_end = i;

        let mut lengths = Vec::new();
        for idx in run_start..run_end {
            if arms[idx].variant.is_some()
                && let Some((s, _)) = &single_lines[idx]
            {
                let len = s.chars().count();
                if len > 0 {
                    lengths.push(len);
                }
            }
        }
        if lengths.is_empty() {
            continue;
        }
        let min_len = *lengths.iter().min().unwrap();
        let cap = (min_len + MAX_ALIGN_GAP).min(MAX_ALIGN_COL);
        let target = lengths
            .iter()
            .copied()
            .filter(|&len| len <= cap && arm_col + len + 4 <= width)
            .max()
            .unwrap_or(min_len);

        for t in &mut targets[run_start..run_end] {
            *t = target;
        }
    }
    targets
}

fn is_wrappable_expr(expr: &SurfaceExpr) -> bool {
    match expr {
        SurfaceExpr::Group { .. } | SurfaceExpr::Seq { .. } | SurfaceExpr::Alt { .. } => true,
        SurfaceExpr::Ident { args, .. } => !args.is_empty(),
        SurfaceExpr::Label { expr, .. } => is_wrappable_expr(expr),
        SurfaceExpr::Repeat { inner, .. }
        | SurfaceExpr::And { inner, .. }
        | SurfaceExpr::Not { inner, .. } => is_wrappable_expr(inner),
        SurfaceExpr::Empty(_)
        | SurfaceExpr::Adjacent(_)
        | SurfaceExpr::Literal { .. }
        | SurfaceExpr::Regex { .. } => false,
    }
}

fn item_span(item: &Item) -> crate::span::Span {
    match item {
        Item::Use(u) => u.span,
        Item::Channel(c) => c.span,
        Item::Eof(e) => e.span,
        Item::Terminal(t) => t.span,
        Item::Mode(m) => m.span,
        Item::Rule(r) => r.span,
    }
}

fn format_arm_disambig(d: &ArmDisambigAst) -> String {
    let mut parts = Vec::new();
    if let Some((rank, _)) = d.rank {
        if rank > 0 {
            parts.push("@prefer".to_string());
        } else if rank < 0 {
            parts.push("@avoid".to_string());
        }
    }
    if let Some((dir, ref field, _)) = d.extent {
        let kw = match dir {
            ExtentDir::Longest => "@longest",
            ExtentDir::Shortest => "@shortest",
        };
        parts.push(format!("{kw}({})", field.name));
    }
    parts.join(" ")
}

fn format_count_expr(c: &CountExprAst) -> String {
    match c {
        CountExprAst::Const(n) => n.to_string(),
        CountExprAst::LeadingByte { byte, .. } => {
            let s = (*byte as char).to_string();
            format!("count({})", format_string_literal(&s))
        }
        CountExprAst::LenSub { sub, .. } => format!("len_sub({sub})"),
    }
}

fn format_lex_action(act: &LexActionAst) -> String {
    let mut parts = Vec::new();
    if let Some(ref alias) = act.alias {
        parts.push(format!("as {}", alias.name));
    }
    if act.bof_only {
        parts.push("bof".to_string());
    }
    if let Some(ref trim) = act.trim {
        match trim {
            MatchTrimAst::Keep(n, _) => parts.push(format!("keep({n})")),
            MatchTrimAst::KeepCount(_) => parts.push("keep(count)".to_string()),
            MatchTrimAst::Drop(n, _) => parts.push(format!("drop({n})")),
        }
    }
    if let Some(ref ind) = act.indent {
        if ind.tab_width == 8 {
            parts.push(format!(
                "indent({}, {})",
                ind.indent_term.name, ind.dedent_term.name
            ));
        } else {
            parts.push(format!(
                "indent({}, {}, tab: {})",
                ind.indent_term.name, ind.dedent_term.name, ind.tab_width
            ));
        }
    }
    if let Some(ref tr) = act.transition {
        match tr {
            ModeTransitionAst::Push {
                mode,
                count,
                save_tag,
                ..
            } => {
                if *save_tag {
                    parts.push(format!("push({}, tag)", mode.name));
                } else if let Some(c) = count {
                    parts.push(format!("push({}, {})", mode.name, format_count_expr(c)));
                } else {
                    parts.push(format!("push({})", mode.name));
                }
            }
            ModeTransitionAst::Goto {
                mode,
                count,
                save_tag,
                ..
            } => {
                if *save_tag {
                    parts.push(format!("goto({}, tag)", mode.name));
                } else if let Some(c) = count {
                    parts.push(format!("goto({}, {})", mode.name, format_count_expr(c)));
                } else {
                    parts.push(format!("goto({})", mode.name));
                }
            }
            ModeTransitionAst::Pop(_) => parts.push("pop".to_string()),
        }
    }
    if let Some(ref g) = act.count_guard {
        let kw = if g.split_excess {
            "when_count"
        } else {
            "match_count"
        };
        let bs = (g.byte as char).to_string();
        let fb = match &g.fallback {
            FallbackTargetAst::Term(id) => id.name.as_str(),
            FallbackTargetAst::Skip(_) => "skip",
        };
        parts.push(format!("{kw}({}, else: {fb})", format_string_literal(&bs)));
    }
    if let Some(ref tg) = act.tag_guard {
        let fb = match &tg.fallback {
            FallbackTargetAst::Term(id) => id.name.as_str(),
            FallbackTargetAst::Skip(_) => "skip",
        };
        parts.push(format!("match_tag(else: {fb})"));
    }
    parts.join(" ")
}

fn terminal_lhs_len(decl: &TerminalDecl) -> usize {
    let prefix = if decl.is_fragment {
        "fragment ".len()
    } else {
        0
    };
    prefix + decl.name.name.chars().count()
}

fn format_string_literal_ci(s: &str, ci: bool) -> String {
    let mut out = format_string_literal(s);
    if ci {
        out.push('i');
    }
    out
}

fn format_string_literal(s: &str) -> String {
    let mut out = String::with_capacity(s.len() + 2);
    out.push('"');
    for ch in s.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            '\0' => out.push_str("\\0"),
            c if c.is_ascii_control() => {
                write!(out, "\\x{:02x}", c as u32).ok();
            }
            c if c.is_control() => {
                write!(out, "\\u{{{:x}}}", c as u32).ok();
            }
            c => out.push(c),
        }
    }
    out.push('"');
    out
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::syntax::parse_grammar;

    fn assert_idempotent(src: &str, width: usize) -> String {
        let once = format(src, width).expect("first format should succeed");
        let twice = format(&once, width).expect("second format should succeed");
        assert_eq!(
            once, twice,
            "formatter is not idempotent at width {width}:\n--- ONCE ---\n{once}\n--- TWICE ---\n{twice}"
        );
        // Also ensure formatted output parses cleanly and preserves all comments.
        let orig = parse_grammar(FileId(0), src).expect("orig parses");
        let formatted = parse_grammar(FileId(0), &once).expect("formatted parses");
        assert_eq!(
            orig.comments.iter().map(|c| &c.text).collect::<Vec<_>>(),
            formatted
                .comments
                .iter()
                .map(|c| &c.text)
                .collect::<Vec<_>>(),
            "comment texts changed or dropped"
        );
        assert_eq!(orig.items.len(), formatted.items.len());
        once
    }

    #[test]
    fn fmt_aligns_terminals_and_splits_on_blank_lines() {
        let src = r#"
fragment DIGIT = /[0-9]/
NUMBER = /[0-9]+/
ID = /[a-z]+/

LONG_KEYWORD = "keyword"
EQ = "="
"#;
        let out = assert_idempotent(src, 100);
        assert_eq!(
            out,
            "\
fragment DIGIT = /[0-9]/
NUMBER         = /[0-9]+/
ID             = /[a-z]+/

LONG_KEYWORD = \"keyword\"
EQ           = \"=\"
"
        );
    }

    #[test]
    fn fmt_aligns_pipes_tiers_and_variants_with_outlier_cap() {
        let src = r#"
inline start expr = NUMBER -> Lit
| IDENT -> Var
| "very" "long" "arm" "that" "acts" "as" "a" "massive" "outlier" -> Outlier
| "(" expr ")" -> Paren
> prefix
"-" expr -> Neg
| "!" expr -> Not
> left
lhs:expr "+" rhs:expr -> Add
| lhs:expr "-" rhs:expr -> Sub
"#;
        let out = assert_idempotent(src, 100);
        assert_eq!(
            out,
            "\
start inline expr = NUMBER       -> Lit
                  | IDENT        -> Var
                  | \"very\" \"long\" \"arm\" \"that\" \"acts\" \"as\" \"a\" \"massive\" \"outlier\" -> Outlier
                  | \"(\" expr \")\" -> Paren
                  > prefix
                    \"-\" expr -> Neg
                  | \"!\" expr -> Not
                  > left
                    lhs:expr \"+\" rhs:expr -> Add
                  | lhs:expr \"-\" rhs:expr -> Sub
"
        );
    }

    #[test]
    fn fmt_wraps_long_arms_without_disturbing_sibling_alignment() {
        let src = r#"
stmt = IDENT ";" -> ExprStmt
| "if" "(" cond:expr ")" then_branch:stmt ("else" else_branch:stmt)? -> IfStmt
| "return" value:expr? ";" -> ReturnStmt
| "break" ";" -> BreakStmt
"#;
        let out = assert_idempotent(src, 60);
        assert_eq!(
            out,
            "\
stmt = IDENT \";\" -> ExprStmt
     | \"if\" \"(\" cond:expr \")\" then_branch:stmt
           (\"else\" else_branch:stmt)?
           -> IfStmt
     | \"return\" value:expr? \";\" -> ReturnStmt
     | \"break\" \";\"              -> BreakStmt
"
        );
    }

    #[test]
    fn fmt_keeps_field_label_atomic_when_wrapping() {
        let src = r#"
decl = "let" first_field:IDENT second_field:IDENT third_field:IDENT fourth_field:IDENT ";" -> Decl
"#;
        let out = assert_idempotent(src, 50);
        // Every wrapped line must keep `field:IDENT` together (no split after `:`).
        for line in out.lines() {
            assert!(
                !line.trim_end().ends_with(':'),
                "split at label colon in:\n{out}"
            );
        }
        assert!(out.contains("\n           -> Decl"));
    }

    #[test]
    fn fmt_preserves_all_comments_and_blank_lines() {
        let src = r#"
// File header comment

/* Block header */
use std.{IDENT, NUMBER, WHITESPACE} // std imports

skip WHITESPACE, COMMENT_SL // skip trivia

// Terminal definitions
fragment DIGIT = /[0-9]/
NUMBER = /[0-9]+/ // integers

// Expression rule
start expr = // atoms
    NUMBER -> Lit // literal
    // identifier arm
    | IDENT -> Var
    /* precedence tiers */
    > left // additive
      left:expr "+" right:expr -> Add // addition
    | left:expr /* op */ "-" right:expr -> Sub

// Multi-line sequence with comments
decl = "let" name:IDENT // variable name
       ("=" value:expr)? ";" -> Decl
// trailing EOF comment
"#;
        for w in [40, 60, 80, 100, 120] {
            assert_idempotent(src, w);
        }
    }

    #[test]
    fn fmt_wraps_use_channel_and_parameterized_rules() {
        let src = r#"
use std.{ALPHA, BETA, GAMMA, DELTA, EPSILON, ZETA, ETA, THETA}
skip WHITESPACE, COMMENT_SL, COMMENT_ML, EXTRA_LONG_TRIVIA_TOKEN

sep_by<ITEM, SEP> = ITEM (SEP ITEM)*
list = items:sep_by<very_long_expression_rule_name, ","> -> List
"#;
        let out_45 = assert_idempotent(src, 45);
        assert!(out_45.contains("use std.{\n    ALPHA,\n"));
        assert_idempotent(src, 100);
    }

    #[test]
    fn fmt_empty_and_comment_only_files() {
        assert_eq!(format("", 100).unwrap(), "");
        assert_eq!(format("   \n\t\n", 100).unwrap(), "");
        let comment_only = "// just a comment\n\n/* and a block */\n";
        let out = assert_idempotent(comment_only, 100);
        assert_eq!(out, "// just a comment\n\n/* and a block */\n");
    }

    #[test]
    fn fmt_normalizes_semicolons_and_leading_pipe_and_modifiers() {
        let src = r#"
use std.IDENT;
skip WS;
A = "a";
inline start foo = | "x" -> X | -> Empty;
"#;
        let out = assert_idempotent(src, 100);
        assert_eq!(
            out,
            "\
use std.IDENT

skip WS

A = \"a\"

start inline foo = \"x\" -> X
                 |     -> Empty
"
        );
    }

    #[test]
    fn fmt_handles_comments_containing_pipes_and_arrows() {
        let src = r#"
expr = "a" // comment with | and > and ->
     | "b" // another | comment
     > left // > in comment
       expr "+" expr -> Add
"#;
        assert_idempotent(src, 80);
    }

    #[test]
    fn fmt_wraps_groups_and_parameterized_calls_at_narrow_width() {
        let src = r#"
use "common.ehwaz"
trivia COMMENT_ML, /\/\*[\s\S]*?\*\//
rule = "start" ("alpha" | "beta" | "gamma")? items:sep_by<pair<IDENT, expr>, ","> "end" -> Rule
very_long_header_rule_name<FirstParam, SecondParam> = arm_one -> One | arm_two -> Two
"#;
        for w in [25, 35, 45, 60, 100] {
            assert_idempotent(src, w);
        }
    }

    #[test]
    fn fmt_preserves_string_escapes_and_regex_flags_idempotently() {
        let src = r#"
ESC = "a\"\\\n\r\t\0\x1b\u{1f600}"
RE  = /[a-z/b]+/is
"#;
        for w in [40, 100] {
            let out = assert_idempotent(src, w);
            assert!(out.contains(r#""a\"\\\n\r\t\0\x1b"#));
            assert!(out.contains("/[a-z/b]+/is"));
        }
    }
}
