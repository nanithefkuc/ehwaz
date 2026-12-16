use crate::span::{SourceMap, Span};
use std::fmt::Write;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Severity {
    Error,
    Warning,
}

impl Severity {
    pub fn as_str(self) -> &'static str {
        match self {
            Severity::Error => "error",
            Severity::Warning => "warning",
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Label {
    pub span: Span,
    pub message: String,
    pub primary: bool,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Diagnostic {
    pub code: &'static str,
    pub severity: Severity,
    pub message: String,
    pub labels: Vec<Label>,
    pub notes: Vec<String>,
}

impl Diagnostic {
    pub fn error(code: &'static str, message: impl Into<String>) -> Self {
        Self {
            code,
            severity: Severity::Error,
            message: message.into(),
            labels: Vec::new(),
            notes: Vec::new(),
        }
    }

    pub fn warning(code: &'static str, message: impl Into<String>) -> Self {
        Self {
            code,
            severity: Severity::Warning,
            message: message.into(),
            labels: Vec::new(),
            notes: Vec::new(),
        }
    }

    pub fn with_label(mut self, span: Span, message: impl Into<String>) -> Self {
        self.labels.push(Label {
            span,
            message: message.into(),
            primary: true,
        });
        self
    }

    pub fn with_secondary(mut self, span: Span, message: impl Into<String>) -> Self {
        self.labels.push(Label {
            span,
            message: message.into(),
            primary: false,
        });
        self
    }

    pub fn with_note(mut self, note: impl Into<String>) -> Self {
        self.notes.push(note.into());
        self
    }

    pub fn render_human(&self, files: &SourceMap, ansi: bool) -> String {
        let mut out = String::new();
        let (bold_sev, reset, bold, cyan) = if ansi {
            let sev_color = match self.severity {
                Severity::Error => "\x1b[1;31m",
                Severity::Warning => "\x1b[1;33m",
            };
            (sev_color, "\x1b[0m", "\x1b[1m", "\x1b[36m")
        } else {
            ("", "", "", "")
        };

        writeln!(
            out,
            "{bold_sev}{}[{}]{reset}: {bold}{}{reset}",
            self.severity.as_str(),
            self.code,
            self.message
        )
        .ok();

        for label in &self.labels {
            if label.span.is_dummy() {
                continue;
            }
            let Some(file) = files.try_get(label.span.file) else {
                continue;
            };
            let (line, col) = file.line_col(label.span.start);
            let (_, end_col_raw) = file.line_col(label.span.end.max(label.span.start));
            let line_str = line.to_string();
            let gutter_w = line_str.len();
            let text = file.line_text(line);
            let line_chars = text.chars().count() as u32;
            let end_col = if label.span.end <= label.span.start {
                col + 1
            } else {
                end_col_raw.min(line_chars + 1).max(col + 1)
            };
            let caret_len = (end_col - col).max(1) as usize;
            let caret_char = if label.primary { '^' } else { '-' };
            let carets: String = std::iter::repeat_n(caret_char, caret_len).collect();
            let pad: String = std::iter::repeat_n(' ', col.saturating_sub(1) as usize).collect();

            writeln!(out, " {cyan}-->{reset} {}:{line}:{col}", file.name).ok();
            writeln!(out, " {:width$} {cyan}|{reset}", "", width = gutter_w).ok();
            writeln!(out, " {cyan}{line_str} |{reset} {text}").ok();
            if label.message.is_empty() {
                writeln!(
                    out,
                    " {:width$} {cyan}|{reset} {pad}{bold_sev}{carets}{reset}",
                    "",
                    width = gutter_w
                )
                .ok();
            } else {
                writeln!(
                    out,
                    " {:width$} {cyan}|{reset} {pad}{bold_sev}{carets} {}{reset}",
                    "",
                    label.message,
                    width = gutter_w
                )
                .ok();
            }
        }

        for note in &self.notes {
            writeln!(out, " {cyan}= note:{reset} {note}").ok();
        }
        out
    }
}

#[derive(Debug, Clone, Default)]
pub struct Diagnostics {
    items: Vec<Diagnostic>,
}

impl Diagnostics {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn push(&mut self, diag: Diagnostic) {
        self.items.push(diag);
    }

    pub fn extend(&mut self, other: impl IntoIterator<Item = Diagnostic>) {
        self.items.extend(other);
    }

    pub fn error(&mut self, code: &'static str, message: impl Into<String>) -> &mut Diagnostic {
        self.items.push(Diagnostic::error(code, message));
        self.items.last_mut().expect("just pushed")
    }

    pub fn warning(&mut self, code: &'static str, message: impl Into<String>) -> &mut Diagnostic {
        self.items.push(Diagnostic::warning(code, message));
        self.items.last_mut().expect("just pushed")
    }

    pub fn has_errors(&self) -> bool {
        self.items.iter().any(|d| d.severity == Severity::Error)
    }

    pub fn is_empty(&self) -> bool {
        self.items.is_empty()
    }

    pub fn len(&self) -> usize {
        self.items.len()
    }

    pub fn iter(&self) -> impl Iterator<Item = &Diagnostic> {
        self.items.iter()
    }

    pub fn errors(&self) -> impl Iterator<Item = &Diagnostic> {
        self.items.iter().filter(|d| d.severity == Severity::Error)
    }

    pub fn warnings(&self) -> impl Iterator<Item = &Diagnostic> {
        self.items
            .iter()
            .filter(|d| d.severity == Severity::Warning)
    }

    pub fn into_vec(self) -> Vec<Diagnostic> {
        self.items
    }

    pub fn render_human(&self, files: &SourceMap, ansi: bool) -> String {
        let mut out = String::new();
        for diag in &self.items {
            out.push_str(&diag.render_human(files, ansi));
        }
        out
    }

    pub fn render_json(&self, files: &SourceMap) -> String {
        let mut out = String::from("[");
        for (i, d) in self.items.iter().enumerate() {
            if i > 0 {
                out.push(',');
            }
            out.push('{');
            write!(
                out,
                "\"code\":\"{}\",\"severity\":\"{}\",\"message\":\"{}\"",
                json_escape(d.code),
                d.severity.as_str(),
                json_escape(&d.message)
            )
            .ok();
            out.push_str(",\"labels\":[");
            for (li, l) in d.labels.iter().enumerate() {
                if li > 0 {
                    out.push(',');
                }
                let file_name = files
                    .try_get(l.span.file)
                    .map(|f| f.name.as_str())
                    .unwrap_or("");
                let (line, col) = files.line_col(l.span.file, l.span.start);
                write!(
                    out,
                    "{{\"file\":\"{}\",\"start\":{},\"end\":{},\"line\":{},\"col\":{},\"primary\":{},\"message\":\"{}\"}}",
                    json_escape(file_name),
                    l.span.start,
                    l.span.end,
                    line,
                    col,
                    l.primary,
                    json_escape(&l.message)
                )
                .ok();
            }
            out.push_str("],\"notes\":[");
            for (ni, n) in d.notes.iter().enumerate() {
                if ni > 0 {
                    out.push(',');
                }
                write!(out, "\"{}\"", json_escape(n)).ok();
            }
            out.push_str("]}");
        }
        out.push(']');
        out
    }
}

fn json_escape(s: &str) -> String {
    let mut out = String::with_capacity(s.len());
    for ch in s.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if c.is_control() => {
                write!(out, "\\u{:04x}", c as u32).ok();
            }
            c => out.push(c),
        }
    }
    out
}
