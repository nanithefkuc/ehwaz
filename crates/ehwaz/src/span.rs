use crate::arena::{Arena, FileId};

/// Byte-offset span inside a specific source file.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Default)]
pub struct Span {
    pub file: FileId,
    pub start: u32,
    pub end: u32,
}

impl Span {
    #[inline]
    pub const fn new(file: FileId, start: u32, end: u32) -> Self {
        Self { file, start, end }
    }

    #[inline]
    pub const fn dummy() -> Self {
        Self {
            file: FileId::INVALID,
            start: 0,
            end: 0,
        }
    }

    #[inline]
    pub const fn len(self) -> u32 {
        self.end.saturating_sub(self.start)
    }

    #[inline]
    pub const fn is_empty(self) -> bool {
        self.start >= self.end
    }

    #[inline]
    pub const fn is_dummy(self) -> bool {
        !self.file.is_valid()
    }

    pub fn merge(self, other: Span) -> Span {
        if self.is_dummy() {
            return other;
        }
        if other.is_dummy() || self.file != other.file {
            return self;
        }
        Span {
            file: self.file,
            start: self.start.min(other.start),
            end: self.end.max(other.end),
        }
    }
}

/// Source text and precomputed line offsets for one grammar file.
#[derive(Debug, Clone)]
pub struct SourceFile {
    pub id: FileId,
    pub name: String,
    pub text: String,
    line_starts: Vec<u32>,
}

impl SourceFile {
    fn new(id: FileId, name: String, text: String) -> Self {
        let mut line_starts = vec![0u32];
        for (idx, b) in text.bytes().enumerate() {
            if b == b'\n'
                && let Ok(next) = u32::try_from(idx + 1)
            {
                line_starts.push(next);
            }
        }
        Self {
            id,
            name,
            text,
            line_starts,
        }
    }

    /// Return 1-based `(line, col)` for a byte offset.
    pub fn line_col(&self, byte: u32) -> (u32, u32) {
        let clamped = (byte as usize).min(self.text.len()) as u32;
        let line_idx = match self.line_starts.binary_search(&clamped) {
            Ok(i) => i,
            Err(i) => i.saturating_sub(1),
        };
        let line_start = self.line_starts[line_idx] as usize;
        let prefix = self.text.get(line_start..clamped as usize).unwrap_or("");
        let col = prefix.chars().count() as u32 + 1;
        (line_idx as u32 + 1, col)
    }

    /// Return the 1-based line text without trailing newline.
    pub fn line_text(&self, line: u32) -> &str {
        let idx = line.saturating_sub(1) as usize;
        let Some(&start) = self.line_starts.get(idx) else {
            return "";
        };
        let end = self
            .line_starts
            .get(idx + 1)
            .copied()
            .unwrap_or(self.text.len() as u32) as usize;
        let raw = self.text.get(start as usize..end).unwrap_or("");
        raw.trim_end_matches(['\r', '\n'])
    }

    pub fn line_count(&self) -> u32 {
        self.line_starts.len() as u32
    }
}

/// Collection of all source files loaded during a compilation.
#[derive(Debug, Clone, Default)]
pub struct SourceMap {
    files: Arena<FileId, SourceFile>,
}

impl SourceMap {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn add_file(&mut self, name: impl Into<String>, text: impl Into<String>) -> FileId {
        let name = name.into();
        let text = text.into();
        self.files.alloc_with(|id| SourceFile::new(id, name, text))
    }

    pub fn get(&self, id: FileId) -> &SourceFile {
        &self.files[id]
    }

    pub fn try_get(&self, id: FileId) -> Option<&SourceFile> {
        if id.is_valid() {
            self.files.get(id)
        } else {
            None
        }
    }

    pub fn find_by_name(&self, name: &str) -> Option<FileId> {
        self.files
            .iter()
            .find(|(_, f)| f.name == name)
            .map(|(id, _)| id)
    }

    pub fn line_col(&self, file: FileId, byte: u32) -> (u32, u32) {
        self.try_get(file)
            .map(|f| f.line_col(byte))
            .unwrap_or((1, 1))
    }

    pub fn line_text(&self, file: FileId, line: u32) -> &str {
        self.try_get(file).map(|f| f.line_text(line)).unwrap_or("")
    }

    pub fn slice(&self, span: Span) -> &str {
        let Some(file) = self.try_get(span.file) else {
            return "";
        };
        let start = (span.start as usize).min(file.text.len());
        let end = (span.end as usize).clamp(start, file.text.len());
        file.text.get(start..end).unwrap_or("")
    }
}

/// Resolves relative file imports during grammar lowering.
pub trait SourceProvider {
    fn resolve_import(
        &self,
        importer: Option<&str>,
        path: &str,
    ) -> Result<(String, String), String>;
}

/// Filesystem-backed `SourceProvider`.
#[derive(Debug, Default, Clone, Copy)]
pub struct FsSourceProvider;

impl SourceProvider for FsSourceProvider {
    fn resolve_import(
        &self,
        importer: Option<&str>,
        path: &str,
    ) -> Result<(String, String), String> {
        let base = importer
            .and_then(|p| std::path::Path::new(p).parent())
            .unwrap_or_else(|| std::path::Path::new("."));
        let target = base.join(path);
        let canonical = target.canonicalize().unwrap_or_else(|_| target.clone());
        let text = std::fs::read_to_string(&canonical)
            .map_err(|e| format!("failed to read '{}': {e}", target.display()))?;
        Ok((canonical.to_string_lossy().into_owned(), text))
    }
}

/// In-memory `SourceProvider` for unit and integration tests.
#[derive(Debug, Default, Clone)]
pub struct MemorySourceProvider {
    files: std::collections::BTreeMap<String, String>,
}

impl MemorySourceProvider {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn insert(&mut self, name: impl Into<String>, content: impl Into<String>) {
        self.files.insert(name.into(), content.into());
    }
}

impl SourceProvider for MemorySourceProvider {
    fn resolve_import(
        &self,
        importer: Option<&str>,
        path: &str,
    ) -> Result<(String, String), String> {
        if let Some(content) = self.files.get(path) {
            return Ok((path.to_string(), content.clone()));
        }
        if let Some(base) = importer.and_then(|p| std::path::Path::new(p).parent()) {
            let joined = base.join(path).to_string_lossy().into_owned();
            if let Some(content) = self.files.get(&joined) {
                return Ok((joined, content.clone()));
            }
        }
        Err(format!("virtual file not found: '{path}'"))
    }
}
