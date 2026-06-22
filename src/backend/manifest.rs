use crate::canonical::ir::IrDocument;
use crate::util::fingerprint::fingerprint_str;
use serde::{Deserialize, Serialize};

/// Generation manifest for backend output files.
#[derive(Debug, Clone, Serialize, Deserialize, Default)]
pub struct GenerationManifest {
    pub ir_hash: String,
    pub target: String,
    pub backend_version: String,
    pub generated_files: Vec<GeneratedFile>,
}

impl GenerationManifest {
    pub fn new(ir: &IrDocument, target: &str, generated_files: Vec<GeneratedFile>) -> Self {
        let ir_json = serde_json::to_string(ir).unwrap_or_default();

        Self {
            ir_hash: fingerprint_str(ir_json),
            target: target.to_string(),
            backend_version: env!("CARGO_PKG_VERSION").to_string(),
            generated_files,
        }
    }
}

#[derive(Debug, Clone, Serialize, Deserialize, Default)]
pub struct GeneratedFile {
    pub path: String,
    pub regions: Vec<GeneratedRegion>,
}

#[derive(Debug, Clone, Serialize, Deserialize, Default)]
pub struct GeneratedRegion {
    pub owner: String,
    pub start_marker: String,
    pub end_marker: String,
    pub content_hash: String,
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::canonical::ir::IrDocument;

    #[test]
    fn generation_manifest_new_populates_fields() {
        let ir = IrDocument::new("Test");
        let manifest = GenerationManifest::new(&ir, "rust", Vec::new());

        assert_eq!(manifest.target, "rust");
        assert!(!manifest.ir_hash.is_empty());
        assert!(manifest.ir_hash.starts_with("sha256:"));
        assert!(!manifest.backend_version.is_empty());
        assert!(manifest.generated_files.is_empty());
    }

    #[test]
    fn generation_manifest_new_includes_generated_files() {
        let ir = IrDocument::new("Test");
        let files = vec![GeneratedFile {
            path: "parser.rs".to_string(),
            regions: vec![GeneratedRegion {
                owner: "parser".to_string(),
                start_marker: "// <ehwaz:region parser:start>".to_string(),
                end_marker: "// <ehwaz:region parser:end>".to_string(),
                content_hash: "sha256:abc".to_string(),
            }],
        }];
        let manifest = GenerationManifest::new(&ir, "kotlin", files);

        assert_eq!(manifest.target, "kotlin");
        assert_eq!(manifest.generated_files.len(), 1);
        assert_eq!(manifest.generated_files[0].path, "parser.rs");
        assert_eq!(manifest.generated_files[0].regions.len(), 1);
    }

    #[test]
    fn generation_manifest_ir_hash_is_deterministic() {
        let ir = IrDocument::new("Test");
        let m1 = GenerationManifest::new(&ir, "rust", Vec::new());
        let m2 = GenerationManifest::new(&ir, "rust", Vec::new());
        assert_eq!(m1.ir_hash, m2.ir_hash);
    }

    #[test]
    fn generation_manifest_ir_hash_is_same_for_same_ir() {
        let ir = IrDocument::new("Test");
        let m1 = GenerationManifest::new(&ir, "rust", Vec::new());
        let m2 = GenerationManifest::new(&ir, "kotlin", Vec::new());
        // The IR hash is based on the IR serialization, not the target.
        assert_eq!(m1.ir_hash, m2.ir_hash);
    }

    #[test]
    fn generation_manifest_serializes_to_json() {
        let ir = IrDocument::new("Test");
        let manifest = GenerationManifest::new(&ir, "rust", Vec::new());
        let json = serde_json::to_string(&manifest).expect("serialize");
        assert!(json.contains("\"target\":\"rust\""));
        assert!(json.contains("\"ir_hash\""));
        assert!(json.contains("\"backend_version\""));
    }

    #[test]
    fn generated_file_default_has_empty_fields() {
        let file = GeneratedFile::default();
        assert_eq!(file.path, "");
        assert!(file.regions.is_empty());
    }

    #[test]
    fn generated_region_default_has_empty_fields() {
        let region = GeneratedRegion::default();
        assert_eq!(region.owner, "");
        assert_eq!(region.start_marker, "");
        assert_eq!(region.end_marker, "");
        assert_eq!(region.content_hash, "");
    }
}
