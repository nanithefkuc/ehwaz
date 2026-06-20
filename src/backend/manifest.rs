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
