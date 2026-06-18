use anyhow::Result;
use ehwaz::cli::{parse_args, validate_args};
use ehwaz::pipeline;

fn main() -> Result<()> {
    let args = parse_args();
    validate_args(&args)?;
    pipeline::run(&args)?;
    Ok(())
}
