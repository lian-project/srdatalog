// The build front end owns file acquisition. The cost planner owns all
// adoption decisions; the macro rechecks a selected translation in situ.
#[cfg(feature = "shared-filters")]
fn main() -> Result<(), Box<dyn std::error::Error>> {
    use cq_cost::cost::shared_filters;
    use cq_cost_model::record::{Configuration, Target, sha256};
    use std::{env, fs, path::PathBuf};

    for name in [
        "CQ_FILTER_COMPILER_HASH",
        "CQ_FILTER_TRAINING",
        "CQ_FILTER_PROFILE",
    ] {
        println!("cargo:rerun-if-env-changed={name}");
    }
    let file = "../../../applications/ddisasm-full/src/generated.rs";
    println!("cargo:rerun-if-changed={file}");
    println!("cargo:rerun-if-changed=src/lib.rs");
    let generated = fs::read_to_string(file)?;
    let (_, body) = generated
        .split_once("pipeline { $($pipeline)* }")
        .ok_or("missing Datalog pipeline")?;
    let (source, _) = body.split_once("\n    };").ok_or("missing Datalog body")?;
    let configuration = Configuration {
        compiler_hash: env::var("CQ_FILTER_COMPILER_HASH").unwrap_or_default(),
        target: Target::Gpu,
        invocation: sha256(fs::read("src/lib.rs")?),
    };
    let training = env::var("CQ_FILTER_TRAINING")
        .unwrap_or_default()
        .split(',')
        .filter(|s| !s.is_empty())
        .map(String::from)
        .collect();
    let profile = if let Some(path) = env::var_os("CQ_FILTER_PROFILE") {
        let path = PathBuf::from(path);
        println!("cargo:rerun-if-changed={}", path.display());
        Some(serde_json::from_slice(&fs::read(path)?)?)
    } else {
        None
    };
    let choice = shared_filters::advise(
        &syn::parse_str(source)?,
        configuration,
        &training,
        profile.as_ref(),
    )?;
    println!(
        "cargo:warning=shared filters: {:?} scope={}",
        choice.decision,
        serde_json::to_string(&choice.scope)?
    );
    let args = choice.arguments;
    let out = PathBuf::from(env::var_os("OUT_DIR").unwrap());
    fs::write(
        out.join("plan.rs"),
        format!("build_engine!(stratify = ::cq_datalog::passes::stratify({args}););"),
    )?;
    Ok(())
}

#[cfg(not(feature = "shared-filters"))]
fn main() {}
