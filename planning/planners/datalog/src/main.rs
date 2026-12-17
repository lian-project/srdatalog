//! Replay an explicit compiler graph. No target inference or implicit ranking.
use cq_datalog_schedules::relational::Realization;
use cq_lang_datalog_round::Program;
use cq_schedule::symbolic::Bindings;
use cq_stage::Language;
use proc_macro2::TokenStream;
use quote::ToTokens;
use std::{env, fs, path::Path};

const USAGE: &str = "cq-compile (--source QUERY | --physical PHYSICAL) --graph GRAPH --out FILE [--bind SITE=ARM ...]";

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let mut args = env::args().skip(1);
    enum Input {
        Datalog(String),
        Physical(String),
    }
    let (mut source, mut graph, mut out) = (None, None, None);
    let mut choices = Bindings::new();
    while let Some(key) = args.next() {
        if key == "--help" || key == "-h" {
            println!("{USAGE}");
            return Ok(());
        }
        let value = args.next().ok_or(USAGE)?;
        match key.as_str() {
            "--source" if source.is_none() => source = Some(Input::Datalog(value)),
            "--physical" if source.is_none() => source = Some(Input::Physical(value)),
            "--graph" if graph.is_none() => graph = Some(value),
            "--out" if out.is_none() => out = Some(value),
            "--bind" => {
                let (site, arm) = value.split_once('=').ok_or(USAGE)?;
                if choices.insert(site.to_owned(), arm.to_owned()).is_some() {
                    return Err(format!("duplicate binding for {site}").into());
                }
            }
            _ => return Err(format!("unknown or duplicate option {key}\n{USAGE}").into()),
        }
    }
    let path = Path::new(out.as_deref().ok_or(USAGE)?);
    let graph = fs::read_to_string(graph.ok_or(USAGE)?)?;
    let lib = cq_datalog_schedules::library()?;
    let artifact = match source.ok_or(USAGE)? {
        Input::Datalog(file) => {
            let tokens: TokenStream = fs::read_to_string(file)?.parse()?;
            let program = lib
                .search::<_, Program, _>((), &graph, || Ok(tokens.clone()))?
                .replay(&choices)?;
            cq_lang_datalog_round::contract::check(&program)?;
            program.into_token_stream()
        }
        Input::Physical(file) => {
            let text = fs::read_to_string(file)?;
            let program = lib
                .search::<Realization, Realization, _>((), &graph, || {
                    let physical = syn::parse_str(&text)?;
                    let structures = cq_structure_selection::compile(&physical)?;
                    Ok(Realization::new(physical, structures))
                })?
                .replay(&choices)?;
            program.check()?;
            program.into_token_stream()
        }
    };
    cq_cost::artifacts::publish_new(path, artifact.to_string().as_bytes())?;
    Ok(())
}
