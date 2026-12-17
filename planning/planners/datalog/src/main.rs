//! Replay an explicit compiler graph. No target inference or implicit ranking.
use cq_lang_datalog_round::Program;
use cq_schedule::symbolic::Bindings;
use proc_macro2::TokenStream;
use quote::ToTokens;
use std::{env, fs, path::Path};

const USAGE: &str =
    "cq-compile --source QUERY --graph GRAPH --out FILE.round [--bind SITE=ARM ...]";

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let mut args = env::args().skip(1);
    let (mut source, mut graph, mut out) = (None, None, None);
    let mut choices = Bindings::new();
    while let Some(key) = args.next() {
        if key == "--help" || key == "-h" {
            println!("{USAGE}");
            return Ok(());
        }
        let value = args.next().ok_or(USAGE)?;
        match key.as_str() {
            "--source" if source.is_none() => source = Some(value),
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
    let tokens: TokenStream = fs::read_to_string(source.ok_or(USAGE)?)?.parse()?;
    let plans = cq_datalog_schedules::library()?
        .implementations::<_, Program, _>((), &graph, || Ok(tokens.clone()))?
        .constrain(Bindings::new())?;
    let program = plans.replay(&choices)?;
    cq_lang_datalog_round::contract::check(&program)?;
    cq_cost::artifacts::publish_new(path, program.into_token_stream().to_string().as_bytes())?;
    Ok(())
}
