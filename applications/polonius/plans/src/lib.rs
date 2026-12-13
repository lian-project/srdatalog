//! `round = [.., ::polonius_plans::record(TAG)]`: an identity Round rewrite
//! that, when `POLONIUS_PLAN_DUMP=DIR` is set during expansion, writes the
//! checked Round program and every rule hole's checked VO under `DIR/TAG/`:
//! - `round.ir`: the complete checked Round (Storage, layouts, strata, holes);
//! - `plans.tsv`: per stratum and rule hole, the variant's execution order
//!   (source body items, the delta occurrence marked `Δ`) and its VO steps;
//! - `layouts.tsv`: every full and delta layout (relation, column order, key);
//! - `vo/<rule>@<delta>#<hole>.vo`: the hole's checked VO.
//!
//! The VO is the one the hole's own plan invocation computes
//! (`cq_planning::prefix_valuation` with the recorded arguments). The Round
//! is returned unchanged, so the build's generated code does not depend on
//! whether the dump is enabled.
use cq_lang_datalog_round::Program;
use proc_macro::TokenStream;
use quote::ToTokens;
use std::{error::Error, fmt::Write as _, fs, path::Path};

#[proc_macro]
pub fn record(input: TokenStream) -> TokenStream {
    cq_stage::rewrite::<Program>(input.into(), |round, args| {
        let tag: syn::Ident = syn::parse2(args)?;
        if let Some(directory) = std::env::var_os("POLONIUS_PLAN_DUMP") {
            write(round, &Path::new(&directory).join(tag.to_string()))
                .map_err(|error| syn::Error::new(tag.span(), format!("POLONIUS_PLAN_DUMP: {error}")))?;
        }
        Ok(round.clone())
    })
    .into()
}

fn compact(tokens: &impl ToTokens) -> String {
    let text = tokens.to_token_stream().to_string().split_whitespace().collect::<Vec<_>>().join(" ");
    text.replace(" , ", ", ").replace(" (", "(").replace("( ", "(").replace(" )", ")")
}

fn write(round: &Program, directory: &Path) -> Result<(), Box<dyn Error>> {
    fs::create_dir_all(directory.join("vo"))?;
    fs::write(directory.join("round.ir"), round.to_token_stream().to_string())?;
    let incremental = &round.storage.incremental;
    let source = &incremental.strata.source;
    let mut plans = String::from("stratum\tkind\thole\trule\tdelta\texecution_order\tpositive_order\tvo_steps\n");
    for (index, stratum) in round.context.strata.iter().enumerate() {
        for (kind, holes) in [("seed", &stratum.seeds), ("step", &stratum.steps)] {
            for rule_hole in holes {
                let variant = &incremental.variants[rule_hole.variant];
                let rule = &source.rules[variant.rule];
                let label = source.labels[variant.rule]
                    .as_ref()
                    .map_or_else(|| format!("rule{}", variant.rule), ToString::to_string);
                let delta = variant.delta.map_or_else(|| "seed".to_owned(), |delta| delta.to_string());
                let body: Vec<_> = rule.body.iter().collect();
                let order = variant
                    .order
                    .iter()
                    .map(|&position| {
                        let mark = if Some(position) == variant.delta { "Δ" } else { "" };
                        format!("{mark}{}", compact(body[position]))
                    })
                    .collect::<Vec<_>>()
                    .join(" ; ");
                let hole = &round.holes[rule_hole.hole];
                let positive = hole.planning.as_ref().map_or_else(String::new, |planning| format!("{:?}", planning.order));
                let pipeline = hole.invocation_pipeline()?;
                let plan = hole.plan.ok_or("rule hole without a plan invocation")?;
                let options: cq_planning::PlanOptions = syn::parse2(pipeline.passes[plan].arguments.clone())?;
                let (cq, valuation) = cq_planning::prefix_valuation(&hole.cq, &options)?;
                cq_lang_vo::contract::check(&cq, &valuation)?;
                fs::write(
                    directory.join("vo").join(format!("{label}@{delta}#{}.vo", rule_hole.hole)),
                    valuation.to_token_stream().to_string(),
                )?;
                let steps = valuation.valuation.steps.iter().map(compact).collect::<Vec<_>>().join(" ; ");
                writeln!(
                    plans,
                    "{index}\t{kind}\t{}\t{label}\t{delta}\t{order}\t{positive}\t{steps}",
                    rule_hole.hole
                )?;
            }
        }
    }
    fs::write(directory.join("plans.tsv"), plans)?;
    let mut layouts = String::from("kind\trelation\tlayout\tcolumns\tkey\tprovider\n");
    for (kind, list) in [("full", &round.context.layouts), ("delta", &round.context.delta_layouts)] {
        for layout in list {
            let declaration = &round.context.relations[layout.relation].declaration;
            let names: Vec<_> = declaration.columns.iter().map(|column| compact(&column.name)).collect();
            let columns = layout.columns.iter().map(|&column| names[column].clone()).collect::<Vec<_>>().join(",");
            writeln!(
                layouts,
                "{kind}\t{}\t{}\t{columns}\t{}\t@{} as {}",
                declaration.name,
                layout.name,
                layout.key,
                layout.provider.token,
                compact(&layout.provider.ty)
            )?;
        }
    }
    fs::write(directory.join("layouts.tsv"), layouts)?;
    Ok(())
}
