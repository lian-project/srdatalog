//! `cq-compile --choose`: bind the sites that the command line leaves open.
use cq_cost_model::record::ExportError;
use cq_datalog_schedules::strides::Run;
use cq_schedule::{
    policy,
    symbolic::{Bindings, Search},
};

/// Replay exactly, or take the first option of every site without a binding.
pub fn resolve<T>(
    plans: Search<'_, T, ExportError>,
    pins: Bindings,
    choose: bool,
    run: Option<&Run>,
) -> Result<T, Box<dyn std::error::Error>> {
    if !choose {
        return Ok(plans.replay(&pins)?);
    }
    let first = policy::anytime(plans.constrain(pins), 1, |_| Ok(true), |_| Ok(()), Ok)?;
    let (bindings, plan) = first.incumbent.ok_or("no plan satisfies the bindings")?;
    println!("{}", serde_json::to_string_pretty(&bindings)?);
    for (site, quote) in run.map(Run::quotes).unwrap_or_default() {
        let Some(chosen) = bindings.get(&site) else {
            continue;
        };
        let options = quote.arms.iter().map(|arm| match arm.seconds {
            Some(seconds) if seconds < 1e3 => format!("{} {:.1} ms", arm.label, seconds * 1e3),
            Some(_) => format!("{} over 1000 s", arm.label),
            None => format!("{} no estimate", arm.label),
        });
        eprintln!(
            "{site} = {chosen}  ({})",
            options.collect::<Vec<_>>().join(", ")
        );
    }
    Ok(plan)
}
