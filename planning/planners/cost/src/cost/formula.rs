//! Offline residualization. The model supplies facts and checked winners;
//! only a trusted Rust composition supplies invocations. No extension registry,
//! file access or cost calculation is needed during expansion.
use super::{error, round, solve};
use cq_cost_model::{
    AdviceReport, Proposals, Space,
    estimate::Profile,
    record::{CheckedIr, DatasetIdentity, Origin, PlannerInput, Result, SourceForm, Target},
};
use cq_datalog_configuration::{DatalogConfiguration, passes};
use cq_evidence::DatasetEvidence;
use cq_pipeline::Configuration;
use quote::{ToTokens, quote};
use serde::Serialize;
use std::collections::BTreeMap;

mod device;
pub mod feedback;
mod parallel;
mod tuning;
pub use device::{Maintenance, Recursion, Scheduling};
pub use parallel::Parallel;
pub use tuning::{Delivery, HostRates, Pool, Price, Serial, Tuning, Variant};

#[derive(Serialize)]
pub struct Formula {
    pub report: AdviceReport,
    /// Replayable named program, without source or an evidence attachment.
    pub pipeline: String,
    pub pipeline_hash: String,
    pub tuning: Tuning,
    pub scheduling: BTreeMap<usize, Scheduling>,
    pub maintenance: BTreeMap<String, Maintenance>,
    pub parallel: Option<Parallel>,
    pub serial: BTreeMap<usize, Serial>,
}

/// One environment for the whole fork. `recorded` owns the target ABI;
/// `planned` owns the new demand and order witnesses, not yet device layouts.
pub struct Environment<'a, 'm> {
    pub input: &'a PlannerInput,
    pub report: &'a AdviceReport,
    pub proposals: &'a Proposals<'m>,
    pub recorded: &'a round::Program,
    pub planned: &'a round::Program,
    pub orders: &'a [cq_datalog_incremental::RulePlan],
    pub tuning: &'a Tuning,
}

/// A composition crate may replace the entire program or individual queues.
/// Routes are complete CQ programs indexed by Incremental variant, never by
/// the changing position of a rule among key and view holes.
#[derive(Default)]
pub struct Assembly {
    pub program: DatalogConfiguration,
    pub routes: BTreeMap<usize, Configuration>,
    pub scheduling: BTreeMap<usize, Scheduling>,
    pub maintenance: BTreeMap<String, Maintenance>,
    pub parallel: Option<Parallel>,
    pub serial: BTreeMap<usize, Serial>,
}

impl Assembly {
    /// Copy the fallback only on the first edit to this particular branch.
    pub fn branch(&mut self, variant: usize) -> &mut Configuration {
        self.routes
            .entry(variant)
            .or_insert_with(|| self.program.cq.clone().unwrap_or_default())
    }

    fn residual(mut self, report: AdviceReport, variants: usize, tuning: &Tuning) -> Result<Formula> {
        if !self.routes.is_empty() {
            let mut entries = Vec::with_capacity(self.routes.len());
            let terminals = self.program.terminals.clone().unwrap_or_default();
            let fallback =
                cq_datalog_fork::resolve_cq(self.program.cq.clone().unwrap_or_default())?;
            let abi = terminals.interface(&fallback)?;
            for (variant, route) in self.routes {
                if variant >= variants {
                    return Err(error(format!("unknown route variant {variant}")));
                }
                if !terminals.interface(&cq_datalog_fork::resolve_cq(route.clone())?)?.shares_storage(abi) {
                    return Err(error(format!(
                        "variant {variant} changes the fork terminal ABI"
                    )));
                }
                let at = syn::Index::from(variant);
                entries.push(quote!(#at => #route));
            }
            // Both consumers must see exactly the same role indices and paths.
            let packet = quote!(routes = [#(#entries),*];);
            let mut defaults = DatalogConfiguration::defaults();
            for (owner, default) in [
                (&mut self.program.storage, &mut defaults.storage),
                (&mut self.program.fork, &mut defaults.fork),
            ] {
                owner
                    .get_or_insert_with(|| default.take().unwrap())
                    .arguments
                    .extend(packet.clone());
            }
        }
        let pipeline = self.program.to_token_stream().to_string();
        syn::parse_str::<DatalogConfiguration>(&pipeline)?.resolve_entry(false)?;
        Ok(Formula {
            report,
            pipeline_hash: cq_cost_model::record::sha256(&pipeline),
            tuning: tuning.clone(),
            pipeline,
            scheduling: self.scheduling,
            maintenance: self.maintenance,
            parallel: self.parallel,
            serial: self.serial,
        })
    }
}

impl Environment<'_, '_> {
    /// The stock family is just one client of the open composition interface.
    pub fn standard(&self) -> Result<Assembly> {
        let mut source: round::incremental::source::Program = syn::parse_str(&self.input.source)?;
        source.declared_evidence = None;
        let hash = passes::shared_filter_hash(&source);
        let inc = &self.recorded.storage.incremental;
        let mut packet = passes::incremental_packet(inc.driver, self.orders);
        if !inc.strata.source.invariants.is_empty() {
            packet.extend(quote!(hoist_invariants;));
        }
        let mut program = DatalogConfiguration::defaults();
        program.stratify.as_mut().unwrap().arguments = quote!(source_hash(#hash));
        program.incremental.as_mut().unwrap().arguments = packet;
        program.cq = Some(cq_datalog_fork::cq_defaults());
        let mut assembly = Assembly {
            program,
            ..Assembly::default()
        };
        match self.input.configuration.target {
            Target::Gpu => device::assemble(self, &mut assembly)?,
            Target::CpuPar => {
                parallel::assemble(self, &mut assembly)?;
                for (&variant, pin) in &self.tuning.variants {
                    if pin.grain.is_some() || pin.inline_below.is_some() {
                        assembly.tune_parallel_scan(variant, pin.grain, pin.inline_below)?;
                    }
                }
            }
            Target::Cpu => tuning::serial(self, &mut assembly)?,
        }
        Ok(assembly)
    }
}

/// Supply a Rust function from a separate composition crate. The result is
/// data (the selected macro program), never executable text from the profile.
pub fn plan_with(
    input: &PlannerInput,
    evidence: &DatasetEvidence,
    profile: Option<&Profile>,
    space: Space,
    compose: impl FnOnce(&Environment<'_, '_>) -> Result<Assembly>,
) -> Result<Formula> {
    plan_constrained(input, evidence, profile, space, &Tuning::default(), compose)
}

/// Constraints restrict the search; they cannot change the input program,
/// introduce new evidence or manufacture a physical witness.
pub fn plan_constrained(
    input: &PlannerInput,
    evidence: &DatasetEvidence,
    profile: Option<&Profile>,
    space: Space,
    tuning: &Tuning,
    compose: impl FnOnce(&Environment<'_, '_>) -> Result<Assembly>,
) -> Result<Formula> {
    if !matches!(
        input.checked_ir,
        CheckedIr::Datalog {
            source_form: SourceForm::Authored,
            ..
        }
    ) {
        return Err(error(
            "a Datalog formula requires a record with its authored Source",
        ));
    }
    if !matches!(input.identity.dataset, DatasetIdentity::Bound { .. }) {
        return Err(error("a formula requires dataset-bound evidence"));
    }
    let target = match input.configuration.target {
        Target::Gpu => "gpu",
        Target::Cpu => "cpu",
        Target::CpuPar => "cpu-par",
    };
    solve(
        input,
        evidence,
        target,
        space,
        profile,
        &tuning.order_pins(input)?,
        |report, proposals, recorded, compiled| {
            let (Some(recorded), Some((orders, planned))) = (recorded, compiled) else {
                return Err(error("missing production Datalog compilation"));
            };
            let assembly = compose(&Environment {
                input,
                report: &report,
                proposals,
                recorded,
                planned,
                orders,
                tuning,
            })?;
            assembly.residual(report, planned.storage.incremental.variants.len(), tuning)
        },
    )
}

pub fn plan(
    input: &PlannerInput,
    evidence: &DatasetEvidence,
    profile: Option<&Profile>,
    space: Space,
) -> Result<Formula> {
    plan_with(input, evidence, profile, space, |env| env.standard())
}

pub fn gpu(
    input: &PlannerInput,
    evidence: &DatasetEvidence,
    profile: Option<&Profile>,
) -> Result<Formula> {
    if input.configuration.target != Target::Gpu {
        return Err(error("GPU formula requires a consumed GPU record"));
    }
    plan(input, evidence, profile, Space::default())
}
