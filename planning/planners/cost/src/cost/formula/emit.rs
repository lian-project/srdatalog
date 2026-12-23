//! Macro ABI. No candidate search or pricing takes place here.
use super::{MacroAssembly, DatalogConfiguration, LoweringContext, Result};
use cq_datalog_configuration::passes;
use quote::quote;

#[cfg(feature = "stock")]
mod stock;
#[cfg(feature = "stock")]
pub use stock::{bind_serial, serial_base};
#[cfg(feature = "stock")]
pub(super) use stock::{device, device_route, parallel, serial};

/// Replay the solved logical program, including its specialization, driver,
/// adopted orders and invariant hoists. The caller owns the physical passes
/// and queues; the macro planner checks the completed assembly.
pub fn common(env: &LoweringContext<'_>) -> Result<MacroAssembly> {
    common_with_roots(env, None)
}

fn common_with_roots(env: &LoweringContext<'_>, factors: Option<&[usize]>) -> Result<MacroAssembly> {
    let inc = &env.recorded().storage.seminaive;
    let (mut source, specialization) = passes::replay_specialization(&inc.strata)?;
    source.declared_evidence = None;
    let hash = passes::shared_filter_hash(&source);
    let mut packet = crate::cost::advice::replay_packet(inc, env.orders(), factors);
    if !inc.strata.source.invariants.is_empty() {
        packet.extend(quote!(hoist_invariants;));
    }
    let mut program = DatalogConfiguration::defaults();
    program.stratify.as_mut().unwrap().arguments = quote!(source_hash(#hash));
    program.specialize.as_mut().unwrap().arguments = specialization;
    program.seminaive.as_mut().unwrap().arguments = packet;
    program.cq = Some(cq_datalog_fork::cq_defaults());
    Ok(MacroAssembly {
        program: program.into(),
        routes: Default::default(),
    })
}
