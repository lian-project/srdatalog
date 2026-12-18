//! Replace the entire analysis + assembly graph, keeping only the sink ABI.
use cq_cost::cost::formula::{
    native::{Compiler, Provider, register},
    schedule::{Decisions, Library},
};
use cq_cost_model::record::{ExportError, Result};
use cq_schedule::contract::Pass;
use std::rc::Rc;

pub fn compiler<P: Provider>(build: fn(&P::Plan) -> P::Program) -> Result<Compiler<P::Output>> {
    let mut lib = Library::default();
    lib.pass("assemble", move |_, args| {
        syn::parse2::<syn::parse::Nothing>(args)?;
        Ok(move |_: &P::Goal, _: &mut Decisions| {
            Ok(Pass::<Rc<P::Plan>, P::Program, P::Goal, ExportError>::checked(
                |_, plan| Ok(Rc::clone(plan)),
                move |plan, _| Ok(build(&plan)),
                |_, plan, packet| P::check(packet, plan),
            ))
        })
    })?;
    Compiler::new(register::<P>(), &lib, "fn(x) { y <- assemble(x); return y; }")
}
