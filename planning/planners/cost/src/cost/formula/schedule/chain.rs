//! Datalog adapters for the compiler-independent graph language.
use super::{
    CodegenPlan, ExportError, Library, PlannerInput, PlanningContext, Profile, Program, Result,
    RuleContext, Rules, Schedule, Scope, Space, Statement, Target, bind_with, error, replay,
};
use cq_cost_model::AdviceReport;
use cq_evidence::DatasetEvidence;
use cq_pipeline::Configuration;
use cq_schedule_graph::{Executable, Parameters};
use std::{any::TypeId, rc::Rc};
use syn::{
    Token,
    parse::{ParseStream, Parser},
};
/// Goals for whole-program graphs are distinct from variant goals.
#[derive(Clone, Copy)]
pub struct TargetContext {
    pub target: Target,
}

/// A checked planner policy and a specialized, independently typed backend.
pub struct Backend<A, B> {
    policy: Schedule,
    graph: Executable<A, B, ExportError>,
}
impl<A: 'static, B: 'static> Backend<A, B> {
    /// `lower` owns the conversion from the checked solution to the first IR.
    /// A custom backend owns its output contract, not the stock macro ABI.
    pub fn plan_with(
        &self,
        input: &PlannerInput,
        evidence: &DatasetEvidence,
        profile: Option<&Profile>,
        space: Space,
        lower: impl FnOnce(&PlanningContext<'_, '_>) -> Result<A>,
    ) -> Result<(AdviceReport, B)> {
        self.policy
            .realize(input, evidence, profile, space, lower, |x| {
                self.graph.run(x)
            })
    }
}

impl Library {
    pub(super) fn pass_pipeline(
        &self,
        p: ParseStream,
        scope: &Parameters,
    ) -> syn::Result<Statement> {
        let graph = self.function::<Configuration, Configuration, RuleContext>(p, scope)?;
        Ok(Statement::elaborate(move |input, ids, facts| {
            let mut routes = Vec::with_capacity(ids.len());
            for &variant in ids.iter() {
                let goal = RuleContext {
                    target: input.configuration.target,
                    variant,
                };
                routes.push((variant, graph.specialize(&goal, facts)?));
            }
            Ok(Rc::new(move |_, assembly| {
                for (variant, graph) in &routes {
                    let slot = assembly.rule_pipeline(*variant);
                    *slot = graph.run(std::mem::take(slot))?;
                }
                Ok(())
            }))
        }))
    }

    /// Bind a complete program (manual or selected) before optimizing.
    pub fn backend<A: 'static, B: 'static>(
        &self,
        input: &PlannerInput,
        program: &Program,
        source: &str,
    ) -> Result<Backend<A, B>> {
        let graph = (|p: ParseStream| {
            p.parse::<Token![fn]>()?;
            self.function::<A, B, TargetContext>(p, &[])
        })
        .parse_str(source)?;
        let clauses =
            replay(&Rules::new(input), &Scope(None), program).map_err(|e| error(e.to_string()))?;
        let goal = TargetContext {
            target: input.configuration.target,
        };
        let (mut policy, graph) =
            bind_with(input, clauses, |facts| graph.specialize(&goal, facts))?;
        if !policy.edits.is_empty() && TypeId::of::<A>() != TypeId::of::<CodegenPlan>() {
            return Err(error("assembly edits require an Assembly input port"));
        }
        policy
            .input_hash
            .get_or_insert_with(|| input.input_hash.clone());
        for offer in &self.2 {
            offer.clone().link(&mut policy.offers);
        }
        Ok(Backend { policy, graph })
    }
}
