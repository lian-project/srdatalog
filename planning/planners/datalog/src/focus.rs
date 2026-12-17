//! A rule embeds a child computation, not a second scheduling language.
use super::{Library, compiler::Compiler};
use cq_cost_model::record::{ExportError, Result};
use cq_datalog_incremental::OrderAtom;
use cq_lang_datalog_round::{Program, incremental::strata};
use cq_schedule::contract::Optimization;
use cq_stage::Language;
use cq_stage_schedule::{Boundary, RegionInput, residual};
use std::rc::Rc;
use syn::{
    Ident, Token,
    parse::{ParseStream, Parser},
};
struct Rule {
    label: Ident,
    delta: Option<OrderAtom>,
}

impl Rule {
    fn parse(p: ParseStream) -> syn::Result<Self> {
        let label = p.parse()?;
        p.parse::<Token![,]>()?;
        let version = p.parse::<Ident>()?;
        let delta = if version == "seed" {
            None
        } else if version == "delta" {
            let body;
            syn::parenthesized!(body in p);
            let atom = body.parse::<OrderAtom>()?;
            if atom.columns.is_some() || !body.is_empty() {
                return Err(body.error("expected a single delta occurrence"));
            }
            Some(atom)
        } else {
            return Err(syn::Error::new(
                version.span(),
                "expected seed or delta(Relation@clause)",
            ));
        };
        p.parse::<Token![,]>()?;
        Ok(Self { label, delta })
    }

    fn hole(&self, program: &Program) -> Result<usize> {
        let inc = &program.storage.incremental;
        let source = &inc.strata.source;
        let rule = source
            .labels
            .iter()
            .position(|l| l.as_ref() == Some(&self.label))
            .ok_or_else(|| ExportError(format!("no rule named `{}`", self.label)))?;
        let delta = if let Some(atom) = &self.delta {
            // As in Incremental advice, @n is an authored body clause, NOT a
            // position in the reordered or view-specialized CQ.
            let erased = source
                .specialized()
                .then(|| strata::views::erase(&inc.strata))
                .transpose()?;
            let authored = &erased.as_ref().unwrap_or(&inc.strata).source.rules[rule];
            let position = atom.resolve_in(&authored.body)?;
            Some(
                strata::source::views::clause_map(authored, &source.rules[rule])[position]
                    .ok_or_else(|| {
                        ExportError("delta occurrence was removed by specialization".into())
                    })?,
            )
        } else {
            None
        };
        let mut hits = program
            .context
            .strata
            .iter()
            .flat_map(|s| s.seeds.iter().chain(&s.steps))
            .filter(|r| {
                let v = &inc.variants[r.variant];
                v.rule == rule && v.delta == delta
            });
        let Some(hit) = hits.next().filter(|_| hits.next().is_none()) else {
            return Err(ExportError(format!(
                "expected one matching version of `{}`",
                self.label
            )));
        };
        Ok(hit.hole)
    }
}

struct Frame<B> {
    parent: Program,
    index: usize,
    position: usize,
    before: Rc<B>,
}

fn plug<B: Boundary>(
    compiler: &Compiler,
    frame: &Frame<B::Program>,
    output: B::Program,
) -> Result<(Program, bool)> {
    let Some(invocation) = residual::<B>(&frame.before, &output)? else {
        return Ok((frame.parent.clone(), false));
    };
    let passes = &frame.parent.holes[frame.index].pipeline.passes;
    if passes[frame.position..]
        .iter()
        .any(|op| compiler.stages.is_residual(op))
    {
        return Err(ExportError(
            "cannot invalidate a downstream schedule".into(),
        ));
    }
    let mut result = frame.parent.clone();
    let position = frame.position;
    let hole = &mut result.holes[frame.index];
    hole.pipeline.passes.insert(position, invocation);
    // The owner of advice and of authorized facts moves with the pass.
    if let Some(plan) = &mut hole.plan
        && position <= *plan
    {
        *plan += 1;
    }
    if position <= hole.lower {
        hole.lower += 1;
    }
    Ok((result, true))
}

pub(super) fn boundary<B: Boundary>(
    lib: &mut Library,
    name: &str,
    compiler: Rc<Compiler>,
) -> Result<()> {
    register::<_, B, _>(lib, name, compiler, Compiler::point::<B>, |before| {
        B::fresh(before)
    })
}

pub(super) fn region<A: Language + Clone + 'static, B: Boundary>(
    lib: &mut Library,
    name: &str,
    compiler: Rc<Compiler>,
) -> Result<()> {
    register::<_, B, _>(
        lib,
        name,
        compiler,
        Compiler::segment::<A, B>,
        RegionInput::clone,
    )
}

fn register<A: 'static, B: Boundary, Source: 'static>(
    lib: &mut Library,
    name: &str,
    compiler: Rc<Compiler>,
    extract: fn(&Compiler, &cq_lang_datalog_round::Hole) -> Result<(Source, Rc<B::Program>, usize)>,
    fresh: fn(&Source) -> A,
) -> Result<()> {
    lib.optimization::<Program, Program, ()>(name, move |names, args| {
        let project = Rc::clone(&compiler);
        let check = Rc::clone(&compiler);
        let (rule, child) =
            (|p: ParseStream| Ok((Rule::parse(p)?, names.subgraph::<A, B::Program, ()>(p)?)))
                .parse2(args)?;
        Ok(Optimization::nested(
            move |_, parent: Program| {
                parent.check()?;
                let index = rule.hole(&parent)?;
                let (source, before, position) = extract(&project, &parent.holes[index])?;
                let frame = Frame {
                    parent,
                    index,
                    position,
                    before,
                };
                Ok(((), source, frame))
            },
            move |goal, source| child(goal, Box::new(move || Ok(fresh(&source)))),
            move |_, frame, output| plug::<B>(&check, frame, output),
            |_, frame, &changed, result| {
                if changed {
                    result.check()?;
                    Program::check_rewrite(&frame.parent, result)?;
                }
                Ok(())
            },
        ))
    })
}
