//! Repartition a synchronous phase without changing the visit order. The
//! private IR forgets barriers, not the seed/step or component boundary.
use super::Library;
use cq_cost_model::record::{ExportError, Result};
use cq_lang_datalog_round::{
    self as round, Program,
    schedule::{SEED, STEP, SYNCHRONOUS, Wave},
};
use cq_schedule::{
    contract::{Observation, Optimization, Pass},
    symbolic::{Expression, Search},
};
use proc_macro2::{Span, TokenStream};
use std::{num::NonZeroUsize, rc::Rc};
use syn::{Ident, LitInt, parse::Nothing};

#[derive(Clone)]
struct PhaseOrder(Vec<[Vec<usize>; 2]>);

fn visits<'a>(waves: &'a [Wave], phase: &'static str) -> impl Iterator<Item = usize> + 'a {
    waves
        .iter()
        .filter(move |w| w.phase == phase)
        .flat_map(|w| w.holes.iter().copied())
}

impl PhaseOrder {
    fn check(&self, program: &Program) -> Result<()> {
        let strata = &program.schedule.strata;
        if program.schedule.progress != SYNCHRONOUS
            || self.0.len() != strata.len()
            || !self.0.iter().zip(strata).all(|(orders, s)| {
                [SEED, STEP]
                    .into_iter()
                    .zip(orders)
                    .all(|(phase, order)| visits(&s.waves, phase).eq(order.iter().copied()))
            })
        {
            return Err(ExportError(
                "expected the same synchronous phase order".into(),
            ));
        }
        Ok(())
    }
}

fn width(args: TokenStream) -> Result<NonZeroUsize> {
    let n: LitInt = syn::parse2(args)?;
    NonZeroUsize::new(n.base10_parse()?)
        .ok_or_else(|| ExportError("wave width must be positive".into()))
}

fn bounded(program: &Program, width: NonZeroUsize) -> Result<()> {
    if program
        .schedule
        .strata
        .iter()
        .flat_map(|s| &s.waves)
        .any(|w| w.holes.len() > width.get())
    {
        return Err(ExportError(format!("wave exceeds width {width}")));
    }
    Ok(())
}

fn order() -> Observation<Program, PhaseOrder, (), ExportError> {
    Observation::checked(
        |_, program: &Program| {
            round::contract::check(program)?;
            Ok(PhaseOrder(
                program
                    .schedule
                    .strata
                    .iter()
                    .map(|s| [SEED, STEP].map(|phase| visits(&s.waves, phase).collect()))
                    .collect(),
            ))
        },
        |_, program, order| order.check(program),
    )
}

fn regroup(mut program: Program, order: &PhaseOrder, n: NonZeroUsize) -> Program {
    for (i, phases) in order.0.iter().enumerate() {
        let waves = [SEED, STEP]
            .into_iter()
            .zip(phases)
            .flat_map(|(phase, holes)| {
                holes.chunks(n.get()).map(move |chunk| Wave {
                    phase: Ident::new(phase, Span::call_site()),
                    holes: chunk.to_vec(),
                })
            })
            .collect();
        program.schedule = program.schedule.with_stratum_waves(i, waves, &program.context);
    }
    program
}

fn check_batch(order: &PhaseOrder, n: NonZeroUsize, program: &Program) -> Result<()> {
    let strata = &program.schedule.strata;
    if program.schedule.progress != SYNCHRONOUS || order.0.len() != strata.len()
        || !order.0.iter().zip(strata).all(|(phases, stratum)| {
            [SEED, STEP].into_iter().zip(phases).all(|(phase, visits)| {
                stratum.waves.iter().filter(|wave| wave.phase == phase)
                    .map(|wave| wave.holes.as_slice()).eq(visits.chunks(n.get()))
            })
        })
    {
        return Err(ExportError("lowering changed the requested wave partition".into()));
    }
    Ok(())
}

fn batch(n: NonZeroUsize) -> Pass<(Program, PhaseOrder), Program, (), ExportError> {
    Pass::checked(
        |_, (program, order): &(Program, PhaseOrder)| order.check(program),
        move |(program, order), _| {
            let result = regroup(program, &order, n);
            check_batch(&order, n, &result)?;
            Ok(result)
        },
        |_, _, program| {
            round::contract::check(program)?;
            Ok(())
        },
    )
}

fn batching(site: String) -> Optimization<Program, Program, (), ExportError> {
    let observe = order();
    Optimization::checked(
        move |goal, program| observe.run(goal, program).map(Rc::new),
        move |_, program, phases| {
            let largest = phases.0.iter().flatten().map(Vec::len).max().unwrap_or(0);
            if largest <= 1 {
                return Search::pure((program, None));
            }
            let cases = (1..=largest)
                .filter_map(NonZeroUsize::new)
                .map(|n| (n.to_string(), Expression::generate(move || Ok(n))))
                .collect();
            match Expression::choose(site.clone(), cases) {
                Ok(widths) => widths.then(move |n| Ok((program.clone(), Some(n)))).into(),
                Err(e) => Search::invalid(e),
            }
        },
        |_, phases, (program, width)| {
            phases.check(program)?;
            Ok((Rc::clone(phases), *width))
        },
        |(program, _), (phases, width)| Ok(match width {
            Some(n) => regroup(program, phases, *n),
            None => program,
        }),
        |_, phases, (_, width), program| {
            if let Some(n) = width {
                check_batch(phases, *n, program)?;
                round::contract::check(program)?;
            } else {
                phases.check(program)?;
            }
            Ok(())
        },
    )
}

/// Enumerate only distinct uniform batchings of this checked synchronous
/// Round. A phase never crosses a component or a seed/step boundary. If
/// every phase is already a singleton there is no decision to record.
pub fn batches(site: &str, program: Program) -> Search<'static, Program, ExportError> {
    batching(site.to_owned()).run(&(), program)
}

pub fn library() -> Result<Library> {
    let mut lib = Library::default();
    lib.analysis::<Program, PhaseOrder, (), _>("order", |_, args| {
        syn::parse2::<Nothing>(args)?;
        Ok(|_: &(), _: &mut ()| Ok(order()))
    })?;
    lib.binary_pass::<Program, PhaseOrder, Program, (), _>("batch", |_, args| {
        let n = width(args)?;
        Ok(move |_: &(), _: &mut ()| Ok(batch(n)))
    })?;
    lib.optimization("batches", |_, args| {
        Ok(batching(syn::parse2::<Ident>(args)?.to_string()))
    })?;
    lib.pass::<Program, Program, (), _>("max_width", |_, args| {
        let n = width(args)?;
        Ok(move |_: &(), _: &mut ()| {
            Ok(Pass::require(move |_, program| bounded(program, n)))
        })
    })?;
    Ok(lib)
}
