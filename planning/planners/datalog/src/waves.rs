//! Repartition a synchronous phase without changing the visit order. The
//! private IR forgets barriers, not the seed/step or component boundary.
use super::Library;
use cq_cost::cost::formula::schedule::Decisions;
use cq_cost_model::record::{ExportError, Result};
use cq_lang_datalog_round::{
    self as round, Program,
    schedule::{SEED, STEP, SYNCHRONOUS, Wave},
};
use cq_schedule::{
    contract::{Observation, Pass},
    symbolic::{Expression, Search},
};
use proc_macro2::{Span, TokenStream};
use std::num::NonZeroUsize;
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

fn batch(n: NonZeroUsize) -> Pass<(Program, PhaseOrder), Program, (), ExportError> {
    Pass::checked(
        |_, (program, order): &(Program, PhaseOrder)| order.check(program),
        move |(mut program, order), _| {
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
                program.schedule = program
                    .schedule
                    .with_stratum_waves(i, waves, &program.context);
            }
            order.check(&program)?;
            Ok(program)
        },
        move |_, _, program| {
            round::contract::check(program)?;
            bounded(program, n)
        },
    )
}

/// Enumerate only distinct uniform batchings of this checked synchronous
/// Round. A phase never crosses a component or a seed/step boundary. If
/// every phase is already a singleton there is no decision to record.
pub fn batches(site: &str, program: Program) -> Search<'static, Program, ExportError> {
    let phases = match order().run(&(), &program) {
        Ok(phases) => phases,
        Err(e) => return Search::lift(Err(e)),
    };
    let largest = phases.0.iter().flatten().map(Vec::len).max().unwrap_or(0);
    if largest <= 1 {
        return Search::pure(program);
    }
    let cases = (1..=largest)
        .filter_map(NonZeroUsize::new)
        .map(|n| (n.to_string(), Expression::generate(move || Ok(n))))
        .collect();
    let widths = match Expression::choose(site.to_owned(), cases) {
        Ok(choices) => choices,
        Err(e) => return Search::lift(Err(ExportError(e))),
    };
    Search::from(widths.then(move |n| batch(n).run(&(), (program.clone(), phases.clone()))))
}

pub fn library() -> Result<Library> {
    let mut lib = Library::default();
    lib.analysis::<Program, PhaseOrder, (), _>("order", |_, args| {
        syn::parse2::<Nothing>(args)?;
        Ok(|_: &(), _: &mut Decisions| Ok(order()))
    })?;
    lib.binary_pass::<Program, PhaseOrder, Program, (), _>("batch", |_, args| {
        let n = width(args)?;
        Ok(move |_: &(), _: &mut Decisions| Ok(batch(n)))
    })?;
    lib.optimization::<Program, Program, (), _>("batches", |_, args| {
        let site = syn::parse2::<Ident>(args)?.to_string();
        Ok(move |_: &(), program| batches(&site, program))
    })?;
    lib.pass::<Program, Program, (), _>("max_width", |_, args| {
        let n = width(args)?;
        Ok(move |_: &(), _: &mut Decisions| {
            Ok(Pass::require(move |_, program| bounded(program, n)))
        })
    })?;
    Ok(lib)
}
