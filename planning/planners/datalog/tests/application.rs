//! An application package: no new Round fields, schedule syntax or planner hooks.
use cq_datalog_schedules::{Library, search_rounds};
use cq_cost_model::record::{ExportError, Result};
use cq_datalog_optimizations::schedule;
use cq_lang_datalog_round::{
    self as round, Program,
    schedule::{SEED, STEP, SYNCHRONOUS, Wave},
};
use cq_schedule::{
    contract::Optimization,
    symbolic::{Bindings, Error, Expression, Search},
};
use proc_macro2::Span;
use quote::{ToTokens, quote};
use std::{env, fs, path::Path, rc::Rc};
use syn::Ident;

#[derive(Clone, Copy, PartialEq, Eq)]
struct Visit {
    component: usize,
    phase: &'static str,
    hole: usize,
    scratch: usize,
}

fn same_phase(a: &Visit, b: &Visit) -> bool {
    a.component == b.component && a.phase == b.phase
}

// Follow recorded visit order. Resource claims are supplied by the caller
// in source order, not inferred from hole positions or rule names.
fn waves<'a>(p: &'a Program, scratch: &'a [usize]) -> impl Iterator<Item = impl Iterator<Item = Visit> + 'a> + 'a {
    let inc = &p.storage.seminaive;
    p.schedule
        .strata
        .iter()
        .enumerate()
        .flat_map(move |(component, s)| {
            let stratum = &p.context.strata[component];
            s.waves.iter().map(move |wave| {
                let (phase, holes) = if wave.phase == SEED {
                    (SEED, &stratum.seeds)
                } else {
                    (STEP, &stratum.steps)
                };
                wave.holes.iter().map(move |&hole| {
                    let rule = inc.variants[holes[hole].variant].rule;
                    Visit {
                        component,
                        phase,
                        hole,
                        scratch: scratch[rule],
                    }
                })
            })
        })
}

type Order = Rc<[Visit]>;

fn prepare(scratch: &[usize], p: &Program) -> Result<Order> {
    round::contract::check(p)?;
    if scratch.len() != p.storage.seminaive.strata.source.rules.len() || scratch.contains(&0) {
        return Err(ExportError("expected a positive resource claim for every source rule".into()));
    }
    if p.schedule.progress != SYNCHRONOUS {
        return Err(ExportError("expected synchronous visits".into()));
    }
    Ok(waves(p, scratch).flatten().collect())
}

// Private IR: exclusive ends of contiguous blocks in the witnessed order.
struct Partition {
    input: Program,
    ends: Vec<usize>,
}

fn generate(site: &str, input: Program, order: &Order) -> Search<'static, Partition, ExportError> {
    if !order.windows(2).any(|pair| same_phase(&pair[0], &pair[1])) {
        return Search::pure(Partition {
            input,
            ends: (1..=order.len()).collect(),
        });
    }
    // One linear expression, not a materialized list of all partitions.
    let mut cuts = Vec::with_capacity(order.len());
    for phase in order.chunk_by(same_phase) {
        let base = cuts.len();
        let first = phase[0];
        for gap in 1..phase.len() {
            let end = base + gap;
            let name = format!("{site}::{}::{}::{gap}", first.component, first.phase);
            let arms = vec![
                ("join".into(), Expression::generate(|| Ok(None))),
                ("split".into(), Expression::generate(move || Ok(Some(end)))),
            ];
            match Expression::choose(name, arms) {
                Ok(choice) => cuts.push(choice),
                Err(e) => return Search::invalid(e),
            }
        }
        let end = base + phase.len();
        cuts.push(Expression::generate(move || Ok(Some(end))));
    }
    Search::from(Expression::sequence(cuts).then(move |cuts| {
        Ok(Partition {
            input: input.clone(),
            ends: cuts.into_iter().flatten().collect(),
        })
    }))
}

struct Layout {
    order: Order,
    loads: Vec<usize>,
}

fn analyze(_: &(), order: &Order, plan: &Partition) -> Result<Layout> {
    let mut loads = Vec::with_capacity(plan.ends.len());
    let mut start = 0;
    for &end in &plan.ends {
        let Some(block @ [first, ..]) = order.get(start..end) else {
            return Err(ExportError("invalid block extent".into()));
        };
        if block.iter().any(|v| !same_phase(first, v)) {
            return Err(ExportError("block crosses a phase or component".into()));
        }
        loads.push(block.iter().try_fold(0usize, |n, v| n.checked_add(v.scratch))
            .ok_or_else(|| ExportError("scratch requirement overflow".into()))?);
        start = end;
    }
    if start != order.len() {
        return Err(ExportError("partition omits visits".into()));
    }
    Ok(Layout {
        order: Rc::clone(order),
        loads,
    })
}

fn lower(plan: Partition, layout: &Layout) -> Result<Program> {
    let mut p = plan.input;
    let mut strata = vec![Vec::new(); p.schedule.strata.len()];
    let mut start = 0;
    for end in plan.ends {
        let block = &layout.order[start..end];
        let first = block[0];
        strata[first.component].push(Wave {
            phase: Ident::new(first.phase, Span::call_site()),
            holes: block.iter().map(|v| v.hole).collect(),
        });
        start = end;
    }
    for (i, waves) in strata.into_iter().enumerate() {
        p.schedule = p.schedule.with_stratum_waves(i, waves, &p.context);
    }
    Ok(p)
}

fn validate(scratch: &[usize], order: &Order, layout: &Layout, p: &Program) -> Result<()> {
    round::contract::check(p)?;
    if scratch.len() != p.storage.seminaive.strata.source.rules.len() {
        return Err(ExportError("changed rule set".into()));
    }
    let mut expected = order.iter();
    let mut loads = layout.loads.iter();
    for wave in waves(p, scratch) {
        let mut load = 0usize;
        for visit in wave {
            if expected.next() != Some(&visit) {
                return Err(ExportError("changed visit order".into()));
            }
            load = load.checked_add(visit.scratch)
                .ok_or_else(|| ExportError("scratch requirement overflow".into()))?;
        }
        // Positive weights and identical order make these boundaries exact.
        if loads.next() != Some(&load) {
            return Err(ExportError("wrong wave scratch requirement".into()));
        }
    }
    if p.schedule.progress != SYNCHRONOUS || expected.next().is_some() || loads.next().is_some() {
        return Err(ExportError("incomplete synchronous partition".into()));
    }
    Ok(())
}

fn application(scratch: Rc<[usize]>) -> Result<Library> {
    let mut lab = Library::default();
    lab.optimization::<Program, Program, ()>("partition", move |_, args| {
        let site = syn::parse2::<Ident>(args)?.to_string();
        let input_claims = Rc::clone(&scratch);
        let output_claims = Rc::clone(&scratch);
        Ok(Optimization::checked(
            move |_, p| prepare(&input_claims, p),
            move |_, input, order| generate(&site, input, order),
            analyze,
            lower,
            move |_, order, layout, p| validate(&output_claims, order, layout, p),
        ))
    })?;
    let mut lib = Library::default();
    lib.install("lab", lab)?;
    Ok(lib)
}

fn fixture() -> Result<Program> {
    let build = cq_datalog_schedules::datalog::library()?
        .compile_graph::<round::seminaive::source::Program, Program, _>(
            (),
            "fn(x) { s <- stratify(x); i <- seminaive(s); t <- storage(i); r <- fork(t); return r; }",
        )?;
    let p = build(syn::parse_quote! {
        struct Mutual;
        relation E(x:i32) = (rows);
        relation A(x:i32);
        relation B(x:i32);
        output A;
        A(*x) :- E(x);
        A(*x) :- B(x);
        A(*x) :- A(x);
        B(*x + 1) :- A(x), where x < 5;
    })?;
    Ok(schedule(&p, quote!(policy(0 { step 2 grain 64 })))?)
}

fn peak(p: &Program, scratch: &[usize]) -> usize {
    waves(p, scratch)
        .map(|wave| wave.map(|v| v.scratch).sum())
        .max()
        .unwrap_or(0)
}

#[test]
fn guide_partition_is_the_same_optimization_for_manual_pinned_and_automatic_use() {
    let graph = include_str!("../../../../doc/pipeline.md")
        .split_once("### Application-specific wave partitioning")
        .unwrap()
        .1
        .split_once("```text")
        .unwrap()
        .1
        .split_once("```")
        .unwrap()
        .0;
    let claims: Rc<[usize]> = Rc::from([1, 3, 1, 1]);
    let lib = application(Rc::clone(&claims)).unwrap();
    let input = fixture().unwrap();
    let search = || {
        lib.search::<_, Program, _>((), graph, || Ok(input.clone()))
            .unwrap()
    };
    let price = |p: &Program| Ok(p.schedule.strata.iter().map(|s| s.waves.len()).sum::<usize>());
    let first = "cut::0::step::1";
    let second = "cut::0::step::2";
    let manual = Bindings::from([(first.into(), "split".into()), (second.into(), "join".into())]);
    let direct = schedule(&input, quote!(strata(0 { seed [0] step [0] [1 2] }))).unwrap();
    let fits = |p: &Program| Ok(peak(p, &claims) <= 3);
    assert_eq!(search().validate(&manual, fits).unwrap().unwrap(), direct);

    let (free, whole) = search().select(&Bindings::new(), price).unwrap();
    assert_eq!(free[first], "join");
    assert_eq!(free[second], "join");
    assert_eq!(peak(&whole, &claims), 5);
    assert!(search().validate(&free, fits).unwrap().is_none());
    let (receipt, winner) = search()
        .select_where(&Bindings::new(), fits, price)
        .unwrap()
        .unwrap();
    assert_eq!(receipt, manual);
    assert_eq!(peak(&winner, &claims), 3);
    // Same program, schedule and capacity. Move the large allocation to
    // another rule: the optimal boundary must move with it.
    let other: Rc<[usize]> = Rc::from([1, 1, 1, 3]);
    let alt = application(Rc::clone(&other)).unwrap();
    let changed = || alt.search::<_, Program, _>((), graph, || Ok(input.clone())).unwrap();
    let fits_now = |p: &Program| Ok(peak(p, &other) <= 3);
    assert!(changed().validate(&receipt, fits_now).unwrap().is_none());
    let (moved, _) = changed().select_where(&Bindings::new(), fits_now, price)
        .unwrap().unwrap();
    assert_eq!((moved[first].as_str(), moved[second].as_str()), ("join", "split"));
    assert!(search().select_where(&Bindings::new(), |p| Ok(peak(p, &claims) <= 2), price)
        .unwrap().is_none());
    assert_eq!(winner, direct);
    let parsed: Program = syn::parse2(winner.to_token_stream()).unwrap();
    round::contract::check(&parsed).unwrap();
    assert_eq!(parsed, direct);
    if let Some(dir) = env::var_os("CQ_APPLICATION_DIR") {
        let emit = cq_datalog_schedules::execution::library()
            .unwrap()
            .compile_graph::<Program, syn::Expr, _>((), "fn(r) { x <- emit_cpu(r); return x; }")
            .unwrap();
        let dir = Path::new(&dir);
        fs::create_dir_all(dir).unwrap();
        for (name, round) in [("chosen.expr", parsed), ("direct.expr", direct)] {
            let expr = emit(round).unwrap();
            fs::write(dir.join(name), expr.into_token_stream().to_string()).unwrap();
        }
    }

    let pin = Bindings::from([(first.into(), "split".into())]);
    let (completed, pinned) = search().select_where(&pin, fits, price).unwrap().unwrap();
    assert_eq!(completed, receipt);
    assert_eq!(pinned, winner);
    assert!(matches!(search().replay(&pin), Err(Error::Binding(_))));
    let mut stale = receipt;
    stale.insert(second.into(), "merge".into());
    assert!(matches!(search().replay(&stale), Err(Error::Binding(_))));
    let mut surplus = completed;
    surplus.insert("cut::0::seed::1".into(), "split".into());
    assert!(matches!(search().replay(&surplus), Err(Error::Binding(_))));
}

#[test]
fn projecting_a_reservation_rechecks_its_peak_before_pricing_or_replay() {
    struct Reservation {
        round: Program,
        peak: usize,
    }
    const CLAIMS: &[usize; 4] = &[1, 3, 1, 1];
    let mut lib = Library::default();
    lib.optimization::<Program, Reservation, ()>("reserve", |_, args| {
        let site = syn::parse2::<Ident>(args)?.to_string();
        Ok(Optimization::checked(
            |_, p| prepare(CLAIMS, p),
            move |_, input, order| generate(&site, input, order),
            analyze,
            |plan, layout| Ok(Reservation {
                round: lower(plan, layout)?,
                peak: layout.loads.iter().copied().max().unwrap_or(0),
            }),
            |_, order, layout, result| validate(CLAIMS, order, layout, &result.round),
        ))
    }).unwrap();
    let input = fixture().unwrap();
    let graph = "fn(r) { x <- reserve[cut](r); return x; }";
    let search = |claims: &'static [usize; 4]| {
        search_rounds(&lib, graph, || Ok(input.clone()), move |reservation: Reservation| {
            let p = reservation.round;
            if reservation.peak != peak(&p, claims) {
                return Err(ExportError("stale scratch reservation".into()));
            }
            Ok(p)
        }).unwrap()
    };
    let (receipt, winner) = search(CLAIMS).select(&Bindings::new(), |p| {
        Ok((peak(p, CLAIMS), p.schedule.strata[0].waves.len()))
    }).unwrap();
    let direct = schedule(&input, quote!(strata(0 { seed [0] step [0] [1 2] }))).unwrap();
    assert_eq!(winner, direct);
    assert_eq!(search(CLAIMS).replay(&receipt).unwrap(), direct);
    assert!(matches!(search(CLAIMS).replay(&Bindings::new()), Err(Error::Binding(_))));

    // The same legal Round no longer fits its recorded allocation.
    let changed = &[1, 4, 1, 1];
    let stale = |e| matches!(e, Error::Evaluation(ExportError(message)) if message == "stale scratch reservation");
    assert!(stale(search(changed).replay(&receipt).unwrap_err()));
    assert!(stale(search(changed).select::<()>(&Bindings::new(), |_| {
        panic!("an unchecked reservation reached pricing")
    }).unwrap_err()));
}

#[test]
fn legal_rounds_can_still_violate_the_application_contract() {
    let input = fixture().unwrap();
    let claims = &[1, 3, 1, 1];
    assert!(prepare(&[1, 1, 1], &input).is_err());
    assert!(prepare(&[1, 0, 1, 1], &input).is_err());
    let order = prepare(claims, &input).unwrap();
    let mut plan = Partition {
        input,
        ends: vec![2, 4],
    };
    assert!(analyze(&(), &order, &plan).is_err()); // joins seed and step
    plan.ends = vec![1, 2, 4];
    let layout = analyze(&(), &order, &plan).unwrap();
    let overflow = prepare(&[1, 1, usize::MAX, 1], &plan.input).unwrap();
    assert!(analyze(&(), &overflow, &plan).is_err());
    assert!(validate(claims, &order, &layout, &plan.input).is_err()); // ignored cuts
    let reordered = schedule(&plan.input, quote!(strata(0 { seed [0] step [0] [2 1] }))).unwrap();
    assert!(validate(claims, &order, &layout, &reordered).is_err()); // identical loads
}
