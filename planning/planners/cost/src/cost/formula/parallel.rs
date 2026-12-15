//! Rayon partitions the first *physical scan*, not an arbitrary cut in a
//! join tree. Keep layout admission and wave ownership fixed while comparing
//! chunkings of that scan. A price is a prediction, never a scan witness.
use super::{Assembly, Environment, Origin, Result, error, round};
use cq_cost_model::{HoleAdvice, record::Version, skew, variables::Cascade};
use cq_datalog_partition::{CHUNKS_PER_WORKER, DEFAULT_GRAIN, RUN_LAYOUT, ScanPolicy, ShardedProgram};
use cq_evidence::{Claim, DegreeRequest, RationalFact};
use cq_stage::route::{Choice, Route};
use cq_syntax::{declared_evidence::EvidenceView, symbol_name};
use proc_macro2::TokenStream;
use quote::quote;
use serde::Serialize;
use std::collections::BTreeMap;

#[derive(Serialize)]
pub struct Parallel {
    pub layouts: &'static str,
    pub keyed: bool,
    /// Global admission/publication cutoff. Scan cutoffs are independent.
    pub threshold: usize,
    pub grain: usize,
    pub variants: BTreeMap<usize, Scan>,
}

#[derive(Serialize)]
pub struct Scan {
    pub grain: usize,
    pub chunks_per_worker: usize,
    pub inline_below: usize,
    pub driver_rows_per_call: Option<usize>,
    pub work_per_call: Option<f64>,
    pub incumbent_cost: Option<f64>,
    pub cost: Option<f64>,
    pub manual: bool,
}

impl Parallel {
    fn partition(&self) -> TokenStream {
        let Self { threshold, grain, variants, .. } = self;
        let entries = variants.iter().map(|(&variant, scan)| cq_datalog_partition::ChunkBudget {
            variant, per_worker: scan.chunks_per_worker,
        });
        quote!(threshold = #threshold, grain = #grain, chunks = [#({#entries})*])
    }
    fn packet(&self) -> TokenStream {
        let entries = self.variants.iter().map(|(&variant, scan)| ScanPolicy {
            variant,
            grain: scan.grain,
            inline_below: scan.inline_below,
        });
        quote!([#({#entries})*])
    }
}

impl Assembly {
    /// Pin just the pool-dependent widening factor of one scan.
    pub fn tune_parallel_chunks(&mut self, variant: usize, per_worker: usize) -> Result<()> {
        if !(1..=cq_datalog_partition::MAX_CHUNKS_PER_WORKER).contains(&per_worker) {
            return Err(error("invalid chunk budget"));
        }
        let policy = self.parallel.as_mut().ok_or_else(|| error("not a parallel formula"))?;
        let scan = policy.variants.get_mut(&variant)
            .ok_or_else(|| error(format!("variant {variant} does not own a partitionable scan")))?;
        let path: syn::Path = syn::parse_quote!(::cq_datalog_parallel::partition);
        let pass = self.program.round.iter_mut().flatten().find(|pass| pass.path == path)
            .ok_or_else(|| error("missing partition pass"))?;
        scan.chunks_per_worker = per_worker;
        scan.manual = true;
        scan.cost = None;
        pass.arguments = policy.partition();
        Ok(())
    }

    /// In a `plan_with` composition, after `let mut a = env.standard()?;`,
    /// `a.tune_parallel_scan(3, Some(8), None)?;` pins variant 3's grain to
    /// eight rows. Keep its chosen inline cutoff and every other decision.
    /// Use the Incremental variant in `parallel.variants`, not the hole ID.
    pub fn tune_parallel_scan(
        &mut self,
        variant: usize,
        grain: Option<usize>,
        inline_below: Option<usize>,
    ) -> Result<()> {
        if grain == Some(0) || (grain.is_none() && inline_below.is_none()) {
            return Err(error("specify a positive scan grain or an inline cutoff"));
        }
        let policy = self.parallel.as_mut().ok_or_else(|| error("not a parallel formula"))?;
        let scan = policy.variants.get_mut(&variant)
            .ok_or_else(|| error(format!("variant {variant} does not own a partitionable scan")))?;
        let path: syn::Path = syn::parse_quote!(::cq_datalog_parallel::scan_policy);
        let pass = self.program.round.iter_mut().flatten().find(|pass| pass.path == path)
            .ok_or_else(|| error("missing parallel scan policy pass"))?;
        scan.grain = grain.unwrap_or(scan.grain);
        scan.inline_below = inline_below.unwrap_or(scan.inline_below);
        scan.manual = true;
        // The optimizer's quote no longer describes this realization.
        scan.cost = None;
        pass.arguments = policy.packet();
        Ok(())
    }
}

fn value(fact: &RationalFact) -> Option<f64> {
    let r = fact.value.as_ref()?;
    let n = r.numerator.parse::<f64>().ok()? / r.denominator.parse::<f64>().ok()?;
    n.is_finite().then_some(n)
}

struct Machine {
    workers: usize,
    launch: f64,
    chunk: f64,
}

impl Machine {
    fn from_target(env: &Environment<'_, '_>) -> Option<Self> {
        let cost = env.report.target_constants.partition.as_ref()?;
        let workers = value(&cost.workers)?;
        if workers < 1.0 || workers.fract() != 0.0 {
            return None;
        }
        Some(Self {
            workers: workers as usize,
            launch: value(&cost.phase)?,
            // A Rayon frontier holds one task descriptor per range of rows,
            // not the rows themselves: par_chunks borrows the input slice.
            chunk: value(&cost.frontier_row)?,
        })
    }
}

struct Extent {
    arity: usize,
    rows: Option<f64>,
    rounds: Option<f64>,
}

// Index measurements once for the fork. A degree on a projection or a
// filtered slice is not the number of rows passed to par_chunks.
fn extents(env: &Environment<'_, '_>) -> BTreeMap<String, Extent> {
    let stats = env.proposals.statistics();
    let source = &env.recorded.storage.incremental.strata.source;
    let bindings: BTreeMap<_, _> = source.declared_evidence.iter().flat_map(|e| &e.bindings)
        .filter(|b| b.view == EvidenceView::Full)
        .map(|b| (symbol_name(&b.relation), &b.source)).collect();
    let count = |f: &cq_evidence::CountFact| {
        (f.claim == Claim::Equal).then_some(f.value).flatten().map(|n| n as f64)
    };
    let mut sizes: BTreeMap<_, _> = source.declarations.iter().map(|decl| {
        let name = symbol_name(&decl.name);
        let fact = match bindings.get(&name) {
            Some(key) => stats.relations.get(*key),
            None => stats.relations.get(&format!("inferred:{name}")),
        };
        let recursive = fact.and_then(|r| r.recursive.as_ref());
        let rows = fact.and_then(|r| r.rows.as_ref()).or_else(|| recursive.map(|r| &r.final_rows));
        (name, Extent {
            arity: decl.arity(),
            rows: rows.and_then(count),
            rounds: recursive.and_then(|r| count(&r.rounds)),
        })
    }).collect();
    for d in &stats.degrees {
        match &d.request {
            DegreeRequest::Distinct { rows, columns } if rows.fixed.is_empty() => {
                if let Some(extent) = sizes.get_mut(&rows.relation) {
                    if extent.rows.is_none() && columns.iter().copied().eq(0..extent.arity) {
                        extent.rows = value(&d.value);
                    }
                }
            }
            DegreeRequest::Rounds { relation } => {
                if let Some(extent) = sizes.get_mut(relation) {
                    extent.rounds = extent.rounds.or_else(|| value(&d.value));
                }
            }
            _ => {}
        }
    }
    sizes
}

struct Load<'a> {
    rows: usize,
    work: f64,
    cascade: Option<&'a Cascade>,
    unit: Option<u64>,
}

// Price a typical invocation, not the whole fixpoint as a single launch.
// Measured cascades know the *selected* order's root frames. Without one,
// use full-relation counts (including profile predictions), dividing a
// changing driver's final rows by its rounds. Per-row work alone cannot
// establish that launching tasks will amortize their fixed cost.
fn load<'a>(
    env: &Environment<'_, '_>,
    h: &HoleAdvice,
    scan: &round::ScanBinding,
    sizes: &BTreeMap<String, Extent>,
    cascade: Option<&'a Cascade>,
    total: Option<f64>,
) -> Option<Load<'a>> {
    let context = &env.planned.context;
    let (relation, delta) = match scan.source {
        round::InputSource::Delta(i) => (i, true),
        round::InputSource::DeltaLayout(i) => (context.delta_layouts[i].relation, true),
        round::InputSource::Layout(i) => (context.layouts[i].relation, false),
    };
    let decl = &context.relations[relation].declaration;
    let name = symbol_name(&decl.name);
    let candidate = &h.candidates[h.selected];
    let first = candidate.plan.steps.iter().find_map(|s| s.read.as_ref())?;
    if first.logical_relation != name || (first.version == Version::Delta) != delta {
        return None;
    }
    let (frames, rounds) = if let Some(c) = cascade {
        (c.frames, c.rounds)
    } else {
        let rows = sizes.get(&name)?.rows?;
        let rounds = if h.origin.changing() {
            let changing = candidate.plan.steps.iter().filter_map(|s| s.read.as_ref())
                .find(|r| r.version == Version::Delta)?;
            sizes.get(&changing.logical_relation)?.rounds?
        } else {
            1.0
        };
        (if delta { rows / rounds } else { rows }, rounds)
    };
    if !frames.is_finite() || frames <= 0.0 || rounds <= 0.0 || !rounds.is_finite() {
        return None;
    }
    let work = (total? / rounds).max(frames);
    work.is_finite().then_some(Load {
        rows: frames.ceil() as usize,
        work,
        cascade,
        unit: candidate.unit,
    })
}

impl Load<'_> {
    fn price(&self, machine: &Machine, grain: usize, inline_below: usize, per_worker: usize) -> Option<f64> {
        let n = self.rows;
        // Match evaluate()'s runtime widening, including its floor division.
        let grain = grain.max(n / machine.workers.saturating_mul(per_worker));
        if n < inline_below || n <= grain || machine.workers == 1 {
            return Some(self.work);
        }
        let chunks = n.div_ceil(grain);
        let workers = machine.workers.min(chunks) as f64;
        let mean = self.work / n as f64;
        // Graham's work/span estimate, with the heaviest *uncut* chunk.
        // Without sequences, put the largest reported root in an otherwise
        // average chunk. Never count more than the invocation's entire work.
        let g = grain as f64;
        let span = match self.cascade {
            Some(c) => g + skew::cascade(&c.levels, g, c.multiplicity),
            None => self.unit.map_or(mean, |u| u as f64) + (g - 1.0) * mean,
        }.max(g * mean).min(self.work);
        let cost = machine.launch + (self.work + machine.chunk * chunks as f64) / workers
            + (1.0 - 1.0 / workers) * span;
        cost.is_finite().then_some(cost)
    }
}

fn choose(load: Option<&Load<'_>>, machine: Option<&Machine>, grain: usize, inline: usize) -> Scan {
    let price = |grain, cutoff, factor| Choice::new((grain, cutoff, factor),
        load.zip(machine).and_then(|(l, m)| l.price(m, grain, cutoff, factor)));
    let mut best = price(grain, inline, CHUNKS_PER_WORKER);
    let incumbent_cost = best.cost;
    if let (Some(l), Some(m)) = (load, machine) {
        // Inline at the predicted size without disabling chunking on larger
        // future batches. For parallel launches compare one, two and four
        // chunks per worker; the runtime still adapts to the actual pool.
        best = best.or(price(grain, l.rows.saturating_add(1), CHUNKS_PER_WORKER));
        for per_worker in [1, 2, CHUNKS_PER_WORKER] {
            let width = l.rows.div_ceil(m.workers.saturating_mul(per_worker)).max(1);
            best = best.or(price(width, 0, per_worker));
        }
    }
    Scan {
        grain: best.plan.0,
        chunks_per_worker: best.plan.2,
        inline_below: best.plan.1,
        driver_rows_per_call: load.map(|l| l.rows),
        work_per_call: load.map(|l| l.work),
        incumbent_cost,
        cost: best.cost,
        manual: false,
    }
}

// Record the existing provider family rather than selecting a different
// hash state or adding an Ord bound based on a cardinality estimate.
fn providers(recorded: &round::Program) -> Result<(&'static str, bool)> {
    use round::storage::Hasher;
    let storage = &recorded.storage;
    let mut hash = None;
    for state in storage.layouts.iter().chain(&storage.delta_layouts).map(|l| l.hasher)
        .chain(storage.negations.iter().map(|n| n.hasher)).filter(|s| *s != Hasher::None)
    {
        if hash.replace(state).is_some_and(|old| old != state) {
            return Err(error("cannot replay mixed parallel hash states with a global hasher"));
        }
    }
    let keyed = hash == Some(Hasher::Keyed);
    let mut layouts = "sharded";
    for layout in recorded.context.layouts.iter().chain(&recorded.context.delta_layouts) {
        if layout.provider.token == RUN_LAYOUT {
            layouts = "runs";
            break;
        }
        if layout.key > 0 && recorded.context.relations[layout.relation].delta.is_some()
            && layout.protocol != round::storage::LayoutProtocol::Bulk
        {
            layouts = "canonical";
        }
    }
    Ok((layouts, keyed))
}

enum AdmittedSet {}
type Schedule = Route<round::Program, round::Program, AdmittedSet>;
type Partition = Route<round::Program, ShardedProgram, AdmittedSet>;

pub(super) fn assemble(env: &Environment<'_, '_>, assembly: &mut Assembly) -> Result<()> {
    let recorded = env.recorded;
    let (layouts, keyed) = providers(recorded)?;
    let relational = recorded.schedule.progress == round::schedule::RELATIONAL;
    // The exported Round owns scan policy, not the outer shard certificate.
    // Use the tuned synchronous / relational incumbents, not printer defaults.
    let (threshold, grain) = if relational { (0usize, 2usize) } else { (64, DEFAULT_GRAIN) };
    let mut policy = Parallel { layouts, keyed, threshold, grain, variants: BTreeMap::new() };
    let machine = Machine::from_target(env);
    let sizes = extents(env);
    let mut waves = Vec::new();
    for (component, stratum) in env.planned.context.strata.iter().enumerate() {
        let old = &recorded.context.strata[component];
        let schedule = &recorded.schedule.strata[component];
        if schedule.waves != env.planned.schedule.strata[component].waves {
            let id = syn::Index::from(component);
            let groups = schedule.waves.iter().map(|wave| {
                let phase = &wave.phase;
                let indices = &wave.holes;
                quote!(#phase [#(#indices)*])
            });
            waves.push(quote!(#id { #(#groups)* }));
        }
        for (phase, before, after) in [
            (round::schedule::SEED, &old.seeds, &stratum.seeds),
            (round::schedule::STEP, &old.steps, &stratum.steps),
        ] {
            for (index, rule) in after.iter().enumerate() {
                let variant = rule.variant;
                let original = before.get(index).filter(|r| r.variant == variant)
                    .ok_or_else(|| error("parallel phase/variant changed during adoption"))?;
                let h = &env.report.holes[original.hole];
                let v = &env.planned.storage.incremental.variants[variant];
                if !matches!(h.origin, Origin::Rule { source_rule, original_delta, .. }
                    if v.rule == source_rule && v.delta == original_delta)
                {
                    return Err(error("parallel variant identity changed during adoption"));
                }
                let Some(scan) = &rule.scan else { continue };
                let prior = schedule.policy.iter().find(|p| p.phase == phase && p.index == index);
                // A factored product or cut frontier is not a Rayon scan.
                // Charge only evaluation, never shared index construction.
                let decided = env.proposals.realization(h).filter(|d| d.factor.is_none());
                let total = match decided.and_then(|d| d.work) {
                    Some(work) => Some(work),
                    None => env.proposals.evaluation_work(h)?,
                };
                let cascade = decided.and_then(|d| d.order.cascade.as_ref());
                let selected = choose(
                    load(env, h, scan, &sizes, cascade, total).as_ref(), machine.as_ref(),
                    prior.and_then(|p| p.grain).unwrap_or(grain),
                    prior.and_then(|p| p.inline_below).unwrap_or(threshold),
                );
                policy.variants.insert(variant, selected);
            }
        }
    }
    let mut storage = Vec::new();
    if keyed {
        storage.push(syn::parse_quote!(::cq_datalog_hasher::hasher(keyed)));
    }
    storage.push(match layouts {
        "runs" => syn::parse_quote!(::cq_datalog_parallel::shard_storage(layouts(runs))),
        "canonical" => syn::parse_quote!(::cq_datalog_parallel::shard_storage),
        _ => syn::parse_quote!(::cq_datalog_parallel::shard_storage(layouts(sharded))),
    });
    assembly.program.storage_rewrites = Some(storage);
    let timing = &recorded.policy.timing;
    assembly.program.fork.as_mut().unwrap().arguments = quote!(timing = #timing;);
    let mut route = Schedule::id();
    if relational || !waves.is_empty() {
        let progress = &recorded.schedule.progress;
        let strata = (!waves.is_empty()).then(|| quote!(, strata(#(#waves),*)));
        route = Schedule::step(syn::parse_quote!(::cq_datalog_schedule::schedule(#progress #strata)))?;
    }
    if !policy.variants.is_empty() {
        let packet = policy.packet();
        route = route.then(Schedule::step(syn::parse_quote!(::cq_datalog_parallel::scan_policy(#packet)))?);
    }
    let arguments = policy.partition();
    let partition = Partition::step(syn::parse_quote!(::cq_datalog_parallel::partition(#arguments)))?;
    assembly.program.round = Some(route.then(partition).into_passes());
    assembly.program.print = Some(syn::parse_quote!(::cq_datalog_parallel::print_rounds));
    assembly.parallel = Some(policy);
    Ok(())
}
