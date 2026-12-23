//! Rayon partitions the first *physical scan*, not an arbitrary cut in a
//! join tree. Keep layout admission and wave ownership fixed while comparing
//! chunkings of that scan. A price is a prediction, never a scan witness.
use super::{Origin, PlanningContext, Result, error, round, schedule::Domain};
use cq_cost_model::{HoleAdvice, record::{ExportError, Version}, skew, variables::Cascade};
use cq_datalog_partition::{self as partition, CHUNKS_PER_WORKER, DEFAULT_GRAIN, ScanPolicy, StorageReplay, storage_replay};
use cq_evidence::{Claim, DegreeRequest, RationalFact};
use cq_schedule::{policy::{Alternatives, Ranked}, symbolic::{Expression, Search}};
use cq_syntax::{declared_evidence::EvidenceView, symbol_name};
use proc_macro2::TokenStream;
use quote::quote;
use serde::Serialize;
use std::collections::BTreeMap;

#[derive(Serialize)]
pub struct ParallelPlan {
    #[serde(flatten, serialize_with = "storage_summary")]
    pub storage: StorageReplay,
    /// Global admission/publication cutoff. Scan cutoffs are independent.
    pub threshold: usize,
    pub grain: usize,
    pub variants: BTreeMap<usize, Scan>,
}

// Preserve the report schema. The checked invocations themselves are in
// the residual pipeline, never decoded from these two summary fields.
fn storage_summary<S: serde::Serializer>(storage: &StorageReplay, s: S) -> std::result::Result<S::Ok, S::Error> {
    use serde::ser::SerializeMap;
    let mut map = s.serialize_map(Some(2))?;
    map.serialize_entry("layouts", storage.layouts)?;
    map.serialize_entry("keyed", &storage.keyed)?;
    map.end()
}

/// Joint offers for the partitionable scan of a Seminaive rule variant.
/// The winner supplies the defaults for any fields not pinned by the schedule.
pub enum ParallelScan {}

impl Domain for ParallelScan {
    type Key = usize;
    type Value = ScanSettings;
}

/// One complete task policy, priced as a unit against the recorded scan.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ScanSettings {
    /// Positive minimum number of rows per chunk, before runtime widening.
    pub grain_size: usize,
    /// Between one and `cq_datalog_partition::MAX_CHUNKS_PER_WORKER` inclusive.
    pub chunks_per_worker: usize,
    /// Run inline below this row count; zero disables this cutoff.
    pub sequential_threshold: usize,
}

impl ScanSettings {
    fn check(&self) -> Result<()> {
        check_budget(self.chunks_per_worker)?;
        check_grain(self.grain_size)
    }
}

fn check_budget(chunks: usize) -> Result<()> {
    if !(1..=cq_datalog_partition::MAX_CHUNKS_PER_WORKER).contains(&chunks) {
        return Err(error("invalid chunk budget"));
    }
    Ok(())
}

fn check_grain(grain: usize) -> Result<()> {
    if grain == 0 {
        return Err(error("specify a positive scan grain or an inline cutoff"));
    }
    Ok(())
}

#[derive(Clone, PartialEq, Serialize)]
pub struct Scan {
    #[serde(rename = "grain")]
    pub grain_size: usize,
    pub chunks_per_worker: usize,
    #[serde(rename = "inline_below")]
    pub sequential_threshold: usize,
    pub driver_rows_per_call: Option<usize>,
    pub work_per_call: Option<f64>,
    pub incumbent_cost: Option<f64>,
    pub cost: Option<f64>,
    pub manual: bool,
}

fn partition_defaults(program: &round::Program) -> (usize, usize) {
    if program.schedule.progress == round::schedule::ASYNCHRONOUS { (0, 2) } else { (64, DEFAULT_GRAIN) }
}

/// A checked graph's ShardedProgram loses its wrapper at Round export. Reject
/// settings the stock planner would silently replace, including a different
/// (but legal) permutation of layout owners. Omitted budgets mean four chunks.
pub fn check_certificate(program: &partition::ShardedProgram) -> Result<()> {
    // ObservationDemand.reconstruction: validity alone does not imply
    // that the retained Round determines the effective task settings.
    partition::check_shard_certificate(program)?;
    let cert = &program.certificate;
    if (cert.threshold, cert.grain) != partition_defaults(&program.round)
        || cert.chunks.iter().any(|budget| budget.per_worker != CHUNKS_PER_WORKER)
        || cert.self_dedup.as_ref().is_none_or(|mode| mode != "per_task")
        || cert.layouts.iter().chain(&cert.delta_layouts).any(|layout| layout.owner != layout.index)
    {
        return Err(error("the stock parallel planner cannot retain this partition certificate; use direct graph emission"));
    }
    Ok(())
}

pub(super) fn fork_packet(recorded: &round::Program) -> TokenStream {
    let timing = &recorded.policy.timing;
    quote!(timing = #timing;)
}

pub(super) fn schedule_packet(recorded: &round::Program, planned: &round::Program) -> Option<TokenStream> {
    let mut waves = Vec::new();
    for (component, (schedule, current)) in recorded.schedule.strata.iter().zip(&planned.schedule.strata).enumerate() {
        if schedule.waves != current.waves {
            let id = syn::Index::from(component);
            let groups = schedule.waves.iter().map(|wave| {
                let phase = &wave.phase;
                let indices = &wave.holes;
                quote!(#phase [#(#indices)*])
            });
            waves.push(quote!(#id { #(#groups)* }));
        }
    }
    let progress = &recorded.schedule.progress;
    if progress != round::schedule::ASYNCHRONOUS && waves.is_empty() {
        return None;
    }
    let strata = (!waves.is_empty()).then(|| quote!(, strata(#(#waves),*)));
    Some(quote!(#progress #strata))
}

fn scan_packet(entries: impl Iterator<Item = ScanPolicy>) -> TokenStream {
    quote!([#({#entries})*])
}

/// Rebuild the checked parallel incumbent, not just its erasure. Start from
/// native Storage so Fork derives the actual layout bindings and scan domain.
/// Partition then owns task terminals, fresh bindings and execution witnesses.
pub fn check_incumbent(original: &round::Program, serial: &round::Program) -> Result<()> {
    let storage = storage_replay(&original.storage, &serial.storage)?;
    let mut rewrites = storage.rewrites().into_iter();
    let keyed = if storage.keyed {
        Some(cq_datalog_optimizations::hasher(&serial.storage, rewrites.next().unwrap().arguments)?)
    } else {
        None
    };
    let sharded = partition::compile_storage_with(
        keyed.as_ref().unwrap_or(&serial.storage), rewrites.next().unwrap().arguments,
    )?;
    let mut rebuilt = cq_datalog_fork::compile_with(&sharded, fork_packet(original))?;
    let mut schedule = schedule_packet(original, &rebuilt);
    let mut scans = Vec::new();
    // A graph may supply only one field via schedule, before overriding
    // individual scans via scan_policy. Do not fill omitted fields yet.
    let mut partial = Vec::new();
    for (component, stratum) in original.schedule.strata.iter().enumerate() {
        let rules = &original.context.strata[component];
        let mut entries = TokenStream::new();
        for policy in &stratum.policy {
            let phase = &policy.phase;
            let index = policy.index;
            let rule = if phase == round::schedule::SEED { &rules.seeds[index] } else { &rules.steps[index] };
            if rule.scan.is_none() {
                return Err(error("parallel policy names a rule without a partitionable scan"));
            }
            match (policy.grain, policy.inline_below) {
                (Some(grain), Some(inline_below)) => scans.push(ScanPolicy { variant: rule.variant, grain, inline_below }),
                (Some(grain), None) => entries.extend(quote!(#phase #index grain #grain)),
                (None, Some(limit)) => entries.extend(quote!(#phase #index inline_below #limit)),
                (None, None) => return Err(error("empty parallel scan policy")),
            }
        }
        if !entries.is_empty() {
            partial.push(quote!(#component { #entries }));
        }
    }
    if !partial.is_empty() {
        let args = schedule.get_or_insert_with(TokenStream::new);
        if !args.is_empty() {
            args.extend(quote!(,));
        }
        args.extend(quote!(policy(#(#partial),*)));
    }
    if let Some(args) = schedule {
        rebuilt = cq_datalog_optimizations::schedule(&rebuilt, args)?;
    }
    if !scans.is_empty() {
        rebuilt = partition::compile_scan_policy_with(&rebuilt, scan_packet(scans.into_iter()))?;
    }
    let (threshold, grain) = partition_defaults(original);
    let tasks = partition::compile_sharded_with(&rebuilt, quote!(threshold = #threshold, grain = #grain))?;
    if tasks.round != *original {
        return Err(error("stock parallel passes did not reproduce the recorded Round"));
    }
    Ok(())
}

impl ParallelPlan {
    /// The partition packet's owners and chunk counts in canonical order.
    pub fn budgets(&self) -> impl Iterator<Item = cq_datalog_partition::ChunkBudget> + '_ {
        self.variants.iter().map(|(&variant, scan)| cq_datalog_partition::ChunkBudget {
            variant, per_worker: scan.chunks_per_worker,
        })
    }
    pub(super) fn partition(&self, entries: impl Iterator<Item = cq_datalog_partition::ChunkBudget>) -> TokenStream {
        let Self { threshold, grain, .. } = self;
        quote!(threshold = #threshold, grain = #grain, chunks = [#({#entries})*])
    }
    pub(super) fn packet(&self) -> TokenStream {
        let entries = self.variants.iter().map(|(&variant, scan)| ScanPolicy {
            variant,
            grain: scan.grain_size,
            inline_below: scan.sequential_threshold,
        });
        scan_packet(entries)
    }
}

#[derive(Default)]
struct ScanPins {
    grain: Option<usize>,
    chunks: Option<usize>,
    threshold: Option<usize>,
}

impl ScanPins {
    fn read(env: &PlanningContext<'_, '_>, variant: usize) -> Result<Self> {
        use super::schedule::packages::{ChunksPerWorker, GrainSize, SequentialThreshold};
        let Some(pin) = env.constraints().variants.get(&variant) else { return Ok(Self::default()) };
        let chunks = pin.get::<ChunksPerWorker>().copied();
        let grain = pin.get::<GrainSize>().copied();
        if let Some(n) = chunks { check_budget(n)?; }
        if let Some(n) = grain { check_grain(n)?; }
        Ok(Self { grain, chunks, threshold: pin.get::<SequentialThreshold>().copied() })
    }

    fn manual(&self) -> bool {
        self.grain.is_some() || self.chunks.is_some() || self.threshold.is_some()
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
    fn from_target(env: &PlanningContext<'_, '_>) -> Option<Self> {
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
fn extents(env: &PlanningContext<'_, '_>) -> BTreeMap<String, Extent> {
    let stats = env.proposals.statistics();
    let source = &env.recorded.storage.seminaive.strata.source;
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
    env: &PlanningContext<'_, '_>,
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
    fn price(&self, machine: &Machine, settings: &ScanSettings) -> Option<f64> {
        let n = self.rows;
        // Match evaluate()'s runtime widening, including its floor division.
        let grain = settings.grain_size.max(n / machine.workers.saturating_mul(settings.chunks_per_worker));
        if n < settings.sequential_threshold || n <= grain || machine.workers == 1 {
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

/// One adopted physical scan and its pricing evidence. No per-candidate
/// lookup of relation sizes or reconstruction of the selected cascade.
pub struct ScanOptions<'a> {
    pub incumbent: ScanSettings,
    load: Option<Load<'a>>,
    machine: Option<&'a Machine>,
    pins: ScanPins,
}

impl ScanOptions<'_> {
    /// Recorded policy, inline at the predicted size, then one, two and
    /// four chunks per worker. Linked offers may extend this stable order.
    pub fn candidates(&self) -> Alternatives<ScanSettings, impl Iterator<Item = ScanSettings> + '_> {
        let measured = self.load.as_ref().zip(self.machine);
        Alternatives::new(self.incumbent)
            .extend(measured.map(|(l, _)| ScanSettings {
                sequential_threshold: l.rows.saturating_add(1),
                ..self.incumbent
            }))
            .extend(measured.into_iter().flat_map(|(l, m)| {
                [1, 2, CHUNKS_PER_WORKER].map(|chunks_per_worker| ScanSettings {
                    grain_size: l.rows.div_ceil(m.workers.saturating_mul(chunks_per_worker)).max(1),
                    chunks_per_worker,
                    sequential_threshold: 0,
                })
            }))
    }

    /// Invalid settings are errors even if no price can be established.
    pub fn quote(&self, settings: &ScanSettings) -> Result<Option<f64>> {
        settings.check()?;
        Ok(self.load.as_ref().zip(self.machine).and_then(|(l, m)| l.price(m, settings)))
    }

    fn offered(&self, env: &PlanningContext<'_, '_>, variant: usize)
        -> Result<Alternatives<ScanSettings, impl Iterator<Item = ScanSettings> + '_>>
    {
        env.alternatives::<ParallelScan, _>(&variant, self.candidates())
    }

    fn local(&self, env: &PlanningContext<'_, '_>, variant: usize) -> Result<Ranked<ScanSettings, f64>> {
        self.offered(env, variant)?.try_select(|settings| self.quote(settings))
    }

    // Policy.v: project only requested coordinates, after local ranking or
    // onto every exposed arm. A quote never survives a manual override.
    fn realize(&self, ranked: Ranked<ScanSettings, f64>) -> Scan {
        let manual = self.pins.manual();
        Scan {
            grain_size: self.pins.grain.unwrap_or(ranked.value.grain_size),
            chunks_per_worker: self.pins.chunks.unwrap_or(ranked.value.chunks_per_worker),
            sequential_threshold: self.pins.threshold.unwrap_or(ranked.value.sequential_threshold),
            driver_rows_per_call: self.load.as_ref().map(|l| l.rows),
            work_per_call: self.load.as_ref().map(|l| l.work),
            incumbent_cost: ranked.incumbent_cost,
            cost: if manual { None } else { ranked.cost },
            manual,
        }
    }

    fn exposed(&self, env: &PlanningContext<'_, '_>, variant: usize, site: String)
        -> Result<Expression<'static, Scan, ExportError>>
    {
        let mut choices = self.offered(env, variant)?.into_iter();
        let value = choices.next().expect("nonempty scan alternatives");
        let incumbent_cost = self.quote(&value)?;
        let first = self.realize(Ranked { value, cost: incumbent_cost, incumbent_cost });
        let rest = choices.map(|value| {
            // Validate even a hidden coordinate, but don't calculate a
            // price that projection would immediately discard.
            let cost = if self.pins.manual() {
                value.check()?;
                None
            } else {
                self.quote(&value)?
            };
            Ok(self.realize(Ranked { value, cost, incumbent_cost }))
        }).collect::<Result<Vec<_>>>()?;
        Alternatives::new(first).extend(rest).named(site, |scan| format!(
            "grain_{}_chunks_{}_inline_below_{}",
            scan.grain_size, scan.chunks_per_worker, scan.sequential_threshold,
        )).map_err(ExportError)
    }
}

/// Select scan policies without constructing a compiler graph or queues.
pub fn select(env: &PlanningContext<'_, '_>) -> Result<ParallelPlan> {
    select_with(env, |variant, options| options.local(env, variant))
}

/// Replace the local ranking while retaining layout replay, variant identity,
/// scan accounting and the projection of manual coordinates onto the winner.
pub fn select_with(
    env: &PlanningContext<'_, '_>,
    mut choose: impl FnMut(usize, &ScanOptions<'_>) -> Result<Ranked<ScanSettings, f64>>,
) -> Result<ParallelPlan> {
    prepare(env, |variant, options| Ok(Some(options.realize(choose(variant, options)?))))
}

/// Expose the distinct projected policies of each named scan. Other scans
/// use the same local ranking as `select`, including application offers.
pub fn plans<'s>(
    env: &'s PlanningContext<'_, '_>,
    mut site: impl FnMut(usize) -> Option<String>,
) -> Result<Search<'s, ParallelPlan, ExportError>> {
    let mut choices = Vec::new();
    let fixed = prepare(env, |variant, options| {
        let Some(name) = site(variant) else {
            return Ok(Some(options.realize(options.local(env, variant)?)));
        };
        let scan = options.exposed(env, variant, name)?;
        choices.push(scan.then(move |scan| Ok((variant, scan))));
        Ok(None)
    })?;
    if choices.is_empty() {
        return Ok(Search::pure(fixed));
    }
    Ok(Expression::sequence(choices).then(move |scans| {
        let mut variants = fixed.variants.clone();
        variants.extend(scans);
        Ok(ParallelPlan {
            storage: fixed.storage.clone(), threshold: fixed.threshold, grain: fixed.grain, variants,
        })
    }).into())
}

// Check layout replay and account for each physical owner once per solution.
// A deferred scan contributes an expression instead of a fixed row.
fn prepare(
    env: &PlanningContext<'_, '_>,
    mut choose: impl FnMut(usize, &ScanOptions<'_>) -> Result<Option<Scan>>,
) -> Result<ParallelPlan> {
    let recorded = env.recorded;
    let storage = storage_replay(&recorded.storage, &env.planned.storage)?;
    // The exported Round owns scan policy, not the outer shard certificate.
    let (threshold, grain) = partition_defaults(recorded);
    let mut policy = ParallelPlan { storage, threshold, grain, variants: BTreeMap::new() };
    let machine = Machine::from_target(env);
    let sizes = extents(env);
    for (component, stratum) in env.planned.context.strata.iter().enumerate() {
        let old = &recorded.context.strata[component];
        let schedule = &recorded.schedule.strata[component];
        for (phase, before, after) in [
            (round::schedule::SEED, &old.seeds, &stratum.seeds),
            (round::schedule::STEP, &old.steps, &stratum.steps),
        ] {
            for (index, rule) in after.iter().enumerate() {
                let variant = rule.variant;
                let original = before.get(index).filter(|r| r.variant == variant)
                    .ok_or_else(|| error("parallel phase/variant changed during adoption"))?;
                let h = &env.report.holes[original.hole];
                let v = &env.planned.storage.seminaive.variants[variant];
                if !matches!(h.origin, Origin::Rule { source_rule, original_delta, .. }
                    if v.rule == source_rule && v.delta == original_delta)
                {
                    return Err(error("parallel variant identity changed during adoption"));
                }
                let pins = ScanPins::read(env, variant)?;
                let Some(scan) = &rule.scan else {
                    if pins.manual() {
                        return Err(error(format!("variant {variant} does not own a partitionable scan")));
                    }
                    continue;
                };
                let prior = schedule.policy.iter().find(|p| p.phase == phase && p.index == index);
                // A factored product or cut frontier is not a Rayon scan.
                // Charge only evaluation, never shared index construction.
                let decided = env.proposals.realization(h).filter(|d| d.factor.is_none());
                let total = match decided.and_then(|d| d.work) {
                    Some(work) => Some(work),
                    None => env.proposals.evaluation_work(h)?,
                };
                let cascade = decided.and_then(|d| d.order.cascade.as_ref());
                let options = ScanOptions {
                    pins,
                    load: load(env, h, scan, &sizes, cascade, total),
                    machine: machine.as_ref(),
                    incumbent: ScanSettings {
                        grain_size: prior.and_then(|p| p.grain).unwrap_or(grain),
                        chunks_per_worker: CHUNKS_PER_WORKER,
                        sequential_threshold: prior.and_then(|p| p.inline_below).unwrap_or(threshold),
                    },
                };
                if let Some(scan) = choose(variant, &options)? {
                    policy.variants.insert(variant, scan);
                }
            }
        }
    }
    Ok(policy)
}
