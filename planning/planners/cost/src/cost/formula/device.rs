//! GPU composition. The generic path algebra knows neither this refinement
//! nor the producer's cut model. A cut suggestion is not a frontier proof.
//! Structural choices use singleton suggestions or ordinal preferences.
//! Bind their dependent continuations before ranking root placement.
use super::{ExpansionPolicy, Origin, PlanningContext, Result, RuleConstraints, error, round};
use super::schedule::packages::{DistributeRoots, ExpansionPool, FactorRoot, ReservePreviousOutput, SplitLevels};
use std::collections::BTreeMap;
use cq_cost_model::{Basis, HoleAdvice, record::ExportError, variables::Decided};
use cq_evidence::{Admission, Claim, RationalFact, RoundObservations};
use cq_schedule::{policy::Alternatives, symbolic::{Expression, Search}};
use cq_syntax::{declared_evidence::EvidenceView, symbol_name};
use serde::Serialize;

/// Reproduce the unscheduled device route from independently reconstructed
/// host storage. No recorded Fork queues or input bindings are carried over.
#[cfg(feature = "device-replay")]
pub fn check_incumbent(original: &round::Program, serial: &round::Program) -> Result<()> {
    let mut program = cq_datalog_configuration::DatalogConfiguration::defaults();
    program.cq = Some(cq_datalog_fork::cq_defaults());
    super::emit::device_route(&mut program, original, None)?;
    let pipeline = program.resolve_entry(false)?;
    let [.., canonical, storage, fork, bind, _print] = pipeline.passes.as_slice() else {
        return Err(error("incomplete stock GPU incumbent pipeline"));
    };
    let ordered = cq_datalog_optimizations::canonical(&serial.storage, canonical.arguments.clone())?;
    let device = cq_gpu_datalog_core::storage::compile_with(&ordered, storage.arguments.clone())?;
    let forked = cq_datalog_fork::compile_with(&device, fork.arguments.clone())?;
    let replay = cq_gpu_datalog_core::bindings::compile_with(&forked, bind.arguments.clone())?;
    if replay != *original {
        return Err(error("the stock GPU macro cannot replay the compiler graph incumbent exactly"));
    }
    Ok(())
}

/// Requested execution of a steady variant. Adaptive probes with ordinary
/// rounds. CycleMembers requires a separate diagonal-use proof at replay.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum Recursion { Rounds, Adaptive, Sweep, CycleMembers }

/// What the emitter is asked to do, distinct from the abstract optimum.
#[derive(Clone, Serialize)]
pub struct GpuRulePlan {
    pub recursion: Option<Recursion>,
    #[serde(rename = "factor")]
    pub factor_root: bool,
    #[serde(rename = "split")]
    pub split_levels: bool,
    #[serde(rename = "pool")]
    pub expansion_pool: ExpansionPolicy,
    #[serde(rename = "spread")]
    pub distribute_roots: bool,
    #[serde(rename = "reserve_previous")]
    pub reserve_previous_output: bool,
    pub suggested_cuts: Vec<usize>,
    pub declared_cost: Option<f64>,
    pub spread_cost: Option<f64>,
}

#[derive(Clone, Serialize)]
pub struct MergePolicy {
    pub ratio: usize,
    pub basis: String,
    pub cost: Option<f64>,
}

fn value(fact: &RationalFact) -> Option<f64> {
    let r = fact.value.as_ref()?;
    let n = r.numerator.parse::<f64>().ok()? / r.denominator.parse::<f64>().ok()?;
    n.is_finite().then_some(n)
}

#[derive(Clone, Default)]
pub struct GpuPlan {
    pub scheduling: BTreeMap<usize, GpuRulePlan>,
    pub order: Vec<usize>,
    pub maintenance: BTreeMap<String, MergePolicy>,
    // Preserve the established printer order, including cycle replacements.
    pub adaptive: Vec<usize>,
    pub sweep: bool,
}

/// The valuation prefers its own realization (or the recorded one when no
/// witness survives adoption). A manual singleton must still be eligible:
/// Policy.manual_exact does not let a pin establish an implementation.
pub fn factor_roots(eligible: bool) -> Alternatives<bool, impl Iterator<Item = bool>> {
    Alternatives::new(false).extend(eligible.then_some(true))
}

/// A shape proof applies only to the unexpanded step. Replay checks the
/// same logical proof against the actual layouts.
#[derive(Clone, Copy)]
pub enum Propagation { Ordinary, Linear, Guarded }

/// Indexed by stable Incremental variant, never by hole number.
pub fn propagations(planned: &round::Program, sweep: Option<bool>) -> Vec<Propagation> {
    let mut shapes = vec![Propagation::Ordinary; planned.storage.incremental.variants.len()];
    if sweep != Some(false) {
        for i in 0..planned.context.strata.len() {
            let Some(shape) = round::propagation::recognize(planned, i) else { continue };
            if shape.guards.iter().filter(|g| g.positive).count() > 1 { continue; }
            shapes[shape.variant] = if sweep.is_none() && shape.guarded_input(planned) {
                Propagation::Guarded
            } else {
                Propagation::Linear
            };
        }
    }
    shapes
}

/// Coupled choices: grid splits address edge expansions; only interior
/// boundaries suggest sharing. Neither request manufactures frontier records.
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct Expansion {
    pub factor_root: bool,
    pub split_levels: bool,
    pub pool: ExpansionPolicy,
}

/// Use only cuts witnessed for this factorization. In particular, pinning
/// against the valuation discards both its cuts and its cascade price.
pub fn expansions(
    factor_root: bool, cuts: &[usize], levels: usize, pin: &RuleConstraints,
) -> Alternatives<Expansion, impl Iterator<Item = Expansion>> {
    let split = cuts.iter().any(|&k| k == 1 || k + 1 == levels);
    let pool = if cuts.iter().any(|&k| k > 1 && k + 1 < levels) {
        ExpansionPolicy::Shared
    } else {
        ExpansionPolicy::Private
    };
    let pinned_pool = pin.get::<ExpansionPool>().copied();
    Alternatives::new(split).pin(pin.get::<SplitLevels>().copied()).bind(move |split_levels| {
        Alternatives::new(pool).pin(pinned_pool).map(move |pool| {
            Expansion { factor_root, split_levels, pool }
        })
    })
}

impl Expansion {
    /// An expanded step cannot also use an immediate recursive driver.
    pub fn scheduled(self) -> bool {
        self.factor_root || self.split_levels || matches!(self.pool, ExpansionPolicy::Frontier(_))
    }

    /// Spread is the incumbent even when neither alternative has a price.
    /// A frontier has no single-part implementation.
    pub fn distributions(self) -> Alternatives<bool, impl Iterator<Item = bool>> {
        Alternatives::new(true).extend((!matches!(self.pool, ExpansionPolicy::Frontier(_))).then_some(false))
    }

    /// A global sweep requests immediate propagation only on eligible,
    /// otherwise unscheduled steps. A seed has no recursion at all.
    pub fn recursions(
        self, seed: bool, shape: Propagation, sweep: Option<bool>,
    ) -> Alternatives<Option<Recursion>, impl Iterator<Item = Option<Recursion>>> {
        let available = !seed && !self.scheduled() && !matches!(shape, Propagation::Ordinary);
        let automatic = if available && matches!(shape, Propagation::Guarded) {
            Recursion::Adaptive
        } else {
            Recursion::Rounds
        };
        Alternatives::new((!seed).then_some(automatic)).pin(sweep.map(|force| {
            (!seed).then_some(if available && force { Recursion::Sweep } else { Recursion::Rounds })
        }))
    }
}

/// A seed is invoked only once, so there is no previous publication.
pub fn reservations(seed: bool) -> Alternatives<bool> {
    Alternatives::new(!seed)
}

/// A candidate borrows no model state. Copy suggested cuts into the report
/// only once, after selection, not once per possible root placement.
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct RuleCandidate {
    pub expansion: Expansion,
    pub recursion: Option<Recursion>,
    pub reserve_previous: bool,
    pub spread: bool,
}

/// Planning.bind_order: the continuation sees the actual pool and split,
/// including manual restrictions, not the unconstrained cut suggestion.
pub fn rule_candidates(
    expansion: Expansion, seed: bool, shape: Propagation, sweep: Option<bool>, pin: &RuleConstraints,
) -> Alternatives<RuleCandidate, impl Iterator<Item = RuleCandidate>> {
    let reserve = pin.get::<ReservePreviousOutput>().copied();
    let distribute = pin.get::<DistributeRoots>().copied();
    expansion.recursions(seed, shape, sweep).bind(move |recursion| {
        reservations(seed).pin(reserve).bind(move |reserve_previous| {
            expansion.distributions().pin(distribute).map(move |spread| {
                RuleCandidate { expansion, recursion, reserve_previous, spread }
            })
        })
    })
}

/// Compare a single root part to work/G plus the largest indivisible unit.
/// Neither a per-row estimate nor an unknown number of rounds is a run total.
fn prices(env: &PlanningContext<'_, '_>, h: &HoleAdvice, d: Option<&Decided>, evaluation: Option<f64>) -> Option<(f64, f64)> {
    let machine = env.report.target_constants.partition.as_ref()?;
    let g = value(&machine.workers)?.max(1.0);
    let candidate = &h.candidates[h.selected];
    let (work, span) = if let Some(d) = d.filter(|d| d.cuts.is_some()) {
        (
            d.work?,
            d.cuts.as_ref()?.cost() * d.order.cascade.as_ref()?.rounds,
        )
    } else {
        if h.basis == Basis::PerRow || h.origin.changing() {
            return None;
        }
        (evaluation?, candidate.unit? as f64)
    };
    let spread = work / g + span;
    (work.is_finite() && spread.is_finite()).then_some((work, spread))
}

/// The same pair of quotes is reported even when placement is pinned.
#[derive(Clone, Copy)]
pub struct RootPrices {
    pub declared: Option<f64>,
    pub spread: Option<f64>,
}

impl RootPrices {
    /// Reject a contradictory pin even when both prices are missing.
    pub fn quote(self, variant: usize, candidate: &RuleCandidate) -> Result<Option<f64>> {
        if matches!(candidate.expansion.pool, ExpansionPolicy::Frontier(_)) && !candidate.spread {
            return Err(error(format!("variant {variant}: frontier requires spread roots")));
        }
        Ok(if candidate.spread { self.spread } else { self.declared })
    }
}

/// Quote the compatible realization only, falling back to evaluation work
/// for a non-changing hole with a partition model and no witnessed cuts.
pub fn root_prices(
    env: &PlanningContext<'_, '_>, h: &HoleAdvice, d: Option<&Decided>,
) -> Result<RootPrices> {
    let evaluation = if d.and_then(|x| x.cuts.as_ref()).is_none()
        && !h.origin.changing() && env.report.target_constants.partition.is_some() {
        env.proposals.evaluation_work(h)?
    } else { None };
    let pair = prices(env, h, d, evaluation);
    Ok(RootPrices { declared: pair.map(|p| p.0), spread: pair.map(|p| p.1) })
}

/// The only cascade that may inform expansion after selecting a root.
/// The stock candidates respect the requested coordinates. Additional
/// candidates must satisfy those same constraints and replay obligations.
pub struct RuleOptions<'a> {
    pub variant: usize,
    pub cuts: &'a [usize],
    pub prices: RootPrices,
    /// Cascade depth and root realization to which the quoted cuts apply.
    pub levels: usize,
    pub factor: bool,
    seed: bool,
    pin: std::borrow::Cow<'a, RuleConstraints>,
    sweep: Option<bool>,
}

impl RuleOptions<'_> {
    /// Bind the recognized step to this variant's compatible expansion.
    pub fn candidates(
        &self, shape: Propagation,
    ) -> Alternatives<RuleCandidate, impl Iterator<Item = RuleCandidate> + '_> {
        expansions(self.factor, self.cuts, self.levels, &self.pin)
            .bind(move |expansion| rule_candidates(expansion, self.seed, shape, self.sweep, &self.pin))
    }

    fn plan(&self, chosen: RuleCandidate) -> GpuRulePlan {
        GpuRulePlan {
            recursion: chosen.recursion,
            factor_root: chosen.expansion.factor_root,
            split_levels: chosen.expansion.split_levels,
            expansion_pool: chosen.expansion.pool,
            distribute_roots: chosen.spread,
            reserve_previous_output: chosen.reserve_previous,
            suggested_cuts: self.cuts.to_vec(),
            declared_cost: self.prices.declared,
            spread_cost: self.prices.spread,
        }
    }
}

/// Non-rule holes have no GPU rule alternatives. Factor preference is
/// ordinal agreement with the chosen valuation, not work comparable to
/// the subsequent root quotes.
pub fn rule_options<'a>(
    env: &'a PlanningContext<'_, '_>, h: &'a HoleAdvice,
) -> Result<Option<RuleOptions<'a>>> {
    let Origin::Rule { variant, seed, .. } = h.origin else { return Ok(None) };
    Ok(Some(realizations(env, h, variant, seed, false)?.0))
}

// Each root has its own cuts and quotes. Open the boolean family before
// applying the valuation preference, never mixing quotes across roots.
fn realizations<'a>(
    env: &'a PlanningContext<'_, '_>, h: &'a HoleAdvice, variant: usize, seed: bool, open: bool,
) -> Result<(RuleOptions<'a>, Option<RuleOptions<'a>>)> {
    let old = &env.recorded.storage.incremental.variants[variant];
    let v = env.planned.storage.incremental.variants.get(variant)
        .filter(|v| v.rule == old.rule && v.delta == old.delta)
        .ok_or_else(|| error("variant identity changed during adoption"))?;
    let d = env.proposals.realization(h);
    let constraints = env.constraints();
    let pin = constraints.variants.get(&variant).map(std::borrow::Cow::Borrowed).unwrap_or_default();
    let eligible = round::incremental::factored_root(v).is_some();
    let pinned = pin.get::<FactorRoot>().copied();
    if pinned == Some(true) && !eligible {
        return Err(error(format!("variant {variant}: ineligible factor root")));
    }
    let factors = factor_roots(eligible).pin(pinned);
    let (first, other) = if open {
        let mut roots = factors.into_iter();
        (roots.next().unwrap(), roots.next())
    } else {
        let preferred = d.map_or(old.factor, |d| d.factor.is_some());
        (factors.select(|&factor| Some(factor != preferred)).value, None)
    };
    let realize = |factor| -> Result<_> {
        let d = d.filter(|d| d.factor.is_some() == factor);
        let cuts = d.and_then(|d| d.cuts.as_ref()).map_or(&[][..], |cuts| cuts.at.as_slice());
        let levels = d.and_then(|d| d.order.cascade.as_ref()).map_or(0, |c| c.levels.len());
        Ok(RuleOptions {
            variant, cuts, prices: root_prices(env, h, d)?, levels, factor, seed, pin: pin.clone(),
            sweep: constraints.sweep,
        })
    };
    Ok((realize(first)?, other.map(realize).transpose()?))
}

/// Diagonal closure replaces *both* writers. Offer the replacement only
/// after seeing the complete schedule, including pins on the seed. The
/// separate diagonal-use proof remains a replay obligation (Diagonal.v).
pub fn cycle_recursions(
    planned: &round::Program, stratum: usize, scheduling: &BTreeMap<usize, GpuRulePlan>,
) -> Option<(usize, Alternatives<Recursion, impl Iterator<Item = Recursion>>)> {
    let cycle = round::cycle::recognize(planned, stratum)?;
    let seed = planned.context.strata[stratum].seeds[0].variant;
    let current = scheduling.get(&cycle.variant)?.recursion?;
    let eligible = [seed, cycle.variant].iter().all(|v| scheduling.get(v).is_some_and(|r| {
        let expansion = Expansion {
            factor_root: r.factor_root, split_levels: r.split_levels, pool: r.expansion_pool,
        };
        !expansion.scheduled()
    }));
    Some((cycle.variant, Alternatives::new(current).extend(eligible.then_some(Recursion::CycleMembers))))
}

/// Coordinates are stable Incremental variants or independent storage owners.
/// A cycle is keyed by the step whose recursive driver it would replace.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DeviceChoice<'a> {
    Rule(usize),
    Maintenance(&'a str),
    Cycle(usize),
}

fn driver_name(recursion: Recursion) -> &'static str {
    match recursion {
        Recursion::Rounds => "rounds",
        Recursion::Adaptive => "adaptive",
        Recursion::Sweep => "sweep",
        Recursion::CycleMembers => "cycle_members",
    }
}

fn rule_label(candidate: &RuleCandidate) -> String {
    let Expansion { factor_root, split_levels, pool } = candidate.expansion;
    format!("factor_{factor_root}_split_{split_levels}_pool_{pool}_{}_reserve_{}_spread_{}",
        candidate.recursion.map_or("seed", driver_name), candidate.reserve_previous, candidate.spread)
}

// Keep fixed decisions in place. Only the named families need expressions;
// the ordinary selector never builds a symbolic product or clones a plan.
enum Decision {
    Rule(usize, GpuRulePlan),
    Maintenance(String, MergePolicy),
    Cycle(usize, Recursion),
}

#[derive(Default)]
struct PartialPlan<'s> {
    fixed: GpuPlan,
    open: Vec<Expression<'s, Decision, ExportError>>,
}

impl<'s> PartialPlan<'s> {
    fn rules(
        &mut self, env: &'s PlanningContext<'_, '_>, site: &impl Fn(DeviceChoice<'_>) -> Option<String>,
    ) -> Result<()> {
        let sweep = env.constraints().sweep;
        self.fixed.sweep = sweep == Some(true);
        let shapes = propagations(env.planned, sweep);
        for h in &env.report.holes {
            let Origin::Rule { variant, seed, .. } = h.origin else { continue };
            let name = site(DeviceChoice::Rule(variant));
            let (first, other) = realizations(env, h, variant, seed, name.is_some())?;
            let shape = shapes[variant];
            self.fixed.order.push(variant);
            if let Some(name) = name {
                let candidates = first.candidates(shape)
                    .extend(other.iter().flat_map(|root| root.candidates(shape)))
                    .named(name, rule_label).map_err(ExportError)?;
                self.open.push(candidates.then(move |chosen| {
                    let root = if chosen.expansion.factor_root == first.factor {
                        &first
                    } else {
                        other.as_ref().unwrap()
                    };
                    root.prices.quote(variant, &chosen)?;
                    Ok(Decision::Rule(variant, root.plan(chosen)))
                }));
            } else {
                let chosen = first.candidates(shape)
                    .try_select(|candidate| first.prices.quote(variant, candidate))?.value;
                self.fixed.scheduling.insert(variant, first.plan(chosen));
            }
        }
        Ok(())
    }

    fn cycles(
        &mut self, env: &PlanningContext<'_, '_>, site: &impl Fn(DeviceChoice<'_>) -> Option<String>,
    ) -> Result<()> {
        if env.constraints().sweep.is_some() { return Ok(()); }
        let plan = &mut self.fixed;
        plan.adaptive.extend(plan.order.iter().copied().filter(|v| {
            plan.scheduling[v].recursion == Some(Recursion::Adaptive)
        }));
        for i in 0..env.planned.context.strata.len() {
            let Some((variant, choices)) = cycle_recursions(env.planned, i, &plan.scheduling) else { continue };
            if let Some(name) = site(DeviceChoice::Cycle(variant)) {
                let drivers = choices.named(name, |&r| driver_name(r).into()).map_err(ExportError)?;
                self.open.push(drivers.then(move |r| Ok(Decision::Cycle(variant, r))));
                // Reserve the printer position in stratum order. Drop it if
                // the choice keeps the ordinary driver.
                plan.adaptive.push(variant);
            } else {
                let chosen = choices.select(|&r| Some(r != Recursion::CycleMembers)).value;
                if chosen == Recursion::CycleMembers {
                    plan.scheduling.get_mut(&variant).unwrap().recursion = Some(chosen);
                    plan.adaptive.push(variant);
                }
            }
        }
        Ok(())
    }

    fn expand(self) -> Search<'s, GpuPlan, ExportError> {
        if self.open.is_empty() { return Search::pure(self.fixed); }
        Expression::sequence(self.open).then(move |choices| {
            let mut plan = self.fixed.clone();
            for choice in choices {
                match choice {
                    Decision::Rule(v, rule) => { plan.scheduling.insert(v, rule); }
                    Decision::Maintenance(key, policy) => { plan.maintenance.insert(key, policy); }
                    Decision::Cycle(v, r) => { plan.scheduling.get_mut(&v).unwrap().recursion = Some(r); }
                }
            }
            plan.adaptive.retain(|v| matches!(plan.scheduling[v].recursion,
                Some(Recursion::Adaptive | Recursion::CycleMembers)));
            Ok(plan)
        }).into()
    }
}

/// Name a coordinate to compare complete implementations instead of ranking
/// it locally. The driver alternatives depend on *both* selected writers.
/// Manual restrictions still apply and singleton families have no binding.
pub fn plans<'s>(
    env: &'s PlanningContext<'_, '_>, site: impl Fn(DeviceChoice<'_>) -> Option<String> + 's,
) -> Result<Search<'s, GpuPlan, ExportError>> {
    let mut base = PartialPlan::default();
    base.maintenance(env, &site)?;
    base.rules(env, &site)?;
    Ok(base.expand().bind(move |fixed| {
        let mut rest = PartialPlan { fixed, open: Vec::new() };
        match rest.cycles(env, &site) {
            Ok(()) => rest.expand(),
            Err(e) => Search::invalid(e.0),
        }
    }))
}

/// Stock offline composition; lowering receives only the selected plan.
pub fn select(env: &PlanningContext<'_, '_>) -> Result<GpuPlan> {
    let mut plan = PartialPlan::default();
    plan.maintenance(env, &|_| None)?;
    plan.rules(env, &|_| None)?;
    plan.cycles(env, &|_| None)?;
    Ok(plan.fixed)
}

// One row of admission probes the live runs; each geometric merge moves
// both inputs. Rates are declared work units, not fitted GPU timings.
fn traffic(ratio: usize, batches: impl Iterator<Item = u64>) -> (f64, f64) {
    let mut runs = Vec::<u128>::new();
    let (mut probes, mut merged) = (0.0, 0.0);
    for batch in batches.filter(|&n| n != 0) {
        probes += batch as f64 * runs.len() as f64;
        let mut n = batch as u128;
        while runs.last().is_some_and(|last| last / (ratio as u128) < n) {
            n += runs.pop().unwrap();
            merged += n as f64;
        }
        runs.push(n);
    }
    (probes, merged)
}

// Precompute the publication counts that leave just one run. After a
// single run of size a, the suffix evolves independently until its first
// single run b > floor(a/r); that publication merges the two. During those
// b steps every probe also visits a. Decompose the final incomplete suffix
// by the same rule. No loop over all predicted rounds for fixed r.
fn uniform(ratio: usize, rows: u64, rounds: u64) -> Option<(f64, f64)> {
    let r = ratio as u64;
    let batch = rows as f64 / rounds as f64;
    if rounds <= r {
        let n = rounds as f64;
        return Some(((n - 1.0) * batch, (n * (n + 1.0) / 2.0 - 1.0) * batch));
    }
    // Each r successive states more than doubles the count: b > a/r.
    // Bound external offers by the same worst-case table as the stock
    // family. A missing quote must not allocate in proportion to rounds.
    const MAX_STATES: usize = 8 * u64::BITS as usize;
    if ratio > MAX_STATES {
        return None; // The first r publications would all need a state.
    }
    let mut single = vec![(1u64, 0.0, 0.0)];
    let mut suffix = 0;
    while let Some(&(a, reads, moves)) = single.last() {
        while single[suffix].0 <= a / r {
            suffix += 1;
        }
        let (b, extra_reads, extra_moves) = single[suffix];
        if b > rounds - a {
            break;
        }
        if single.len() == MAX_STATES {
            return None;
        }
        single.push((
            a + b,
            reads + extra_reads + b as f64,
            moves + extra_moves + (a + b) as f64,
        ));
    }
    let (mut probes, mut merges, mut remaining) = (0.0, 0.0, rounds);
    for (size, reads, moves) in single.into_iter().rev() {
        if size <= remaining {
            remaining -= size;
            probes += reads + remaining as f64;
            merges += moves;
            if remaining == 0 {
                break;
            }
        }
    }
    Some((probes * batch, merges * batch))
}

const RATIOS: [usize; 3] = [2, 4, 8];

/// Recorded incumbent, then the stock family in stable order. Library
/// offers for `schedule::packages::SizeRatio` come after these candidates.
pub fn ratios(baseline: usize) -> Alternatives<usize, impl Iterator<Item = usize>> {
    Alternatives::new(baseline).extend(RATIOS.into_iter().filter(move |&r| r != baseline))
}

enum Publications<'a> {
    Measured(&'a RoundObservations),
    Uniform { rows: u64, rounds: u64 },
}

/// One evidence basis and one pair of declared rates for every competitor.
pub struct MaintenancePrices<'a> {
    pub basis: String,
    publications: Publications<'a>,
    build: f64,
    merge: f64,
}

impl MaintenancePrices<'_> {
    /// Measured histories support arbitrary ratios. Uniform extrapolation
    /// returns unknown when it would exceed the stock table bound.
    pub fn quote(&self, ratio: usize) -> Option<f64> {
        if ratio < 2 { return None; }
        let (reads, merges) = match self.publications {
            Publications::Measured(history) => traffic(
                ratio, history.entries.iter().map(|e| e.delta_rows.value.unwrap()),
            ),
            Publications::Uniform { rows, rounds } => uniform(ratio, rows, rounds)?,
        };
        let work = self.build * reads + self.merge * merges;
        work.is_finite().then_some(work)
    }
}

/// Use only complete, matching history, or exact paired estimates for a
/// recorded stock ratio. No evidence means no authority to switch ratios.
pub fn maintenance_prices<'a>(
    env: &'a PlanningContext<'_, '_>, name: &str, baseline: usize,
) -> Option<MaintenancePrices<'a>> {
    let stats = env.proposals.statistics();
    let source = &env.recorded.storage.incremental.strata.source;
    let mapped = source
        .declared_evidence
        .as_ref()?
        .bindings
        .iter()
        .find(|b| b.view == EvidenceView::Full && symbol_name(&b.relation) == name);
    let relation = mapped.map_or(name, |b| b.source.as_str());
    let id = &env.input.identity;
    let measured = stats.observations.rounds.iter().find(|r| {
        r.relation == relation
            && r.complete
            && r.run.completed
            && r.run.program_hash == id.program_hash
            && r.run.configuration_hash == id.configuration_hash
            && r.run.admission == Admission::InsertOnlySet
            && r.entries
                .iter()
                .all(|e| e.delta_rows.claim == Claim::Equal && e.delta_rows.value.is_some())
    });
    let target = &env.report.target_constants;
    let build = value(&target.build_per_row_h)?;
    let merge = value(&target.merge_per_row_m)?;
    if let Some(history) = measured {
        return Some(MaintenancePrices {
            basis: history.run.run_id.clone(),
            publications: Publications::Measured(history),
            build,
            merge,
        });
    }
    let recorded = match mapped {
        Some(b) => stats.relations.get(&b.source),
        None => stats.relations.get(&format!("inferred:{name}")),
    };
    let recursive = recorded?.recursive.as_ref()?;
    if recursive.final_rows.claim != Claim::Equal || recursive.rounds.claim != Claim::Equal {
        return None;
    }
    let (rows, rounds) = (recursive.final_rows.value?, recursive.rounds.value?);
    if rows == 0 || rounds == 0 {
        return None;
    }
    if !RATIOS.contains(&baseline) {
        return None;
    }
    Some(MaintenancePrices {
        basis: format!("uniform:{}:{}", recursive.final_rows.id, recursive.rounds.id),
        publications: Publications::Uniform { rows, rounds: rounds.min(rows) },
        build,
        merge,
    })
}

/// A pin replaces the entire extended family and is never priced. On a
/// cold history Planning.select retains the recorded, unpriced incumbent.
pub fn select_maintenance(env: &PlanningContext<'_, '_>) -> Result<BTreeMap<String, MergePolicy>> {
    let mut plan = PartialPlan::default();
    plan.maintenance(env, &|_| None)?;
    Ok(plan.fixed.maintenance)
}

impl PartialPlan<'_> {
    fn maintenance(
        &mut self, env: &PlanningContext<'_, '_>, site: &impl Fn(DeviceChoice<'_>) -> Option<String>,
    ) -> Result<()> {
        let pins = &env.constraints().ratios;
        let source = &env.recorded.storage.incremental.strata.source;
        let device = env.recorded.storage.device.as_ref().ok_or_else(|| error("missing device realization"))?;
        for (decl, stored) in source.declarations.iter().zip(&device.relations) {
            if decl.value.is_some() || source.views.iter().any(|v| {
                v.name == decl.name && v.predicates.is_empty() && v.repeats().is_empty()
            }) {
                continue;
            }
            let key = symbol_name(&decl.name);
            let baseline = stored.ratio.unwrap_or(device.ratio);
            let pin = pins.get(&key).copied();
            let prices = if pin.is_none() { maintenance_prices(env, &key, baseline) } else { None };
            let options = env.alternatives::<super::schedule::packages::SizeRatio, _>(
                &key, ratios(baseline),
            )?.pin(pin).map(|ratio| (ratio, prices.as_ref().and_then(|p| p.quote(ratio))));
            let checked = |&(ratio, cost): &(usize, Option<f64>)| {
                if ratio < 2 {
                    return Err(error("device maintenance ratio must be at least two"));
                }
                Ok(cost)
            };
            let basis = |prices: Option<MaintenancePrices<'_>>| match prices {
                Some(p) => p.basis,
                None if pin.is_some() => "pinned".into(),
                None => "recorded: no complete history or paired row/round estimates".into(),
            };
            let exposed = if pin.is_none() { site(DeviceChoice::Maintenance(&key)) } else { None };
            if let Some(name) = exposed {
                let family = options.named(name, |(ratio, _)| format!("ratio_{ratio}")).map_err(ExportError)?;
                let basis = prices.map_or_else(|| "whole-plan selection: unpriced".into(), |p| p.basis);
                self.open.push(family.then(move |choice| {
                    let cost = checked(&choice)?;
                    Ok(Decision::Maintenance(key.clone(), MergePolicy { ratio: choice.0, basis: basis.clone(), cost }))
                }));
            } else {
                let best = options.try_select(checked)?;
                self.fixed.maintenance.insert(key, MergePolicy { ratio: best.value.0, basis: basis(prices), cost: best.cost });
            }
        }
        for name in pins.keys() {
            if !self.fixed.maintenance.contains_key(name) {
                return Err(error(format!("no independent maintenance owner for {name}")));
            }
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn unbounded_ratio_offers_do_not_expand_a_predicted_history() {
        let rounds = u64::MAX;
        let prices = MaintenancePrices {
            basis: String::new(),
            publications: Publications::Uniform { rows: rounds, rounds },
            build: 1.0,
            merge: 1.0,
        };
        assert_eq!(prices.quote(usize::MAX / 2), None);
        for ratio in RATIOS {
            assert!(prices.quote(ratio).is_some());
        }
    }

    #[test]
    fn predicted_traffic_matches_online_geometric_merges() {
        for ratio in [2, 3, 4, 8, usize::MAX] {
            for rounds in 1..=130 {
                assert_eq!(
                    uniform(ratio, rounds * 7, rounds),
                    Some(traffic(ratio, (0..rounds).map(|_| 7)))
                );
            }
        }
    }
}
