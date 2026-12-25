//! GPU composition. The generic path algebra knows neither this refinement
//! nor the producer's cut model. A cut suggestion does not establish resume passes.
//! Bind stock suggestions and application expansions to their dependent
//! continuations before comparing complete rules.
use super::{ExpansionPolicy, Origin, PlanningContext, Result, RuleConstraints, error, native::StockConstraints, round};
use super::schedule::{Domain, RuleProperty, packages::{DistributeRoots, ExpansionPool, FactorRoot, ReservePreviousOutput, SplitLevels}};
use std::collections::BTreeMap;
use cq_cost_model::{Basis, HoleAdvice, record::{ExportError, Target}, variables::Decided};
use cq_evidence::{Admission, Claim, RationalFact, RoundObservations};
use cq_schedule::{policy::Alternatives, symbolic::{Expression, Search}};
use cq_syntax::{declared_evidence::EvidenceView, symbol_name};
use serde::Serialize;

// Use the runtime's allocation-free policy without linking the CUDA backend
// into the offline planner.
#[path = "../../../../../../backends/gpu/datalog-runtime/src/walk_policy.rs"]
pub mod walk_policy;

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

/// Requested execution of a steady variant. Adaptive lets the runtime
/// replace rounds by a closure whose conditions it observes: a guarded sweep
/// after probing with ordinary rounds, or pointer jumping straight after the
/// seeds when key evidence makes the step functional. A local walk instead
/// augments ordinary publication. CycleMembers requires a separate diagonal-use
/// proof at replay.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum Recursion { Rounds, Adaptive, #[serde(rename = "sweep")] BitvectorClosure, CycleMembers }

/// What the emitter is asked to do, distinct from the abstract optimum.
#[derive(Clone, Serialize)]
pub struct GpuRulePlan {
    pub recursion: Option<Recursion>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub walk: Option<Box<WalkAdvice>>,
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
pub enum Propagation { Ordinary, Linear, Guarded, Functional, Walk, Prefix }

fn propagation(planned: &round::Program, i: usize, sweep: Option<bool>) -> Option<(usize, Propagation)> {
    let candidate = cq_datalog_optimizations::sweep(planned, i)?;
    let kind = if sweep.is_some() {
        Propagation::Linear
    } else if candidate.guarded_input {
        Propagation::Guarded
    } else if candidate.propagation.functional(planned) {
        Propagation::Functional
    } else {
        Propagation::Linear
    };
    Some((candidate.propagation.variant, kind))
}

/// Indexed by stable Seminaive variant, never by hole number.
pub fn propagations(planned: &round::Program, sweep: Option<bool>) -> Vec<Propagation> {
    let mut shapes = vec![Propagation::Ordinary; planned.storage.seminaive.variants.len()];
    if sweep != Some(false) {
        for i in 0..planned.context.strata.len() {
            if let Some((variant, shape)) = propagation(planned, i, sweep) {
                shapes[variant] = shape;
            } else if sweep.is_none() && planned.context.observer.is_none()
                && round::cycle::recognize(planned, i).is_none() {
                for &relation in &planned.context.strata[i].members {
                    if let Some(plan) = round::expansion::eligible(planned, i, relation) {
                        shapes[plan.variant] = Propagation::Prefix;
                    } else if let Some((variant, _)) = round::walk::eligible(planned, i, relation) {
                        shapes[variant] = Propagation::Walk;
                    }
                }
            }
        }
    }
    shapes
}

/// Coupled choices: grid splits address edge expansions; only interior
/// boundaries suggest sharing. Neither request manufactures resume passes.
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct Expansion {
    pub factor_root: bool,
    pub split_levels: bool,
    pub pool: ExpansionPolicy,
}

/// `Library::offer::<Expansion>` supplies a coupled implementation for
/// one Seminaive variant. The provider supplies its legal continuations.
impl Domain for Expansion {
    type Key = usize;
    type Value = Self;
}

/// Use only cuts witnessed for this factorization. In particular, pinning
/// against the valuation discards both its cuts and its cascade price.
pub fn expansions(
    factor_root: bool, cuts: &[usize], levels: usize, pin: &RuleConstraints,
) -> Alternatives<Expansion, impl Iterator<Item = Expansion>> {
    Alternatives::new(Expansion::suggested(factor_root, cuts, levels).pinned(pin))
}

impl GpuRulePlan {
    pub(super) fn expansion(&self) -> Expansion {
        Expansion { factor_root: self.factor_root, split_levels: self.split_levels, pool: self.expansion_pool }
    }
}

impl Expansion {
    fn suggested(factor_root: bool, cuts: &[usize], levels: usize) -> Self {
        let split_levels = cuts.iter().any(|&k| k == 1 || k + 1 == levels);
        let pool = if cuts.iter().any(|&k| k > 1 && k + 1 < levels) {
            ExpansionPolicy::Shared
        } else {
            ExpansionPolicy::Private
        };
        Self { factor_root, split_levels, pool }
    }

    fn pinned(self, pin: &RuleConstraints) -> Self {
        Self {
            split_levels: pin.get::<SplitLevels>().copied().unwrap_or(self.split_levels),
            pool: pin.get::<ExpansionPool>().copied().unwrap_or(self.pool),
            ..self
        }
    }

    /// An expanded step cannot also use an immediate recursive driver.
    pub fn scheduled(self) -> bool {
        self.factor_root || self.split_levels || matches!(self.pool, ExpansionPolicy::ResumePasses(_))
    }

    /// Dynamic root tiling is the incumbent even when neither alternative has a price.
    /// Resume passes have no single-part implementation.
    pub fn distributions(self) -> Alternatives<bool, impl Iterator<Item = bool>> {
        Alternatives::new(true).extend((!matches!(self.pool, ExpansionPolicy::ResumePasses(_))).then_some(false))
    }

    /// A global bit-vector closure requests immediate propagation only on eligible,
    /// otherwise unscheduled steps. A seed has no recursion at all.
    pub fn recursions(
        self, seed: bool, shape: Propagation, sweep: Option<bool>,
    ) -> Alternatives<Option<Recursion>, impl Iterator<Item = Option<Recursion>>> {
        Alternatives::new(self.driver(seed, shape, sweep))
    }

    fn driver(self, seed: bool, shape: Propagation, sweep: Option<bool>) -> Option<Recursion> {
        if seed { return None; }
        Some(match (self.scheduled(), shape, sweep) {
            (false, Propagation::Guarded | Propagation::Functional | Propagation::Walk | Propagation::Prefix, None) => Recursion::Adaptive,
            (false, Propagation::Guarded | Propagation::Linear, Some(true)) => Recursion::BitvectorClosure,
            _ => Recursion::Rounds,
        })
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
    pub tile_roots_dynamically: bool,
}

/// `Library::offer::<RuleCandidate>` adds a complete policy, not the
/// Cartesian product of its fields. Bit-vector closure is a global request; diagonal
/// replacement is a separate decision made only after both writers exist.
impl Domain for RuleCandidate {
    type Key = usize;
    type Value = Self;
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
            expansion.distributions().pin(distribute).map(move |tile_roots_dynamically| {
                RuleCandidate { expansion, recursion, reserve_previous, tile_roots_dynamically }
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
    let dynamic_tiles = work / g + span;
    (work.is_finite() && dynamic_tiles.is_finite()).then_some((work, dynamic_tiles))
}

/// The same pair of quotes is reported even when placement is pinned.
#[derive(Clone, Copy, Default)]
pub struct RootPrices {
    pub declared: Option<f64>,
    pub dynamic_tiles: Option<f64>,
}

impl RootPrices {
    /// Reject a contradictory pin even when both prices are missing.
    pub fn quote(self, variant: usize, candidate: &RuleCandidate) -> Result<Option<f64>> {
        if matches!(candidate.expansion.pool, ExpansionPolicy::ResumePasses(_)) && !candidate.tile_roots_dynamically {
            return Err(error(format!("variant {variant}: resume passes require dynamic root tiles")));
        }
        Ok(if candidate.tile_roots_dynamically { self.dynamic_tiles } else { self.declared })
    }
}

/// Quote the compatible realization only, falling back to evaluation work
/// for a non-changing hole with a partition model and no witnessed cuts.
pub fn root_prices(
    env: &PlanningContext<'_, '_>, h: &HoleAdvice, d: Option<&Decided>,
) -> Result<RootPrices> {
    let evaluation = if d.and_then(|x| x.cuts.as_ref()).is_none() && h.basis != Basis::PerRow
        && !h.origin.changing() && env.report.target_constants.partition.is_some()
        && h.candidates[h.selected].unit.is_some() {
        env.proposals.evaluation_work(h)?
    } else { None };
    let pair = prices(env, h, d, evaluation);
    Ok(RootPrices { declared: pair.map(|p| p.0), dynamic_tiles: pair.map(|p| p.1) })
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
    suggested: Expansion,
    eligible: bool,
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

    // Open each domain once per variant, not once per root. Pins restrict
    // complete offers; never splice parts of incompatible proposals together.
    fn offered<'a>(
        &'a self, env: &PlanningContext<'_, '_>, other: Option<&'a Self>, shape: Propagation,
    ) -> Result<Alternatives<RuleCandidate, impl Iterator<Item = RuleCandidate> + 'a>> {
        let pin = &*self.pin;
        let stock = Alternatives::new(self.suggested.pinned(pin))
            .extend(other.map(|root| root.suggested.pinned(pin)));
        let expansions = env.alternatives::<Expansion, _>(&self.variant, stock)?;
        let rules = expansions.bind(move |e| rule_candidates(e, self.seed, shape, self.sweep, pin));
        let mut rows = env.alternatives::<RuleCandidate, _>(&self.variant, rules)?.into_iter();
        // Keep the incumbent even for contradictory pins: the implementation
        // check must diagnose them, not turn an empty family into a fallback.
        let first = rows.next().unwrap();
        // Local ranking has already fixed the preferred eligible root.
        // Without that choice or a pin, an illegal factor must reach the
        // implementation check rather than silently disappear.
        let factor = pin.get::<FactorRoot>().copied().or_else(|| {
            (self.eligible && other.is_none()).then_some(self.factor)
        });
        let split = pin.get::<SplitLevels>().copied();
        let pool = pin.get::<ExpansionPool>().copied();
        let reserve = pin.get::<ReservePreviousOutput>().copied();
        let tile_roots_dynamically = pin.get::<DistributeRoots>().copied();
        let rest = rows.filter(move |r| {
            let e = r.expansion;
            factor.is_none_or(|b| b == e.factor_root)
                && split.is_none_or(|b| b == e.split_levels)
                && pool.is_none_or(|p| p == e.pool)
                && reserve.is_none_or(|b| b == r.reserve_previous)
                && tile_roots_dynamically.is_none_or(|b| b == r.tile_roots_dynamically && (b || !matches!(e.pool, ExpansionPolicy::ResumePasses(_))))
                && (self.sweep.is_none() || e.driver(self.seed, shape, self.sweep) == r.recursion)
        });
        Ok(Alternatives::new(first).extend(rest))
    }

    fn checked_prices(&self, h: &HoleAdvice, shape: Propagation, r: &RuleCandidate) -> Result<RootPrices> {
        let variant = self.variant;
        if r.expansion.factor_root != self.factor {
            return Err(error(format!("variant {variant}: ineligible factor root")));
        }
        ExpansionPool::validate(Target::Gpu, &h.origin, &r.expansion.pool)?;
        ReservePreviousOutput::validate(Target::Gpu, &h.origin, &r.reserve_previous)?;
        let driver = r.expansion.driver(self.seed, shape, self.sweep);
        if r.recursion != driver && !(self.sweep.is_none() && !self.seed && r.recursion == Some(Recursion::Rounds)) {
            return Err(error(format!("variant {variant}: incompatible recursive driver")));
        }
        // A placement quote is not a price for another expansion or driver.
        Ok(if r.expansion == self.suggested && r.recursion == driver && r.reserve_previous != self.seed {
            self.prices
        } else {
            RootPrices::default()
        })
    }

    fn plan(&self, chosen: RuleCandidate, prices: RootPrices, walk: Option<Box<WalkAdvice>>) -> GpuRulePlan {
        GpuRulePlan {
            recursion: chosen.recursion,
            walk: walk.filter(|_| !chosen.expansion.scheduled()),
            factor_root: chosen.expansion.factor_root,
            split_levels: chosen.expansion.split_levels,
            expansion_pool: chosen.expansion.pool,
            distribute_roots: chosen.tile_roots_dynamically,
            reserve_previous_output: chosen.reserve_previous,
            suggested_cuts: self.cuts.to_vec(),
            declared_cost: prices.declared,
            spread_cost: prices.dynamic_tiles,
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
    let old = &env.recorded.storage.seminaive.variants[variant];
    let v = env.planned.storage.seminaive.variants.get(variant)
        .filter(|v| v.rule == old.rule && v.delta == old.delta)
        .ok_or_else(|| error("variant identity changed during adoption"))?;
    let d = env.proposals.realization(h);
    let constraints = env.constraints();
    let pin = constraints.variants.get(&variant).map(std::borrow::Cow::Borrowed).unwrap_or_default();
    let eligible = round::seminaive::can_factor_delta(v);
    let pinned = pin.get::<FactorRoot>().copied();
    if v.rejoin_payload && pinned == Some(false) {
        return Err(error(format!("variant {variant}: a split delta requires its factored root")));
    }
    let pinned = pinned.or(v.rejoin_payload.then_some(true));
    if pinned == Some(true) && !eligible {
        return Err(error(format!("variant {variant}: ineligible factor root")));
    }
    let factors = factor_roots(eligible).pin(pinned);
    let (first, other) = if open {
        let mut roots = factors.into_iter();
        (roots.next().unwrap(), roots.next())
    } else {
        let preferred = d.map_or(old.factorize_delta, |d| d.factor.is_some());
        (factors.select(|&factor| Some(factor != preferred)).value, None)
    };
    let realize = |factor: bool| -> Result<_> {
        let compatible = d.map_or(!factor, |d| d.factor.is_some() == factor);
        let d = d.filter(|_| compatible);
        let cuts = d.and_then(|d| d.cuts.as_ref()).map_or(&[][..], |cuts| cuts.at.as_slice());
        let levels = d.and_then(|d| d.order.cascade.as_ref()).map_or(0, |c| c.levels.len());
        let suggested = Expansion::suggested(factor, cuts, levels);
        let prices = if compatible && suggested.pinned(&pin) == suggested
            && pin.get::<ReservePreviousOutput>().is_none_or(|&reserve| reserve != seed) {
            root_prices(env, h, d)?
        } else {
            RootPrices::default()
        };
        Ok(RuleOptions {
            variant, cuts, prices, levels, factor, suggested, eligible, seed, pin: pin.clone(),
            sweep: env.request::<StockConstraints>().and_then(|p| p.sweep),
        })
    };
    Ok((realize(first)?, other.map(realize).transpose()?))
}

fn cycle_writers(
    planned: &round::Program, stratum: usize, scheduling: &BTreeMap<usize, GpuRulePlan>,
) -> Option<(usize, bool)> {
    let cycle = round::cycle::recognize(planned, stratum)?;
    let eligible = cycle.paths.writers().into_iter().all(|writer| {
        scheduling.get(&writer.variant).is_some_and(|r| !r.expansion().scheduled())
    });
    Some((cycle.paths.step.variant, eligible))
}

/// Diagonal closure replaces *both* writers. Offer the replacement only
/// after seeing the complete schedule, including pins on the seed. The
/// separate diagonal-use proof remains a replay obligation (Diagonal.v).
pub fn cycle_recursions(
    planned: &round::Program, stratum: usize, scheduling: &BTreeMap<usize, GpuRulePlan>,
) -> Option<(usize, Alternatives<Recursion, impl Iterator<Item = Recursion>>)> {
    let (variant, eligible) = cycle_writers(planned, stratum, scheduling)?;
    let current = scheduling.get(&variant)?.recursion?;
    // The recognized diagonal recurrence is unguarded. Never replace an
    // already selected immediate driver or add its ID to the packet twice.
    if current != Recursion::Rounds { return None; }
    Some((variant, Alternatives::new(current).extend(eligible.then_some(Recursion::CycleMembers))))
}

impl GpuPlan {
    // Recompute witnesses from the replayed Round, not from the candidate's
    // claims. Global bit-vector closure covers every eligible step; adaptive is opt-in.
    pub(super) fn check_recursion(&self, planned: &round::Program) -> Result<()> {
        let sweep = self.sweep.then_some(true);
        let shapes = propagations(planned, sweep);
        for (i, stratum) in planned.context.strata.iter().enumerate() {
            for step in &stratum.steps {
                let v = step.variant;
                let rule = &self.scheduling[&v];
                let valid = match rule.recursion {
                    Some(Recursion::CycleMembers) => cycle_writers(planned, i, &self.scheduling) == Some((v, true)),
                    Some(Recursion::Rounds) if !self.sweep || rule.expansion().scheduled() => true,
                    _ => rule.recursion == rule.expansion().driver(false, shapes[v], sweep),
                };
                if !valid {
                    return Err(error(format!("recursive driver cannot implement variant {v}")));
                }
            }
        }
        Ok(())
    }
}

/// Coordinates are stable Seminaive variants or independent storage owners.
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
        Recursion::BitvectorClosure => "sweep",
        Recursion::CycleMembers => "cycle_members",
    }
}

fn rule_label(candidate: &RuleCandidate) -> String {
    let Expansion { factor_root, split_levels, pool } = candidate.expansion;
    format!("factor_{factor_root}_split_{split_levels}_pool_{pool}_{}_reserve_{}_spread_{}",
        candidate.recursion.map_or("seed", driver_name), candidate.reserve_previous, candidate.tile_roots_dynamically)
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
        let sweep = env.request::<StockConstraints>().and_then(|p| p.sweep);
        self.fixed.sweep = sweep == Some(true);
        let shapes = propagations(env.planned, sweep);
        for h in &env.report.holes {
            let Origin::Rule { variant, seed, head_relation, .. } = h.origin else { continue };
            let name = site(DeviceChoice::Rule(variant));
            let (first, other) = realizations(env, h, variant, seed, name.is_some())?;
            let mut shape = shapes[variant];
            let walk = matches!(shape, Propagation::Walk | Propagation::Prefix).then(|| {
                let advice = walk_advice(env, head_relation, matches!(shape, Propagation::Prefix));
                if !advice.probe { shape = Propagation::Ordinary; }
                Box::new(advice)
            });
            self.fixed.order.push(variant);
            let candidates = first.offered(env, other.as_ref(), shape)?;
            if let Some(name) = name {
                let candidates = candidates.named(name, rule_label).map_err(ExportError)?;
                self.open.push(candidates.then(move |chosen| {
                    let root = other.as_ref().filter(|r| r.factor == chosen.expansion.factor_root).unwrap_or(&first);
                    let prices = root.checked_prices(h, shape, &chosen)?;
                    prices.quote(variant, &chosen)?;
                    Ok(Decision::Rule(variant, root.plan(chosen, prices, walk.clone())))
                }));
            } else {
                let chosen = candidates.try_select(|candidate| {
                    first.checked_prices(h, shape, candidate)?.quote(variant, candidate)
                })?;
                let prices = if chosen.cost.is_some() { first.prices } else { RootPrices::default() };
                self.fixed.scheduling.insert(variant, first.plan(chosen.value, prices, walk));
            }
        }
        Ok(())
    }

    fn cycles(
        &mut self, env: &PlanningContext<'_, '_>, site: &impl Fn(DeviceChoice<'_>) -> Option<String>,
    ) -> Result<()> {
        if env.request::<StockConstraints>().is_some_and(|p| p.sweep.is_some()) { return Ok(()); }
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

// Round series belong to a particular program *and* configuration. In
// particular a rewritten program with the same relation names is not a match.
fn measured_history<'a>(
    env: &'a PlanningContext<'_, '_>, relation: &str,
) -> Option<&'a RoundObservations> {
    let id = &env.input.identity;
    env.proposals.statistics().observations.rounds.iter().find(|r| {
        r.relation == relation
            && r.complete
            && r.run.completed
            && r.run.program_hash == id.program_hash
            && r.run.configuration_hash == id.configuration_hash
            && r.run.admission == Admission::InsertOnlySet
            && r.entries.iter().all(|e| e.delta_rows.claim == Claim::Equal && e.delta_rows.value.is_some())
    })
}

/// Permission to probe, not a promise that a path exists or a change to
/// normal rule evaluation. Only the live engine sees fan-out and admission.
#[derive(Clone, Serialize)]
pub struct WalkAdvice {
    pub probe: bool,
    pub reason: &'static str,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub run_id: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub window: Option<WalkWindow>,
}

/// Potential work saved in one sustained window, not a whole-run price.
#[derive(Clone, Serialize)]
pub struct WalkWindow {
    pub after_round: usize,
    pub possible_hops: usize,
    pub scratch_rows: usize,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub saved_work: Option<f64>,
}

// Replay the measured stream once. Each trial can cover at most its
// original budget of subsequent narrow publications. Compare the potential
// one-phase-per-hop saving to two additional phases (walk and admission)
// and the full scratch reservation, even when the narrow tail ends early.
// Without declared rates compare only the length of the opportunity.
fn walk_window(
    frontiers: impl Iterator<Item = usize>, rates: Option<(f64, f64)>, prefix: bool,
) -> Option<WalkWindow> {
    let mut policy = walk_policy::Policy::default();
    let mut trial = None;
    let mut best = None;
    let mut best_gain = f64::NEG_INFINITY;
    for (i, fresh) in frontiers.enumerate() {
        let round = i + 1;
        let budget = if prefix { policy.prefix(round, fresh) } else { policy.frontier(round, fresh) };
        if budget == 0 {
            trial = None;
            continue;
        }
        if let Some((after_round, limit, scratch_rows)) = trial {
            let possible_hops = round - after_round;
            if possible_hops >= walk_policy::MIN_HOPS {
                let saved_work = rates.map(|(phase, row)| {
                    (possible_hops - 2) as f64 * phase - scratch_rows as f64 * row
                });
                let gain = saved_work.unwrap_or(possible_hops as f64);
                if gain > best_gain {
                    best_gain = gain;
                    best = Some(WalkWindow { after_round, possible_hops, scratch_rows, saved_work });
                }
            }
            if possible_hops < limit { continue; }
        }
        trial = Some((round, budget, fresh * (1 + budget)));
    }
    best
}

fn walk_advice(env: &PlanningContext<'_, '_>, head: usize, prefix: bool) -> WalkAdvice {
    let name = symbol_name(&env.planned.context.relations[head].declaration.name);
    let source = &env.recorded.storage.seminaive.strata.source;
    let binding = source.declared_evidence.as_ref().and_then(|e| e.bindings.iter()
        .find(|b| b.view == EvidenceView::Full && symbol_name(&b.relation) == name));
    let relation = binding.map_or(name.as_str(), |b| b.source.as_str());
    let Some(history) = measured_history(env, relation) else {
        return WalkAdvice {
            probe: true, reason: "no matching measured frontier; probe live deltas",
            run_id: None, window: None,
        };
    };
    let rates = env.report.target_constants.partition.as_ref().and_then(|p| {
        Some((value(&p.phase)?, value(&p.frontier_row)?))
    });
    let window = walk_window(history.entries.iter().map(|e| {
        usize::try_from(e.delta_rows.value.unwrap()).unwrap_or(usize::MAX)
    }), rates, prefix);
    let (probe, reason) = match &window {
        None => (false, "no sustained narrow frontier"),
        Some(w) if w.saved_work.is_some_and(|work| work <= 0.0) =>
            (false, "potential phase savings do not cover walk and admission"),
        Some(w) if w.saved_work.is_none() => (true, "sustained narrow frontier; no declared phase price"),
        Some(_) => (true, "potential phase savings cover walk and admission"),
    };
    WalkAdvice { probe, reason, run_id: Some(history.run.run_id.clone()), window }
}

/// Use only complete, matching history, or exact paired estimates for a
/// recorded stock ratio. No evidence means no authority to switch ratios.
pub fn maintenance_prices<'a>(
    env: &'a PlanningContext<'_, '_>, name: &str, baseline: usize,
) -> Option<MaintenancePrices<'a>> {
    let stats = env.proposals.statistics();
    let source = &env.recorded.storage.seminaive.strata.source;
    let mapped = source
        .declared_evidence
        .as_ref()?
        .bindings
        .iter()
        .find(|b| b.view == EvidenceView::Full && symbol_name(&b.relation) == name);
    let relation = mapped.map_or(name, |b| b.source.as_str());
    let measured = measured_history(env, relation);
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

impl<'s> PartialPlan<'s> {
    fn maintenance(
        &mut self, env: &'s PlanningContext<'_, '_>, site: &impl Fn(DeviceChoice<'_>) -> Option<String>,
    ) -> Result<()> {
        let pins = env.request::<StockConstraints>();
        let source = &env.recorded.storage.seminaive.strata.source;
        let device = env.recorded.storage.device.as_ref().ok_or_else(|| error("missing device realization"))?;
        for (decl, stored) in source.declarations.iter().zip(&device.relations) {
            if decl.value.is_some() || source.views.iter().any(|v| {
                v.name == decl.name && v.predicates.is_empty() && v.repeats().is_empty()
            }) {
                continue;
            }
            let key = symbol_name(&decl.name);
            let baseline = stored.ratio.unwrap_or(device.ratio);
            let pin = pins.and_then(|p| p.ratios.get(&key)).copied();
            let prices = if pin.is_none() { maintenance_prices(env, &key, baseline) } else { None };
            let options = env.alternatives::<super::schedule::packages::SizeRatio, _>(
                &key, ratios(baseline),
            )?.pin(pin);
            let checked = |ratio: usize| {
                if ratio < 2 {
                    return Err(error("device maintenance ratio must be at least two"));
                }
                Ok(())
            };
            let basis = |prices: Option<MaintenancePrices<'_>>| match prices {
                Some(p) => p.basis,
                None if pin.is_some() => "pinned".into(),
                None => "recorded: no complete history or paired row/round estimates".into(),
            };
            let exposed = if pin.is_none() { site(DeviceChoice::Maintenance(&key)) } else { None };
            if let Some(name) = exposed {
                let family = options.named(name, |ratio| format!("ratio_{ratio}")).map_err(ExportError)?;
                // A history may be long. Replay touches only its chosen ratio;
                // exploration shares that quote across the other coordinates.
                let quotes = std::cell::RefCell::new(BTreeMap::new());
                self.open.push(family.then(move |ratio| {
                    checked(ratio)?;
                    let cost = prices.as_ref().and_then(|p| {
                        *quotes.borrow_mut().entry(ratio).or_insert_with(|| p.quote(ratio))
                    });
                    let basis = prices.as_ref().map_or_else(|| "whole-plan selection: unpriced".into(), |p| p.basis.clone());
                    Ok(Decision::Maintenance(key.clone(), MergePolicy { ratio, basis, cost }))
                }));
            } else {
                let best = options.try_select(|&ratio| {
                    checked(ratio)?;
                    Ok::<_, ExportError>(prices.as_ref().and_then(|p| p.quote(ratio)))
                })?;
                self.fixed.maintenance.insert(key, MergePolicy { ratio: best.value, basis: basis(prices), cost: best.cost });
            }
        }
        for name in pins.into_iter().flat_map(|p| p.ratios.keys()) {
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
    fn only_a_sustained_measured_tail_can_amortize_a_walk() {
        let rates = Some((100.0, 1.0));
        let narrow = walk_window([2; 12].into_iter(), rates, false).unwrap();
        assert!(walk_window([129; 12].into_iter(), None, true).is_none());
        assert!(walk_window([2; 100].into_iter(), None, true).unwrap().possible_hops <= 32);
        assert!(narrow.saved_work.unwrap() > 0.0);
        assert!(walk_window([4; 6].into_iter(), rates, false).is_none());
        assert!(walk_window([2, 2, 2, 2, 0, 2, 2, 2, 2].into_iter(), rates, false).is_none());
        assert!(walk_window([512; 12].into_iter(), rates, false).unwrap().saved_work.unwrap() < 0.0);
        assert!(walk_window([2; 12].into_iter(), None, false).unwrap().saved_work.is_none());
    }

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
