//! GPU composition. The generic path algebra knows neither this refinement
//! nor the producer's cut model. A cut suggestion is not a frontier proof.
use super::{PlanningContext, Origin, ExpansionPolicy, Result, error, round};
use std::collections::BTreeMap;
use cq_cost_model::{Basis, HoleAdvice, variables::Decided};
use cq_evidence::{Admission, Claim, RationalFact};
use cq_stage::route::Choice;
use cq_syntax::{declared_evidence::EvidenceView, symbol_name};
use serde::Serialize;

/// Requested execution of a steady variant. Adaptive probes with ordinary
/// rounds. CycleMembers requires a separate diagonal-use proof at replay.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum Recursion { Rounds, Adaptive, Sweep, CycleMembers }

/// What the emitter is asked to do, distinct from the abstract optimum.
#[derive(Serialize)]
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

#[derive(Serialize)]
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

pub struct GpuPlan {
    pub scheduling: BTreeMap<usize, GpuRulePlan>,
    pub order: Vec<usize>,
    pub maintenance: BTreeMap<String, MergePolicy>,
    // Preserve the established printer order, including cycle replacements.
    pub adaptive: Vec<usize>,
    pub sweep: bool,
}

// Compare a single root part to work/G plus the largest indivisible unit.
// Neither a per-row estimate nor an unknown number of rounds is a run total.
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

pub(super) fn select(env: &PlanningContext<'_, '_>) -> Result<GpuPlan> {
    let maintenance = select_maintenance(env)?;
    let mut scheduling = BTreeMap::new();
    let mut order = Vec::new();
    // The same logical proof is checked again against the replayed layouts.
    // A schedule refers to stable Incremental variants, never hole numbers.
    let mut recursion = vec![Recursion::Rounds; env.planned.storage.incremental.variants.len()];
    if env.tuning.sweep != Some(false) {
        for i in 0..env.planned.context.strata.len() {
            let Some(shape) = round::propagation::recognize(env.planned, i) else { continue };
            if shape.guards.iter().filter(|g| g.positive).count() > 1 { continue; }
            if env.tuning.sweep == Some(true) {
                recursion[shape.variant] = Recursion::Sweep;
            } else if shape.guarded_input(env.planned) {
                recursion[shape.variant] = Recursion::Adaptive;
            }
        }
    }
    let mut adaptive = Vec::new();
    for h in &env.report.holes {
        let Origin::Rule { variant, seed, .. } = h.origin else {
            continue;
        };
        let old = &env.recorded.storage.incremental.variants[variant];
        let v = env
            .planned
            .storage
            .incremental
            .variants
            .get(variant)
            .filter(|v| v.rule == old.rule && v.delta == old.delta)
            .ok_or_else(|| error("variant identity changed during adoption"))?;
        let d = env.proposals.realization(h);
        let pin = env.tuning.variants.get(&variant).copied().unwrap_or_default();
        let eligible = round::incremental::factored_root(v).is_some();
        let factor = pin.factor_root.unwrap_or_else(|| eligible && d.map_or(old.factor, |d| d.factor.is_some()));
        if factor && !eligible {
            return Err(error(format!("variant {variant}: ineligible factor root")));
        }
        // A factored cascade is not a witness for an unfactored plan, or vice versa.
        let d = d.filter(|d| d.factor.is_some() == factor);
        let cuts = d
            .and_then(|d| d.cuts.as_ref())
            .map_or(&[][..], |cuts| cuts.at.as_slice());
        let levels = d
            .and_then(|d| d.order.cascade.as_ref())
            .map_or(0, |c| c.levels.len());
        // Grid splitting addresses edge expansions only; interior boundaries
        // request a shared pool. Neither request manufactures frontier records.
        let split = pin.split_levels.unwrap_or_else(|| cuts.iter().any(|&k| k == 1 || k + 1 == levels));
        let pool = pin.expansion_pool.unwrap_or_else(|| {
            if cuts.iter().any(|&k| k > 1 && k + 1 < levels) { ExpansionPolicy::Shared } else { ExpansionPolicy::Private }
        });
        let evaluation = if d.and_then(|x| x.cuts.as_ref()).is_none()
            && !h.origin.changing() && env.report.target_constants.partition.is_some() {
            env.proposals.evaluation_work(h)?
        } else { None };
        let price = prices(env, h, d, evaluation);
        let declared_cost = price.map(|p| p.0);
        let spread_cost = price.map(|p| p.1);
        let frontier = matches!(pool, ExpansionPolicy::Frontier(_));
        let spread = pin.distribute_roots.unwrap_or_else(|| frontier || Choice::new(true, spread_cost)
            .or(Choice::new(false, declared_cost)).plan);
        if frontier && !spread {
            return Err(error(format!("variant {variant}: frontier requires spread roots")));
        }
        // A seed is invoked only once, so there is no previous publication.
        let reserve_previous = pin.reserve_previous_output.unwrap_or(!seed);
        let strategy = if factor || split || frontier { Recursion::Rounds } else { recursion[variant] };
        if strategy == Recursion::Adaptive {
            adaptive.push(variant);
        }
        order.push(variant);
        scheduling.insert(
            variant,
            GpuRulePlan {
                recursion: (!seed).then_some(strategy),
                factor_root: factor,
                split_levels: split,
                expansion_pool: pool,
                distribute_roots: spread,
                reserve_previous_output: reserve_previous,
                suggested_cuts: cuts.to_vec(),
                declared_cost,
                spread_cost,
            },
        );
    }
    // Cycle membership replaces *both* writers. Respect scheduling of either
    // one, including a seed pin, irrespective of the order of recorded holes.
    if env.tuning.sweep.is_none() {
        for (i, s) in env.planned.context.strata.iter().enumerate() {
            let Some(cycle) = round::cycle::recognize(env.planned, i) else { continue };
            let replaces = [s.seeds[0].variant, cycle.variant];
            if replaces.iter().all(|v| scheduling.get(v).is_some_and(|r| {
                !r.factor_root && !r.split_levels && !matches!(r.expansion_pool, ExpansionPolicy::Frontier(_))
            })) {
                scheduling.get_mut(&cycle.variant).unwrap().recursion = Some(Recursion::CycleMembers);
                adaptive.push(cycle.variant);
            }
        }
    }
    Ok(GpuPlan { scheduling, order, maintenance, adaptive, sweep: env.tuning.sweep == Some(true) })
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
fn uniform(ratio: usize, rows: u64, rounds: u64) -> (f64, f64) {
    let r = ratio as u64;
    let batch = rows as f64 / rounds as f64;
    if rounds <= r {
        let n = rounds as f64;
        return ((n - 1.0) * batch, (n * (n + 1.0) / 2.0 - 1.0) * batch);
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
    (probes * batch, merges * batch)
}

fn maintenance(env: &PlanningContext<'_, '_>, name: &str, baseline: usize) -> Option<MergePolicy> {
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
    let h = value(&target.build_per_row_h)?;
    let m = value(&target.merge_per_row_m)?;
    let rank = |basis: String, cost: &dyn Fn(usize) -> (f64, f64)| {
        let price = |r| {
            let (reads, merges) = cost(r);
            let work = h * reads + m * merges;
            Choice::new(r, work.is_finite().then_some(work))
        };
        let best = [2, 4, 8]
            .into_iter()
            .filter(|&r| r != baseline)
            .fold(price(baseline), |best, r| best.or(price(r)));
        MergePolicy {
            ratio: best.plan,
            basis,
            cost: best.cost,
        }
    };
    if let Some(history) = measured {
        return Some(rank(history.run.run_id.clone(), &|r| {
            traffic(
                r,
                history.entries.iter().map(|e| e.delta_rows.value.unwrap()),
            )
        }));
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
    // A custom unbounded ratio can require a linear number of single-run
    // states. Only extrapolate over the stock family; an observed history
    // above can price arbitrary ratios in time linear in its actual size.
    if ![2, 4, 8].contains(&baseline) {
        return None;
    }
    Some(rank(
        format!(
            "uniform:{}:{}",
            recursive.final_rows.id, recursive.rounds.id
        ),
        &|r| uniform(r, rows, rounds.min(rows)),
    ))
}

fn select_maintenance(env: &PlanningContext<'_, '_>) -> Result<BTreeMap<String, MergePolicy>> {
    let source = &env.recorded.storage.incremental.strata.source;
    let device = env.recorded.storage.device.as_ref().ok_or_else(|| error("missing device realization"))?;
    let mut choices = BTreeMap::new();
    for (decl, stored) in source.declarations.iter().zip(&device.relations) {
        if source
            .views
            .iter()
            .any(|v| v.name == decl.name && v.predicates.is_empty() && v.repeats().is_empty())
        {
            continue;
        }
        let name = &decl.name;
        let baseline = stored.ratio.unwrap_or(device.ratio);
        if decl.value.is_none() {
            let key = symbol_name(name);
            let choice = match env.tuning.ratios.get(&key) {
                Some(&ratio) if ratio < 2 => return Err(error("device maintenance ratio must be at least two")),
                Some(&ratio) => MergePolicy { ratio, basis: "pinned".into(), cost: None },
                None => maintenance(env, &key, baseline).unwrap_or_else(|| MergePolicy {
                    ratio: baseline,
                    basis: "recorded: no complete history or paired row/round estimates".into(),
                    cost: None,
                }),
            };
            choices.insert(key, choice);
        }
    }
    for name in env.tuning.ratios.keys() {
        if !choices.contains_key(name) {
            return Err(error(format!("no independent maintenance owner for {name}")));
        }
    }
    Ok(choices)
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn predicted_traffic_matches_online_geometric_merges() {
        for ratio in [2, 3, 4, 8, usize::MAX] {
            for rounds in 1..=130 {
                assert_eq!(
                    uniform(ratio, rounds * 7, rounds),
                    traffic(ratio, (0..rounds).map(|_| 7))
                );
            }
        }
    }
}
