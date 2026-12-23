use super::{CodegenPlan, Domain, Library, Origin, Requests, Result, Statement};
use super::super::{RuleProperty, Target, error};
use super::super::super::{
    ExecutionModel, ExpansionPolicy, GpuRulePlan, HostRates, ParallelPlan, PhysicalPlan,
    Price, Recursion, Scan, SerialPlan, native::{SerialPlans, StockConstraints, StockReport},
};
use std::{collections::BTreeMap, fmt};
use syn::Ident;

coordinate!(StockConstraints, SizeRatio, String, usize, |r, key, value| r
    .ratios
    .insert(key, value));
coordinate!(StockConstraints, Sweep, (), bool, |r, (), value| r.sweep = Some(value));
coordinate!(StockConstraints, ExecutionCosts, (), HostRates, |r, (), value| r.host_rates =
    Some(value));

impl ExecutionModel {
    fn name(self) -> &'static str {
        match self { Self::Pull => "pull", Self::Push => "push" }
    }
}

impl fmt::Display for ExecutionModel {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.name())
    }
}

impl fmt::Display for Price {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "price({}, {})", self.startup, self.per_work)
    }
}

impl fmt::Display for HostRates {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{} => {}, {} => {}", ExecutionModel::Pull, self.pull, ExecutionModel::Push, self.push)
    }
}

impl fmt::Display for ExpansionPolicy {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Private => f.write_str("private"),
            Self::Shared => f.write_str("shared"),
            Self::ResumePasses(n) => write!(f, "resume_passes({n})"),
        }
    }
}

// Native packages keep the same decision tables before and after emission.
trait Rows: Sized {
    type Row;
    const TARGET: Target;
    fn rows(report: &StockReport) -> Option<&Self>;
    fn row(&self, id: usize) -> Option<&Self::Row>;
}

impl Rows for SerialPlans {
    type Row = SerialPlan;
    const TARGET: Target = Target::Cpu;
    fn rows(report: &StockReport) -> Option<&Self> { Some(&report.serial) }
    fn row(&self, id: usize) -> Option<&Self::Row> { self.get(&id) }
}

impl Rows for ParallelPlan {
    type Row = Scan;
    const TARGET: Target = Target::CpuPar;
    fn rows(report: &StockReport) -> Option<&Self> { report.parallel.as_ref() }
    fn row(&self, id: usize) -> Option<&Self::Row> { self.variants.get(&id) }
}

type DeviceRules = BTreeMap<usize, GpuRulePlan>;
impl Rows for DeviceRules {
    type Row = GpuRulePlan;
    const TARGET: Target = Target::Gpu;
    fn rows(report: &StockReport) -> Option<&Self> { Some(&report.scheduling) }
    fn row(&self, id: usize) -> Option<&Self::Row> { self.get(&id) }
}

macro_rules! variant {
    ($name:ident, $plan:ty, $field:ident, $wire:literal, $ty:ty $(as $property:literal)?
        $(, |$origin:ident, $value:ident| $check:block)?) => {
        pub enum $name {}
        impl RuleProperty for $name {
            type Value = $ty;
            type Plan = $plan;
            const NAME: &'static str = variant!(@name $field $($property)?);
            const FIELD: &'static str = $wire;
            fn validate(target: Target, _origin: &Origin, _value: &$ty) -> Result<()> {
                if target != <$plan>::TARGET {
                    return Err(error(format!("{} does not apply to this target", Self::NAME)));
                }
                $(let ($origin, $value) = (_origin, _value); $check)?
                Ok(())
            }
            fn output(plan: &CodegenPlan) -> Option<&Self::Plan> { <$plan>::rows(plan.details.get()?) }
            fn selected(plan: &Self::Plan, variant: usize) -> Option<$ty> {
                plan.row(variant).map(|r| r.$field)
            }
            fn reported(plan: &PhysicalPlan, variant: usize) -> Result<Option<$ty>> {
                Ok(plan.details.get().and_then(<$plan>::rows).and_then(|p| Self::selected(p, variant)))
            }
        }
    };
    (@name $field:ident) => { stringify!($field) };
    (@name $field:ident $property:literal) => { $property };
}

variant!(QueryExecution, SerialPlans, execution_model, "delivery", ExecutionModel);
variant!(GrainSize, ParallelPlan, grain_size, "grain", usize);
variant!(ChunksPerWorker, ParallelPlan, chunks_per_worker, "chunks", usize);
variant!(SequentialThreshold, ParallelPlan, sequential_threshold, "inline_below", usize);
variant!(ExpansionPool, DeviceRules, expansion_pool, "pool", ExpansionPolicy as "expansion_strategy",
    |_origin, value| {
        if matches!(value, ExpansionPolicy::ResumePasses(0 | 1)) {
            return Err(error("resume_passes needs at least two passes"));
        }
    });
variant!(SplitLevels, DeviceRules, split_levels, "split", bool);
variant!(FactorRoot, DeviceRules, factor_root, "factor", bool);
variant!(DistributeRoots, DeviceRules, distribute_roots, "spread", bool);
variant!(ReservePreviousOutput, DeviceRules, reserve_previous_output, "reserve_previous", bool,
    |origin, value| {
        if *value && matches!(origin, Origin::Rule { seed: true, .. }) {
            return Err(error("seed has no previous publication"));
        }
    });

pub fn serial() -> Result<Library> {
    let mut lib = Library::default();
    let original = Statement::project_with::<QueryExecution, _>(
        crate::cost::advice::recorded,
        |_, program, hole| ExecutionModel::recorded(program, hole.id),
    );
    for model in [ExecutionModel::Pull, ExecutionModel::Push] {
        lib.constant(model.name(), model)?;
    }
    lib.constructor("price", |(startup, per_work): (u64, u64)| Ok(Price { startup, per_work }))?;
    lib.define("execution_costs", |names, args| {
        let [pull, push] = names.table(args, [ExecutionModel::Pull, ExecutionModel::Push])?;
        Ok(Statement::global::<ExecutionCosts>((), HostRates { pull, push }))
    })?;
    lib.rule_property::<QueryExecution>(Some(original))?;
    Ok(lib)
}

pub fn parallel() -> Result<Library> {
    let mut lib = Library::default();
    lib.rule_property::<GrainSize>(None)?;
    lib.rule_property::<SequentialThreshold>(None)?;
    lib.rule_property::<ChunksPerWorker>(None)?;
    Ok(lib)
}

pub fn device() -> Result<Library> {
    let mut lib = Library::default();
    lib.indexed_property("size_ratio", |name: Ident, ratio: usize| {
        Ok(Statement::global::<SizeRatio>(name.to_string(), ratio))
    })?;
    lib.constant("sweep", Recursion::BitvectorClosure)?;
    lib.constant("rounds", Recursion::Rounds)?;
    lib.property("recursion", None, |mode: Recursion| {
        let sweep = match mode {
            Recursion::BitvectorClosure => true,
            Recursion::Rounds => false,
            Recursion::Adaptive | Recursion::CycleMembers => {
                return Err(error(
                    "per-variant recursion cannot constrain a whole program",
                ));
            }
        };
        Ok(Statement::global::<Sweep>((), sweep))
    })?;
    lib.constant("shared", ExpansionPolicy::Shared)?;
    lib.constant("private", ExpansionPolicy::Private)?;
    lib.constructor("resume_passes", |(n,): (u32,)| Ok(ExpansionPolicy::ResumePasses(n)))?;
    lib.rule_property::<ExpansionPool>(None)?;
    lib.rule_property::<SplitLevels>(None)?;
    lib.rule_property::<FactorRoot>(None)?;
    lib.rule_property::<DistributeRoots>(None)?;
    lib.rule_property::<ReservePreviousOutput>(None)?;
    Ok(lib)
}
