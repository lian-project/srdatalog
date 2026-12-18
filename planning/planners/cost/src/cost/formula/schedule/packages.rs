//! Independently linkable vocabularies for the existing planner and targets.
//! The spelling of a word is not the name of a serialized tuning field.
use super::super::{
    ExecutionModel, ExpansionPolicy, GpuRulePlan, HostRates, ParallelPlan, PhysicalPlan,
    PlanConstraints, Price, Recursion, native::SerialPlans,
};
use super::{Names, RuleProperty, Target};
use proc_macro2::TokenStream;
use std::{collections::BTreeMap, fmt};
pub use super::relations::JoinOrder;
use super::{
    CodegenPlan, Domain, Library, Origin, PlannerInput, Request, Requests, Result, Statement,
};
use syn::{
    Ident, LitBool, LitInt, Token,
    parse::{Nothing, ParseStream, Parser},
};

// This is the numeric request understood by the stock solver, not an
// enumeration of the domains that may occur in a schedule.
impl Request for PlanConstraints {
    type Output = CodegenPlan;

    fn bind(&mut self, input: &PlannerInput) {
        self.input_hash
            .get_or_insert_with(|| input.input_hash.clone());
    }

    fn requires_output(&self) -> bool {
        !self.variants.is_empty() || !self.ratios.is_empty() || self.sweep.is_some()
    }

    fn validate(&self, input: &PlannerInput) -> Result<()> {
        self.validate(input).map(|_| ())
    }

    fn check(&self, output: &CodegenPlan) -> Result<()> {
        output.check_constraints(self)
    }
}

macro_rules! coordinate {
    ($name:ident, $key:ty, $value:ty, |$request:ident, $k:pat_param, $v:ident| $body:expr) => {
        pub enum $name {}
        impl Domain for $name {
            type Key = $key;
            type Value = $value;
            const LOWER: Option<fn(&mut Requests, $key, $value) -> Result<()>> =
                Some(|requests, $k, $v| {
                    let $request = requests.require::<PlanConstraints>();
                    $body;
                    Ok(())
                });
        }
    };
}

coordinate!(Valuation, usize, String, |r, id, value| r
    .valuations
    .insert(id, value));
coordinate!(SizeRatio, String, usize, |r, key, value| r
    .ratios
    .insert(key, value));
coordinate!(Sweep, (), bool, |r, (), value| r.sweep = Some(value));
coordinate!(InputHash, (), String, |r, (), value| r.input_hash =
    Some(value));
coordinate!(ExecutionCosts, (), HostRates, |r, (), value| r.host_rates =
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

fn integer(names: Names<'_>, args: TokenStream) -> Result<usize> {
    match syn::parse2::<LitInt>(args.clone()) {
        Ok(n) => Ok(n.base10_parse()?),
        Err(_) => names.evaluate(args),
    }
}

fn boolean(names: Names<'_>, args: TokenStream) -> Result<bool> {
    match syn::parse2::<LitBool>(args.clone()) {
        Ok(b) => Ok(b.value),
        Err(_) => names.evaluate(args),
    }
}

// Native packages keep the same decision tables before and after emission.
trait Rows: Sized {
    type Row;
    const TARGET: Target;
    fn output(plan: &CodegenPlan) -> Option<&Self>;
    fn report(plan: &PhysicalPlan) -> Option<&Self>;
    fn row(&self, id: usize) -> Option<&Self::Row>;
}

impl Rows for SerialPlans {
    type Row = super::super::SerialPlan;
    const TARGET: Target = Target::Cpu;
    fn output(plan: &CodegenPlan) -> Option<&Self> { Some(&plan.serial) }
    fn report(plan: &PhysicalPlan) -> Option<&Self> { Some(&plan.serial) }
    fn row(&self, id: usize) -> Option<&Self::Row> { self.get(&id) }
}

impl Rows for ParallelPlan {
    type Row = super::super::Scan;
    const TARGET: Target = Target::CpuPar;
    fn output(plan: &CodegenPlan) -> Option<&Self> { plan.parallel.as_ref() }
    fn report(plan: &PhysicalPlan) -> Option<&Self> { plan.parallel.as_ref() }
    fn row(&self, id: usize) -> Option<&Self::Row> { self.variants.get(&id) }
}

type DeviceRules = BTreeMap<usize, GpuRulePlan>;
impl Rows for DeviceRules {
    type Row = GpuRulePlan;
    const TARGET: Target = Target::Gpu;
    fn output(plan: &CodegenPlan) -> Option<&Self> { Some(&plan.scheduling) }
    fn report(plan: &PhysicalPlan) -> Option<&Self> { Some(&plan.scheduling) }
    fn row(&self, id: usize) -> Option<&Self::Row> { self.get(&id) }
}

macro_rules! variant {
    ($name:ident, $plan:ty, $field:ident, $wire:literal, $ty:ty, $parse:path
        $(, |$origin:ident, $value:ident| $check:block)?) => {
        pub enum $name {}
        impl RuleProperty for $name {
            type Value = $ty;
            type Plan = $plan;
            const NAME: &'static str = stringify!($field);
            const FIELD: &'static str = $wire;
            fn parse(names: Names<'_>, args: TokenStream) -> Result<$ty> {
                $parse(names, args)
            }
            fn validate(target: Target, _origin: &Origin, _value: &$ty) -> Result<()> {
                if target != <$plan>::TARGET {
                    return Err(super::error(format!("{} does not apply to this target", Self::NAME)));
                }
                $(let ($origin, $value) = (_origin, _value); $check)?
                Ok(())
            }
            fn output(plan: &CodegenPlan) -> Option<&Self::Plan> { <$plan>::output(plan) }
            fn selected(plan: &Self::Plan, variant: usize) -> Option<$ty> {
                plan.row(variant).map(|r| r.$field)
            }
            fn reported(plan: &PhysicalPlan, variant: usize) -> Result<Option<$ty>> {
                Ok(<$plan>::report(plan).and_then(|p| Self::selected(p, variant)))
            }
        }
    };
}

variant!(QueryExecution, SerialPlans, execution_model, "delivery", ExecutionModel, Names::evaluate);
variant!(GrainSize, ParallelPlan, grain_size, "grain", usize, integer);
variant!(ChunksPerWorker, ParallelPlan, chunks_per_worker, "chunks", usize, integer);
variant!(SequentialThreshold, ParallelPlan, sequential_threshold, "inline_below", usize, integer);
variant!(ExpansionPool, DeviceRules, expansion_pool, "pool", ExpansionPolicy, Names::evaluate,
    |_origin, value| {
        if matches!(value, ExpansionPolicy::ResumePasses(0 | 1)) {
            return Err(super::error("resume_passes needs at least two passes"));
        }
    });
variant!(SplitLevels, DeviceRules, split_levels, "split", bool, boolean);
variant!(FactorRoot, DeviceRules, factor_root, "factor", bool, boolean);
variant!(DistributeRoots, DeviceRules, distribute_roots, "spread", bool, boolean);
variant!(ReservePreviousOutput, DeviceRules, reserve_previous_output, "reserve_previous", bool, boolean,
    |origin, value| {
        if *value && matches!(origin, Origin::Rule { seed: true, .. }) {
            return Err(super::error("seed has no previous publication"));
        }
    });

pub fn core() -> Result<Library> {
    let mut lib = Library::default();
    lib.define("original", super::projection)?;
    lib.define("rule", |_, args| {
        if let Ok(ordinal) = syn::parse2::<LitInt>(args.clone()) {
            let n = ordinal.base10_parse::<usize>()?;
            Ok(Statement::focus(
                move |o| matches!(o, Origin::Rule { source_rule, .. } if *source_rule == n),
            ))
        } else {
            let label = syn::parse2::<Ident>(args)?.to_string();
            Ok(Statement::focus(
                move |o| matches!(o, Origin::Rule { source_label: Some(s), .. } if *s == label),
            ))
        }
    })?;
    lib.define("delta", |_, args| super::relations::delta(args))?;
    lib.property(
        "join_order",
        Some(|_, args| super::relations::join_order(args)),
        Statement::project::<JoinOrder>(|_, hole| crate::cost::orders::first_reads(hole)),
    )?;
    lib.property(
        "valuation",
        None,
        Statement::project::<Valuation>(|_, hole| Ok(hole.vo_hash.clone())),
    )?;
    for (name, seed) in [("seed", true), ("recursive", false)] {
        lib.define(name, move |_, args| {
            syn::parse2::<Nothing>(args)?;
            Ok(Statement::focus(
                move |o| matches!(o, Origin::Rule { seed: s, .. } if *s == seed),
            ))
        })?;
    }
    Ok(lib)
}

pub fn serial() -> Result<Library> {
    let mut lib = Library::default();
    let original = Statement::project_with::<QueryExecution, _>(
        crate::cost::advice::recorded,
        |_, program, hole| ExecutionModel::recorded(program, hole.id),
    );
    for model in [ExecutionModel::Pull, ExecutionModel::Push] {
        lib.constant(model.name(), model)?;
    }
    lib.constructor("price", |_, args| {
        Ok((|p: ParseStream| {
            let startup = p.parse::<LitInt>()?.base10_parse()?;
            p.parse::<Token![,]>()?;
            let per_work = p.parse::<LitInt>()?.base10_parse()?;
            Ok(Price { startup, per_work })
        }).parse2(args)?)
    })?;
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
    lib.define("size_ratio", |_, args| {
        let (name, _, n) = (|p: ParseStream| {
            Ok((
                p.parse::<Ident>()?,
                p.parse::<Token![,]>()?,
                p.parse::<LitInt>()?,
            ))
        })
        .parse2(args)?;
        Ok(Statement::global::<SizeRatio>(
            name.to_string(),
            n.base10_parse()?,
        ))
    })?;
    lib.constant("sweep", Recursion::Sweep)?;
    lib.constant("rounds", Recursion::Rounds)?;
    lib.define("recursion", |names, args| {
        let sweep = match names.evaluate::<Recursion>(args)? {
            Recursion::Sweep => true,
            Recursion::Rounds => false,
            Recursion::Adaptive | Recursion::CycleMembers => {
                return Err(super::error(
                    "per-variant recursion cannot constrain a whole program",
                ));
            }
        };
        Ok(Statement::global::<Sweep>((), sweep))
    })?;
    lib.constant("shared", ExpansionPolicy::Shared)?;
    lib.constant("private", ExpansionPolicy::Private)?;
    lib.constructor("resume_passes", |_, args| {
        Ok(ExpansionPolicy::ResumePasses(syn::parse2::<LitInt>(args)?.base10_parse()?))
    })?;
    lib.rule_property::<ExpansionPool>(None)?;
    lib.rule_property::<SplitLevels>(None)?;
    lib.rule_property::<FactorRoot>(None)?;
    lib.rule_property::<DistributeRoots>(None)?;
    lib.rule_property::<ReservePreviousOutput>(None)?;
    Ok(lib)
}
