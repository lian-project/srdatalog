//! Independently linkable vocabularies for the existing planner and targets.
//! The spelling of a word is not the name of a serialized tuning field.
use super::super::{ExecutionModel, ExpansionPolicy, HostRates, PlanConstraints, Price, Recursion};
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

macro_rules! variant {
    ($name:ident, $value:ty, $field:ident) => {
        coordinate!($name, usize, $value, |r, id, value| {
            r.variants.entry(id).or_default().$field = Some(value)
        });
    };
}
variant!(QueryExecution, ExecutionModel, execution_model);
variant!(GrainSize, usize, grain_size);
variant!(ChunksPerWorker, usize, chunks_per_worker);
variant!(SequentialThreshold, usize, sequential_threshold);
variant!(ExpansionPool, ExpansionPolicy, expansion_pool);
variant!(SplitLevels, bool, split_levels);
variant!(FactorRoot, bool, factor_root);
variant!(DistributeRoots, bool, distribute_roots);
variant!(ReservePreviousOutput, bool, reserve_previous_output);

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
    lib.constant("pull", ExecutionModel::Pull)?;
    lib.constant("push", ExecutionModel::Push)?;
    lib.define("execution_costs", |names, args| {
        let rates = (|p: ParseStream| {
            let rate = || -> syn::Result<_> {
                let model = *names.resolve::<ExecutionModel>(p)?;
                let values;
                syn::parenthesized!(values in p);
                let startup = values.parse::<LitInt>()?.base10_parse()?;
                values.parse::<Token![,]>()?;
                let per_work = values.parse::<LitInt>()?.base10_parse()?;
                if !values.is_empty() {
                    return Err(values.error("expected startup and per-work costs"));
                }
                Ok((model, Price { startup, per_work }))
            };
            let a = rate()?;
            p.parse::<Token![,]>()?;
            let b = rate()?;
            match (a, b) {
                ((ExecutionModel::Pull, pull), (ExecutionModel::Push, push))
                | ((ExecutionModel::Push, push), (ExecutionModel::Pull, pull)) => {
                    Ok(HostRates { pull, push })
                }
                _ => Err(p.error("expected costs for both execution models")),
            }
        })
        .parse2(args)?;
        Ok(Statement::global::<ExecutionCosts>((), rates))
    })?;
    lib.property(
        "execution_model",
        Some(|names, args| {
            Ok(Statement::constrain::<QueryExecution>(
                *names.value::<ExecutionModel>(args)?,
            ))
        }),
        original,
    )?;
    Ok(lib)
}

pub fn parallel() -> Result<Library> {
    let mut lib = Library::default();
    lib.define("grain_size", |_, args| {
        Ok(Statement::constrain::<GrainSize>(
            syn::parse2::<LitInt>(args)?.base10_parse()?,
        ))
    })?;
    lib.define("sequential_threshold", |_, args| {
        Ok(Statement::constrain::<SequentialThreshold>(
            syn::parse2::<LitInt>(args)?.base10_parse()?,
        ))
    })?;
    lib.define("chunks_per_worker", |_, args| {
        Ok(Statement::constrain::<ChunksPerWorker>(
            syn::parse2::<LitInt>(args)?.base10_parse()?,
        ))
    })?;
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
        let sweep = match names.value::<Recursion>(args)? {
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
    lib.define("expansion_pool", |names, args| {
        Ok(Statement::constrain::<ExpansionPool>(
            *names.value::<ExpansionPolicy>(args)?,
        ))
    })?;
    lib.define("resume_passes", |_, args| {
        Ok(Statement::constrain::<ExpansionPool>(
            ExpansionPolicy::ResumePasses(syn::parse2::<LitInt>(args)?.base10_parse()?),
        ))
    })?;
    lib.define("split_levels", |_, args| {
        Ok(Statement::constrain::<SplitLevels>(
            syn::parse2::<LitBool>(args)?.value,
        ))
    })?;
    lib.define("factor_root", |_, args| {
        Ok(Statement::constrain::<FactorRoot>(
            syn::parse2::<LitBool>(args)?.value,
        ))
    })?;
    lib.define("distribute_roots", |_, args| {
        Ok(Statement::constrain::<DistributeRoots>(
            syn::parse2::<LitBool>(args)?.value,
        ))
    })?;
    lib.define("reserve_previous_output", |_, args| {
        Ok(Statement::constrain::<ReservePreviousOutput>(
            syn::parse2::<LitBool>(args)?.value,
        ))
    })?;
    Ok(lib)
}
