//! Whole-program, offline choice between the incumbent and the checked
//! shared-filter translation. This is measurement, not cardinality estimation.
//! Compare complete evaluation wall intervals: construction, all rounds,
//! helper/index maintenance and publication are included exactly once. Neither
//! sums of overlapping kernel times nor per-round averages price the change.
use cq_cost_model::record::{Configuration, Result, check_hash};
use cq_datalog_configuration::passes::{shared_filter_hash, stratify};
use cq_lang_datalog_round::incremental::strata::source;
use proc_macro2::TokenStream;
use quote::quote;
use serde::{Deserialize, Serialize};
use std::collections::BTreeSet;

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Scope {
    pub source_hash: String,
    pub shared_hash: String,
    /// Same compiler, backend, target machine and pipeline except this choice.
    pub configuration: Configuration,
}

#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Run {
    /// None means unmeasured or incomplete, not zero. Include all rounds,
    /// even when the translated SCC takes more steps to converge.
    pub evaluation_ns: Option<u64>,
    pub rounds: Option<u64>,
    /// Digest of the canonical decoded answer sets, not row counts.
    pub output_hash: Option<String>,
}

#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Pair {
    pub dataset_hash: String,
    pub incumbent: Run,
    pub shared: Run,
}

#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Profile {
    pub scope: Scope,
    pub pairs: Vec<Pair>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum Decision {
    NoAlternative,
    Unknown,
    ScopeMismatch,
    OutputMismatch,
    NotDominant,
    Shared,
}

/// `training` is the predeclared training split, independent of the timing
/// file. A repeated measurement is not a second input. Do not silently select
/// a subset of wins, or accept held-out observations as training evidence.
fn decide(scope: &Scope, training: &BTreeSet<String>, profile: Option<&Profile>) -> Decision {
    if scope.source_hash == scope.shared_hash {
        return Decision::NoAlternative;
    }
    let Some(profile) = profile else {
        return Decision::Unknown;
    };
    if profile.scope != *scope
        || check_hash(&scope.configuration.compiler_hash).is_err()
        || scope.configuration.invocation.trim().is_empty()
        || profile
            .pairs
            .iter()
            .any(|pair| !training.contains(&pair.dataset_hash))
    {
        return Decision::ScopeMismatch;
    }
    let measured: BTreeSet<_> = profile.pairs.iter().map(|p| &p.dataset_hash).collect();
    if training.len() < 2
        || measured.len() != training.len()
        || training.iter().any(|hash| check_hash(hash).is_err())
    {
        return Decision::Unknown;
    }
    let mut dominant = true;
    for pair in &profile.pairs {
        let (a, b) = (&pair.incumbent, &pair.shared);
        let (Some(before), Some(after), Some(left), Some(right)) = (
            a.evaluation_ns,
            b.evaluation_ns,
            &a.output_hash,
            &b.output_hash,
        ) else {
            return Decision::Unknown;
        };
        if before == 0
            || after == 0
            || a.rounds.unwrap_or(0) == 0
            || b.rounds.unwrap_or(0) == 0
            || check_hash(left).is_err()
            || check_hash(right).is_err()
        {
            return Decision::Unknown;
        }
        if left != right {
            return Decision::OutputMismatch;
        }
        dominant &= after < before;
    }
    if dominant {
        Decision::Shared
    } else {
        Decision::NotDominant
    }
}

/// Advice carries no trusted decision bit: the compiler checks the source,
/// the resulting program and their correspondence again at consumption.
pub struct Advice {
    pub scope: Scope,
    pub decision: Decision,
    /// Production `stratify(...)` arguments. Empty is the incumbent.
    pub arguments: TokenStream,
}

pub fn advise(
    program: &source::Program,
    configuration: Configuration,
    training: &BTreeSet<String>,
    profile: Option<&Profile>,
) -> Result<Advice> {
    let alternative = stratify(program, quote!(shared_filters(force)))?;
    let scope = Scope {
        source_hash: shared_filter_hash(program),
        shared_hash: shared_filter_hash(&alternative.source),
        configuration,
    };
    let decision = decide(&scope, training, profile);
    let arguments = if decision == Decision::Shared {
        let (before, after) = (&scope.source_hash, &scope.shared_hash);
        quote!(shared_filters(#before, #after))
    } else {
        TokenStream::new()
    };
    Ok(Advice {
        scope,
        decision,
        arguments,
    })
}
