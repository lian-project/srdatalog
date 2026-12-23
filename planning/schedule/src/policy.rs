//! Finite decisions and their interpreters. No compiler types, cost units,
//! registry or serialization format are required by this module.
use crate::symbolic::{Bindings, Error, Expression, Space};
use std::{borrow::Borrow, collections::BTreeSet, convert::Infallible, fmt, iter};

/// A finite, nonempty family. Its head is the incumbent. Unlike a named
/// parameter these values have no textual identity or receipt of their own.
/// Rank locally only when the objective separates; otherwise bind through
/// the dependent continuations first and quote the complete alternative.
#[must_use]
pub struct Alternatives<T, I = iter::Empty<T>> {
    first: T,
    rest: I,
}

pub struct Ranked<T, C> {
    pub value: T,
    pub cost: Option<C>,
    pub incumbent_cost: Option<C>,
}

impl<T> Alternatives<T> {
    pub fn new(first: T) -> Self {
        Self {
            first,
            rest: iter::empty(),
        }
    }
}

impl<T, I: Iterator<Item = T>> IntoIterator for Alternatives<T, I> {
    type Item = T;
    type IntoIter = iter::Chain<iter::Once<T>, I>;
    fn into_iter(self) -> Self::IntoIter {
        iter::once(self.first).chain(self.rest)
    }
}

impl<T, I: Iterator<Item = T>> Alternatives<T, I> {
    pub fn extend<J: IntoIterator<Item = T>>(
        self,
        more: J,
    ) -> Alternatives<T, impl Iterator<Item = T>> {
        Alternatives {
            first: self.first,
            rest: self.rest.chain(more),
        }
    }

    /// The provider is responsible for checking that a hand-written
    /// implementation is legal. It need not be in the automatic shortlist.
    pub fn pin(self, value: Option<T>) -> Alternatives<T, impl Iterator<Item = T>> {
        let (first, rest) = match value {
            Some(pin) => (pin, None),
            None => (self.first, Some(self.rest)),
        };
        Alternatives {
            first,
            rest: rest.into_iter().flatten(),
        }
    }

    pub fn map<U>(self, mut f: impl FnMut(T) -> U) -> Alternatives<U, impl Iterator<Item = U>> {
        Alternatives {
            first: f(self.first),
            rest: self.rest.map(f),
        }
    }

    /// Depth-first substitution. The continuation is evaluated once per
    /// visited value; even the first inner tail precedes the next outer value.
    pub fn bind<U, J: Iterator<Item = U>>(
        self,
        mut f: impl FnMut(T) -> Alternatives<U, J>,
    ) -> Alternatives<U, impl Iterator<Item = U>> {
        let head = f(self.first);
        Alternatives {
            first: head.first,
            rest: head.rest.chain(self.rest.flat_map(f)),
        }
    }

    /// Exhaustive local selection with first-use charges (`Pruning.winner`).
    /// Observe each prefix, but skip its suffixes if an earlier prefix with
    /// equal properties costs strictly less in every shared-build context.
    /// As with `select`, ties keep the earlier witness and an unpriced
    /// incumbent cannot be displaced.
    ///
    /// Apply pins and feasibility checks first. The suffix generator sees
    /// only the observed properties; it and the fee function must be pure.
    /// Not for fallible suffixes, named domains, replay or traversal budgets.
    pub fn select_with_shared_work<P: Eq, K: Ord, U, J, E>(
        self,
        mut observe: impl FnMut(&T) -> Result<(P, Work<K>), E>,
        expand: impl Fn(&P) -> Alternatives<(U, Work<K>), J>,
        price: impl Fn(&K) -> Option<u64>,
    ) -> Result<Ranked<(T, U), u64>, E>
    where
        J: Iterator<Item = (U, Work<K>)>,
    {
        let mut seen = Vec::<(P, Work<K>)>::new();
        let mut winner = None;
        let mut incumbent_cost = None;
        let mut best = None;
        for prefix in self {
            let (properties, work) = observe(&prefix)?;
            if seen.iter().any(|(prior, cost)| {
                *prior == properties && cost.strictly_dominates(&work, &price) == Some(true)
            }) {
                continue;
            }

            // One left fold across all completions. Ranking each suffix
            // family separately can hide a cheap plan behind an unknown.
            let mut chosen = None;
            for (suffix, extra) in expand(&properties) {
                let cost = work.quote_with(&extra, &price);
                if winner.is_none() && chosen.is_none() {
                    incumbent_cost = cost;
                } else if !matches!((cost, best), (Some(new), Some(old)) if new < old) {
                    continue;
                }
                chosen = Some(suffix);
                best = cost;
            }
            if let Some(suffix) = chosen {
                winner = Some((prefix, suffix));
            }
            seen.push((properties, work));
        }
        Ok(Ranked {
            value: winner.expect("nonempty prefix and suffix families"),
            cost: best,
            incumbent_cost,
        })
    }

    /// Present this local family to the enclosing search, without pricing
    /// it first. Equal offers have one stable label; different values must
    /// have different labels. A forced coordinate adds no receipt entry.
    /// Only this coordinate is materialized, never the product of sites.
    pub fn named<'a, E: 'a>(
        self,
        site: String,
        mut label: impl FnMut(&T) -> String,
    ) -> Result<Expression<'a, T, E>, String>
    where
        T: Clone + PartialEq + 'a,
    {
        if site.is_empty() {
            return Err("empty choice site".into());
        }
        let mut values = Vec::<(String, T)>::new();
        for value in self {
            let name = label(&value);
            if name.is_empty() {
                return Err(format!("empty label at `{site}`"));
            }
            if let Some((old, _)) = values.iter().find(|(_, v)| v == &value) {
                if *old != name {
                    return Err(format!("inconsistent labels for the same value at `{site}`"));
                }
            } else {
                values.push((name, value));
            }
        }
        if values.len() == 1 {
            let (_, value) = values.pop().unwrap();
            return Ok(Expression::generate(move || Ok(value.clone())));
        }
        Expression::choose(site, values.into_iter().map(|(name, value)| {
            (name, Expression::generate(move || Ok(value.clone())))
        }).collect())
    }

    pub fn select<C: Copy + PartialOrd>(
        self,
        mut price: impl FnMut(&T) -> Option<C>,
    ) -> Ranked<T, C> {
        let Ok(best) = self.try_select(|v| Ok::<_, Infallible>(price(v)));
        best
    }

    /// Planning.select is a left fold, not an associative reduction. A
    /// missing incumbent quote is not permission to switch. Even then we
    /// must visit later candidates: an error is not an unknown quote.
    pub fn try_select<C: Copy + PartialOrd, E>(
        self,
        mut price: impl FnMut(&T) -> Result<Option<C>, E>,
    ) -> Result<Ranked<T, C>, E> {
        let cost = price(&self.first)?;
        let mut best = Ranked {
            value: self.first,
            cost,
            incumbent_cost: cost,
        };
        for value in self.rest {
            let cost = price(&value)?;
            if matches!((cost, best.cost), (Some(new), Some(old)) if new < old) {
                best.value = value;
                best.cost = cost;
            }
        }
        Ok(best)
    }
}

/// Local work is paid on every use. A shared resource is charged once per
/// complete plan under a single pricing environment (Planning.bill). Keys
/// must include the version and lifetime that delimit genuine sharing.
/// Missing quotes and machine overflow are unknown, never zero or wrapping.
pub struct Work<K> {
    local: Option<u64>,
    shared: BTreeSet<K>,
}

impl<K: Ord> Work<K> {
    pub fn local(amount: u64) -> Self {
        Self {
            local: Some(amount),
            shared: BTreeSet::new(),
        }
    }

    pub fn require(mut self, key: K) -> Self {
        self.shared.insert(key);
        self
    }

    pub fn combine(mut self, other: Self) -> Self {
        self.local = self
            .local
            .zip(other.local)
            .and_then(|(a, b)| a.checked_add(b));
        self.shared.extend(other.shared);
        self
    }

    pub fn quote(&self, mut price: impl FnMut(&K) -> Option<u64>) -> Option<u64> {
        self.shared
            .iter()
            .try_fold(self.local?, |total, key| total.checked_add(price(key)?))
    }

    // Quote the union without copying either set or allocating a third.
    fn quote_with(&self, other: &Self, price: impl Fn(&K) -> Option<u64>) -> Option<u64> {
        let local = self.local?.checked_add(other.local?)?;
        self.shared
            .union(&other.shared)
            .try_fold(local, |total, key| total.checked_add(price(key)?))
    }

    /// `WorkDominance.strictly_dominates_exact`: the worst sibling for
    /// `self` pays for exactly the other offer's keys. Common fees cancel.
    /// No claim about feasibility: the caller must check substitutability.
    /// Missing required fees or overflow cannot certify a strict improvement.
    pub fn strictly_dominates(
        &self,
        other: &Self,
        price: impl Fn(&K) -> Option<u64>,
    ) -> Option<bool> {
        let limit = other.local?;
        let mut total = self.local?;
        if total >= limit {
            return Some(false);
        }
        for key in self.shared.difference(&other.shared) {
            total = total.checked_add(price(key)?)?;
            if total >= limit {
                return Some(false);
            }
        }
        Some(true)
    }
}

/// Replay takes exact bindings for [`plan`] or a full [`Receipt`] for
/// [`plan_with_receipt`].
pub enum Mode<B = Bindings> {
    Search { limit: usize },
    Replay(B),
}

/// Identities are application-defined. A receipt carries no trusted
/// intermediate artifact, eligibility judgment or price.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Receipt<I, O> {
    pub bindings: Bindings,
    pub input: I,
    pub residual: O,
}

/// A compiler's residual program may have a different type from the
/// priced artifact. The interpreter supplies neither price nor receipt.
pub trait Residualize {
    type Output;
    type Error;
    fn residualize(self) -> Result<Self::Output, Self::Error>;
}

/// Planning.residual_failures distinguishes an empty relation, failed
/// evaluation, and a selected implementation rejected by the emitter.
#[derive(Debug, PartialEq, Eq)]
pub enum PlanError<E> {
    Limit(usize),
    Search(Error<E>),
    Empty,
    Residual(E),
    InputMismatch,
    ResidualMismatch,
}

impl<E: fmt::Display> fmt::Display for PlanError<E> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Limit(n) => write!(f, "more than {n} plans"),
            Self::Search(e) => e.fmt(f),
            Self::Empty => f.write_str("no eligible plan"),
            Self::Residual(e) => e.fmt(f),
            Self::InputMismatch => f.write_str("receipt belongs to another input"),
            Self::ResidualMismatch => f.write_str("replayed residual differs from receipt"),
        }
    }
}

impl<E: std::error::Error> std::error::Error for PlanError<E> {}

/// `complete` records observed end of traversal, not cost-model accuracy.
/// No incumbent at cutoff is not proof that no eligible plan exists.
#[derive(Debug, PartialEq, Eq)]
#[must_use]
pub struct Progress<T> {
    pub complete: bool,
    pub incumbent: Option<T>,
}

pub(crate) mod sealed {
    use super::{Bindings, Error, PlanError, Progress};

    pub trait Interpret<T, E>: Sized {
        fn replay_eligible(
            self,
            receipt: &Bindings,
            eligible: impl Fn(&T) -> Result<bool, E>,
        ) -> Result<Option<T>, Error<E>>;

        fn prefix_eligible<C: Ord>(
            self,
            limit: usize,
            eligible: impl Fn(&T) -> Result<bool, E>,
            price: impl FnMut(&T) -> Result<C, E>,
        ) -> Result<Progress<(Bindings, T)>, Error<E>>;

        fn search_eligible<C: Ord>(
            self,
            limit: usize,
            eligible: impl Fn(&T) -> Result<bool, E>,
            price: impl FnMut(&T) -> Result<C, E>,
        ) -> Result<Option<(Bindings, T)>, PlanError<E>>;
    }
}

/// A constrained [`Space`] or [`crate::symbolic::Search`]. Sealed so only
/// the linked interpreters can supply a checked artifact and its receipt.
pub trait PlanSpace<T, E>: sealed::Interpret<T, E> {}
impl<T, E, S: sealed::Interpret<T, E>> PlanSpace<T, E> for S {}

impl<T, E> sealed::Interpret<T, E> for Space<'_, T, E> {
    fn replay_eligible(
        self,
        receipt: &Bindings,
        eligible: impl Fn(&T) -> Result<bool, E>,
    ) -> Result<Option<T>, Error<E>> {
        self.validate(receipt, eligible)
    }

    fn prefix_eligible<C: Ord>(
        self,
        limit: usize,
        eligible: impl Fn(&T) -> Result<bool, E>,
        price: impl FnMut(&T) -> Result<C, E>,
    ) -> Result<Progress<(Bindings, T)>, Error<E>> {
        let mut remaining = limit;
        let prefix = self.candidates().take(limit).inspect(|_| remaining -= 1);
        let incumbent = self.select_where(prefix, eligible, price)?;
        Ok(Progress { complete: remaining != 0, incumbent })
    }

    fn search_eligible<C: Ord>(
        self,
        limit: usize,
        eligible: impl Fn(&T) -> Result<bool, E>,
        price: impl FnMut(&T) -> Result<C, E>,
    ) -> Result<Option<(Bindings, T)>, PlanError<E>> {
        // Static domains permit preflight before invoking any compiler.
        if self.candidates().nth(limit).is_some() {
            return Err(PlanError::Limit(limit));
        }
        self.select_where(self.candidates(), eligible, price)
            .map_err(PlanError::Search)
    }
}

/// BoundedSelection.anytime_spec: assess at most `limit` matching terminals,
/// including rejections. Stop immediately after the last charge. Even when
/// there are exactly `limit` terminals, completion was not observed.
/// Any reached error, including failure to emit the winner, aborts the call.
pub fn anytime<T, C: Ord, R, E>(
    plans: impl PlanSpace<T, E>,
    limit: usize,
    eligible: impl Fn(&T) -> Result<bool, E>,
    price: impl FnMut(&T) -> Result<C, E>,
    residualize: impl FnOnce(T) -> Result<R, E>,
) -> Result<Progress<(Bindings, R)>, PlanError<E>> {
    let Progress { complete, incumbent } = plans
        .prefix_eligible(limit, eligible, price)
        .map_err(PlanError::Search)?;
    let incumbent = match incumbent {
        Some((b, value)) => Some((b, residualize(value).map_err(PlanError::Residual)?)),
        None => None,
    };
    Ok(Progress { complete, incumbent })
}

/// Interpret a linked, constrained space. Both modes check eligibility;
/// only search prices eligible plans. The residualizer acts on the winner,
/// not on the original query: no re-planning and no fallback after failure.
/// Use [`plan_with_receipt`] to also verify input and residual identities.
pub fn plan<T, C: Ord, R, E>(
    plans: impl PlanSpace<T, E>,
    mode: Mode,
    eligible: impl Fn(&T) -> Result<bool, E>,
    price: impl FnMut(&T) -> Result<C, E>,
    residualize: impl FnOnce(T) -> Result<R, E>,
) -> Result<(Bindings, R), PlanError<E>> {
    let (bindings, selected) = match mode {
        Mode::Replay(receipt) => plans
            .replay_eligible(&receipt, eligible)
            .map_err(PlanError::Search)?
            .map(|value| (receipt, value)),
        Mode::Search { limit } => plans.search_eligible(limit, eligible, price)?,
    }
    .ok_or(PlanError::Empty)?;
    Ok((
        bindings,
        residualize(selected).map_err(PlanError::Residual)?,
    ))
}

/// Run [`plan`] and bind its exact decisions to the input and residual.
/// `identify` observes the newly emitted value, since a dependent path may
/// determine the input itself. Search saves both identities; replay checks
/// both without repricing. Only publish the residual after success.
///
/// As in Outcomes.restricted_path and Outcomes.checked_replay, pins require
/// inclusion but receipts require an exact path. Identity equality is an
/// additional application contract, not evidence that the path is valid.
pub fn plan_with_receipt<T, C: Ord, R, E, I, O>(
    plans: impl PlanSpace<T, E>,
    mode: Mode<Receipt<I::Owned, O::Owned>>,
    eligible: impl Fn(&T) -> Result<bool, E>,
    price: impl FnMut(&T) -> Result<C, E>,
    residualize: impl FnOnce(T) -> Result<R, E>,
    identify: impl FnOnce(&R) -> (&I, &O),
) -> Result<(Receipt<I::Owned, O::Owned>, R), PlanError<E>>
where
    I: Eq + ToOwned + ?Sized,
    O: Eq + ToOwned + ?Sized,
{
    let (mode, expected) = match mode {
        Mode::Search { limit } => (Mode::Search { limit }, None),
        Mode::Replay(saved) => (Mode::Replay(saved.bindings), Some((saved.input, saved.residual))),
    };
    let (bindings, result) = plan(plans, mode, eligible, price, residualize)?;
    let (input, residual) = identify(&result);
    let (input, residual) = match expected {
        Some((i, o)) => {
            if input != i.borrow() {
                return Err(PlanError::InputMismatch);
            }
            if residual != o.borrow() {
                return Err(PlanError::ResidualMismatch);
            }
            (i, o)
        }
        None => (input.to_owned(), residual.to_owned()),
    };
    Ok((Receipt { bindings, input, residual }, result))
}
