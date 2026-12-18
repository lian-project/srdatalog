//! Finite, named alternatives. Keys are unique on a path; disjoint arms
//! can declare the same key with different domains.
//! Decision order belongs to the proposer, never to the replay protocol.
//! `Expression` exposes a static choice tree. `Search` sequences those
//! trees when later alternatives depend on earlier checked artifacts.
mod search;
pub use search::{Completed, Scope, Search};
use std::borrow::Cow;
use std::collections::{BTreeMap, BTreeSet};
use std::fmt;

pub type Bindings = BTreeMap<String, String>;

#[derive(Debug, PartialEq, Eq)]
pub enum Error<E> {
    Binding(String),
    Evaluation(E),
}

impl<E: fmt::Display> fmt::Display for Error<E> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Binding(message) => message.fmt(f),
            Self::Evaluation(error) => error.fmt(f),
        }
    }
}
impl<E: std::error::Error> std::error::Error for Error<E> {}

#[derive(Clone)]
struct Site {
    name: String,
    arms: Vec<String>,
    guards: Vec<(String, String)>,
}

impl Site {
    fn active(&self, bindings: &Bindings) -> bool {
        self.guards
            .iter()
            .all(|(site, arm)| bindings.get(site) == Some(arm))
    }
}

type Realize<'a, T, E> = Box<dyn Fn(&Bindings) -> Result<T, E> + 'a>;

/// Typed elaboration. A generator must be deterministic on its captured
/// inputs. Composition moves intermediate artifacts rather than cloning them.
pub struct Expression<'a, T, E> {
    sites: Vec<Site>,
    realize: Realize<'a, T, E>,
}

impl<'a, T: 'a, E: 'a> Expression<'a, T, E> {
    /// Re-enter a linked fragment under different parents. Share the generator,
    /// not a candidate, its bindings or the result of a previous evaluation.
    pub fn reusable(self) -> impl Fn() -> Self + 'a {
        let realize = std::rc::Rc::from(self.realize);
        move || {
            let realize: std::rc::Rc<dyn Fn(&Bindings) -> Result<T, E> + 'a> =
                std::rc::Rc::clone(&realize);
            Self {
                sites: self.sites.clone(),
                realize: Box::new(move |bindings| realize(bindings)),
            }
        }
    }

    pub fn generate(f: impl Fn() -> Result<T, E> + 'a) -> Self {
        Self {
            sites: Vec::new(),
            realize: Box::new(move |_| f()),
        }
    }

    pub fn then<U>(self, f: impl Fn(T) -> Result<U, E> + 'a) -> Expression<'a, U, E> {
        Expression {
            sites: self.sites,
            realize: Box::new(move |b| f((self.realize)(b)?)),
        }
    }

    pub fn pair<U: 'a>(mut self, other: Expression<'a, U, E>) -> Expression<'a, (T, U), E> {
        self.sites.extend(other.sites);
        Expression {
            sites: self.sites,
            realize: Box::new(move |b| Ok(((self.realize)(b)?, (other.realize)(b)?))),
        }
    }

    pub fn sequence(children: Vec<Self>) -> Expression<'a, Vec<T>, E> {
        let mut sites = Vec::new();
        let mut emit = Vec::with_capacity(children.len());
        for child in children {
            sites.extend(child.sites);
            emit.push(child.realize);
        }
        Expression {
            sites,
            realize: Box::new(move |b| emit.iter().map(|f| f(b)).collect()),
        }
    }

    /// Introduce one finite parameter. The operation creates a receipt entry;
    /// case analysis below is a pure use and creates no further entry.
    pub fn parameter(name: String, arms: Vec<String>) -> Result<Expression<'a, (), E>, String> {
        let mut seen = BTreeSet::new();
        if name.is_empty()
            || arms.is_empty()
            || arms.iter().any(|a| a.is_empty() || !seen.insert(a))
        {
            return Err(format!(
                "expected a nonempty domain of distinct labels at `{name}`"
            ));
        }
        Ok(Expression {
            sites: vec![Site {
                name,
                arms,
                guards: Vec::new(),
            }],
            realize: Box::new(|_| Ok(())),
        })
    }

    /// The linker checks exhaustiveness against the lexical declaration.
    /// A child declaration may depend on several enclosing case analyses.
    pub fn cases(
        name: String,
        cases: BTreeMap<String, Self>,
        unbound: impl Fn() -> E + 'a,
    ) -> Self {
        let mut sites = Vec::new();
        let mut arms = BTreeMap::new();
        for (arm, case) in cases {
            for mut site in case.sites {
                site.guards.push((name.clone(), arm.clone()));
                sites.push(site);
            }
            arms.insert(arm, case.realize);
        }
        Self {
            sites,
            realize: Box::new(move |b| {
                let run = b
                    .get(&name)
                    .and_then(|a| arms.get(a))
                    .ok_or_else(&unbound)?;
                run(b)
            }),
        }
    }

    /// A producer that computes its domain from a live input can bind and
    /// consume a fresh parameter atomically.
    pub fn choose(name: String, cases: Vec<(String, Self)>) -> Result<Self, String> {
        // Host proposals use canonical label order. An authored parameter
        // instead keeps the explicit order of its finite domain.
        let count = cases.len();
        let cases: BTreeMap<_, _> = cases.into_iter().collect();
        if cases.len() != count {
            return Err(format!("duplicate label at `{name}`"));
        }
        let declaration = Self::parameter(name.clone(), cases.keys().cloned().collect())?;
        let body = Self::cases(name, cases, || unreachable!("bound parameter"));
        Ok(declaration.pair(body).then(|(_, value)| Ok(value)))
    }

    /// Unlike `then`, the continuation can introduce new choice sites.
    pub fn bind<U: 'a>(self, next: impl Fn(T) -> Search<'a, U, E> + 'a) -> Search<'a, U, E> {
        Search::from(self).bind(next)
    }

    /// A key may have multiple declarations only when their enclosing
    /// matches require different responses to a common parameter.
    fn check_sites(&self) -> Result<(), String> {
        let mut names = BTreeSet::new();
        for (i, site) in self.sites.iter().enumerate() {
            if names.insert(&site.name) {
                continue;
            }
            for other in self.sites[..i].iter().filter(|s| s.name == site.name) {
                let disjoint = site
                    .guards
                    .iter()
                    .any(|(k, v)| other.guards.iter().any(|(j, w)| j == k && w != v));
                if !disjoint {
                    return Err(format!("duplicate choice site `{}`", site.name));
                }
            }
        }
        Ok(())
    }

    /// A pin with a unique declaration entails its enclosing guards.
    /// For several possible declarations, defer selection to the path.
    pub fn constrain(self, mut pins: Bindings) -> Result<Space<'a, T, E>, String> {
        self.check_sites()?;
        if !pins.is_empty() {
            let mut required = Bindings::new();
            for (name, arm) in &pins {
                let mut possible = self.sites.iter().filter(|s| {
                    s.name == *name
                        && s.arms.contains(arm)
                        && s.guards
                            .iter()
                            .all(|(k, v)| pins.get(k).is_none_or(|w| w == v))
                });
                let Some(site) = possible.next() else {
                    return Err(format!("unknown or conflicting binding `{name}={arm}`"));
                };
                if possible.next().is_none() {
                    for (k, v) in &site.guards {
                        if required.entry(k.clone()).or_insert_with(|| v.clone()) != v {
                            return Err(format!("`{name}` requires `{k}={v}`"));
                        }
                    }
                }
            }
            pins.extend(required);
        }
        Ok(Space { expr: self, pins })
    }

    // Resolve just this fragment's declarations. Exactness (no surplus
    // keys) belongs at the end of the entire computation.
    fn consumed<'b>(
        &'b self,
        receipt: &'b Bindings,
    ) -> impl Iterator<Item = Result<(&'b String, &'b String), Error<E>>> + 'b {
        self.sites
            .iter()
            .filter(move |s| s.active(receipt))
            .map(move |s| {
                let arm = receipt
                    .get(&s.name)
                    .ok_or_else(|| Error::Binding(format!("missing choice `{}`", s.name)))?;
                if !s.arms.contains(arm) {
                    return Err(Error::Binding(format!("unavailable `{}={arm}`", s.name)));
                }
                Ok((&s.name, arm))
            })
    }

    // Pins restrict a declaration only if it is reached. A continuation
    // may consume an otherwise absent key. Only the whole path must cover
    // the supplied bindings.
    fn assignments<'b>(&'b self, pins: &'b Bindings) -> impl Iterator<Item = Bindings> + 'b {
        let mut digits = vec![0; self.sites.len()];
        let mut exhausted = false;
        std::iter::from_fn(move || {
            while !exhausted {
                let mut b = Bindings::new();
                let mut carry = None;
                let mut compatible = true;
                for (i, site) in self.sites.iter().enumerate() {
                    if !site.active(&b) {
                        continue;
                    }
                    let arm = if let Some(pin) = pins.get(&site.name) {
                        if !site.arms.contains(pin) {
                            compatible = false;
                            break;
                        }
                        pin
                    } else {
                        if digits[i] + 1 < site.arms.len() {
                            carry = Some(i);
                        }
                        &site.arms[digits[i]]
                    };
                    b.insert(site.name.clone(), arm.clone());
                }
                if let Some(i) = carry {
                    digits[i] += 1;
                    digits[i + 1..].fill(0);
                } else {
                    exhausted = true;
                }
                if compatible {
                    return Some(b);
                }
            }
            None
        })
    }
}

/// A proposal contains names only. There is no interface for a search to
/// supply a trusted intermediate value, a price, or a residual program.
pub struct Space<'a, T, E> {
    expr: Expression<'a, T, E>,
    pins: Bindings,
}

impl<T, E> Space<'_, T, E> {
    pub fn replay(&self, bindings: &Bindings) -> Result<T, Error<E>> {
        self.validate_receipt(bindings)?;
        (self.expr.realize)(bindings).map_err(Error::Evaluation)
    }

    fn validate_receipt(&self, bindings: &Bindings) -> Result<(), Error<E>> {
        let mut active = 0;
        for binding in self.expr.consumed(bindings) {
            binding?;
            active += 1;
        }
        check_pins(bindings, &self.pins)?;
        if active != bindings.len() {
            return Err(Error::Binding(
                "unknown or inactive choice in replay".into(),
            ));
        }
        Ok(())
    }

    /// Lazy depth-first Cartesian product. Advance the last active free
    /// digit; decisions in inactive subtrees never multiply the search.
    pub fn candidates(&self) -> impl Iterator<Item = Bindings> + '_ {
        self.expr
            .assignments(&self.pins)
            .filter(|b| covers(b, &self.pins))
    }

    /// Rank only checked outputs. Equal prices use the canonical binding
    /// order, so a change in proposal order cannot affect a tie.
    pub fn select<C: Ord>(
        &self,
        proposals: impl IntoIterator<Item = Bindings>,
        price: impl FnMut(&T) -> Result<C, E>,
    ) -> Result<(Bindings, T), Error<E>> {
        self.select_where(proposals, |_| Ok(true), price)?
            .ok_or_else(|| Error::Binding("no proposals".into()))
    }

    /// `None` means a well-formed implementation misses a constraint.
    /// Ill-formed programs and failed checks are errors, never cheap plans.
    pub fn validate(
        &self,
        bindings: &Bindings,
        matches: impl FnOnce(&T) -> Result<bool, E>,
    ) -> Result<Option<T>, Error<E>> {
        validate(self.replay(bindings)?, matches)
    }

    /// Policy.v: restrict the supplied proposals, not the implementation
    /// judgment. A failed search says nothing about omitted assignments.
    pub fn select_where<C: Ord>(
        &self,
        proposals: impl IntoIterator<Item = Bindings>,
        matches: impl Fn(&T) -> Result<bool, E>,
        mut price: impl FnMut(&T) -> Result<C, E>,
    ) -> Result<Option<(Bindings, T)>, Error<E>> {
        let mut winner = None;
        for b in proposals {
            self.validate_receipt(&b)?;
            let outcome = (self.expr.realize)(&b);
            rank(&mut winner, Cow::Owned(b), outcome, &matches, &mut price)?;
        }
        Ok(winner.map(|(_, b, t)| (b, t)))
    }
}

fn covers(path: &Bindings, pins: &Bindings) -> bool {
    pins.iter().all(|(k, v)| path.get(k) == Some(v))
}

fn check_pins<E>(receipt: &Bindings, pins: &Bindings) -> Result<(), Error<E>> {
    if covers(receipt, pins) {
        Ok(())
    } else {
        Err(Error::Binding("receipt conflicts with pins".into()))
    }
}

// Eligibility.validate: the artifact has already passed exact replay or
// matched the pins. Rejection is not an evaluation error or a high price.
fn validate<T, E>(
    value: T,
    eligible: impl FnOnce(&T) -> Result<bool, E>,
) -> Result<Option<T>, Error<E>> {
    Ok(eligible(&value).map_err(Error::Evaluation)?.then_some(value))
}

// Both interpreters deliver only matching leaves here. An external
// proposal transfers its receipt; streaming search lends its path.
fn rank<C: Ord, T, E>(
    best: &mut Option<(C, Bindings, T)>,
    path: Cow<'_, Bindings>,
    outcome: Result<T, E>,
    eligible: &impl Fn(&T) -> Result<bool, E>,
    price: &mut impl FnMut(&T) -> Result<C, E>,
) -> Result<(), Error<E>> {
    if let Some(value) = validate(outcome.map_err(Error::Evaluation)?, eligible)? {
        // Outcomes.assess: even a single eligible plan has a fallible price.
        let cost = price(&value).map_err(Error::Evaluation)?;
        if best
            .as_ref()
            .is_none_or(|(c, k, _)| (&cost, path.as_ref()) < (c, k))
        {
            *best = Some((cost, path.into_owned(), value));
        }
    }
    Ok(())
}
