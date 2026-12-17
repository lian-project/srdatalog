//! Finite, named alternatives. Sites are unique throughout an expression;
//! arms are local to a site. A nested site exists only under its parent arm.
//! Decision order belongs to the proposer, never to the replay protocol.
//! `Expression` exposes a static choice tree. `Search` sequences those
//! trees when later alternatives depend on earlier checked artifacts.
mod search;
pub use search::Search;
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
    parent: Option<(String, String)>,
}

impl Site {
    fn active(&self, bindings: &Bindings) -> bool {
        self.parent
            .as_ref()
            .is_none_or(|(site, arm)| bindings.get(site) == Some(arm))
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

    pub fn choose(name: String, cases: Vec<(String, Self)>) -> Result<Self, String> {
        if name.is_empty() || cases.is_empty() {
            return Err("a choice requires a name and at least one arm".into());
        }
        let mut children = Vec::new();
        let mut arms = BTreeMap::new();
        for (arm, case) in cases {
            if arm.is_empty() || arms.contains_key(&arm) {
                return Err(format!("empty or repeated arm `{arm}` at `{name}`"));
            }
            for mut site in case.sites {
                if site.parent.is_none() {
                    site.parent = Some((name.clone(), arm.clone()));
                }
                children.push(site);
            }
            arms.insert(arm, case.realize);
        }
        let mut sites = Vec::with_capacity(1 + children.len());
        sites.push(Site {
            name: name.clone(),
            arms: arms.keys().cloned().collect(),
            parent: None,
        });
        sites.extend(children);
        Ok(Self {
            sites,
            realize: Box::new(move |b| arms[&b[&name]](b)),
        })
    }

    /// Unlike `then`, the continuation can introduce new choice sites.
    pub fn bind<U: 'a>(self, next: impl Fn(T) -> Search<'a, U, E> + 'a) -> Search<'a, U, E> {
        Search::from(self).bind(next)
    }

    /// Resolve names before any generator runs. A constraint on a nested
    /// site also forces every enclosing arm. No invisible pins are ignored.
    pub fn constrain(self, mut pins: Bindings) -> Result<Space<'a, T, E>, String> {
        let mut names = BTreeSet::new();
        for site in &self.sites {
            if !names.insert(&site.name) {
                return Err(format!("duplicate choice site `{}`", site.name));
            }
        }
        if let Some(name) = pins.keys().find(|k| !names.contains(k)) {
            return Err(format!("unknown choice site `{name}`"));
        }
        self.close_pins(&mut pins)?;
        Ok(Space { expr: self, pins })
    }

    fn close_pins(&self, pins: &mut Bindings) -> Result<(), String> {
        for site in self.sites.iter().rev() {
            let Some(arm) = pins.get(&site.name) else {
                continue;
            };
            if site.arms.binary_search(arm).is_err() {
                return Err(format!("unknown arm `{arm}` at `{}`", site.name));
            }
            if let Some((parent, required)) = &site.parent {
                if pins
                    .entry(parent.clone())
                    .or_insert_with(|| required.clone())
                    != required
                {
                    return Err(format!("`{}` requires `{parent}={required}`", site.name));
                }
            }
        }
        Ok(())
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
        let mut active = 0;
        for site in &self.expr.sites {
            if !site.active(bindings) {
                continue;
            }
            active += 1;
            let name = &site.name;
            let Some(arm) = bindings.get(name) else {
                return Err(Error::Binding(format!("missing choice `{name}`")));
            };
            if site.arms.binary_search(arm).is_err()
                || self.pins.get(name).is_some_and(|v| v != arm)
            {
                return Err(Error::Binding(format!(
                    "unavailable or conflicting `{name}={arm}`"
                )));
            }
        }
        if active != bindings.len() {
            return Err(Error::Binding(
                "unknown or inactive choice in replay".into(),
            ));
        }
        (self.expr.realize)(bindings).map_err(Error::Evaluation)
    }

    /// Lazy depth-first Cartesian product. Advance the last active free
    /// digit; decisions in inactive subtrees never multiply the search.
    pub fn candidates(&self) -> impl Iterator<Item = Bindings> + '_ {
        let mut digits = vec![0; self.expr.sites.len()];
        let mut exhausted = false;
        std::iter::from_fn(move || {
            if exhausted {
                return None;
            }
            let mut b = Bindings::new();
            let mut carry = None;
            for (i, site) in self.expr.sites.iter().enumerate() {
                if !site.active(&b) {
                    continue;
                }
                let arm = self.pins.get(&site.name).unwrap_or_else(|| {
                    if digits[i] + 1 < site.arms.len() {
                        carry = Some(i);
                    }
                    &site.arms[digits[i]]
                });
                b.insert(site.name.clone(), arm.clone());
            }
            if let Some(i) = carry {
                digits[i] += 1;
                digits[i + 1..].fill(0);
            } else {
                exhausted = true;
            }
            Some(b)
        })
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
        let artifact = self.replay(bindings)?;
        Ok(matches(&artifact)
            .map_err(Error::Evaluation)?
            .then_some(artifact))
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
            let Some(artifact) = self.validate(&b, &matches)? else {
                continue;
            };
            let cost = price(&artifact).map_err(Error::Evaluation)?;
            if improves(&winner, &cost, &b) {
                winner = Some((cost, b, artifact));
            }
        }
        Ok(winner.map(|(_, b, t)| (b, t)))
    }
}

fn improves<C: Ord, T>(winner: &Option<(C, Bindings, T)>, cost: &C, b: &Bindings) -> bool {
    winner.as_ref().is_none_or(|(c, k, _)| (cost, b) < (c, k))
}
