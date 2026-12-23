use super::{Bindings, Error, Expression, check_pins, covers, rank};
use crate::policy::{PlanError, PlanSpace, Progress, sealed};
use std::borrow::Cow;
use std::collections::BTreeSet;
use std::marker::PhantomData;
use std::ops::ControlFlow::{self, Break, Continue};

#[derive(Clone, Copy)]
enum Request<'a> {
    Replay(&'a Bindings),
    Explore(&'a Bindings),
}

// A budget stop unwinds the entire continuation, not just one fragment.
// It is neither a binding error nor an evaluation failure.
type Outcome<E> = Result<ControlFlow<()>, Error<E>>;
// A failed check is a terminal outcome at its own receipt. It cannot run
// a continuation or be priced. Binding errors are structural, not leaves.
type Yield<'b, T, E> = dyn FnMut(&mut Bindings, Result<T, E>) -> Outcome<E> + 'b;
type Run<'a, T, E> =
    dyn FnOnce(Request<'_>, &mut Bindings, &mut Yield<'_, T, E>) -> Outcome<E> + 'a;

/// Dependent, finite named choices. A computation is consumed once so even
/// `pure` can transfer a non-Clone IR. Rebuild it to replay a receipt.
/// Continuations must be deterministic and finite. They see values, never
/// pins, traversal order, prices or the receipt under construction.
#[must_use]
pub struct Search<'a, T, E>(Box<Run<'a, T, E>>);

/// One use of the enclosing search's continuation, supplied by [`Search::scoped`].
pub struct Scope<'s, T, E> {
    request: Request<'s>,
    path: &'s mut Bindings,
    emit: &'s mut Yield<'s, T, E>,
}

/// Opaque proof that this particular scope ran its search. The lifetime is
/// invariant here and in `Scope` (through `emit`), so nested scopes cannot
/// exchange their outcomes.
#[must_use]
pub struct Completed<'s, E>(Outcome<E>, PhantomData<&'s mut &'s ()>);

impl<'s, T, E> Scope<'s, T, E> {
    /// Run immediately, before the resources borrowed by `search` go away.
    pub fn run(self, search: Search<'_, T, E>) -> Completed<'s, E> {
        Completed((search.0)(self.request, self.path, self.emit), PhantomData)
    }
}

enum Budget {
    Unlimited,
    Strict(usize),
    Prefix(usize),
}

struct Constrained<'a, T, E> {
    search: Search<'a, T, E>,
    pins: Bindings,
}

impl<'a, T: 'a, E: 'a> Search<'a, T, E> {
    pub fn pure(value: T) -> Self {
        Self::lift(Ok(value))
    }

    /// Linking a reached fragment failed before its domain could be
    /// determined. No leaf exists to filter or score. Keep the diagnostic
    /// even if the request mentions names that fragment would introduce.
    pub fn invalid(message: impl Into<String>) -> Self {
        let message = message.into();
        Self(Box::new(move |_, _, _| Err(Error::Binding(message))))
    }

    /// A checked result at the current path, unlike a linking error.
    pub fn lift(value: Result<T, E>) -> Self {
        Self(Box::new(move |_, path, emit| emit(path, value)))
    }

    /// Explore one logical equivalence group, not the tree of rule histories.
    /// Keys are exact expression identities within this invocation; the goal,
    /// required properties and other context must be fixed or part of the key.
    /// `normalize` must be deterministic and idempotent on successful keys.
    /// `None` proves the whole branch empty, not a failed analysis or cutoff.
    /// `transform` supplies all successors of a normalized expression. Both
    /// the reachable set and each successor iterator must be finite.
    ///
    /// GroupMemo.coverage: expand each reachable key once. Stream the value
    /// to its implementation rules via `bind`; keep keys, not IRs or prices.
    /// A receipt names a normalized expression, never a path used to find it.
    pub fn group<I: Iterator<Item = String> + 'a>(
        name: String,
        root: String,
        limit: usize,
        mut normalize: impl FnMut(&str) -> Result<Option<(String, T)>, E> + 'a,
        transform: impl Fn(&str) -> I + 'a,
    ) -> Self {
        Self(Box::new(move |request, path, emit| {
            if name.is_empty() || path.contains_key(&name) {
                return Err(Error::Binding(format!("invalid or duplicate choice site `{name}`")));
            }
            let pin = match request {
                Request::Replay(b) => Some(b.get(&name).ok_or_else(|| {
                    Error::Binding(format!("missing choice `{name}`"))
                })?),
                Request::Explore(b) => b.get(&name),
            };
            let mut seen = BTreeSet::new();
            let mut count = 0;
            let mut stack = Vec::<I>::new();
            let mut next = Some(root);
            loop {
                let raw = match next.take() {
                    Some(k) => k,
                    None => match stack.last_mut() {
                        None => break,
                        Some(children) => match children.next() {
                            Some(k) => k,
                            None => { stack.pop(); continue; }
                        },
                    },
                };
                if seen.contains(&raw) {
                    continue;
                }
                let normalized = normalize(&raw).map_err(Error::Evaluation)?;
                let Some((key, value)) = normalized else {
                    seen.insert(raw);
                    continue;
                };
                if key.is_empty() {
                    return Err(Error::Binding(format!("empty group key at `{name}`")));
                }
                // A rejected or redirected input cannot be a successful
                // normal form (idempotence). Thus one index suffices.
                if raw != key {
                    seen.insert(raw);
                    if seen.contains(&key) {
                        continue;
                    }
                }
                if count == limit {
                    return Err(Error::Binding(format!("group `{name}` exceeds {limit} expressions")));
                }
                count += 1;
                if pin.is_none_or(|p| p == &key) {
                    path.insert(name.clone(), key.clone());
                    let flow = emit(path, Ok(value))?;
                    path.remove(&name);
                    if flow.is_break() || pin.is_some() {
                        return Ok(flow);
                    }
                }
                stack.push(transform(&key));
                seen.insert(key);
            }
            Ok(Continue(()))
        }))
    }

    /// One finite parameter, represented by a prefix tree instead of a list.
    /// `Break(value)` completes the current label. `Continue(children)` adds
    /// distinct nonempty suffixes; only a terminal may prefix a sibling.
    /// An empty list prunes a dead prefix.
    /// As for `bind`, expansion must be deterministic and finite. Only the
    /// completed label is observable, not how the provider splits it.
    pub fn trie<S: 'a>(
        name: String,
        root: S,
        expand: impl Fn(S) -> ControlFlow<T, Vec<(String, S)>> + 'a,
    ) -> Self {
        Self(Box::new(move |request, path, emit| {
            if name.is_empty() || path.contains_key(&name) {
                return Err(Error::Binding(format!(
                    "empty or duplicate choice site `{name}`"
                )));
            }
            let pin = match request {
                Request::Replay(receipt) => Some(
                    receipt
                        .get(&name)
                        .ok_or_else(|| Error::Binding(format!("missing choice `{name}`")))?,
                ),
                Request::Explore(pins) => pins.get(&name),
            };
            // DFS: a sibling retains only its suffix and the length to
            // restore. Never expand an unrequested subtree on exact replay.
            let mut stack = vec![(0, String::new(), root, false)];
            let mut label = String::new();
            while let Some((len, suffix, node, terminal)) = stack.pop() {
                label.truncate(len);
                label.push_str(&suffix);
                if pin.is_some_and(|p| !p.starts_with(&label)) {
                    continue;
                }
                match expand(node) {
                    Break(value) => {
                        if label.is_empty() {
                            return Err(Error::Binding(format!("empty label at `{name}`")));
                        }
                        if pin.is_some_and(|p| *p != label) {
                            continue;
                        }
                        path.insert(name.clone(), label);
                        let flow = emit(path, Ok(value))?;
                        label = path.remove(&name).unwrap();
                        if flow.is_break() {
                            return Ok(Break(()));
                        }
                    }
                    Continue(mut children) => {
                        children.sort_unstable_by(|a, b| a.0.cmp(&b.0));
                        let mark = stack.len();
                        for (s, n) in children.into_iter().rev() {
                            let next = stack.get(mark..).and_then(|xs| xs.last());
                            if terminal || s.is_empty() || next.is_some_and(|t| t.1 == s) {
                                return Err(Error::Binding(format!(
                                    "ambiguous label prefixes at `{name}`"
                                )));
                            }
                            let leaf = next.is_some_and(|t| t.1.starts_with(&s));
                            stack.push((label.len(), s, n, leaf));
                        }
                    }
                }
            }
            Ok(Continue(()))
        }))
    }

    /// Prepare a local resource once when reached. Return [`Scope::run`] on
    /// a search borrowing it, or on a `lift` or `invalid` if setup failed.
    /// Choices use the enclosing receipt and budget. Only the search itself
    /// may borrow the resource, not its yielded values or errors.
    ///
    /// ```compile_fail
    /// use cq_schedule::symbolic::Search;
    /// let _: Search<'static, &str, ()> = Search::scoped(|scope| {
    ///     let local = String::from("temporary");
    ///     scope.run(Search::pure(local.as_str()))
    /// });
    /// ```
    pub fn scoped(
        build: impl for<'s> FnOnce(Scope<'s, T, E>) -> Completed<'s, E> + 'a,
    ) -> Self {
        Self(Box::new(move |request, path, emit| {
            build(Scope { request, path, emit }).0
        }))
    }

    /// Run a prefix once per assignment, then explore its continuation
    /// before advancing the prefix. No intermediate collection or ranking.
    pub fn bind<U: 'a>(self, next: impl Fn(T) -> Search<'a, U, E> + 'a) -> Search<'a, U, E> {
        Search(Box::new(move |request, path, emit| {
            (self.0)(request, path, &mut |path, value| match value {
                Ok(x) => (next(x).0)(request, path, emit),
                Err(e) => emit(path, Err(e)),
            })
        }))
    }

    pub fn then<U: 'a>(self, f: impl Fn(T) -> Result<U, E> + 'a) -> Search<'a, U, E> {
        self.bind(move |x| Search::lift(f(x)))
    }

    /// Restrict complete paths, not prefixes. Unlike a static expression,
    /// the set of reachable declarations is not known until interpretation.
    pub fn constrain(self, pins: Bindings) -> impl PlanSpace<T, E> + 'a {
        Constrained { search: self, pins }
    }

    /// A receipt must cover exactly the choices reached, including parents.
    pub fn replay(self, receipt: &Bindings) -> Result<T, Error<E>> {
        let mut output = None;
        let _ = (self.0)(
            Request::Replay(receipt),
            &mut Bindings::new(),
            &mut |path, value| {
                if path != receipt {
                    return Err(Error::Binding(
                        "unknown or inactive choice in replay".into(),
                    ));
                }
                output = Some(value.map_err(Error::Evaluation)?);
                Ok(Continue(()))
            },
        )?;
        output.ok_or_else(|| Error::Binding("no matching plan".into()))
    }

    /// Replay exactly, then apply the current eligibility predicate without
    /// pricing. Only a valid but ineligible result returns `Ok(None)`.
    pub fn validate(
        self,
        receipt: &Bindings,
        eligible: impl FnOnce(&T) -> Result<bool, E>,
    ) -> Result<Option<T>, Error<E>> {
        super::validate(self.replay(receipt)?, eligible)
    }

    /// Pins restrict complete paths, including failed paths.
    pub fn select<C: Ord>(
        self,
        pins: &Bindings,
        price: impl FnMut(&T) -> Result<C, E>,
    ) -> Result<(Bindings, T), Error<E>> {
        self.select_where(pins, |_| Ok(true), price)?
            .ok_or_else(|| Error::Binding("no plan satisfies the bindings".into()))
    }

    /// Only successful matching leaves can be tested for eligibility.
    /// An ineligible plan is not a failed check and is never priced.
    pub fn select_where<C: Ord>(
        self,
        pins: &Bindings,
        eligible: impl Fn(&T) -> Result<bool, E>,
        price: impl FnMut(&T) -> Result<C, E>,
    ) -> Result<Option<(Bindings, T)>, Error<E>> {
        Ok(self
            .rank_matching(pins, Budget::Unlimited, eligible, price)?
            .incumbent)
    }

    fn rank_matching<C: Ord>(
        self,
        pins: &Bindings,
        mut budget: Budget,
        eligible: impl Fn(&T) -> Result<bool, E>,
        mut price: impl FnMut(&T) -> Result<C, E>,
    ) -> Result<Progress<(Bindings, T)>, Error<E>> {
        if matches!(budget, Budget::Prefix(0)) {
            return Ok(Progress { complete: false, incumbent: None });
        }
        let mut best = None;
        let flow = (self.0)(
            Request::Explore(pins),
            &mut Bindings::new(),
            &mut |path, value| {
                if !covers(path, pins) {
                    return Ok(Continue(()));
                }
                // BoundedSelection.v: charge after Outcomes.restrict, before
                // Outcomes.assess, including rejected and failed terminals.
                match &mut budget {
                    Budget::Unlimited => {}
                    Budget::Strict(0) => return Ok(Break(())),
                    Budget::Strict(left) | Budget::Prefix(left) => *left -= 1,
                }
                rank(&mut best, Cow::Borrowed(path), value, &eligible, &mut price)?;
                // prefix stops now; scan needs an overflow witness.
                Ok(if matches!(budget, Budget::Prefix(0)) { Break(()) } else { Continue(()) })
            },
        )?;
        Ok(Progress {
            complete: flow.is_continue(),
            incumbent: best.map(|(_, path, value)| (path, value)),
        })
    }
}

impl<'a, T: 'a, E: 'a> sealed::Interpret<T, E> for Constrained<'a, T, E> {
    fn replay_eligible(
        self,
        receipt: &Bindings,
        eligible: impl Fn(&T) -> Result<bool, E>,
    ) -> Result<Option<T>, Error<E>> {
        check_pins(receipt, &self.pins)?;
        self.search.validate(receipt, eligible)
    }

    fn prefix_eligible<C: Ord>(
        self,
        limit: usize,
        eligible: impl Fn(&T) -> Result<bool, E>,
        price: impl FnMut(&T) -> Result<C, E>,
    ) -> Result<Progress<(Bindings, T)>, Error<E>> {
        self.search.rank_matching(&self.pins, Budget::Prefix(limit), eligible, price)
    }

    fn search_eligible<C: Ord>(
        self,
        limit: usize,
        eligible: impl Fn(&T) -> Result<bool, E>,
        price: impl FnMut(&T) -> Result<C, E>,
    ) -> Result<Option<(Bindings, T)>, PlanError<E>> {
        let result = self.search
            .rank_matching(&self.pins, Budget::Strict(limit), eligible, price)
            .map_err(PlanError::Search)?;
        result.complete.then_some(result.incumbent).ok_or(PlanError::Limit(limit))
    }
}

impl<'a, T: 'a, E: 'a> From<Expression<'a, T, E>> for Search<'a, T, E> {
    fn from(expr: Expression<'a, T, E>) -> Self {
        Self(Box::new(move |request, path, emit| {
            if expr.sites.is_empty() {
                let outcome = (expr.realize)(path);
                return emit(path, outcome);
            }
            // Validate the newly discovered fragment independently of the
            // request. Malformed declarations must never count as pruning.
            let mut expr = expr;
            // A nested function closes over already bound parameters, not
            // the caller's pins. Specialize only its activation conditions.
            if !path.is_empty() {
                expr.sites.retain_mut(|site| {
                    if site
                        .guards
                        .iter()
                        .any(|(k, v)| path.get(k).is_some_and(|x| x != v))
                    {
                        return false;
                    }
                    site.guards.retain(|(k, _)| !path.contains_key(k));
                    true
                });
            }
            expr.check_sites().map_err(Error::Binding)?;
            let mut visit = |assignment: Bindings| {
                for (name, arm) in assignment {
                    if path.contains_key(&name) {
                        return Err(Error::Binding(format!("duplicate choice site `{name}`")));
                    }
                    path.insert(name, arm);
                }
                let outcome = (expr.realize)(path);
                let flow = emit(path, outcome)?;
                // Pop children before their guards, keeping the caller's
                // bindings intact even when a dormant arm has the same key.
                for site in expr.sites.iter().rev() {
                    if site.active(path) {
                        path.remove(&site.name);
                    }
                }
                Ok(flow)
            };
            match request {
                Request::Replay(receipt) => {
                    // Project only the consumed keys, not every key mentioned
                    // in a dormant branch. Replay checks surplus keys at exit.
                    let mut local = Bindings::new();
                    for binding in expr.consumed(receipt) {
                        let (key, arm) = binding?;
                        local.insert(key.clone(), arm.clone());
                    }
                    visit(local)
                }
                Request::Explore(pins) => {
                    for assignment in expr.assignments(pins) {
                        if visit(assignment)?.is_break() {
                            return Ok(Break(()));
                        }
                    }
                    Ok(Continue(()))
                }
            }
        }))
    }
}
