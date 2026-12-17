//! Offline Datalog interpretation of `cq_schedule`. A proof selects restrictions
//! and ordered refinements. Neither syntax nor checker is linked into a query.
use super::{
    CodegenPlan, Origin, PhysicalPlan, PlanConstraints, PlannerInput, PlanningContext, Profile,
    Result, Space, Target, error, plan_constrained,
};
use cq_cost_model::record::ExportError;
use cq_evidence::DatasetEvidence;
use cq_schedule::{
    Derivation, Theory,
    contract::Pass,
    replay,
    symbolic::{Bindings, Expression},
};
use proc_macro2::TokenStream;
use std::{collections::BTreeMap, rc::Rc};
use syn::{
    Ident, Token,
    ext::IdentExt,
    parse::{ParseStream, Parser},
};

mod chain;
pub use chain::{Backend, TargetContext};
mod domain;
pub use domain::{Decisions, Domain};
pub mod packages;
mod relations;
pub(super) use relations::Relations;

/// An open strategy can be produced directly in Rust, without the text reader.
pub type Program = Derivation<Statement>;
/// A typed family of derivations. Symbolic decisions are erased before
/// the inference rules run, not encoded as Datalog operations.
pub type Strategy = Expression<'static, Program, ExportError>;
type Predicate = dyn Fn(&Rules<'_>, &Origin) -> Result<bool>;
type Edit = dyn Fn(&PlanningContext<'_, '_>, &mut CodegenPlan) -> Result<()>;
type Constraint = dyn Fn(&Rules<'_>, &Scope, &mut Decisions) -> Result<()>;
type Elaborate = dyn Fn(&PlannerInput, Rc<[usize]>, &mut Decisions) -> Result<Rc<Edit>>;
type ParseRule = dyn Fn(Names<'_>, TokenStream) -> Result<Statement>;
enum Definition {
    Constant(Box<dyn std::any::Any>, &'static str),
    Rule(Box<ParseRule>),
    Property(Option<Box<ParseRule>>, Statement),
    Transform(Box<dyn Fn(Names<'_>, TokenStream) -> Result<chain::Edge>>),
}

/// A scope contains only rule variants. Keys, maintenance views and hole
/// positions must never be reinterpreted as variants.
#[derive(Clone)]
struct Scope(Option<Rc<[usize]>>);

impl Scope {
    fn ids(&self, rules: &Rules<'_>) -> Result<Rc<[usize]>> {
        match &self.0 {
            Some(ids) => Ok(ids.clone()),
            None => rules.select(self, &|_, _| Ok(true)),
        }
    }
    fn includes(&self, id: usize) -> bool {
        self.0
            .as_ref()
            .is_none_or(|ids| ids.binary_search(&id).is_ok())
    }
}

/// A route extension gets an owned queue and an immutable goal, never
/// mutable access to the fallback, global passes or another variant.
#[derive(Clone, Copy)]
pub struct RuleContext {
    pub target: Target,
    pub variant: usize,
}

#[derive(Clone)]
enum Action {
    Assert(Rc<Constraint>),
    Edit(Rc<Elaborate>),
}
type Clauses = Vec<(Scope, Action)>;

/// Only structural forms are part of the interpreter. Each leaf supplies
/// its own judgment, not a tag for a target-specific dispatcher.
#[derive(Clone)]
pub struct Statement(Operation);

#[derive(Clone)]
enum Operation {
    Sequence(usize),
    Focus(Rc<Predicate>),
    Leaf(Action),
}

impl Statement {
    pub fn focus(predicate: impl Fn(&Origin) -> bool + 'static) -> Self {
        Self(Operation::Focus(Rc::new(move |_, origin| {
            Ok(predicate(origin))
        })))
    }

    /// A variant coordinate is supplied by the checker, not a text argument.
    pub fn constrain<D: Domain<Key = usize>>(value: D::Value) -> Self {
        Self(Operation::Leaf(Action::Assert(Rc::new(
            move |rules, scope, facts| {
                for &id in scope.ids(rules)?.iter() {
                    facts.assert::<D>(id, value.clone())?;
                }
                Ok(())
            },
        ))))
    }

    /// Lift an observation of the input into a pointwise equality. Each
    /// selected version gets its own value, not the first version's value.
    pub fn project<D: Domain<Key = usize>>(
        read: impl Fn(&PlannerInput, &cq_cost_model::record::Hole) -> Result<D::Value> + 'static,
    ) -> Self {
        Self::project_with::<D, _>(|_| Ok(()), move |input, _, hole| read(input, hole))
    }

    /// Share an analysis of the input across all versions in this scope.
    pub fn project_with<D: Domain<Key = usize>, A: 'static>(
        prepare: impl Fn(&PlannerInput) -> Result<A> + 'static,
        read: impl Fn(&PlannerInput, &A, &cq_cost_model::record::Hole) -> Result<D::Value> + 'static,
    ) -> Self {
        Self(Operation::Leaf(Action::Assert(Rc::new(
            move |rules, scope, facts| {
                let analysis = prepare(rules.0)?;
                let mut matched = false;
                for hole in &rules.0.holes {
                    if let Origin::Rule { variant, .. } = hole.origin {
                        if scope.includes(variant) {
                            facts.assert::<D>(variant, read(rules.0, &analysis, hole)?)?;
                            matched = true;
                        }
                    }
                }
                if !matched {
                    return Err(error("projection matches no rule variant"));
                }
                Ok(())
            },
        ))))
    }

    pub fn global<D: Domain>(key: D::Key, value: D::Value) -> Self {
        Self(Operation::Leaf(Action::Assert(Rc::new(
            move |_, scope, facts| {
                if scope.0.is_some() {
                    return Err(error("whole-program constraint inside a variant scope"));
                }
                facts.assert::<D>(key.clone(), value.clone())
            },
        ))))
    }

    fn elaborate(
        make: impl Fn(&PlannerInput, Rc<[usize]>, &mut Decisions) -> Result<Rc<Edit>> + 'static,
    ) -> Self {
        Self(Operation::Leaf(Action::Edit(Rc::new(make))))
    }

    pub fn pipeline(
        pass: Pass<
            cq_pipeline::Configuration,
            cq_pipeline::Configuration,
            RuleContext,
            ExportError,
        >,
    ) -> Self {
        Self::refine(move |env, ids, assembly| {
            for &variant in ids {
                let goal = RuleContext {
                    target: env.input.configuration.target,
                    variant,
                };
                let slot = assembly.rule_pipeline(variant);
                *slot = pass.run(&goal, std::mem::take(slot))?;
            }
            Ok(())
        })
    }

    // Only the owning compiler can mutate shared assembly state, e.g. to
    // regenerate the program-level partition packet after a local update.
    fn refine(
        edit: impl Fn(&PlanningContext<'_, '_>, &[usize], &mut CodegenPlan) -> Result<()> + 'static,
    ) -> Self {
        let edit = Rc::new(edit);
        Self::elaborate(move |_, ids, _| {
            let edit = edit.clone();
            Ok(Rc::new(move |env, assembly| edit(env, &ids, assembly)))
        })
    }
}

pub fn sequence(children: Vec<Program>) -> Program {
    Derivation {
        rule: Statement(Operation::Sequence(children.len())),
        children,
    }
}

/// Checked constraints are applied BEFORE search. Refinements run AFTER search
/// on the one owned assembly, in source order, before the final ABI checks.
#[derive(Default)]
pub struct Schedule {
    tuning: PlanConstraints,
    edits: Vec<Rc<Edit>>,
}

impl Schedule {
    pub fn tuning(&self) -> &PlanConstraints {
        &self.tuning
    }

    pub fn plan(
        &self,
        input: &PlannerInput,
        evidence: &DatasetEvidence,
        profile: Option<&Profile>,
        space: Space,
    ) -> Result<PhysicalPlan> {
        self.plan_with(input, evidence, profile, space, |env| env.standard())
    }

    /// An application can provide its own compiler/runtime composition.
    pub fn plan_with(
        &self,
        input: &PlannerInput,
        evidence: &DatasetEvidence,
        profile: Option<&Profile>,
        space: Space,
        compose: impl FnOnce(&PlanningContext<'_, '_>) -> Result<CodegenPlan>,
    ) -> Result<PhysicalPlan> {
        plan_constrained(input, evidence, profile, space, &self.tuning, |env| {
            let mut assembly = compose(env)?;
            self.apply(env, &mut assembly)?;
            Ok(assembly)
        })
    }

    fn apply(&self, env: &PlanningContext<'_, '_>, assembly: &mut CodegenPlan) -> Result<()> {
        for edit in &self.edits {
            edit(env, assembly)?;
        }
        Ok(())
    }
}

struct Rules<'a>(&'a PlannerInput, std::cell::OnceCell<Result<Relations>>);

impl<'a> Rules<'a> {
    fn new(input: &'a PlannerInput) -> Self {
        Self(input, Default::default())
    }

    fn relations(&self) -> Result<&Relations> {
        self.1
            .get_or_init(|| Relations::new(self.0))
            .as_ref()
            .map_err(|e| error(e.to_string()))
    }
}

impl Rules<'_> {
    fn select(&self, scope: &Scope, include: &Predicate) -> Result<Rc<[usize]>> {
        let mut ids = Vec::new();
        for h in &self.0.holes {
            if let Origin::Rule { variant, .. } = h.origin {
                if scope.includes(variant) && include(self, &h.origin)? {
                    ids.push(variant);
                }
            }
        }
        if ids.is_empty() {
            return Err(error("schedule matches no rule variant in this scope"));
        }
        ids.sort_unstable();
        Ok(ids.into())
    }
}

impl Theory for Rules<'_> {
    type Goal = Scope;
    type Rule = Statement;
    type Artifact = Clauses;
    type Error = ExportError;

    fn premises(&self, scope: &Scope, step: &Statement) -> Result<Vec<Scope>> {
        match &step.0 {
            Operation::Sequence(n) => Ok(vec![scope.clone(); *n]),
            Operation::Focus(predicate) => {
                Ok(vec![Scope(Some(self.select(scope, predicate.as_ref())?))])
            }
            Operation::Leaf(_) => Ok(Vec::new()),
        }
    }

    fn conclude(&self, scope: &Scope, step: &Statement, children: Vec<Clauses>) -> Result<Clauses> {
        match &step.0 {
            Operation::Leaf(leaf) => Ok(vec![(scope.clone(), leaf.clone())]),
            Operation::Sequence(_) | Operation::Focus(_) => {
                Ok(children.into_iter().flatten().collect())
            }
        }
    }
}

/// Bind the program to this exact export. An empty schedule leaves even the
/// report identical to ordinary automatic planning.
pub fn check(input: &PlannerInput, program: &Program) -> Result<Schedule> {
    let policy =
        replay(&Rules::new(input), &Scope(None), program).map_err(|e| error(e.to_string()))?;
    bind(input, policy)
}

/// Rank complete implementations, not independently priced fragments. Keep
/// the winning derivation and its already materialized formula together.
pub fn search<C: PartialOrd>(
    input: &PlannerInput,
    evidence: &DatasetEvidence,
    profile: Option<&Profile>,
    space: Space,
    alternatives: impl IntoIterator<Item = Program>,
    mut price: impl FnMut(&PhysicalPlan) -> Result<C>,
) -> Result<Option<(Program, PhysicalPlan)>> {
    cq_schedule::select(&Rules::new(input), &Scope(None), alternatives, |policy| {
        let formula = bind(input, policy)?.plan(input, evidence, profile, space)?;
        Ok((price(&formula)?, formula))
    })
    .map_err(|e| error(e.to_string()))
}

fn bind(input: &PlannerInput, clauses: Clauses) -> Result<Schedule> {
    bind_with(input, clauses, |_| Ok(())).map(|(policy, ())| policy)
}

fn bind_with<T>(
    input: &PlannerInput,
    clauses: Clauses,
    specialize: impl FnOnce(&mut Decisions) -> Result<T>,
) -> Result<(Schedule, T)> {
    let rules = Rules::new(input);
    let mut facts = Decisions::new();
    for (scope, leaf) in &clauses {
        if let Action::Assert(assert) = leaf {
            assert(&rules, scope, &mut facts)?;
        }
    }
    let mut edits = Vec::new();
    for (scope, leaf) in clauses {
        if let Action::Edit(prepare) = leaf {
            edits.push(prepare(input, scope.ids(&rules)?, &mut facts)?);
        }
    }
    let residualizer = specialize(&mut facts)?;
    let mut tuning = packages::lower(&mut facts);
    facts.finish()?;
    if !tuning.unrestricted() || !edits.is_empty() {
        tuning
            .input_hash
            .get_or_insert_with(|| input.input_hash.clone());
        tuning.validate(input)?;
    }
    Ok((Schedule { tuning, edits }, residualizer))
}

fn arguments(p: ParseStream) -> syn::Result<TokenStream> {
    if p.peek(syn::token::Paren) {
        let inner;
        syn::parenthesized!(inner in p);
        inner.parse()
    } else {
        Ok(TokenStream::new())
    }
}

fn identifier(name: &str) -> Result<()> {
    let ident = Ident::parse_any.parse_str(name)?;
    if ident != name {
        return Err(error(format!("invalid schedule name `{name}`")));
    }
    Ok(())
}

fn qualified(p: ParseStream) -> syn::Result<String> {
    let mut name = p.call(Ident::parse_any)?.to_string();
    while p.peek(Token![::]) {
        p.parse::<Token![::]>()?;
        name.push_str("::");
        name.push_str(&p.call(Ident::parse_any)?.to_string());
    }
    Ok(name)
}

/// Lexical environment of an operation during elaboration. The parser
/// requests a nominal sort; the operation still checks its own premises.
#[derive(Clone, Copy)]
pub struct Names<'a> {
    library: &'a Library,
    namespace: &'a str,
    parameters: &'a Parameters,
}

pub(super) struct Parameter {
    name: String,
    labels: Vec<String>,
    used: std::cell::Cell<bool>,
}
type Parameters = [Rc<Parameter>];

/// `k <- {a,b}; t` binds one finite response in t. A case can read it
/// many times, including in a nested compiler function. No arm is run
/// during elaboration and independent domains are never multiplied here.
fn parameters<T: 'static>(
    p: ParseStream,
    outer: &Parameters,
    body: impl FnOnce(&Parameters) -> syn::Result<Expression<'static, T, ExportError>>,
) -> syn::Result<Expression<'static, T, ExportError>> {
    let mut scope = std::borrow::Cow::Borrowed(outer);
    let mut declarations = Vec::new();
    while !p.is_empty() {
        let ahead = p.fork();
        let name = qualified(&ahead)?;
        if !ahead.peek(Token![<]) {
            break;
        }
        if scope.iter().any(|v| v.name == name) {
            return Err(p.error(format!("duplicate parameter `{name}`")));
        }
        qualified(p)?;
        p.parse::<Token![<]>()?;
        p.parse::<Token![-]>()?;
        let domain;
        syn::braced!(domain in p);
        let labels: Vec<_> = domain
            .parse_terminated(Ident::parse_any, Token![,])?
            .into_iter()
            .map(|id| id.to_string())
            .collect();
        p.parse::<Token![;]>()?;
        declarations.push(
            Expression::<(), ExportError>::parameter(name.clone(), labels.clone())
                .map_err(|e| domain.error(e))?,
        );
        scope.to_mut().push(Rc::new(Parameter {
            name,
            labels,
            used: false.into(),
        }));
    }
    let result = body(&scope)?;
    if declarations.is_empty() {
        return Ok(result);
    }
    if let Some(v) = scope[outer.len()..].iter().find(|v| !v.used.get()) {
        return Err(p.error(format!("unused parameter `{}`", v.name)));
    }
    Ok(Expression::sequence(declarations)
        .pair(result)
        .then(|(_, x)| Ok(x)))
}

fn cases<T: 'static>(
    p: ParseStream,
    scope: &Parameters,
    arm: impl Fn(ParseStream) -> syn::Result<Expression<'static, T, ExportError>>,
) -> syn::Result<Expression<'static, T, ExportError>> {
    p.parse::<Token![match]>()?;
    let name = qualified(p)?;
    let parameter = scope
        .iter()
        .find(|v| v.name == name)
        .ok_or_else(|| p.error(format!("unbound parameter `{name}`")))?;
    let arms;
    syn::braced!(arms in p);
    let mut branches = BTreeMap::new();
    while !arms.is_empty() {
        let label = arms.call(Ident::parse_any)?.to_string();
        arms.parse::<Token![=>]>()?;
        let body;
        syn::braced!(body in arms);
        if branches.insert(label.clone(), arm(&body)?).is_some() {
            return Err(body.error(format!("repeated arm `{label}`")));
        }
        if !body.is_empty() {
            return Err(body.error("unexpected tokens after match arm"));
        }
        if arms.peek(Token![,]) {
            arms.parse::<Token![,]>()?;
        }
    }
    if branches.len() != parameter.labels.len()
        || !parameter.labels.iter().all(|v| branches.contains_key(v))
    {
        return Err(arms.error(format!(
            "match `{name}` requires exactly {:?}",
            parameter.labels
        )));
    }
    parameter.used.set(true);
    Ok(Expression::cases(name.clone(), branches, move || {
        error(format!("unbound parameter `{name}`"))
    }))
}

impl<'a> Names<'a> {
    /// Resolve one identifier in a larger argument grammar. A bare name
    /// belongs to the operation's package; qualified paths are absolute.
    pub fn resolve<T: 'static>(self, input: ParseStream) -> syn::Result<&'a T> {
        let span = input.span();
        let mut name = qualified(input)?;
        if !self.namespace.is_empty() && !name.contains("::") {
            name = format!("{}::{name}", self.namespace);
        }
        match self.library.0.get(&name) {
            Some(Definition::Constant(value, sort)) => value.downcast_ref::<T>().ok_or_else(|| {
                syn::Error::new(
                    span,
                    format!(
                        "`{name}` has type {sort}, expected {}",
                        std::any::type_name::<T>()
                    ),
                )
            }),
            Some(_) => Err(syn::Error::new(span, format!("`{name}` is not a constant"))),
            None => Err(syn::Error::new(span, format!("unknown constant `{name}`"))),
        }
    }

    pub fn value<T: 'static>(self, args: TokenStream) -> Result<&'a T> {
        Ok((|p: ParseStream| self.resolve::<T>(p)).parse2(args)?)
    }
}

/// Text names resolve only through this application's vocabulary. Extensions
/// can add selectors and operations; replacing an existing word is an error.
#[derive(Default)]
pub struct Library(BTreeMap<String, Definition>);

impl Library {
    fn names<'a>(&'a self, operation: &'a str, parameters: &'a Parameters) -> Names<'a> {
        Names {
            library: self,
            parameters,
            namespace: operation.rsplit_once("::").map_or("", |(prefix, _)| prefix),
        }
    }

    /// The identifier is not forwarded to the compiler. Binding another
    /// name to the same value has the same meaning.
    pub fn constant<T: 'static>(&mut self, name: &str, value: T) -> Result<()> {
        self.register(
            name,
            Definition::Constant(Box::new(value), std::any::type_name::<T>()),
        )
    }

    pub fn define(
        &mut self,
        name: &str,
        make: impl Fn(Names<'_>, TokenStream) -> Result<Statement> + 'static,
    ) -> Result<()> {
        self.register(name, Definition::Rule(Box::new(make)))
    }

    /// Register a property with an optional literal syntax and a projection
    /// on the original input. Both forms contribute ordinary constraints.
    pub fn property(
        &mut self,
        name: &str,
        literal: Option<fn(Names<'_>, TokenStream) -> Result<Statement>>,
        original: Statement,
    ) -> Result<()> {
        if !matches!(original.0, Operation::Leaf(Action::Assert(_))) {
            return Err(error("a projection must produce a constraint"));
        }
        self.register(
            name,
            Definition::Property(
                literal.map(|parse| Box::new(parse) as Box<ParseRule>),
                original,
            ),
        )
    }

    fn register(&mut self, name: &str, word: Definition) -> Result<()> {
        use std::collections::btree_map::Entry;
        identifier(name)?;
        if matches!(name, "match" | "pipeline" | "fn" | "backend" | "original") {
            return Err(error(format!("`{name}` is reserved")));
        }
        match self.0.entry(name.to_owned()) {
            Entry::Vacant(slot) => {
                slot.insert(word);
                Ok(())
            }
            Entry::Occupied(_) => Err(error(format!("duplicate schedule definition `{name}`"))),
        }
    }

    /// Link an entire vocabulary or none of it. Empty prefix imports the
    /// words directly. A nonempty prefix creates a qualified namespace.
    pub fn install(&mut self, prefix: &str, package: Library) -> Result<()> {
        if !prefix.is_empty() {
            identifier(prefix)?;
            if matches!(prefix, "match" | "pipeline" | "fn" | "backend" | "original") {
                return Err(error(format!("`{prefix}` is a reserved namespace")));
            }
        }
        let incoming = if prefix.is_empty() {
            package.0
        } else {
            package
                .0
                .into_iter()
                .map(|(word, op)| (format!("{prefix}::{word}"), op))
                .collect()
        };
        if let Some(name) = incoming.keys().find(|k| self.0.contains_key(*k)) {
            return Err(error(format!("duplicate schedule definition `{name}`")));
        }
        self.0.extend(incoming);
        Ok(())
    }

    pub fn standard() -> Result<Self> {
        let mut lib = packages::core()?;
        lib.install("", packages::serial()?)?;
        lib.install("", packages::parallel()?)?;
        lib.install("", packages::device()?)?;
        Ok(lib)
    }

    pub fn parse(&self, source: &str) -> Result<Program> {
        self.strategy(source)?
            .constrain(Bindings::new())
            .map_err(error)?
            .replay(&Bindings::new())
            .map_err(|e| error(e.to_string()))
    }

    /// Parse once. Each proposal must still pass `check` and the target's
    /// materialization checks. A name alone never licenses a compiler pass.
    pub fn strategy(&self, source: &str) -> Result<Strategy> {
        (|p: ParseStream| self.block(p, 0, &[]))
            .parse_str(source)
            .map_err(Into::into)
    }

    pub(super) fn block(
        &self,
        p: ParseStream,
        depth: usize,
        outer: &Parameters,
    ) -> syn::Result<Strategy> {
        if depth > 64 {
            return Err(p.error("schedule nesting exceeds 64"));
        }
        parameters(p, outer, |scope| self.statements(p, depth, scope))
    }

    fn statements(
        &self,
        p: ParseStream,
        depth: usize,
        scope: &Parameters,
    ) -> syn::Result<Strategy> {
        let mut children = Vec::new();
        while !p.is_empty() {
            if p.peek(Token![match]) {
                children.push(cases(p, scope, |body| self.block(body, depth + 1, scope))?);
                continue;
            }
            let span = p.span();
            let name = qualified(p)?;
            if name == "pipeline" || name == "fn" {
                let chain = self.pass_pipeline(p, name == "fn", scope)?;
                children.push(Expression::generate(move || {
                    Ok(Derivation::leaf(chain.clone()))
                }));
                continue;
            }
            if name == "original" {
                let property = qualified.parse2(arguments(p)?)?;
                let Some(Definition::Property(_, projection)) = self.0.get(&property) else {
                    return Err(syn::Error::new(
                        span,
                        format!("no input projection for `{property}`"),
                    ));
                };
                p.parse::<Token![;]>()?;
                let projection = projection.clone();
                children.push(Expression::generate(move || {
                    Ok(Derivation::leaf(projection.clone()))
                }));
                continue;
            }
            let make = match self.0.get(&name) {
                Some(Definition::Rule(make) | Definition::Property(Some(make), _)) => make,
                Some(Definition::Property(None, _)) => {
                    return Err(syn::Error::new(
                        span,
                        format!("`{name}` has no literal syntax"),
                    ));
                }
                Some(Definition::Constant(..)) => {
                    return Err(syn::Error::new(
                        span,
                        format!("`{name}` is a value, not a statement"),
                    ));
                }
                Some(Definition::Transform(_)) => {
                    return Err(syn::Error::new(
                        span,
                        format!("`{name}` requires a pipeline or function"),
                    ));
                }
                None => {
                    return Err(syn::Error::new(
                        span,
                        format!("unknown schedule statement `{name}`"),
                    ));
                }
            };
            let op = make(self.names(&name, scope), arguments(p)?)
                .map_err(|e| syn::Error::new(span, format!("{name}: {e}")))?;
            children.push(if p.peek(syn::token::Brace) {
                let inner;
                syn::braced!(inner in p);
                if inner.is_empty() {
                    return Err(inner.error("empty schedule scope"));
                }
                self.block(&inner, depth + 1, scope)?
                    .then(move |body| Ok(body.under(op.clone())))
            } else {
                p.parse::<Token![;]>()?;
                Expression::generate(move || Ok(Derivation::leaf(op.clone())))
            });
        }
        Ok(Expression::sequence(children).then(|items| Ok(sequence(items))))
    }

    pub fn compile(&self, input: &PlannerInput, source: &str) -> Result<Schedule> {
        check(input, &self.parse(source)?)
    }
}
