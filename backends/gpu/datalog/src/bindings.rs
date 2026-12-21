//! Checked construction of complete GPU Round invocations before translation.
use crate::union_project::UnionProject;
use cq_datalog_support::ensure;
use cq_lang_datalog_round::{self as round, Hole, HoleInterface, InputSource, Program, storage};
use proc_macro2::TokenStream;
use quote::quote;
use std::collections::{BTreeMap, BTreeSet};
use syn::{Ident, Type};

/// Produce input records with the shared Structures declaration constructor.
/// Statistics demand, when selected, belongs to Structures refinement; native
/// input bindings do not invent publication demands.
pub(crate) fn input_providers(
    program: &Program,
) -> syn::Result<BTreeMap<String, cq_lang_structures::Provider>> {
    let context = &program.context;
    let device = program.storage.device.as_ref()
        .ok_or_else(|| syn::Error::new_spanned(program, "missing device storage records"))?;
    let provider = |source: &storage::Provider,
                    input: &cq_lang_structures::provider::InputSchema,
                    word: &Type,
                    state: &storage::DeviceState| -> syn::Result<cq_lang_structures::Provider> {
        let declaration = device.providers.iter()
            .find(|declaration| declaration.token == source.token)
            .ok_or_else(|| syn::Error::new_spanned(&source.token, "undeclared device input provider"))?;
        let mut instance = declaration.instance();
        instance.input = Some(input.clone());
        instance.radix = Some(cq_lang_structures::provider::RadixAdvice {
            word: word.clone(),
            offset: state.offset.clone(),
            ratio: state.ratio,
            radix_bits: state.radix_bits,
            merge_tile: state.merge_tile_rows,
        });
        instance.ty = source.ty.clone();
        Ok(instance)
    };
    // GPU-FixedPrefix: a subtree view input is its base publication's
    // provider with the view's staged constants as fixed leading values.
    let staged = context.views.iter().any(|view| view.repeats().is_empty())
        .then(|| crate::rule_inputs::Inputs::stage(program)).transpose()?;
    // `logical` is the view read's own schema; `base` the aliased R state,
    // whose leading input columns are the fixed fields' columns and codecs.
    let subtree = |relation: usize, source: &storage::Provider,
                   logical: &cq_lang_structures::provider::InputSchema, base: &storage::DeviceState| {
        let (view, _) = context.view(relation)
            .ok_or_else(|| syn::Error::new_spanned(&source.ty, "subtree input of a non-view relation"))?;
        let values = staged.as_ref().and_then(|inputs| inputs.fixed(&cq_syntax::symbol_name(&view.name)))
            .ok_or_else(|| syn::Error::new_spanned(&view.name, "subtree view has no staged fixed values"))?;
        ensure(
            values.len() + logical.columns.len() == base.input.columns.len()
                && base.input.columns.ends_with(&logical.columns),
            &view.name,
            "subtree view input is not its base's suffix after the fixed prefix",
        )?;
        let mut input = logical.clone();
        input.fixed = values.iter().cloned().zip(base.input.columns.iter().cloned())
            .map(|(value, column)| cq_lang_structures::provider::FixedField { value, column })
            .collect();
        input.key_count = input.columns.len();
        provider(source, &input, &base.word, base)
    };
    let delta_input = |index: usize| -> syn::Result<Option<cq_lang_structures::Provider>> {
        let relation = &context.relations[index];
        let state = &device.relations[index];
        if let Some(base) = crate::storage::direct_base(&program.storage, index) {
            return subtree(index, &relation.providers.delta, &state.input, &device.delta_layouts[base]).map(Some);
        }
        // A filtered view's delta has no canonical layout: its radix advice
        // is its relation-order record's (GPU-ViewHole sorts into it).
        let advice = match relation.providers.canonical {
            Some(canonical) => device.layouts[canonical].clone(),
            None if crate::storage::filtered_view(&program.storage, index) => {
                crate::storage::relation_state(&program.storage, index)?
            }
            None => return Ok(None),
        };
        provider(&relation.providers.delta, &state.input, &state.word, &advice).map(Some)
    };
    // Round layouts are the Storage layouts, index for index.
    let layout_input = |delta: bool, index: usize| {
        let (layouts, states, records) = if delta {
            (&context.delta_layouts, &device.delta_layouts, &program.storage.delta_layouts)
        } else {
            (&context.layouts, &device.layouts, &program.storage.layouts)
        };
        let (layout, state) = (&layouts[index], &states[index]);
        match crate::storage::subtree(&records[index]) {
            Some(base) => subtree(layout.relation, &layout.provider, &state.input, &states[base]),
            None => provider(&layout.provider, &state.input, &state.word, state),
        }
    };
    let mut inputs = BTreeMap::new();
    for (index, relation) in context.relations.iter().enumerate() {
        let Some(delta) = &relation.delta else { continue };
        if let Some(input) = delta_input(index)? {
            inputs.insert(delta.to_string(), input);
        }
    }
    for (delta, layouts) in [(false, &context.layouts), (true, &context.delta_layouts)] {
        for (index, layout) in layouts.iter().enumerate() {
            inputs.insert(layout.name.to_string(), layout_input(delta, index)?);
        }
    }
    for (component, stratum) in context.strata.iter().enumerate() {
        for key in &stratum.keys {
            ensure(
                !key.columns.is_empty(),
                program,
                "GPU Datalog does not support unit-valued existential negation keys",
            )?;
            let state = &device.negations[crate::print::negation(program, component, key)?];
            inputs.insert(key.name.to_string(), provider(&key.provider, &state.input, &state.word, state)?);
        }
        let scans = stratum.seeds.iter().chain(&stratum.steps).filter_map(|rule| rule.scan.as_ref())
            .chain(stratum.view_holes.iter().map(|entry| &entry.scan));
        for scan in scans {
            let input = match scan.source {
                InputSource::Delta(index) => delta_input(index)?.ok_or_else(|| {
                    syn::Error::new_spanned(&scan.binding, "delta scan of a relation without a device delta input")
                })?,
                InputSource::Layout(index) => layout_input(false, index)?,
                InputSource::DeltaLayout(index) => layout_input(true, index)?,
            };
            inputs.insert(scan.binding.to_string(), input);
        }
    }
    // GPU-ViewHole: a view load scans its base's canonical layout.
    for entry in &context.view_loads {
        let InputSource::Layout(index) = entry.scan.source else {
            return Err(syn::Error::new_spanned(&entry.scan.binding, "a view load scans its base's canonical layout"));
        };
        inputs.insert(entry.scan.binding.to_string(), layout_input(false, index)?);
    }
    Ok(inputs)
}

/// The recorded device provider of each component's negative key set, as a
/// `radix_relation` token instance (declared by device storage).
fn key_providers(program: &Program) -> syn::Result<Vec<Vec<round::storage::Provider>>> {
    let device = program
        .storage
        .device
        .as_ref()
        .ok_or_else(|| syn::Error::new_spanned(program, "missing device storage records"))?;
    program
        .context
        .strata
        .iter()
        .enumerate()
        .map(|(component, stratum)| {
            stratum
                .keys
                .iter()
                .map(|key| {
                    let state = &device.negations[crate::print::negation(program, component, key)?];
                    Ok(round::storage::Provider {
                        token: state.token.clone(),
                        ty: state.provider.clone(),
                    })
                })
                .collect()
        })
        .collect()
}

/// Each input carries its Storage token, declared GPU facts and physical schema.
fn packet(
    hole: &Hole,
    inputs: &BTreeMap<String, cq_lang_structures::Provider>,
    providers: &[cq_lang_structures::Declaration],
) -> TokenStream {
    let declared = hole
        .cq
        .declarations
        .iter()
        .map(|declaration| declaration.name.to_string())
        .collect::<BTreeSet<_>>();
    let inputs = inputs
        .iter()
        .filter(|(name, _)| declared.contains(*name))
        .collect::<Vec<_>>();
    let providers = providers.iter().filter(|declaration| {
        inputs
            .iter()
            .any(|(_, provider)| provider.token == declaration.token)
    });
    let bindings = inputs.iter().map(|(name, provider)| {
        let name = Ident::new(name, proc_macro2::Span::call_site());
        quote!(#name => #provider;)
    });
    quote!(providers { #(#providers)* } #(#bindings)*)
}

/// A publication is a barrier even when it does not publish the current head:
/// a replay may still read one of the full or delta hosts it replaces. Keep
/// the same cut of the checked schedule for both planning and printing.
pub(crate) struct Epoch<'a> {
    pub rules: Vec<usize>,
    pub publications: Vec<&'a round::Publication>,
}

pub(crate) fn epochs<'a>(
    stratum: &'a round::Stratum,
    schedule: &round::schedule::StratumSchedule,
    phase: &str,
) -> Vec<Epoch<'a>> {
    let after: BTreeMap<_, _> = schedule.publication.iter()
        .filter(|placement| placement.phase == phase)
        .map(|placement| (placement.relation, placement.wave))
        .collect();
    let mut epochs = Vec::new();
    let mut rules = Vec::new();
    for (global, wave) in schedule.waves.iter().enumerate().filter(|(_, wave)| wave.phase == phase) {
        rules.extend_from_slice(&wave.holes);
        let publications: Vec<_> = stratum.publication.iter()
            .filter(|p| after.get(&p.relation) == Some(&global))
            .collect();
        if !publications.is_empty() {
            epochs.push(Epoch { rules: std::mem::take(&mut rules), publications });
        }
    }
    let publications: Vec<_> = stratum.publication.iter()
        .filter(|p| !after.contains_key(&p.relation)).collect();
    if !rules.is_empty() || !publications.is_empty() {
        epochs.push(Epoch { rules, publications });
    }
    epochs
}

/// Formal rule GPU-ReplayProof: a private terminal may be validated at the
/// epoch cut and, on a shortfall, the whole hole re-run against the same
/// input generation. The proof is relative to the strict rule-scalar
/// placement check (`rule_inputs`), which every compiled hole passed: its
/// scalars are row and `let` bindings, closed places staged once before the
/// first stratum (immutable snapshots), literals, primitive operators, casts
/// and methods resolved to `::core::primitive`, and the `DeviceWords` codec
/// on a staged handle. Rerunning such a hole equals one execution:
/// - staged snapshots and primitive operations are pure (division by zero
///   traps in every attempt alike);
/// - `dec_*` reads permanent dictionary slots of valid input codes;
/// - `intern_*` is idempotent: one permanent slot per word for the
///   dictionary's lifetime. A failed attempt evaluates the same or a subset
///   of the successful attempt's rows, so it adds no word and cannot exhaust
///   the dictionary earlier;
/// - `lookup_*` may observe a concurrent intern (MISSING becomes present).
///   Its result is admitted as a relational key, an argument of a positive
///   or negated atom (directly or through a `let`): a word absent from the
///   read snapshots matches no snapshot code in either outcome. A `let`
///   binder that a positive atom joins on is pinned to a snapshot code,
///   interned before the epoch, and is then an ordinary value. An unpinned
///   lookup is never computed with, compared, decoded or published.
/// Codec event counters (decodes, lookups, misses, interns) are attempt-level
/// diagnostics; dictionary occupancy, inserts and exhaustion are not changed
/// by a replay. Blocks, generators, aggregates, extensions, opaque calls and
/// unresolved methods are rejected.
pub(crate) fn replay_safe(cq: &round::cq::Program) -> bool {
    use cq_syntax::{Capture, constraint::Term, rust};
    use round::cq::BodyItem;
    use syn::Expr;
    #[derive(Clone, Copy, PartialEq, Eq)]
    enum Value { Pure, Lookup }
    struct Scope { bound: BTreeSet<String>, lookups: BTreeSet<String> }
    impl Scope {
        fn variable(&self, e: &Expr) -> Option<Value> {
            let name = cq_syntax::symbol_name(rust::variable(e)?);
            self.bound.contains(&name)
                .then(|| if self.lookups.contains(&name) { Value::Lookup } else { Value::Pure })
        }
        // The staged-place rule of `rule_inputs`: an unbound name or a field
        // chain on one, with no attributes.
        fn external(&self, e: &Expr) -> bool {
            match e {
                Expr::Field(f) if f.attrs.is_empty() => self.external(&f.base),
                Expr::Path(p) if p.attrs.is_empty() => rust::variable(e)
                    .is_some_and(|id| !self.bound.contains(&cq_syntax::symbol_name(id))),
                _ => false,
            }
        }
        fn pure(&self, e: &Expr) -> bool { self.value(e) == Some(Value::Pure) }
        fn value(&self, e: &Expr) -> Option<Value> {
            if let Some(value) = self.variable(e) { return Some(value); }
            if self.external(e) { return Some(Value::Pure); }
            match e {
                Expr::Paren(p) if p.attrs.is_empty() => self.value(&p.expr),
                Expr::Group(g) if g.attrs.is_empty() => self.value(&g.expr),
                Expr::Lit(l) if l.attrs.is_empty() => Some(Value::Pure),
                Expr::Infer(_) => Some(Value::Pure),
                Expr::Tuple(t) if t.attrs.is_empty() && t.elems.is_empty() => Some(Value::Pure),
                // One dereference of a row binding is a projection.
                Expr::Unary(u) if u.attrs.is_empty() && matches!(u.op, syn::UnOp::Deref(_)) =>
                    self.variable(rust::unparen(&u.expr)),
                Expr::Unary(u) if u.attrs.is_empty() && matches!(u.op, syn::UnOp::Neg(_) | syn::UnOp::Not(_)) =>
                    self.pure(&u.expr).then_some(Value::Pure),
                Expr::Cast(c) if c.attrs.is_empty() => self.pure(&c.expr).then_some(Value::Pure),
                Expr::Binary(b) if b.attrs.is_empty() => {
                    use syn::BinOp::*;
                    (matches!(b.op, Add(_) | Sub(_) | Mul(_) | Div(_) | Rem(_) | And(_) | Or(_) |
                        BitXor(_) | BitAnd(_) | BitOr(_) | Shl(_) | Shr(_) | Eq(_) | Lt(_) | Le(_) |
                        Ne(_) | Ge(_) | Gt(_)) && self.pure(&b.left) && self.pure(&b.right))
                        .then_some(Value::Pure)
                }
                Expr::MethodCall(m) if m.attrs.is_empty() && m.turbofish.is_none() && m.args.len() == 1 => {
                    let name = m.method.to_string();
                    if crate::rule_inputs::WORD_METHODS.iter().any(|(method, ..)| *method == name) {
                        (self.external(&m.receiver) && self.pure(&m.args[0])).then_some(
                            if name.starts_with("lookup_") { Value::Lookup } else { Value::Pure })
                    } else {
                        (crate::rule_inputs::PRIMITIVE_METHODS.contains(&name.as_str())
                            && self.pure(&m.receiver) && self.pure(&m.args[0])).then_some(Value::Pure)
                    }
                }
                _ => None,
            }
        }
        fn bind(&mut self, binding: &cq_syntax::Let) -> bool {
            let syn::Pat::Ident(pattern) = &binding.pattern else { return false };
            if pattern.by_ref.is_some() || pattern.subpat.is_some() { return false; }
            let Some(value) = self.value(&binding.expression) else { return false };
            let name = cq_syntax::symbol_name(&pattern.ident);
            if value == Value::Lookup { self.lookups.insert(name.clone()); } else { self.lookups.remove(&name); }
            self.bound.insert(name);
            true
        }
    }
    let mut scope = Scope { bound: BTreeSet::new(), lookups: BTreeSet::new() };
    for capture in &cq.query.captures.items {
        let Capture::Let(binding) = capture else { return false };
        if !scope.bind(binding) { return false; }
    }
    for item in &cq.query.body {
        let checked = match item {
            // A positive atom reads a snapshot published before the epoch, so
            // a lookup binder it joins on is pinned to a code interned before
            // the epoch: every surviving row sees the same code in any attempt.
            BodyItem::Positive { atom } => atom.args.iter().all(|arg| {
                match rust::variable(arg) {
                    Some(id) if scope.variable(arg).is_none() => {
                        scope.bound.insert(cq_syntax::symbol_name(id));
                        true
                    }
                    Some(id) => {
                        scope.lookups.remove(&cq_syntax::symbol_name(id));
                        true
                    }
                    None => scope.value(arg).is_some(),
                }
            }),
            BodyItem::Negation(n) => n.atom.args.iter().all(|arg| scope.value(arg).is_some()),
            BodyItem::Constraint(c) => c.terms().into_iter().all(|term| match term {
                Term::Variable(v) => scope.bound.contains(&cq_syntax::symbol_name(v))
                    && !scope.lookups.contains(&cq_syntax::symbol_name(v)),
                Term::Literal(e) => scope.pure(e),
                Term::Closed(e) => scope.pure(e),
            }),
            BodyItem::Equality(eq) => {
                let right = match &eq.right {
                    cq_syntax::EqualityValue::Variable(v) => {
                        let name = cq_syntax::symbol_name(v);
                        scope.bound.contains(&name) && !scope.lookups.contains(&name)
                    }
                    cq_syntax::EqualityValue::Literal(e) => scope.pure(e),
                };
                let left = cq_syntax::symbol_name(&eq.left);
                let checked = right && !scope.lookups.contains(&left);
                scope.bound.insert(left);
                checked
            }
            BodyItem::Filter(f) => scope.pure(&f.condition),
            BodyItem::Let(binding) => scope.bind(binding),
            _ => false,
        };
        if !checked { return false; }
    }
    cq.query.head.args.iter().all(|arg| scope.pure(arg))
}

/// Grouped-head (shared cursor) eligibility keeps its original syntactic
/// proof: ordinary relational expressions over the checked snapshot, not
/// captures, calls, blocks or constraints.
pub(crate) fn head_replay_safe(cq: &round::cq::Program) -> bool {
    replay_safe_for(cq, false)
}

/// A bounded private lease can rerun a pure relational constraint inline.
/// This does not grant ordinary grouped-head eligibility.
pub(crate) fn set_replay_safe(cq: &round::cq::Program) -> bool {
    replay_safe_for(cq, true)
}

fn replay_safe_for(cq: &round::cq::Program, inline_guards: bool) -> bool {
    fn scalar(expr: &syn::Expr, bound: &BTreeSet<String>) -> bool {
        use syn::Expr;
        match expr {
            Expr::Path(path) => path.path.get_ident()
                .is_some_and(|name| bound.contains(&cq_syntax::symbol_name(name))),
            Expr::Lit(_) | Expr::Infer(_) => true,
            Expr::Paren(expr) => scalar(&expr.expr, bound),
            Expr::Group(expr) => scalar(&expr.expr, bound),
            Expr::Cast(expr) => scalar(&expr.expr, bound),
            Expr::Unary(expr) => scalar(&expr.expr, bound),
            Expr::Binary(expr) => {
                use syn::BinOp::*;
                matches!(expr.op, Add(_) | Sub(_) | Mul(_) | Div(_) | Rem(_) | And(_) | Or(_) |
                    BitXor(_) | BitAnd(_) | BitOr(_) | Shl(_) | Shr(_) | Eq(_) | Lt(_) | Le(_) |
                    Ne(_) | Ge(_) | Gt(_)) && scalar(&expr.left, bound) && scalar(&expr.right, bound)
            }
            _ => false,
        }
    }
    use round::cq::BodyItem;
    if !cq.query.captures.items.is_empty() || (!inline_guards && crate::print::reads_environment(cq)) {
        return false;
    }
    let mut bound = BTreeSet::new();
    for item in &cq.query.body {
        match item {
            BodyItem::Positive { atom } => {
                if !atom.args.iter().all(|arg| cq_syntax::rust::variable(arg).is_some() || scalar(arg, &bound)) {
                    return false;
                }
                bound.extend(atom.args.iter().filter_map(cq_syntax::rust::variable).map(cq_syntax::symbol_name));
            }
            BodyItem::Negation(n) if n.atom.args.iter().all(|arg| scalar(arg, &bound)) => {}
            BodyItem::Constraint(c) if inline_guards && c.terms().into_iter().all(|term| {
                use cq_syntax::constraint::Term;
                match term {
                    Term::Variable(v) => bound.contains(&cq_syntax::symbol_name(v)),
                    Term::Literal(_) => true, // checked CQ relational literal
                    Term::Closed(_) => false,
                }
            }) => {}
            BodyItem::Filter(f) if scalar(&f.condition, &bound) => {}
            _ => return false,
        }
    }
    cq.query.head.args.iter().all(|arg| scalar(arg, &bound))
}

// Both selection and replay use occurrence order, never source rule order.
// Keep empty publication cuts: later group identities include the cut index.
pub(crate) fn rule_epochs(program: &Program) -> impl Iterator<Item = (
    (usize, &'static str, usize), &[round::RuleHole], Vec<usize>,
)> {
    program.context.strata.iter().zip(&program.schedule.strata).enumerate()
        .flat_map(|(s, (stratum, schedule))| {
            [(round::schedule::SEED, &stratum.seeds), (round::schedule::STEP, &stratum.steps)]
                .into_iter().flat_map(move |(phase, rules)| {
                    epochs(stratum, schedule, phase).into_iter().enumerate()
                        .map(move |(point, epoch)| ((s, phase, point), rules.as_slice(), epoch.rules))
                })
        })
}

/// Membership is all-or-none for a head in a phase. In particular an earlier
/// epoch cannot contribute even a legacy batch to a replayed head.
fn eligible_heads(program: &Program) -> Vec<Vec<usize>> {
    let mut eligible = Vec::new();
    for (stratum, schedule) in program.context.strata.iter().zip(&program.schedule.strata) {
        for (phase, rules) in [(round::schedule::SEED, &stratum.seeds), (round::schedule::STEP, &stratum.steps)] {
            let mut members = BTreeMap::<usize, Vec<usize>>::new();
            for rule in rules {
                members.entry(rule.head).or_default().push(rule.hole);
            }
            for epoch in epochs(stratum, schedule, phase) {
                for publication in epoch.publications {
                    let Some(holes) = members.remove(&publication.relation) else { continue };
                    let local = epoch.rules.iter().filter(|&&i| rules[i].head == publication.relation).count();
                    if local == holes.len() && holes.iter().all(|&i| head_replay_safe(&program.holes[i].cq)) {
                        eligible.push(holes);
                    }
                }
            }
        }
    }
    eligible
}

/// Attribute a key producer to a rule that probes that exact checked key,
/// rather than an arbitrary rule over the same negative relation.
pub(crate) fn hole_origins(program: &Program) -> Vec<Option<&round::RuleHole>> {
    let mut origins = vec![None; program.holes.len()];
    for stratum in &program.context.strata {
        let keys: BTreeMap<_, _> = stratum.keys.iter().map(|k| (&k.name, k.hole)).collect();
        for rule in stratum.seeds.iter().chain(&stratum.steps) {
            origins[rule.hole] = Some(rule);
            for item in &program.holes[rule.hole].cq.query.body {
                if let round::cq::BodyItem::Negation(negative) = item
                    && let Some(&hole) = keys.get(&negative.atom.relation)
                {
                    origins[hole].get_or_insert(rule);
                }
            }
        }
    }
    origins
}

pub(crate) fn source_label(program: &Program, rule: &round::RuleHole) -> syn::LitStr {
    use quote::ToTokens;
    let (label, phase, original) = rule_version(program, rule);
    syn::LitStr::new(&format!("rule `{label}@{phase}`: `{}`", original.to_token_stream()), label.span())
}

/// The authored label, delta phase (`seed` or the delta position) and
/// authored rule of a rule hole's Seminaive variant.
pub(crate) fn rule_version<'a>(program: &'a Program, rule: &round::RuleHole) -> (&'a Ident, String, &'a round::cq::Query) {
    let incr = &program.storage.seminaive;
    let variant = &incr.variants[rule.variant];
    let source = &incr.strata.source;
    let query = &source.rules[variant.rule];
    let certificate = source.invariants.iter().find(|cert|
        cert.rule == variant.rule || cert.helper == query.head.relation);
    let (id, original) = certificate.map_or((variant.rule, query), |cert| (cert.rule, &cert.source));
    let label = source.labels[id].as_ref().unwrap_or(&original.head.relation);
    let phase = variant.delta.map_or_else(|| "seed".to_owned(), |d| d.to_string());
    (label, phase, original)
}

fn arena_argument(head: bool) -> TokenStream {
    if head { quote!(head; &mut *__cq_gpu_arena) } else { quote!(&mut *__cq_gpu_arena) }
}

// MaterializationPlan.epoch_support: a scheduled occurrence belongs to
// one group. Ordinary and projected union are singletons; a shared group
// is identified by its first scheduled member and cut, within one epoch.
// The arena is orthogonal: it determines admission, not enumeration.
enum Evaluation {
    Ordinary,
    Shared { leader: usize, depth: usize },
    Union(UnionProject),
}

impl quote::ToTokens for Evaluation {
    fn to_tokens(&self, out: &mut TokenStream) {
        match self {
            Self::Ordinary => {}
            Self::Shared { leader, depth } => out.extend(quote!(round_shared(#leader,#depth);)),
            Self::Union(plan) => plan.to_tokens(out),
        }
    }
}

pub(crate) struct Terminal {
    evaluation: Evaluation,
    pub(crate) arena: TokenStream,
}

impl Terminal {
    pub(crate) fn union(&self) -> Option<&UnionProject> {
        match &self.evaluation {
            Evaluation::Union(plan) => Some(plan),
            _ => None,
        }
    }
}

impl syn::parse::Parse for Terminal {
    fn parse(input: syn::parse::ParseStream<'_>) -> syn::Result<Self> {
        let evaluation = if input.peek(Ident) {
            let name: Ident = input.fork().parse()?;
            if name == "round_shared" {
                input.parse::<Ident>()?;
                let args;
                syn::parenthesized!(args in input);
                let leader = args.parse::<syn::LitInt>()?.base10_parse()?;
                args.parse::<syn::Token![,]>()?;
                let depth = args.parse::<syn::LitInt>()?.base10_parse()?;
                if !args.is_empty() { return Err(args.error("unexpected SharedJoinPrefix fields")); }
                input.parse::<syn::Token![;]>()?;
                Evaluation::Shared { leader, depth }
            } else if name == "union_project" {
                input.parse::<Ident>()?;
                let args;
                syn::parenthesized!(args in input);
                let plan = args.parse()?;
                if !args.is_empty() { return Err(args.error("unexpected UnionProject operands")); }
                input.parse::<syn::Token![;]>()?;
                Evaluation::Union(plan)
            } else {
                Evaluation::Ordinary
            }
        } else {
            Evaluation::Ordinary
        };
        Ok(Self { evaluation, arena: input.parse()? })
    }
}

#[cfg(test)]
pub(crate) fn head_argument(hole: &Hole) -> bool {
    hole.pipeline.passes.last().is_some_and(|pass| {
        syn::parse2::<Terminal>(pass.arguments.clone())
            .is_ok_and(|t| t.arena.to_string() == arena_argument(true).to_string())
    })
}

/// Record the invocation owner by ordinal, independent of the invoked macro's name.
/// With `head_cursor`, `legacy("rule@delta", ...)` excludes the entire head
/// in that version's phase before a terminal ABI is recorded.
/// Standalone entry: checks the source and target Round contracts and their
/// correspondence itself.
pub fn compile_with(source: &Program, arguments: TokenStream) -> syn::Result<Program> {
    compile(source, arguments, true)
}

/// The `cq_stage::rewrite` body of [`compile_with`]. The stage runner checks
/// the source and target Round contracts and their correspondence exactly once;
/// this body checks only the target-owned facts (DL-Device, DL-DeviceBindings).
pub fn rewrite(source: &Program, arguments: TokenStream) -> syn::Result<Program> {
    compile(source, arguments, false)
}

fn compile(source: &Program, arguments: TokenStream, standalone: bool) -> syn::Result<Program> {
     enum Binding {
         Index(usize),
         Path(syn::Path),
     }
     struct Owner {
         pass: Binding,
        head_cursor: bool,
        legacy: BTreeMap<String, (proc_macro2::Span, bool)>,
    }
    impl syn::parse::Parse for Owner {
        fn parse(input: syn::parse::ParseStream<'_>) -> syn::Result<Self> {
            let name: Ident = input.parse()?;
            if name != "binding" {
                return Err(syn::Error::new_spanned(
                    name,
                    "expected binding = invocation_index",
                ));
            }
            input.parse::<syn::Token![=]>()?;
             let owner = if input.peek(syn::LitInt) {
                 Binding::Index(input.parse::<syn::LitInt>()?.base10_parse()?)
             } else {
                 Binding::Path(input.parse()?)
             };
            let head_cursor = !input.is_empty();
            let mut legacy = BTreeMap::new();
            if head_cursor {
                input.parse::<syn::Token![,]>()?;
                let flag: Ident = input.parse()?;
                ensure(flag == "head_cursor", &flag, "expected head_cursor")?;
            }
            if !input.is_empty() {
                input.parse::<syn::Token![,]>()?;
                let flag: Ident = input.parse()?;
                ensure(flag == "legacy", &flag, "expected legacy(\"rule@delta\", ...)")?;
                let labels;
                syn::parenthesized!(labels in input);
                for label in labels.parse_terminated(|input| input.parse::<syn::LitStr>(), syn::Token![,])? {
                    let previous = legacy.insert(label.value(), (label.span(), false));
                    ensure(previous.is_none(), &label, "duplicate legacy rule version")?;
                }
            }
            Ok(Self { pass: owner, head_cursor, legacy })
        }
    }
    let Owner { pass: owner, head_cursor, mut legacy } = syn::parse2(arguments)?;
    if standalone {
        round::contract::check(source)?;
    }
    crate::storage::check_device(&source.storage)?;
    let mut target = source.clone();
    let inputs = input_providers(&target)?;
    let mut union_projects = crate::union_project::plans(&target, &inputs);
    let mut excluded = BTreeSet::new();
    if !legacy.is_empty() {
        for stratum in &source.context.strata {
            for rule in stratum.seeds.iter().chain(&stratum.steps) {
                let label = crate::print::version_label(source, rule.variant, rule.head);
                if let Some((_, matched)) = legacy.get_mut(&label) {
                    *matched = true;
                    excluded.insert(rule.hole);
                }
            }
        }
        if let Some((label, (span, _))) = legacy.iter().find(|(_, (_, matched))| !*matched) {
            return Err(syn::Error::new(*span, format!("legacy exclusion `{label}` names no rule version")));
        }
    }
    let selected: BTreeSet<_> = if head_cursor && std::env::var_os("CQ_EXPANSION_COUNTERS").is_none() {
        eligible_heads(source).into_iter()
            .filter(|head| !head.iter().any(|hole| excluded.contains(hole)))
            .flatten()
            .collect()
    } else {
        BTreeSet::new()
    };
    let symbols = crate::storage::Symbols::from_program(&source.storage)?;
    excluded.extend(union_projects.keys().copied());
    let shared = crate::shared::plan(source, &excluded, &symbols);
     for (i, hole) in target.holes.iter_mut().enumerate() {
         // Resolve against this hole, not the fallback queue: a local IR
         // excursion may have inserted any number of invocations.
         let owner = match &owner {
             Binding::Index(index) => *index,
             Binding::Path(path) => {
                 let mut matches = hole.pipeline.passes.iter().enumerate()
                     .filter(|(_, pass)| pass.path == *path);
                 let (index, _) = matches.next().ok_or_else(|| {
                     syn::Error::new_spanned(path, "binding path absent from hole route")
                 })?;
                 ensure(matches.next().is_none(), path, "ambiguous binding path in hole route")?;
                 index
             }
         };
         ensure(
             hole.interface == HoleInterface::Batch,
            &*hole,
            "GPU Datalog requires batch holes",
        )?;
        ensure(
            owner > hole.lower && owner < hole.pipeline.passes.len().saturating_sub(1),
            &*hole,
            "binding owner must follow lowering and precede the terminal",
        )?;
        ensure(
            hole.binding.is_none() && hole.pipeline.passes[owner].arguments.is_empty(),
            &*hole,
            "binding invocation already has arguments or an owner",
        )?;
        let bindings = packet(
            hole,
            &inputs,
            &target
                .storage
                .device
                .as_ref()
                .expect("checked device records")
                .providers,
        );
        hole.binding = Some(owner);
        hole.pipeline.passes[owner].arguments = bindings;
        let terminal = hole.pipeline.passes.last_mut().expect("checked terminal");
        ensure(
            terminal.arguments.is_empty(),
            &terminal.path,
            "GPU batch terminal already has arguments",
        )?;
        let evaluation = if let Some(plan) = union_projects.remove(&i) {
            Evaluation::Union(plan)
        } else if let Some(&(leader, depth)) = shared.get(&i) {
            Evaluation::Shared { leader, depth }
        } else {
            Evaluation::Ordinary
        };
        let arena = arena_argument(selected.contains(&i));
        terminal.arguments = quote!(#evaluation #arena);
    }
    if standalone {
        round::check_rewrite(source, &target)?;
    }
    check(&target)?;
    Ok(target)
}

/// Formal rule DL-DeviceBindings: negative key sets use their recorded device
/// providers, the declared owner contains exactly the input-layout packet and
/// the terminal contains its complete arena argument.
pub fn check(program: &Program) -> syn::Result<()> {
    checked(program).map(drop)
}

pub(crate) struct Checked {
    pub(crate) terminals: Vec<Terminal>,
    pub(crate) heads: BTreeSet<usize>,
    pub(crate) shared: crate::shared::Phases,
}

pub(crate) fn checked(program: &Program) -> syn::Result<Checked> {
    for (stratum, providers) in program.context.strata.iter().zip(key_providers(program)?) {
        for (key, provider) in stratum.keys.iter().zip(providers) {
            ensure(
                key.provider == provider && key.hasher == round::storage::Hasher::None,
                key,
                "GPU key set differs from its recorded device provider",
            )?;
        }
    }
    let inputs = input_providers(program)?;
    let union_projects = crate::union_project::plans(program, &inputs);
    let mut heads = BTreeSet::new();
    let mut shared = BTreeMap::new();
    let mut terminals = Vec::with_capacity(program.holes.len());
    let head_arena = arena_argument(true).to_string();
    let ordinary_arena = arena_argument(false).to_string();
    for (i, hole) in program.holes.iter().enumerate() {
        let owner = hole
            .binding
            .ok_or_else(|| syn::Error::new_spanned(hole, "missing GPU binding invocation owner"))?;
        let invocation = hole.pipeline.passes.get(owner).ok_or_else(|| {
            syn::Error::new_spanned(hole, "GPU binding invocation owner is out of bounds")
        })?;
        ensure(
            owner > hole.lower && owner < hole.pipeline.passes.len().saturating_sub(1),
            hole,
            "GPU binding invocation owner is outside the Structures pipeline",
        )?;
        ensure(
            invocation.arguments.to_string()
                == packet(
                    hole,
                    &inputs,
                    &program
                        .storage
                        .device
                        .as_ref()
                        .expect("checked device records")
                        .providers,
                )
                .to_string(),
            hole,
            "GPU binding invocation differs from its declared inputs",
        )?;
        let pass = hole.pipeline.passes.last().expect("checked binding precedes terminal");
        let terminal: Terminal = syn::parse2(pass.arguments.clone())?;
        let arena = terminal.arena.to_string();
        ensure(
            terminal.union() == union_projects.get(&i) && (arena == head_arena || arena == ordinary_arena),
            hole,
            "GPU batch invocation differs from its recorded arena argument or incompatible SharedJoinPrefix/UnionProject certificate",
        )?;
        if arena == head_arena { heads.insert(i); }
        if let Evaluation::Shared { leader, depth } = terminal.evaluation {
            shared.insert(i, (leader, depth));
        }
        terminals.push(terminal);
    }
    if !heads.is_empty() {
        let mut valid = BTreeSet::new();
        if std::env::var_os("CQ_EXPANSION_COUNTERS").is_none() {
            for head in eligible_heads(program) {
                if head.iter().all(|hole| heads.contains(hole)) {
                    valid.extend(head);
                }
            }
        }
        ensure(valid == heads, program, "head arena argument requires a complete replay-safe head in one publication epoch")?;
    }
    Ok(Checked { terminals, heads, shared: crate::shared::check(program, shared)? })
}
