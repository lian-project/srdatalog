//! Record complete CQ holes, immutable round contexts, and their invocation queues.
use cq_datalog_support::{Fresh, columns, ensure, equalities, filters};
use cq_lang_datalog_round::cq::BodyItem;
pub use cq_lang_datalog_round::demands;
use cq_lang_datalog_round::{self as round, *};
use cq_lang_datalog_storage as storage;
use cq_syntax::symbol_name;
use proc_macro2::TokenStream;
use quote::{ToTokens, quote};
use syn::Ident;

pub fn cq_defaults() -> cq_pipeline::Configuration {
    syn::parse_quote!(pipeline {
        plan = ::mini_linq::passes::plan;
        ix = ::mini_linq::passes::index_demands;
        lower = ::mini_linq::passes::lower;
        select = ::mini_linq::passes::select;
        represent = ::mini_linq::passes::represent;
        stage = ::mini_linq::passes::vectorize;
        sequence = ::mini_linq::passes::sequence;
        grade = ::mini_linq::passes::sequential;
        print = ::mini_linq::passes::translate_pull;
    })
}
/// Resolve authored CQ phases over the fact-aware Datalog defaults.
pub fn resolve_cq(configuration: cq_pipeline::Configuration) -> syn::Result<cq_stage::Pipeline> {
    configuration.resolve(cq_defaults())
}
pub fn default_pipeline() -> cq_stage::Pipeline {
    resolve_cq(cq_pipeline::Configuration::default()).expect("complete CQ defaults")
}
pub fn compile(source: &storage::Program) -> syn::Result<Program> {
    compile_with(source, TokenStream::new())
}

/// A complete queue with its named CQ roles, not a patch to another queue.
#[derive(Clone)]
struct Route {
    pipeline: cq_stage::Pipeline,
    lower: usize,
    plan: Option<usize>,
}

impl Route {
    fn resolve(configuration: cq_pipeline::Configuration) -> syn::Result<Self> {
        // CQ resolution orders surface passes, plan, ix, then lower.
        let plan = configuration.surface.len();
        Ok(Self {
            pipeline: resolve_cq(configuration)?,
            lower: plan + 2,
            plan: Some(plan),
        })
    }

    fn check(&self, terminals: &TerminalRegistry) -> syn::Result<HoleInterface> {
        let interface = terminals.interface(&self.pipeline)?;
        let lower = self.pipeline.passes.get(self.lower).ok_or_else(|| {
            syn::Error::new_spanned(&self.pipeline, "lower invocation ordinal is out of range")
        })?;
        // Only checked, per-hole facts may enter this invocation.
        let authored: cq_stage::Context = syn::parse2(lower.arguments.clone())?;
        ensure(
            authored.is_empty(),
            lower,
            "fork derives lower facts; do not author a separate lower fact packet",
        )?;
        ensure(
            self.plan.is_none_or(|plan| plan < self.lower),
            &self.pipeline,
            "planning invocation must precede lowering",
        )?;
        Ok(interface)
    }

    /// Formal rule DL-PlanningOwner: advice belongs only to this hole's planning invocation.
    fn hole(
        mut self,
        cq: round::cq::Program,
        interface: HoleInterface,
        planning: Option<Planning>,
    ) -> syn::Result<Hole> {
        if planning.as_ref().is_some_and(|p| p.authored || p.known.is_some()) {
            let plan = self.plan.ok_or_else(|| {
                syn::Error::new_spanned(
                    &self.pipeline,
                    "authored Datalog order requires a recorded planning invocation: plan = <ordinal>",
                )
            })?;
            ensure(
                self.pipeline.passes[plan].arguments.is_empty(),
                &self.pipeline.passes[plan],
                "authored Datalog order conflicts with planning invocation arguments",
            )?;
        }
        let facts = cq_stage::Context {
            consumer_canonical: true,
        };
        self.pipeline.passes[self.lower].arguments = facts.to_token_stream();
        Ok(Hole {
            answer: round::answer_ownership(&cq, interface),
            cq,
            pipeline: self.pipeline,
            interface,
            facts,
            lower: self.lower,
            plan: self.plan,
            planning,
            binding: None,
        })
    }
}

struct Arguments {
    cq: Route,
    routes: std::collections::BTreeMap<usize, Route>,
    terminals: TerminalRegistry,
    timing: Ident,
    shared_demand: Option<Vec<Vec<round::SharedDemand>>>,
}
impl syn::parse::Parse for Arguments {
    fn parse(input: syn::parse::ParseStream<'_>) -> syn::Result<Self> {
        let mut pipeline = None;
        let mut routes = None;
        let mut terminals = None;
        let mut timing = None;
        let mut lower = None;
        let mut plan = None;
        let mut shared_demand = None;
        while !input.is_empty() {
            let name: Ident = input.parse()?;
            input.parse::<syn::Token![=]>()?;
            if name == "cq" && pipeline.is_none() {
                pipeline = Some(input.parse()?);
            } else if name == "routes" && routes.is_none() {
                let entries;
                syn::bracketed!(entries in input);
                let mut by_variant = std::collections::BTreeMap::new();
                while !entries.is_empty() {
                    let index: syn::LitInt = entries.parse()?;
                    entries.parse::<syn::Token![=>]>()?;
                    let route = Route::resolve(entries.parse()?)?;
                    if by_variant.insert(index.base10_parse()?, route).is_some() {
                        return Err(syn::Error::new_spanned(index, "duplicate variant route"));
                    }
                    if !entries.is_empty() {
                        entries.parse::<syn::Token![,]>()?;
                    }
                }
                routes = Some(by_variant);
            } else if name == "timing" && timing.is_none() {
                timing = Some(input.parse()?);
            } else if name == "terminals" && terminals.is_none() {
                terminals = Some(input.parse()?);
            } else if name == "lower" && lower.is_none() {
                lower = Some(input.parse::<syn::LitInt>()?.base10_parse()?);
            } else if name == "plan" && plan.is_none() {
                plan = Some(input.parse::<syn::LitInt>()?.base10_parse()?);
            } else if name == "shared_demand" && shared_demand.is_none() {
                let strata;
                syn::bracketed!(strata in input);
                shared_demand = Some(
                    strata.parse_terminated(
                        |input| {
                            let demands;
                            syn::bracketed!(demands in input);
                            Ok(demands
                                .parse_terminated(syn::parse::Parse::parse, syn::Token![,])?
                                .into_iter()
                                .collect())
                        },
                        syn::Token![,],
                    )?.into_iter().collect(),
                );
            } else {
                return Err(syn::Error::new_spanned(
                    name,
                    "unknown or duplicate fork argument",
                ));
            }
            input.parse::<syn::Token![;]>()?;
        }
        let cq = Route {
            plan: plan.or_else(|| pipeline.is_none().then_some(0)),
            lower: lower.or_else(|| pipeline.is_none().then_some(2)).ok_or_else(|| {
                input.error("custom fork queues require lower = <ordinal>")
            })?,
            pipeline: pipeline.unwrap_or_else(default_pipeline),
        };
        Ok(Self {
            cq,
            routes: routes.unwrap_or_default(),
            terminals: terminals.unwrap_or_default(),
            timing: timing.unwrap_or_else(|| syn::parse_quote!(none)),
            shared_demand,
        })
    }
}
/// `routes = [3 => pipeline { ... }, ...];` replaces the queue of each named
/// Seminaive variant. Omitted variants, key and view holes use `cq`.
pub fn compile_with(source: &storage::Program, args: TokenStream) -> syn::Result<Program> {
    compile_using(source, args, &demands::plan_prefix)
}

/// Re-observe the selected compiler on the final, possibly rebound holes.
pub fn compile_using(
    source: &storage::Program,
    args: TokenStream,
    analyze: &demands::Analysis<'_>,
) -> syn::Result<Program> {
    let target = build(source, syn::parse2(args)?)?;
    check_using(source, &target, analyze)?;
    Ok(target)
}
/// The `cq_stage::pass` body of [`compile_with`]. The stage runner checks the
/// target Round contract (WF-DL-Round) exactly once after this body returns;
/// the remaining CK-DL-Fork obligations run here.
pub fn pass(source: &storage::Program, args: TokenStream) -> syn::Result<Program> {
    let target = build(source, syn::parse2(args)?)?;
    check_admitted(source, &target, &demands::plan_prefix)?;
    Ok(target)
}
/// The lookup demands (DL-LookupDemand) of the holes Fork builds from
/// `source` with the argument packet `args`, before Storage binds them.
pub fn lookups(source: &storage::Program, args: TokenStream) -> syn::Result<Vec<storage::Demand>> {
    lookups_using(source, args, &demands::plan_prefix)
}

pub fn lookups_using(
    source: &storage::Program,
    args: TokenStream,
    analyze: &demands::Analysis<'_>,
) -> syn::Result<Vec<storage::Demand>> {
    let program = build(source, syn::parse2(args)?)?;
    demands::derive_with(&program, analyze)
}

pub fn check(source: &storage::Program, target: &Program) -> syn::Result<()> {
    check_using(source, target, &demands::plan_prefix)
}

/// Formal rule CK-DL-Fork: independently check storage embedding and every hole.
pub fn check_using(
    source: &storage::Program,
    target: &Program,
    analyze: &demands::Analysis<'_>,
) -> syn::Result<()> {
    round::contract::check(target)?;
    check_admitted(source, target, analyze)
}
/// CK-DL-Fork for a target whose Round contract has already been checked.
fn check_admitted(source: &storage::Program, target: &Program, analyze: &demands::Analysis<'_>) -> syn::Result<()> {
    ensure(
        source == &target.storage,
        target,
        "fork changed the storage program",
    )?;
    ensure(
        target.execution.is_empty(),
        target,
        "fork must not introduce execution certificates",
    )?;
    demands::check_with(target, analyze)
}

fn negation(atom: &cq_syntax::Atom, key: &KeySet) -> BodyItem {
    let name = &key.name;
    if key.columns.is_empty() {
        syn::parse_quote!(!#name(_))
    } else {
        let args = key.columns.iter().map(|&i| &atom.args[i]);
        syn::parse_quote!(!#name(#(#args),*))
    }
}
/// The synthetic in-plan admission read `!C(x̄)`: the head relation's committed
/// canonical layout over the complete head key, in canonical column order.
fn admission_negation(context: &RoundContext, head: usize, args: &[syn::Expr]) -> BodyItem {
    let canonical = &context.layouts[context.relations[head].providers.canonical_layout()];
    let name = &canonical.name;
    let args = canonical.columns.iter().map(|&column| &args[column]);
    syn::parse_quote!(!#name(#(#args),*))
}
// Layouts change only positional host representation, never Rust-step order.
fn use_layouts(
    query: &mut round::cq::Query,
    context: &RoundContext,
    storage: &storage::Program,
    variant: usize,
) -> syn::Result<()> {
    for read in storage.reads.iter().filter(|read| read.variant == variant) {
        let Some(BodyItem::Positive { atom }) = query.body.iter_mut().nth(read.position) else {
            return Err(syn::Error::new_spanned(
                &*query,
                "recorded read is not a positive occurrence",
            ));
        };
        if read.kind == "direct" || storage::guard_read(&read.kind).is_some() {
            continue;
        }
        let layouts = if read.kind == "delta" {
            &context.delta_layouts
        } else {
            &context.layouts
        };
        let layout = layouts
            .get(read.index)
            .ok_or_else(|| syn::Error::new_spanned(&*atom, "missing recorded layout"))?;
        atom.args = read.columns.iter().map(|&i| atom.args[i].clone()).collect();
        atom.relation = layout.name.clone();
    }
    Ok(())
}
/// DL-ViewGuard: the variant's guard reads (zero-column view occurrences) in
/// variant order, as body positions and hole guards. They have no CQ input.
fn guards(storage: &storage::Program, variant: usize) -> (Vec<usize>, Vec<HoleGuard>) {
    let mut reads: Vec<_> = storage
        .reads
        .iter()
        .filter(|read| read.variant == variant)
        .filter_map(|read| {
            storage::guard_read(&read.kind).map(|delta| {
                (
                    read.position,
                    HoleGuard {
                        relation: read.index,
                        delta,
                    },
                )
            })
        })
        .collect();
    reads.sort_by_key(|(position, _)| *position);
    reads.into_iter().unzip()
}
/// Remove the body items at the ascending `positions` from `query`.
fn without_positions(query: &round::cq::Query, positions: &[usize]) -> round::cq::Query {
    let mut query = query.clone();
    query.body = query
        .body
        .into_iter()
        .enumerate()
        .filter(|(position, _)| !positions.contains(position))
        .map(|(_, item)| item)
        .collect();
    query
}

fn scan_source(query: &round::cq::Query, context: &RoundContext) -> Option<InputSource> {
    let BodyItem::Positive { atom } = query.body.first()? else {
        return None;
    };
    if let Some(index) = context
        .relations
        .iter()
        .position(|relation| relation.delta.as_ref() == Some(&atom.relation))
    {
        return Some(InputSource::Delta(index));
    }
    if let Some(index) = context
        .layouts
        .iter()
        .position(|layout| layout.name == atom.relation && layout.key == 0)
    {
        return Some(InputSource::Layout(index));
    }
    // DL-KeyFactorization: the factored delta root's unkeyed J ++ P delta layout.
    context
        .delta_layouts
        .iter()
        .position(|layout| layout.name == atom.relation && layout.key == 0)
        .map(InputSource::DeltaLayout)
}

/// Formal rule FK-Difference: decide where a rule hole discharges its head's
/// committed anti-join, returning its written head-binding/advised level. Advice
/// `difference(at(level k))` places it in plan after the k-th positive read (k must
/// not precede the read binding the last head variable); `difference(at_merge)` keeps
/// admission. Without advice, a hole whose queue records a planning invocation
/// is in plan iff a read after the written head-binding level is recorded
/// `multiply` (DL-Fanout): an early anti-join saves the expansion of known
/// heads there, while before reads that only filter it would probe every
/// intermediate row (the unconditional structural default measured DOOP xalan
/// `mini` 2.36x and batik `mini-par` 2.95x slower). Device storage realizes
/// `admit` only.
/// Automatic admission leaves placement to CQ's ready-negation scheduling:
/// its reordered reads need not bind the head at the written query's level.
fn difference_placement(
    query: &round::cq::Query,
    advice: Option<seminaive::Difference>,
    device: bool,
    planned: bool,
    fanout: &[Fanout],
) -> syn::Result<Option<usize>> {
    let (last, reads) = round::head_level(query);
    match advice {
        Some(seminaive::Difference::At(_)) if device => Err(syn::Error::new_spanned(
            query,
            "GPU Datalog admission is at admit only (ADM-InPlan GPU follow-up)",
        )),
        _ if device => Ok(None),
        Some(seminaive::Difference::At(level)) => {
            ensure(
                level >= last.max(1) && level <= reads,
                query,
                &format!(
                    "difference(at(level {level})) must lie between the read binding the last head variable (level {}) and the last positive read ({reads})",
                    last.max(1)
                ),
            )?;
            Ok(Some(level))
        }
        Some(seminaive::Difference::AtMerge) => Ok(None),
        None => Ok((planned && round::fanout_follows(fanout, last)).then_some(last.max(1))),
    }
}

fn scan_input(
    query: &mut round::cq::Query,
    context: &RoundContext,
    scan: &ScanBinding,
) -> cq_syntax::RelationDecl {
    let (relation, columns) = match scan.source {
        InputSource::Delta(index) => (index, None),
        InputSource::Layout(index) => {
            let layout = &context.layouts[index];
            (layout.relation, Some(&layout.columns))
        }
        InputSource::DeltaLayout(index) => {
            let layout = &context.delta_layouts[index];
            (layout.relation, Some(&layout.columns))
        }
    };
    let mut declaration = context.relations[relation].declaration.clone();
    if let Some(columns) = columns {
        declaration.columns = columns
            .iter()
            .map(|&column| declaration.columns[column].clone())
            .collect();
    }
    let binding = &scan.binding;
    declaration.name = binding.clone();
    declaration.value = Some(syn::parse_quote!(= (#binding)));
    // A scan is a whole, unkeyed input (a delta or key-zero layout bucket).
    declaration.hosts = Vec::new();
    let BodyItem::Positive { atom } = &mut query.body[0] else {
        unreachable!("scan source is a positive read")
    };
    atom.relation = binding.clone();
    declaration
}
// Each hole owns only the CQ inputs it reads, including completed borrowed keys.
// Layout and key-set inputs declare their token's host reads on their recorded
// key (IF-HostDecl); delta row buffers declare none. Key sets collected by
// non-batch key holes store borrowed key columns (`borrowed_keys`).
fn hole_inputs<'a>(
    tokens: &[storage::provider::Token],
    context: &RoundContext,
    keys: &[KeySet],
    holes: &[Hole],
    borrowed_keys: bool,
    names: impl Iterator<Item = &'a Ident>,
) -> syn::Result<Vec<cq_syntax::RelationDecl>> {
    let names: std::collections::BTreeSet<_> = names.map(symbol_name).collect();
    let mut inputs = Vec::new();
    for relation in &context.relations {
        if let Some(delta) = &relation.delta {
            if names.contains(&symbol_name(delta)) {
                let mut declaration = relation.declaration.clone();
                declaration.name = delta.clone();
                let host = relation.delta_host.as_ref().expect("checked delta host");
                declaration.value = Some(syn::parse_quote!(= (&#host)));
                declaration.hosts = Vec::new();
                inputs.push(declaration);
            }
        }
    }
    for layout in context.layouts.iter().chain(&context.delta_layouts) {
        if names.contains(&symbol_name(&layout.name)) {
            let mut declaration = context.relations[layout.relation].declaration.clone();
            declaration.name = layout.name.clone();
            declaration.columns = layout
                .columns
                .iter()
                .map(|&column| declaration.columns[column].clone())
                .collect();
            let host = &layout.host;
            declaration.value = Some(syn::parse_quote!(= (&#host)));
            declaration.hosts =
                host_decls(tokens, &layout.provider, &declaration, layout.key, false)?;
            inputs.push(declaration);
        }
    }
    for key in keys {
        if names.contains(&symbol_name(&key.name)) {
            let mut declaration = context.relations[key.relation].declaration.clone();
            declaration.name = key.name.clone();
            declaration.columns = if key.columns.is_empty() {
                let column = &declaration.columns[0].name;
                let logical_type_id = holes[key.hole]
                    .cq
                    .declarations
                    .last()
                    .expect("key output declaration")
                    .columns[0]
                    .logical_type_id;
                syn::parse_quote!(#column: () #logical_type_id)
            } else {
                key.columns
                    .iter()
                    .map(|&column| declaration.columns[column].clone())
                    .collect()
            };
            let host = &key.name;
            declaration.value = Some(syn::parse_quote!(= (#host)));
            // A unit key (no projected columns) stores an owned `()`.
            let borrowed = borrowed_keys && !key.columns.is_empty();
            let arity = declaration.columns.len();
            declaration.hosts = host_decls(tokens, &key.provider, &declaration, arity, borrowed)?;
            inputs.push(declaration);
        }
    }
    Ok(inputs)
}
/// The token's declared host reads on the leading `key` columns of `declaration`.
fn host_decls(
    tokens: &[storage::provider::Token],
    provider: &storage::Provider,
    declaration: &cq_syntax::RelationDecl,
    key: usize,
    borrowed: bool,
) -> syn::Result<Vec<cq_syntax::HostDecl>> {
    let token = storage::provider::lookup(tokens, &provider.token)?;
    let key: Vec<Ident> = declaration
        .columns
        .iter()
        .take(key)
        .map(|column| column.name.clone())
        .collect();
    Ok(storage::provider::host_decl(token, &key, borrowed)
        .into_iter()
        .collect())
}
/// Formal rule DL-FilterView (compiled): the hole computing filtered view
/// `view`'s rows from its base rows scanned from `input` (the base's delta,
/// or its canonical layout for a view load). One fresh variable per base
/// column; each constant is `where v == (c)`, each repeat
/// `where v_first == v_second`, each predicate renamed to the variables. The
/// head projects the view's columns; the output is the view's declaration.
fn view_hole(
    context: &RoundContext,
    fresh: &mut Fresh,
    view: usize,
    input: InputSource,
    hole: usize,
) -> syn::Result<(ViewHole, round::cq::Program)> {
    let (definition, base) = context.view(view).expect("a view relation");
    let arity = context.relations[base].declaration.arity();
    let variables: Vec<Ident> = (0..arity).map(|_| fresh.id("column")).collect();
    let scan = ScanBinding {
        source: input,
        binding: fresh.id("scan"),
    };
    let name = fresh.id("view_hole");
    let order: Vec<usize> = match scan.source {
        InputSource::Layout(index) => context.layouts[index].columns.clone(),
        _ => (0..arity).collect(),
    };
    let args = order.iter().map(|&column| &variables[column]);
    let head = definition.columns().into_iter().map(|column| &variables[column]);
    let constants = definition.constants().into_iter().map(|(column, constant)| {
        let variable = &variables[column];
        quote!(where #variable == (#constant))
    });
    let repeats = definition.repeats().into_iter().map(|(second, first)| {
        let (first, second) = (&variables[first], &variables[second]);
        quote!(where #first == #second)
    });
    let names = definition
        .positions()
        .into_iter()
        .map(|(name, position)| (name, variables[position].clone()))
        .collect();
    let predicates = definition.predicates.iter().map(|predicate| {
        storage::seminaive::strata::source::views::rename(predicate, &names)
            .expect("checked view predicates name view columns")
            .cq_tokens()
    });
    let binding = &scan.binding;
    let mut query: round::cq::Query = syn::parse2(quote!(
        #name(#(#head),*) :- #binding(#(#args),*) #(, #constants)* #(, #repeats)* #(, where #predicates)*;
    ))?;
    let scan_declaration = scan_input(&mut query, context, &scan);
    let mut output = context.relations[view].declaration.clone();
    output.name = name.clone();
    let program = syn::parse2(quote!(struct #name; #scan_declaration #output #query))?;
    Ok((ViewHole { view, hole, scan }, program))
}
/// A member's publication transaction (WF-DL-Round, DL-FilterView): its full
/// layouts, then each view's full layouts; its delta replacement, then each
/// view's; its delta layouts, then each view's. A view has no transaction of
/// its own: it is maintained from its base's admitted rows.
fn publication(context: &RoundContext, relation: usize) -> Publication {
    let owned = |layouts: &[Layout], relation: usize| -> Vec<usize> {
        layouts
            .iter()
            .enumerate()
            .filter(|(_, layout)| layout.relation == relation)
            .map(|(index, _)| index)
            .collect()
    };
    let operation = |kind: &str, layouts: Vec<usize>, view: Option<usize>| PublicationOp {
        kind: Ident::new(kind, proc_macro2::Span::call_site()),
        layouts,
        view,
    };
    let views = context.views_of(relation);
    // The canonical layout is a full layout, so this is never empty.
    let mut operations = vec![operation(
        "full_layouts",
        owned(&context.layouts, relation),
        None,
    )];
    for &view in &views {
        let full = owned(&context.layouts, view);
        if !full.is_empty() {
            operations.push(operation("view_layouts", full, Some(view)));
        }
    }
    operations.push(operation("delta_swap", Vec::new(), None));
    operations.extend(
        views
            .iter()
            .map(|&view| operation("view_swap", Vec::new(), Some(view))),
    );
    let delta = owned(&context.delta_layouts, relation);
    if !delta.is_empty() {
        operations.push(operation("delta_rebuild", delta, None));
    }
    for &view in &views {
        let delta = owned(&context.delta_layouts, view);
        if !delta.is_empty() {
            operations.push(operation("view_rebuild", delta, Some(view)));
        }
    }
    Publication {
        relation,
        operations,
    }
}
/// Lower variants, key projections and view holes, retaining the recorded schedule.
fn build(source: &storage::Program, args: Arguments) -> syn::Result<Program> {
    let Arguments {
        cq,
        mut routes,
        terminals,
        timing,
        shared_demand,
    } = args;
    let analysis = storage::contract::check(source)?;
    ensure(
        shared_demand.as_ref().is_none_or(|demands| demands.len() == analysis.components.len()),
        source,
        "shared_demand must provide one demand list per stratum",
    )?;
    terminals.check()?;
    let interface = cq.check(&terminals)?;
    let variants = &source.seminaive.variants;
    for (&index, route) in &routes {
        if index >= variants.len() {
            return Err(syn::Error::new_spanned(
                &route.pipeline,
                format!("route names unknown Seminaive variant {index}"),
            ));
        }
        ensure(
            route.check(&terminals)?.shares_storage(interface),
            &route.pipeline,
            "variant route cannot mix host streams with batch storage",
        )?;
    }
    let mut fresh = Fresh::new(source);
    let mut context = RoundContext {
        relations: source
            .seminaive
            .strata
            .source
            .declarations
            .iter()
            .zip(&source.providers)
            .map(|(declaration, providers)| Relation {
                declaration: declaration.clone(),
                providers: providers.clone(),
                next_canonical: fresh.id("next_canonical"),
                next: fresh.id("next"),
                delta: analysis
                    .deltas
                    .get(&symbol_name(&declaration.name))
                    .cloned(),
                delta_host: analysis
                    .deltas
                    .contains_key(&symbol_name(&declaration.name))
                    .then(|| fresh.id("delta")),
                admit: Vec::new(),
            })
            .collect(),
        layouts: source
            .layouts
            .iter()
            .map(|layout| Layout {
                relation: analysis.positions[&symbol_name(&layout.relation)],
                columns: layout.columns.clone(),
                key: layout.key,
                name: fresh.id("layout"),
                host: fresh.id("host"),
                provider: layout.provider.clone(),
                hasher: layout.hasher,
                maintenance: layout.maintenance.clone(),
                protocol: layout.protocol,
            })
            .collect(),
        delta_layouts: source
            .delta_layouts
            .iter()
            .map(|layout| Layout {
                relation: analysis.positions[&symbol_name(&layout.relation)],
                columns: layout.columns.clone(),
                key: layout.key,
                name: fresh.id("delta_layout"),
                host: fresh.id("delta_host"),
                provider: layout.provider.clone(),
                hasher: layout.hasher,
                maintenance: layout.maintenance.clone(),
                protocol: layout.protocol,
            })
            .collect(),
        strata: Vec::new(),
        outputs: source
            .seminaive
            .strata
            .source
            .outputs
            .iter()
            .map(|id| {
                let relation = analysis.positions[&symbol_name(id)];
                Output {
                    relation,
                    conversion: if source.layouts[source.providers[relation].canonical_layout()].protocol
                        == storage::LayoutProtocol::Bulk
                    {
                        syn::parse_quote!(borrowed_cloned_into_iter)
                    } else {
                        syn::parse_quote!(owned_into_iter)
                    },
                }
            })
            .collect(),
        observer: source.seminaive.strata.source.observer.clone(),
        observer_name: fresh.id("observer"),
        round_name: fresh.id("round"),
        views: source.seminaive.strata.source.views.clone(),
        view_loads: Vec::new(),
    };
    let mut holes = Vec::new();
    let mut unit_type_id = None;
    let iterated = round::origins::iterated(source, &analysis);
    for (stratum_index, members) in analysis.components.iter().enumerate() {
        let mut stratum = Stratum {
            members: members.clone(),
            keys: Vec::new(),
            seeds: Vec::new(),
            steps: Vec::new(),
            phases: vec![
                syn::parse_quote!(evaluate),
                syn::parse_quote!(admit),
                syn::parse_quote!(publish),
            ],
            publication: members
                .iter()
                .map(|&relation| publication(&context, relation))
                .collect(),
            termination: members.clone(),
            termination_test: syn::parse_quote!(sum_delta_lengths),
            observer: syn::parse_quote!(before_step),
            key_scope: syn::parse_quote!(component),
            loop_form: syn::parse_quote!(while_nonempty),
            view_holes: Vec::new(),
        };
        for (variant_index, variant) in variants.iter().enumerate() {
            let head = analysis.positions[&symbol_name(&variant.query.head.relation)];
            if !members.contains(&head) {
                continue;
            }
            let mut query = variant.query.clone();
            use_layouts(&mut query, &context, source, variant_index)?;
            // DL-ViewGuard: zero-column view occurrences leave the CQ query and
            // become hole guards tested on the host.
            let (guarded, guards) = guards(source, variant_index);
            query = without_positions(&query, &guarded);
            ensure(
                query.body.iter().any(|item| matches!(item, BodyItem::Positive { .. })),
                &variant.query,
                "DL-ViewGuard: every positive atom of this rule is a zero-column view; a rule hole needs a positive read",
            )?;
            for item in &mut query.body {
                let BodyItem::Negation(negative) = item else {
                    continue;
                };
                let relation = analysis.positions[&symbol_name(&negative.atom.relation)];
                let projection = columns(&negative.atom);
                let selections = filters(&negative.atom);
                let repeated = equalities(&negative.atom);
                let planned = source
                    .negations
                    .iter()
                    .find(|entry| {
                        entry.component == context.strata.len()
                            && entry.relation == relation
                            && entry.columns == projection
                            && entry.filters == selections
                            && entry.equalities == repeated
                    })
                    .expect("checked negative read plan");
                let projection = planned.columns.clone();
                let selections = planned.filters.clone();
                let repeated = planned.equalities.clone();
                let key_index = if let Some(index) = stratum.keys.iter().position(|key| {
                    key.relation == relation
                        && key.columns == projection
                        && key.filters == selections
                        && key.equalities == repeated
                }) {
                    index
                } else {
                    let key = KeySet {
                        relation,
                        columns: projection,
                        filters: selections,
                        equalities: repeated,
                        name: fresh.id("keys"),
                        provider: planned.provider.clone(),
                        hasher: planned.hasher,
                        hole: holes.len(),
                    };
                    let name = fresh.id("key_hole");
                    // Completed relations are scanned through their canonical layout.
                    let canonical = &context.layouts[source.providers[relation].canonical_layout()];
                    let source_name = &canonical.name;
                    let variables: Vec<_> = source.seminaive.strata.source.declarations[relation]
                        .columns
                        .iter()
                        .map(|_| fresh.id("column"))
                        .collect();
                    let (selected, output_columns): (Vec<_>, Vec<_>) = if key.columns.is_empty() {
                        if unit_type_id.is_none() {
                            let mut declarations =
                                source.seminaive.strata.source.declarations.clone();
                            declarations.push(syn::parse_quote!(relation __cq_unit_key(unit: ());));
                            cq_syntax::intern_logical_types(&mut declarations)?;
                            unit_type_id = declarations.last().unwrap().columns[0].logical_type_id;
                        }
                        let column = &variables[0];
                        (vec![quote!(())], vec![quote!(#column: () #unit_type_id)])
                    } else {
                        (
                            // Key columns are projected variables on every
                            // interface; a batch arena stores them as values.
                            key.columns
                                .iter()
                                .map(|&i| {
                                    let variable = &variables[i];
                                    quote!(#variable)
                                })
                                .collect(),
                            key.columns
                                .iter()
                                .map(|&i| {
                                    let variable = &variables[i];
                                    let column = &source.seminaive.strata.source.declarations
                                        [relation]
                                        .columns[i];
                                    let (ty, domain) = (&column.ty, &column.domain);
                                    let logical_type_id = &column.logical_type_id;
                                    // Batch arenas own their scalar key columns;
                                    // host key sets retain borrowed projections.
                                    // A key column keeps its authored code domain.
                                    if interface == HoleInterface::Batch {
                                        quote!(#variable: #ty #logical_type_id #domain)
                                    } else {
                                        quote!(#variable: &#ty #logical_type_id #domain)
                                    }
                                })
                                .collect(),
                        )
                    };
                    // Every key filter compares after scanning, so owned
                    // values cannot move through an FnMut fanout closure.
                    let arguments: Vec<syn::Expr> = variables
                        .iter()
                        .map(|variable| syn::parse_quote!(#variable))
                        .collect();
                    let mut selections = Vec::new();
                    for (column, expression) in &key.filters {
                        let variable = &variables[*column];
                        selections.push(quote!(where #variable == (#expression)));
                    }
                    for &(first, repeated) in &key.equalities {
                        let first = &variables[first];
                        let repeated = &variables[repeated];
                        selections.push(quote!(where #first == #repeated));
                    }
                    let arguments = canonical.columns.iter().map(|&column| &arguments[column]);
                    let declarations = hole_inputs(
                        &source.tokens,
                        &context,
                        &[],
                        &holes,
                        false,
                        std::iter::once(source_name),
                    )?;
                    let program = syn::parse2(quote!(struct #name; #(#declarations)* relation #name(#(#output_columns),*); #name(#(#selected),*) :- #source_name(#(#arguments),*) #(, #selections)*;))?;
                    holes.push(cq.clone().hole(program, interface, None)?);
                    stratum.keys.push(key);
                    stratum.keys.len() - 1
                };
                *item = negation(&negative.atom, &stratum.keys[key_index]);
            }
            let scan = scan_source(&query, &context).map(|source| ScanBinding {
                source,
                binding: fresh.id("scan"),
            });
            let scan_declaration = scan
                .as_ref()
                .map(|scan| scan_input(&mut query, &context, scan));
            let name = fresh.id("hole");
            query.head.relation = name.clone();
            let mut output = source.seminaive.strata.source.declarations[head].clone();
            output.name = name.clone();
            // Formal rule DL-Fanout over the variant's source relations and
            // the program's recorded EDB keys.
            let strata_source = &source.seminaive.strata.source;
            let fanout = round::fanout(&without_positions(&variant.query, &guarded), &|relation| {
                strata_source.keys(relation)
            });
            let route = routes.remove(&variant_index).unwrap_or_else(|| cq.clone());
            let level = difference_placement(
                &query,
                variant.difference,
                source.device.is_some(),
                route.plan.is_some(),
                &fanout,
            )?;
            let known = if level.is_some() {
                Admission::InPlan
            } else {
                Admission::Admit
            };
            if level.is_some() {
                // Formal rule ADM-InPlan: name computed head terms by ordinary
                // bindings, then append the committed anti-join `!C(x̄)` over the
                // head's canonical layout; only explicit advice pins its level.
                let declaration = &source.seminaive.strata.source.declarations[head];
                for (position, argument) in query.head.args.iter_mut().enumerate() {
                    if cq_syntax::rust::variable(argument).is_none() {
                        let variable = fresh.id("known");
                        let ty = &declaration.columns[position].ty;
                        let binding: BodyItem = syn::parse_quote!(let #variable: #ty = #argument);
                        query.body.push(binding);
                        *argument = syn::parse_quote!(#variable);
                    }
                }
                let args: Vec<syn::Expr> = query.head.args.iter().cloned().collect();
                query.body.push(admission_negation(&context, head, &args));
            }
            let declarations = hole_inputs(
                &source.tokens,
                &context,
                &stratum.keys,
                &holes,
                interface != HoleInterface::Batch,
                query.body.iter().filter_map(|item| match item {
                    BodyItem::Positive { atom } => Some(&atom.relation),
                    BodyItem::Negation(negative) => Some(&negative.atom.relation),
                    _ => None,
                }),
            )?;
            let hole = holes.len();
            let program = syn::parse2(
                quote!(struct #name; #(#declarations)* #scan_declaration #output #query),
            )?;
            let planning = Planning {
                order: variant
                    .query
                    .body
                    .iter()
                    .enumerate()
                    .filter_map(|(position, item)| {
                        (matches!(item, BodyItem::Positive { .. }) && !guarded.contains(&position))
                            .then_some(variant.order[position])
                    })
                    .collect(),
                authored: variant.authored,
                steps: variant
                    .steps
                    .iter()
                    .map(|step| PlanningStep {
                        occurrence: step.occurrence,
                        columns: step.columns.clone(),
                    })
                    .collect(),
                min_driven: variant.min_driven.clone(),
                known: if matches!(variant.difference, Some(seminaive::Difference::At(_))) {
                    level
                } else {
                    None
                },
                delta: variant.delta,
                driver: source.seminaive.driver,
                permutation: variant.order.clone(),
                shared_demand: shared_demand.as_ref().map(|demands| demands[stratum_index].clone()),
                origins: round::origins::project(source, &context, &program, scan.as_ref(), &iterated),
                rule: strata_source.labels[variant.rule].as_ref().unwrap_or(&variant.query.head.relation).clone(),
            };
            let terminal = terminals.interface(&route.pipeline)?;
            holes.push(route.hole(program, terminal, Some(planning))?);
            context.relations[head].admit.push(hole);
            let rule = RuleHole {
                variant: variant_index,
                head,
                hole,
                scan,
                known,
                fanout,
                guards,
            };
            if variant.delta.is_some() {
                stratum.steps.push(rule);
            } else {
                stratum.seeds.push(rule);
            }
        }
        // DL-FilterView: each filtered view of a member is maintained by a
        // hole over the member's delta, outside every wave.
        for &member in members {
            for view in context.views_of(member) {
                if !source.filtered_view(&context.relations[view].declaration.name) {
                    continue;
                }
                let (entry, program) =
                    view_hole(&context, &mut fresh, view, InputSource::Delta(member), holes.len())?;
                holes.push(cq.clone().hole(program, interface, None)?);
                stratum.view_holes.push(entry);
            }
        }
        context.strata.push(stratum);
    }
    // DL-FilterView: each filtered view's full rows load from its base's
    // canonical layout wherever that state is loaded outside a transaction.
    for definition in &source.seminaive.strata.source.views {
        if !source.filtered_view(&definition.name) {
            continue;
        }
        let view = analysis.positions[&symbol_name(&definition.name)];
        let base = context.owner(view);
        let canonical = InputSource::Layout(source.providers[base].canonical_layout());
        let (entry, program) = view_hole(&context, &mut fresh, view, canonical, holes.len())?;
        holes.push(cq.clone().hole(program, interface, None)?);
        context.view_loads.push(entry);
    }
    for (index, hole) in holes.iter_mut().enumerate() {
        hole.cq.declared_evidence =
            round::evidence::for_hole(source, &context, index, &hole.cq.declarations)?;
    }
    let schedule = cq_lang_datalog_round::Schedule::whole(source, &analysis, &context)?;
    Ok(Program {
        storage: source.clone(),
        context,
        holes,
        terminals,
        execution: Vec::new(),
        policy: RoundPolicy { timing },
        schedule,
    })
}
