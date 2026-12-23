//! DL-Seminaive records a semi-naive changing-position cover (Bancilhon, 1986).
//! Delta rounds read frozen lower components and preserve written Rust clauses.
//! Each variant selects one changing positive occurrence; every such occurrence
//! is covered at least once. Repeated variants are admissible for set relations.
//! Only `seminaive_covering` is supported; no naive or exact scheme is implied.
//! An occurrence-order certificate may permute clauses wherever their variables
//! are bound. Delta positions refer to source order; erasure restores that
//! order before comparison. Opaque total Rust imposes no written-order chain.
//! DL-Specialize views head no rule, so they produce no variants; an `R_P`
//! occurrence is changing iff R's would be, and reads `R_P`'s own delta.
use cq_datalog_support::{Fresh, ensure, key_first};
pub use cq_lang_datalog_strata as strata;
use cq_syntax::symbol_name;
use proc_macro2::TokenStream;
use quote::{ToTokens, quote};
use source::{BodyItem, Graph, Query, QueryChecker};
use std::collections::{BTreeMap, BTreeSet};
pub use strata::source;
use syn::{
    Ident, Token,
    parse::{Parse, ParseStream},
};

/// Which occurrence a delta variant reads first; recorded upstream input.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum DriverPolicy {
    #[default]
    WrittenOrder,
    DeltaFirst,
}
impl Parse for DriverPolicy {
    fn parse(input: ParseStream<'_>) -> syn::Result<Self> {
        let name: Ident = input.parse()?;
        match name.to_string().as_str() {
            "WrittenOrder" => Ok(Self::WrittenOrder),
            "DeltaFirst" => Ok(Self::DeltaFirst),
            _ => Err(syn::Error::new_spanned(name, "expected WrittenOrder or DeltaFirst")),
        }
    }
}
impl ToTokens for DriverPolicy {
    fn to_tokens(&self, tokens: &mut TokenStream) {
        tokens.extend(match self {
            Self::WrittenOrder => quote!(WrittenOrder),
            Self::DeltaFirst => quote!(DeltaFirst),
        });
    }
}
pub mod kw {
    syn::custom_keyword!(seminaive);
    syn::custom_keyword!(scheme);
    syn::custom_keyword!(seminaive_covering);
    syn::custom_keyword!(driver);
    syn::custom_keyword!(delta);
    syn::custom_keyword!(variant);
    syn::custom_keyword!(seed);
    syn::custom_keyword!(order);
    syn::custom_keyword!(authored);
    syn::custom_keyword!(steps);
    syn::custom_keyword!(min_driven);
    syn::custom_keyword!(known);
    syn::custom_keyword!(at_merge);
    syn::custom_keyword!(admit);
    syn::custom_keyword!(at);
    syn::custom_keyword!(level);
    syn::custom_keyword!(factorize_delta);
    syn::custom_keyword!(rejoin_payload);
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Program {
    pub strata: strata::Program,
    pub variants: Vec<Variant>,
    pub deltas: Vec<Delta>,
    /// Upstream driver policy, recorded even when rule advice overrides it.
    pub driver: DriverPolicy,
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Variant {
    pub rule: usize,
    pub delta: Option<usize>,
    /// Source-body positions in execution order; variable dependencies must hold.
    pub order: Vec<usize>,
    /// The order is authored advice, not a driver policy: the hole's CQ plan
    /// keeps it as an explicit atom order instead of choosing its own.
    pub authored: bool,
    /// Explicit CQ steps, referring to original rule-body occurrences.
    pub steps: Vec<AdviceStep>,
    /// Exact Physical intersection sites, in original occurrence numbering.
    pub min_driven: Vec<Vec<usize>>,
    /// Authored admission placement advice for this version (FK-Difference in Fork).
    pub difference: Option<Difference>,
    /// Formal rule DL-KeyFactorization: the delta root is read grouped by its key
    /// columns (`factorized_delta`); recorded only where that split exists.
    pub factorize_delta: bool,
    /// Formal rule DL-RejoinPayload (`rejoin_payload`): the body also holds a synthetic
    /// re-read of the changing occurrence, whose order entry is the source body
    /// length; the root keeps only J and the re-read restores P.
    pub rejoin_payload: bool,
    pub query: Query,
}

impl Variant {
    /// DL-RejoinPayload: the synthetic re-read's order entry (the source body length).
    pub fn rejoin_payload_occurrence(&self) -> Option<usize> {
        self.rejoin_payload.then(|| self.order.len() - 1)
    }
    /// The source occurrence an order entry reads: the DL-RejoinPayload re-read reads
    /// the changing occurrence again.
    pub fn source_occurrence(&self, entry: usize) -> usize {
        match (self.rejoin_payload_occurrence(), self.delta) {
            (Some(reread), Some(delta)) if reread == entry => delta,
            _ => entry,
        }
    }
    /// Whether the order entry reads the delta relation.
    pub fn reads_delta(&self, entry: usize) -> bool {
        self.delta.is_some() && self.delta == Some(self.source_occurrence(entry))
    }
}

fn wildcard(argument: &syn::Expr) -> bool {
    matches!(cq_syntax::rust::unparen(argument), syn::Expr::Infer(_))
}

fn delta_root(variant: &Variant) -> Option<&cq_syntax::Atom> {
    if variant.order.first() != Some(&variant.delta?) || variant.query.group.is_some() {
        return None;
    }
    match variant.query.body.first()? {
        BodyItem::Positive { atom } => Some(atom),
        _ => None,
    }
}

// Factorization.factor: only the work before payload restoration must be
// independent of P. For a rejoin the wildcards mark P explicitly. Otherwise
// conservatively count even identifiers inside opaque Rust expressions.
fn delta_payload(variant: &Variant) -> Option<impl ExactSizeIterator<Item = bool> + '_> {
    let atom = delta_root(variant)?;
    fn count(tokens: TokenStream, counts: &mut BTreeMap<String, usize>) {
        for token in tokens {
            match token {
                proc_macro2::TokenTree::Ident(id) => *counts.entry(symbol_name(&id)).or_default() += 1,
                proc_macro2::TokenTree::Group(group) => count(group.stream(), counts),
                _ => {}
            }
        }
    }
    let mut counts = BTreeMap::new();
    let mut head = BTreeMap::<String, usize>::new();
    if !variant.rejoin_payload {
        count(variant.query.to_token_stream(), &mut counts);
        for argument in &variant.query.head.args {
            if let Some(id) = cq_syntax::rust::variable(argument) {
                *head.entry(symbol_name(id)).or_default() += 1;
            }
        }
    }
    Some(atom.args.iter().map(move |argument| {
        if variant.rejoin_payload {
            return wildcard(argument);
        }
        cq_syntax::rust::variable(argument).is_some_and(|id| {
            let name = symbol_name(id);
            head.get(&name).is_some_and(|reads| counts.get(&name) == Some(&(reads + 1)))
        })
    }))
}

/// Both J and P must occur. Planning and validation need no column vectors.
pub fn can_factor_delta(variant: &Variant) -> bool {
    let Some(mut roles) = delta_payload(variant) else { return false };
    let Some(first) = roles.next() else { return false };
    roles.any(|role| role != first)
}

/// DL-KeyFactorization: group the changing first read by J, then restore
/// each row's payload P for the head or by DL-RejoinPayload. Storage needs
/// the stable J ++ P permutation, not just eligibility.
pub fn factorized_delta(variant: &Variant) -> Option<Vec<usize>> {
    let (columns, key) = key_first(delta_payload(variant)?.map(|deferred| !deferred));
    (key != 0 && key != columns.len()).then_some(columns)
}

/// Formal rule DL-RejoinPayload (distinct-key rule B): a delta variant with an
/// unauthored delta-first order whose root columns split into J, the columns
/// the next positive read joins on (plus constants and repeated variables),
/// and P, its other distinct variables. The positive prefix splits into the
/// J-closure (atoms reachable without any P-derived variable) and the rest.
/// The rewritten body reads the root with P as wildcards (one J group per
/// distinct key), then the J-closure, then a re-read of the changing occurrence
/// keyed by J that restores P, then everything else in its original order.
/// The order is pinned (authored) so no planner moves the re-read. Returns
/// whether the variant was rewritten; it requires a nonempty J-closure and a
/// P-reading positive atom after it.
pub fn rejoin_payload(variant: &mut Variant, source_length: usize) -> bool {
    if variant.rejoin_payload
        || variant.authored
        || variant.difference.is_some()
        || !variant.steps.is_empty()
        || !variant.min_driven.is_empty()
    {
        return false;
    }
    let Some(root) = delta_root(variant) else { return false };
    let body = &variant.query.body;
    let end = body.iter().take_while(|item| matches!(item, BodyItem::Positive { .. })).count();
    if end < 3 {
        return false;
    }
    let BodyItem::Positive { atom: first } = &body[1] else { unreachable!("positive prefix") };
    let joined: BTreeSet<String> = first.variables().map(symbol_name).collect();
    let mut uses = BTreeMap::<String, usize>::new();
    for argument in root.args.iter() {
        if let Some(id) = cq_syntax::rust::variable(argument) {
            *uses.entry(symbol_name(id)).or_default() += 1;
        }
    }
    let mut payload = BTreeSet::new();
    let mut keys = BTreeSet::new();
    for argument in root.args.iter() {
        match cq_syntax::rust::variable(argument).map(symbol_name) {
            Some(name) if uses[&name] == 1 && !joined.contains(&name) => payload.insert(name),
            Some(name) => keys.insert(name),
            None => false,
        };
    }
    if payload.is_empty() || payload.len() == root.args.len() {
        return false;
    }
    let (mut tainted, mut bound) = (payload.clone(), keys);
    let (mut closure, mut rest) = (Vec::new(), Vec::new());
    for (position, item) in body.iter().enumerate().take(end).skip(1) {
        let BodyItem::Positive { atom } = item else { unreachable!("positive prefix") };
        let names: Vec<String> = atom.variables().map(symbol_name).collect();
        if names.iter().any(|name| tainted.contains(name)) {
            tainted.extend(names.into_iter().filter(|name| !bound.contains(name)));
            rest.push(position);
        } else {
            bound.extend(names);
            closure.push(position);
        }
    }
    if closure.is_empty() || rest.is_empty() {
        return false;
    }
    let mut reduced = root.clone();
    for argument in reduced.args.iter_mut() {
        if cq_syntax::rust::variable(argument).is_some_and(|id| payload.contains(&symbol_name(id))) {
            *argument = syn::parse_quote!(_);
        }
    }
    let reread = BodyItem::Positive { atom: root.clone() };
    let mut items = vec![BodyItem::Positive { atom: reduced }];
    let mut order = vec![variant.order[0]];
    items.extend(closure.iter().map(|&position| body[position].clone()));
    order.extend(closure.iter().map(|&position| variant.order[position]));
    items.push(reread);
    order.push(source_length);
    for position in rest.into_iter().chain(end..body.len()) {
        items.push(body[position].clone());
        order.push(variant.order[position]);
    }
    variant.query.body = items.into_iter().collect();
    variant.order = order;
    variant.authored = true;
    variant.factorize_delta = true;
    variant.rejoin_payload = true;
    true
}

/// Prefer DL-KeyFactorization, falling back to DL-RejoinPayload only when permitted.
pub fn factorize_delta(variant: &mut Variant, strata: &strata::Program, allow_rejoin_payload: bool) -> bool {
    variant.factorize_delta = can_factor_delta(variant);
    variant.factorize_delta
        || (allow_rejoin_payload && rejoin_payload(variant, strata.source.rules[variant.rule].body.len()))
}

/// Record DL-KeyFactorization on every delta variant that admits it; with
/// `rejoin_payload`, rewrite every other admissible delta variant by DL-RejoinPayload.
pub fn factorize_deltas(program: &mut Program, rejoin_payload_roots: bool) {
    for variant in &mut program.variants {
        factorize_delta(variant, &program.strata, rejoin_payload_roots);
    }
}

/// Authored ADM-InPlan advice: `difference(at_merge)` pins admission-time discharge of
/// the committed anti-join; `difference(at(level k))` pins it in the hole plan,
/// immediately after the k-th positive read (1-based).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Difference {
    AtMerge,
    At(usize),
}
impl Parse for Difference {
    fn parse(input: ParseStream<'_>) -> syn::Result<Self> {
        if input.peek(kw::at_merge) {
            input.parse::<kw::at_merge>()?;
            return Ok(Self::AtMerge);
        }
        input.parse::<kw::at>()?;
        let content;
        syn::parenthesized!(content in input);
        content.parse::<kw::level>()?;
        let level = number(&content)?;
        if !content.is_empty() {
            return Err(content.error("expected at(level k)"));
        }
        if level == 0 {
            return Err(input.error("difference(at(level k)) counts positive reads from 1"));
        }
        Ok(Self::At(level))
    }
}
impl ToTokens for Difference {
    fn to_tokens(&self, tokens: &mut TokenStream) {
        tokens.extend(match self {
            Self::AtMerge => quote!(at_merge),
            Self::At(level) => {
                let level = syn::Index::from(*level);
                quote!(at(level #level))
            }
        });
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AdviceStep {
    pub occurrence: usize,
    pub columns: Option<Vec<Ident>>,
}
impl Parse for AdviceStep {
    fn parse(input: ParseStream<'_>) -> syn::Result<Self> {
        let occurrence = number(input)?;
        let columns = if input.peek(syn::token::Paren) {
            let columns;
            syn::parenthesized!(columns in input);
            Some(
                columns
                    .parse_terminated(Ident::parse, Token![,])?
                    .into_iter()
                    .collect(),
            )
        } else {
            None
        };
        Ok(Self {
            occurrence,
            columns,
        })
    }
}
impl ToTokens for AdviceStep {
    fn to_tokens(&self, tokens: &mut TokenStream) {
        let occurrence = syn::Index::from(self.occurrence);
        let columns = self.columns.as_ref().map(|columns| quote!((#(#columns),*)));
        tokens.extend(quote!(#occurrence #columns));
    }
}
/// A fresh delta relation inheriting the named IDB's ordered columns.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Delta {
    pub relation: Ident,
    pub name: Ident,
}
/// Whether a declared relation has a delta: an IDB, or a DL-Specialize view
/// whose base is an IDB (`R_P` has a delta iff R has one). A view of an EDB
/// is EDB-like: it never changes during evaluation.
pub fn has_delta(program: &source::Program, declaration: &cq_syntax::RelationDecl) -> bool {
    declaration.value.is_none()
        && program.view(&declaration.name).is_none_or(|view| {
            let base = symbol_name(&view.base);
            program
                .declarations
                .iter()
                .any(|declaration| symbol_name(&declaration.name) == base && declaration.value.is_none())
        })
}
fn number(input: ParseStream<'_>) -> syn::Result<usize> {
    input.parse::<syn::LitInt>()?.base10_parse()
}
impl Parse for Program {
    fn parse(input: ParseStream<'_>) -> syn::Result<Self> {
        let strata: strata::Program = input.parse()?;
        input.parse::<kw::seminaive>()?;
        let body;
        syn::braced!(body in input);
        body.parse::<kw::scheme>()?;
        body.parse::<kw::seminaive_covering>()?;
        body.parse::<Token![;]>()?;
        let driver = if body.peek(kw::driver) {
            body.parse::<kw::driver>()?;
            let driver = body.parse()?;
            body.parse::<Token![;]>()?;
            driver
        } else {
            DriverPolicy::WrittenOrder
        };
        let mut deltas = Vec::new();
        while body.peek(kw::delta) {
            body.parse::<kw::delta>()?;
            let relation = body.parse()?;
            body.parse::<Token![=]>()?;
            let name = body.parse()?;
            body.parse::<Token![;]>()?;
            deltas.push(Delta { relation, name });
        }
        let mut variants = Vec::new();
        while !body.is_empty() {
            body.parse::<kw::variant>()?;
            let rule = number(&body)?;
            let delta = if body.peek(kw::seed) {
                body.parse::<kw::seed>()?;
                None
            } else {
                body.parse::<kw::delta>()?;
                Some(number(&body)?)
            };
            let order = if body.peek(kw::order) {
                body.parse::<kw::order>()?;
                let positions;
                syn::bracketed!(positions in body);
                positions
                    .parse_terminated(syn::LitInt::parse, Token![,])?
                    .iter()
                    .map(syn::LitInt::base10_parse)
                    .collect::<syn::Result<Vec<_>>>()?
            } else {
                (0..strata
                    .source
                    .rules
                    .get(rule)
                    .map_or(0, |query| query.body.len()))
                    .collect()
            };
            let authored = body.peek(kw::authored);
            if authored {
                body.parse::<kw::authored>()?;
            }
            let steps = if body.peek(kw::steps) {
                body.parse::<kw::steps>()?;
                let steps;
                syn::bracketed!(steps in body);
                steps
                    .parse_terminated(AdviceStep::parse, Token![,])?
                    .into_iter()
                    .collect()
            } else {
                Vec::new()
            };
            let mut min_driven = Vec::new();
            while body.peek(kw::min_driven) {
                body.parse::<kw::min_driven>()?;
                let site;
                syn::parenthesized!(site in body);
                min_driven.push(
                    site.parse_terminated(number, Token![,])?
                        .into_iter()
                        .collect(),
                );
            }
            // Keep the checked Seminaive IR spelling stable for cost replay.
            let difference = if body.peek(kw::known) {
                body.parse::<kw::known>()?;
                let known;
                syn::parenthesized!(known in body);
                let parsed = if known.peek(kw::at) {
                    known.parse()?
                } else {
                    known.parse::<kw::admit>()?;
                    Difference::AtMerge
                };
                if !known.is_empty() {
                    return Err(known.error("expected known(admit) or known(at(level k))"));
                }
                Some(parsed)
            } else {
                None
            };
            let factorize_delta = body.peek(kw::factorize_delta);
            if factorize_delta {
                body.parse::<kw::factorize_delta>()?;
            }
            let rejoin_payload = factorize_delta && body.peek(kw::rejoin_payload);
            if rejoin_payload {
                body.parse::<kw::rejoin_payload>()?;
            }
            let query;
            syn::braced!(query in body);
            variants.push(Variant {
                rule,
                delta,
                order,
                authored,
                steps,
                min_driven,
                difference,
                factorize_delta,
                rejoin_payload,
                query: query.parse()?,
            });
            if !query.is_empty() {
                return Err(query.error("unexpected variant text"));
            }
        }
        Ok(Self {
            strata,
            variants,
            deltas,
            driver,
        })
    }
}
impl ToTokens for Program {
    fn to_tokens(&self, tokens: &mut TokenStream) {
        let strata = &self.strata;
        let variants = &self.variants;
        let deltas = &self.deltas;
        let driver = self.driver;
        let variants = variants.iter().map(|v| {
            let rule = syn::LitInt::new(&v.rule.to_string(), proc_macro2::Span::call_site());
            let query = &v.query;
            let kind = v
                .delta
                .map(|p| {
                    let p = syn::LitInt::new(&p.to_string(), proc_macro2::Span::call_site());
                    quote!(delta #p)
                })
                .unwrap_or(quote!(seed));
            let order = v.order.iter().map(|position| {
                syn::LitInt::new(&position.to_string(), proc_macro2::Span::call_site())
            });
            let authored = v.authored.then(|| quote!(authored));
            let steps = (!v.steps.is_empty()).then(|| {
                let steps = &v.steps;
                quote!(steps [#(#steps),*])
            });
            let min_driven = v.min_driven.iter().map(|site| {
                let site = site.iter().map(|&i| syn::Index::from(i));
                quote!(min_driven(#(#site),*))
            });
            let known = v.difference.map(|site| match site {
                Difference::AtMerge => quote!(known(admit)),
                Difference::At(_) => quote!(known(#site)),
            });
            let factorize_delta = v.factorize_delta.then(|| quote!(factorize_delta));
            let factorize_delta = if v.rejoin_payload { quote!(#factorize_delta rejoin_payload) } else { quote!(#factorize_delta) };
            quote!(variant #rule #kind order [#(#order),*] #authored #steps #(#min_driven)* #known #factorize_delta { #query })
        });
        let deltas = deltas.iter().map(|d| {
            let Delta { relation, name } = d;
            quote!(delta #relation = #name;)
        });
        tokens.extend(
            quote!(#strata seminaive { scheme seminaive_covering; driver #driver; #(#deltas)* #(#variants)* }),
        );
    }
}
/// Check the permutation; `QueryChecker` separately checks its body's dependencies.
/// A DL-RejoinPayload variant also orders its synthetic re-read (entry = body length).
pub fn variant_order<'a>(query: &Query, variant: &'a Variant) -> syn::Result<&'a [usize]> {
    let length = query.body.len() + usize::from(variant.rejoin_payload);
    let order = &variant.order;
    ensure(
        order.len() == length
            && order.iter().copied().collect::<BTreeSet<_>>() == (0..length).collect(),
        query,
        "variant order must cover every source occurrence exactly once",
    )?;
    Ok(order)
}

// A successful scope check on the permuted query alone cannot detect a
// macro silently switching between an enclosing Rust name and a query name.
// Compare the actual binders at that occurrence, not its ordinal: exchanging
// two earlier reads need not change the environment. CQ-Atom binds all bare
// arguments simultaneously; a let/for RHS does not see its own pattern.
fn check_opaque_scopes(source: &Query, variant: &Variant) -> syn::Result<()> {
    use cq_syntax::rust;

    fn visible(query: &Query, position: usize) -> BTreeSet<String> {
        let mut names = BTreeSet::new();
        let end = position + usize::from(query.body[position].atom().is_some());
        for item in query.body.iter().take(end) {
            if let Some(atom) = item.atom() {
                names.extend(atom.variables().map(symbol_name));
            } else if let Some(step) = item.rust_step() {
                names.extend(step.bindings.iter().map(symbol_name));
            }
        }
        names
    }

    if variant.order.iter().copied().eq(0..source.body.len()) {
        return Ok(());
    }
    for (position, item) in variant.query.body.iter().enumerate() {
        let opaque = match item {
            BodyItem::Positive { atom } => atom.args.iter().any(|arg| {
                rust::variable(arg).is_none()
                    && !matches!(arg, syn::Expr::Infer(_) | syn::Expr::Lit(_))
                    && rust::free_variables(arg).opaque
            }),
            _ => item.rust_step().is_some_and(|step| step.free_variables.opaque),
        };
        if opaque {
            let original = variant.source_occurrence(variant.order[position]);
            ensure(
                visible(source, original) == visible(&variant.query, position),
                item,
                "variant changes the query bindings visible to opaque Rust",
            )?;
        }
    }
    Ok(())
}

/// Formal rule DL-Delta: check variant erasure and coverage of changing positions.
fn check_variants(program: &Program, analysis: &Analysis) -> syn::Result<()> {
    let p = &program.strata.source;
    let variants = &program.variants;
    let mut seen = BTreeSet::new();
    let mut declarations = p.declarations.clone();
    for delta in &program.deltas {
        let mut declaration =
            p.declarations[analysis.positions[&symbol_name(&delta.relation)]].clone();
        declaration.name = delta.name.clone();
        declarations.push(declaration);
    }
    let mut checker = QueryChecker::new(p, &declarations);
    for v in variants {
        ensure(v.rule < p.rules.len(), p, "invalid variant rule index")?;
        seen.insert((v.rule, v.delta));
        let positions = &analysis.changing_positions[v.rule];
        ensure(
            match v.delta {
                Some(i) => positions.contains(&i),
                None => positions.is_empty(),
            },
            p,
            "incorrect seed/delta classification",
        )?;
        // Check complete declared schemas and CQ scope independently of erasure.
        checker.check(&v.query)?;
        let order = variant_order(&p.rules[v.rule], v)?;
        // Formal rule DL-StepAdvice: advice is occurrence metadata, never a
        // replacement for the checked semi-naive cover or its erased query.
        ensure(
            v.authored || (v.steps.is_empty() && v.min_driven.is_empty()),
            p,
            "step advice requires an authored variant",
        )?;
        for occurrence in v
            .steps
            .iter()
            .map(|step| step.occurrence)
            .chain(v.min_driven.iter().flatten().copied())
        {
            ensure(
                matches!(
                    p.rules[v.rule].body.get(occurrence),
                    Some(BodyItem::Positive { .. })
                ),
                p,
                "step advice names no source positive occurrence",
            )?;
        }
        for site in &v.min_driven {
            ensure(
                site.len() >= 2 && site.iter().collect::<BTreeSet<_>>().len() == site.len(),
                p,
                "min_driven requires distinct positive occurrences",
            )?;
        }
        if let Some(Difference::At(level)) = v.difference {
            let reads = p.rules[v.rule]
                .body
                .iter()
                .filter(|item| matches!(item, BodyItem::Positive { .. }))
                .count();
            ensure(
                (1..=reads).contains(&level),
                p,
                "difference(at(level k)) names no positive read of the rule",
            )?;
        }
        ensure(
            !v.factorize_delta || can_factor_delta(v),
            &v.query,
            "factorize_delta names a variant without a key-factored delta root",
        )?;
        ensure(
            v.query.body.len() == order.len(),
            &v.query,
            "variant changed body coverage",
        )?;
        // Formal rule DL-RejoinPayload: drop the synthetic re-read, which must read
        // the changing occurrence with its source arguments, after restoring
        // them into the root, whose other arguments are those or wildcards.
        let mut erased = v.query.clone();
        let mut order = order.to_vec();
        if let Some(reread) = v.rejoin_payload_occurrence() {
            ensure(
                v.factorize_delta && v.authored && v.delta.is_some() && order.first() == v.delta.as_ref(),
                &v.query,
                "rejoin_payload requires an authored, factored delta-first variant",
            )?;
            let at = order.iter().position(|&entry| entry == reread).expect("checked order");
            let mut body: Vec<_> = erased.body.into_iter().collect();
            let (BodyItem::Positive { atom: restored }, Some(BodyItem::Positive { atom: root })) =
                (body.remove(at), body.first_mut())
            else {
                return Err(syn::Error::new_spanned(&v.query, "rejoin_payload reads must be positive"));
            };
            ensure(
                restored.relation == root.relation
                    && restored.args.len() == root.args.len()
                    && root.args.iter().zip(restored.args.iter()).all(|(a, b)| a == b || wildcard(a)),
                &v.query,
                "rejoin_payload re-read must restore its root's wildcard arguments",
            )?;
            root.args = restored.args;
            erased.body = body.into_iter().collect();
            order.remove(at);
        }
        if let Some(i) = v.delta {
            let original = &p.rules[v.rule].body[i];
            let BodyItem::Positive { atom: original } = original else {
                unreachable!()
            };
            let position = order
                .iter()
                .position(|&position| position == i)
                .expect("complete order");
            let Some(BodyItem::Positive { atom }) = erased.body.iter_mut().nth(position) else {
                return Err(syn::Error::new_spanned(p, "missing delta atom"));
            };
            ensure(
                atom.relation == analysis.deltas[&symbol_name(&original.relation)],
                atom.clone(),
                "delta read name changed",
            )?;
            atom.relation = original.relation.clone();
        }
        let mut body: Vec<_> = erased.body.into_iter().collect();
        let mut positions = order.to_vec();
        for target in 0..positions.len() {
            while positions[target] != target {
                let source = positions[target];
                body.swap(target, source);
                positions.swap(target, source);
            }
        }
        erased.body = body.into_iter().collect();
        let expected = &p.rules[v.rule];
        ensure(
            &erased == expected,
            &v.query,
            "variant erasure differs from the rule",
        )?;
        check_opaque_scopes(expected, v)?;
    }
    for i in 0..p.rules.len() {
        let positions = &analysis.changing_positions[i];
        if positions.is_empty() {
            ensure(seen.contains(&(i, None)), p, "missing seed variant")?;
        }
        for position in positions {
            ensure(
                seen.contains(&(i, Some(*position))),
                p,
                "missing changing-position variant",
            )?;
        }
    }
    Ok(())
}
#[derive(Clone, Debug)]
pub struct Analysis {
    pub graph: Graph,
    pub positions: BTreeMap<String, usize>,
    pub dependencies: Vec<(usize, usize, bool)>,
    pub components: Vec<Vec<usize>>,
    pub component: Vec<Option<usize>>,
    pub changing_positions: Vec<Vec<usize>>,
    pub deltas: BTreeMap<String, Ident>,
}
pub mod contract {
    use super::*;
    pub fn check(program: &Program) -> syn::Result<Analysis> {
        let strata::Analysis {
            graph,
            positions,
            dependencies,
            components,
            component,
            changing_positions,
        } = strata::contract::check(&program.strata)?;
        let p = &program.strata.source;
        let mut deltas = BTreeMap::new();
        let mut fresh = Fresh::new(p);
        for delta in &program.deltas {
            let index = graph.index(&delta.relation)?;
            ensure(
                has_delta(p, &p.declarations[index]),
                &delta.relation,
                "delta declarations must name IDB relations or views of IDB relations",
            )?;
            ensure(
                deltas
                    .insert(symbol_name(&delta.relation), delta.name.clone())
                    .is_none(),
                &delta.relation,
                "duplicate delta declaration for relation",
            )?;
            ensure(
                fresh.reserve(&delta.name),
                &delta.name,
                "delta relation name must be fresh in the complete source",
            )?;
        }
        for declaration in &p.declarations {
            ensure(
                !has_delta(p, declaration) || deltas.contains_key(&symbol_name(&declaration.name)),
                declaration,
                "missing IDB delta declaration",
            )?;
        }
        let analysis = Analysis {
            graph,
            positions,
            dependencies,
            components,
            component,
            changing_positions,
            deltas,
        };
        check_variants(program, &analysis)?;
        Ok(analysis)
    }
}
/// Preserve the immediate Strata program while independently admitting decisions.
pub fn check_rewrite(source: &Program, target: &Program) -> syn::Result<()> {
    contract::check(source)?;
    contract::check(target)?;
    check_rewrite_admitted(source, target)
}
// The stage runner has already checked both language contracts.
fn check_rewrite_admitted(source: &Program, target: &Program) -> syn::Result<()> {
    ensure(
        source.strata == target.strata,
        target,
        "seminaive rewrite changed the strata program",
    )
}
/// The rewrite callback assumes `cq_stage::run` checked both contracts.
/// Standalone callers must use the public free [`check_rewrite`] function.
impl cq_stage::Language for Program {
    fn check(&self) -> syn::Result<()> {
        contract::check(self).map(|_| ())
    }
    fn check_rewrite(source: &Self, target: &Self) -> syn::Result<()> {
        check_rewrite_admitted(source, target)
    }
}
