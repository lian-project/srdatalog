//! Enumerate (fresh row, distance) before enumerating witnesses. Each lane
//! replays one checked rule against the current full views. There is no
//! uniqueness assumption: a failed choice ends speculation, not the join.
use super::*;
use cq_syntax::{
    Atom,
    constraint::{Comparison, Constraint, Term},
    rust, symbol_name,
};
use round::{cq::BodyItem, expansion::Branch};
use std::{
    hash::{DefaultHasher, Hash, Hasher},
    sync::atomic::{AtomicUsize, Ordering},
};
use syn::Expr;

struct Probes<'a> {
    program: &'a Program,
    stratum: usize,
    views: Vec<(&'a Ident, &'a Type)>,
}

fn value(arg: &Expr, bound: &BTreeSet<String>) -> Option<TokenStream> {
    if let Some(id) = rust::variable(arg) {
        bound.contains(&symbol_name(id)).then(|| quote!(*#id))
    } else {
        (!matches!(arg, Expr::Infer(_))).then(|| quote!(#arg))
    }
}

impl<'a> Probes<'a> {
    fn parameter(&mut self, host: &'a Ident, word: &'a Type) -> Ident {
        let index = self.views.iter().position(|(id, _)| *id == host).unwrap_or_else(|| {
            self.views.push((host, word));
            self.views.len() - 1
        });
        local("probe", index)
    }

    fn relation(&self, atom: &Atom) -> Option<usize> {
        let r = self
            .program
            .context
            .relations
            .iter()
            .position(|r| symbol_name(&r.declaration.name) == symbol_name(&atom.relation))?;
        device(self.program).relations[r].input.columns.iter().all(|c| c.codec.is_none()).then_some(r)
    }

    fn negative(&mut self, atom: &Atom, bound: &BTreeSet<String>) -> Option<TokenStream> {
        let r = self.relation(atom)?;
        let keys = &self.program.context.strata[self.stratum].keys;
        // Never interpret a missing positive witness as proof of negation.
        // Require the actual, exact, frozen projection and search *all* runs.
        let key = keys.iter().find(|k| {
            k.relation == r
                && k.filters.is_empty()
                && k.equalities.is_empty()
                && k.columns.iter().copied().eq(atom
                    .args
                    .iter()
                    .enumerate()
                    .filter_map(|(c, a)| (!matches!(a, Expr::Infer(_))).then_some(c)))
        })?;
        let k = negation(self.program, self.stratum, key).ok()?;
        let view = self.parameter(&key.name, &device(self.program).negations[k].word);
        let xs = key.columns.iter().map(|&c| value(&atom.args[c], bound)).collect::<Option<Vec<_>>>()?;
        let n = xs.len() as u32;
        Some(quote! {
            let __cq_key = [#((#xs) as i64),*];
            if prefix_rows(#view, __cq_key.as_ptr(), #n) != 0 { return (__cq_seed, false); }
        })
    }

    fn positive(
        &mut self,
        atom: &Atom,
        bound: &mut BTreeSet<String>,
        cuts: &[(Ident, Ident)],
    ) -> Option<TokenStream> {
        let r = self.relation(atom)?;
        let ctx = &self.program.context;
        // A subtree aliases the full base buffer, *not* a packed suffix.
        // Recover all fixed columns before choosing a physical order.
        let restored;
        // Repeat views have their own filtered layout; restoring them on
        // the base could lose an equality involving a projected wildcard.
        let (r, args) = if let Some((view, base)) = ctx.view(r).filter(|(v, _)| v.repeats().is_empty()) {
            if !view.predicates.is_empty() { return None; }
            if device(self.program).relations[base].input.columns.iter().any(|c| c.codec.is_some()) {
                return None;
            }
            restored = view.restore(&atom.args).ok()?;
            (base, &restored)
        } else {
            (r, &atom.args)
        };
        // Select the longest available equality prefix. With none, an
        // ordered upper cut on column zero can still provide a predecessor.
        let (index, layout, width, upper) = ctx
            .layouts
            .iter()
            .enumerate()
            .filter(|(_, l)| l.relation == r)
            .filter_map(|(i, l)| {
                let width = l.columns.iter().take_while(|&&c| value(&args[c], bound).is_some()).count();
                let upper = if width != 0 {
                    None
                } else {
                    let first = rust::variable(&args[*l.columns.first()?])?;
                    Some(
                        &cuts
                            .iter()
                            .find(|(low, high)| low == first && bound.contains(&symbol_name(high)))?
                            .1,
                    )
                };
                Some((i, l, width, upper))
            })
            .max_by_key(|t| t.2)?;
        let view = self.parameter(&layout.host, &device(self.program).layouts[index].word);
        let xs = if let Some(hi) = upper {
            vec![quote!(*#hi)]
        } else {
            layout.columns[..width].iter().map(|&c| value(&args[c], bound)).collect::<Option<_>>()?
        };
        let n = xs.len() as u32;
        let predecessor = upper.is_some();
        let mut code = quote! {
            let __cq_key = [#((#xs) as i64),*];
            let (__cq_run, __cq_j) = ::gpu_datalog_runtime::expansion::witness(
                #view, __cq_key.as_ptr(), #n, #predecessor);
            if __cq_run == #view.keys.run_count { return (__cq_seed, false); }
        };
        for (physical, &c) in layout.columns.iter().enumerate().skip(width) {
            let arg = &args[c];
            if matches!(arg, Expr::Infer(_)) {
                continue;
            }
            let pos = physical as u32;
            let read = quote!(decode_key(#view, __cq_run, __cq_j, #pos));
            if let Some(v) = value(arg, bound) {
                code.extend(quote!(if #read != (#v) as i64 { return (__cq_seed, false); }));
            } else {
                let id = rust::variable(arg)?;
                let ty = &ctx.relations[r].declaration.columns[c].ty;
                bound.insert(symbol_name(id));
                code.extend(quote!(let #id = &(#read as #ty);));
            }
        }
        Some(code)
    }

    fn branch(&mut self, b: &Branch) -> Option<TokenStream> {
        let q = &self.program.storage.seminaive.strata.source.rules[b.rule];
        let BodyItem::Positive { atom } = &q.body[b.read] else { return None };
        let r = self.relation(atom)?;
        let ctx = &self.program.context;
        let layout = &ctx.layouts[ctx.relations[r].providers.canonical_layout()];
        let mut bound = BTreeSet::new();
        let mut code = TokenStream::new();
        let field = |column| {
            let pos = layout.columns.iter().position(|&c| c == column).unwrap();
            quote!(::gpu_datalog_runtime::expansion::field(__cq_rows, __cq_seed, #pos))
        };
        for (c, arg) in atom.args.iter().enumerate() {
            if let Some(id) = rust::variable(arg) {
                bound.insert(symbol_name(id));
                if c == b.point {
                    continue;
                }
                let read = field(c);
                let ty = &ctx.relations[r].declaration.columns[c].ty;
                code.extend(quote!(let #id = &(#read as #ty);));
            }
        }
        let start = field(b.point);
        let old = rust::variable(&atom.args[b.point])?;
        let stride = rust::variable(&atom.args[b.stride])?;
        code.extend(if let Some(words) = &b.words {
            quote! {
                let #words = __cq_dictionary.0;
                let __cq_address = #words.dec_u(#start as u32)
                    .wrapping_add((__cq_lane as u64).wrapping_mul(#words.dec_u(*#stride)));
                let #old = &(if __cq_lane == 0 { #start as u32 } else { #words.lookup_u(__cq_address) });
                if *#old == ::gpu_datalog_runtime::expansion::MISSING { return (__cq_seed, false); }
            }
        } else {
            quote!(let #old = &(#start as u32).wrapping_add(__cq_lane.wrapping_mul(*#stride));)
        });
        let mut cuts = Vec::new();
        for item in &q.body {
            if let BodyItem::Constraint(c) = item {
                c.column_bounds(&mut |lo, hi, _| cuts.push((lo.clone(), hi.clone())));
            }
        }
        // Grow the set of probeable keys to a fixed point. An atom written
        // before its index key is known may use a later join's output. Keep
        // the original order whenever it is executable; never scan a product.
        let mut pending = Vec::new();
        let mut computed = BTreeSet::new();
        for (i, item) in q.body.iter().enumerate() {
            if i == b.read {
                continue;
            }
            if let BodyItem::Let(l) = item {
                let syn::Pat::Ident(pat) = &l.pattern else { return None };
                computed.insert(symbol_name(&pat.ident));
            }
            pending.push((i, item));
        }
        let mut unpinned = BTreeSet::new();
        while !pending.is_empty() {
            let mut chosen = None;
            for (slot, &(i, item)) in pending.iter().enumerate() {
                let tokens = match item {
                    BodyItem::Positive { atom } => {
                        // A computed column is an input, never a witness binder.
                        let names = || atom.args.iter().filter_map(rust::variable).map(symbol_name);
                        if !computed.is_empty() && names().any(|v| computed.contains(&v)) {
                            continue;
                        }
                        let Some(probe) = self.positive(atom, &mut bound, &cuts) else { continue };
                        if !unpinned.is_empty() {
                            for v in names() {
                                unpinned.remove(&v);
                            }
                        }
                        probe
                    }
                    BodyItem::Let(l) => {
                        let syn::Pat::Ident(pat) = &l.pattern else { return None };
                        let id = &pat.ident;
                        let expr = &l.expression;
                        if slot != 0 {
                            let free = rust::free_variables(expr);
                            if free.opaque
                                || free.names.iter().any(|name| {
                                    !b.words.as_ref().is_some_and(|w| symbol_name(w) == *name)
                                        && (!bound.contains(name) || unpinned.contains(name))
                                })
                            {
                                continue;
                            }
                        }
                        let name = symbol_name(id);
                        computed.remove(&name);
                        if matches!(rust::unparen(expr), Expr::MethodCall(m)
                        if m.method == "lookup_u" || m.method == "lookup_n")
                        {
                            unpinned.insert(name.clone());
                        }
                        bound.insert(name);
                        let hint = l.annotation.as_ref().map(|a| {
                            let ty = &a.ty;
                            quote!(: &#ty)
                        });
                        // Never decode a missing lookup. An existing code is
                        // the inverse of dec_u on this dictionary; the ordinary
                        // positive atom still has to pin it in the snapshot.
                        let check = (b.words.is_some() && i == b.next).then(|| quote! {
                        if *#id == ::gpu_datalog_runtime::expansion::MISSING { return (__cq_seed, false); }
                    });
                        quote!(let #id #hint = &(#expr); #check)
                    }
                    // Residual predicates don't introduce keys. Wait for every
                    // preceding binder and pin before evaluating them.
                    _ if slot != 0 => continue,
                    BodyItem::Negation(n) => self.negative(&n.atom, &bound)?,
                    BodyItem::Filter(f) => {
                        let expr = &f.condition;
                        quote!(if !(#expr) { return (__cq_seed, false); })
                    }
                    BodyItem::Constraint(Constraint::Compare {
                        left: Term::Variable(x),
                        comparison,
                        right: Term::Variable(y),
                    }) => {
                        let op = if matches!(comparison, Comparison::Eq(_)) {
                            quote!(==)
                        } else {
                            quote!(#comparison)
                        };
                        quote!(if !(*#x #op *#y) { return (__cq_seed, false); })
                    }
                    _ => return None,
                };
                chosen = Some((slot, tokens));
                break;
            }
            let (slot, tokens) = chosen?;
            pending.remove(slot);
            code.extend(tokens);
        }
        let args = layout.columns.iter().map(|&c| &q.head.args[c]);
        let arity = layout.columns.len() as u32;
        Some(quote! {
            #code
            let __cq_head = [#((#args) as i64),*];
            let (__cq_key, _, __cq_fits) = encode_prefix(__cq_rows, __cq_head.as_ptr(), #arity);
            (__cq_key, __cq_fits)
        })
    }
}

pub(super) fn chain(
    program: &Program, stratum: usize, relation: usize, variant: usize,
    inputs: &crate::rule_inputs::Inputs,
) -> Option<(TokenStream, TokenStream)> {
    let mut probes = Probes { program, stratum, views: vec![] };
    let inc = &program.storage.seminaive;
    let v = &inc.variants[variant];
    let q = &inc.strata.source.rules[v.rule];
    let read = v.delta?;
    let BodyItem::Positive { atom } = &q.body[read] else { return None };
    let ctx = &program.context;
    let r = probes.relation(atom)?;
    let layout = &ctx.layouts[ctx.relations[r].providers.canonical_layout()];
    let mut bound = BTreeSet::new();
    let mut code = TokenStream::new();
    for (pos, &c) in layout.columns.iter().enumerate() {
        if let Some(id) = rust::variable(&atom.args[c]) {
            let ty = &ctx.relations[r].declaration.columns[c].ty;
            bound.insert(symbol_name(id));
            code.extend(quote! {
                let #id = &(::gpu_datalog_runtime::expansion::field(__cq_rows, __cq_seed, #pos) as #ty);
            });
        }
    }
    for (i, item) in q.body.iter().enumerate() {
        if i == read { continue; }
        let BodyItem::Positive { atom } = item else { return None };
        // Only materialized relations. Constant-only views alias the base
        // layout and can have a capture that is not a kernel parameter.
        if ctx.view(probes.relation(atom)?).is_some_and(|(view, _)| view.repeats().is_empty()) {
            return None;
        }
        code.extend(probes.positive(atom, &mut bound, &[])?);
    }
    let args = layout.columns.iter().map(|&c| &q.head.args[c]);
    let arity = layout.columns.len() as u32;
    code.extend(quote! {
        let __cq_head = [#((#args) as i64),*];
        let (key, _, fits) = encode_prefix(__cq_rows, __cq_head.as_ptr(), #arity);
        (key, fits)
    });
    emit(probes, relation, vec![code], None, inputs, true)
}

pub(super) fn lower<'b>(
    program: &Program,
    stratum: usize,
    relation: usize,
    branches: impl Iterator<Item = &'b Branch>,
    inputs: &crate::rule_inputs::Inputs,
) -> Option<(TokenStream, TokenStream)> {
    let mut probes = Probes { program, stratum, views: vec![] };
    let mut bodies = Vec::new();
    let mut words = None;
    for b in branches {
        let before = probes.views.len();
        // Bound the kernel parameter block as well as per-warp work.
        if let Some(body) = probes.branch(b).filter(|_| probes.views.len() <= 12) {
            bodies.push(body);
            words = b.words.as_ref();
        } else {
            probes.views.truncate(before);
        }
    }
    emit(probes, relation, bodies, words, inputs, false)
}

fn emit(
    probes: Probes<'_>, relation: usize, bodies: Vec<TokenStream>, words: Option<&Ident>,
    inputs: &crate::rule_inputs::Inputs, chain: bool,
) -> Option<(TokenStream, TokenStream)> {
    let program = probes.program;
    let stratum = probes.stratum;
    let trace = std::env::var_os("CQ_GPU_SEQUENCE_DUMP").is_some();
    if bodies.is_empty() {
        if trace {
            eprintln!("gpu_distance_declined\trelation={relation}\tno complete access path");
        }
        return None;
    }
    let (dict_param, dict_arg, dict_host) = if let Some(place) = words {
        let Some(slot) = inputs.dictionary(place) else {
            if trace {
                eprintln!("gpu_distance_declined\trelation={relation}\tno staged dictionary");
            }
            return None;
        };
        (
            quote!(__cq_dictionary: ::gpu_datalog_runtime::expansion::Dictionary,),
            quote!(__cq_dictionary,),
            quote!(::gpu_datalog_runtime::expansion::Dictionary(#slot.0),),
        )
    } else {
        Default::default()
    };
    static NEXT: AtomicUsize = AtomicUsize::new(0);
    let mut hash = DefaultHasher::new();
    quote!(#(#bodies)*).to_string().hash(&mut hash);
    let module =
        format_ident!("__cq_distance_{:016x}_{}", hash.finish(), NEXT.fetch_add(1, Ordering::Relaxed));
    let ctx = &program.context;
    let name = ctx.relations[relation].declaration.name.to_string();
    if trace {
        eprintln!("gpu_distance\trelation={name}\tbranches={}\tviews={}\tchain={chain}", bodies.len(), probes.views.len());
    }
    let canonical = ctx.relations[relation].providers.canonical_layout();
    let row_word = &device(program).layouts[canonical].word;
    let rows = &ctx.layouts[canonical].host;
    let state = local("layout", canonical);
    let fresh = local("fresh", relation);
    let policy = local("expansion", relation);
    let generics: Vec<_> = (0..probes.views.len()).map(|i| format_ident!("V{i}")).collect();
    let params: Vec<_> = (0..probes.views.len()).map(|i| local("probe", i)).collect();
    let hosts = probes.views.iter().map(|v| v.0);
    let words = probes.views.iter().map(|v| v.1);
    let signature =
        quote!(#dict_param __cq_rows: RadixLayoutView<W, u64>, #(#params: RadixLayoutView<#generics, u64>,)*);
    let args = quote!(#dict_arg __cq_rows, #(#params,)*);
    let types = quote!(W: Word + Copy, #(#generics: Word + Copy,)*);
    let clauses: Vec<_> = (0..bodies.len()).map(|i| local("derive", i)).collect();
    let (threads, derive) = if chain {
        let step = &clauses[0];
        (128usize, quote! {
            let i = thread::index_1d().get() as usize;
            if i >= n { return; }
            unsafe {
                let mut row = *seeds.add(i);
                *out.add(i) = row;
                let mut hop = 0;
                while hop < budget {
                    let (next, ok) = #step(#args row, 0);
                    if !ok { break; }
                    let j = DeviceAtomicU32::from_ptr(added).fetch_add(1, Relaxed);
                    *out.add(n + j as usize) = next;
                    row = next;
                    hop += 1;
                }
            }
        })
    } else {
        (4usize, quote! {
            let i = thread::index_1d().get() as usize / 32;
            if i >= n { return; }
            let lane = warp::lane_id() as u32;
            unsafe {
                let seed = *seeds.add(i);
                if lane == 0 { *out.add(i) = seed; }
                let mut result = (seed, false);
                #(if lane < budget && !result.1 { result = #clauses(#args seed, lane); })*
                let valid = warp::ballot_sync(u32::MAX, result.1);
                if lane < (!valid).trailing_zeros() {
                    let j = DeviceAtomicU32::from_ptr(added).fetch_add(1, Relaxed);
                    *out.add(n + j as usize) = result.0;
                }
            }
        })
    };
    let setup = quote! {
        #[::cuda_device::cuda_module]
        mod #module {
            use ::cuda_device::{kernel, launch_bounds, launch_contract, device, thread, warp,
                atomic::{AtomicOrdering::Relaxed, DeviceAtomicU32}};
            #[allow(unused_imports)]
            use ::gpu_relational_runtime::{Word, RadixLayoutView,
                radix_directory_run::device::{decode_key, encode_prefix, prefix_rows}};
            #(
                #[device]
                #[allow(non_snake_case, unused_variables, unused_parens)]
                unsafe fn #clauses<#types>(#signature __cq_seed: W, __cq_lane: u32) -> (W, bool) {
                    unsafe { #bodies }
                }
            )*
            #[kernel]
            #[launch_bounds(128)]
            #[launch_contract(domain=1,block=(128,1,1))]
            pub fn derive_prefix<#types>(#signature seeds: *const W, n: usize, budget: u32, out: *mut W, added: *mut u32) {
                #derive
            }
        }
        let mut #policy = (!#chain || ::gpu_datalog_runtime::expansion::joined_walks())
            .then(|| ::gpu_datalog_runtime::expansion::Expansion::<#module::LoadedModule>::for_branch(#chain));
    };
    let publish = quote! {
        let #fresh = if let Some(policy) = &mut #policy { unsafe { policy.publish(&#state, #fresh, __cq_gpu_round, #name,
            || Ok(#module::load(__cq_gpu_pool.context())?),
            |m, seeds, n, budget, out, count| {
                if ::gpu_relational_runtime::profiling() {
                    ::gpu_relational_runtime::profile_enter(&__cq_gpu_pool, #stratum, "prefix", #name);
                }
                let grid = ::cuda_core::LaunchConfig1D::new(n.div_ceil(#threads) as u32, 128, 0);
                m.derive_prefix(__cq_gpu_pool.stream(), &m.prepare_derive_prefix::<#row_word, #(#words),*>(grid)?,
                    #dict_host #rows.view_on(&__cq_gpu_pool)?, #(#hosts.view_on(&__cq_gpu_pool)?,)*
                    seeds, n, budget, out, count)?;
                Ok(())
            })? } } else { #fresh };
    };
    Some((setup, publish))
}
