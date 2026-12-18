//! Residual arguments for CK-DL-ShardStorage. Global policies describe new
//! demands too. A heterogeneous recording instead has a finite, exact domain:
//! there is no evidence for choosing a provider at an unseen address.
use super::{RUN_LAYOUT, SHARDED_LAYOUT, storage};
use cq_datalog_support::ensure;
use cq_stage::Invocation;
use quote::quote;
use std::collections::BTreeMap;
use syn::{
    Ident, Token,
    parse::{Parse, ParseStream},
};

#[derive(Clone, Copy, PartialEq, Eq)]
enum Choice {
    Native,
    Sharded,
    Runs,
}

impl Parse for Choice {
    fn parse(input: ParseStream<'_>) -> syn::Result<Self> {
        let name: Ident = input.parse()?;
        if name == "runs" {
            Ok(Self::Runs)
        } else if name == "sharded" {
            Ok(Self::Sharded)
        } else if name == "native" {
            Ok(Self::Native)
        } else {
            Err(syn::Error::new_spanned(name, "unknown layout provider"))
        }
    }
}

// A full permutation, not just the lookup set: payload order is observable
// in the provider type. Full and delta can share the same key and columns.
#[derive(PartialEq, Eq, PartialOrd, Ord)]
struct Address {
    relation: Ident,
    delta: bool,
    key: usize,
    columns: Vec<usize>,
}

impl Parse for Address {
    fn parse(input: ParseStream<'_>) -> syn::Result<Self> {
        let relation = input.parse()?;
        input.parse::<Token![.]>()?;
        let version: Ident = input.parse()?;
        ensure(
            version == "full" || version == "delta",
            &version,
            "expected full or delta",
        )?;
        let args;
        syn::parenthesized!(args in input);
        let key = args.parse::<syn::LitInt>()?.base10_parse()?;
        args.parse::<Token![,]>()?;
        let columns;
        syn::bracketed!(columns in args);
        let columns =
            columns.parse_terminated(|p| p.parse::<syn::LitInt>()?.base10_parse(), Token![,])?;
        Ok(Self {
            relation,
            delta: version == "delta",
            key,
            columns: columns.into_iter().collect(),
        })
    }
}

struct Slot<'a> {
    index: usize,
    delta: bool,
    canonical: bool,
    layout: &'a storage::Layout,
    declaration: &'a super::round::cq::RelationDecl,
}

impl Slot<'_> {
    fn address(&self) -> Address {
        Address {
            relation: self.layout.relation.clone(),
            delta: self.delta,
            key: self.layout.key,
            columns: self.layout.columns.clone(),
        }
    }
}

fn slots(source: &storage::Program) -> impl Iterator<Item = Slot<'_>> {
    let program = &source.incremental.strata.source;
    [(false, &source.layouts), (true, &source.delta_layouts)]
        .into_iter()
        .flat_map(|(delta, layouts)| layouts.iter().enumerate().map(move |(i, l)| (delta, i, l)))
        .filter_map(move |(delta, index, layout)| {
            if layout.key == 0 {
                return None;
            }
            let (i, declaration) = program
                .declarations
                .iter()
                .enumerate()
                .find(|(_, d)| d.name == layout.relation)?;
            if !storage::incremental::has_delta(program, declaration) {
                return None;
            }
            let canonical = !delta && source.providers[i].canonical == Some(index);
            Some(Slot {
                index,
                delta,
                canonical,
                layout,
                declaration,
            })
        })
}

enum Policy {
    Canonical,
    All(Choice),
    Relations(BTreeMap<Ident, (Choice, bool)>),
    Exact(BTreeMap<Address, Choice>),
}

impl Parse for Policy {
    fn parse(input: ParseStream<'_>) -> syn::Result<Self> {
        if input.is_empty() {
            return Ok(Self::Canonical);
        }
        let name: Ident = input.parse()?;
        ensure(name == "layouts", &name, "expected layouts")?;
        let args;
        syn::parenthesized!(args in input);
        input.parse::<Option<Token![,]>>()?;
        if !args.peek(syn::token::Bracket) {
            let choice = args.parse()?;
            ensure(choice != Choice::Native, &name, "expected sharded or runs")?;
            return Ok(Self::All(choice));
        }
        let entries;
        syn::bracketed!(entries in args);
        if entries.peek2(Token![.]) {
            let mut map = BTreeMap::new();
            while !entries.is_empty() {
                let address = entries.parse()?;
                entries.parse::<Token![=>]>()?;
                if map.insert(address, entries.parse()?).is_some() {
                    return Err(entries.error("duplicate physical layout address"));
                }
                if !entries.is_empty() {
                    entries.parse::<Token![,]>()?;
                }
            }
            Ok(Self::Exact(map))
        } else {
            let mut map = BTreeMap::new();
            while !entries.is_empty() {
                let relation = entries.parse()?;
                entries.parse::<Token![=>]>()?;
                if map.insert(relation, (entries.parse()?, false)).is_some() {
                    return Err(entries.error("duplicate layout relation"));
                }
                if !entries.is_empty() {
                    entries.parse::<Token![,]>()?;
                }
            }
            Ok(Self::Relations(map))
        }
    }
}

impl Policy {
    // LayoutReplay.replay: consume each physical binding exactly once. A
    // relation-level assignment instead quantifies over all its keyed slots.
    fn visit(
        self,
        source: &storage::Program,
        mut apply: impl FnMut(Slot<'_>, Choice) -> syn::Result<()>,
    ) -> syn::Result<()> {
        let mut policy = self;
        let explicit = matches!(policy, Self::Relations(_) | Self::Exact(_));
        for slot in slots(source) {
            let name = &slot.layout.relation;
            let choice = match &mut policy {
                Self::Canonical if slot.canonical => Choice::Sharded,
                Self::Canonical => Choice::Native,
                Self::All(choice) => *choice,
                Self::Relations(map) => {
                    let (choice, used) = map
                        .get_mut(name)
                        .ok_or_else(|| syn::Error::new_spanned(name, "missing layout relation"))?;
                    *used = true;
                    *choice
                }
                Self::Exact(map) => map.remove(&slot.address()).ok_or_else(|| {
                    syn::Error::new_spanned(name, "missing or repeated physical layout address")
                })?,
            };
            ensure(
                !slot.canonical || choice != Choice::Native,
                name,
                "IDB canonical layout must be bulk",
            )?;
            let token = &slot.layout.provider.token;
            if token != storage::provider::HASH_SET && token != storage::provider::HASH_MAP {
                ensure(
                    !explicit,
                    token,
                    "layout assignment requires a native hash layout",
                )?;
                continue;
            }
            ensure(
                choice != Choice::Runs || slot.layout.hasher == storage::Hasher::Fx,
                token,
                "layouts(runs) requires the default storage hasher BuildHasherDefault<FxHasher>",
            )?;
            apply(slot, choice)?;
        }
        let unused = match &policy {
            Self::Relations(map) => map.iter().find_map(|(r, (_, used))| (!used).then_some(r)),
            Self::Exact(map) => map.keys().next().map(|a| &a.relation),
            _ => None,
        };
        if let Some(name) = unused {
            return Err(syn::Error::new_spanned(name, "unused layout assignment"));
        }
        Ok(())
    }
}

pub(super) fn rewrite(
    source: &storage::Program,
    args: proc_macro2::TokenStream,
) -> syn::Result<storage::Program> {
    let policy: Policy = syn::parse2(args)?;
    storage::contract::check(source)?;
    let mut target = source.clone();
    policy.visit(source, |slot, choice| {
        let layout = if slot.delta {
            &mut target.delta_layouts
        } else {
            &mut target.layouts
        };
        let layout = &mut layout[slot.index];
        if choice == Choice::Native {
            return Ok(());
        }
        let (token, hasher) = if choice == Choice::Runs {
            (super::run_layout(), storage::Hasher::None)
        } else {
            (super::sharded_layout(), layout.hasher)
        };
        let (key, payload) = storage::layout_schema(slot.declaration, &layout.columns, layout.key);
        layout.provider = storage::Provider {
            ty: storage::provider::spell(&token, &key, &payload, hasher)?,
            token: token.token.clone(),
        };
        layout.hasher = hasher;
        layout.protocol = storage::LayoutProtocol::Bulk;
        storage::provider::declare(&mut target.tokens, token);
        Ok(())
    })?;
    super::check_storage(source, &target)?;
    Ok(target)
}

/// Report labels are not an encoding. Only `rewrites` is executable.
#[derive(Clone)]
pub struct StorageReplay {
    pub layouts: &'static str,
    pub keyed: bool,
    arguments: proc_macro2::TokenStream,
}

impl StorageReplay {
    pub fn rewrites(&self) -> Vec<Invocation> {
        let mut rewrites = Vec::with_capacity(1 + usize::from(self.keyed));
        if self.keyed {
            rewrites.push(syn::parse_quote!(::cq_datalog_hasher::hasher(keyed)));
        }
        rewrites.push(Invocation {
            path: syn::parse_quote!(::cq_datalog_parallel::shard_storage),
            arguments: self.arguments.clone(),
        });
        rewrites
    }
}

fn recorded_choice(slot: &Slot<'_>) -> syn::Result<Choice> {
    let token = &slot.layout.provider.token;
    if token == RUN_LAYOUT {
        Ok(Choice::Runs)
    } else if token == SHARDED_LAYOUT {
        Ok(Choice::Sharded)
    } else if !slot.canonical
        && (token == storage::provider::HASH_SET || token == storage::provider::HASH_MAP)
    {
        Ok(Choice::Native)
    } else {
        Err(syn::Error::new_spanned(
            token,
            "cannot replay parallel storage provider",
        ))
    }
}

/// Recover the executable policy from checked parallel Storage, not from
/// layout ordinals. `planned` is the native Storage after order selection.
pub fn storage_replay(
    recorded: &storage::Program,
    planned: &storage::Program,
) -> syn::Result<StorageReplay> {
    use storage::Hasher;
    let mut hash = None;
    for state in recorded
        .layouts
        .iter()
        .chain(&recorded.delta_layouts)
        .map(|l| l.hasher)
        .chain(recorded.negations.iter().map(|n| n.hasher))
        .filter(|s| *s != Hasher::None)
    {
        if hash.replace(state).is_some_and(|old| old != state) {
            return Err(syn::Error::new_spanned(
                recorded,
                "cannot replay mixed parallel hash states with a global hasher",
            ));
        }
    }
    let keyed = hash == Some(Hasher::Keyed);
    let (mut sharded, mut runs, mut canonical) = (true, true, true);
    for slot in slots(recorded) {
        let choice = recorded_choice(&slot)?;
        ensure(
            !keyed || choice != Choice::Runs,
            &slot.layout.relation,
            "keyed hashing cannot replay sorted runs",
        )?;
        sharded &= choice == Choice::Sharded;
        runs &= choice == Choice::Runs;
        canonical &= choice
            == if slot.canonical {
                Choice::Sharded
            } else {
                Choice::Native
            };
    }
    let (layouts, arguments) = if sharded {
        ("sharded", quote!(layouts(sharded)))
    } else if runs {
        ("runs", quote!(layouts(runs)))
    } else if canonical {
        ("canonical", proc_macro2::TokenStream::new())
    } else {
        let mut entries = proc_macro2::TokenStream::new();
        for slot in slots(recorded) {
            let layout = slot.layout;
            let relation = &layout.relation;
            let version = if slot.delta {
                quote!(delta)
            } else {
                quote!(full)
            };
            let key = syn::Index::from(layout.key);
            let columns = layout.columns.iter().copied().map(syn::Index::from);
            let provider = match recorded_choice(&slot)? {
                Choice::Runs => quote!(runs),
                Choice::Sharded => quote!(sharded),
                Choice::Native => quote!(native),
            };
            entries.extend(quote!(#relation.#version(#key, [#(#columns),*]) => #provider,));
        }
        let args = quote!(layouts([#entries]));
        // Recheck the actual wire form against the adopted order before
        // pricing. The macro checks it again after assembling the routes.
        syn::parse2::<Policy>(args.clone())?.visit(planned, |slot, _| {
            ensure(
                slot.layout.hasher == Hasher::Fx,
                &slot.layout.relation,
                "expected native storage before parallel replay",
            )
        })?;
        ("mixed", args)
    };
    Ok(StorageReplay {
        layouts,
        keyed,
        arguments,
    })
}
