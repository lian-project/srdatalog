//! A rule embeds a MiniLinq program, not a second scheduling language. The
//! boundary owns projection and checked reassembly; the child owns its search.
use super::{
    Library,
    compiler::{Boundary, Compiler},
    relational::Realization,
};
use cq_cost_model::record::{ExportError, Result};
use cq_datalog_configuration::passes;
use cq_datalog_incremental::OrderAtom;
use cq_lang_datalog_round::{Program, incremental::strata};
use cq_lang_structures::physical::Program as Physical;
use cq_schedule::symbolic::Search;
use cq_stage::Language;
use quote::{ToTokens, quote};
use std::rc::Rc;
use syn::{
    Ident, Token,
    parse::{ParseStream, Parser},
};

struct Rule {
    label: Ident,
    delta: Option<OrderAtom>,
}

impl Rule {
    fn parse(p: ParseStream) -> syn::Result<Self> {
        let label = p.parse()?;
        p.parse::<Token![,]>()?;
        let version = p.parse::<Ident>()?;
        let delta = if version == "seed" {
            None
        } else if version == "delta" {
            let body;
            syn::parenthesized!(body in p);
            let atom = body.parse::<OrderAtom>()?;
            if atom.columns.is_some() || !body.is_empty() {
                return Err(body.error("expected a single delta occurrence"));
            }
            Some(atom)
        } else {
            return Err(syn::Error::new(
                version.span(),
                "expected seed or delta(Relation@clause)",
            ));
        };
        p.parse::<Token![,]>()?;
        Ok(Self { label, delta })
    }

    fn hole(&self, program: &Program) -> Result<usize> {
        let inc = &program.storage.incremental;
        let source = &inc.strata.source;
        let rule = source
            .labels
            .iter()
            .position(|l| l.as_ref() == Some(&self.label))
            .ok_or_else(|| ExportError(format!("no rule named `{}`", self.label)))?;
        let delta = if let Some(atom) = &self.delta {
            // As in Incremental advice, @n is an authored body clause, NOT a
            // position in the reordered or view-specialized CQ.
            let erased = source
                .specialized()
                .then(|| strata::views::erase(&inc.strata))
                .transpose()?;
            let authored = &erased.as_ref().unwrap_or(&inc.strata).source.rules[rule];
            let position = atom.resolve_in(&authored.body)?;
            Some(
                strata::source::views::clause_map(authored, &source.rules[rule])[position]
                    .ok_or_else(|| {
                        ExportError("delta occurrence was removed by specialization".into())
                    })?,
            )
        } else {
            None
        };
        let mut hits = program
            .context
            .strata
            .iter()
            .flat_map(|s| s.seeds.iter().chain(&s.steps))
            .filter(|r| {
                let v = &inc.variants[r.variant];
                v.rule == rule && v.delta == delta
            });
        let Some(hit) = hits.next().filter(|_| hits.next().is_none()) else {
            return Err(ExportError(format!(
                "expected one matching version of `{}`",
                self.label
            )));
        };
        Ok(hit.hole)
    }
}

impl Boundary for Physical {
    fn path() -> syn::Path {
        syn::parse_quote!(::cq_datalog::passes::restore_physical)
    }
    fn fresh(&self) -> Self {
        self.clone()
    }
    fn same(&self, other: &Self) -> bool {
        self == other
    }
    fn packet(&self, output: &Self) -> proc_macro2::TokenStream {
        let guard = passes::token_hash(passes::physical_schema(self).to_token_stream());
        let selected = passes::physical_schema(output);
        quote!(#guard; #selected)
    }
    fn restore(&self, args: proc_macro2::TokenStream) -> syn::Result<Self> {
        passes::restore_physical(self, args)
    }
}

impl Boundary for Realization {
    fn path() -> syn::Path {
        syn::parse_quote!(::cq_datalog::passes::restore_structures)
    }
    fn fresh(&self) -> Self {
        Self::new(self.physical.clone(), self.structures.clone())
    }
    fn same(&self, other: &Self) -> bool {
        self.structures == other.structures && self.physical == other.physical
    }
    fn packet(&self, output: &Self) -> proc_macro2::TokenStream {
        let guard = passes::structures_hash(self);
        let selected = &output.structures;
        quote!(#guard; #selected)
    }
    fn restore(&self, args: proc_macro2::TokenStream) -> syn::Result<Self> {
        passes::restore_structures(self, args)
    }
}

fn plug<B: Boundary>(
    compiler: &Compiler,
    parent: &Program,
    index: usize,
    position: usize,
    before: &B,
    after: B,
) -> Result<Program> {
    after.check()?;
    B::check_rewrite(before, &after)?;
    if before.context() != after.context() || before.output_consumer() != after.output_consumer() {
        return Err(ExportError(
            "boundary rewrite changed the calling context".into(),
        ));
    }
    let mut result = parent.clone();
    if !before.same(&after) {
        let hole = &mut result.holes[index];
        let passes = &mut hole.pipeline.passes;
        if passes[position..].iter().any(|op| compiler.residual(op)) {
            return Err(ExportError(
                "cannot invalidate a downstream schedule".into(),
            ));
        }
        let arguments = before.packet(&after);
        let restored = before.restore(arguments.clone())?;
        restored.check()?;
        B::check_rewrite(before, &restored)?;
        if !restored.same(&after) {
            return Err(ExportError("selected child does not round-trip".into()));
        }
        passes.insert(
            position,
            cq_stage::Invocation {
                path: B::path(),
                arguments,
            },
        );
        // The owner of advice and of authorized facts moves with the pass.
        if let Some(plan) = &mut hole.plan
            && position <= *plan
        {
            *plan += 1;
        }
        if position <= hole.lower {
            hole.lower += 1;
        }
        result.check()?;
        Program::check_rewrite(parent, &result)?;
    }
    Ok(result)
}

pub(super) fn boundary<B: Boundary>(
    lib: &mut Library,
    name: &str,
    compiler: Rc<Compiler>,
) -> Result<()> {
    lib.optimization::<Program, Program, (), _>(name, move |names, args| {
        let compiler = Rc::clone(&compiler);
        let (rule, child) =
            (|p: ParseStream| Ok((Rule::parse(p)?, names.subgraph::<B, B, ()>(p)?)))
                .parse2(args)?;
        Ok(move |_: &(), parent: Program| {
            let prepare = || -> Result<_> {
                parent.check()?;
                let index = rule.hole(&parent)?;
                let hole = &parent.holes[index];
                let (input, position) = compiler.project::<B>(hole)?;
                Ok((index, position, Rc::new(input)))
            };
            let (index, position, input) = match prepare() {
                Ok(parts) => parts,
                Err(e) => return Search::invalid(e.0),
            };
            let source = Rc::clone(&input);
            let compiler = Rc::clone(&compiler);
            child((), Box::new(move || Ok(source.fresh()))).then(move |output| {
                plug(&compiler, &parent, index, position, input.as_ref(), output)
            })
        })
    })
}
