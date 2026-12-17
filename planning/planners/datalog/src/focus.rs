//! A rule embeds a MiniLinq program, not a second scheduling language. The
//! boundary owns projection and checked reassembly; the child owns its search.
use super::{Library, relational::Realization};
use cq_cost_model::record::{ExportError, Result};
use cq_datalog_configuration::passes;
use cq_datalog_incremental::OrderAtom;
use cq_lang_datalog_round::{Hole, HoleInterface, Program, incremental::strata};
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

// A boundary owns the projection, its residual encoding and the corresponding
// compiler callback. The graph evaluator has no notion of queues or of rules.
trait Boundary: Language + 'static {
    fn project(queue: &cq_stage::Pipeline, hole: &Hole) -> Result<(Self, usize)>;
    fn path() -> syn::Path;
    fn fresh(&self) -> Self;
    fn same(&self, other: &Self) -> bool;
    fn packet(&self, output: &Self) -> proc_macro2::TokenStream;
    fn restore(&self, args: proc_macro2::TokenStream) -> syn::Result<Self>;

    fn resume(mut self, queue: &cq_stage::Pipeline, mut position: usize) -> Result<(Self, usize)> {
        self.check()?;
        let path = Self::path();
        for op in queue.passes[position..]
            .iter()
            .take_while(|op| op.path == path)
        {
            let next = self.restore(op.arguments.clone())?;
            Self::check_rewrite(&self, &next)?;
            self = next;
            position += 1;
        }
        Ok((self, position))
    }
}

impl Boundary for Physical {
    fn project(queue: &cq_stage::Pipeline, hole: &Hole) -> Result<(Self, usize)> {
        let [plan, index, lower, ..] = queue.passes.as_slice() else {
            return Err(ExportError("incomplete MiniLinq prefix".into()));
        };
        if hole.plan != Some(0)
            || hole.lower != 2
            || hole.binding.is_some()
            || hole.interface == HoleInterface::Batch
            || !queue.passes.iter().take(3).map(|op| &op.path).eq(
                cq_datalog_fork::default_pipeline()
                    .passes
                    .iter()
                    .take(3)
                    .map(|op| &op.path),
            )
        {
            return Err(ExportError(
                "expected the stock host plan/index/lower prefix".into(),
            ));
        }
        passes::no_arguments(index.arguments.clone())?;
        let ra = cq_planning::compile_prefix(&hole.cq, &syn::parse2(plan.arguments.clone())?)?;
        let ix = cq_index_policy::compile(&ra)?;
        cq_index_policy::check(&ra, &ix)?;
        cq_physical_lowering::compile_with(&ix, lower.arguments.clone())?.resume(queue, 3)
    }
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
    fn project(queue: &cq_stage::Pipeline, hole: &Hole) -> Result<(Self, usize)> {
        let (physical, at) = Physical::project(queue, hole)?;
        let select = queue
            .passes
            .get(at)
            .filter(|op| op.path == syn::parse_quote!(::mini_linq::passes::select))
            .ok_or_else(|| {
                ExportError("expected stock MiniLinq selection after Physical".into())
            })?;
        let (physical, structures) = cq_structure_selection::compile_with_consumer(
            &physical,
            select.arguments.clone(),
            queue.output_consumer.as_ref(),
        )?;
        Self::new(physical, structures).resume(queue, at + 1)
    }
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
    parent: &Program,
    index: usize,
    position: usize,
    before: &B,
    after: B,
) -> Result<Program> {
    after.check()?;
    B::check_rewrite(before, &after)?;
    let mut result = parent.clone();
    if !before.same(&after) {
        let passes = &mut result.holes[index].pipeline.passes;
        if passes[position..]
            .iter()
            .any(|op| op.path == Realization::path())
        {
            return Err(ExportError(
                "cannot change Physical after scheduling Structures".into(),
            ));
        }
        let arguments = before.packet(&after);
        let restored = before.restore(arguments.clone())?;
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
        result.check()?;
        Program::check_rewrite(parent, &result)?;
    }
    Ok(result)
}

pub(super) fn register(lib: &mut Library) -> Result<()> {
    let mut rules = Library::default();
    boundary::<Physical>(&mut rules, "physical")?;
    boundary::<Realization>(&mut rules, "structures")?;
    lib.install("rule", rules)
}

fn boundary<B: Boundary>(lib: &mut Library, name: &str) -> Result<()> {
    lib.optimization::<Program, Program, (), _>(name, |names, args| {
        let (rule, child) =
            (|p: ParseStream| Ok((Rule::parse(p)?, names.subgraph::<B, B, ()>(p)?)))
                .parse2(args)?;
        Ok(move |_: &(), parent: Program| {
            let prepare = || -> Result<_> {
                parent.check()?;
                let index = rule.hole(&parent)?;
                let hole = &parent.holes[index];
                let (input, position) = B::project(&hole.invocation_pipeline()?, hole)?;
                Ok((index, position, Rc::new(input)))
            };
            let (index, position, input) = match prepare() {
                Ok(parts) => parts,
                Err(e) => return Search::lift(Err(e)),
            };
            let source = Rc::clone(&input);
            child((), Box::new(move || Ok(source.fresh())))
                .then(move |output| plug(&parent, index, position, input.as_ref(), output))
        })
    })
}
