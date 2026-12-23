use super::*;
use std::collections::BTreeMap;

// OccurrenceTransport: the nth surviving positive read has the nth recorded
// source identity. Its clause number belongs to this particular CQ body.
fn reads(cq: &CqProgram) -> impl Iterator<Item = (usize, &Ident)> {
    cq.query.body.iter().enumerate().filter_map(|(i, item)| {
        if let BodyItem::Positive { atom } = item {
            Some((i, &atom.relation))
        } else {
            None
        }
    })
}

fn selector((index, relation): (usize, &Ident), columns: Option<&[Ident]>) -> TokenStream {
    let index = syn::Index::from(index);
    let columns = columns.map(|columns| quote!((#(#columns),*)));
    quote!(#relation @ #index #columns)
}

fn by_source<'a>(
    cq: &'a CqProgram,
    order: &[usize],
) -> syn::Result<BTreeMap<usize, (usize, &'a Ident)>> {
    let mut atoms = reads(cq);
    let mapped: BTreeMap<_, _> = order.iter().copied().zip(&mut atoms).collect();
    ensure(
        mapped.len() == order.len() && atoms.next().is_none(),
        cq,
        "advice requires one source identity per positive occurrence",
    )?;
    Ok(mapped)
}

impl Hole {
    /// Formal rule DL-StepAdvice: mechanically serialize recorded occurrence facts.
    /// Plan-Prefix consumes hole syntax; Physical consumes normalized VO paths.
    pub fn invocation_pipeline(&self) -> syn::Result<cq_stage::Pipeline> {
        let mut pipeline = self.pipeline.clone();
        let Some(planning) = &self.planning else {
            return Ok(pipeline);
        };
        let advised = planning.authored || planning.known.is_some();
        let Some(plan) = self.plan else {
            ensure(!advised, self, "planning facts require a planning invocation")?;
            // Without a recorded owner the ordering inputs reach no planner.
            return Ok(pipeline);
        };
        let raw = &pipeline
            .passes
            .get(plan)
            .ok_or_else(|| syn::Error::new_spanned(self, "missing planning invocation"))?
            .arguments;
        ensure(
            !advised || raw.is_empty(),
            self,
            "recorded planning facts conflict with raw planning arguments",
        )?;
        let mut arguments = raw.clone();
        if planning.authored {
            // MiniLinq's normalized_advice translates these positions once.
            // A whole-read permutation is already applied to the hole body.
            let missing = || syn::Error::new_spanned(self, "advice names no positive occurrence");
            let order = if planning.steps.is_empty() {
                let order: Vec<_> = reads(&self.cq).map(|read| selector(read, None)).collect();
                ensure(
                    order.len() == planning.order.len(),
                    self,
                    "advice must cover the hole's positive occurrences",
                )?;
                order
            } else {
                let mapped = by_source(&self.cq, &planning.order)?;
                planning
                    .steps
                    .iter()
                    .map(|step| {
                        let read = *mapped.get(&step.occurrence).ok_or_else(missing)?;
                        Ok(selector(read, step.columns.as_deref()))
                    })
                    .collect::<syn::Result<Vec<_>>>()?
            };
            let no_reduce = (!planning.steps.is_empty() || !planning.min_driven.is_empty())
                .then(|| quote!(no_reduce,));
            arguments.extend(quote!(#no_reduce order(#(#order),*)));
            if !planning.min_driven.is_empty() {
                // The post-lowering wrapper bypasses Plan-Prefix. first_reads
                // is keyed by normalized VO clause, not by hole clause.
                let normal = cq::normal::normalize(&self.cq)?;
                let mapped = by_source(&normal, &planning.order)?;
                let sites = planning
                    .min_driven
                    .iter()
                    .map(|site| {
                        let atoms = site
                            .iter()
                            .map(|occurrence| {
                                let read = *mapped.get(occurrence).ok_or_else(missing)?;
                                Ok(selector(read, None))
                            })
                            .collect::<syn::Result<Vec<_>>>()?;
                        Ok(quote!(min_driven(#(#atoms),*)))
                    })
                    .collect::<syn::Result<Vec<_>>>()?;
                let next = pipeline.passes.get(self.lower + 1).ok_or_else(|| {
                    syn::Error::new_spanned(
                        self,
                        "min-driven advice requires a post-lowering invocation",
                    )
                })?;
                pipeline.passes[self.lower + 1] =
                    syn::parse_quote!(::cq_datalog::passes::min_driven_before(#next; #(#sites),*));
            }
        }
        if let Some(level) = planning.known {
            let Some(BodyItem::Negation(negative)) = self.cq.query.body.iter().last() else {
                return Err(syn::Error::new_spanned(
                    self,
                    "difference level requires a final admission negation",
                ));
            };
            let name = &negative.atom.relation;
            let clause = syn::Index::from(self.cq.query.body.len() - 1);
            let level = syn::Index::from(level);
            if !arguments.is_empty() {
                arguments.extend(quote!(,));
            }
            arguments.extend(quote!(antijoin(#name @ #clause at #level)));
        }
        if !arguments.is_empty() {
            arguments.extend(quote!(,));
        }
        arguments.extend(planning.ordering_option());
        pipeline.passes[plan].arguments = arguments;
        Ok(pipeline)
    }
}

impl Planning {
    /// Formal rule DL-OrderingInputs: serialize the recorded ordering inputs unchanged as the planning invocation's `ordering(...)` option.
    fn ordering_option(&self) -> TokenStream {
        let seed = self.delta.is_none();
        let delta = self.delta.map_or_else(
            || quote!(none),
            |delta| {
                let delta = syn::Index::from(delta);
                quote!(#delta)
            },
        );
        let driver = self.driver;
        let permutation = self.permutation.iter().copied().map(syn::Index::from);
        let shared_demand = self
            .shared_demand
            .as_ref()
            .map_or_else(|| quote!(none), |demands| quote!([#(#demands),*]));
        let origins = self.origins.iter().map(|origin| &origin.0);
        let rule = &self.rule;
        quote!(ordering(seed = #seed, delta = #delta, driver = #driver,
            permutation = [#(#permutation),*], shared_demand = #shared_demand, origins = [#(#origins),*] #rule))
    }
}
