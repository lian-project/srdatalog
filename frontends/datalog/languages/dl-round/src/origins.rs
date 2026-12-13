//! Correspondence only. Project the logical relation and declared order of a
//! rule hole input without exposing Datalog names or scheduling to cq-order.
use super::*;
use cq_lang_vo::ordering::ReadOrigin;
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Origin(pub ReadOrigin);
impl Text for Origin {
    fn parse_text(input: syn::parse::ParseStream<'_>) -> syn::Result<Self> { input.parse().map(Self) }
    fn text(&self) -> TokenStream { self.0.to_token_stream() }
}
pub fn iterated(source: &storage::Program, analysis: &storage::Analysis) -> BTreeSet<usize> {
    let heads: BTreeSet<_> = source.incremental.variants.iter().filter(|v| v.delta.is_some())
        .map(|v| analysis.positions[&symbol_name(&v.query.head.relation)]).collect();
    analysis.components.iter().filter(|c| c.iter().any(|i| heads.contains(i))).flatten().copied().collect()
}
pub fn project(source: &storage::Program, context: &RoundContext, cq: &CqProgram, scan: Option<&ScanBinding>, iterated: &BTreeSet<usize>) -> Vec<Origin> {
    let mut origins = Vec::new();
    for decl in cq.inputs() {
        let relation = scan.filter(|s| s.binding == decl.name).map(|s| match s.source {
            InputSource::Delta(i) => i, InputSource::Layout(i) => context.layouts[i].relation,
            InputSource::DeltaLayout(i) => context.delta_layouts[i].relation,
        }).or_else(|| context.layouts.iter().chain(&context.delta_layouts).find(|l| l.name == decl.name).map(|l| l.relation))
          .or_else(|| context.relations.iter().position(|r| r.delta.as_ref() == Some(&decl.name)));
        let Some(i) = relation else { continue }; // anti-join key sets do not supply positive reads
        let r = &context.relations[i].declaration;
        let recursive = iterated.contains(&i);
        let unordered = source.device.as_ref().map(|d| d.relations[i].input.columns.iter().enumerate()
            .filter(|(_,c)| c.scalar_order().is_none()).map(|(i,_)| i).collect()).unwrap_or_default();
        // Only orders guaranteed independently of lookup planning may affect
        // the tentative Fork plan. The canonical order is always maintained.
        let orders = if recursive { vec![context.layouts[source.providers[i].canonical_layout()].columns.clone()] } else { vec![] };
        origins.push(Origin(ReadOrigin { alias: decl.name.clone(), relation: r.name.clone(),
            columns: r.columns.iter().map(|c| c.name.clone()).collect(), unordered, recursive, orders }));
    }
    origins
}
