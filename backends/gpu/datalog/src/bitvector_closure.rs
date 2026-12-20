//! Bind a logical propagation to the actual canonical layouts. In particular
//! the guard's storage order need not match the recursive relation's order.
use cq_lang_datalog_round::{Program, propagation};
use proc_macro2::TokenStream;
use quote::{format_ident, quote};

pub(crate) struct Plan {
    pub relation: usize,
    pub edge_rows: syn::Ident,
    /// The canonical state that sorts and admits the relation's rows.
    pub state: syn::Ident,
    /// The round at which a closure is tried, if any.
    pub attempt: TokenStream,
    /// DL-PointerJumping: the fresh rows as an unordered duplicate-free
    /// buffer, preceded by the committed rows when `__cq_gpu_whole`, or
    /// `None` when an observed condition fails.
    pub pointer_jumping: Option<TokenStream>,
    /// The sorted fresh rows of a bit-matrix sweep, or `None` to keep rounds.
    pub sweep: Option<TokenStream>,
    /// Outside its own step the relation is read by no rule or view.
    pub unread: bool,
}

pub(crate) fn plan(program: &Program, index: usize, automatic: bool) -> Option<Plan> {
    let shape = propagation::recognize(program, index)?;
    let guarded_input = shape.guarded_input(program);
    // DL-PointerJumping: key evidence proposes it; the runtime checks the edges.
    let functional = shape.functional(program);
    let swept = !automatic || guarded_input;
    if !(swept || functional) || shape.guards.iter().filter(|g| g.positive).count() > 1 {
        return None;
    }
    let context = &program.context;
    let canonical = |i: usize| context.relations[i].providers.canonical_layout();
    let layout = |i| &context.layouts[canonical(i)];
    let field = |i, column| layout(i).columns.iter().position(|&c| c == column)
        .expect("canonical layout contains every declared column");
    let relation = shape.relation;
    let rows = &layout(relation).host;
    let point = field(relation, shape.point);
    let keys = layout(relation).columns.iter().enumerate().filter(|&(i, _)| i != point);
    let guards = shape.guards.iter().map(|guard| {
        let rows = &layout(guard.relation).host;
        let key_fields = keys.clone().map(|(_, &col)| field(guard.relation, guard.columns[col]));
        let point = field(guard.relation, guard.columns[shape.point]);
        let positive = guard.positive;
        quote!(::gpu_datalog_runtime::bitvector_closure::Guard {
            rows: &#rows, keys: ::std::vec![#(#key_fields),*], point: #point, positive: #positive,
        })
    });
    let edge_rows = layout(shape.edge).host.clone();
    let from = field(shape.edge, shape.from);
    let to = field(shape.edge, shape.to);
    let state = format_ident!("__cq_gpu_layout_{}", canonical(relation));
    let key_fields = keys.clone().map(|(i, _)| i);
    let sweep = quote!(::gpu_datalog_runtime::bitvector_closure::closure(
        &#state, &#rows, &[#(#key_fields),*], #point,
        ::gpu_datalog_runtime::bitvector_closure::Edges { rows: &#edge_rows, from: #from, to: #to },
        &[#(#guards),*], __cq_gpu_strategy,
    )?);
    let seeds = context.relations[relation].delta_host.as_ref().expect("checked recursive delta");
    let sparse = quote!(__cq_gpu_strategy.attempt(#edge_rows.len(), #seeds.len(), #guarded_input, __cq_gpu_observed));
    // A declined closure leaves whatever the program would otherwise run.
    let attempt = if swept { sparse } else { quote!(__cq_gpu_strategy.immediate()) };
    let pointer_jumping = functional.then(|| quote!(::gpu_datalog_runtime::pointer_jumping::closure(
        &#state, &#rows, #point, &#edge_rows, #from, #to, __cq_gpu_whole,
    )?));
    Some(Plan {
        relation, edge_rows, state, attempt, pointer_jumping, sweep: swept.then_some(sweep),
        unread: shape.unread(program),
    })
}
