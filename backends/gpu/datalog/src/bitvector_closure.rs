//! Bind a logical propagation to the actual canonical layouts. In particular
//! the guard's storage order need not match the recursive relation's order.
use cq_lang_datalog_round::{Program, propagation};
use proc_macro2::TokenStream;
use quote::{format_ident, quote};

pub(crate) struct Plan {
    pub relation: usize,
    pub edge_rows: syn::Ident,
    pub guarded_input: bool,
    pub call: TokenStream,
}

pub(crate) fn plan(program: &Program, index: usize, automatic: bool) -> Option<Plan> {
    let shape = propagation::recognize(program, index)?;
    let guarded_input = shape.guarded_input(program);
    if (automatic && !guarded_input) || shape.guards.iter().filter(|g| g.positive).count() > 1 {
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
    let call = quote!(
        let __cq_gpu_sweep = ::gpu_datalog_runtime::bitvector_closure::closure(
            &#state, &#rows, &[#(#key_fields),*], #point,
            ::gpu_datalog_runtime::bitvector_closure::Edges { rows: &#edge_rows, from: #from, to: #to },
            &[#(#guards),*], __cq_gpu_strategy,
        )?;
    );
    Some(Plan { relation, edge_rows, guarded_input, call })
}
