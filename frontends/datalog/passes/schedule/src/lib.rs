//! Checked Round schedule selection: wave grouping, per-hole scan policies
//! and synchronous or asynchronous progress. See `cq_datalog_optimizations`.

/// Select a checked evaluation wave partition at the Round boundary.
#[proc_macro]
pub fn schedule(input: proc_macro::TokenStream) -> proc_macro::TokenStream {
    cq_stage::rewrite::<cq_lang_datalog_round::Program>(
        input.into(),
        cq_datalog_optimizations::schedule,
    )
    .into()
}
