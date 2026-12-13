//! DL-Specialize in the strata: a view is no component member. Its component
//! is its base's (`component[R_P] = component[R]`, `None` for an EDB base), so
//! an occurrence of `R_P` is changing exactly when that occurrence of R is.
use super::*;

/// Erase the source views; views are never component members, so the
/// partition is unchanged. Callers must check the views first.
pub fn erase(program: &Program) -> syn::Result<Program> {
    Ok(Program {
        source: source::views::erase(&program.source)?,
        components: program.components.clone(),
    })
}

/// Graph index of each view's base, keyed by the view's graph index.
pub(crate) fn bases(program: &Program, graph: &Graph) -> syn::Result<BTreeMap<usize, usize>> {
    program
        .source
        .views
        .iter()
        .map(|view| Ok((graph.index(&view.name)?, graph.index(&view.base)?)))
        .collect()
}
