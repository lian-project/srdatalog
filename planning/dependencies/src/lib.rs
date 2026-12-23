//! Least solutions of finite implications. Keys belong to the caller;
//! no parser, compiler IR, search policy or cost model is required.
#![forbid(unsafe_code)]

pub mod horn;

/// Start `pending` with the requested keys. Return membership in the least
/// set containing them and closed under `dependencies`. The emptied buffer
/// can serve another request. All reachable keys must be in `0..size`.
///
/// `dependencies(k)` must enumerate a fixed finite set, possibly with
/// duplicates. A key is expanded once, even on a cycle. This is not a
/// solver for rules requiring several premises to hold simultaneously;
/// use [`horn::saturate`] for those.
///
/// `DependencyClosure.closure_exact`: the end of the stack is the head of
/// GroupMemo.walk's pending list (reverse each enumeration). Only membership
/// is observable. The mark is installed before scheduling the children.
#[must_use]
pub fn closure<I: IntoIterator<Item = usize>>(
    size: usize,
    pending: &mut Vec<usize>,
    dependencies: impl Fn(usize) -> I,
) -> Vec<bool> {
    let mut reached = vec![false; size];
    while let Some(key) = pending.pop() {
        if !reached[key] {
            reached[key] = true;
            pending.extend(dependencies(key));
        }
    }
    reached
}
