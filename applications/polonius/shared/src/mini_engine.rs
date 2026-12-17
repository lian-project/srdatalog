//! The corrected Naive program (`design-notes/polonius/semantics/polonius_naive.dl`)
//! as `datalog!` source, in program variants that compute the same 22
//! relations (checked by digests; `design-notes/polonius/minilinq/REPORT.md`):
//!
//! - `guarded`: the `.dl` rules and body atom orders, with the body guard on
//!   L10 (`data/guarded.dl`), so a flat batch of bodies equals the per-body
//!   union. Per-body inputs get a synthesized single-body guard.
//! - `ordered`: `guarded` with the non-recursive rules written smallest atom
//!   first, the orders `fanout/REPORT.md` T3 measured best (I15, I16, L1, L6,
//!   L7, L10, N9). The planner keeps the written order of non-recursive rules.
//! - `linear`: `ordered` with N2 in linear form: a `subset` fact composes only
//!   with generator edges (`subset_base` and the N3 steps), never with `subset`.
//!   Every path of `subset` facts is a path of generator edges, and a path of
//!   distinct origins needs no self pair, so the least fixpoint is unchanged.
//!
//! Soufflé's `.plan 1:(2,1)` on N3 is a physical plan only and is not carried
//! over; the selected pipeline plans.

/// Instantiate `fn $name(facts: Facts, bodies: Bodies) -> Results` for one
/// program variant (`guarded`, `ordered` or `linear`) and compiler pipeline.
/// `name => target` also accepts a `polonius.name` formula for that target.
#[macro_export]
macro_rules! polonius_engine {
    ($name:ident $(=> $target:ident)?, guarded, pipeline { $($pipeline:tt)* }) => {
        $crate::__polonius_datalog! { $name $(=> $target)?, facts, bodies, pipeline { $($pipeline)* },
            relations {}
            rules {
                I15: var_maybe_partly_initialized_on_exit(v,p) :- path_maybe_initialized_on_exit(x,p), path_begins_with_var(x,v);
                I16: move_error(x,q) :- path_maybe_uninitialized_on_exit(x,p), cfg_edge(p,q), path_accessed_at(x,q);
                L1: var_maybe_partly_initialized_on_entry(v,q) :- var_maybe_partly_initialized_on_exit(v,p), cfg_edge(p,q);
                L6: origin_live_on_entry(o,p) :- var_live_on_entry(v,p), use_of_var_derefs_origin(v,o);
                L7: origin_live_on_entry(o,p) :- var_drop_live_on_entry(v,p), drop_of_var_derefs_origin(v,o);
                L10: origin_live_on_entry(o,p) :- cfg_node(p), point_body(p,b), origin_body(o,b), universal_region(o);
                N1: subset(a,b,p) :- subset_base(a,b,p), where a != b;
                N2: subset(a,c,p) :- subset(a,b,p), subset(b,c,p), where a != c;
                N3: subset(a,b,q) :- subset(a,b,p), cfg_edge(p,q), origin_live_on_entry(a,q), origin_live_on_entry(b,q);
                N9: subset_error(a,b,p) :- subset(a,b,p), placeholder_origin(a), placeholder_origin(b), !known_placeholder_subset(a,b), where a != b;
            }
        }
    };
    ($name:ident $(=> $target:ident)?, ordered, pipeline { $($pipeline:tt)* }) => {
        $crate::__polonius_datalog! { $name $(=> $target)?, facts, bodies, pipeline { $($pipeline)* },
            relations {}
            rules {
                I15: var_maybe_partly_initialized_on_exit(v,p) :- path_begins_with_var(x,v), path_maybe_initialized_on_exit(x,p);
                I16: move_error(x,q) :- path_accessed_at(x,q), cfg_edge(p,q), path_maybe_uninitialized_on_exit(x,p);
                L1: var_maybe_partly_initialized_on_entry(v,q) :- cfg_edge(p,q), var_maybe_partly_initialized_on_exit(v,p);
                L6: origin_live_on_entry(o,p) :- use_of_var_derefs_origin(v,o), var_live_on_entry(v,p);
                L7: origin_live_on_entry(o,p) :- drop_of_var_derefs_origin(v,o), var_drop_live_on_entry(v,p);
                L10: origin_live_on_entry(o,p) :- universal_region(o), origin_body(o,b), point_body(p,b), cfg_node(p);
                N1: subset(a,b,p) :- subset_base(a,b,p), where a != b;
                N2: subset(a,c,p) :- subset(a,b,p), subset(b,c,p), where a != c;
                N3: subset(a,b,q) :- subset(a,b,p), cfg_edge(p,q), origin_live_on_entry(a,q), origin_live_on_entry(b,q);
                N9: subset_error(a,b,p) :- placeholder_origin(b), subset(a,b,p), placeholder_origin(a), !known_placeholder_subset(a,b), where a != b;
            }
        }
    };
    ($name:ident $(=> $target:ident)?, linear, pipeline { $($pipeline:tt)* }) => {
        $crate::__polonius_datalog! { $name $(=> $target)?, facts, bodies, pipeline { $($pipeline)* },
            relations {
                relation subset_step(a: u32, b: u32, p: u32);
            }
            rules {
                I15: var_maybe_partly_initialized_on_exit(v,p) :- path_begins_with_var(x,v), path_maybe_initialized_on_exit(x,p);
                I16: move_error(x,q) :- path_accessed_at(x,q), cfg_edge(p,q), path_maybe_uninitialized_on_exit(x,p);
                L1: var_maybe_partly_initialized_on_entry(v,q) :- cfg_edge(p,q), var_maybe_partly_initialized_on_exit(v,p);
                L6: origin_live_on_entry(o,p) :- use_of_var_derefs_origin(v,o), var_live_on_entry(v,p);
                L7: origin_live_on_entry(o,p) :- drop_of_var_derefs_origin(v,o), var_drop_live_on_entry(v,p);
                L10: origin_live_on_entry(o,p) :- universal_region(o), origin_body(o,b), point_body(p,b), cfg_node(p);
                // Generators are subset_base (N1, N2a) and the CFG steps of N3 (N3s, N2b).
                // A self edge subset_base(b,b,p) in N2a only rederives subset(a,b,p).
                // N3 and N3s share their body, so a step reaches `subset` and the
                // generator relation in the same round (a copy rule from
                // subset_step to subset would add one round per CFG step).
                N1: subset(a,b,p) :- subset_base(a,b,p), where a != b;
                N3: subset(a,b,q) :- subset(a,b,p), cfg_edge(p,q), origin_live_on_entry(a,q), origin_live_on_entry(b,q);
                N3s: subset_step(a,b,q) :- subset(a,b,p), cfg_edge(p,q), origin_live_on_entry(a,q), origin_live_on_entry(b,q);
                N2a: subset(a,c,p) :- subset(a,b,p), subset_base(b,c,p), where a != c;
                N2b: subset(a,c,p) :- subset(a,b,p), subset_step(b,c,p), where a != c;
                N9: subset_error(a,b,p) :- placeholder_origin(b), subset(a,b,p), placeholder_origin(a), !known_placeholder_subset(a,b), where a != b;
            }
        }
    };
}

/// The declarations and the rules every variant shares; `$facts`/`$bodies` are
/// passed in so the variant's tokens and these resolve to the same bindings.
#[doc(hidden)]
#[macro_export]
macro_rules! __polonius_datalog {
    (
        $name:ident $(=> $target:ident)?, $facts:ident, $bodies:ident, pipeline { $($pipeline:tt)* },
        relations { $($relations:tt)* }
        rules { $($rules:tt)* }
    ) => {
$crate::__polonius_emit! {
    $name $(=> $target)?, $facts, $bodies, pipeline { $($pipeline)* },
    body {
        struct Polonius;
        relation cfg_edge(p: u32, q: u32) = ($facts.cfg_edge);
        relation subset_base(a: u32, b: u32, p: u32) = ($facts.subset_base);
        relation loan_issued_at(o: u32, l: u32, p: u32) = ($facts.loan_issued_at);
        relation universal_region(o: u32) = ($facts.universal_region);
        relation placeholder(o: u32, l: u32) = ($facts.placeholder);
        relation known_placeholder_subset_input(a: u32, b: u32) = ($facts.known_placeholder_subset_input);
        relation loan_killed_at(l: u32, p: u32) = ($facts.loan_killed_at);
        relation loan_invalidated_at(p: u32, l: u32) = ($facts.loan_invalidated_at);
        relation var_used_at(v: u32, p: u32) = ($facts.var_used_at);
        relation var_defined_at(v: u32, p: u32) = ($facts.var_defined_at);
        relation var_dropped_at(v: u32, p: u32) = ($facts.var_dropped_at);
        relation use_of_var_derefs_origin(v: u32, o: u32) = ($facts.use_of_var_derefs_origin);
        relation drop_of_var_derefs_origin(v: u32, o: u32) = ($facts.drop_of_var_derefs_origin);
        relation child_path(c: u32, a: u32) = ($facts.child_path);
        relation path_is_var(x: u32, v: u32) = ($facts.path_is_var);
        relation path_moved_at_base(x: u32, p: u32) = ($facts.path_moved_at_base);
        relation path_assigned_at_base(x: u32, p: u32) = ($facts.path_assigned_at_base);
        relation path_accessed_at_base(x: u32, p: u32) = ($facts.path_accessed_at_base);
        relation point_body(p: u32, b: u32) = ($bodies.point_body);
        relation origin_body(o: u32, b: u32) = ($bodies.origin_body);
        relation ancestor_path(a: u32, c: u32);
        relation path_moved_at(x: u32, p: u32);
        relation path_assigned_at(x: u32, p: u32);
        relation path_accessed_at(x: u32, p: u32);
        relation path_begins_with_var(x: u32, v: u32);
        relation path_maybe_initialized_on_exit(x: u32, p: u32);
        relation path_maybe_uninitialized_on_exit(x: u32, p: u32);
        relation var_maybe_partly_initialized_on_exit(v: u32, p: u32);
        relation move_error(x: u32, p: u32);
        relation var_maybe_partly_initialized_on_entry(v: u32, p: u32);
        relation var_live_on_entry(v: u32, p: u32);
        relation var_drop_live_on_entry(v: u32, p: u32);
        relation origin_live_on_entry(o: u32, p: u32);
        relation cfg_node(p: u32);
        relation placeholder_origin(o: u32);
        relation known_contains(o: u32, l: u32);
        relation known_placeholder_subset(a: u32, b: u32);
        relation subset(a: u32, b: u32, p: u32);
        relation origin_contains_loan_on_entry(o: u32, l: u32, p: u32);
        relation loan_live_at(l: u32, p: u32);
        relation errors(l: u32, p: u32);
        relation subset_error(a: u32, b: u32, p: u32);
        $($relations)*
        output ancestor_path, path_moved_at, path_assigned_at, path_accessed_at, path_begins_with_var,
            path_maybe_initialized_on_exit, path_maybe_uninitialized_on_exit, var_maybe_partly_initialized_on_exit,
            move_error, var_maybe_partly_initialized_on_entry, var_live_on_entry, var_drop_live_on_entry,
            origin_live_on_entry, cfg_node, placeholder_origin, known_contains, known_placeholder_subset,
            subset, origin_contains_loan_on_entry, loan_live_at, errors, subset_error;
        // initialization.rs
        I1: ancestor_path(a,c) :- child_path(c,a);
        I2: ancestor_path(g,c) :- ancestor_path(a,c), child_path(a,g);
        I3: path_moved_at(x,p) :- path_moved_at_base(x,p);
        I4: path_assigned_at(x,p) :- path_assigned_at_base(x,p);
        I5: path_accessed_at(x,p) :- path_accessed_at_base(x,p);
        I6: path_begins_with_var(x,v) :- path_is_var(x,v);
        I7: path_moved_at(c,p) :- path_moved_at(a,p), ancestor_path(a,c);
        I8: path_assigned_at(c,p) :- path_assigned_at(a,p), ancestor_path(a,c);
        I9: path_accessed_at(c,p) :- path_accessed_at(a,p), ancestor_path(a,c);
        I10: path_begins_with_var(c,v) :- path_begins_with_var(a,v), ancestor_path(a,c);
        I11: path_maybe_initialized_on_exit(x,p) :- path_assigned_at(x,p);
        I12: path_maybe_uninitialized_on_exit(x,p) :- path_moved_at(x,p);
        I13: path_maybe_initialized_on_exit(x,q) :- path_maybe_initialized_on_exit(x,p), cfg_edge(p,q), !path_moved_at(x,q);
        I14: path_maybe_uninitialized_on_exit(x,q) :- path_maybe_uninitialized_on_exit(x,p), cfg_edge(p,q), !path_assigned_at(x,q);
        // liveness.rs + output/mod.rs
        L2: var_live_on_entry(v,p) :- var_used_at(v,p);
        L3: var_live_on_entry(v,p) :- var_live_on_entry(v,q), cfg_edge(p,q), !var_defined_at(v,p);
        L4: var_drop_live_on_entry(v,p) :- var_dropped_at(v,p), var_maybe_partly_initialized_on_entry(v,p);
        L5: var_drop_live_on_entry(v,p) :- var_drop_live_on_entry(v,q), cfg_edge(p,q), !var_defined_at(v,p), var_maybe_partly_initialized_on_exit(v,p);
        L8: cfg_node(p) :- cfg_edge(p,_);
        L9: cfg_node(p) :- cfg_edge(_,p);
        // output/mod.rs
        P1: placeholder_origin(o) :- universal_region(o);
        P4: known_contains(o,l) :- placeholder(o,l);
        P5: known_contains(b,l) :- known_contains(a,l), known_placeholder_subset_input(a,b);
        P2: known_placeholder_subset(a,b) :- known_placeholder_subset_input(a,b);
        P3: known_placeholder_subset(a,c) :- known_placeholder_subset(a,b), known_placeholder_subset_input(b,c);
        // naive.rs; self pairs are filtered at insertion (the engine's retain on subset.recent)
        N4: origin_contains_loan_on_entry(o,l,p) :- loan_issued_at(o,l,p);
        N5: origin_contains_loan_on_entry(b,l,p) :- origin_contains_loan_on_entry(a,l,p), subset(a,b,p);
        N6: origin_contains_loan_on_entry(o,l,q) :- origin_contains_loan_on_entry(o,l,p), cfg_edge(p,q), !loan_killed_at(l,p), origin_live_on_entry(o,q);
        N7: loan_live_at(l,p) :- origin_contains_loan_on_entry(o,l,p), origin_live_on_entry(o,p);
        N8: errors(l,p) :- loan_live_at(l,p), loan_invalidated_at(p,l);
        $($rules)*
    }
}
    };
}

/// `pub fn $name` evaluates the program body with the pipeline; `pub mod $name`
/// holds the same body as text (`SOURCE`, without the pipeline), which the
/// planner's record export and completed-run calibration compile.
#[doc(hidden)]
#[macro_export]
macro_rules! __polonius_emit {
    (@query $name:ident => $target:ident, $($query:tt)*) => {
        cq_datalog::with_plan! { $target, polonius.$name; cq_datalog::datalog() $($query)* }
    };
    (@query $name:ident, $($query:tt)*) => {
        cq_datalog::datalog! { $($query)* }
    };
    ($name:ident $(=> $target:ident)?, $facts:ident, $bodies:ident, pipeline { $($pipeline:tt)* }, body { $($body:tt)* }) => {
pub mod $name {
    /// The `datalog!` program body this function evaluates, without its pipeline.
    pub const SOURCE: &str = stringify!($($body)*);
}

pub fn $name($facts: $crate::Facts, $bodies: $crate::Bodies) -> $crate::Results {
    let (
        ancestor_path,
        path_moved_at,
        path_assigned_at,
        path_accessed_at,
        path_begins_with_var,
        path_maybe_initialized_on_exit,
        path_maybe_uninitialized_on_exit,
        var_maybe_partly_initialized_on_exit,
        move_error,
        var_maybe_partly_initialized_on_entry,
        var_live_on_entry,
        var_drop_live_on_entry,
        origin_live_on_entry,
        cfg_node,
        placeholder_origin,
        known_contains,
        known_placeholder_subset,
        subset,
        origin_contains_loan_on_entry,
        loan_live_at,
        errors,
        subset_error,
    ) = $crate::__polonius_emit! { @query $name $(=> $target)?,
        pipeline { $($pipeline)* }
        $($body)*
    };
    $crate::Results {
        ancestor_path: ancestor_path.collect(),
        path_moved_at: path_moved_at.collect(),
        path_assigned_at: path_assigned_at.collect(),
        path_accessed_at: path_accessed_at.collect(),
        path_begins_with_var: path_begins_with_var.collect(),
        path_maybe_initialized_on_exit: path_maybe_initialized_on_exit.collect(),
        path_maybe_uninitialized_on_exit: path_maybe_uninitialized_on_exit.collect(),
        var_maybe_partly_initialized_on_exit: var_maybe_partly_initialized_on_exit.collect(),
        move_error: move_error.collect(),
        var_maybe_partly_initialized_on_entry: var_maybe_partly_initialized_on_entry.collect(),
        var_live_on_entry: var_live_on_entry.collect(),
        var_drop_live_on_entry: var_drop_live_on_entry.collect(),
        origin_live_on_entry: origin_live_on_entry.collect(),
        cfg_node: cfg_node.collect(),
        placeholder_origin: placeholder_origin.collect(),
        known_contains: known_contains.collect(),
        known_placeholder_subset: known_placeholder_subset.collect(),
        subset: subset.collect(),
        origin_contains_loan_on_entry: origin_contains_loan_on_entry.collect(),
        loan_live_at: loan_live_at.collect(),
        errors: errors.collect(),
        subset_error: subset_error.collect(),
    }
}
    };
}
