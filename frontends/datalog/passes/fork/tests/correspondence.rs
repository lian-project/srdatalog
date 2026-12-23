//! Authored schedules, independent expected CQ, and boundary mutations.
use cq_datalog_fork::{check, compile};
use cq_datalog_storage::compile as schedule;
use cq_lang_cq::BodyItem;
use cq_lang_datalog_round::Program as Fork;
use cq_lang_datalog_round::cq as cq_lang_cq;
use cq_lang_datalog_storage::{self as storage, Program};

use quote::{ToTokens, quote};

/// Planning arguments other than the serialized `ordering(...)` inputs.
fn without_ordering(arguments: proc_macro2::TokenStream) -> proc_macro2::TokenStream {
    let mut items = vec![Vec::new()];
    for token in arguments {
        match &token {
            proc_macro2::TokenTree::Punct(punct) if punct.as_char() == ',' => items.push(Vec::new()),
            _ => items.last_mut().unwrap().push(token),
        }
    }
    let kept = items.into_iter().filter(|item| {
        !matches!(item.first(), Some(proc_macro2::TokenTree::Ident(name)) if name == "ordering")
    }).map(|item| item.into_iter().collect::<proc_macro2::TokenStream>());
    quote!(#(#kept),*)
}

fn authored() -> Program {
    schedule(&syn::parse_quote! {
        struct Closure;
        relation Edge(x:i32,y:i32) = (edges);
        relation Blocked(x:i32,y:i32) = (blocked);
        relation Reach(x:i32,y:i32);
        output Reach;
        Reach(*x,*y) :- Edge(x,y), !Blocked(y,_);
        Reach(*x,*z) :- Reach(x,y), Edge(y,z), !Blocked(z,_);
        strata { component [Reach]; }
        seminaive { scheme seminaive_covering;


            delta Reach = Recent;


            variant 0 seed { Reach(*x,*y) :- Edge(x,y), !Blocked(y,_); }
            variant 1 delta 0 { Reach(*x,*z) :- Recent(x,y), Edge(y,z), !Blocked(z,_); }
        }
    })
    .unwrap()
}

#[test]
fn hole_declarations_preserve_source_domain_ids_in_subsets() {
    let source = schedule(&syn::parse_quote! {
        struct Domains;
        relation Unused(x:u32 in (other)) = (unused);
        relation Edge(x:u32 in (names),y:u32 in (names)) = (edges);
        relation Blocked(x:u32 in (names)) = (blocked);
        relation Reach(x:u32 in (names),y:u32 in (names));
        output Reach;
        Reach(*x,*y) :- Edge(x,y), !Blocked(y);
        strata { component [Reach]; }
        seminaive { scheme seminaive_covering;
            delta Reach = Recent;
            variant 0 seed { Reach(*x,*y) :- Edge(x,y), !Blocked(y); }
        }
    })
    .unwrap();
    let target = compile(&source).unwrap();
    let domain = source.seminaive.strata.source.declarations[1].columns[0]
        .domain
        .as_ref()
        .unwrap()
        .id;
    assert_eq!(domain, Some(cq_syntax::DomainId(1)));
    for hole in &target.holes {
        let domains: Vec<_> = hole
            .cq
            .declarations
            .iter()
            .flat_map(|declaration| &declaration.columns)
            .filter_map(|column| column.domain.as_ref())
            .collect();
        assert!(!domains.is_empty());
        assert!(domains.iter().all(|recorded| recorded.id == domain));
    }
    let parsed: Fork = syn::parse2(target.to_token_stream()).unwrap();
    assert_eq!(parsed, target);
    check(&source, &parsed).unwrap();
    let mut changed = target.clone();
    changed.holes[0].cq.declarations[0].columns[0]
        .domain
        .as_mut()
        .unwrap()
        .id = Some(cq_syntax::DomainId(0));
    assert!(check(&source, &changed).is_err());
}

#[test]
fn authored_holes_preserve_contracts_and_select_borrowed_hosts() {
    let source = authored();
    let target = compile(&source).unwrap();
    check(&source, &target).unwrap();
    let context = &target.context;
    let stratum = &context.strata[0];
    assert_eq!(stratum.keys.len(), 1);
    assert_eq!(stratum.keys[0].columns, [0]);
    assert_eq!(target.holes.len(), 3);
    // Two read layouts plus identity canonical layouts for negated Blocked and
    // derived Reach; read-only Edge names its read layout.
    assert_eq!(context.layouts.len(), 4);
    for entry in &target.holes {
        let hole = &entry.cq;
        cq_lang_cq::contract::check(hole).unwrap();
        let parsed: cq_lang_cq::Program = syn::parse2(hole.to_token_stream()).unwrap();
        assert_eq!(&parsed, hole);
    }
    let hole = &target.holes[stratum.steps[0].hole].cq;
    let name = &hole.name;
    let lookup = &context.layouts[1].name;
    let lookup_host = &context.layouts[1].host;
    let keys = &stratum.keys[0].name;
    let binding = &stratum.steps[0].scan.as_ref().unwrap().binding;
    assert_eq!(context.layouts[1].key, 1);
    // The grouped `hash_map` lookup and the `hash_set` key set declare their
    // tokens' host reads on their recorded keys; the pull key hole collects
    // borrowed key columns, so the key set answers borrowed membership only.
    // The scan declares none.
    let expected: cq_lang_cq::Program = syn::parse2(quote! {
        struct #name;
        relation #lookup(x:i32,y:i32) = (&#lookup_host)
            host [x] reads [exact, membership, candidates];
        relation #keys(x:i32) = (#keys) host [x] borrowed reads [membership];
        relation #binding(x:i32,y:i32) = (#binding);
        relation #name(x:i32,y:i32);
        #name(*x,*z) :- #binding(x,y), #lookup(y,z), !#keys(z);
    })
    .unwrap();
    assert_eq!(hole, &expected);
    // Dropping a declared host read is a misbound input.
    let mut changed = target.clone();
    let hole = stratum.steps[0].hole;
    changed.holes[hole].cq.declarations[0].hosts.clear();
    assert!(cq_lang_datalog_round::check_storage(&source, &changed).is_err());
}

#[test]
fn every_hole_declares_exactly_its_reads_and_output() {
    let source = authored();
    let target = compile(&source).unwrap();
    for entry in &target.holes {
        let hole = &entry.cq;
        let mut required =
            std::collections::BTreeSet::from([cq_syntax::symbol_name(&hole.query.head.relation)]);
        for item in &hole.query.body {
            match item {
                BodyItem::Positive { atom } => {
                    required.insert(cq_syntax::symbol_name(&atom.relation));
                }
                BodyItem::Negation(negative) => {
                    required.insert(cq_syntax::symbol_name(&negative.atom.relation));
                }
                _ => {}
            }
        }
        let actual: std::collections::BTreeSet<_> = hole
            .declarations
            .iter()
            .map(|declaration| cq_syntax::symbol_name(&declaration.name))
            .collect();
        assert_eq!(actual, required);
        assert_eq!(hole.declarations.len(), required.len());
    }
    let key = target.context.strata[0].keys[0].hole;
    assert_eq!(target.holes[key].cq.declarations.len(), 2);
    let step = target.context.strata[0].steps[0].hole;
    assert_eq!(target.holes[step].cq.declarations.len(), 4);
}

#[test]
fn standalone_round_checks_reject_missing_extra_and_misbound_inputs() {
    let source = authored();
    let target = compile(&source).unwrap();
    for hole in 0..target.holes.len() {
        for mutation in 0..4 {
            let mut changed = target.clone();
            let declarations = &mut changed.holes[hole].cq.declarations;
            match mutation {
                0 => {
                    declarations.remove(0);
                }
                1 => declarations.insert(
                    0,
                    syn::parse_quote! {
                        relation Unused(x:i32) = (unused);
                    },
                ),
                2 => declarations[0].value = Some(syn::parse_quote!(= (wrong_host))),
                _ => {
                    declarations.pop();
                }
            }
            assert!(cq_lang_datalog_round::check_storage(&source, &changed).is_err());
            assert!(cq_lang_datalog_round::contract::check(&changed).is_err());
        }
    }
}

fn rejected(change: impl FnOnce(&mut Fork)) {
    let source = authored();
    let mut target = compile(&source).unwrap();
    change(&mut target);
    assert!(check(&source, &target).is_err());
}

#[test]
fn checker_rejects_schedule_and_layout_mutations() {
    rejected(|t| t.context.outputs[0].relation = 0);
    rejected(|t| t.context.observer = Some(syn::parse_quote!(observer)));
    rejected(|t| t.context.relations[2].delta_host = None);
    rejected(|t| t.context.relations[2].delta_host = Some(syn::parse_quote!(Recent)));
    rejected(|t| t.context.relations[0].next_canonical = t.context.relations[1].next.clone());
    rejected(|t| t.context.strata[0].members.clear());
    rejected(|t| t.context.strata[0].steps[0].head = 0);
    rejected(|t| t.context.strata[0].steps[0].variant = 0);
    rejected(|t| t.context.strata[0].steps.clear());
    rejected(|t| {
        t.holes.pop();
    });
    rejected(|t| t.holes.push(t.holes[0].clone()));
    rejected(|t| t.context.layouts.clear());
    rejected(|t| t.context.layouts[0].key = 2);
    rejected(|t| t.context.layouts[1].columns.swap(0, 1));
    rejected(|t| t.context.layouts[0].relation = usize::MAX);
    rejected(|t| t.context.layouts[0].host = t.context.relations[0].next.clone());
    rejected(|t| t.context.layouts[0].name = syn::parse_quote!(Edge));
    rejected(|t| {
        let hole = t.context.strata[0].steps[0].hole;
        if let BodyItem::Positive { atom } = &mut t.holes[hole].cq.query.body[1] {
            atom.relation = t.context.layouts[0].name.clone();
        }
    });
}

#[test]
fn checker_rejects_negation_mutations() {
    rejected(|t| t.context.strata[0].keys.clear());
    rejected(|t| t.context.strata[0].keys[0].columns = vec![1]);
    rejected(|t| t.context.strata[0].keys[0].columns = vec![0, 0]);
    rejected(|t| t.context.strata[0].keys[0].relation = usize::MAX);
    rejected(|t| t.context.strata[0].keys[0].hole = usize::MAX);
    rejected(|t| {
        let hole = t.context.strata[0].steps[0].hole;
        t.holes[hole].cq.query.body[2] = syn::parse_quote!(if true);
    });
    rejected(|t| {
        let stratum = &t.context.strata[0];
        let hole = stratum.steps[0].hole;
        let keys = &stratum.keys[0].name;
        t.holes[hole].cq.query.body[2] = syn::parse_quote!(!#keys(y));
    });
    rejected(|t| {
        let stratum = &t.context.strata[0];
        let hole = stratum.steps[0].hole;
        let keys = &stratum.keys[0].name;
        t.holes[hole].cq.query.body[2] = syn::parse_quote!(!#keys(_));
    });
    rejected(|t| {
        let stratum = &t.context.strata[0];
        let hole = stratum.steps[0].hole;
        let keys = &stratum.keys[0].name;
        let declaration = t.holes[hole]
            .cq
            .declarations
            .iter_mut()
            .find(|declaration| declaration.name == *keys)
            .unwrap();
        declaration.value = Some(syn::parse_quote!(= (wrong_keys)));
    });
    rejected(|t| {
        let hole = t.context.strata[0].keys[0].hole;
        t.holes[hole].cq.query.head.args.clear();
    });
}

#[test]
fn callback_is_checked_once_per_hole_and_errors_propagate() {
    let source = authored();
    let target = compile(&source).unwrap();
    let mut visited = Vec::new();
    let expanded = cq_datalog_print::splice_with(&target, |hole| {
        visited.push(hole.cq.clone());
        let name = &hole.cq.name;
        Ok(quote!(callback!(#name)))
    })
    .unwrap();
    assert_eq!(
        visited,
        target
            .holes
            .iter()
            .map(|h| h.cq.clone())
            .collect::<Vec<_>>()
    );
    assert_eq!(expanded.len(), 3);
    let mut calls = 0;
    assert!(
        cq_datalog_print::splice_with(&target, |hole| {
            calls += 1;
            Err(syn::Error::new_spanned(hole, "callback rejected hole"))
        })
        .is_err()
    );
    assert_eq!(calls, 1);
}

#[test]
fn reverse_layout_permutes_schema_and_arguments_together() {
    let source = schedule(&syn::parse_quote! {
        struct Reverse;
        relation E(x:i32,y:String) = (edges);
        relation R(x:i32,y:String);
        output R;
        R(*x,(*y).clone()) :- E(x,y);
        R(*z,(*y).clone()) :- R(x,y), E(z,y);
        strata { component [R]; }
        seminaive { scheme seminaive_covering;


            delta R = D;


            variant 0 seed { R(*x,(*y).clone()) :- E(x,y); }
            variant 1 delta 0 { R(*z,(*y).clone()) :- D(x,y), E(z,y); }
        }
    })
    .unwrap();
    let target = compile(&source).unwrap();
    let layout = &target.context.layouts[1];
    let hole = &target.holes[target.context.strata[0].steps[0].hole].cq;
    let declaration = hole
        .declarations
        .iter()
        .find(|d| d.name == layout.name)
        .unwrap();
    assert_eq!(declaration.columns[0].ty, syn::parse_quote!(String));
    let name = &layout.name;
    let expected: BodyItem = syn::parse_quote!(#name(y,z));
    assert_eq!(hole.query.body[1], expected);
    for rule in target.context.strata[0]
        .seeds
        .iter()
        .chain(&target.context.strata[0].steps)
    {
        let binding = &rule.scan.as_ref().unwrap().binding;
        let declaration = target.holes[rule.hole]
            .cq
            .declarations
            .iter()
            .find(|declaration| declaration.name == *binding)
            .unwrap();
        assert_eq!(
            declaration.columns,
            source.seminaive.strata.source.declarations[0].columns
        );
    }
}

fn constant_schedule() -> Program {
    schedule(&syn::parse_quote! {
        struct Constants;
        relation E(x:i32) = (edges);
        relation Modifier(kind:String,x:i32) = (modifiers);
        relation A(x:i32);
        relation B(x:i32);
        output B, A;
        A(*x) :- E(x), !Modifier("abstract",x), !Modifier("abstract",x), !Modifier("static",x);
        A(*x) :- A(x), !Modifier("abstract",x);
        B(*x) :- A(x), !Modifier("absent",_), !Modifier("abstract",7);
        strata { component [A]; component [B]; }
        seminaive { scheme seminaive_covering;


            delta A = DA;
            delta B = DB;


            variant 0 seed { A(*x) :- E(x), !Modifier("abstract",x), !Modifier("abstract",x), !Modifier("static",x); }
            variant 1 delta 0 { A(*x) :- DA(x), !Modifier("abstract",x); }
            variant 2 seed { B(*x) :- A(x), !Modifier("absent",_), !Modifier("abstract",7); }
        }
    }).unwrap()
}

#[test]
fn filtered_key_sets_are_shared_per_stratum_not_per_probe() {
    let source = constant_schedule();
    let target = compile(&source).unwrap();
    check(&source, &target).unwrap();
    assert_eq!(
        target
            .context
            .outputs
            .iter()
            .map(|output| output.relation)
            .collect::<Vec<_>>(),
        [3, 2]
    );
    let first = &target.context.strata[0];
    assert_eq!(first.keys.len(), 2);
    assert_eq!(first.keys[0].columns, [1]);
    assert_eq!(
        first.keys[0].filters,
        vec![(0, syn::parse_quote!("abstract"))]
    );
    assert_eq!(
        first.keys[1].filters,
        vec![(0, syn::parse_quote!("static"))]
    );
    let second = &target.context.strata[1];
    assert_eq!(second.keys.len(), 2);
    assert!(second.keys.iter().all(|key| key.columns.is_empty()));
    assert_eq!(
        second.keys[1].filters,
        vec![
            (0, syn::parse_quote!("abstract")),
            (1, syn::parse_quote!(7))
        ]
    );
    let rule_hole = &target.holes[second.seeds[0].hole].cq;
    for (position, key) in second.keys.iter().enumerate() {
        let name = &key.name;
        let expected: BodyItem = syn::parse_quote!(!#name(_));
        assert_eq!(rule_hole.query.body[position + 1], expected);
        let declaration = rule_hole
            .declarations
            .iter()
            .find(|declaration| declaration.name == *name)
            .unwrap();
        assert_eq!(declaration.columns[0].ty, syn::parse_quote!(()));
        assert_eq!(declaration.value, Some(syn::parse_quote!(= (#name))));
    }
    for entry in &target.holes {
        let hole = &entry.cq;
        cq_lang_cq::contract::check(hole).unwrap();
        assert_eq!(
            hole,
            &syn::parse2::<cq_lang_cq::Program>(hole.to_token_stream()).unwrap()
        );
    }
}

#[test]
fn checker_rejects_constant_selection_and_output_order_mutations() {
    let source = constant_schedule();
    let original = compile(&source).unwrap();
    let mut changed = original.clone();
    changed.context.outputs.reverse();
    assert!(check(&source, &changed).is_err());
    let mut changed = original.clone();
    changed.context.strata[0].keys[0].filters[0].1 = syn::parse_quote!("static");
    assert!(check(&source, &changed).is_err());
    let mut changed = original.clone();
    changed.context.strata[0].keys[0].filters.clear();
    assert!(check(&source, &changed).is_err());
    let mut changed = original.clone();
    changed.context.strata[0].keys[0].filters[0].0 = 1;
    assert!(check(&source, &changed).is_err());
    let mut changed = original.clone();
    let hole = changed.context.strata[0].keys[0].hole;
    let BodyItem::Positive { atom } = &mut changed.holes[hole].cq.query.body[0] else {
        unreachable!()
    };
    atom.args[0] = syn::parse_quote!("static");
    assert!(check(&source, &changed).is_err());
    let mut changed = original;
    let duplicate = changed.context.strata[0].keys[0].clone();
    changed.context.strata[0].keys.push(duplicate);
    assert!(check(&source, &changed).is_err());
}

#[test]
fn edb_outputs_do_not_need_delta_relations_or_rule_holes() {
    let source = schedule(&syn::parse_quote! {
        struct Facts;
        relation E(x:String) = (e);
        relation F(x:i32) = (f);
        output F, E;
        strata {}
        seminaive { scheme seminaive_covering;


        }
    })
    .unwrap();
    let target = compile(&source).unwrap();
    check(&source, &target).unwrap();
    assert_eq!(
        target
            .context
            .outputs
            .iter()
            .map(|output| output.relation)
            .collect::<Vec<_>>(),
        [1, 0]
    );
    assert!(target.context.strata.is_empty());
    assert!(target.holes.is_empty());
    assert!(target.context.relations.iter().all(|r| r.delta.is_none()));
    let mut changed = target;
    changed.context.outputs.reverse();
    assert!(check(&source, &changed).is_err());
}

#[test]
fn owned_negative_constants_are_post_scan_filters_not_owned_prefixes() {
    let source = schedule(&syn::parse_quote! {
        struct OwnedConstant;
        relation D(x:String) = (domain);
        relation M(kind:String,x:String) = (modifiers);
        relation A(x:String);
        output A;
        A((*x).clone()) :- D(x), !M(String::from("static"),x);
        strata { component [A]; }
        seminaive { scheme seminaive_covering;


            delta A = DA;

            variant 0 seed { A((*x).clone()) :- D(x), !M(String::from("static"),x); }
        }
    })
    .unwrap();
    let target = compile(&source).unwrap();
    let key = &target.context.strata[0].keys[0];
    assert_eq!(key.columns, [1]);
    let hole = &target.holes[key.hole].cq;
    assert_eq!(hole.query.body.len(), 2);
    let BodyItem::Positive { atom } = &hole.query.body[0] else {
        unreachable!()
    };
    assert_eq!(atom.variables().count(), 2);
    let variable = &atom.args[0];
    let expected: BodyItem = syn::parse_quote!(where #variable == (String::from("static")));
    assert_eq!(hole.query.body[1], expected);
    assert!(
        !hole
            .query
            .body
            .iter()
            .any(|item| matches!(item, BodyItem::Let(_)))
    );
    check(&source, &target).unwrap();
    let hole_index = key.hole;
    let mut changed = target;
    changed.holes[hole_index].cq.query.body[1] = syn::parse_quote!(if true);
    assert!(check(&source, &changed).is_err());
}

#[test]
fn literal_key_filters_are_post_scan_filters() {
    let source = constant_schedule();
    let target = compile(&source).unwrap();
    let key = &target.context.strata[0].keys[0];
    let hole = &target.holes[key.hole].cq;
    assert_eq!(hole.query.body.len(), 2);
    let BodyItem::Positive { atom } = &hole.query.body[0] else {
        unreachable!()
    };
    assert_eq!(atom.variables().count(), 2);
    let variable = atom.args[0].clone();
    let expected: BodyItem = syn::parse_quote!(where #variable == ("abstract"));
    assert_eq!(hole.query.body[1], expected);
    check(&source, &target).unwrap();
    let restored: cq_lang_cq::Program = syn::parse2(hole.to_token_stream()).unwrap();
    assert_eq!(&restored, hole);

    let all_constants = &target.holes[target.context.strata[1].keys[1].hole].cq;
    assert_eq!(all_constants.query.body.len(), 3);
    let BodyItem::Positive { atom } = &all_constants.query.body[0] else {
        unreachable!()
    };
    assert_eq!(atom.variables().count(), 2);
    let constant = &atom.args[1];
    let expected: BodyItem = syn::parse_quote!(where #constant == (7));
    assert!(
        all_constants
            .query
            .body
            .iter()
            .skip(1)
            .any(|item| item == &expected)
    );

    // A changed filter is still valid CQ, but changes the recorded selection.
    let hole_index = key.hole;
    let mut changed = target;
    changed.holes[hole_index].cq.query.body[1] = syn::parse_quote!(where #variable == ("changed"));
    cq_lang_cq::contract::check(&changed.holes[hole_index].cq).unwrap();
    assert!(check(&source, &changed).is_err());
}

#[test]
fn later_delta_reuses_var_points_to_probe_without_moving_partial_guards() {
    // This test fixes the admit-hole shape; in-plan holes are covered below.
    let mut seminaive: cq_lang_datalog_round::seminaive::Program =
        syn::parse_str(include_str!("fixtures/written_order.datalog")).unwrap();
    seminaive.variants[4].difference = Some(cq_lang_datalog_round::seminaive::Difference::AtMerge);
    let source = schedule(&seminaive).unwrap();
    let target = compile(&source).unwrap();
    let context = &target.context;
    let probe = &context.layouts[1];
    assert_eq!(probe.columns, [1, 0]);
    assert_eq!(probe.key, 1);
    // Read-only Alloc and Assign add no layout; VarPointsTo reuses its lookup.
    assert_eq!(context.layouts.len(), 6);
    assert_eq!(context.delta_layouts.len(), 2);
    let delta_probe = &context.delta_layouts[0];
    assert_eq!(delta_probe.columns, [1, 0]);
    assert_eq!(delta_probe.key, 1);
    let delta_name = &delta_probe.name;
    let all_delta = &context.delta_layouts[1].name;
    let probe_name = &probe.name;
    let steps = &context.strata[0].steps;
    let assign_scan = &steps
        .iter()
        .find(|rule| rule.variant == 4)
        .unwrap()
        .scan
        .as_ref()
        .unwrap()
        .binding;
    let earlier = &target.holes[steps.iter().find(|r| r.variant == 1).unwrap().hole].cq;
    let expected_probe: BodyItem = syn::parse_quote!(#probe_name(from,heap));
    assert_eq!(earlier.query.body[1], expected_probe);
    let delta_expected: BodyItem = syn::parse_quote!(#delta_name(from,heap));
    for (variant, position) in [(2, 1), (3, 3)] {
        let hole = &target.holes[steps.iter().find(|r| r.variant == variant).unwrap().hole].cq;
        assert_eq!(hole.query.body[position], delta_expected);
    }

    let index = steps.iter().find(|r| r.variant == 4).unwrap().hole;
    let hole = &target.holes[index].cq;
    let name = &hole.name;
    let declarations = &hole.declarations;
    let expected: cq_lang_cq::Program = syn::parse2(quote! {
        struct #name;
        #(#declarations)*
        #name(*heap,*to) :- #assign_scan(to,from),
            where to != 0, if 10 / *to > 0,
            #probe_name(from,heap), #all_delta(heap,to);
    })
    .unwrap();
    assert_eq!(hole, &expected);
    assert_eq!(hole.query.body[3], expected_probe);
    check(&source, &target).unwrap();

    let mut prebound = target.clone();
    let all_bound = &context.layouts[5].name;
    prebound.holes[index].cq.query.body[3] = syn::parse_quote!(#all_bound(heap,from));
    assert!(check(&source, &prebound).is_err());
    let mut moved_guard = target.clone();
    let guard = moved_guard.holes[index].cq.query.body[1].clone();
    moved_guard.holes[index].cq.query.body[1] = moved_guard.holes[index].cq.query.body[2].clone();
    moved_guard.holes[index].cq.query.body[2] = guard;
    assert!(check(&source, &moved_guard).is_err());
    let mut moved_delta = target.clone();
    let atom = moved_delta.holes[index].cq.query.body[3].clone();
    moved_delta.holes[index].cq.query.body[3] = moved_delta.holes[index].cq.query.body[4].clone();
    moved_delta.holes[index].cq.query.body[4] = atom;
    assert!(check(&source, &moved_delta).is_err());
}

#[test]
fn positive_constant_probes_preserve_repeats_wildcards_and_later_delta() {
    let source = schedule(&syn::parse_quote! {
        struct Constants;
        relation E(x:i32,y:i32,z:i32) = (e);
        relation R(x:i32);
        output R;
        R(*x) :- E(x,x,7), E(_,x,(1 + 2));
        R(*y) :- E(y,7,_), where y != 0, R(x), E(x,x,7);
        strata { component [R]; }
        seminaive { scheme seminaive_covering;


            delta R = D;





            variant 0 seed known(admit) { R(*x) :- E(x,x,7), E(_,x,(1 + 2)); }
            variant 1 delta 2 known(admit) { R(*y) :- E(y,7,_), where y != 0, D(x), E(x,x,7); }
        }
    })
    .unwrap();
    let target = compile(&source).unwrap();
    let layouts = &target.context.layouts;
    let first = &layouts[0].name;
    let second = &layouts[1].name;
    let third = &layouts[2].name;
    let fourth = &layouts[3].name;
    let delta = &target.context.delta_layouts[0].name;
    let stratum = &target.context.strata[0];
    assert!(stratum.seeds[0].scan.is_none());
    assert!(stratum.steps[0].scan.is_none());
    for (index, (delta, permutation), body) in [
        (
            stratum.seeds[0].hole,
            (None, vec![0, 1]),
            quote!(#first(7,x,x), #second(x,(1 + 2),_)),
        ),
        (
            stratum.steps[0].hole,
            (Some(2), vec![0, 1, 2, 3]),
            // E(x,x,7) is probed on its first x and the constant (DL-LookupDemand).
            quote!(#third(7,y,_), where y != 0, #delta(x), #fourth(x,7,x)),
        ),
    ] {
        let planning = target.holes[index].planning.as_ref().unwrap();
        assert_eq!((planning.delta, &planning.permutation), (delta, &permutation));
        let hole = &target.holes[index].cq;
        let name = &hole.name;
        let declarations = &hole.declarations;
        let head = &hole.query.head;
        let expected: cq_lang_cq::Program = syn::parse2(quote! {
            struct #name;
            #(#declarations)*
            #head :- #body;
        })
        .unwrap();
        assert_eq!(hole, &expected);
        let replay: cq_lang_cq::Program = syn::parse2(hole.to_token_stream()).unwrap();
        assert_eq!(hole, &replay);
    }
    check(&source, &target).unwrap();
}

#[test]
fn delta_hosts_are_shared_only_by_exact_demand_and_keep_written_bodies() {
    let source =
        schedule(&syn::parse_str(include_str!("fixtures/delta_probes.datalog")).unwrap()).unwrap();
    let target = compile(&source).unwrap();
    let context = &target.context;
    assert_eq!(context.delta_layouts.len(), 4);
    // Read-only E keeps its scan layout; R adds its identity canonical layout.
    assert_eq!(context.layouts.len(), 2);
    let constant = &context.delta_layouts[0].name;
    let keyed = &context.delta_layouts[1].name;
    let zero = &context.delta_layouts[2].name;
    let pair = &context.delta_layouts[3].name;
    let steps = &context.strata[0].steps;
    let bindings: Vec<_> = steps
        .iter()
        .map(|step| step.scan.as_ref().map(|scan| &scan.binding))
        .collect();
    let recent = bindings[0].unwrap();
    let scan2 = bindings[2].unwrap();
    let scan3 = bindings[3].unwrap();
    let scan4 = bindings[4].unwrap();
    let scan5 = bindings[5].unwrap();
    let expected_bodies = [
        quote!(#recent(x, y, z)),
        quote!(#constant(7,x,y)),
        quote!(#scan2(_,y,_), #keyed(y,x,z)),
        quote!(#scan3(_,y,_), where y != 0, if 10 / *y > 0, #keyed(y,x,z)),
        quote!(#scan4(a,b,c), #zero(x,y,z)),
        quote!(#scan5(x,y,_), #pair(x,y,z)),
        quote!(#constant(7,x,x)),
    ];
    let expected_occurrences = [(0, 1), (0, 1), (1, 2), (3, 4), (1, 2), (1, 2), (0, 1)];
    for ((step, body), (delta, clauses)) in context.strata[0]
        .steps
        .iter()
        .zip(expected_bodies)
        .zip(expected_occurrences)
    {
        let planning = target.holes[step.hole].planning.as_ref().unwrap();
        assert_eq!(planning.delta, Some(delta));
        assert_eq!(planning.permutation, (0..clauses).collect::<Vec<_>>());
        let hole = &target.holes[step.hole].cq;
        let name = &hole.name;
        let declarations = &hole.declarations;
        let head = &hole.query.head;
        let expected: cq_lang_cq::Program = syn::parse2(quote! {
            struct #name;
            #(#declarations)*
            #head :- #body;
        })
        .unwrap();
        assert_eq!(hole, &expected);
        assert_eq!(
            *hole,
            syn::parse2::<cq_lang_cq::Program>(hole.to_token_stream()).unwrap()
        );
        cq_lang_cq::contract::check(hole).unwrap();
    }
    check(&source, &target).unwrap();
    let mutations: &[fn(&mut Fork)] = &[
        |f| f.context.delta_layouts.clear(),
        |f| {
            f.context.delta_layouts.pop();
        },
        |f| f.context.delta_layouts.reverse(),
        |f| {
            f.context
                .delta_layouts
                .push(f.context.delta_layouts[0].clone())
        },
        |f| f.context.delta_layouts[0].relation = 0,
        |f| f.context.delta_layouts[0].relation = usize::MAX,
        |f| f.context.delta_layouts[0].columns.swap(0, 1),
        |f| f.context.delta_layouts[0].key = 0,
        |f| f.context.delta_layouts[0].host = f.context.layouts[0].host.clone(),
        |f| f.context.delta_layouts[0].name = syn::parse_quote!(Recent),
        |f| {
            let hole = f.context.strata[0].steps[2].hole;
            f.holes[hole].cq.query.body[1] = syn::parse_quote!(Recent(x, y, z));
        },
        |f| {
            let hole = f.context.strata[0].steps[2].hole;
            let name = &f.context.delta_layouts[1].name;
            f.holes[hole].cq.query.body[1] = syn::parse_quote!(#name(x,y,z));
        },
    ];
    for (index, mutate) in mutations.iter().enumerate() {
        let mut changed = target.clone();
        mutate(&mut changed);
        assert!(
            check(&source, &changed).is_err(),
            "delta fork mutation {index}"
        );
    }
}

#[test]
fn delta_layout_reorders_heterogeneous_declaration_and_arguments_together() {
    let source = schedule(&syn::parse_quote! {
        struct ReverseDelta;
        relation E(x:i32,y:String) = (edges);
        relation R(x:i32,y:String);
        output R;
        R(*x,(*y).clone()) :- E(x,y);
        R(*x,(*y).clone()) :- E(_,y), R(x,y);
        strata { component [R]; }
        seminaive { scheme seminaive_covering;


            delta R = D;


            variant 0 seed { R(*x,(*y).clone()) :- E(x,y); }
            variant 1 delta 1 { R(*x,(*y).clone()) :- E(_,y), D(x,y); }
        }
    })
    .unwrap();
    let target = compile(&source).unwrap();
    let layout = &target.context.delta_layouts[0];
    let hole = &target.holes[target.context.strata[0].steps[0].hole].cq;
    let declaration = hole
        .declarations
        .iter()
        .find(|d| d.name == layout.name)
        .unwrap();
    assert_eq!(declaration.columns[0].ty, syn::parse_quote!(String));
    assert_eq!(declaration.columns[1].ty, syn::parse_quote!(i32));
    let name = &layout.name;
    let expected: BodyItem = syn::parse_quote!(#name(y,x));
    assert_eq!(hole.query.body[1], expected);
    check(&source, &target).unwrap();
}

#[test]
fn fork_preserves_generators_and_generated_join_values() {
    let source = schedule(&syn::parse_quote! {
        struct Generated;
        relation Seed(x:i32) = (seeds);
        relation Link(x:i32,y:i32) = (links);
        relation Reach(x:i32);
        output Reach;
        Reach(y) :- Seed(x), for y in [*x, *x];
        Reach(*z) :- Reach(x), where x < 3, for y in [*x + 1], Link(y,z);
        strata { component [Reach]; }
        seminaive { scheme seminaive_covering;


            delta Reach = Recent;


            variant 0 seed { Reach(y) :- Seed(x), for y in [*x, *x]; }
            variant 1 delta 0 {
                Reach(*z) :- Recent(x), where x < 3, for y in [*x + 1], Link(y,z);
            }
        }
    })
    .unwrap();
    let target = compile(&source).unwrap();
    check(&source, &target).unwrap();
    let stratum = &target.context.strata[0];
    for step in stratum.seeds.iter().chain(&stratum.steps) {
        let hole = &target.holes[step.hole].cq;
        cq_lang_cq::contract::check(hole).unwrap();
        let original = &source.seminaive.variants[step.variant].query;
        let generators = |query: &cq_lang_cq::Query| {
            query
                .body
                .iter()
                .filter_map(|item| match item {
                    BodyItem::For(generator) => Some(generator.to_token_stream().to_string()),
                    _ => None,
                })
                .collect::<Vec<_>>()
        };
        assert_eq!(generators(&hole.query), generators(original));
    }
    let mut changed = target.clone();
    let hole = stratum.steps[0].hole;
    changed.holes[hole].cq.query.body[2] = syn::parse_quote!(for y in [*x + 2]);
    assert!(check(&source, &changed).is_err());
}

#[test]
fn providers_are_copied_and_key_providers_are_storage_premises() {
    let mut source = authored();
    // Authored providers are declared verbatim tokens; a key-set token
    // declares membership, so hole inputs are unchanged by the key swap.
    let custom = |name: &str, protocol, hashed, reads: &[storage::provider::HostRead]| {
        storage::provider::declared(
            name,
            storage::provider::Spelling::Verbatim,
            protocol,
            storage::provider::Admission::None,
            hashed,
            storage::provider::TaskHasher::Fx,
            reads,
            &[],
        )
    };
    let protocol = source.layouts[0].protocol;
    source.tokens.extend([
        custom("custom_rows", None, false, &[]),
        custom("custom_index", Some(protocol), true, &[]),
        custom(
            "custom_keys",
            Some(storage::LayoutProtocol::Set),
            true,
            &[storage::provider::HostRead::Membership],
        ),
    ]);
    source.providers[2].delta = syn::parse_quote!(@custom_rows as custom::Rows<(i32, i32)>);
    source.providers[2].next = syn::parse_quote!(@custom_rows as custom::Rows<(i32, i32)>);
    source.layouts[0].provider = syn::parse_quote!(@custom_index as custom::Index);
    for negative in &mut source.negations {
        negative.provider = syn::parse_quote!(@custom_keys as custom::BorrowedKeys<_>);
    }
    let target = compile(&source).unwrap();
    assert_eq!(target.context.relations[2].providers, source.providers[2]);
    assert_eq!(
        target.context.layouts[0].provider,
        source.layouts[0].provider
    );
    assert_eq!(
        target.context.layouts[0].maintenance,
        source.layouts[0].maintenance
    );
    let replay: Fork = syn::parse2(target.to_token_stream()).unwrap();
    assert_eq!(target, replay);
    check(&source, &replay).unwrap();
    let mut invalid = target.clone();
    invalid.context.strata[0].keys[0].provider = storage::default_key_set().0;
    assert!(cq_lang_datalog_round::check_rewrite(&target, &invalid).is_err());
    assert!(check(&source, &invalid).is_err());
}

#[test]
fn repeated_negative_columns_are_filtered_once_before_distinct_key_projection() {
    let source = schedule(&syn::parse_quote! {
        struct RepeatedKeys;
        relation D(id:i32,x:String,y:String) = (domain);
        relation R(kind:String,left:String,right:String,extra:i32) = (blocked);
        relation A(id:i32);
        output A;
        A(*id) :- D(id,x,y), !R("blocked",x,x,_);
        A(*id) :- D(id,x,y), !R("blocked",x,y,_);
        A(*id) :- D(id,x,y), !R("blocked",y,y,_);
        strata { component [A]; }
        seminaive { scheme seminaive_covering;
            delta A = DA;
            variant 0 seed { A(*id) :- D(id,x,y), !R("blocked",x,x,_); }
            variant 1 seed { A(*id) :- D(id,x,y), !R("blocked",x,y,_); }
            variant 2 seed { A(*id) :- D(id,x,y), !R("blocked",y,y,_); }
        }
    })
    .unwrap();
    let target = compile(&source).unwrap();
    check(&source, &target).unwrap();
    assert_eq!(source.negations.len(), 2);
    assert_eq!(source.negations[0].columns, [1]);
    assert_eq!(source.negations[0].equalities, [(1, 2)]);
    let stratum = &target.context.strata[0];
    assert_eq!(stratum.keys.len(), 2);
    let key = &stratum.keys[0];
    assert_eq!(key.columns, [1]);
    assert_eq!(key.equalities, [(1, 2)]);
    assert_eq!(stratum.keys[1].columns, [1, 2]);
    assert!(stratum.keys[1].equalities.is_empty());
    let hole = &target.holes[key.hole].cq;
    assert_eq!(hole.query.head.args.len(), 1);
    let BodyItem::Positive { atom } = &hole.query.body[0] else {
        panic!("completed relation scan")
    };
    let blocked = &atom.args[0];
    let filter: BodyItem = syn::parse_quote!(where #blocked == ("blocked"));
    assert_eq!(hole.query.body[1], filter);
    let left = &atom.args[1];
    let right = &atom.args[2];
    let expected = BodyItem::Equality(syn::parse_quote!(#left = #right));
    assert_eq!(hole.query.body[2], expected);
    let name = &key.name;
    let expected_x: BodyItem = syn::parse_quote!(!#name(x));
    let expected_y: BodyItem = syn::parse_quote!(!#name(y));
    assert_eq!(
        target.holes[stratum.seeds[0].hole].cq.query.body[1],
        expected_x
    );
    assert_eq!(
        target.holes[stratum.seeds[2].hole].cq.query.body[1],
        expected_y
    );
    let restored: Fork = syn::parse2(target.to_token_stream()).unwrap();
    assert_eq!(restored, target);
    for equalities in [vec![], vec![(1, 3)], vec![(2, 1)], vec![(1, 2), (1, 2)]] {
        let mut changed = target.clone();
        changed.context.strata[0].keys[0].equalities = equalities;
        assert!(check(&source, &changed).is_err());
    }
    let mut changed = target.clone();
    changed.holes[key.hole].cq.query.body[1] = syn::parse_quote!(if true);
    assert!(check(&source, &changed).is_err());
    let mut changed_source = source.clone();
    changed_source.negations[0].equalities.clear();
    assert!(cq_lang_datalog_storage::contract::check(&changed_source).is_err());
}

#[test]
fn authored_variant_orders_become_explicit_plan_advice_on_their_holes() {
    let source: cq_lang_datalog_storage::seminaive::strata::source::Program = syn::parse_quote! {
        struct Heaps;
        relation Alloc(h:i32,t:i32) = (alloc);
        relation Component(a:i32,c:i32) = (component);
        relation Super(c:i32,t:i32) = (supers);
        relation Compat(h:i32,b:i32); relation Reach(x:i32,y:i32);
        output Compat, Reach;
        Helper: Compat(*h,*b) :- Alloc(h,t), Alloc(b,a), Component(a,c), Super(c,t);
        Reach(*x,*y) :- Alloc(x,y);
        Step: Reach(*x,*z) :- Alloc(x,y), Reach(y,z), Alloc(z,x);
    };
    let strata = cq_datalog_stratify::compile(&source).unwrap();
    let plans = vec![
        cq_datalog_seminaive::RulePlan {
            rule: syn::parse_quote!(Helper),
            delta: None,
            min_driven: Vec::new(),
            difference: None,
            order: vec![
                syn::parse_quote!(Super),
                syn::parse_quote!(Component),
                syn::parse_quote!(Alloc@1),
            ],
        },
        cq_datalog_seminaive::RulePlan {
            rule: syn::parse_quote!(Step),
            delta: Some(syn::parse_quote!(Reach)),
            min_driven: Vec::new(),
            difference: None,
            order: vec![syn::parse_quote!(Reach), syn::parse_quote!(Alloc@2)],
        },
    ];
    let seminaive = cq_datalog_seminaive::compile_with_advice(
        &strata,
        cq_datalog_seminaive::DriverPolicy::DeltaFirst,
        &plans,
    )
    .unwrap();
    assert_eq!(
        seminaive
            .variants
            .iter()
            .map(|v| v.authored)
            .collect::<Vec<_>>(),
        [true, false, true]
    );
    let fork = compile(&schedule(&seminaive).unwrap()).unwrap();
    let advice = |variant: usize| {
        let rule = fork
            .context
            .strata
            .iter()
            .flat_map(|s| s.seeds.iter().chain(&s.steps))
            .find(|rule| rule.variant == variant)
            .unwrap();
        let hole = &fork.holes[rule.hole];
        let pipeline = hole.invocation_pipeline().unwrap();
        let plan = &pipeline.passes[hole.plan.unwrap()];
        without_ordering(plan.arguments.clone()).to_string().replace(' ', "")
    };
    // The hole body already follows the authored order (Super is the scan),
    // so the advice names the hole's inputs by pre-normalization clause position.
    let helper = fork
        .context
        .strata
        .iter()
        .flat_map(|s| s.seeds.iter().chain(&s.steps))
        .find(|rule| rule.variant == 0)
        .unwrap();
    let Some(cq_lang_datalog_round::ScanBinding {
        source: cq_lang_datalog_round::InputSource::Layout(layout),
        ..
    }) = &helper.scan
    else {
        panic!("seed scans a layout");
    };
    let scanned = fork.context.layouts[*layout].relation;
    assert_eq!(fork.context.relations[scanned].declaration.name, "Super");
    assert_eq!(
        advice(0),
        "order(__cq_datalog_scan_0@0,__cq_datalog_layout_1@1,__cq_datalog_layout_2@2,__cq_datalog_layout_2@3)"
    );
    assert_eq!(advice(1), "");
    assert!(
        advice(2).starts_with("order(__cq_datalog_scan_"),
        "{}",
        advice(2)
    );
    // Every hole still compiles through its checked pipeline.
    check(&schedule(&seminaive).unwrap(), &fork).unwrap();
    let storage = schedule(&seminaive).unwrap();
    let queue = cq_datalog_fork::default_pipeline();
    assert!(cq_datalog_fork::compile_with(&storage, quote!(cq = #queue; lower = 2;)).is_err());
    let mut conflicting = queue;
    conflicting.passes[0].arguments = quote!(no_reduce);
    assert!(
        cq_datalog_fork::compile_with(&storage, quote!(cq = #conflicting; lower = 2; plan = 0;))
            .is_err()
    );
}

#[test]
fn step_advice_remaps_delta_occurrences_and_uses_cq_checkers() {
    use cq_datalog_seminaive::{DriverPolicy, RulePlan};
    let source = syn::parse_quote! {
        struct Advice;
        relation E(x:i32,y:i32) = (edges);
        relation R(x:i32,y:i32);
        output R;
        R(*x,*y) :- E(x,y);
        Step: R(*x,*z) :- R(x,y), R(y,z), E(x,z);
    };
    let strata = cq_datalog_stratify::compile(&source).unwrap();
    let generic = RulePlan {
        rule: syn::parse_quote!(Step),
        delta: None,
        order: vec![
            syn::parse_quote!(R@0),
            syn::parse_quote!(R@1(y)),
            syn::parse_quote!(R@1),
            syn::parse_quote!(E),
        ],
        min_driven: Vec::new(),
        difference: None,
    };
    let specific = RulePlan {
        delta: Some(syn::parse_quote!(R@1)),
        order: vec![
            syn::parse_quote!(R@0),
            syn::parse_quote!(E(x)),
            syn::parse_quote!(R@1),
            syn::parse_quote!(E),
        ],
        ..generic.clone()
    };
    let seminaive = cq_datalog_seminaive::compile_with_advice(
        &strata,
        DriverPolicy::DeltaFirst,
        &[generic, specific],
    )
    .unwrap();
    assert_eq!(seminaive.variants[1].steps[1].occurrence, 1);
    assert_eq!(seminaive.variants[2].steps[1].occurrence, 2);
    let fork = compile(&schedule(&seminaive).unwrap()).unwrap();
    let restored: Fork = syn::parse2(fork.to_token_stream()).unwrap();
    assert_eq!(restored, fork);
    for hole in fork.holes.iter().filter(|hole| {
        !without_ordering(hole.invocation_pipeline().unwrap().passes[hole.plan.unwrap()]
            .arguments
            .clone())
            .is_empty()
    }) {
        use syn::parse::{Parse, Parser};
        let parser = |input: syn::parse::ParseStream<'_>| {
            let no_reduce: syn::Ident = input.parse()?;
            assert_eq!(no_reduce, "no_reduce");
            input.parse::<syn::Token![,]>()?;
            let _: syn::Ident = input.parse()?;
            let entries;
            syn::parenthesized!(entries in input);
            entries.parse_terminated(cq_order::OrderAtom::parse, syn::Token![,])
        };
        let args = without_ordering(hole.invocation_pipeline().unwrap().passes[hole.plan.unwrap()]
            .arguments
            .clone());
        let selectors = parser.parse2(args).unwrap().into_iter().collect::<Vec<_>>();
        let normal = cq_lang_datalog_round::cq::normal::normalize(&hole.cq).unwrap();
        // compile_explicit resolves the advice; check_advice runs WF-VO,
        // VO-Order and the selected CK-LookupExpand phases on the produced schedule.
        let planned = cq_order::compile_explicit(&normal, &selectors).unwrap();
        cq_order::check_advice(&normal, &planned, &selectors).unwrap();
        let mut incomplete = selectors.clone();
        incomplete.remove(if incomplete[1].occurrence == Some(1) {
            2
        } else {
            3
        });
        let planned = cq_order::compile_explicit(&normal, &incomplete).unwrap();
        assert!(cq_order::check_advice(&normal, &planned, &incomplete).is_err());
        let mut invalid = selectors.clone();
        invalid[1].columns = Some(vec![syn::parse_quote!(not_a_column)]);
        assert!(cq_order::compile_explicit(&normal, &invalid).is_err());
    }
    let mut invalid = seminaive.clone();
    invalid.variants[1].steps[0].occurrence = 99;
    assert!(cq_datalog_seminaive::check(&strata, &invalid).is_err());
}

#[test]
fn inserted_constraints_shift_physical_sites_but_not_planner_inputs() {
    use cq_datalog_seminaive::{DriverPolicy, RulePlan};
    use syn::parse::Parser;
    let source = syn::parse_quote! {
        struct Intersection;
        relation Seed(a:i32,b:i32) = (seed);
        relation R(a:i32,x:i32) = (r);
        relation Out(x:i32);
        output Out;
        Join: Out(*x) :- Seed(a,a), R(a,x), R(a,x);
    };
    let strata = cq_datalog_stratify::compile(&source).unwrap();
    let advice = RulePlan {
        rule: syn::parse_quote!(Join),
        delta: None,
        order: vec![
            syn::parse_quote!(Seed),
            syn::parse_quote!(R@2(a)),
            syn::parse_quote!(R@1),
            syn::parse_quote!(R@2),
        ],
        min_driven: vec![vec![syn::parse_quote!(R@2), syn::parse_quote!(R@1)]],
        difference: None,
    };
    let inc = cq_datalog_seminaive::compile_with_advice(
        &strata, DriverPolicy::WrittenOrder, &[advice],
    ).unwrap();
    let fork = compile(&schedule(&inc).unwrap()).unwrap();
    let hole = &fork.holes[0];
    let pipeline = hole.invocation_pipeline().unwrap();
    let options: cq_planning::PlanOptions =
        syn::parse2(pipeline.passes[hole.plan.unwrap()].arguments.clone()).unwrap();
    let order = options.order.as_ref().unwrap();
    let positions: Vec<_> = order.iter().map(|s| s.resolve(&hole.cq).unwrap()).collect();
    assert_eq!(positions, [0, 2, 1, 2]);
    let (normal, vo) = cq_planning::prefix_valuation(&hole.cq, &options).unwrap();
    let reads = cq_planning::first_reads(&normal, &vo);
    let physical = (|input: syn::parse::ParseStream<'_>| {
        let _: cq_stage::Invocation = input.parse()?;
        input.parse::<syn::Token![;]>()?;
        let _: syn::Ident = input.parse()?;
        let site;
        syn::parenthesized!(site in input);
        site.parse_terminated(<cq_order::OrderAtom as syn::parse::Parse>::parse, syn::Token![,])
    }).parse2(pipeline.passes[hole.lower + 1].arguments.clone()).unwrap();
    let sites: Vec<_> = physical.iter().map(|s| {
        let i = s.resolve(&normal).unwrap();
        assert!(reads.contains_key(&format!("{}@{i}", s.relation)));
        i
    }).collect();
    assert_eq!(sites, [3, 2]);
    if let Some(path) = std::env::var_os("CQ_ROCQ_OCCURRENCES") {
        let clauses = |cq: &cq_lang_cq::Program| {
            cq.query.body.iter().enumerate().filter_map(|(i, item)| {
                matches!(item, BodyItem::Positive { .. }).then_some(i)
            }).collect::<Vec<_>>()
        };
        let planning = hole.planning.as_ref().unwrap();
        let requests: Vec<_> = planning.steps.iter().map(|s| s.occurrence).collect();
        let list = |xs: &[usize]| format!("{xs:?}").replace(',', ";");
        std::fs::write(path, format!(
            "From Stdlib Require Import List. Import ListNotations.\n\
             From Calculus Require Import OccurrenceTransport.\n\
             Definition keys := {}. Definition hole := {}. Definition normal := {}.\n\
             Example inputs : translate keys hole {} = map (@Some nat) {}.\n\
             Proof. vm_compute. reflexivity. Qed.\n\
             Example sites : translate keys normal {} = map (@Some nat) {}.\n\
             Proof. vm_compute. reflexivity. Qed.\n",
            list(&planning.order), list(&clauses(&hole.cq)), list(&clauses(&normal)),
            list(&requests), list(&positions), list(&planning.min_driven[0]), list(&sites),
        )).unwrap();
    }
}

#[test]
fn min_driven_rule_sites_preserve_recorded_pipeline_ordinals() {
    use cq_datalog_seminaive::{DriverPolicy, RulePlan};
    let source = syn::parse_quote! {
        struct Intersection;
        relation Seed(a:i32) = (seed);
        relation R(a:i32,x:i32) = (r);
        relation S(a:i32,x:i32) = (s);
        relation Out(x:i32);
        output Out;
        Join: Out(*x) :- Seed(a), R(a,x), S(a,x);
    };
    let strata = cq_datalog_stratify::compile(&source).unwrap();
    let baseline = cq_datalog_seminaive::compile(&strata).unwrap();
    let baseline = compile(&schedule(&baseline).unwrap()).unwrap();
    let advice = RulePlan {
        rule: syn::parse_quote!(Join),
        delta: None,
        order: vec![
            syn::parse_quote!(Seed),
            syn::parse_quote!(R(a, x)),
            syn::parse_quote!(S),
        ],
        min_driven: vec![vec![syn::parse_quote!(R), syn::parse_quote!(S)]],
        difference: None,
    };
    let seminaive =
        cq_datalog_seminaive::compile_with_advice(&strata, DriverPolicy::WrittenOrder, &[advice])
            .unwrap();
    let fork = compile(&schedule(&seminaive).unwrap()).unwrap();
    let (before, after) = (&baseline.holes[0], &fork.holes[0]);
    assert_eq!(before.lower, after.lower);
    assert_eq!(before.plan, after.plan);
    assert_eq!(before.pipeline.passes.len(), after.pipeline.passes.len());
    let invocation = after.invocation_pipeline().unwrap();
    let wrapper = &invocation.passes[after.lower + 1];
    assert_eq!(
        wrapper.path.segments.last().unwrap().ident,
        "min_driven_before"
    );
    let arguments = wrapper.arguments.to_string();
    assert!(arguments.contains("min_driven"));
    assert!(
        arguments.contains(
            &before.pipeline.passes[before.lower + 1]
                .path
                .to_token_stream()
                .to_string()
        )
    );
    let restored: Fork = syn::parse2(fork.to_token_stream()).unwrap();
    assert_eq!(restored, fork);
    let mut invalid = seminaive.clone();
    invalid.variants[0].min_driven = vec![vec![1, 1]];
    assert!(cq_datalog_seminaive::check(&strata, &invalid).is_err());
}

/// The hole's planning invocation receives the recorded ordering inputs as
/// `PlanOptions` and the checked VO records them unchanged.
fn planned(hole: &cq_lang_datalog_round::Hole) -> cq_lang_vo::Program {
    let pipeline = hole.invocation_pipeline().unwrap();
    let options: cq_planning::PlanOptions =
        syn::parse2(pipeline.passes[hole.plan.unwrap()].arguments.clone()).unwrap();
    cq_planning::prefix_valuation(&hole.cq, &options).unwrap().1
}

#[test]
fn upstream_ordering_facts_survive_both_driver_policies_and_cq_planning() {
    use cq_datalog_seminaive::DriverPolicy;
    let source = syn::parse_quote! {
        struct Paths;
        relation E(x:i32,y:i32) = (edges);
        relation R(x:i32,y:i32);
        output R;
        R(*x,*y) :- E(x,y);
        R(*x,*z) :- R(x,y), R(y,z);
    };
    let strata = cq_datalog_stratify::compile(&source).unwrap();
    for driver in [DriverPolicy::WrittenOrder, DriverPolicy::DeltaFirst] {
        let seminaive = cq_datalog_seminaive::compile_with_driver(&strata, driver).unwrap();
        assert_eq!(seminaive.driver, driver);
        let parsed: cq_lang_datalog_round::seminaive::Program =
            syn::parse2(seminaive.to_token_stream()).unwrap();
        assert_eq!(seminaive, parsed);
        assert_eq!(
            seminaive.variants[2].order,
            if driver == DriverPolicy::DeltaFirst { vec![1, 0] } else { vec![0, 1] }
        );
        let storage = schedule(&seminaive).unwrap();
        let fork = compile(&storage).unwrap();
        let parsed: Fork = syn::parse2(fork.to_token_stream()).unwrap();
        assert_eq!(parsed, fork);
        for stratum in &fork.context.strata {
            for rule in stratum.seeds.iter().chain(&stratum.steps) {
                let variant = &seminaive.variants[rule.variant];
                let hole = &fork.holes[rule.hole];
                let facts = hole.planning.as_ref().unwrap();
                assert_eq!(facts.delta, variant.delta);
                assert_eq!(facts.driver, driver);
                assert_eq!(facts.permutation, variant.order);
                assert_eq!(facts.shared_demand, None);
                let seed = variant.delta.is_none();
                let delta = variant.delta.map_or_else(|| quote!(none), |delta| {
                    let delta = syn::Index::from(delta);
                    quote!(#delta)
                });
                let permutation = variant.order.iter().copied().map(syn::Index::from);
                let origins = facts.origins.iter().map(|o| &o.0);
                let label = &variant.query.head.relation;
                let expected = syn::parse2(quote!(ordering(seed = #seed, delta = #delta,
                    driver = #driver, permutation = [#(#permutation),*], shared_demand = none, origins = [#(#origins),*] #label)))
                    .unwrap();
                let vo = planned(hole);
                assert_eq!(vo.valuation.ordering, Some(expected));
                let (_, plain) = cq_planning::prefix_valuation(&hole.cq, &Default::default()).unwrap();
                assert_eq!(plain.valuation.steps, vo.valuation.steps);
                let changes: &[fn(&mut cq_lang_datalog_round::Planning)] = &[
                    |f| f.delta = Some(99),
                    |f| f.permutation.clear(),
                    |f| f.origins[0].0.recursive = !f.origins[0].0.recursive,
                    |f| {
                        f.driver = if f.driver == DriverPolicy::WrittenOrder {
                            DriverPolicy::DeltaFirst
                        } else {
                            DriverPolicy::WrittenOrder
                        };
                    },
                ];
                for change in changes {
                    let mut changed = fork.clone();
                    change(changed.holes[rule.hole].planning.as_mut().unwrap());
                    assert!(check(&storage, &changed).is_err());
                }
            }
        }
    }
}

#[test]
fn optional_stratum_shared_demand_is_checked_and_recorded_without_ranking() {
    let storage = authored();
    let baseline = compile(&storage).unwrap();
    let layout = &baseline.context.layouts[0];
    let relation = &baseline.context.relations[layout.relation].declaration.name;
    let columns = layout.columns[..layout.key].iter().copied().map(syn::Index::from);
    let supplied = cq_datalog_fork::compile_with(
        &storage,
        quote!(shared_demand = [[#relation(#(#columns),*)]];),
    ).unwrap();
    let parsed: Fork = syn::parse2(supplied.to_token_stream()).unwrap();
    assert_eq!(parsed, supplied);
    check(&storage, &parsed).unwrap();
    for (before, after) in baseline.holes.iter().zip(&supplied.holes) {
        assert_eq!(before.cq, after.cq);
        if let Some(facts) = &after.planning {
            assert_eq!(facts.shared_demand.as_ref().unwrap().len(), 1);
            let (before, after) = (planned(before), planned(after));
            assert_eq!(before.valuation.steps, after.valuation.steps);
            let recorded = after.valuation.ordering.as_ref().unwrap();
            assert_eq!(recorded.shared_demand.as_ref().unwrap().len(), 1);
        } else {
            assert_eq!(before, after);
        }
    }
    assert!(cq_datalog_fork::compile_with(&storage, quote!(shared_demand = [];)).is_err());
    assert!(cq_datalog_fork::compile_with(
        &storage,
        quote!(shared_demand = [[Missing(0)]];),
    ).is_err());
}

#[test]
fn heapalloc_disconnected_authored_order_is_rejected_at_cq_boundary() {
    use cq_datalog_seminaive::{DriverPolicy, RulePlan};
    use syn::parse::{Parse, Parser};
    let source = syn::parse_quote! {
        struct Heaps;
        relation Alloc(h:i32,t:i32) = (alloc);
        relation Component(a:i32,c:i32) = (component);
        relation Super(c:i32,t:i32) = (supertype);
        relation Compat(h:i32,b:i32);
        output Compat;
        HeapAllocHelper: Compat(*heap,*baseheap) :-
            Alloc(heap,heaptype), Alloc(baseheap,baseheaptype),
            Component(baseheaptype,comptype), Super(comptype,heaptype),
            where baseheaptype != constants.object_array;
    };
    let strata = cq_datalog_stratify::compile(&source).unwrap();
    let advice = RulePlan {
        rule: syn::parse_quote!(HeapAllocHelper),
        delta: None,
        order: vec![
            syn::parse_quote!(Alloc@0),
            syn::parse_quote!(Alloc@1),
            syn::parse_quote!(Component),
            syn::parse_quote!(Super),
        ],
        min_driven: Vec::new(),
        difference: None,
    };
    let seminaive = cq_datalog_seminaive::compile_with_advice(
        &strata, DriverPolicy::WrittenOrder, &[advice],
    ).unwrap();
    let fork = compile(&schedule(&seminaive).unwrap()).unwrap();
    let hole = &fork.holes[fork.context.strata[0].seeds[0].hole];
    let arguments = without_ordering(hole.invocation_pipeline().unwrap().passes[hole.plan.unwrap()].arguments.clone());
    let selectors = (|input: syn::parse::ParseStream<'_>| {
        let order: syn::Ident = input.parse()?;
        assert_eq!(order, "order");
        let entries;
        syn::parenthesized!(entries in input);
        entries.parse_terminated(cq_order::OrderAtom::parse, syn::Token![,])
    }).parse2(arguments).unwrap().into_iter().collect::<Vec<_>>();
    let normal = cq_lang_cq::normal::normalize(&hole.cq).unwrap();
    let advised = cq_order::compile_explicit(&normal, &selectors).unwrap();
    assert!(cq_order::check_advice(&normal, &advised, &selectors).is_err());
}
