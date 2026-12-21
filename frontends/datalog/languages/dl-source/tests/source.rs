use cq_lang_datalog_source::{Program, contract};

#[test]
fn negation_keys_can_be_bound_by_preceding_rust_clauses_only() {
    for binding in ["let y = x", "let y = *x + 1", "for y in 0..*x"] {
        for (tail, safe) in [(format!("{binding}, !N(y)"), true), (format!("!N(y), {binding}"), false)] {
            let program: Program = syn::parse_str(&format!(
                "struct P; relation E(x:i32) = (e); relation N(x:i32) = (n); relation A(x:i32); output A; A(x) :- E(x), {tail};"
            )).unwrap();
            assert_eq!(contract::check(&program).is_ok(), safe, "{tail}");
        }
    }
}

#[test]
fn source_interns_domains_once_and_preserves_recorded_identities() {
    use quote::ToTokens;
    let source: Program = syn::parse_quote! {
        struct Domains;
        relation Unused(x:u32 in (other)) = (unused);
        relation Input(x:u32 in (names)) = (input);
        relation Output(x:u32 in (names));
        output Output;
        Output(*x) :- Input(x);
    };
    let ids: Vec<_> = source
        .declarations
        .iter()
        .map(|relation| relation.columns[0].domain.as_ref().unwrap().id)
        .collect();
    assert_eq!(
        ids,
        [
            Some(cq_syntax::DomainId(0)),
            Some(cq_syntax::DomainId(1)),
            Some(cq_syntax::DomainId(1)),
        ]
    );
    let mut reordered = source.clone();
    reordered.declarations.swap(0, 1);
    let parsed: Program = syn::parse2(reordered.to_token_stream()).unwrap();
    assert_eq!(parsed, reordered);
    contract::check(&parsed).unwrap();
}

#[test]
fn exhausted_domain_ids_are_rejected_at_the_source_boundary() {
    let result = syn::parse2::<Program>(quote::quote! {
        struct Domains;
        relation Input(x:u32 in [4294967295] (names)) = (input);
        relation Other(x:u32 in (other)) = (other);
        output Input;
    });
    assert!(result.is_err());
}

#[test]
fn declaration_rule_and_output_obligations_are_checked() {
    for source in [
        "struct P; relation E(x:i32) = (e); relation A(x:i32); output A;",
        "struct P; relation E() = (e); relation A(x:i32); output A; A(1) :- E();",
        "struct P; relation E(x:i32,x:i32) = (e); relation A(x:i32); output A; A(*x) :- E(x,y);",
        "struct P; relation E(x:i32) = (e); relation E(x:i32); output E; E(*x) :- E(x);",
        "struct P; relation E(x:i32) = (e); relation A(x:i32); output Missing; A(*x) :- E(x);",
        "struct P; relation E(x:i32) = (e); relation A(x:i32); output A; Missing(*x) :- E(x);",
        "struct P; relation E(x:i32) = (e); relation A(x:i32); output A; A(*x) :- Missing(x);",
        "struct P; relation E(x:i32) = (e); relation A(x:i32); output A; A(*x) :- E(x,y);",
        "struct P; relation E(x:i32) = (e); relation A(x:i32); output A; A(*x,*x) :- E(x);",
    ] {
        let program: Program = syn::parse_str(source).unwrap();
        assert!(contract::check(&program).is_err(), "{source}");
    }
}

#[test]
fn relational_predicates_share_cq_parsing_checking_and_printing() {
    use quote::ToTokens;
    for predicate in [
        "x == 1",
        "x != constants.excluded",
        "x < limit",
        "x <= 10",
        "x > 0",
        "x >= 0",
        "x in [1, 2, 3]",
        "x in 0..10",
        "x in 0..=10",
        "x == y",
        "x >= 0 && x < 10",
        "x == 1 || x == 3",
        "x == closed_host_value()",
    ] {
        let source = format!(
            "struct P; relation E(x:i32,y:i32) = (e); relation A(x:i32); output A; A(*x) :- E(x,y), where {predicate};"
        );
        let program: Program = syn::parse_str(&source).unwrap();
        contract::check(&program).unwrap();
        let printed = program.to_token_stream();
        assert!(printed.to_string().contains("where"), "{predicate}");
        assert_eq!(program, syn::parse2(printed).unwrap());
    }
}

#[test]
fn aggregates_and_nested_blocks_are_rejected_at_the_source_boundary() {
    for body in [
        "E(x), agg n = count(y) in E(y)",
        "{ E(x) } | { E(x) }",
        "{ E(x) } else { E(x) }",
        "E(x), custom! { arbitrary text }",
    ] {
        let source = format!(
            "struct P; relation E(x:i32) = (e); relation A(x:i32); output A; A(*x) :- {body};"
        );
        let program: Program = syn::parse_str(&source).unwrap();
        assert!(contract::check(&program).is_err());
    }
}

#[test]
fn recursive_heads_accept_computations_and_let_bindings_in_seeds_and_steps() {
    for head in ["*x + 1", "42", "owned", "*x"] {
        let source = format!(
            "struct P; relation E(x:i32) = (e); relation A(x:i32); output A; A({head}) :- E(x), let owned = *x + 1; A({head}) :- A(x), where x < 10, let owned = *x + 1;"
        );
        let program: Program = syn::parse_str(&source).unwrap();
        contract::check(&program).unwrap();
    }
    for head in ["*x", "(*x).clone()", "((*x)).clone()"] {
        let source = format!(
            "struct P; relation E(x:String) = (e); relation A(x:String); output A; A({head}) :- E(x); A({head}) :- A(x);"
        );
        let program: Program = syn::parse_str(&source).unwrap();
        contract::check(&program).unwrap();
    }
}

#[test]
fn computed_acyclic_heads_and_safe_negative_wildcards_remain_supported() {
    let program: Program = syn::parse_quote! {
        struct P;
        relation E(x:i32,y:i32) = (e);
        relation Blocked(x:i32,y:i32) = (blocked);
        relation A(x:i32);
        output A;
        A(*x + *y) :- E(x,y), !Blocked(x,_), !Blocked(_,_);
    };
    contract::check(&program).unwrap();
}

#[test]
fn source_negation_does_not_introduce_bindings_or_accept_row_expressions() {
    for body in [
        "E(x), !E(y)",
        "!E(x), E(x)",
        "E(x), !E(*x)",
        "E(x), !E(x + 1)",
        "E(x), !E(x,y)",
        "E(x), !Missing(x)",
    ] {
        let source = format!(
            "struct P; relation E(x:i32) = (e); relation A(x:i32); output A; A(*x) :- {body};"
        );
        let program: Program = syn::parse_str(&source).unwrap();
        assert!(contract::check(&program).is_err(), "{source}");
    }
}

#[test]
fn ordered_outputs_round_trip_and_reject_invalid_lists() {
    use quote::ToTokens;
    let program: Program = syn::parse_quote! {
        struct P;
        relation E(x:i32) = (e);
        relation A(x:i32); relation B(x:i32);
        output B, A;
        A(*x) :- E(x);
        B(*x + 1) :- E(x);
    };
    contract::check(&program).unwrap();
    let expected: Vec<syn::Ident> = vec![syn::parse_quote!(B), syn::parse_quote!(A)];
    assert_eq!(program.outputs, expected);
    assert_eq!(program, syn::parse2(program.to_token_stream()).unwrap());
    for outputs in [
        vec![],
        vec![syn::parse_quote!(A), syn::parse_quote!(A)],
        vec![syn::parse_quote!(A), syn::parse_quote!(Missing)],
    ] {
        let mut changed = program.clone();
        changed.outputs = outputs;
        assert!(contract::check(&changed).is_err());
    }
    assert!(syn::parse_str::<Program>("struct P; output;").is_err());
    assert!(syn::parse_str::<Program>("struct P; output A,;").is_err());
}

#[test]
fn negative_constants_are_closed_over_the_rule_environment() {
    for constant in [
        "1",
        "-1",
        "symbol(\"abstract\")",
        "(host_constant)",
        "String::from(\"λ\")",
    ] {
        let source = format!(
            "struct P; relation E(x:i32) = (e); relation A(x:i32); output A; A(*x) :- E(x), !E({constant});"
        );
        contract::check(&syn::parse_str::<Program>(&source).unwrap()).unwrap();
    }
    for body in [
        "E(x), !E(symbol(x))",
        "!E(symbol(x)), E(x)",
        "E(x), let y = x, !E(symbol(y))",
        "E(x), !E(hidden!())",
    ] {
        let source = format!(
            "struct P; relation E(x:i32) = (e); relation A(x:i32); output A; A(*x) :- {body};"
        );
        assert!(contract::check(&syn::parse_str::<Program>(&source).unwrap()).is_err());
    }
}

#[test]
fn edb_outputs_are_declared_and_can_stand_alone() {
    use quote::ToTokens;
    for source in [
        "struct P; relation E(x:String) = (e); output E;",
        "struct P; relation E(x:String) = (e); relation F(x:i32) = (f); output F, E;",
        "struct P; relation E(x:String) = (e); relation A(x:String); output E, A; A((*x).clone()) :- E(x);",
        "struct P; relation E(x:String) = (e); relation A(x:String); output A, E; A((*x).clone()) :- E(x);",
    ] {
        let program: Program = syn::parse_str(source).unwrap();
        contract::check(&program).unwrap();
        assert_eq!(
            program,
            syn::parse2::<Program>(program.to_token_stream()).unwrap()
        );
    }
}

#[test]
fn dfs_reachability_matches_nonempty_path_closure() {
    use cq_lang_datalog_source::Graph;
    let base: Program = syn::parse_quote! {
        struct P;
        relation A(x:i32); relation B(x:i32); relation C(x:i32);
        output A;
    };
    // Every directed graph on three vertices includes disconnected vertices,
    // self loops, longer cycles and duplicate reachability paths.
    for mask in 0..(1usize << 9) {
        let mut program = base.clone();
        let mut expected = vec![vec![false; 3]; 3];
        let mut edges = Vec::new();
        for (head, row) in expected.iter_mut().enumerate() {
            for (input, reachable) in row.iter_mut().enumerate() {
                if mask & (1 << (head * 3 + input)) != 0 {
                    let h = &base.declarations[head].name;
                    let b = &base.declarations[input].name;
                    program.rules.push(syn::parse_quote!(#h(*x) :- #b(x);));
                    edges.push((head, input, false));
                    *reachable = true;
                }
            }
        }
        for k in 0..3 {
            for i in 0..3 {
                for j in 0..3 {
                    expected[i][j] |= expected[i][k] && expected[k][j];
                }
            }
        }
        let graph = Graph::new(&program).unwrap();
        assert_eq!(graph.names, ["A", "B", "C"]);
        assert_eq!(graph.edges, edges);
        assert_eq!(graph.reach, expected, "edge mask {mask}");
    }
}

#[test]
fn negative_edges_preserve_stratification_and_edge_order() {
    use cq_lang_datalog_source::Graph;
    let mut program: Program = syn::parse_quote! {
        struct P;
        relation E(x:i32) = (e);
        relation A(x:i32); relation B(x:i32);
        output A;
        A(*x) :- E(x), !B(x), E(x);
        B(*x) :- E(x);
    };
    let graph = Graph::new(&program).unwrap();
    assert_eq!(
        graph.edges,
        [(1, 0, false), (1, 2, true), (1, 0, false), (2, 0, false)]
    );
    assert_eq!(
        graph.reach,
        [
            vec![false, false, false],
            vec![true, false, true],
            vec![true, false, false]
        ]
    );
    program.rules.push(syn::parse_quote!(B(*x) :- A(x);));
    assert!(Graph::new(&program).is_err());
}

#[test]
fn typed_projection_checks_rewritten_scope_and_schema_ids() {
    use cq_lang_datalog_source::check_query;
    let p: Program = syn::parse_quote! {
        struct P;
        relation E(x:u32 in (names)) = (edges);
        relation T(x:u32 in (names)) = (tags);
        relation A(x:u32);
        output A;
        A(x) :- E(x), E(x), !T(x);
    };
    let mut schema = p.declarations.clone();
    schema[0].columns[0].domain.as_mut().unwrap().id = Some(cq_syntax::DomainId(u32::MAX));
    schema[1].columns[0].domain.as_mut().unwrap().id = None;
    assert!(check_query(&p, &p.rules[0], &schema).is_err());
    for q in [
        syn::parse_quote!(A(x) :- E(x), !T(y);),
        syn::parse_quote!(A(x) :- E(x), T(x,x);),
        syn::parse_quote!(A(x) :- E(x), where y == x, T(y);),
        syn::parse_quote!(A(x) :- E(x), if *y > 1, T(y);),
    ] {
        assert!(check_query(&p, &q, &p.declarations).is_err());
    }
}

#[test]
fn reusable_query_context_preserves_full_schema_projection() {
    use cq_lang_datalog_source::{QueryChecker, check_query};
    use quote::quote;
    let program: Program = syn::parse_quote! {
        struct P;
        relation E(x:i32) = (e);
        relation Text(x:String) = (text);
        relation Unused(x:bool) = (unused);
        relation A(x:i32);
        relation __cq_datalog_checked_head_0(x:i32);
        output A;
        A(*x) :- E(x), where x > 0;
        A(1) :- Text(s), if s.starts_with("a");
        A(*x) :- A(x), where x < 10;
    };
    let mut checker = QueryChecker::new(&program, &program.declarations);
    for rule in &program.rules {
        let mut fresh = cq_datalog_support::Fresh::new(&program);
        let mut query = rule.clone();
        query.head.relation = fresh.id("checked_head");
        let mut output = program.declarations[3].clone();
        output.name = query.head.relation.clone();
        let declarations = &program.declarations;
        let full: cq_lang_cq::Program = syn::parse2(quote! {
            struct P; #(#declarations)* #output #query
        })
        .unwrap();
        cq_lang_cq::contract::check(&full).unwrap();
        checker.check(rule).unwrap();
        check_query(&program, rule, declarations).unwrap();
    }
    // Standalone callers can supply declarations not present in the source.
    // Even unused malformed declarations and synthetic-head collisions matter.
    let rule = &program.rules[0];
    let mut declarations = program.declarations.clone();
    declarations.push(declarations[2].clone());
    assert!(check_query(&program, rule, &declarations).is_err());
    declarations.pop();
    declarations[2] = syn::parse_quote!(relation Unused() = (unused););
    assert!(check_query(&program, rule, &declarations).is_err());
    declarations = program.declarations.clone();
    declarations[2].name = syn::parse_quote!(__cq_datalog_checked_head_1);
    assert!(check_query(&program, rule, &declarations).is_err());
    declarations[2].name = syn::parse_quote!(__cq_datalog_checked_head_2);
    let mut checker = QueryChecker::new(&program, &declarations);
    for _ in 0..3 {
        checker.check(rule).unwrap();
        check_query(&program, rule, &declarations).unwrap();
    }
}
