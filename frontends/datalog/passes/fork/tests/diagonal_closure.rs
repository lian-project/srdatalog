use cq_lang_datalog_round::{
    Program,
    cycle::{Certificate, recognize},
};

fn compile(text: &str, specialize: bool) -> Program {
    let mut strata = cq_datalog_stratify::compile(&syn::parse_str(text).unwrap()).unwrap();
    if specialize {
        strata = cq_datalog_specialize::compile(&strata).unwrap();
    }
    let inc = cq_datalog_incremental::compile(&strata).unwrap();
    let storage = cq_datalog_storage::compile(&inc).unwrap();
    cq_datalog_fork::compile(&storage).unwrap()
}

const SOURCE: &str = "struct Graph;
    relation Links(a:u32,b:u32) = (links);
    relation T(a:u32,b:u32);
    relation Cyclic(a:u32);
    output Cyclic;
    T(*a,*b) :- Links(a,b);
    T(*a,*b) :- T(a,m), Links(m,b);
    Cyclic(*v) :- T(v,v);";

#[test]
fn private_closure_erases_exactly_with_or_without_specialized_views() {
    for step in ["T(a,m), Links(m,b)", "Links(a,m), T(m,b)"] {
        for specialize in [false, true] {
            let p = compile(&SOURCE.replace("T(a,m), Links(m,b)", step), specialize);
            let plan = recognize(&p, 0).unwrap();
            assert_eq!((plan.edge, plan.closure, plan.result), (0, 1, 2));
            assert_eq!(plan.erase(), &p);
            let forged = Certificate {
                producer: 0,
                consumer: 0,
            };
            assert!(forged.check(&p).is_none());
        }
    }
}

#[test]
fn unrelated_consumer_cannot_authorize_shortening_a_closure() {
    let text = SOURCE.replace(
        "output Cyclic;",
        "relation Other(a:u32); output Cyclic, Other;",
    );
    let p = compile(&format!("{text} Other(x) :- Links(x,x);"), true);
    let real = recognize(&p, 0).unwrap();
    let other = p
        .context
        .strata
        .iter()
        .position(|s| s.members == [3])
        .unwrap();
    assert_ne!(real.consumer, other);
    assert!(
        Certificate {
            producer: 0,
            consumer: other
        }
        .check(&p)
        .is_none()
    );
}

#[test]
fn reject_observable_or_nonclosure_producers_even_with_forged_witnesses() {
    let other_use = SOURCE.replace(
        "output Cyclic;",
        "relation Other(a:u32); output Cyclic, Other;",
    );
    for text in [
        SOURCE.replace("output Cyclic;", "output Cyclic, T;"),
        format!("{other_use} Other(x) :- r#T(x,y);"),
        format!("{other_use} Other(x) :- Links(x,y), !T(x,y);"),
        format!("{other_use} Other(x) :- T(x,x);"),
        format!("{SOURCE} T(y,x) :- Links(x,y);"),
        format!("{SOURCE} Cyclic(x) :- Links(x,y);"),
        format!("observe = (|_, _| ()); {SOURCE}"),
        SOURCE.replace("Links(m,b);", "Links(m,b), where a != b;"),
        SOURCE.replace("T(v,v)", "T(v,w)"),
        SOURCE.replace("T(*a,*b) :- Links", "T(*b,*a) :- Links"),
        SOURCE.replace("Links(m,b)", "Links(b,m)"),
        SOURCE.replace("T(a,m), Links(m,b)", "T(a,m), T(m,b)"),
        SOURCE.replace("T(a,m), Links(m,b)", "T(a,m), Links(m,b), Cyclic(a)"),
    ] {
        for specialize in [false, true] {
            let p = compile(&text, specialize);
            for producer in 0..p.context.strata.len() {
                assert!(recognize(&p, producer).is_none(), "{text}");
                for consumer in 0..p.context.strata.len() {
                    assert!(
                        Certificate { producer, consumer }.check(&p).is_none(),
                        "{text}"
                    );
                }
            }
        }
    }
}
