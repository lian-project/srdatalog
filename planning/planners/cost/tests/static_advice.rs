use cq_cost::{cost::{self, advice::{AdviceList, compile_datalog_advice}}, export::{self, CheckInput}};
use cq_cost_model::{self as model, Decision, record::{self, Target}};
use cq_load::{stats::{ColumnSpec, DistinctMode, RelationSpec}, stats_manifest::{DatasetRequest, RelationInput, REQUEST_SCHEMA}, stats_source::SourceOptions};
use cq_evidence::{self as ev, Claim, DatasetEvidence, Fact, Provenance, Rational, RelationSemantics, ScalarDomain, Source, TargetEvidence, Unit};
use quote::{ToTokens, quote};
#[path = "support/advice.rs"]
mod advice;
use advice::{Fixture, config, evidence, program};

#[path = "support/width.rs"]
mod width;
#[path = "support/native.rs"]
mod native;
#[path = "support/requests.rs"]
mod requests;
#[path = "support/stock.rs"]
mod stock;

#[test]
fn invariant_bridges_strengthen_both_recursive_probes_only_when_requested() {
    use cq_datalog_configuration::passes;
    use cq_datalog_seminaive::DriverPolicy;
    let program = syn::parse_quote! {
        struct Transfer;
        relation Seed(c:i32,k:i32,x:i32,p:i32) = (seed);
        relation Map(x:i32,z:i32) = (map);
        relation Tag(p:i32,t:i32) = (tags);
        relation Left(c:i32,k:i32,x:i32,p:i32);
        relation Right(c:i32,k:i32,z:i32,q:i32);
        output Left;
        Left(*c,*k,*x,*p) :- Seed(c,k,x,p);
        Right(*c,*k,*x,*p) :- Left(c,k,x,p);
        Left(*c,*k,*x,*q) :- Left(c,k,x,p), Right(c,k,z,q), Tag(p,t), Map(x,z);
    };
    let strata = cq_datalog_stratify::compile(&program).unwrap();
    let advice = cost::invariant_bridges::advise(&strata).unwrap();
    let packet = passes::seminaive_packet(DriverPolicy::DeltaFirst, &advice);
    let planned = passes::seminaive(&strata, packet).unwrap();
    let versions: Vec<_> = planned.variants.iter().filter(|v| v.rule == 2).collect();
    // Tag is fixed and connected too, but it cannot refine the other key.
    assert_eq!(versions[0].order, [0, 3, 1, 2]);
    assert_eq!(versions[1].order, [1, 3, 0, 2]);
}

#[test]
fn invariant_bridges_do_not_turn_a_single_variable_lookup_into_a_filter() {
    let program = syn::parse_quote! {
        struct Types;
        relation Seed(x:i32,t:i32) = (seed);
        relation Allowed(t:i32,u:i32) = (allowed);
        relation R(x:i32,t:i32);
        output R;
        R(*x,*t) :- Seed(x,t);
        R(*x,*u) :- R(x,t), R(x,u), Allowed(t,u);
    };
    let strata = cq_datalog_stratify::compile(&program).unwrap();
    assert!(cost::invariant_bridges::advise(&strata).unwrap().is_empty());
}

#[test]
fn formula_cli_replays_without_a_program_attachment_and_fails_closed_on_stale_source() {
    let files = Fixture::new();
    let evidence = evidence(&files);
    let input = program(&evidence);
    std::fs::write(files.0.join("input"), input.to_stored().unwrap()).unwrap();
    std::fs::write(files.0.join("facts"), evidence.canonical_json().unwrap()).unwrap();
    let result = std::process::Command::new(env!("CARGO_BIN_EXE_cq-cost")).current_dir(&files.0)
        .args(["plan", "--plans", "input", "--evidence", "facts", "--out", "report", "--pipeline", "route"])
        .output().unwrap();
    assert!(result.status.success(), "{}", String::from_utf8_lossy(&result.stderr));
    let formula = std::fs::read_to_string(files.0.join("route")).unwrap();
    let config: cq_datalog_configuration::DatalogConfiguration = syn::parse_str(&formula).unwrap();
    let queue = config.resolve_entry(false).unwrap();
    let mut source: cq_lang_datalog_round::seminaive::source::Program = syn::parse_str(&input.source).unwrap();
    source.declared_evidence = None;
    let replay = cq_datalog_configuration::compile_round(&queue, source.to_token_stream()).unwrap();
    assert_eq!(replay.storage.seminaive.variants[0].order, [1, 0]);
    let stale = source.to_token_stream().to_string().replace("Seed", "Different");
    let error = cq_datalog_configuration::compile_round(&queue, stale.parse().unwrap()).err().unwrap();
    assert!(error.to_string().contains("source hash mismatch"));
    assert!(cost::formula::gpu(&input, &evidence, None).is_err());
}
 
#[test]
fn schedule_restrictions_compose_and_checked_search_replays() {
    use cost::formula::{self, ExecutionModel, schedule::{self, Library, Statement}};
    let files = Fixture::new();
    let facts = evidence(&files);
    let input = program(&facts);
    let mut library = Library::standard().unwrap();
    library.define("from_zero", |_, args| {
        syn::parse2::<syn::parse::Nothing>(args)?;
        Ok(Statement::focus(|o| matches!(o, record::Origin::Rule { source_rule: 0, .. })))
    }).unwrap();
    assert!(library.define("rule", |_, _| Ok(Statement::focus(|_| false))).is_err());
    let parse = |s| library.parse(s).unwrap();
    for invalid in [
        "rule(Missing) { require execution_model == push; }",
        "recursive { original(valuation); }",
        "rule(Seed) { delta(Reach@0) { original(valuation); } }",
        "require execution_model == push; rule(Seed) { require execution_model == pull; }",
        "rule(0);", "require execution_model == push { original(valuation); }", "unknown;",
        "rule(Seed) { require recursion == sweep; }", "require grain_size == 8;", "original(rule);",
        "original(valuation,join_order);", "original(execution_model); require execution_model == push;",
    ] {
        assert!(library.compile(&input, invalid).is_err(), "{invalid}");
    }
    let free = formula::plan(&input, &facts, None, Default::default()).unwrap();
    let auto = library.compile(&input, "").unwrap().plan(&input, &facts, None, Default::default()).unwrap();
    assert_eq!(serde_json::to_vec(&free).unwrap(), serde_json::to_vec(&auto).unwrap());
    let saved = formula::native::schedule(&input, &auto).unwrap();
    let replay = |text: &str| library.compile(&input, text)?.plan(&input, &facts, None, Default::default());
    assert_eq!(replay(&saved).unwrap().pipeline, auto.pipeline);
    let use_recorded = replay("rule(Seed) { require join_order == [R, S]; require execution_model == push; }").unwrap();
    assert_eq!(use_recorded.report.holes[0].candidates[use_recorded.report.holes[0].selected].plan.order, [0, 1]);
    assert_eq!(use_recorded.stock().unwrap().serial[&0].execution_model, ExecutionModel::Push);
    assert_eq!(replay("rule(Seed) { require join_order == [S, R]; }").unwrap().pipeline, auto.pipeline);
    for invalid in [
        "require join_order == [];", "require join_order == [R, R];", "require join_order == [R, S@0];",
        "require join_order == [R];", "require join_order == [Unknown, S];", "require join_order == [R,S]; require join_order == [S,R];",
        "original(valuation); require join_order == [S,R];", "require join_order == [S,R]; original(join_order);",
    ] {
        assert!(replay(invalid).is_err(), "unexpectedly accepted {invalid}");
    }

    let projected = replay("original(join_order); original(execution_model);").unwrap();
    assert_eq!(projected.stock().unwrap().serial[&0].execution_model, ExecutionModel::Pull);
    assert_eq!(projected.tuning.constraints.join_orders[&0], [0, 1]);
    let order = parse("rule(Seed) { original(valuation); }");
    let push = parse("from_zero { require execution_model == push; }");
    let combined = schedule::sequence(vec![push, order.clone()]);
    let alternatives = [order, combined];
    let (proof, chosen) = schedule::search(&input, &facts, None, Default::default(), alternatives, |f| {
        Ok(match f.stock().unwrap().serial[&0].execution_model { ExecutionModel::Push => 1, ExecutionModel::Pull => 3 })
    }).unwrap().unwrap();
    let policy = schedule::check(&input, &proof).unwrap();
    let replay = policy.plan(&input, &facts, None, Default::default()).unwrap();
    let manual = library.compile(&input, "seed { original(valuation); require execution_model == push; }").unwrap()
        .plan(&input, &facts, None, Default::default()).unwrap();
    assert_eq!(chosen.pipeline, replay.pipeline);
    assert_eq!(chosen.pipeline, manual.pipeline);
    let recipe: cq_datalog_configuration::DatalogConfiguration = syn::parse_str(&chosen.pipeline).unwrap();
    let round = cq_datalog_configuration::compile_round(&recipe.resolve_entry(false).unwrap(), input.source.parse().unwrap()).unwrap();
    assert_eq!(round.holes[0].interface, cq_lang_datalog_round::HoleInterface::Push);
    assert_eq!(round.storage.seminaive.variants[0].order, [0, 1]);
    let other = export::compile_datalog(&input.source.replace("Seed", "Other"), config()).unwrap();
    assert!(policy.plan(&other, &facts, None, Default::default()).is_err());
}

#[test]
fn schedule_package_linking_is_atomic_and_cannot_rebind_an_export() {
    use cost::formula::schedule::{Library, Statement, packages};
    let files = Fixture::new();
    let facts = evidence(&files);
    let input = program(&facts);
    let mut lib = packages::core().unwrap();
    assert!(lib.parse("require execution_model == push;").is_err());
    lib.install("cpu", packages::serial().unwrap()).unwrap();
    let mut conflict = packages::serial().unwrap();
    conflict.define("before", |_, _| Ok(Statement::focus(|_| true))).unwrap();
    assert!(lib.install("cpu", conflict).is_err());
    assert!(lib.parse("cpu::before { original(join_order); }").is_err());
    assert!(lib.compile(&input, "original(cpu::execution_model); require cpu::execution_model == push;").is_err());
    assert!(lib.install("match", packages::serial().unwrap()).is_err());
    assert!(lib.install("bad::namespace", packages::serial().unwrap()).is_err());
    assert!(lib.parse("require cpu::execution_model == null;").is_err());
    let closed = lib.compile(&input, "seed { require cpu::execution_model == push; }").unwrap();
    let stock = Library::standard().unwrap().compile(&input, "seed { require execution_model == push; }").unwrap();
    let plan = |p: &cost::formula::schedule::Schedule| p.plan(&input, &facts, None, Default::default()).unwrap();
    assert_eq!(plan(&closed).pipeline, plan(&stock).pipeline);
    // An unqualified argument resolves with its operator, never by
    // ambient lookup or the serialized enum's spelling.
    use cost::formula::ExecutionModel;
    lib.constant("push", ExecutionModel::Pull).unwrap();
    let mut alt = Library::default();
    alt.constant("sort", ExecutionModel::Push).unwrap();
    alt.constant("push", 1_u32).unwrap();
    lib.install("lab", alt).unwrap();
    let aliased = lib.compile(&input, "require cpu::execution_model == lab::sort;").unwrap();
    assert_eq!(plan(&aliased).pipeline, plan(&stock).pipeline);
    assert_eq!(plan(&lib.compile(&input, "require cpu::execution_model == push;").unwrap()).pipeline,
        plan(&stock).pipeline);
    for invalid in [
        "require cpu::execution_model == lab::push;", "require cpu::execution_model == sort;",
        "require cpu::execution_model == cpu::execution_model;", "require cpu::execution_model == push, pull;",
        "cpu::push;", "lab::sort;", "original(cpu::push);",
        "mode <- {valid, other}; match mode { valid => {} other => { require cpu::execution_model == lab::push; } }",
    ] {
        assert!(lib.strategy(invalid).is_err(), "{invalid}");
    }
    assert!(lib.constant("push", ExecutionModel::Push).is_err());
    assert!(lib.constant("rule", ExecutionModel::Push).is_err());
    lib.define("other_export", |_, _| Ok(Statement::global::<packages::InputHash>((), "stale".into()))).unwrap();
    assert!(lib.compile(&input, "other_export;").is_err());
    assert!(lib.compile(&input, "seed { other_export; }").is_err());
}

#[test]
fn schedule_graph_moves_each_owner_once_and_emits_a_typed_backend_artifact() {
    use cost::formula::schedule::{TargetContext, Decisions, Library};
    use cq_schedule::contract::{Pass, Observation};
    use record::ExportError;

    // A private representation and a compact count-prefixed variant index.
    // Neither the lowering nor the result is a CQ queue.
    struct Variants(Vec<usize>);
    struct Index(Vec<u8>);
    let mut lib = Library::standard().unwrap();
    lib.analysis("count", |_, args| {
        syn::parse2::<syn::parse::Nothing>(args)?;
        Ok(|_: &TargetContext, _: &mut Decisions| Ok(Observation::<Variants, u8, TargetContext, ExportError>::checked(
            |_, xs| u8::try_from(xs.0.len()).map_err(|_| ExportError("too many variants".into())),
            |_, xs, &count| if count as usize == xs.0.len() { Ok(()) } else { Err(ExportError("lost variant".into())) },
        )))
    }).unwrap();
    lib.pass("encode", |_, args| {
        let limit = syn::parse2::<syn::LitInt>(args)?.base10_parse::<usize>()?;
        Ok(move |_: &TargetContext, _: &mut Decisions| Ok(Pass::<Variants, Vec<u8>, TargetContext, ExportError>::checked(
            move |_, xs| if xs.0.len() <= limit { Ok(xs.0.len()) } else { Err(ExportError("index overflow".into())) },
            |xs, _| xs.0.into_iter().map(|i| u8::try_from(i).map_err(|_| ExportError("out of range".into()))).collect(),
            |_, &n, bytes| if n == bytes.len() { Ok(()) } else { Err(ExportError("lost byte".into())) },
        )))
    }).unwrap();
    lib.binary_pass("pack", |_, args| {
        syn::parse2::<syn::parse::Nothing>(args)?;
        Ok(|_: &TargetContext, _: &mut Decisions| Ok(Pass::<(Vec<u8>,u8), Index, TargetContext, ExportError>::checked(
            |_, (xs, n)| if xs.len() == *n as usize { Ok(*n) } else { Err(ExportError("count mismatch".into())) },
            |(mut xs, n), _| { xs.insert(0, n); Ok(Index(xs)) },
            |_, &n, out| if out.0.len() == n as usize + 1 && out.0[0] == n { Ok(()) } else { Err(ExportError("invalid index".into())) },
        )))
    }).unwrap();
    let files = Fixture::new();
    let facts = evidence(&files);
    let input = program(&facts);
    let pins = lib.parse("seed { original(valuation); }").unwrap();
    let goal = TargetContext { target: input.configuration.target };
    let compile = |s: &str| lib.backend::<Variants, Index>(&input, &pins, goal, s);
    let valid = "fn(x) { n <- count(&x); data <- encode[255](x); result <- pack(data,n); return result; }";
    let backend = compile(valid).unwrap();
    let (report, index) = backend.plan_with(&input, &facts, None, Default::default(), |env| {
        assert_eq!(env.request::<cost::formula::PlanConstraints>().unwrap().valuations[&0], input.holes[0].vo_hash);
        Ok(Variants(env.report.holes.iter().filter_map(|h| match h.origin {
            record::Origin::Rule { variant, .. } => Some(variant), _ => None,
        }).collect()))
    }).unwrap();
    assert_eq!(report.input_hash, input.input_hash);
    assert_eq!(index.0, [1,0]);
    // Unlike the solver-only valuation, CPU delivery cannot be witnessed
    // by an unrelated private index. It must not disappear after lowering.
    let physical = lib.parse("require execution_model == push;").unwrap();
    let wrong = lib.backend::<Variants, Index>(&input, &physical, goal, valid).unwrap();
    let rejected = wrong.plan_with(&input, &facts, None, Default::default(), |_| Ok(Variants(vec![0])));
    assert!(rejected.err().unwrap().0.contains("CodegenPlan"));
    assert!(backend.plan_with(&input, &facts, None, Default::default(), |_| Ok(Variants(vec![256]))).is_err());
    let other = export::compile_datalog(&input.source.replace("Seed", "Other"), config()).unwrap();
    assert!(backend.plan_with(&other, &facts, None, Default::default(), |_| panic!("stale input reached lowering")).is_err());
    let empty = lib.parse("").unwrap();
    let unpinned = lib.backend::<Variants, Index>(&input, &empty, goal, valid).unwrap();
    assert!(unpinned.plan_with(&other, &facts, None, Default::default(), |_| panic!("unbound graph")).is_err());
    assert!(lib.strategy(valid).is_err()); // whole-program goal in a variant scope
    assert!(lib.backend::<Variants, Vec<u8>>(&input, &pins, goal, valid).is_err());
    for (invalid, reason) in [
        (valid.replace("count(&x)", "count(&unknown)"), "undefined"),
        (valid.replace("n <-", "x <-"), "duplicate"),
        (valid.replace("pack(data,n)", "pack(data,data)"), "already moved"),
        (valid.replace("pack(data,n)", "pack(n,data)"), "expects"),
        (valid.replace("result <-", "late <- count(&x); result <-"), "already moved"),
        (valid.replace("n <-", "extra <- count(&x); n <-"), "unconsumed"),
        (valid.replace("return result", "return data"), "already moved"),
        (valid.replace("pack(data,n)", "pack(data,n,x)"), "unexpected graph operand"),
    ] {
        let err = compile(&invalid).err().unwrap();
        assert!(err.0.contains(reason), "{invalid}: {err}");
    }
    assert!(compile(&valid.replace("count(&x)", "count(x)")).is_err());
    assert!(compile(&valid.replace("encode[255](x)", "encode[255](&x)")).is_err());
    assert!(compile(&valid.replace("encode[255](x)", "encode(255)[x]")).is_err());
    let narrow = compile(&valid.replace("[255]", "[0]")).unwrap();
    let err = narrow.plan_with(&input, &facts, None, Default::default(), |_| Ok(Variants(vec![0]))).err().unwrap();
    assert!(err.0.contains("index overflow"));
    assert!(compile(&valid.replace("data <-", "data =")).is_err());
}

#[test]
fn finite_parameters_are_lexical_and_matches_are_total() {
    use cost::formula::schedule::Library;
    let lib = Library::standard().unwrap();
    for invalid in [
        "match x { a => {} }",
        "x <- {}; match x {}",
        "x <- {a,a}; match x { a => {} }",
        "x <- {a,b}; match x { a => {} }",
        "x <- {a}; match x { a => {} b => {} }",
        "x <- {a}; match x { a => {} a => {} }",
        "x <- {a}; x <- {a}; match x { a => {} }",
        "x <- {a};",
        "rule(Seed) { x <- {a}; match x { a => {} } } match x { a => {} }",
        "choose(x) { a {} }",
    ] {
        assert!(lib.strategy(invalid).is_err(), "{invalid}");
    }
    let shared = lib.strategy("x <- {a,b};
        match x { a => { require execution_model == push; } b => {} }
        rule(Seed) { match x { b => { require execution_model == pull; } a => {} } }")
        .unwrap().constrain(Default::default()).unwrap();
    let paths: Vec<_> = shared.candidates().collect();
    assert_eq!(paths.len(), 2);
    for (b, v) in paths.iter().zip(["a", "b"]) {
        assert_eq!(b["x"], v);
        assert_eq!(b.len(), 1);
        shared.replay(b).unwrap();
    }
}

#[test]
fn schedule_symbolic_search_checks_conditional_pins_and_replays_a_custom_ranking() {
    use cost::formula::{ExecutionModel, schedule::{self, Library}};
    use cq_schedule::symbolic::Bindings;
    let files = Fixture::new();
    let facts = evidence(&files);
    let input = program(&facts);
    let library = Library::standard().unwrap();
    let strategy = library.strategy(r#"
        mode <- {auto, manual}; match mode {
            auto => {}
            manual => {
                rule(Seed) {
                    join::order <- {recorded, costed};
                    join::execution_model <- {stream, iter};
                    match join::order { recorded => { original(valuation); } costed => {} }
                    match join::execution_model { stream => { require execution_model == push; } iter => { require execution_model == pull; } }
                }
            }
        }
    "#).unwrap();
    let plans = strategy.then(|p| schedule::check(&input, &p))
        .then(|policy| policy.plan(&input, &facts, None, Default::default()))
        .constrain(Bindings::from([("join::order".into(), "recorded".into())])).unwrap();
    // The proposer can change traversal and pricing but cannot supply a PhysicalPlan.
    let candidates: Vec<_> = plans.candidates().collect();
    assert_eq!(candidates.len(), 2);
    let (receipt, winner) = plans.select(candidates.into_iter().rev(), |f| {
        Ok(match f.stock().unwrap().serial[&0].execution_model { ExecutionModel::Push => 1, ExecutionModel::Pull => 3 })
    }).unwrap();
    assert_eq!(receipt["mode"], "manual");
    assert_eq!(receipt["join::execution_model"], "stream");
    let exact = plans.replay(&receipt).unwrap();
    let direct = library.compile(&input, "rule(Seed) { require execution_model == push; original(valuation); }").unwrap()
        .plan(&input, &facts, None, Default::default()).unwrap();
    assert_eq!(exact.pipeline, direct.pipeline);
    assert_eq!(exact.pipeline, winner.pipeline);
    let conflicting = library.strategy("other <- {bad, ok}; require execution_model == push; match other { bad => { require execution_model == pull; } ok => {} }").unwrap()
        .then(|p| schedule::check(&input, &p)).constrain(Bindings::new()).unwrap();
    assert!(conflicting.select(conflicting.candidates(), |_| Ok(0)).is_err());
}

#[test]
fn unnamed_rules_can_reorder_and_delivery_is_independent_of_an_order_pin() {
    use cost::formula::{self, ExecutionModel, HostRates, Price, PlanConstraints, RuleConstraints};
    let files = Fixture::new();
    let evidence = evidence(&files);
    let source = program(&evidence).source.replace("Seed :", "");
    let input = export::compile_datalog(&source, config()).unwrap();
    use formula::{native::StockConstraints, schedule::{Requests, Schedule}};
    let rates = HostRates {
        pull: Price { startup: 0, per_work: 3 },
        push: Price { startup: 1, per_work: 1 },
    };
    let mut t = PlanConstraints::default();
    let compile = |t: &PlanConstraints| {
        let mut requests = Requests::default();
        *requests.require::<PlanConstraints>() = t.clone();
        requests.require::<StockConstraints>().host_rates = Some(rates);
        Schedule::from_requests(&input, requests).unwrap().plan(&input, &evidence, None, Default::default()).unwrap()
    };
    let free = compile(&t);
    let library = formula::schedule::Library::standard().unwrap();
    let policy = library.compile(&input, "execution_costs(push => price(1,1), pull => price(0,3));").unwrap();
    let priced = policy.plan(&input, &evidence, None, Default::default()).unwrap();
    assert_eq!(priced.pipeline, free.pipeline);
    let edited = formula::native::schedule(&input, &priced).unwrap();
    let restored = library.compile(&input, &edited).unwrap()
        .plan(&input, &evidence, None, Default::default()).unwrap();
    assert_eq!(restored.tuning.details.get::<StockConstraints>().unwrap().host_rates, Some(rates));
    let json = serde_json::to_value(&restored.tuning).unwrap();
    assert_eq!(json["host_rates"], serde_json::to_value(rates).unwrap());
    assert_eq!(json["ratios"], serde_json::json!({}));
    assert_eq!(json.get("sweep"), Some(&serde_json::Value::Null));
    let mut linked = formula::schedule::packages::core().unwrap();
    linked.install("cpu", formula::schedule::packages::serial().unwrap()).unwrap();
    let mut lab = formula::schedule::Library::default();
    lab.constant("iterator", ExecutionModel::Pull).unwrap();
    lab.constant("stream", ExecutionModel::Push).unwrap();
    lab.constant("baseline", Price { startup: 0, per_work: 3 }).unwrap();
    lab.constructor("model", |(mode,): (ExecutionModel,)| Ok(mode)).unwrap();
    lab.constructor("flat", |(n,): (u64,)| Ok(Price { startup: n, per_work: n })).unwrap();
    linked.install("lab", lab).unwrap();
    let custom = linked.compile(&input, "
        cpu::execution_costs(lab::iterator => lab::baseline, lab::model(stream) => lab::flat(1));
        require cpu::execution_model == lab::model(stream);
    ").unwrap().plan(&input, &evidence, None, Default::default()).unwrap();
    assert_eq!(custom.pipeline, priced.pipeline);
    assert_eq!(custom.tuning.details.get::<StockConstraints>().unwrap().host_rates, Some(rates));
    let saved = formula::native::schedule(&input, &custom).unwrap();
    let replayed = library.compile(&input, &saved).unwrap()
        .plan(&input, &evidence, None, Default::default()).unwrap();
    assert_eq!(replayed.pipeline, custom.pipeline);
    assert_eq!(replayed.tuning.details.get::<StockConstraints>().unwrap().host_rates, Some(rates));
    for invalid in [
        "cpu::execution_costs(push => price(1,1), lab::model(stream) => lab::baseline);",
        "cpu::execution_costs(lab::flat(1) => price(0,3), push => lab::baseline);",
        "cpu::execution_costs(pull => lab::model(stream), push => lab::baseline);",
        "require cpu::execution_model == lab::baseline;",
    ] {
        assert!(linked.compile(&input, invalid).is_err(), "{invalid}");
    }
    for invalid in [
        "execution_costs(push => price(1,1), push => price(0,3));",
        "execution_costs(pull => price(1), push => price(1,1));",
        "execution_costs(pull => price(0,3));",
        "execution_costs(pull(0,3), push(1,1));",
        "require execution_model == push();",
        "rule(0) { execution_costs(pull => price(0,3), push => price(1,1)); }",
    ] {
        assert!(library.compile(&input, invalid).is_err(), "{invalid}");
    }
    assert_eq!(free.report.holes[0].decision, Decision::Changed);
    assert_eq!(free.stock().unwrap().serial[&0].execution_model, ExecutionModel::Push);
    let replay = |text: &str| {
        let program: cq_datalog_configuration::DatalogConfiguration = syn::parse_str(text).unwrap();
        cq_datalog_configuration::compile_round(&program.resolve_entry(false).unwrap(), source.parse().unwrap()).unwrap()
    };
    let result = replay(&free.pipeline);
    assert_eq!(result.holes[0].interface, cq_lang_datalog_round::HoleInterface::Push);
    assert_eq!(result.storage.seminaive.variants[0].order, [1, 0]);
    t.valuations.insert(0, input.holes[0].vo_hash.clone());
    let pinned = compile(&t);
    assert_eq!(pinned.stock().unwrap().serial[&0].execution_model, ExecutionModel::Push);
    assert_eq!(replay(&pinned.pipeline).storage.seminaive.variants[0].order, [0, 1]);
    assert!(t.restrict(&input, |_| false, RuleConstraints::default()).is_err());
}

#[test]
fn measured_programs_require_the_same_answers_context_and_input() {
    use cost::formula::feedback::{Campaign, Run, select};
    let files = Fixture::new();
    let facts = evidence(&files);
    let input = program(&facts);
    let planned = cost::formula::plan(&input, &facts, None, Default::default()).unwrap();
    let paths = vec!["pipeline {}".to_owned(), planned.pipeline];
    let hash = record::sha256("identical result");
    let context = record::sha256("one core; elapsed excluding setup");
    let campaign = || Campaign {
        input_hash: input.input_hash.clone(), context_hash: context.clone(), oracle_hash: hash.clone(),
        runs: vec![
            Run { input_hash: input.input_hash.clone(), pipeline_hash: record::sha256(&paths[0]), context_hash: context.clone(), answer_hash: hash.clone(), samples_ns: vec![40, 20] },
            Run { input_hash: input.input_hash.clone(), pipeline_hash: planned.pipeline_hash.clone(), context_hash: context.clone(), answer_hash: hash.clone(), samples_ns: vec![1000, 14, 15] },
        ],
    };
    let best = select(&input, &paths, campaign()).unwrap();
    assert_eq!(best.report.selected, 1);
    assert_eq!(best.report.candidates[0].slowdown, Some(2.0));
    let mut missing = campaign();
    missing.runs.remove(0);
    assert_eq!(select(&input, &paths, missing).unwrap().report.selected, 0);
    let mut stale = campaign();
    stale.runs[1].answer_hash = record::sha256("wrong answer");
    assert!(select(&input, &paths, stale).is_err());
    let mut stale = campaign();
    stale.runs[0].context_hash = record::sha256("more workers");
    assert!(select(&input, &paths, stale).is_err());
    let mut stale = campaign();
    stale.runs[1].input_hash = record::sha256("other compiler target");
    assert!(select(&input, &paths, stale).is_err());
    let mut stale = campaign();
    stale.input_hash = record::sha256("other dataset");
    assert!(select(&input, &paths, stale).is_err());
}

#[test]
fn static_choice_is_checked_before_storage_and_records_its_degree_citations() {
    let files = Fixture::new(); let evidence = evidence(&files); let input = program(&evidence);
    let report = cost::analyze(&input, &evidence, "cpu").unwrap();
    let choice = &report.holes[0];
    assert_eq!(choice.decision, Decision::Changed);
    assert_eq!(choice.candidates[choice.selected].plan.order, [1,0]);
    assert!(choice.citations.iter().any(|id| id.ends_with(":rows")));
    assert_eq!(report.input_hash, input.input_hash);
    assert!(report.whole_run.is_some());
    let parsed: AdviceList = syn::parse_str(&report.advice).unwrap();
    assert_eq!(parsed.0.len(), 1); assert_eq!(parsed.0[0].rule, syn::parse_quote!(Seed));
    assert_eq!(syn::parse2::<AdviceList>(parsed.to_token_stream()).unwrap().0, parsed.0);
    let advised = compile_datalog_advice(&input, &parsed.0).unwrap();
    let source = &advised.storage.seminaive.strata.source;
    assert!(advised.context.layouts.iter().any(|layout| source.declarations[layout.relation].name == "R"
        && layout.columns[..layout.key] == [1]), "provider demand must follow the advised root, before Storage");
    // The exact source join has twenty distinct (x,7) answers in either order;
    // the compiler contract checked the emitted plan rather than a private VO.
    let expected: std::collections::BTreeSet<_> = (0..20).map(|x| (x,7)).collect();
    let r: Vec<_> = (0..20).map(|x| (x,0)).collect(); let s = [(0,7)];
    let original = r.iter().flat_map(|&(x,y)| s.iter().filter(move |&&(v,_)| y == v).map(move |&(_,z)| (x,z))).collect::<std::collections::BTreeSet<_>>();
    let reordered = s.iter().flat_map(|&(y,z)| r.iter().filter(move |&&(_,v)| y == v).map(move |&(x,_)| (x,z))).collect::<std::collections::BTreeSet<_>>();
    assert_eq!(original, expected); assert_eq!(reordered, expected);
}

/// RK-Margin: a valuation of less estimated work replaces the compiler's
/// schedule only at the declared margin. A smaller gain is recorded beside
/// the incumbent and not advised.
#[test]
fn a_gain_below_the_declared_margin_is_recorded_and_not_advised() {
    let files = Fixture::new();
    std::fs::write(files.0.join("R.csv"), (0..101).map(|x| format!("{x},0\n")).collect::<String>()).unwrap();
    std::fs::write(files.0.join("S.csv"), (0..100).map(|z| format!("0,{z}\n")).collect::<String>()).unwrap();
    let evidence = evidence(&files);
    let input = program(&evidence);
    let report = cost::analyze(&input, &evidence, "cpu").unwrap();
    let hole = &report.holes[0];
    let (written, found) = (hole.candidates[0].estimate.unwrap() as f64, hole.candidates[1].estimate.unwrap() as f64);
    assert!(found < written && written < model::MARGIN * found, "{found} against {written}");
    assert_eq!((hole.decision, hole.selected, &hole.candidates[1].plan.order[..]), (Decision::Retained, 0, &[1, 0][..]));
    assert!(hole.reason.contains("below the declared margin"), "{}", hole.reason);
    assert!(syn::parse_str::<AdviceList>(&report.advice).unwrap().0.is_empty());
}

#[test]
fn incomplete_facts_take_the_structural_order_and_emit_no_fake_default_advice() {
    let files = Fixture::new(); let mut evidence = evidence(&files);
    let r = evidence.relations.get_mut("R").unwrap(); r.rows = None;
    for c in r.columns.values_mut() { c.distinct = None; c.max_degree = None; c.min = None; c.max = None; }
    let input = program(&evidence);
    let report = cost::analyze(&input, &evidence, "cpu").unwrap();
    // VP-Structural: the recorded order is the structural one here.
    assert_eq!((report.holes[0].decision, report.holes[0].basis), (Decision::Retained, model::Basis::Structural));
    assert!(report.holes[0].candidates[report.holes[0].selected].plan.current);
    assert!(syn::parse_str::<AdviceList>(&report.advice).unwrap().0.is_empty());
    assert!(report.whole_run.is_none());
}

#[test]
fn required_cost_profiles_and_record_identity_are_not_guessed() {
    let files = Fixture::new(); let mut evidence = evidence(&files);
    evidence.targets.clear(); let input = program(&evidence);
    assert!(cost::analyze(&input, &evidence, "cpu").is_err());
    let mut evidence = self::evidence(&files); evidence.targets.get_mut("cpu").unwrap().configuration_hash = record::sha256("wrong configuration");
    let input = program(&evidence); assert!(cost::analyze(&input, &evidence, "cpu").is_err());
    let evidence = self::evidence(&files); let mut input = program(&evidence); input.identity.program_hash = record::sha256("wrong program");
    assert!(cost::analyze(&input, &evidence, "cpu").is_err());
}

#[test]
fn provenance_comments_cannot_inject_an_unchecked_plan_statement() {
    let files = Fixture::new(); let mut evidence = evidence(&files);
    let target = evidence.targets.get_mut("cpu").unwrap();
    target.build_per_row_h.id = "cpu.h\nplan(Evil, order(R@0));".into();
    target.build_per_row_h.provenance.method = "policy\r\nplan(Evil, order(R@0));".into();
    let report = cost::analyze(&program(&evidence), &evidence, "cpu").unwrap();
    let parsed: AdviceList = syn::parse_str(&report.advice).unwrap();
    assert_eq!(parsed.0.len(), 1); assert_eq!(parsed.0[0].rule, syn::parse_quote!(Seed));
}

#[test]
fn command_emits_a_single_static_plan_and_complete_report() {
    let files = Fixture::new(); let evidence = evidence(&files); let input = program(&evidence);
    let plans = files.0.join("plans.json"); let facts = files.0.join("evidence.json");
    let output = files.0.join("costs.json"); let advice = files.0.join("orders.dl");
    std::fs::write(&plans, input.canonical_json().unwrap()).unwrap();
    std::fs::write(&facts, evidence.canonical_json().unwrap()).unwrap();
    let result = std::process::Command::new(env!("CARGO_BIN_EXE_cq-cost"))
        .arg("advise").arg("--plans").arg(&plans).arg("--evidence").arg(&facts)
        .args(["--target","cpu","--out"]).arg(&output).arg("--advice").arg(&advice).output().unwrap();
    assert!(result.status.success(), "{}", String::from_utf8_lossy(&result.stderr));
    let report: model::AdviceReport = serde_json::from_slice(&std::fs::read(output).unwrap()).unwrap();
    assert_eq!(report.schema, model::REPORT_SCHEMA); assert_eq!(report.identity, input.identity);
    let text = std::fs::read_to_string(advice).unwrap(); assert_eq!(text.trim_end(), report.advice.trim_end());
    assert_eq!(syn::parse_str::<AdviceList>(&text).unwrap().0.len(), 1);
}

#[test]
fn filtered_negative_key_scans_keep_their_canonical_provider_demand() {
    let files = Fixture::new(); let evidence = evidence(&files); let input = program(&evidence);
    let mut source: cq_lang_datalog_round::seminaive::source::Program = syn::parse_str(&input.source).unwrap();
    source.rules[0] = syn::parse_quote!(Out(*x,*y) :- R(x,y), !S(0,_););
    let input = export::compile_datalog(&source.to_token_stream().to_string(), config()).unwrap();
    let report = cost::analyze(&input, &evidence, "cpu").unwrap();
    let key = report.holes.iter().find(|hole| matches!(hole.origin, record::Origin::NegativeKey { .. })).unwrap();
    let selected = &key.candidates[key.selected];
    assert!(selected.plan.demands.iter().any(|d| d.logical_relation == "S" && d.key == [0,1]));
    assert!(!selected.plan.demands.iter().any(|d| d.logical_relation == "S" && d.key == [0]));
    assert!(selected.cost.whole_run.is_some(), "recorded component key construction executes once");
    assert!(selected.cost.citations.contains("compiler:DL-Round:key_scope=component"));
    assert!(selected.cost.citations.contains("compiler:DL-Round:key-build-once"));
    assert!(!selected.cost.preprocessing.is_empty(), "the recorded single-read restriction has a sourced input-work bound");
}

#[test]
fn advice_and_formula_replay_the_recorded_filter_placement() {
    use cq_datalog_configuration::{DatalogConfiguration, compile_round};
    let files = Fixture::new();
    let facts = evidence(&files);
    let mut source: cq_lang_datalog_round::seminaive::source::Program =
        syn::parse_str(&program(&facts).source).unwrap();
    source.rules[0] = syn::parse_quote!(Out(*x,*z) :- R(x,0_i64), S(x,z), where x > 1_i64;);
    let source = source.to_token_stream();
    // Stock projects R. Instead leave it inline, with or without a predicate
    // view on S. Both the compiled advice and printed macro must agree.
    for packet in [quote!(only();), quote!(only(Seed, S@1, where@2);)] {
        let datalog: DatalogConfiguration = syn::parse_quote!(pipeline {
            specialize = ::cq_datalog::passes::specialize(#packet);
        });
        let input = export::compile_datalog_with(&source.to_string(), config(), datalog).unwrap();
        let record::CheckedIr::Datalog { round, .. } = &input.checked_ir else { panic!() };
        let original: cq_lang_datalog_round::Program = syn::parse_str(round).unwrap();
        cost::formula::native::Compiler::standard(Target::Cpu).unwrap().check_incumbent(&input).unwrap();
        assert_eq!(compile_datalog_advice(&input, &[]).unwrap(), original);
        let plan = cost::formula::plan(&input, &facts, None, Default::default()).unwrap();
        let recipe: DatalogConfiguration = syn::parse_str(&plan.pipeline).unwrap();
        let replay = compile_round(&recipe.resolve_entry(false).unwrap(), source.clone()).unwrap();
        assert_eq!(replay.storage.seminaive.strata, original.storage.seminaive.strata);
        assert_eq!(replay.holes.len(), original.holes.len());
    }
}

#[test]
fn split_delta_reads_keep_one_source_owner_and_replay_both_phases() {
    use cost::formula::{self, schedule::Library};
    use cq_datalog_configuration::{DatalogConfiguration, compile_round};
    let files = Fixture::new();
    let facts = evidence(&files);
    let json = facts.canonical_json().unwrap();
    let source = quote! {
        struct Paths;
        relation R(c0:i64,c1:i64) = (r);
        relation S(c0:i64,c1:i64) = (s);
        relation Out(c0:i64,c1:i64);
        declared_evidence #json {
            R = "R" full [c0="c0",c1="c1"];
            S = "S" full [c0="c0",c1="c1"];
        }
        output Out;
        Seed: Out(*h,*x) :- R(h,x);
        Extend: Out(h,y) :- Out(h,x), S(x,y);
        Step: Out(*h,*y) :- S(x,y), Out(h,x), R(h,t);
    };
    let config_dl: DatalogConfiguration = syn::parse_quote!(pipeline {
        seminaive = ::cq_datalog::passes::seminaive(driver(delta_first); factorize_deltas(rejoin_payload, 1, 2););
    });
    let input = export::compile_datalog_with(&source.to_string(), config(), config_dl).unwrap();
    let input = export::parse_json(&input.canonical_json().unwrap()).unwrap();
    let hole = input.holes.iter().find(|h| matches!(h.origin, record::Origin::Rule { variant: 2, .. })).unwrap();
    let positions: Vec<_> = hole.occurrences.iter().map(|o| o.source_path[0]).collect();
    assert_eq!(positions, [1, 0, 1, 2]);
    let delta: Vec<_> = hole.occurrences.iter().filter(|o| o.version == record::Version::Delta).collect();
    assert_eq!(delta.len(), 2);
    assert!(delta.iter().all(|o| o.logical_relation == "Out" && o.source_path == [1]));
    assert_ne!(delta[0].normalized_path, delta[1].normalized_path);
    assert_ne!(delta[0].vo_steps, delta[1].vo_steps);
    let record::CheckedIr::Datalog { round, .. } = &input.checked_ir else { panic!() };
    let original: cq_lang_datalog_round::Program = syn::parse_str(round).unwrap();
    assert_eq!(compile_datalog_advice(&input, &[]).unwrap(), original);
    formula::native::Compiler::standard(Target::Cpu).unwrap().check_incumbent(&input).unwrap();
    let library = Library::standard().unwrap();
    let plan = |text| library.compile(&input, text)?.plan(&input, &facts, None, Default::default());
    let selected = plan("original(join_order);").unwrap();
    let choice = &selected.report.holes[hole.id];
    let candidate = &choice.candidates[choice.selected].plan;
    assert!(candidate.current);
    assert_eq!(candidate.order, [1, 0, 2]);
    assert_eq!(selected.tuning.constraints.join_orders[&2], candidate.order);
    let saved = formula::native::schedule(&input, &selected).unwrap();
    assert_eq!(plan(&saved).unwrap().pipeline, selected.pipeline);
    let recipe: DatalogConfiguration = syn::parse_str(&selected.pipeline).unwrap();
    let replay = compile_round(&recipe.resolve_entry(false).unwrap(), source).unwrap();
    assert_eq!(replay.storage.seminaive.variants, original.storage.seminaive.variants);
    assert!(plan("rule(Step) { require join_order == [S, Out, R]; }").is_err());
    assert!(plan("rule(Step) { require join_order == [Out, S, Out, R]; }").is_err());
    let refused = cost::advice::adopt(&input, &[(hole.id, candidate.clone())].into()).unwrap();
    assert_eq!(refused.rejected[0].0, hole.id);
    assert_eq!(compile_datalog_advice(&input, &refused.plans).unwrap(), original);

    // A consumed VO may add a lookup between key scan and restoration.
    // Same first reads, but the split itself requires exact replay even
    // when the user has supplied no valuation pin.
    let plans = original.holes.iter().enumerate().map(|(i, h)| {
        let pipeline = h.invocation_pipeline().unwrap();
        let mut opts: cq_planning::PlanOptions =
            syn::parse2(pipeline.passes[h.plan.unwrap()].arguments.clone()).unwrap();
        if i == hole.id {
            let order = opts.order.as_mut().unwrap();
            let mut lookup = order[1].clone();
            lookup.columns = Some(vec![syn::parse_quote!(x)]);
            order.insert(1, lookup);
            opts.no_reduce = true;
        }
        cq_planning::prefix_valuation(&h.cq, &opts).unwrap()
    }).collect::<Vec<_>>();
    let imported = export::export_datalog(&input.source, &original, &plans, config()).unwrap();
    let error = formula::plan(&imported, &facts, None, Default::default()).err().unwrap();
    assert!(error.0.contains("recorded valuation"), "{error}");

    if let Some(path) = std::env::var_os("CQ_ROCQ_SPLIT") {
        let variant = &original.storage.seminaive.variants[2];
        let list = |xs: &[usize]| format!("{xs:?}").replace(',', ";");
        std::fs::write(path, format!(
            "From Stdlib Require Import List. Import ListNotations.\n\
             From Calculus Require Import OccurrenceTransport.\n\
             Example origins : map (owner {} {}) {} = {}.\n\
             Proof. vm_compute. reflexivity. Qed.\n\
             Example selection : accepts [] {} {} = true.\n\
             Proof. vm_compute. reflexivity. Qed.\n",
            variant.rejoin_payload_occurrence().unwrap(), variant.delta.unwrap(),
            list(&variant.order), list(&positions), list(&selected.tuning.constraints.join_orders[&2]), list(&positions),
        )).unwrap();
    }
}

#[test]
fn a_valid_consumed_lookup_is_not_a_replay_of_the_default_valuation() {
    use cost::formula::{self, schedule::Library};
    let files = Fixture::new();
    let facts = evidence(&files);
    let stock = program(&facts);
    let record::CheckedIr::Datalog { round, .. } = &stock.checked_ir else { panic!() };
    let original: cq_lang_datalog_round::Program = syn::parse_str(round).unwrap();
    let hole = &original.holes[0];
    let pipeline = hole.invocation_pipeline().unwrap();
    let mut opts: cq_planning::PlanOptions =
        syn::parse2(pipeline.passes[hole.plan.unwrap()].arguments.clone()).unwrap();
    let r: syn::Ident = syn::parse_str(&stock.holes[0].occurrences[0].input_relation).unwrap();
    let s: syn::Ident = syn::parse_str(&stock.holes[0].occurrences[1].input_relation).unwrap();
    opts.order = Some(vec![syn::parse_quote!(#r@0), syn::parse_quote!(#s@1(y)), syn::parse_quote!(#s@1)]);
    opts.no_reduce = true;
    let lookup = cq_planning::prefix_valuation(&hole.cq, &opts).unwrap();
    let input = export::export_datalog(&stock.source, &original, &[lookup], config()).unwrap();
    input.check().unwrap();
    assert_eq!(input.holes[0].occurrences[1].vo_steps.len(), 2);
    let compiler = formula::native::Compiler::standard(Target::Cpu).unwrap();
    compiler.check_incumbent(&stock).unwrap();
    let failure = compiler.check_incumbent(&input).unwrap_err();
    assert!(failure.0.contains("recorded valuation"), "{failure}");
    let library = Library::standard().unwrap();
    let plan = |text| library.compile(&input, text)?.plan(&input, &facts, None, Default::default());
    let kept = plan("original(join_order);").unwrap();
    assert_eq!(kept.tuning.constraints.join_orders[&0], [0, 1]);
    let reference = library.compile(&stock, "original(valuation);").unwrap()
        .plan(&stock, &facts, None, Default::default()).unwrap();
    let selected = &kept.report.holes[0];
    let baseline = &reference.report.holes[0];
    let priced = &selected.candidates[selected.selected];
    let full = &baseline.candidates[baseline.selected];
    assert!(!priced.plan.current);
    assert_eq!(priced.plan.steps, full.plan.steps);
    assert_eq!(priced.estimate, full.estimate);
    assert_eq!(kept.pipeline, reference.pipeline);
    assert_eq!(kept.report.input_hash, input.input_hash);
    let failure = plan("original(valuation);").err().unwrap();
    assert!(failure.0.contains("recorded valuation"), "{failure}");

    // The same export protocol permits a different first read. The
    // unchanged Round still emits R first unless we supply a directive.
    opts.order = Some(vec![syn::parse_quote!(#s@1), syn::parse_quote!(#r@0)]);
    let reverse = cq_planning::prefix_valuation(&hole.cq, &opts).unwrap();
    let input = export::export_datalog(&stock.source, &original, &[reverse], config()).unwrap();
    let plan = |text: &str| library.compile(&input, text)?.plan(&input, &facts, None, Default::default());
    let pinned = plan("original(join_order);").unwrap();
    let selected = &pinned.report.holes[0];
    assert_eq!(selected.decision, Decision::Changed);
    assert_eq!(selected.candidates[selected.selected].plan.order, [1, 0]);
    let recipe: cq_datalog_configuration::DatalogConfiguration = syn::parse_str(&pinned.pipeline).unwrap();
    let actual = cq_datalog_configuration::compile_round(&recipe.resolve_entry(false).unwrap(), stock.source.parse().unwrap()).unwrap();
    assert_eq!(actual.storage.seminaive.variants[0].order, [1, 0]);
    assert_eq!(plan(&formula::native::schedule(&input, &pinned).unwrap()).unwrap().pipeline, pinned.pipeline);
    assert!(plan("original(valuation);").is_err());
    assert!(compiler.check_incumbent(&input).is_err());
}

#[test]
fn retained_orders_replay_across_guards_without_moving_prefix_only_checks() {
    use cost::formula::{self, schedule::Library};
    use cq_datalog_configuration::{DatalogConfiguration, compile_round};
    let files = Fixture::new();
    let facts = evidence(&files);
    let mut source: cq_lang_datalog_round::seminaive::source::Program =
        syn::parse_str(&program(&facts).source).unwrap();
    source.rules[0] = syn::parse_quote!(Out(*x,*z) :- R(x,y), R(y,t), if *x > 0, S(y,z););
    let source = source.to_token_stream();
    for (order, expected) in [
        (quote!(S@3, R@0, R@1), [3, 0, 2, 1]),
        (quote!(R@0, R@1), [0, 1, 2, 3]),
    ] {
        let config_dl = syn::parse_quote!(pipeline {
            seminaive = ::cq_datalog::passes::seminaive(plan(Seed, order(#order)););
        });
        let input = export::compile_datalog_with(&source.to_string(), config(), config_dl).unwrap();
        formula::native::Compiler::standard(Target::Cpu).unwrap().check_incumbent(&input).unwrap();
        let selected = Library::standard().unwrap().compile(&input, "original(valuation);").unwrap()
            .plan(&input, &facts, None, Default::default()).unwrap();
        let recipe: DatalogConfiguration = syn::parse_str(&selected.pipeline).unwrap();
        let replay = compile_round(&recipe.resolve_entry(false).unwrap(), source.clone()).unwrap();
        assert_eq!(replay.storage.seminaive.variants[0].order, expected);
        let library = Library::standard().unwrap();
        let run = |text| library.compile(&input, text)?.plan(&input, &facts, None, Default::default());
        let kept = run("original(join_order);").unwrap();
        let written = formula::native::schedule(&input, &kept).unwrap();
        assert_eq!(run(&written).unwrap().pipeline, kept.pipeline);
        let order: Vec<_> = expected.into_iter().filter(|&p| p != 2).collect();
        assert_eq!(kept.tuning.constraints.join_orders[&0], order);
        let forced = run("require join_order == [S, R@0, R@1];").unwrap();
        let recipe: DatalogConfiguration = syn::parse_str(&forced.pipeline).unwrap();
        let replay = compile_round(&recipe.resolve_entry(false).unwrap(), source.clone()).unwrap();
        assert_eq!(replay.storage.seminaive.variants[0].order, [3, 0, 2, 1]);
    }
}

#[test]
fn incumbent_rejects_a_graph_only_hole_route() {
    let files = Fixture::new();
    let source = program(&evidence(&files)).source;
    let mut datalog = cq_datalog_configuration::DatalogConfiguration::defaults();
    let mut queue = cq_datalog_fork::cq_defaults();
    queue.sequence = None;
    queue.grade = None;
    queue.print_input = Some(cq_pipeline::PrintInput::Structures);
    queue.print = Some(syn::parse_quote!(::cq_datalog::passes::print_push));
    datalog.cq = Some(queue);
    let input = export::compile_datalog_with(&source, config(), datalog).unwrap();
    let rejection = cost::formula::native::Compiler::standard(Target::Cpu).unwrap().check_incumbent(&input).unwrap_err();
    assert!(rejection.0.contains("incumbent") && rejection.0.contains("direct graph emission"), "{rejection}");
}

/// DL-ViewHole: Specialize makes the constant atom `R(x, 0_i64)` a filtered
/// view of the input R, loaded once by a fixed scan of R's canonical layout.
/// Its plan demands that layout, never an index on the column the view's
/// slot fixes, and is never advised to change.
#[test]
fn view_loads_keep_their_fixed_canonical_scan() {
    let files = Fixture::new(); let evidence = evidence(&files);
    let json = evidence.canonical_json().unwrap();
    let source = quote! {
        struct Viewed;
        relation R(c0:i64,c1:i64) = (r);
        relation S(c0:i64,c1:i64) = (s);
        relation Out(c0:i64,c1:i64);
        declared_evidence #json {
            R = "R" full [c0="c0",c1="c1"];
            S = "S" full [c0="c0",c1="c1"];
        }
        output Out;
        Seed: Out(*x,*z) :- R(x, 0_i64), S(x,z);
    }.to_string();
    let input = export::compile_datalog(&source, config()).unwrap();
    let report = cost::analyze(&input, &evidence, "cpu").unwrap();
    let load = report.holes.iter().find(|hole| matches!(hole.origin, record::Origin::View { .. })).unwrap();
    let record::Origin::View { scan: record::ViewScan::Load { layout }, .. } = load.origin else { panic!("an input's view is only loaded") };
    assert_ne!(load.decision, Decision::Changed);
    let canonical = input.layouts.iter().find(|recorded| recorded.version == record::Version::Full && recorded.index == layout).unwrap();
    assert_eq!(canonical.logical_relation, "R");
    let mut key = canonical.columns[..canonical.key].to_vec(); key.sort_unstable();
    let demands: Vec<_> = load.candidates[load.selected].plan.demands.iter().map(|demand| (demand.logical_relation.as_str(), demand.key.clone())).collect();
    assert_eq!(demands, [("R", key)]);
}

#[test]
fn changed_variants_pin_and_check_the_recorded_admit_owner() {
    let files = Fixture::new(); let evidence = evidence(&files); let input = program(&evidence);
    let report = cost::analyze(&input, &evidence, "cpu").unwrap();
    let constraint = report.holes[0].admission.as_ref().unwrap();
    assert!(constraint.held_fixed);
    assert_eq!(constraint.owner, model::AdmissionOwner::Admit);
    assert_eq!(constraint.hint, model::AdmissionHint::Admit {});
    cost::advice::check_admission_constraints(&input, &report).unwrap();
    let plans: AdviceList = syn::parse_str(&report.advice).unwrap();
    assert_eq!(plans.0[0].difference, Some(cq_datalog_seminaive::Difference::AtMerge));
    cost::advice::check_datalog_advice(&input, &report, &plans.0).unwrap();
    for mutation in 0..7 {
        let mut changed = report.clone();
        match mutation {
            0 => changed.holes[0].admission = None,
            1 => changed.holes[0].admission.as_mut().unwrap().owner = model::AdmissionOwner::InPlan,
            2 => changed.holes[0].admission.as_mut().unwrap().hint = model::AdmissionHint::At { level: 1 },
            3 => changed.holes[0].admission.as_mut().unwrap().held_fixed = false,
            4 => changed.holes[0].admission.as_mut().unwrap().source_variant = 99,
            5 => changed.holes[0].selected = usize::MAX,
            6 => changed.holes[0].decision = Decision::Retained,
            _ => unreachable!(),
        }
        assert!(cost::advice::check_admission_constraints(&input, &changed).is_err(), "accepted mutation {mutation}");
    }
    let mut removed = plans.0.clone(); removed[0].difference = None;
    assert!(cost::advice::check_datalog_advice(&input, &report, &removed).is_err());
}

#[test]
fn automatic_inplan_owner_is_held_fixed_when_the_new_order_would_choose_admit() {
    // Twenty of R's two hundred rows meet S: reading S first is well past the margin.
    let files = Fixture::new();
    std::fs::write(files.0.join("R.csv"), (0..200).map(|x| format!("{x},{}\n", x % 10)).collect::<String>()).unwrap();
    let evidence = evidence(&files); let input = program(&evidence);
    let mut source: cq_lang_datalog_round::seminaive::source::Program = syn::parse_str(&input.source).unwrap();
    source.declarations[2].columns.pop();
    source.rules[0] = syn::parse_quote!(Out(*x) :- R(x,y), S(y,z););
    let input = export::compile_datalog(&source.to_token_stream().to_string(), config()).unwrap();
    let report = cost::analyze(&input, &evidence, "cpu").unwrap();
    assert_eq!(report.holes[0].decision, Decision::Changed);
    let constraint = report.holes[0].admission.as_ref().unwrap();
    assert_eq!(constraint.owner, model::AdmissionOwner::InPlan);
    assert_eq!(constraint.hint, model::AdmissionHint::At { level: 2 });
    assert!(constraint.alternative_owner.contains("not compared"));
    let plans: AdviceList = syn::parse_str(&report.advice).unwrap();
    let checked = cost::advice::check_datalog_advice(&input, &report, &plans.0).unwrap();
    let owner = |program: &cq_lang_datalog_round::Program| program.context.strata.iter()
        .flat_map(|s| s.seeds.iter().chain(&s.steps)).next().unwrap().known;
    assert_eq!(owner(&checked), cq_lang_datalog_round::Admission::InPlan);
    let mut unpinned = plans.0.clone(); unpinned[0].difference = None;
    assert_eq!(owner(&compile_datalog_advice(&input, &unpinned).unwrap()), cq_lang_datalog_round::Admission::Admit);
    assert!(cost::advice::check_datalog_advice(&input, &report, &unpinned).is_err());
}

#[test]
fn joined_restricted_views_are_charged_a_scan_and_a_build_per_invocation() {
    let files = Fixture::new();
    let evidence = evidence(&files);
    let original = program(&evidence);
    let mut source: cq_lang_datalog_round::seminaive::source::Program = syn::parse_str(&original.source).unwrap();
    source.rules[0] = syn::parse_quote!(Out(*x,*z) :- R(x,y), S(y,z), where y >= 0;);
    let input = export::compile_datalog(&source.to_token_stream().to_string(), config()).unwrap();
    let report = cost::analyze(&input, &evidence, "cpu").unwrap();
    assert_ne!(report.holes[0].decision, Decision::Unknown);
    let constant = |cost: &model::DeltaCost| cost.constant.numerator.parse::<u64>().unwrap() / cost.constant.denominator.parse::<u64>().unwrap();
    for candidate in &report.holes[0].candidates {
        assert!(candidate.cost.whole_run.is_some() && candidate.cost.unknown.is_empty(), "{:?}", candidate.cost.unknown);
        assert!(!candidate.cost.preprocessing.is_empty());
        // h = 1: a scan and a build of every source row of the view.
        for step in &candidate.cost.preprocessing {
            assert_eq!(constant(step.bound.work.as_ref().unwrap()), 2 * constant(step.bound.output.as_ref().unwrap()));
        }
    }
}

/// Exact evidence over the given CSV relations (name, columns, rows).
fn profiled(files: &Fixture, relations: &[(&str, usize, String)]) -> DatasetEvidence {
    for (name, _, rows) in relations { std::fs::write(files.0.join(format!("{name}.csv")), rows).unwrap(); }
    let request = DatasetRequest {
        schema: REQUEST_SCHEMA.into(), name: "valuation-fixture".into(), date: "2026-11-11".into(), formulation: "cost-test".into(),
        hash_mode: ev::HASH_MODE.into(), distinct: DistinctMode::Exact, metadata: Vec::new(),
        relations: relations.iter().map(|(name, arity, _)| RelationInput {
            relation: RelationSpec { name: (*name).into(), semantics: RelationSemantics::Set,
                columns: (0..*arity).map(|c| ColumnSpec { name: format!("c{c}"), domain: ScalarDomain::SignedInteger }).collect(), key_sets: Vec::new() },
            path: format!("{name}.csv"), options: SourceOptions::default(), missing_as_empty: false,
        }).collect(),
    };
    let mut evidence = request.collect(&files.0).unwrap();
    let unit = |id: &str| Fact {
        id: id.into(), source: Source::Declared, claim: Claim::Equal,
        value: Some(Rational { numerator: "1".into(), denominator: "1".into() }), lower: None, upper: None,
        dataset_hash: evidence.dataset.hash.clone(), unit: Unit::DeclaredRowWork,
        provenance: Provenance { producer: "test reference policy".into(), method: "explicit h=m=1 normalized row-work policy, not hardware calibration".into(), locator: "static_advice.rs".into(), run: None, artifact_hash: None },
    };
    evidence.targets.insert("cpu".into(), TargetEvidence {
        unit: Unit::DeclaredRowWork, configuration_hash: record::sha256(serde_json::to_vec(&config()).unwrap()),
        build_per_row_h: unit("cpu.h"), merge_per_row_m: unit("cpu.m"), index_per_group_g: None, scan_per_row_s: None, partition: None,
    });
    evidence.check().unwrap();
    evidence
}
fn pairs(left: std::ops::Range<i64>, right: std::ops::Range<i64>) -> String {
    left.flat_map(|a| right.clone().map(move |b| format!("{a},{b}\n"))).collect()
}
/// The advised reads of the only rule, as `Relation` or `Relation(columns)`.
fn advised_reads(report: &model::AdviceReport) -> Vec<String> {
    let parsed: AdviceList = syn::parse_str(&report.advice).unwrap();
    assert_eq!(parsed.0.len(), 1);
    parsed.0[0].order.iter().map(|atom| match &atom.columns {
        Some(columns) => format!("{}({})", atom.relation, columns.iter().map(ToString::to_string).collect::<Vec<_>>().join(",")),
        None => atom.relation.to_string(),
    }).collect()
}

#[test]
fn a_selective_lookup_is_advised_before_the_expansion_it_guards() {
    // One of R's ten keys is in S, and S fans out by four hundred: the
    // lookup prunes R before T is joined, and S expands last.
    let files = Fixture::new();
    let evidence = profiled(&files, &[("R", 2, pairs(0..10, 0..5)), ("S", 2, pairs(0..1, 0..400)), ("T", 2, pairs(0..50, 0..1))]);
    let json = evidence.canonical_json().unwrap();
    let source = quote! {
        struct Late;
        relation R(c0:i64,c1:i64) = (r);
        relation S(c0:i64,c1:i64) = (s);
        relation T(c0:i64,c1:i64) = (t);
        relation Out(c0:i64,c1:i64,c2:i64);
        declared_evidence #json {
            R = "R" full [c0="c0",c1="c1"];
            S = "S" full [c0="c0",c1="c1"];
            T = "T" full [c0="c0",c1="c1"];
        }
        output Out;
        Seed: Out(*x,*z,*u) :- R(x,y), S(x,z), T(y,u);
    }.to_string();
    let input = export::compile_datalog(&source, config()).unwrap();
    let report = cost::analyze(&input, &evidence, "cpu").unwrap();
    let choice = &report.holes[0];
    assert_eq!(choice.decision, Decision::Changed, "{}", choice.reason);
    let selected = &choice.candidates[choice.selected];
    assert!(!selected.plan.is_atom_order());
    assert_eq!(advised_reads(&report), ["R", "S(x)", "T", "S"]);
    // The lookup's bound is the exact count of surviving R rows.
    let lookup = selected.cost.steps.iter().find(|step| step.inequality.starts_with("lookup")).unwrap();
    assert_eq!(lookup.output.as_ref().unwrap().constant, Rational { numerator: "5".into(), denominator: "1".into() });
    // Production accepted the sub-atom advice, and the lookup and the
    // expansion of S share the one index Storage provisions.
    let parsed: AdviceList = syn::parse_str(&report.advice).unwrap();
    let advised = cost::advice::check_datalog_advice(&input, &report, &parsed.0).unwrap();
    let declarations = &advised.storage.seminaive.strata.source.declarations;
    assert_eq!(advised.context.layouts.iter().filter(|layout| declarations[layout.relation].name == "S").count(), 1);
    assert_eq!(report.space, model::Space::default());
}

/// R(k, v) has two keys with five hundred values each; only k joins S, and
/// S has twenty keys of a hundred rows, every second value its own. Reading
/// k first drives the join from two keys through the one index on S both of
/// its occurrences need anyway, and expands R's values once, last.
fn skewed(files: &Fixture) -> DatasetEvidence {
    profiled(files, &[("R", 2, pairs(0..2, 0..500)), ("S", 2, (0..2000).map(|at| format!("{},{at}\n", at % 20)).collect())])
}

#[test]
fn a_key_first_valuation_is_advised_only_under_the_distinct_policy() {
    let files = Fixture::new();
    let evidence = skewed(&files);
    let json = evidence.canonical_json().unwrap();
    let source = quote! {
        struct Keys;
        declared_evidence #json {
            R = "R" full [c0="c0",c1="c1"];
            S = "S" full [c0="c0",c1="c1"];
        }
        relation R(c0:i64,c1:i64) = (r);
        relation S(c0:i64,c1:i64) = (s);
        Keys(v,w,t) :- R(k,v), S(k,w), S(w,t);
    }.to_string();
    let input = export::compile_cq(&source, &syn::parse_str("order(R, S@1, S@2)").unwrap(), config()).unwrap();
    let flat = |report: &model::AdviceReport| report.advice.split_whitespace().collect::<String>();
    // A target that visits rows gains nothing from reading k first: no bind
    // is generated, and what is selected is an atom order.
    let rows = cost::analyze(&input, &evidence, "cpu").unwrap();
    assert!(rows.holes[0].candidates.iter().flat_map(|candidate| &candidate.plan.steps)
        .all(|step| !step.introduces || step.read.as_ref().is_none_or(|read| !read.partial)));
    assert!(rows.holes[0].candidates[rows.holes[0].selected].plan.is_atom_order(), "{}", rows.holes[0].reason);
    // A target that enumerates distinct keys expands R's values last.
    let keyed = model::Space { partial_reads: model::PartialReads::Distinct, ..Default::default() };
    let distinct = cost::analyze_with(&input, &evidence, "cpu", keyed).unwrap();
    assert_eq!(distinct.holes[0].decision, Decision::Changed, "{}", distinct.holes[0].reason);
    assert!(flat(&distinct).contains("order(R@0(k),S@1,S@2,R@0)"), "{}", distinct.advice);
    // It is estimated below the best atom order.
    let estimate = |report: &model::AdviceReport| report.holes[0].candidates[report.holes[0].selected].estimate.unwrap();
    assert!(estimate(&distinct) < estimate(&rows), "{} against {}", estimate(&distinct), estimate(&rows));
    // The declared space is part of the report and survives serialization.
    assert_eq!(distinct.space, keyed);
    let reread: model::AdviceReport = serde_json::from_str(&serde_json::to_string(&distinct).unwrap()).unwrap();
    assert_eq!(reread, distinct);
    assert!(!serde_json::to_string(&rows).unwrap().contains("\"space\""));
}

#[test]
fn a_valuation_storage_does_not_provision_yields_to_the_best_atom_order() {
    // The same join as a Datalog rule. Step advice keeps the written atom
    // permutation, from which Storage provisions indexes, so the expansion
    // of R by k after its bind has no index: the search runs again over the
    // atom orders, which production provisions.
    let files = Fixture::new();
    let evidence = skewed(&files);
    let json = evidence.canonical_json().unwrap();
    let source = quote! {
        struct Keys;
        relation R(c0:i64,c1:i64) = (r);
        relation S(c0:i64,c1:i64) = (s);
        relation Out(c0:i64,c1:i64,c2:i64);
        declared_evidence #json {
            R = "R" full [c0="c0",c1="c1"];
            S = "S" full [c0="c0",c1="c1"];
        }
        output Out;
        Seed: Out(*v,*w,*t) :- R(k,v), S(k,w), S(w,t);
    }.to_string();
    let input = export::compile_datalog(&source, config()).unwrap();
    let keyed = model::Space { partial_reads: model::PartialReads::Distinct, ..Default::default() };
    let report = cost::analyze_with(&input, &evidence, "cpu", keyed).unwrap();
    let choice = &report.holes[0];
    assert!(choice.reason.contains("valuations with partial reads are not advised: under step advice production provisions no index on R Full [0]"), "{}", choice.reason);
    assert!(choice.candidates.iter().all(|candidate| candidate.plan.is_atom_order()));
    // Whatever is emitted is advice production realizes.
    let parsed: AdviceList = syn::parse_str(&report.advice).unwrap();
    cost::advice::check_datalog_advice(&input, &report, &parsed.0).unwrap();
}

#[test]
fn derived_relations_are_bounded_from_the_bound_input_facts() {
    // Four edges over three sources and three targets; the program names the
    // dataset's relation and columns differently, so only the attachment
    // connects them.
    let files = Fixture::new();
    let evidence = profiled(&files, &[("E", 2, "0,1\n0,2\n1,2\n2,3\n".into())]);
    let json = evidence.canonical_json().unwrap();
    let source = quote! {
        struct Paths;
        relation Edge(src:i64,dst:i64) = (edges);
        relation Reach(c0:i64,c1:i64);
        relation Outgoing(c0:i64);
        declared_evidence #json { Edge = "E" full [src="c0",dst="c1"]; }
        output Reach, Outgoing;
        Base: Reach(*x,*y) :- Edge(x,y);
        Step: Reach(*x,*y) :- Reach(x,z), Edge(z,y);
        Sources: Outgoing(*x) :- Reach(x,y);
    }.to_string();
    let input = export::compile_datalog(&source, config()).unwrap();
    let report = cost::inferred::analyze(&input, &evidence).unwrap();
    let [reach, outgoing] = &report.relations[..] else { panic!("{report:?}") };
    // Six pairs are reachable; any three sources and three targets allow nine.
    assert_eq!((reach.relation.as_str(), reach.recursive, reach.rows.as_deref()), ("Reach", true, Some("9")));
    assert_eq!(reach.form, ["Edge(c0,_), Edge(_,c1)", "Edge(c0,c1)"]);
    assert_eq!(reach.columns.iter().map(|column| column.distinct.as_deref()).collect::<Vec<_>>(), [Some("3"), Some("3")]);
    // The bound cites the facts of the dataset columns the attachment names.
    let cited = |column: &str| evidence.relations["E"].columns[column].distinct.as_ref().unwrap().id.clone();
    assert_eq!(reach.citations, [cited("c0"), cited("c1")].into());
    assert_eq!((outgoing.recursive, outgoing.rows.as_deref(), &outgoing.form[..]), (false, Some("3"), &["Edge(c0,_)".to_string()][..]));
    assert_eq!(report.input_hash, input.input_hash);
    // Facts of another dataset are not this input's facts.
    let other = profiled(&Fixture::new(), &[("E", 2, "0,1\n".into())]);
    assert!(cost::inferred::analyze(&input, &other).is_err());
}

#[test]
fn unavailable_estimates_name_every_read_and_distinguish_delta_inputs() {
    let files = Fixture::new();
    let evidence = evidence(&files);
    let json = evidence.canonical_json().unwrap();
    let source = quote! {
        struct Missing;
        relation Edge(x:i64,y:i64) = (edges);
        relation More(x:i64,y:i64) = (more);
        relation Reach(x:i64,y:i64);
        declared_evidence #json {}
        output Reach;
        Start: Reach(*x,*y) :- Edge(x,y);
        Step: Reach(*x,*y) :- Reach(x,z), Edge(z,a), More(a,y);
    }.to_string();
    let input = export::compile_datalog(&source, config()).unwrap();
    let report = cost::analyze(&input, &evidence, "cpu").unwrap();
    let step = report.holes.iter().find(|h| h.origin.changing()).unwrap();
    for missing in ["Reach delta: usable rows, recursive final rows, rounds", "Edge full: usable rows", "More full: usable rows"] {
        assert!(step.reason.contains(missing), "{}", step.reason);
        assert!(report.missing_relations.contains(missing));
    }
}

#[test]
fn infer_the_final_set_extent_but_not_the_number_of_rounds() {
    let files = Fixture::new();
    let evidence = profiled(&files, &[("E", 2, "0,1\n0,2\n1,2\n2,3\n".into())]);
    let json = evidence.canonical_json().unwrap();
    let source = quote! {
        struct Paths;
        relation Edge(x:i64,y:i64) = (edges);
        relation Reach(x:i64,y:i64);
        relation Seen(x:i64);
        declared_evidence #json { Edge = "E" full [x="c0",y="c1"]; }
        output Seen;
        Start: Reach(*x,*y) :- Edge(x,y);
        Step: Reach(*x,*y) :- Reach(x,z), Edge(z,y);
        Read: Seen(*x) :- Reach(x,y);
    }.to_string();
    let input = export::compile_datalog(&source, config()).unwrap();
    let report = cost::analyze(&input, &evidence, "cpu").unwrap();
    assert_eq!(report.inferred_rows["Reach"], "9");
    let seen = report.holes.iter().find(|h| h.basis == model::Basis::Bounded).unwrap();
    // One input step and two head-copy steps, each charged on the nine-row ceiling.
    assert_eq!(seen.candidates[seen.selected].estimate, Some(27));
    assert!(seen.citations.contains(&evidence.relations["E"].columns["c0"].distinct.as_ref().unwrap().id));
    assert!(report.missing_relations.contains("Reach delta: rounds"));
}

/// RK-PerRow: the rounds of `Reach` are unknown, so no whole-run estimate
/// exists. From one new `Reach` row, `Narrow` continues with one row a key
/// and `Wide` with fifty: reading `Narrow` first does about half the work,
/// however the body is written.
#[test]
fn a_changing_relation_of_unknown_rounds_is_ranked_per_changing_row_whatever_the_body_order() {
    let files = Fixture::new();
    let wide: String = (0..3).flat_map(|z| (0..50).map(move |a| format!("{z},{a}\n"))).collect();
    let evidence = profiled(&files, &[("E", 2, "0,1\n1,2\n2,0\n".into()), ("W", 2, wide), ("N", 2, "0,7\n1,8\n2,9\n".into())]);
    let json = evidence.canonical_json().unwrap();
    let planned = |wide_first: bool| {
        let body = if wide_first { quote!(Reach(x,z), Wide(z,a), Narrow(z,y)) } else { quote!(Reach(x,z), Narrow(z,y), Wide(z,a)) };
        let source = quote! {
            struct Paths;
            relation Edge(x:i64,y:i64) = (edges);
            relation Wide(x:i64,y:i64) = (wide);
            relation Narrow(x:i64,y:i64) = (narrow);
            relation Reach(x:i64,y:i64);
            declared_evidence #json { Edge = "E" full [x="c0",y="c1"]; Wide = "W" full [x="c0",y="c1"]; Narrow = "N" full [x="c0",y="c1"]; }
            output Reach;
            Start: Reach(*x,*y) :- Edge(x,y);
            Step: Reach(*x,*y) :- #body;
        }.to_string();
        let input = export::compile_datalog(&source, config()).unwrap();
        let report = cost::analyze(&input, &evidence, "cpu").unwrap();
        let step = report.holes.iter().find(|h| h.origin.changing()).unwrap().clone();
        let reads: Vec<String> = step.candidates[step.selected].plan.steps.iter().filter_map(|s| s.read.as_ref()).map(|r| r.logical_relation.clone()).collect();
        (step, reads)
    };
    let (written_wide, wide_reads) = planned(true);
    let (written_narrow, narrow_reads) = planned(false);
    assert_eq!(wide_reads, ["Reach", "Narrow", "Wide"], "{}", written_wide.reason);
    assert_eq!(narrow_reads, wide_reads, "{}", written_narrow.reason);
    assert_eq!((written_wide.basis, written_wide.decision), (model::Basis::PerRow, Decision::Changed), "{}", written_wide.reason);
    assert_eq!((written_narrow.basis, written_narrow.decision), (model::Basis::PerRow, Decision::Retained), "{}", written_narrow.reason);
    // What the estimate did without stays in the report.
    assert!(written_wide.reason.contains("per changing row") && written_wide.reason.contains("Reach delta: rounds"), "{}", written_wide.reason);
}

#[test]
fn complete_reads_keep_the_measured_input_decision_and_wire_format() {
    let files = Fixture::new();
    let evidence = evidence(&files);
    let report = cost::analyze(&program(&evidence), &evidence, "cpu").unwrap();
    let h = &report.holes[0];
    assert_eq!((h.basis, h.decision, &h.candidates[h.selected].plan.order[..]),
        (model::Basis::Certified, Decision::Changed, &[1, 0][..]));
    let wire = serde_json::to_value(report).unwrap();
    assert!(wire.get("inferred_rows").is_none() && wire.get("missing_relations").is_none());
    assert!(wire["holes"][0].get("missing_reads").is_none() && wire["holes"][0].get("basis").is_none());
}

#[test]
fn a_specialized_view_cannot_certify_its_consumers_empty() {
    let files = Fixture::new();
    let evidence = evidence(&files);
    let json = evidence.canonical_json().unwrap();
    let source = quote! {
        struct Views;
        relation R(c0:i64,c1:i64) = (r);
        relation Filtered(c0:i64);
        declared_evidence #json { R = "R" full [c0="c0",c1="c1"]; }
        output Filtered;
        Seed: Filtered(*x) :- R(x,0_i64);
    }.to_string();
    let input = export::compile_datalog(&source, config()).unwrap();
    let facts = cost::inferred::analyze(&input, &evidence).unwrap();
    // All twenty input rows match the constant. Both the relaxed view and
    // the rule reading it must cover every one of their distinct keys.
    assert!(facts.relations.iter().any(|r| r.relation == "Filtered" && r.rows.as_deref() == Some("20")));
}

/// DL-Specialize: a filter view holds a subset of its base's rows. With a
/// profile of the base, no synthesized count of the view exceeds the base's
/// prediction, whatever the view's own structural bound.
#[test]
fn a_view_of_a_profiled_relation_is_no_larger_than_the_relation() {
    use cq_cost_model::estimate;
    let files = Fixture::new();
    // Forty edges into two targets: 800 triples share a target; 1,600 is the bound.
    let edges: String = (0..40).map(|x| format!("{x},{}\n", x % 2)).collect();
    let evidence = profiled(&files, &[("E", 2, edges)]);
    let json = evidence.canonical_json().unwrap();
    let source = quote! {
        struct Views;
        relation Edge(c0:i64,c1:i64) = (edges);
        relation Trip(c0:i64,c1:i64,c2:i64);
        relation Zero(c0:i64,c1:i64);
        declared_evidence #json { Edge = "E" full [c0="c0",c1="c1"]; }
        output Zero;
        Join: Trip(*x,*y,*z) :- Edge(x,z), Edge(y,z);
        Pick: Zero(*x,*y) :- Trip(x,y,0_i64);
    }.to_string();
    let input = export::compile_datalog(&source, config()).unwrap();
    let column = |distinct, max_degree| estimate::ObservedColumn { distinct: Some(distinct), max_degree: Some(max_degree) };
    let observed = estimate::Observed {
        schema: estimate::OBSERVED_SCHEMA.into(), program_hash: input.identity.program_hash.clone(), dataset_hash: evidence.dataset.hash.clone(),
        relations: [("Trip".to_string(), estimate::ObservedRelation { rows: 800, rounds: None,
            columns: [("c0".to_string(), column(40, 20)), ("c1".to_string(), column(40, 20)), ("c2".to_string(), column(2, 400))].into() })].into(),
    };
    let mut profile = estimate::Profile::new(input.identity.program_hash.clone());
    profile.add(cost::estimate::example(&input, &evidence, &observed).unwrap());
    let report = cost::analyze_predicted(&input, &evidence, "cpu", model::Space::default(), &profile).unwrap();
    let facts = &report.profile.as_ref().unwrap().facts;
    assert_eq!(facts["estimate:Trip:rows"], 800);
    // The view keeps c0 and c1: 1,600 by its own bound, 800 as a subset of Trip.
    let view = facts.keys().find(|id| id.contains("__cq_view_Trip") && id.ends_with(":rows")).unwrap_or_else(|| panic!("{:?}", facts.keys().collect::<Vec<_>>())).clone();
    let name = view.trim_end_matches(":rows").split_once(':').unwrap().1.to_string();
    assert_eq!((view.starts_with("estimate:"), facts[&view]), (true, 800), "{view}");
    assert_eq!(facts[&format!("estimate:{name}:c0:max_degree")], 20);
    // A count already within the base's keeps its own basis.
    assert_eq!(facts[&format!("structural:{name}:c1:distinct")], 40);
}

/// RK-Unit: the estimate counts frames over all roots; the unit is what one
/// root frame can expand to. Entering `Big` by its two-valued column makes
/// one `Key` row own fifty frames; probing `Key` from `Big` makes each root
/// own one. The unit is recorded beside the estimate and decides nothing.
#[test]
fn the_unit_of_a_valuation_is_the_largest_group_it_expands_one_root_by() {
    let files = Fixture::new();
    let big: String = (0..100).map(|v| format!("{},{v}\n", v % 2)).collect();
    let evidence = profiled(&files, &[("B", 2, big), ("K", 1, "0\n1\n".into())]);
    let json = evidence.canonical_json().unwrap();
    let source = quote! {
        struct Hub;
        relation Big(k:i64,v:i64) = (big);
        relation Key(k:i64) = (key);
        relation Out(v:i64);
        declared_evidence #json { Big = "B" full [k="c0",v="c1"]; Key = "K" full [k="c0"]; }
        output Out;
        Join: Out(*v) :- Big(k,v), Key(k);
    }.to_string();
    let input = export::compile_datalog(&source, config()).unwrap();
    let report = cost::analyze(&input, &evidence, "cpu").unwrap();
    let hole = &report.holes[0];
    let first = |at: usize| hole.candidates[at].plan.steps.iter().find_map(|step| step.read.as_ref()).unwrap().logical_relation.clone();
    assert_eq!((first(0).as_str(), first(1).as_str()), ("Big", "Key"), "{}", hole.reason);
    let (from_big, from_key) = (hole.candidates[0].unit.unwrap(), hole.candidates[1].unit.unwrap());
    assert!(from_big < 10 && from_key >= 50, "{from_big} against {from_key}");
    // Fewer frames in all, fifty times the frames of one root.
    assert!(hole.candidates[1].estimate < hole.candidates[0].estimate);
}

/// Every rule hole is a complete CQ program that embeds the dataset
/// evidence. The stored record holds that text once, restores the record
/// exactly, and the plain record is still read.
#[test]
fn a_stored_record_holds_the_evidence_once_and_restores_the_record() {
    let files = Fixture::new();
    let evidence = profiled(&files, &[("E", 2, "0,1\n1,2\n2,0\n".into())]);
    let json = evidence.canonical_json().unwrap();
    let source = quote! {
        struct Paths;
        relation Edge(x:i64,y:i64) = (edges);
        relation Reach(x:i64,y:i64);
        relation Seen(x:i64);
        declared_evidence #json { Edge = "E" full [x="c0",y="c1"]; }
        output Seen;
        Start: Reach(*x,*y) :- Edge(x,y);
        Step: Reach(*x,*y) :- Reach(x,z), Edge(z,y);
        Read: Seen(*x) :- Reach(x,y);
    }.to_string();
    let input = export::compile_datalog(&source, config()).unwrap();
    let (plain, stored) = (serde_json::to_string(&input).unwrap(), input.to_stored().unwrap());
    // Each copy of the evidence names its schema once.
    let copies = |text: &str| text.matches("mini-linq.planner-evidence.v1").count();
    assert!(input.holes.len() >= 3 && copies(&plain) > 4 * input.holes.len(), "{} copies in {} holes", copies(&plain), input.holes.len());
    fn paths(value: &serde_json::Value, at: String, found: &mut Vec<String>) {
        match value {
            serde_json::Value::String(text) if text.contains("mini-linq.planner-evidence.v1") => found.push(at),
            serde_json::Value::Array(items) => for (index, item) in items.iter().enumerate() { paths(item, format!("{at}[{index}]"), found); },
            serde_json::Value::Object(fields) => for (name, item) in fields { paths(item, format!("{at}.{name}"), found); },
            _ => {}
        }
    }
    let mut found = Vec::new();
    paths(&serde_json::from_str(&stored).unwrap(), String::new(), &mut found);
    // The evidence and its literal once each, and the authored source as written.
    assert_eq!(found, [".record.source", ".shared[0]", ".shared[1]"]);
    assert!(2 * stored.len() < plain.len(), "{} against {}", stored.len(), plain.len());
    let restored = record::from_stored(&stored).unwrap();
    assert_eq!(restored, input);
    restored.check().unwrap();
    assert_eq!(record::from_stored(&plain).unwrap(), input);
}

/// A relation whose head computes a value has no structural bound, so a
/// profile has no ratio for it. Its observation is carried by the loaded
/// rows of the two datasets: three rows over three edges predict six rows
/// over six edges.
#[test]
fn an_observation_without_a_bound_is_carried_by_the_loaded_rows() {
    use cq_cost_model::estimate;
    let compiled = |edges: usize| {
        let files = Fixture::new();
        let rows: String = (0..edges).map(|x| format!("{x},{}\n", x + 1)).collect();
        let evidence = profiled(&files, &[("E", 2, rows)]);
        let json = evidence.canonical_json().unwrap();
        let source = quote! {
            struct Steps;
            relation Edge(c0:i64,c1:i64) = (edges);
            relation Shifted(c0:i64,c1:i64);
            relation Out(c0:i64,c1:i64);
            declared_evidence #json { Edge = "E" full [c0="c0",c1="c1"]; }
            output Out;
            Shift: Shifted(*x + 1, *y) :- Edge(x,y);
            Read: Out(*x,*z) :- Shifted(x,y), Edge(y,z);
        }.to_string();
        (export::compile_datalog(&source, config()).unwrap(), evidence)
    };
    let (example, example_evidence) = compiled(3);
    let (input, evidence) = compiled(6);
    assert_eq!(example.identity.program_hash, input.identity.program_hash);
    let column = || estimate::ObservedColumn { distinct: Some(3), max_degree: Some(1) };
    let observed = estimate::Observed {
        schema: estimate::OBSERVED_SCHEMA.into(), program_hash: example.identity.program_hash.clone(), dataset_hash: example_evidence.dataset.hash.clone(),
        relations: [("Shifted".to_string(), estimate::ObservedRelation { rows: 3, rounds: None, columns: [("c0".to_string(), column()), ("c1".to_string(), column())].into() })].into(),
    };
    let mut profile = estimate::Profile::new(input.identity.program_hash.clone());
    profile.add(cost::estimate::example(&example, &example_evidence, &observed).unwrap());
    assert_eq!((profile.examples[0].input_rows, &profile.examples[0].relations["Shifted"].rows.bound), (Some(3), &None));
    // Without the profile the rule that reads Shifted has no estimate.
    let reads = |report: &model::AdviceReport| report.holes.iter().find(|hole| hole.candidates[0].plan.steps.iter()
        .any(|step| step.read.as_ref().is_some_and(|read| read.logical_relation == "Shifted"))).unwrap().clone();
    assert_eq!(reads(&cost::analyze(&input, &evidence, "cpu").unwrap()).candidates[0].estimate, None);
    let report = cost::analyze_predicted(&input, &evidence, "cpu", model::Space::default(), &profile).unwrap();
    let facts = &report.profile.as_ref().unwrap().facts;
    assert_eq!((facts["estimate:Shifted:rows"], facts["estimate:Shifted:c0:distinct"], facts["estimate:Shifted:c0:max_degree"]), (6, 6, 2));
    let hole = reads(&report);
    assert!(hole.candidates[hole.selected].estimate.is_some() && hole.basis == model::Basis::Predicted, "{}", hole.reason);
}

/// A written order that expands through a wide occurrence and then checks
/// two ready occurrences in the written order is not a valuation the search
/// generates: the search orders ready checks itself. It is still priced,
/// step by step as recorded, and yields to the order that expands through
/// the narrow occurrence.
#[test]
fn a_schedule_the_search_does_not_generate_is_priced_and_replaced() {
    let files = Fixture::new();
    let triples = (0..50).map(|at| format!("{at},{at},{at}\n")).collect::<String>();
    let narrow = (0..50).map(|at| format!("{at},{}\n", at % 40)).collect::<String>();
    let evidence = profiled(&files, &[("D", 3, triples), ("Z", 2, pairs(0..50, 0..40)), ("E", 2, narrow)]);
    let json = evidence.canonical_json().unwrap();
    let source = quote! {
        struct Checks;
        relation D(c0:i64,c1:i64,c2:i64) = (d);
        relation Z(c0:i64,c1:i64) = (z);
        relation E(c0:i64,c1:i64) = (e);
        relation Out(c0:i64,c1:i64,c2:i64);
        declared_evidence #json {
            D = "D" full [c0="c0",c1="c1",c2="c2"];
            Z = "Z" full [c0="c0",c1="c1"];
            E = "E" full [c0="c0",c1="c1"];
        }
        output Out;
        Seed: Out(*a,*b,*q) :- D(a,b,p), Z(b,q), Z(a,q), E(p,q);
    }.to_string();
    let input = export::compile_datalog(&source, config()).unwrap();
    let report = cost::analyze(&input, &evidence, "cpu").unwrap();
    let hole = &report.holes[0];
    // The recorded schedule is the written one: forty rows of Z for every row of D.
    assert_eq!(hole.candidates[0].plan.order, [0, 1, 2, 3]);
    let (written, chosen) = (hole.candidates[0].estimate.expect("the recorded schedule has an estimate"), hole.candidates[hole.selected].estimate.unwrap());
    assert_eq!(hole.decision, Decision::Changed, "{}", hole.reason);
    assert!(model::MARGIN * chosen as f64 <= written as f64, "{chosen} against {written}");
    assert_eq!(advised_reads(&report)[..2], ["D", "E"]);
    let parsed: AdviceList = syn::parse_str(&report.advice).unwrap();
    cost::advice::check_datalog_advice(&input, &report, &parsed.0).unwrap();

    // The compiler can realize a third order even when ranking never
    // proposed it. Repeated Z occurrences must keep their source identity.
    let lib = cost::formula::schedule::Library::standard().unwrap();
    let run = |source| lib.compile(&input, source).unwrap().plan(&input, &evidence, None, Default::default()).unwrap();
    let manual = run("rule(Seed) { require join_order == [Z@2, D, E, Z@1]; }");
    let requested = [2, 0, 3, 1];
    assert!(hole.candidates.iter().all(|c| c.plan.order != requested));
    let choice = &manual.report.holes[0];
    let selected = &choice.candidates[choice.selected];
    assert_eq!(selected.plan.order, requested);
    assert!(!selected.plan.current);
    assert!(selected.estimate.is_some());
    let advice: AdviceList = syn::parse_str(&manual.report.advice).unwrap();
    let round = cost::advice::check_datalog_advice(&input, &manual.report, &advice.0).unwrap();
    assert_eq!(round.storage.seminaive.variants[0].order, requested);
    let printed = cost::formula::native::schedule(&input, &manual).unwrap();
    assert_eq!(run(&printed).pipeline, manual.pipeline);
}

/// RK-Robust: two orders of estimates within the margin are told apart by
/// what one root can expand to. Half of R's rows share one key: read from
/// S, that key's row owns five hundred frames; read from R, every row owns
/// one lookup. The second replaces the first, and is not replaced by it.
#[test]
fn within_the_margin_the_order_whose_root_owns_far_fewer_frames_is_advised() {
    let files = Fixture::new();
    let skewed = (0..1000).map(|at| format!("{at},{}\n", if at < 500 { 0 } else { at })).collect::<String>();
    let keys = std::iter::once(0).chain(500..1000).map(|key| format!("{key},{key}\n")).collect::<String>();
    let evidence = profiled(&files, &[("R", 2, skewed), ("S", 2, keys)]);
    let json = evidence.canonical_json().unwrap();
    let analyze = |body: proc_macro2::TokenStream| {
        let source = quote! {
            struct Owned;
            relation R(c0:i64,c1:i64) = (r);
            relation S(c0:i64,c1:i64) = (s);
            relation Out(c0:i64,c1:i64,c2:i64);
            declared_evidence #json {
                R = "R" full [c0="c0",c1="c1"];
                S = "S" full [c0="c0",c1="c1"];
            }
            output Out;
            Seed: Out(*a,*k,*v) :- #body;
        }.to_string();
        let input = export::compile_datalog(&source, config()).unwrap();
        (cost::analyze(&input, &evidence, "cpu").unwrap(), input)
    };
    let (report, input) = analyze(quote!(S(k,v), R(a,k)));
    let hole = &report.holes[0];
    let (written, chosen) = (&hole.candidates[0], &hole.candidates[hole.selected]);
    assert_eq!(hole.decision, Decision::Changed, "{}", hole.reason);
    assert!(hole.reason.contains("one root expands to"), "{}", hole.reason);
    assert!((chosen.estimate.unwrap() as f64) < model::MARGIN * written.estimate.unwrap() as f64 && (written.estimate.unwrap() as f64) < model::MARGIN * chosen.estimate.unwrap() as f64);
    assert!(model::ROBUST * chosen.unit.unwrap() as f64 <= written.unit.unwrap() as f64, "{:?} against {:?}", chosen.unit, written.unit);
    assert_eq!(advised_reads(&report), ["R", "S"]);
    let parsed: AdviceList = syn::parse_str(&report.advice).unwrap();
    cost::advice::check_datalog_advice(&input, &report, &parsed.0).unwrap();
    let (report, _) = analyze(quote!(R(a,k), S(k,v)));
    assert_eq!(report.holes[0].decision, Decision::Retained, "{}", report.holes[0].reason);
}
