//! A consumer of checked join orders: emit one cursor instruction per read.
//! Its result describes traversal, not an implementation of query evaluation.
use super::{Fixture, evidence, program};
use cq_cost::{
    cost::formula::{
        LoweringContext, PlanConstraints, PlanningContext,
        native::{self, Incumbent, Provider},
        schedule::{Decisions, Library, packages},
    },
    cost::OrderPolicy,
    selection::{Mode, exports},
};
use cq_cost_model::{Model, OrderDecision, Proposals, record::{ExportError, PlannerInput, Result, sha256}};
use cq_schedule::{contract::Pass, symbolic::{Expression, Search}};
use cq_schedule_graph::Backend;
use std::{cell::Cell, rc::Rc};

#[derive(Clone, Copy)]
struct Encoding { read: u8 }
struct Cursor;
struct Packet(Vec<u8>);
struct Bytecode(Vec<u8>);

impl Provider for Cursor {
    fn check_input(input: &PlannerInput) -> Result<()> {
        if input.holes.len() != 1 {
            return Err(ExportError("one cursor required".into()));
        }
        Ok(())
    }

    fn check_incumbent(record: Incumbent<'_>) -> Result<()> {
        record.reconstruct(|actual, restored| {
            if actual != restored { return Err(ExportError("lost a source transformation".into())); }
            Ok(())
        })
    }

    fn select(env: &PlanningContext<'_, '_>) -> Result<Self::Plan> {
        let [rule] = env.planned.storage.seminaive.variants.as_slice() else {
            return Err(ExportError("expected one join".into()));
        };
        Ok(rule.order.clone())
    }

    fn validate(env: &PlanningContext<'_, '_>, order: &Self::Plan) -> Result<()> {
        let hole = &env.report.holes[0];
        if *order != hole.candidates[hole.selected].plan.order
            || order.iter().any(|&i| i >= usize::from(Self::GOAL.read))
        {
            return Err(ExportError("not the solved cursor order".into()));
        }
        Ok(())
    }

}

impl Backend for Cursor {
    type Error = ExportError;
    type Context<'a> = LoweringContext<'a>;
    type Goal = Encoding;
    type Plan = Vec<usize>;
    type Program = Packet;
    type Output = Bytecode;
    const GOAL: Encoding = Encoding { read: 128 };
    const GRAPH: &'static str = "fn(x) { code <- encode(x); return code; }";

    fn check(packet: &Packet, order: &Self::Plan) -> Result<()> {
        if !packet.0.iter().copied().eq(order.iter().map(|&i| Self::GOAL.read + i as u8)) {
            return Err(ExportError("cursor order changed".into()));
        }
        Ok(())
    }

    fn emit(env: &LoweringContext<'_>, order: Self::Plan, packet: Packet) -> Result<Bytecode> {
        if env.planned().storage.seminaive.variants[0].order != order {
            return Err(ExportError("emission used a different solved query".into()));
        }
        Ok(Bytecode(packet.0))
    }
}

// Even a pass satisfying a local well-formedness check can change the order.
fn instructions(reverse: bool) -> Result<Library> {
    let mut ops = Library::default();
    ops.pass("encode", move |_, args| {
        syn::parse2::<syn::parse::Nothing>(args)?;
        Ok(move |goal: &Encoding, _: &mut Decisions| {
            let opcode = goal.read;
            Ok(Pass::<Rc<Vec<usize>>, Packet, Encoding, ExportError>::checked(
                |_, order| Ok(order.len()),
                move |order, _| {
                    let mut code: Vec<_> = order.iter().map(|&i| opcode + i as u8).collect();
                    if reverse { code.reverse(); }
                    Ok(Packet(code))
                },
                |goal, len, packet| {
                    if packet.0.len() != *len || packet.0.iter().any(|b| *b < goal.read) {
                        return Err(ExportError("bad instruction".into()));
                    }
                    Ok(())
                },
            ))
        })
    })?;
    Ok(ops)
}

fn emit_cursor(winner: native::Candidate<Cursor>) -> Result<(String, String, Vec<u8>)> {
    let (report, code) = winner.emit()?;
    Ok((report.input_hash, sha256(&code.0), code.0))
}

#[test]
fn private_record_identity_and_post_edit_limits_survive_the_solver_projection() {
    use cq_schedule::policy::{self, PlanError};

    // This input has no Clone implementation. Neither its private version
    // nor the runtime instruction budget is a field in PlannerInput.
    struct Snapshot { query: PlannerInput, version: u32, capacity: usize }
    impl std::borrow::Borrow<PlannerInput> for Snapshot {
        fn borrow(&self) -> &PlannerInput { &self.query }
    }
    struct Report { identity: (String, u32, usize), instructions: Vec<u8> }

    let files = Fixture::new();
    let facts = evidence(&files);
    let input = program(&facts);
    let rules = packages::core().unwrap();
    let planner = native::PlanSearch::<Cursor, Snapshot>::from_records(
        &instructions(false).unwrap(), Cursor::GRAPH,
        |record, env| {
            assert!(std::ptr::eq(&record.query, env.input));
            Ok(Search::pure(Cursor::select(env)?))
        },
        |record, order| {
            if order.len() > record.capacity { return Err(ExportError("cursor does not fit".into())); }
            Ok(())
        },
    ).unwrap();
    let run = |version, capacity, mode| {
        let record = Snapshot { query: input.clone(), version, capacity };
        let plans = planner.search(Search::pure(record), &facts, None, Default::default(),
            &rules, rules.strategy("require join_order == [R,S];").unwrap());
        policy::plan_with_receipt(plans.constrain(Default::default()), mode,
            |p| Ok(p.recording().version == version),
            |p| { assert!(capacity >= 2); Ok(p.program().0.len()) },
            |winner| winner.emit_with(|record, report, output| Ok(Report {
                identity: (report.input_hash, record.version, record.capacity), instructions: output.0,
            })),
            |r| (&r.identity, &r.instructions),
        )
    };
    let (saved, output) = run(3, 2, policy::Mode::Search { limit: 1 }).unwrap();
    assert_eq!(output.instructions, [128, 129]);
    let replay = || policy::Mode::Replay(saved.clone());
    assert_eq!(run(3, 2, replay()).unwrap().1.instructions, output.instructions);
    assert!(matches!(run(4, 2, replay()), Err(PlanError::InputMismatch)));
    assert!(matches!(run(3, 1, replay()), Err(PlanError::Search(_))));
    assert!(matches!(run(3, 1, policy::Mode::Search { limit: 1 }), Err(PlanError::Search(_))));
}

struct Reads([usize; 2]);
impl OrderDecision for Reads {
    fn order(&self) -> &[usize] { &self.0 }
    fn reason(&self) -> String { format!("drive the cursor from occurrence {}", self.0[0]) }
}

struct Drive {
    first: usize,
    model: usize,
    visits: Rc<Cell<[usize; 2]>>,
    tamper: bool,
}

impl OrderPolicy for Drive {
    fn validate(&self, input: &PlannerInput) -> Result<()> {
        Cursor::check_input(input)?;
        if input.holes[0].occurrences.len() != 2 {
            return Err(ExportError("expected a binary join".into()));
        }
        Ok(())
    }

    fn proposals<'m>(&self, model: &'m Model<'_>) -> Result<Proposals<'m>> {
        let mut visits = self.visits.get();
        // A manual revaluation can supply a new model, but the initial
        // solve in each arm must borrow the one that generated the choices.
        if visits[self.first] == 0 {
            assert_eq!(std::ptr::from_ref(model).addr(), self.model);
        }
        visits[self.first] += 1;
        self.visits.set(visits);
        let mut proposals = model.proposals_with(|orders| {
            orders.recommend(orders.input().holes[0].id, Reads([self.first, 1 - self.first]))
        })?;
        if self.tamper { proposals.excluded[0].keep_order = true; }
        Ok(proposals)
    }
}

#[test]
fn direct_order_search_shares_the_model_and_prices_only_checked_cursors() {
    let files = Fixture::new();
    let facts = evidence(&files);
    let input = program(&facts);
    let rules = packages::core().unwrap();
    let ops = instructions(false).unwrap();
    let run = |mode: Mode, manual: &str, prefer: u8, tamper: bool| {
        let generated = Cell::new(0);
        let visits = Rc::new(Cell::new([0; 2]));
        let planner = native::PlanSearch::<Cursor>::new(&ops, Cursor::GRAPH)?;
        let plans = planner.search_orders(
            Search::pure(input.clone()), &facts, None, Default::default(),
            &rules, rules.strategy(manual)?,
            |model, term| {
                generated.set(generated.get() + 1);
                let pinned = term.request::<PlanConstraints>().is_some_and(|r| !r.join_orders.is_empty());
                assert_eq!(pinned, !manual.is_empty());
                let model = std::ptr::from_ref(model).addr();
                let visits = Rc::clone(&visits);
                let arm = |name: &str, first| (name.into(), Expression::generate(move || Ok(first)));
                let choices = Expression::choose("drive".into(), vec![arm("r", 0), arm("s", 1)])
                    .map_err(ExportError)?;
                Ok(choices.then(move |first| Ok(Drive {
                    first, model, visits: Rc::clone(&visits), tamper: tamper && first == 0,
                })).into())
            },
        );
        let mut priced = [0; 2];
        let result = mode.select(plans.constrain(Default::default()), |_| Ok(true),
            |candidate| {
                priced[candidate.plan()[0]] += 1;
                Ok(candidate.program().0[0] != prefer)
            },
            emit_cursor, |(input, output, _)| (input, output));
        assert_eq!(generated.get(), 1);
        result.map(|((_, _, code), receipt)| (code, receipt, visits.get(), priced))
    };

    let both = || Mode::Search { limit: 2 };
    let manual = super::advice::example("### Comparing policies on one prepared model");
    let (forced, _, _, priced) = run(both(), manual, 128, false).unwrap();
    assert_eq!((forced, priced), (vec![129, 128], [0, 2]));
    let (right, saved, visits, priced) = run(both(), "", 129, false).unwrap();
    assert_eq!(right, [129, 128]);
    assert_eq!((visits, priced), ([1, 1], [1, 1]));
    assert_eq!(run(both(), "", 128, false).unwrap().0, [128, 129]);
    // Replay skips the now-invalid left arm entirely; it doesn't reprice.
    let (again, _, visits, priced) = run(Mode::Replay(saved), "", 128, true).unwrap();
    assert_eq!(again, right);
    assert_eq!((visits, priced), ([0, 1], [0, 0]));
    let error = run(both(), "", 129, true).err().unwrap();
    assert!(error.to_string().contains("exclusions"), "{error}");
    let error = run(Mode::Search { limit: 1 }, "", 128, false).err().unwrap();
    assert!(error.to_string().contains("--max-plans"), "{error}");

    // Pin the opposite of the recorded first read. The conflicting policy
    // must run again on the revaluation; both packets must obey the pin.
    let original = input.holes[0].occurrences.iter()
        .min_by_key(|o| o.vo_steps.iter().min()).unwrap().source_path[0];
    let pin = ["require join_order == [S, R];", "require join_order == [R, S];"][original];
    let (_, _, visits, priced) = run(both(), pin, 128 + original as u8, false).unwrap();
    assert_eq!((visits[original], visits[1 - original]), (2, 1));
    assert_eq!((priced[original], priced[1 - original]), (0, 2));
}

#[cfg(feature = "stock")]
#[test]
fn identical_directives_do_not_merge_backend_decisions_or_budget_entries() {
    use cq_cost::selection::{Pins, Planner};
    let files = Fixture::new();
    let facts = evidence(&files);
    let input = program(&facts);
    let library = Library::standard().unwrap();
    let strategy = library.strategy("delivery <- {a, b}; match delivery {
        a => { require execution_model == pull; }
        b => { require execution_model == push; }
    }").unwrap().reusable();
    let isolated = |text| library.compile(&input, text).unwrap()
        .plan(&input, &facts, None, Default::default()).unwrap();
    let pull = isolated("require execution_model == pull;");
    let push = isolated("require execution_model == push;");
    assert_eq!(pull.report.advice, push.report.advice);
    assert_ne!(pull.pipeline, push.pipeline);
    let planner = Planner { input: &input, evidence: &facts, profile: None, space: Default::default() };
    let run = |mode| {
        let mut priced = Vec::new();
        let (plan, receipt) = planner.select(&library, strategy(), Pins::default(), mode,
            |env| env.standard(), |_| Ok(true), |plan| {
                priced.push(serde_json::to_vec(plan).unwrap());
                Ok(plan.pipeline != push.pipeline)
            }).unwrap();
        (plan, receipt, priced)
    };
    let (early, cutoff, priced) = run(Mode::Anytime { limit: 1 });
    assert_eq!(early.pipeline, pull.pipeline);
    assert_eq!(cutoff.cutoff_after, Some(1));
    assert_eq!(priced, [serde_json::to_vec(&pull).unwrap()]);
    let (best, saved, priced) = run(Mode::Search { limit: 2 });
    assert_eq!(priced, [serde_json::to_vec(&pull).unwrap(), serde_json::to_vec(&push).unwrap()]);
    assert_eq!(best.pipeline, push.pipeline);
    let (again, _, priced) = run(Mode::Replay(saved));
    assert!(priced.is_empty());
    assert_eq!(again.pipeline, best.pipeline);
}

#[cfg(feature = "stock")]
#[test]
fn a_revaluation_cannot_change_the_next_schedule_or_validate_a_sibling_export() {
    use cq_cost::selection::{MacroPlanner, Pins};
    let files = Fixture::new();
    let facts = evidence(&files);
    let input = program(&facts);
    let source = "drive <- {a, b}; match drive {
        a => { require join_order == [R, S]; }
        b => { require join_order == [S, R]; }
    }";
    let (planner, manual) = MacroPlanner::link(
        cq_cost_model::record::Target::Cpu, &facts, None, Default::default(), source, Default::default(),
    ).unwrap();
    let manual = manual.reusable();
    let isolated = |text| planner.library.compile(&input, text).unwrap()
        .plan(&input, &facts, None, Default::default()).unwrap();
    let left = isolated("require join_order == [R, S];");
    let right = isolated("require join_order == [S, R];");
    let mut observed = Vec::new();
    let (_, receipt) = cq_cost::selection::Planner {
        input: &input, evidence: &facts, profile: None, space: Default::default(),
    }.select(&planner.library, manual(), Pins::default(), Mode::Search { limit: 2 },
        |env| env.standard(), |_| Ok(true), |plan| {
            observed.push(serde_json::to_vec(plan).unwrap());
            Ok(plan.tuning.constraints.join_orders[&0][0] == 0)
        }).unwrap();
    assert_eq!(observed, [serde_json::to_vec(&left).unwrap(), serde_json::to_vec(&right).unwrap()]);
    let (again, _) = planner.plan_exports(Search::pure(input.clone()), manual(), Pins::default(),
        Mode::Replay(receipt)).unwrap();
    assert_eq!(again.pipeline, right.pipeline);

    // Both records claim exactly the same identity. Only the first is valid.
    let mut stale = input.clone();
    stale.holes[0].occurrences[0].logical_relation = "Wrong".into();
    let exports = Expression::choose("export".into(), vec![
        ("a".into(), Expression::generate(|| Ok(input.clone()))),
        ("b".into(), Expression::generate(|| Ok(stale.clone()))),
    ]).unwrap();
    let err = planner.plan_exports(exports.into(), manual(), Pins::default(),
        Mode::Search { limit: 4 }).err().unwrap();
    assert!(err.to_string().contains("checked-record projection differs"), "{err}");
}

#[cfg(feature = "stock")]
pub(super) fn shared_indexes(input: PlannerInput, facts: &cq_evidence::DatasetEvidence) {
    use cq_schedule::policy;
    use native::Serial;
    #[derive(Clone, Copy, PartialEq, Eq)]
    struct Both(usize);
    impl OrderPolicy for Both {
        fn validate(&self, input: &PlannerInput) -> Result<()> {
            assert_eq!(input.holes.len(), 2);
            Ok(())
        }
        fn proposals<'m>(&self, model: &'m Model<'_>) -> Result<Proposals<'m>> {
            model.proposals_with(|orders| {
                for i in 0..2 {
                    orders.recommend(orders.input().holes[i].id, Reads([self.0, 1 - self.0]))?;
                }
                Ok(())
            })
        }
    }
    let mut rules = packages::core().unwrap();
    rules.define("fixed", |_, _| Ok(cq_cost::cost::formula::schedule::Statement::order_policy(Both(0)))).unwrap();
    let run = |manual| {
        let generated = Cell::new(0);
        let graph = super::advice::example("### Backend choices in the CLI")
            .strip_prefix("backend {").unwrap().strip_suffix('}').unwrap();
        let planner = native::PlanSearch::<Serial>::new(&native::serial_operations().unwrap(), graph)
            .unwrap().with_plans(|env| {
                generated.set(generated.get() + 1);
                cq_cost::cost::formula::tuning::serial_plans(env, |v| (v == 0).then(|| "delivery".into()))
            });
        let plans = planner.search_orders(
            Search::pure(input.clone()), facts, None, Default::default(),
            &rules, rules.strategy(manual).unwrap(),
            |_, _| Ok(Expression::choose("driver".into(), vec![
                ("r".into(), Expression::generate(|| Ok(Both(0)))),
                ("s".into(), Expression::generate(|| Ok(Both(1)))),
            ]).map_err(ExportError)?.into()),
        );
        let mut seen = [[0; 2]; 2];
        let (bindings, (_, output)) = policy::plan(plans.constrain(Default::default()), policy::Mode::Search { limit: 8 },
            |_| Ok(true), |candidate| {
                let mut holes = candidate.report().holes.iter().collect::<Vec<_>>();
                holes.sort_by_key(|h| h.planning_rank);
                let first = &holes[0].candidates[holes[0].selected];
                let second = &holes[1].candidates[holes[1].selected];
                assert_eq!(first.plan.order, second.plan.order);
                assert!(!first.plan.demands.is_empty());
                assert!(holes[0].shared_before.is_empty());
                assert!(first.plan.demands.is_subset(&holes[1].shared_before));
                let push = candidate.plan()[&0].execution_model == cq_cost::cost::formula::ExecutionModel::Push;
                assert_eq!(candidate.program().push.contains(&0), push);
                seen[first.plan.order[0]][usize::from(push)] += 1;
                Ok((first.plan.order[0], !push))
            }, native::Candidate::emit)?;
        assert_eq!(generated.get(), 2, "generate once per solved order, not per physical plan");
        assert_eq!(bindings["driver"], "r");
        assert_eq!(bindings["delivery"], "push");
        assert_eq!(bindings["assembly"], "fused");
        assert!(output.assembly.routes.contains_key(&0));
        Ok::<_, policy::PlanError<ExportError>>(seen)
    };
    assert_eq!(run("").unwrap(), [[2, 2], [2, 2]]);
    assert!(run("fixed;").unwrap_err().to_string().contains("conflicting order policies"));
}

#[test]
fn physical_search_validates_every_reached_private_plan_before_pricing() {
    let files = Fixture::new();
    let facts = evidence(&files);
    let input = program(&facts);
    let rules = packages::core().unwrap();
    let planner = native::PlanSearch::<Cursor>::new(&instructions(false).unwrap(), Cursor::GRAPH)
        .unwrap().with_plans(|env| {
            let variants = Expression::choose("layout".into(), vec![
                ("direct".into(), Expression::generate(move || Cursor::select(env))),
                ("reverse".into(), Expression::generate(move || {
                    let mut order = Cursor::select(env)?;
                    order.reverse();
                    Ok(order)
                })),
            ]).map_err(ExportError)?;
            Ok(variants.into())
        });
    let run = || planner.search(Search::pure(input.clone()), &facts, None, Default::default(),
        &rules, rules.strategy("require join_order == [R, S];").unwrap());
    let mut priced = Vec::new();
    let error = run().select(&Default::default(), |candidate| {
        priced.push(candidate.plan().clone());
        Ok(0)
    }).err().unwrap();
    assert!(error.to_string().contains("not the solved cursor order"));
    assert_eq!(priced, [vec![0, 1]]);
    let pins = [("layout".into(), "direct".into())].into();
    let (receipt, winner) = run().select(&pins, |_| Ok(0)).unwrap();
    assert_eq!(winner.emit().unwrap().1.0, [128, 129]);
    assert_eq!(run().replay(&receipt).unwrap().emit().unwrap().1.0, [128, 129]);
}

#[test]
fn private_goal_packet_price_and_output_survive_joint_search_and_replay() {
    let files = Fixture::new();
    let facts = evidence(&files);
    let input = program(&facts);
    let rules = packages::core().unwrap();
    let search = "drive <- {left, right}; match drive {
        left => { require join_order == [R, S]; }
        right => { require join_order == [S, R]; }
    }";
    let run = |mode: Mode, source: &str, first: u8, reverse: bool| {
        let (compiler, manual) = native::parse_with(
            native::register::<Cursor>(), source, &rules, &instructions(reverse)?,
        )?;
        let plans = exports(Search::pure(input.clone()), &compiler, &facts, None, Default::default(), &rules, manual,
            |record, term, compiler| term.realize(record, &facts, None, Default::default(),
                |env| compiler.compose(env), Ok));
        let replay = matches!(mode, Mode::Replay(_));
        mode.select(plans.constrain(Default::default()), |_| Ok(true),
            |(_, code)| {
                assert!(!replay, "a receipt is not a new cost search");
                Ok(code.0[0] != first)
            },
            |(report, code)| Ok((report.input_hash, sha256(&code.0), code.0)),
            |(input, output, _)| (input, output))
    };
    let auto = || Mode::Search { limit: 2 };
    let (right, receipt) = run(auto(), search, 129, false).unwrap();
    assert_eq!(right.2, [129, 128]);
    assert_eq!(run(Mode::Replay(receipt), search, 128, false).unwrap().0, right);
    let (left, _) = run(auto(), search, 128, false).unwrap();
    assert_eq!(left.2, [128, 129]);
    // A graph may itself contain choices. Force the second graph to pass
    // local checks but violate the selected order. A pin excludes that arm;
    // neither pricing nor a successful first arm can hide a reached failure.
    let mut ops = Library::default();
    ops.install("direct", instructions(false).unwrap()).unwrap();
    ops.install("reversed", instructions(true).unwrap()).unwrap();
    let graph = "encoding <- {forward, backward}; match encoding {
        forward => { fn(x) { y <- direct::encode(x); return y; } }
        backward => { fn(x) { y <- reversed::encode(x); return y; } }
    }";
    let joint = |mode: Mode, pins| {
        let planner = native::PlanSearch::<Cursor>::new(&ops, graph)?;
        let plans = planner.search(
            Search::pure(input.clone()), &facts, None, Default::default(),
            &rules, rules.strategy(search)?,
        );
        let replay = matches!(mode, Mode::Replay(_));
        mode.select(plans.constrain(pins), |_| Ok(true),
            |candidate| {
                assert!(!replay);
                let hole = &candidate.report().holes[0];
                assert_eq!(candidate.plan(), &hole.candidates[hole.selected].plan.order);
                Ok(candidate.program().0[0] != 129)
            },
            emit_cursor, |(input, output, _)| (input, output))
    };
    let (winner, saved) = joint(auto(), [("encoding".into(), "forward".into())].into()).unwrap();
    assert_eq!(winner, right);
    assert_eq!(joint(Mode::Replay(saved), Default::default()).unwrap().0, right);
    let error = joint(auto(), Default::default()).err().unwrap();
    assert!(error.to_string().contains("cursor order changed"), "{error}");
    if let Some(file) = std::env::var_os("CQ_ROCQ_CURSOR") {
        // Feed actual residuals to the model, not the expected test literals.
        let mut proof = String::from("From Stdlib Require Import List.\nFrom Calculus Require Import Cursor.\nImport ListNotations.\n");
        for (name, order, bytes) in [("left", "[0;1]", left.2.as_slice()), ("right", "[1;0]", right.2.as_slice())] {
            let bytes = format!("{bytes:?}").replace(',', ";");
            proof.push_str(&format!("Example {name} : Cursor.run (fun _ _ => Some {bytes}) {order} = Some {bytes} /\\ Cursor.run (fun _ _ => Some (rev {bytes})) {order} = None. Proof. split; reflexivity. Qed.\n"));
        }
        std::fs::write(file, proof).unwrap();
    }
    assert_eq!(run(auto(), "require join_order == [R, S];", 129, false).unwrap().0, left);
    let error = run(auto(), search, 129, true).err().unwrap();
    assert!(error.to_string().contains("cursor order changed"), "{error}");
    #[cfg(feature = "stock")]
    assert!(native::parse_with(native::register::<Cursor>(),
        "backend(x) { m <- find_push_rules(&x); y <- compile_serial(x,m); return y; }",
        &rules, &native::serial_operations().unwrap()).is_err());
}
