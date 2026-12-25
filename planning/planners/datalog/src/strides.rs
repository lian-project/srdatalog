//! Choose which recursive relations to unfold, and how many steps a round
//! takes, from one measured run of the program.
//!
//! A round costs the device a few launches however little it derives: every
//! relation of a recursive component is admitted, merged and published, and
//! every recursive rule is launched. Eliminating a relation saves its share.
//! Taking k steps divides the rounds by k (`Unrolling.half_the_rounds`), but
//! repeats steps inside a round and evaluates the base rules k times. Where
//! facts have several derivations, the repeated rows grow like a power of k.
//!
//! Sites and options depend on the rules alone, their order on the run: the
//! first option is the cheapest. The price ranks the options of one site. It
//! is no certificate, and `unfold` preserves the answers of every option.
use crate::Library;
use cq_cost_model::record::{ExportError, Result};
use cq_datalog_stratify::unfold;
use cq_lang_datalog_round::seminaive::source::{self, BodyItem, Graph, Program};
use cq_schedule::{
    contract::Optimization,
    symbolic::{Expression, Search},
};
use cq_syntax::symbol_name;
use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet};
use std::rc::Rc;

/// Launches that admit, merge and publish one relation in one round. Each
/// recursive rule adds one more.
const UPKEEP: f64 = 3.0;
/// Rows of work a device does in the time of one launch: the target facts
/// `partition.phase` (1000) times `partition.workers` (284) of an RTX 6000 Ada.
const LAUNCH_ROWS: f64 = 284_000.0;
/// Rows of work that joining and writing one derived row may take. SSA needs
/// up to 5. Beyond this, the join reads many rows that a test then drops.
const WRITTEN: f64 = 20.0;
/// Rounds from which a relation's time per round estimates that of a launch.
const STEADY: u64 = 8;
/// Rules one relation may have after unrolling. Each is a kernel to compile.
const RULES: usize = 64;

/// What a completed run showed for one recursive relation.
#[derive(Clone, Copy, Debug, Default, PartialEq)]
pub struct Recursion {
    /// Executed rounds after the base rules.
    pub rounds: u64,
    /// Distinct rows of the final relation.
    pub rows: f64,
    /// Rows its rules derived, known and repeated ones included.
    pub derived: f64,
    /// Rows the joins of its recursive rules read. The run does not count
    /// them: they are the derived ones unless the joins took much longer.
    pub walked: f64,
    /// One evaluation of its base rules, in rows of work.
    pub base: f64,
}

impl Recursion {
    fn repeats(&self) -> f64 {
        (self.derived / self.rows.max(1.0)).max(1.0)
    }
}

#[derive(Clone, Copy, Default)]
struct Record {
    seconds: f64,
    count: u64,
    rows: f64,
}

/// The records of one run of the unchanged program, and the options priced
/// from them so far.
#[derive(Default)]
pub struct Run {
    /// By stratum, phase, relation (or `Label@delta#hole`) and step.
    records: BTreeMap<[String; 4], Record>,
    quotes: RefCell<BTreeMap<String, Decision>>,
}

impl Run {
    /// Read what a GPU program prints with `GPU_DATALOG_PROFILE=1`. Of several
    /// evaluations the last one counts. Names cannot tell another program with
    /// the same relations apart: the run must be of the source to plan.
    pub fn parse(report: &str) -> Result<Self> {
        let mut records = BTreeMap::new();
        for line in report.lines() {
            // An optional phase (notably a walk) may disappear on the next run.
            if line == "gpu_datalog_begin_profile" {
                records.clear();
                continue;
            }
            let Some(line) = line.strip_prefix("gpu_datalog_profile\t") else {
                continue;
            };
            let fields: BTreeMap<_, _> =
                line.split('\t').filter_map(|f| f.split_once('=')).collect();
            let text = |name: &str| {
                let missing = || ExportError(format!("profile record without `{name}`: {line}"));
                fields
                    .get(name)
                    .map(ToString::to_string)
                    .ok_or_else(missing)
            };
            let number = |name: &str| {
                let value = text(name)?
                    .parse::<f64>()
                    .ok()
                    .filter(|x| x.is_finite() && *x >= 0.0);
                value
                    .ok_or_else(|| ExportError(format!("bad `{name}` in a profile record: {line}")))
            };
            records.insert(
                [
                    text("stratum")?,
                    text("phase")?,
                    text("relation")?,
                    text("step")?,
                ],
                Record {
                    seconds: number("seconds")?,
                    count: number("count")? as u64,
                    rows: number("rows")?,
                },
            );
        }
        if records.is_empty() {
            return Err(ExportError(
                "no `gpu_datalog_profile` record in the run".into(),
            ));
        }
        Ok(Self {
            records,
            quotes: RefCell::default(),
        })
    }

    /// The facts of ordinary recursive strata, and the seconds of one launch.
    pub fn recursions(&self, source: &Program) -> (BTreeMap<String, Recursion>, Option<f64>) {
        // Rule records carry the rule's label if it has one.
        let heads: BTreeMap<_, _> = (source.rules.iter().zip(&source.labels))
            .map(|(rule, label)| {
                let head = symbol_name(&rule.head.relation);
                (
                    label.as_ref().map_or_else(|| head.clone(), symbol_name),
                    head,
                )
            })
            .collect();
        #[derive(Default)]
        struct Seen {
            facts: Recursion,
            rules: BTreeSet<String>,
            steps: f64,
            joins: f64,
            base: f64,
            appended: Record,
        }
        let mut seen: BTreeMap<String, Seen> = BTreeMap::new();
        // Walks and distance prefixes publish intermediate points. Every
        // relation in the loop shares the resulting round count, so none
        // supplies a one-step baseline (even for launch-time calibration).
        let accelerated: BTreeSet<_> = self.records.keys()
            .filter(|[_, phase, _, _]| matches!(phase.as_str(), "walk" | "prefix"))
            .map(|[stratum, ..]| stratum)
            .collect();
        for ([stratum, phase, name, step], record) in &self.records {
            if accelerated.contains(stratum) {
                continue;
            }
            if phase == "holes" {
                let Some((label, version)) = name.split_once('@') else {
                    continue;
                };
                let Some(head) = heads.get(label) else {
                    continue;
                };
                let seen = seen.entry(head.clone()).or_default();
                if version.starts_with("seed") {
                    seen.base += record.seconds;
                } else {
                    seen.steps += record.seconds;
                    seen.rules.insert(name.clone());
                    // Other steps admit a small round inside its writer.
                    if step.is_empty() {
                        seen.joins += record.seconds;
                        seen.facts.rounds = seen.facts.rounds.max(record.count);
                    }
                }
            } else if matches!(phase.as_str(), "admit" | "orders" | "publish") {
                let seen = seen.entry(name.clone()).or_default();
                seen.steps += record.seconds;
                match (phase.as_str(), step.as_str()) {
                    ("admit", "admit/concatenate") => seen.facts.derived = record.rows,
                    ("publish", "append") => seen.appended = *record,
                    _ => {}
                }
            }
        }
        seen.retain(|_, r| r.facts.rounds > 0);
        let launch = (seen.values())
            .filter(|r| r.facts.rounds >= STEADY)
            .map(|r| r.steps / (r.facts.rounds as f64 * (UPKEEP + r.rules.len() as f64)))
            .min_by(f64::total_cmp);
        let facts = seen.into_iter().map(|(name, mut r)| {
            // A relation kept in several orders appends each row to all of them.
            let orders = (r.appended.count as f64 / r.facts.rounds as f64)
                .round()
                .max(1.0);
            r.facts.rows = r.appended.rows / orders;
            r.facts.derived = r.facts.derived.max(r.facts.rows);
            r.facts.walked = r.facts.derived;
            if let Some(launch) = launch {
                r.facts.base = r.base / launch * LAUNCH_ROWS;
                // Launches differ: suspect a join only beyond twice the cheapest.
                let launched = r.facts.rounds as f64 * r.rules.len() as f64;
                let joined = (r.joins / launch - 2.0 * launched) * LAUNCH_ROWS;
                if joined > WRITTEN * r.facts.derived {
                    r.facts.walked = joined;
                }
            }
            (name, r.facts)
        });
        (facts.collect(), launch)
    }

    /// Every site priced so far, by its full name.
    pub fn quotes(&self) -> BTreeMap<String, Decision> {
        self.quotes.borrow().clone()
    }
}

/// One option of a site. Without facts it has no price.
#[derive(Clone, Debug, PartialEq)]
pub struct Arm {
    pub label: String,
    /// Rows of work of the recursion.
    pub work: Option<f64>,
    /// `work` in the time of the measured run. A comparison, no prediction of
    /// an unprofiled run.
    pub seconds: Option<f64>,
}

/// The next choice, cheapest option first.
#[derive(Clone, Debug, PartialEq)]
pub struct Decision {
    pub site: String,
    pub arms: Vec<Arm>,
    relation: String,
}

/// A program between two choices.
#[derive(Clone)]
pub struct Strides {
    source: Rc<Program>,
    program: Program,
    facts: BTreeMap<String, Recursion>,
    launch: Option<f64>,
    longest: usize,
    asked: BTreeSet<String>,
}

fn calls(rule: &source::Query, name: &str) -> usize {
    let calls = |item: &&BodyItem| matches!(item, BodyItem::Positive { atom } if symbol_name(&atom.relation) == name);
    rule.body.iter().filter(calls).count()
}

/// Whether `name` is the first relation that the rule reads.
fn first(rule: &source::Query, name: &str) -> bool {
    let mut reads = rule.body.iter().filter_map(|item| match item {
        BodyItem::Positive { atom } => Some(&atom.relation),
        _ => None,
    });
    reads
        .next()
        .is_some_and(|relation| symbol_name(relation) == name)
}

impl Strides {
    pub fn discover(program: Program, longest: usize, run: Option<&Run>) -> Result<Self> {
        if !longest.is_power_of_two() {
            return Err(ExportError(
                "the longest stride must be a power of two".into(),
            ));
        }
        let (facts, launch) = run.map(|run| run.recursions(&program)).unwrap_or_default();
        let source = Rc::new(program.clone());
        Ok(Self {
            source,
            program,
            facts,
            launch,
            longest,
            asked: BTreeSet::new(),
        })
    }

    /// Relations of the component of `y`, itself included.
    fn component(graph: &Graph, y: usize) -> Vec<usize> {
        (0..graph.names.len())
            .filter(|&x| graph.reach[x][y] && graph.reach[y][x])
            .collect()
    }

    /// Launches of one round of the still recursive `members`.
    fn launches(program: &Program, graph: &Graph, members: &[usize]) -> Result<f64> {
        let mut rules = 0;
        for rule in &program.rules {
            let head = graph.index(&rule.head.relation)?;
            if members.contains(&head) {
                rules += usize::from((0..graph.names.len()).any(|b| {
                    graph.reach[b][head] && graph.reach[head][b] && calls(rule, &graph.names[b]) > 0
                }));
            }
        }
        let relations = members.iter().filter(|&&x| graph.reach[x][x]).count();
        Ok(UPKEEP * relations as f64 + rules as f64)
    }

    fn unfold(&self, name: &str) -> Result<Program> {
        Ok(unfold::compile(&self.program, &syn::parse_str(name)?)?)
    }

    fn arm(&self, label: &str, work: Option<f64>) -> Arm {
        let seconds = |work: f64| self.launch.map(|launch| work / LAUNCH_ROWS * launch);
        Arm {
            label: label.into(),
            work,
            seconds: work.and_then(seconds),
        }
    }

    /// Keep `y` in its component, or substitute it there. Its rows are derived
    /// once more by each caller, and its repeats are no longer removed first.
    /// Without a price the option remains for a pin, after `keep`.
    fn elimination(&self, graph: &Graph, y: usize, target: &Program) -> Result<Vec<Arm>> {
        let members = Self::component(graph, y);
        let after = Graph::new(target)?;
        let (before, after) = (
            Self::launches(&self.program, graph, &members)?,
            Self::launches(target, &after, &members)?,
        );
        // In a measured component, a relation without records did no work.
        let facts = |x: usize| self.facts.get(&graph.names[x]).copied();
        let work = members.iter().any(|&x| facts(x).is_some()).then(|| {
            let facts = |x| facts(x).unwrap_or_default();
            let rounds = members.iter().map(|&x| facts(x).rounds).max().unwrap_or(0) as f64;
            let own = facts(y);
            // Joins and admission of every relation; `y` once after the loop.
            let (mut keep, mut rest) = (0.0, own.walked + own.derived);
            for &x in &members {
                let work = facts(x).walked + facts(x).derived;
                keep += work;
                if x != y {
                    let callers = self.callers(graph, x, y);
                    let repeats = if callers > 0 { own.repeats() } else { 1.0 };
                    rest += work * repeats + (own.walked + own.base) * callers as f64;
                }
            }
            (
                rounds * before * LAUNCH_ROWS + keep,
                rounds * after * LAUNCH_ROWS + rest,
            )
        });
        Ok(vec![
            self.arm("keep", work.map(|w| w.0)),
            self.arm(
                "eliminate",
                work.filter(|_| self.in_turn(graph, y)).map(|w| w.1),
            ),
        ])
    }

    /// Whether the rules that define or call `y` read one growing relation at
    /// most, and call `y` first. With the changing read in front, a substituted
    /// rule runs the two old joins in turn, so their measured rows estimate its
    /// cost. Otherwise no measured number does: two growing relations can meet
    /// on a much weaker key once a helper is gone, or a read can expand first.
    fn in_turn(&self, graph: &Graph, y: usize) -> bool {
        let members = Self::component(graph, y);
        let name = &graph.names[y];
        self.program.rules.iter().all(|rule| {
            let head = symbol_name(&rule.head.relation);
            let caller = calls(rule, name) > 0 && members.iter().any(|&x| graph.names[x] == head);
            let growing: usize = members.iter().map(|&x| calls(rule, &graph.names[x])).sum();
            (!caller || first(rule, name)) && (!(caller || head == *name) || growing <= 1)
        })
    }

    fn callers(&self, graph: &Graph, x: usize, y: usize) -> usize {
        let own = |rule: &&source::Query| symbol_name(&rule.head.relation) == graph.names[x];
        self.program
            .rules
            .iter()
            .filter(own)
            .map(|rule| calls(rule, &graph.names[y]))
            .sum()
    }

    /// Strides of a relation recursive by itself, one call per rule. With b
    /// base rules and r recursive ones, k steps have b(1 + r + ... + r^(k-1))
    /// base rules and r^k recursive ones.
    fn strides(&self, name: &str) -> Option<Vec<Arm>> {
        let own = self
            .program
            .rules
            .iter()
            .filter(|rule| symbol_name(&rule.head.relation) == name);
        let (steps, base): (Vec<_>, Vec<_>) = own.partition(|rule| calls(rule, name) > 0);
        if steps.iter().any(|rule| calls(rule, name) != 1) || self.unfold(name).is_err() {
            return None;
        }
        // As for an elimination: k steps run the old join k times in turn.
        let ordered = steps.iter().all(|rule| first(rule, name));
        let facts = self.facts.get(name).filter(|_| ordered);
        let mut arms = Vec::new();
        let mut k = 1;
        while k <= self.longest {
            let Some(rules) = steps.len().checked_pow(k as u32) else {
                break;
            };
            let copies: usize = (0..k as u32).map(|i| steps.len().pow(i)).sum();
            if k > 1 && base.len() * copies + rules > RULES {
                break;
            }
            arms.push(self.arm(
                &k.to_string(),
                facts.map(|f| {
                    let rounds = f.rounds.div_ceil(k as u64) as f64;
                    // Rows read by the 1st, 2nd, ..., k-th step; then admission.
                    let walks: f64 = (0..k as i32).map(|j| f.walked * f.repeats().powi(j)).sum();
                    let admitted = f.rows * f.repeats().powi(k as i32);
                    rounds * (UPKEEP + rules as f64) * LAUNCH_ROWS
                        + walks
                        + admitted
                        + copies as f64 * (f.base + base.len() as f64 * LAUNCH_ROWS)
                }),
            ));
            k *= 2;
        }
        (arms.len() > 1).then_some(arms)
    }

    /// The next site: relations in declaration order, eliminations before
    /// strides. A stride needs a relation that is recursive by itself.
    pub fn decision(&self) -> Result<Option<Decision>> {
        let graph = Graph::new(&self.program)?;
        let offer = |y: usize, kind: &str, mut arms: Vec<Arm>| {
            // Stable: without prices the unchanged program stays first.
            arms.sort_by(|a, b| match (a.work, b.work) {
                (Some(a), Some(b)) => a.total_cmp(&b),
                _ => std::cmp::Ordering::Equal,
            });
            let relation = graph.names[y].clone();
            Decision {
                site: format!("{relation}.{kind}"),
                arms,
                relation,
            }
        };
        let open =
            |y: usize, kind: &str| !self.asked.contains(&format!("{}.{kind}", graph.names[y]));
        let itself = |y: usize| graph.edges.iter().any(|&(h, b, _)| h == y && b == y);
        let recursive = || (0..graph.names.len()).filter(|&y| graph.reach[y][y]);
        for y in recursive().filter(|&y| !itself(y) && open(y, "unfold")) {
            if let Ok(target) = self.unfold(&graph.names[y]) {
                return Ok(Some(offer(
                    y,
                    "unfold",
                    self.elimination(&graph, y, &target)?,
                )));
            }
        }
        for y in recursive().filter(|&y| open(y, "steps") && Self::component(&graph, y) == [y]) {
            if let Some(arms) = self.strides(&graph.names[y]) {
                return Ok(Some(offer(y, "steps", arms)));
            }
        }
        Ok(None)
    }

    pub fn choose(&self, decision: &Decision, label: &str) -> Result<Self> {
        let mut next = self.clone();
        next.asked.insert(decision.site.clone());
        let name = &decision.relation;
        match label {
            "keep" => {}
            "eliminate" => {
                let graph = Graph::new(&self.program)?;
                let y = graph.index(&syn::parse_str(name)?)?;
                next.program = self.unfold(name)?;
                if let Some(own) = next.facts.remove(name) {
                    for x in Self::component(&graph, y) {
                        let callers = self.callers(&graph, x, y) as f64;
                        if callers > 0.0 {
                            if let Some(facts) = next.facts.get_mut(&graph.names[x]) {
                                facts.derived *= own.repeats();
                                facts.walked = facts.walked * own.repeats() + own.walked * callers;
                                facts.base += own.base * callers;
                            }
                        }
                    }
                }
            }
            steps => {
                let steps: usize = steps
                    .parse()
                    .map_err(|_| ExportError(format!("bad stride `{steps}`")))?;
                for _ in 0..steps.ilog2() {
                    next.program = next.unfold(name)?;
                }
            }
        }
        Ok(next)
    }

    pub fn finish(self) -> Program {
        self.program
    }
}

fn search(
    prefix: Rc<str>,
    space: Strides,
    run: Option<Rc<Run>>,
) -> Search<'static, Strides, ExportError> {
    let decision = match space.decision() {
        Ok(Some(decision)) => Rc::new(decision),
        Ok(None) => return Search::pure(space),
        Err(e) => return Search::invalid(e.to_string()),
    };
    let site = format!("{prefix}.{}", decision.site);
    if let Some(run) = &run {
        run.quotes
            .borrow_mut()
            .insert(site.clone(), Decision::clone(&decision));
    }
    // `Expression::choose` would sort the labels. A parameter keeps its order.
    let labels = decision
        .arms
        .iter()
        .map(|arm| arm.label.clone())
        .collect::<Vec<_>>();
    let space = Rc::new(space);
    let cases = labels.iter().map(|label| {
        let (space, decision, arm) = (Rc::clone(&space), Rc::clone(&decision), label.clone());
        (
            label.clone(),
            Expression::generate(move || space.choose(&decision, &arm)),
        )
    });
    let cases = Expression::cases(site.clone(), cases.collect(), || {
        ExportError("unbound stride".into())
    });
    match Expression::<Strides, ExportError>::parameter(site, labels) {
        Ok(declared) => (declared.pair(cases).then(|(_, next)| Ok(next)))
            .bind(move |next| search(Rc::clone(&prefix), next, run.clone())),
        Err(e) => Search::invalid(e),
    }
}

/// `strides[prefix]` or `strides[prefix, longest]`, 16 steps by default.
pub fn library(run: Option<Rc<Run>>) -> Result<Library> {
    let mut lib = Library::default();
    lib.optimization("strides", move |_, args| {
        use syn::parse::Parser;
        let parse = |input: syn::parse::ParseStream<'_>| {
            let prefix: syn::Ident = input.parse()?;
            let longest = if input.is_empty() {
                16
            } else {
                input.parse::<syn::Token![,]>()?;
                input.parse::<syn::LitInt>()?.base10_parse()?
            };
            Ok((prefix.to_string(), longest))
        };
        let (prefix, longest) = parse.parse2(args)?;
        let prefix: Rc<str> = prefix.into();
        let run = run.clone();
        Ok(Optimization::nested(
            move |_: &(), input: Program| {
                let space = Strides::discover(input, longest, run.as_deref())?;
                Ok(((Rc::clone(&prefix), run.clone()), space, ()))
            },
            |(prefix, run), space| search(prefix, space, run),
            |_, (), space: Strides| {
                let source = Rc::clone(&space.source);
                Ok((space.finish(), source))
            },
            |_, (), source: &Rc<Program>, output: &Program| {
                source::check_rewrite(source, output)?;
                Ok(())
            },
        ))
    })?;
    Ok(lib)
}

#[cfg(test)]
mod tests {
    use super::*;
    use cq_schedule::{policy, symbolic::Bindings};

    /// Two alternating relations, a long chain, and a short loop whose rows
    /// have several derivations. `Used` keeps `Near` readable after the loop.
    fn program() -> Program {
        syn::parse_quote! {
            struct Loops;
            relation S(x:u32,v:u32) = (seeds); relation E(x:u32,y:u32) = (edges); relation Stop(x:u32,v:u32) = (stops);
            relation Near(x:u32,v:u32); relation Far(x:u32,v:u32);
            relation Chain(x:u32,v:u32); relation Fan(x:u32,v:u32); relation Used(x:u32,v:u32);
            output Far, Used, Chain, Fan;
            Near(x,v) :- S(x,v);
            Near(x,v) :- Far(x,v), !Stop(x,v);
            Far(y,v) :- Near(x,v), E(x,y);
            Start: Chain(x,v) :- S(x,v);
            Chain(y,v) :- Chain(x,v), let y: u32 = *x + 1, !Stop(y,v);
            Fan(x,v) :- S(x,v);
            Fan(y,v) :- Fan(x,v), E(x,y);
            Used(x,v) :- Near(x,v), Chain(x,v);
        }
    }

    /// A profile in the engine's format: per relation the label of its base
    /// rule, its rounds, the rows derived and kept, and microseconds per round
    /// and for the base rule.
    fn report(rows: &[(&str, &str, u64, u64, u64, f64, f64)]) -> String {
        let mut text = String::from("phase\tsetup\t0.1\n");
        for (i, &(relation, start, rounds, derived, kept, round, base)) in rows.iter().enumerate() {
            let mut line = |phase: &str, name: &str, step: &str, us: f64, count: u64, rows: u64| {
                text += &format!(
                    "gpu_datalog_profile\tstratum={i}\tphase={phase}\trelation={name}\tstep={step}\tseconds={:.6}\tcount={count}\trows={rows}\tbasis=context_wall\n",
                    us * 1e-6
                );
            };
            line("holes", &format!("{start}@seed#0"), "", base, 2, 0);
            line(
                "holes",
                &format!("{relation}@0#1"),
                "",
                round * 0.25 * rounds as f64,
                rounds,
                0,
            );
            line(
                "admit",
                relation,
                "admit/concatenate",
                round * 0.5 * rounds as f64,
                rounds,
                derived,
            );
            line(
                "publish",
                relation,
                "append",
                round * 0.25 * rounds as f64,
                rounds,
                kept,
            );
        }
        text
    }

    fn measured() -> Run {
        Run::parse(&report(&[
            ("Near", "Near", 400, 1_000_000, 1_000_000, 100.0, 50.0),
            ("Far", "Far", 400, 1_300_000, 1_000_000, 100.0, 0.0),
            ("Chain", "Start", 1000, 2_000_000, 2_000_000, 100.0, 100.0),
            ("Fan", "Fan", 12, 40_000_000, 8_000_000, 400.0, 100.0),
        ]))
        .unwrap()
    }

    /// Run the graph of doc/pipeline.md as `cq-compile --choose` does.
    fn plan(run: Option<Rc<Run>>, pins: &[(&str, &str)]) -> (Bindings, Program) {
        let graph = include_str!("../../../../doc/pipeline.md")
            .split_once("#### Letting a run choose")
            .unwrap()
            .1
            .split_once("```text\n")
            .unwrap()
            .1
            .split_once("```")
            .unwrap()
            .0;
        let pins = pins
            .iter()
            .map(|(k, v)| (format!("s.{k}"), (*v).to_owned()))
            .collect();
        let library = crate::with_run(crate::host::compiler().unwrap(), run).unwrap();
        let tokens = quote::ToTokens::into_token_stream(program());
        let plans = library
            .search::<_, Program, _>((), graph, || Ok(tokens.clone()))
            .unwrap();
        let first = policy::anytime(plans.constrain(pins), 1, |_| Ok(true), |_| Ok(()), Ok);
        first.unwrap().incumbent.unwrap()
    }

    #[test]
    fn a_run_is_read_by_relation_even_if_its_rules_have_labels() {
        let (facts, launch) = measured().recursions(&program());
        assert_eq!(facts.len(), 4);
        assert_eq!(facts["Chain"].rounds, 1000);
        assert_eq!((facts["Far"].derived, facts["Far"].rows), (1.3e6, 1e6));
        // The cheapest round: 100 us for one relation and one rule, 4 launches.
        assert!((launch.unwrap() - 25e-6).abs() < 1e-9);
        assert!((facts["Chain"].base / (4.0 * LAUNCH_ROWS) - 1.0).abs() < 1e-3);
        // A later evaluation replaces an earlier one; two orders append twice.
        let mut twice = report(&[("Fan", "Fan", 7, 5, 5, 1.0, 1.0)]);
        twice += &report(&[("Fan", "Fan", 12, 900, 1600, 1.0, 1.0)]).replace(
            "step=append\tseconds=0.000003\tcount=12",
            "step=append\tseconds=0.000003\tcount=24",
        );
        let fan = Run::parse(&twice).unwrap().recursions(&program()).0["Fan"];
        assert_eq!((fan.rounds, fan.rows, fan.derived), (12, 800.0, 900.0));
        for bad in [
            "",
            "phase\tsetup\t1",
            "gpu_datalog_profile\tstratum=1\tphase=holes",
        ] {
            assert!(Run::parse(bad).is_err());
        }
        assert!(
            Run::parse(
                &report(&[("Fan", "Fan", 1, 1, 1, 1.0, 1.0)]).replace("rows=1\t", "rows=-1\t")
            )
            .is_err()
        );
    }

    #[test]
    fn acceleration_excludes_its_whole_loop_but_not_other_loops_or_later_runs() {
        let ordinary = report(&[
            ("Near", "Near", 400, 1_000_000, 1_000_000, 100.0, 50.0),
            ("Far", "Far", 400, 1_300_000, 1_000_000, 100.0, 0.0),
            ("Chain", "Start", 1000, 2_000_000, 2_000_000, 100.0, 100.0),
        ]).replace("stratum=1\t", "stratum=0\t");
        for phase in ["walk", "prefix"] {
            let accelerated = format!("{ordinary}gpu_datalog_profile\tstratum=0\tphase={phase}\trelation=Far\tstep=\tseconds=0.002\tcount=7\trows=0\tbasis=context_wall\n");
            let run = Rc::new(Run::parse(&accelerated).unwrap());
            let (choices, _) = plan(Some(Rc::clone(&run)), &[]);
            assert_eq!(choices["s.Near.unfold"], "keep");
            assert!(run.quotes()["s.Near.unfold"].arms.iter().all(|a| a.work.is_none()));
            assert_eq!(choices["s.Chain.steps"], "16");
            let last = Run::parse(&format!("{accelerated}gpu_datalog_begin_profile\n{ordinary}")).unwrap();
            assert_eq!(plan(Some(Rc::new(last)), &[]).0["s.Near.unfold"], "eliminate");
        }
    }

    #[test]
    fn the_first_plan_shortens_long_loops_and_leaves_short_ones() {
        let run = Rc::new(measured());
        let (chosen, planned) = plan(Some(Rc::clone(&run)), &[]);
        let expected = [
            ("Near.unfold", "eliminate"),
            ("Far.steps", "8"),
            ("Chain.steps", "16"),
            ("Fan.steps", "1"),
        ];
        assert_eq!(
            chosen,
            expected
                .map(|(k, v)| (format!("s.{k}"), v.to_owned()))
                .into()
        );
        // The same program as naming the relations by hand.
        let by_hand = unfold::rewrite(
            &program(),
            quote::quote!(Near, Far, Far, Far, Chain, Chain, Chain, Chain),
        );
        assert_eq!(planned.rules.len(), by_hand.unwrap().rules.len());
        // Every option was priced, cheapest first.
        let quotes = run.quotes();
        for quote in quotes.values() {
            let work: Vec<_> = quote.arms.iter().map(|arm| arm.work.unwrap()).collect();
            assert!(work.is_sorted(), "{quote:?}");
        }
        assert_eq!(quotes["s.Chain.steps"].arms.len(), 5);
        // Without `Near`, a round of `Far` runs both joins (1 and 1.3 million
        // rows), admits the latter, and starts from the seeds of `Near` (two
        // launches of work) in one base rule.
        let far = &quotes["s.Far.steps"].arms;
        let one = far.iter().find(|arm| arm.label == "1").unwrap();
        let expected = (400.0 * 4.0 + 2.0 + 1.0) * LAUNCH_ROWS + 2.3e6 + 1.3e6;
        assert!((one.work.unwrap() / expected - 1.0).abs() < 1e-9, "{one:?}");
        // More derivations per row make every longer stride worse.
        let fan = &quotes["s.Fan.steps"].arms;
        assert_eq!(
            fan.iter().map(|arm| &*arm.label).collect::<Vec<_>>(),
            ["1", "2", "4", "8", "16"]
        );
    }

    #[test]
    fn pins_win_and_a_choice_replays_without_its_run() {
        let run = Some(Rc::new(measured()));
        let pins = [("Chain.steps", "2"), ("Near.unfold", "keep")];
        let (chosen, planned) = plan(run, &pins);
        assert_eq!(
            (&*chosen["s.Chain.steps"], &*chosen["s.Near.unfold"]),
            ("2", "keep")
        );
        // The other relation of the loop is offered instead.
        assert_eq!(chosen["s.Far.unfold"], "eliminate");
        assert_eq!(chosen["s.Near.steps"], "8");
        let space = || Strides::discover(program(), 16, None).unwrap();
        let replayed = search("s".into(), space(), None).replay(&chosen).unwrap();
        assert_eq!(replayed.finish(), planned);
        // Without a run nothing is changed unless it is asked for.
        assert_eq!(plan(None, &[]).1, program());
        assert_eq!(
            plan(None, &[("Chain.steps", "2")]).1.rules.len(),
            program().rules.len() + 1
        );
        // A label names one rule, so a labelled step cannot become two.
        let mut labelled = program();
        labelled.labels[4] = Some(syn::parse_quote!(Tail));
        let mut space = Strides::discover(labelled, 16, None).unwrap();
        let mut sites = Vec::new();
        while let Some(decision) = space.decision().unwrap() {
            space = space.choose(&decision, &decision.arms[0].label).unwrap();
            sites.push(decision.site);
        }
        assert_eq!(sites, ["Near.unfold", "Far.unfold", "Fan.steps"]);
    }

    #[test]
    fn a_helper_met_by_another_growing_relation_has_no_price() {
        // As in Stage 1: without `Left` or `Right`, two copies of `R` meet on
        // the key `g` alone. `Step` is read alone and first, so its price is
        // known. `Behind` is read after `E`, whose rows would come in between.
        let program: Program = syn::parse_quote! {
            struct Pairs;
            relation S(x:u32,g:u32) = (seeds); relation E(x:u32,y:u32) = (edges);
            relation R(x:u32,g:u32); relation Left(c:u32,g:u32); relation Right(c:u32,g:u32,x:u32); relation Step(x:u32,g:u32); relation Behind(x:u32,g:u32);
            output R;
            R(x,g) :- S(x,g);
            R(x,g) :- Left(c,g), Right(c,g,x);
            R(x,g) :- Step(x,g);
            R(x,g) :- E(y,x), Behind(y,g);
            Left(c,g) :- R(x,g), E(x,c);
            Right(c,g,x) :- R(y,g), E(y,c), E(c,x);
            Step(y,g) :- R(x,g), E(x,y);
            Behind(y,g) :- R(x,g), E(x,y);
        };
        let rows = |name| (name, name, 400, 1000, 1000, 100.0, 1.0);
        let run = Run::parse(&report(&["R", "Left", "Right", "Step", "Behind"].map(rows))).unwrap();
        let mut space = Strides::discover(program, 16, Some(&run)).unwrap();
        let mut chosen = Vec::new();
        while let Some(decision) = space.decision().unwrap() {
            let priced = decision
                .arms
                .iter()
                .filter(|arm| arm.work.is_some())
                .count();
            chosen.push((
                decision.site.clone(),
                decision.arms[0].label.clone(),
                priced,
            ));
            space = space.choose(&decision, &decision.arms[0].label).unwrap();
        }
        let expected = [
            ("R.unfold", "keep", 1),
            ("Left.unfold", "keep", 1),
            ("Right.unfold", "keep", 1),
            ("Step.unfold", "eliminate", 2),
            ("Behind.unfold", "keep", 1),
        ];
        assert_eq!(
            chosen,
            expected.map(|(site, arm, priced)| (site.to_owned(), arm.to_owned(), priced))
        );
    }

    #[test]
    fn long_joins_and_late_calls_do_not_look_cheap() {
        // A step that reads 1000 rows per derived one: its join time shows it.
        let program: Program = syn::parse_quote! {
            struct Wide;
            relation S(x:u32) = (seeds); relation E(x:u32,z:u32) = (edges); relation T(z:u32,y:u32) = (tests);
            relation R(x:u32); relation Late(x:u32);
            output R, Late;
            R(x) :- S(x);
            R(y) :- R(x), E(x,z), T(z,y);
            Late(x) :- S(x);
            Late(y) :- E(x,y), Late(x);
        };
        let text = report(&[
            ("R", "R", 200, 1_000_000, 1_000_000, 100.0, 1.0),
            ("Late", "Late", 200, 1000, 1000, 100.0, 1.0),
        ]);
        let strides = |text: &str| {
            let run = Run::parse(text).unwrap();
            let mut space = Strides::discover(program.clone(), 16, Some(&run)).unwrap();
            let mut chosen = Vec::new();
            while let Some(decision) = space.decision().unwrap() {
                let arm = &decision.arms[0];
                chosen.push((decision.site.clone(), arm.label.clone(), arm.work.is_some()));
                space = space.choose(&decision, &arm.label).unwrap();
            }
            chosen
        };
        let late = ("Late.steps".to_owned(), "1".to_owned(), false);
        assert_eq!(
            strides(&text),
            [("R.steps".to_owned(), "16".to_owned(), true), late.clone()]
        );
        // The same rows, but 100 ms of joins instead of 5.
        let join = "step=\tseconds=0.005000\tcount=200";
        assert_eq!(text.matches(join).count(), 2);
        let slow = text.replacen(join, "step=\tseconds=0.100000\tcount=200", 1);
        assert_eq!(
            strides(&slow),
            [("R.steps".to_owned(), "1".to_owned(), true), late]
        );
    }
}
