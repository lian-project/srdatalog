//! Static advice uses the same authored grammar and pre-Storage compiler entry.
//! This module prints recorded selections; it never chooses an order.
use cq_cost_model::{AdmissionHint, AdmissionOwner, AdviceReport, Candidate, Decision, FixedAdmission, IndexDemand, IndexVersion};
use cq_cost_model::record::{self, CheckedIr, Origin, PlannerInput, Result};
use cq_cost_model::variables::Planner;
use cq_datalog_seminaive::{Difference, OrderAtom, RulePlan};
use cq_lang_datalog_round as round;
use round::seminaive::strata;
use cq_syntax::symbol_name;
use quote::{ToTokens, quote};
use std::{cell::{OnceCell, RefCell}, collections::{BTreeMap, BTreeSet}, rc::Rc};
use syn::{Token, parse::{Parse, ParseStream}};

fn error(message: impl Into<String>) -> record::ExportError { record::ExportError(message.into()) }

/// Outer directive transport; the RulePlan body parser is shared with macros.
#[derive(Clone, Debug)]
pub struct AdviceList(pub Vec<RulePlan>);
impl Parse for AdviceList {
    fn parse(input: ParseStream<'_>) -> syn::Result<Self> {
        let mut plans = Vec::new();
        while !input.is_empty() {
            let name: syn::Ident = input.parse()?;
            if name != "plan" { return Err(syn::Error::new_spanned(name, "expected plan(...) advice")); }
            let body;
            syn::parenthesized!(body in input);
            plans.push(body.parse()?);
            input.parse::<Token![;]>()?;
        }
        Ok(Self(plans))
    }
}
impl ToTokens for AdviceList {
    fn to_tokens(&self, tokens: &mut proc_macro2::TokenStream) {
        for plan in &self.0 { tokens.extend(quote!(plan(#plan);)); }
    }
}
/// The selector of the occurrence at `position` of `query`. Advice names
/// authored relations and clauses, and Seminaive resolves it on the bodies
/// with DL-Specialize erased: where the rule reads a view, `authored` is its
/// erased body and the selector names the authored clause that became
/// `position`.
pub(super) fn selector(query: &round::cq::Query, authored: Option<&round::cq::Query>, position: usize) -> Result<OrderAtom> {
    let (body, position) = match authored {
        Some(authored) => (authored, strata::source::views::clause_map(authored, query).iter().position(|&target| target == Some(position))
            .ok_or_else(|| error("advice selector has no authored clause"))?),
        None => (query, position),
    };
    let Some(round::cq::BodyItem::Positive { atom }) = body.body.iter().nth(position) else {
        return Err(error("advice selector has no original positive source occurrence"));
    };
    Ok(OrderAtom { relation: atom.relation.clone(), occurrence: Some(position), columns: None })
}
/// The program with DL-Specialize erased, where a rule reads a view.
pub(super) fn erased(program: &round::Program) -> Result<Option<strata::Program>> {
    let specialized = &program.storage.seminaive.strata;
    Ok(if specialized.source.specialized() { Some(strata::views::erase(specialized)?) } else { None })
}
/// A valuation as authored selectors. An atom order names each reorderable
/// occurrence once; otherwise every read of one is named in step order, a
/// lookup or bind with the source variables it retains.
fn selectors(query: &round::cq::Query, authored: Option<&round::cq::Query>, plan: &Candidate) -> Result<Vec<OrderAtom>> {
    if plan.is_atom_order() {
        return plan.order.iter().map(|&position| selector(query, authored, position)).collect();
    }
    let mut order = Vec::new();
    for read in plan.steps.iter().filter_map(|step| step.read.as_ref()) {
        if !plan.order.contains(&read.source_occurrence) { continue; }
        let mut atom = selector(query, authored, read.source_occurrence)?;
        if read.partial {
            let Some(round::cq::BodyItem::Positive { atom: source }) = query.body.iter().nth(read.source_occurrence) else {
                return Err(error("advice selector has no original positive source occurrence"));
            };
            atom.columns = Some(read.columns.iter().filter(|column| column.variable.is_some()).map(|column| {
                source.args.iter().nth(column.source_column).and_then(cq_syntax::rust::variable).cloned()
                    .ok_or_else(|| error("a retained column is not a variable of its source occurrence"))
            }).collect::<Result<Vec<_>>>()?);
        }
        order.push(atom);
    }
    Ok(order)
}
pub(super) fn prefix(query: &round::cq::Query) -> std::ops::Range<usize> {
    let first = query.body.iter().position(|i| matches!(i, round::cq::BodyItem::Positive { .. })).unwrap_or(query.body.len());
    first..first + query.body.iter().skip(first).take_while(|i| matches!(i, round::cq::BodyItem::Positive { .. })).count()
}

fn check_report(input: &PlannerInput, report: &AdviceReport) -> Result<()> {
    if report.input_hash != input.input_hash || report.identity != input.identity
        || report.holes.len() != input.holes.len()
    {
        return Err(error("static advice belongs to a different checked compiler input"));
    }
    let mut seen = BTreeSet::new();
    for choice in &report.holes {
        let original = input.holes.get(choice.hole).ok_or_else(|| error("advice references an absent hole"))?;
        if !seen.insert(choice.hole) || choice.origin != original.origin
            || choice.candidates.get(choice.selected).is_none()
        {
            return Err(error("advice hole identity, coverage or selected candidate is invalid"));
        }
        // Only a rule variant's or a CQ's order is advice. Fork records no
        // Seminaive planning for a key hole or a view hole (DL-ViewHole):
        // its single scan has no directive that could adopt another order.
        if choice.decision == Decision::Changed && matches!(choice.origin, Origin::NegativeKey { .. } | Origin::View { .. }) {
            return Err(error(format!("hole {} {:?} has a fixed plan and cannot change", choice.hole, choice.origin)));
        }
    }
    Ok(())
}

fn expected_admission(program: &round::Program, origin: &Origin) -> Result<FixedAdmission> {
    let Origin::Rule { variant, admission, .. } = origin else {
        return Err(error("only a rule variant has an admission owner"));
    };
    let source = &program.storage.seminaive.strata.source;
    let variant_record = program.storage.seminaive.variants.get(*variant)
        .ok_or_else(|| error("admission constraint references an absent variant"))?;
    let owner = match admission.as_str() {
        "admit" => AdmissionOwner::Admit,
        "in_plan" => AdmissionOwner::InPlan,
        _ => return Err(error("admission constraint has no checked input owner")),
    };
    let hint = match variant_record.difference {
        Some(Difference::AtMerge) => AdmissionHint::Admit {},
        Some(Difference::At(level)) => AdmissionHint::At { level },
        None if owner == AdmissionOwner::Admit => AdmissionHint::Admit {},
        None => {
            // The original automatic InPlan fact proves the head is available
            // before a later positive read. Naming the complete positive level
            // is a checked ready boundary for every prefix permutation; I2
            // still drains the committed filter at its earliest actual binding.
            // DL-ViewGuard: a zero-column view occurrence is a guard, not a read.
            let level = source.rules[variant_record.rule].body.iter()
                .filter(|item| matches!(item, round::cq::BodyItem::Positive { atom } if !source.guard(&atom.relation))).count();
            if level == 0 { return Err(error("InPlan owner has no positive ready level")); }
            AdmissionHint::At { level }
        }
    };
    if (owner == AdmissionOwner::Admit) != matches!(hint, AdmissionHint::Admit {}) {
        return Err(error("recorded difference advice disagrees with the hole's admission owner"));
    }
    Ok(FixedAdmission {
        held_fixed: true, owner, hint, source_variant: *variant,
        alternative_owner: "not compared: a different owner may be cheaper, but is not a static-order choice".into(),
    })
}

/// Produce an explicit constraint by copying the checked owner, never by
/// selecting a cheaper alternative owner. This runs before text emission.
/// `program` is the input's recorded Round, parsed; `None` for a CQ.
pub(crate) fn record_admission_constraints(input: &PlannerInput, program: Option<&round::Program>, report: &mut AdviceReport) -> Result<()> {
    check_report(input, report)?;
    let Some(program) = program else { return Ok(()); };
    if !report.holes.iter().any(|hole| hole.decision == Decision::Changed) { return Ok(()); }
    for choice in &mut report.holes {
        if choice.decision == Decision::Changed && matches!(choice.origin, Origin::Rule { .. }) {
            choice.admission = Some(expected_admission(program, &choice.origin)?);
            choice.citations.insert(format!("compiler:hole:{}:admission-held-fixed", choice.hole));
        }
    }
    Ok(())
}

fn check_constraints(program: &round::Program, report: &AdviceReport) -> Result<()> {
    for choice in &report.holes {
        let expected = if choice.decision == Decision::Changed && matches!(choice.origin, Origin::Rule { .. }) {
            Some(expected_admission(program, &choice.origin)?)
        } else { None };
        if choice.admission != expected {
            return Err(error(format!("hole {} admission constraint does not preserve its recorded owner/ready level", choice.hole)));
        }
    }
    Ok(())
}

/// Independently verify the admission constraints without replaying cost choice.
pub fn check_admission_constraints(input: &PlannerInput, report: &AdviceReport) -> Result<()> {
    let program = crate::export::validate(input)?;
    check_report(input, report)?;
    match program {
        Some(program) => check_constraints(&program, report),
        None if report.holes.iter().all(|hole| hole.admission.is_none()) => Ok(()),
        None => Err(error("CQ advice cannot invent a Datalog admission owner")),
    }
}

fn difference(hint: AdmissionHint) -> Difference {
    match hint { AdmissionHint::Admit {} => Difference::AtMerge, AdmissionHint::At { level } => Difference::At(level) }
}

/// Preserve all existing authored phase/site/admission directives while replacing
/// only selected whole-occurrence orders. The result is a complete replacement
/// directive set, not something to append beside conflicting old advice.
pub fn datalog_plans(input: &PlannerInput, report: &AdviceReport) -> Result<Vec<RulePlan>> {
    datalog_plans_checked(input, &checked_round(input)?, report)
}

/// The directive of one variant: a selected valuation with its admission
/// constraint, or else the variant's own authored directives, if any.
fn variant_plan(program: &round::Program, erased: Option<&strata::Program>, index: usize, replacement: Option<(&Candidate, Option<Difference>)>) -> Result<Option<RulePlan>> {
    let source = &program.storage.seminaive.strata.source;
    let variant = &program.storage.seminaive.variants[index];
    // DL-RejoinPayload pins the generated trace, not an authored plan.
    // Recreate it through the rewrite; an order would disable the rewrite.
    if variant.rejoin_payload {
        return match replacement {
            None => Ok(None),
            Some(_) => Err(error("cannot replace a split delta valuation with source order advice")),
        };
    }
    if replacement.is_none() && !variant.authored && variant.difference.is_none() { return Ok(None); }
    let label = source.labels[variant.rule].clone().map(syn::Member::Named)
        .unwrap_or_else(|| syn::Member::Unnamed(syn::Index::from(variant.rule)));
    if source.invariants.iter().any(|entry| entry.rule == variant.rule) {
        return Err(error("authored advice cannot replace an invariant-hoisted rule"));
    }
    let query = &source.rules[variant.rule];
    let authored = erased.map(|erased| &erased.source.rules[variant.rule]);
    let mut order = Vec::new();
    if let Some((plan, _)) = replacement {
        // The valuation owns lookup and bind phases; intersection sites
        // are a Physical decision this tool does not cost.
        if !variant.min_driven.is_empty() {
            return Err(error("cost advice cannot discard authored intersection decisions"));
        }
        order = selectors(query, authored, plan)?;
    } else if !variant.steps.is_empty() {
        for step in &variant.steps {
            let mut atom = selector(query, authored, step.occurrence)?;
            atom.columns = step.columns.clone();
            order.push(atom);
        }
    } else if variant.authored {
        // Replaying only the prefix would drop every read moved across
        // a guard. Conversely, naming the suffix of a prefix-only plan
        // would invoke crossing and could move a ready guard earlier.
        let allowed = prefix(query);
        let crossed = variant.order.iter().enumerate().any(|(i, &p)| i != p && !allowed.contains(&i));
        for &position in &variant.order {
            if (crossed || allowed.contains(&position))
                && matches!(query.body[position], round::cq::BodyItem::Positive { .. })
            {
                order.push(selector(query, authored, position)?);
            }
        }
    }
    let min_driven = variant.min_driven.iter().map(|site| site.iter().map(|&position| selector(query, authored, position)).collect())
        .collect::<Result<Vec<Vec<_>>>>()?;
    Ok(Some(RulePlan {
        rule: label, delta: variant.delta.map(|position| selector(query, authored, position)).transpose()?,
        order, min_driven, difference: replacement.map_or(variant.difference, |(_, difference)| difference),
    }))
}

/// The recorded Round program of a Datalog input.
fn checked_round(input: &PlannerInput) -> Result<round::Program> {
    crate::export::validate(input)?.ok_or_else(|| error("Datalog advice needs a recorded Round"))
}

pub(crate) fn recorded(input: &PlannerInput) -> Result<round::Program> {
    let CheckedIr::Datalog { round: recorded, .. } = &input.checked_ir else { return Err(error("Datalog advice needs a recorded Round")); };
    Ok(syn::parse_str(recorded)?)
}

/// `check` of every item, each alone, in the items' order: on threads, each
/// with its own parse of the recorded program (a parsed program stays on
/// its thread), parsed once per thread.
pub(crate) fn each_alone<T: Sync, R: Send>(input: &PlannerInput, items: &[T], check: impl Fn(&round::Program, &T) -> Result<R> + Sync) -> Result<Vec<R>> {
    let next = std::sync::atomic::AtomicUsize::new(0);
    let threads = std::thread::available_parallelism().map_or(1, usize::from).min(items.len());
    let mut done = std::thread::scope(|scope| {
        let workers: Vec<_> = (0..threads).map(|_| scope.spawn(|| -> Result<Vec<(usize, R)>> {
            let program = recorded(input)?;
            let mut done = Vec::new();
            loop {
                let at = next.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                let Some(item) = items.get(at) else { break };
                done.push((at, check(&program, item)?));
            }
            Ok(done)
        })).collect();
        workers.into_iter().map(|worker| worker.join().expect("an advice check panicked")).collect::<Result<Vec<_>>>()
    })?.into_iter().flatten().collect::<Vec<_>>();
    done.sort_by_key(|(at, _)| *at);
    Ok(done.into_iter().map(|(_, result)| result).collect())
}

/// The directives of every variant: `replace` names the valuation the hole
/// of a variant adopts, if any.
fn plans_with<'a>(input: &PlannerInput, program: &round::Program, replace: impl Fn(usize) -> Result<Option<(&'a Candidate, Option<Difference>)>>) -> Result<Vec<RulePlan>> {
    let holes = input.holes.iter().enumerate().filter_map(|(at, hole)| match hole.origin {
        Origin::Rule { variant, .. } => Some((variant, at)), _ => None,
    }).collect::<BTreeMap<_, _>>();
    let erased = erased(program)?;
    let mut plans = Vec::new();
    for index in 0..program.storage.seminaive.variants.len() {
        let hole = *holes.get(&index).ok_or_else(|| error("the checked input lost a Seminaive variant"))?;
        plans.extend(variant_plan(program, erased.as_ref(), index, replace(hole)?)?);
    }
    Ok(plans)
}

fn datalog_plans_checked(input: &PlannerInput, program: &round::Program, report: &AdviceReport) -> Result<Vec<RulePlan>> {
    check_report(input, report)?;
    check_constraints(program, report)?;
    let choices = report.holes.iter().map(|choice| (choice.hole, choice)).collect::<BTreeMap<_, _>>();
    plans_with(input, program, |hole| {
        let choice = choices[&hole];
        if choice.decision != Decision::Changed { return Ok(None); }
        let admission = choice.admission.as_ref().ok_or_else(|| error("changed variant lacks its fixed admission constraint"))?;
        Ok(Some((&choice.candidates[choice.selected].plan, Some(difference(admission.hint)))))
    })
}

/// The directives that adopt the `chosen` valuations (by hole), each with
/// its variant's fixed admission constraint, every other variant keeping
/// its own directives, compiled through production: for valuations planned
/// outside a report. The caller has checked the input and parsed `program`
/// from it.
pub(crate) fn compile_plans_for(input: &PlannerInput, program: &round::Program, chosen: &BTreeMap<usize, &Candidate>) -> Result<Vec<RulePlan>> {
    let plans = plans_with(input, program, |hole| match chosen.get(&hole) {
        Some(plan) => Ok(Some((*plan, Some(difference(expected_admission(program, &input.holes[hole].origin)?.hint))))),
        None => Ok(None),
    })?;
    compile_datalog_advice_checked(program, &plans)?;
    Ok(plans)
}

/// Whether production provisions the reads of a sub-atom valuation when it
/// replaces the directives of `hole`'s variant: the advice must pass the
/// production checkers and Storage must hold every index the valuation
/// demands. `Err` names the gap; nothing is adopted on the tool's word alone.
/// A CQ hole has no Storage and is realized by its adopting target.
pub(crate) fn provisioned(program: &round::Program, hole: &record::Hole, plan: &Candidate) -> Result<std::result::Result<(), String>> {
    let Origin::Rule { variant: target, .. } = &hole.origin else { return Ok(Ok(())) };
    let erased = erased(program)?;
    let mut plans = Vec::new();
    for index in 0..program.storage.seminaive.variants.len() {
        // The directive the report would emit: the valuation with its variant's fixed admission constraint.
        let replacement = if index == *target { Some((plan, Some(difference(expected_admission(program, &hole.origin)?.hint)))) } else { None };
        match variant_plan(program, erased.as_ref(), index, replacement) {
            Ok(directive) => plans.extend(directive),
            Err(gap) if index == *target => return Ok(Err(gap.0)),
            Err(other) => return Err(other),
        }
    }
    let planned = match compile_datalog_advice_checked(program, &plans) {
        Ok(planned) => planned,
        Err(rejection) => return Ok(Err(format!("production rejects its reads: {}", rejection.0))),
    };
    let actual = demanded(&planned);
    Ok(match plan.demands.iter().find(|demand| !actual.contains(*demand)) {
        Some(demand) => Err(format!("Storage provisions no index on {} {:?} {:?} for step advice", demand.logical_relation, demand.version, demand.key)),
        None => Ok(()),
    })
}

/// The recorded factorization is a separate pass argument, not a RulePlan.
/// Use explicit variant IDs: rerunning "all eligible" after a change to
/// another rule could introduce a new split. Device decisions can replace
/// the ordinary roots, never the split trace itself.
pub(super) fn replay_packet(
    inc: &round::seminaive::Program, plans: &[RulePlan], factors: Option<&[usize]>,
) -> proc_macro2::TokenStream {
    let mut packet = cq_datalog_configuration::passes::seminaive_packet(inc.driver, plans);
    let mut ids = proc_macro2::TokenStream::new();
    let mut rejoin = false;
    let mut add = |i: usize| {
        if !ids.is_empty() { ids.extend(quote!(,)); }
        syn::Index::from(i).to_tokens(&mut ids);
        rejoin |= inc.variants[i].rejoin_payload;
    };
    if let Some(selected) = factors {
        for &i in selected { add(i); }
    } else {
        for (i, variant) in inc.variants.iter().enumerate() {
            if variant.factorize_delta { add(i); }
        }
    }
    if !ids.is_empty() {
        let mode = rejoin.then(|| quote!(rejoin_payload,));
        packet.extend(quote!(factorize_deltas(#mode #ids);));
    }
    packet
}

/// Compile advice as production does, using the recorded logical driver and
/// shared production checkers. This receipt does not claim GPU/custom physical
/// pipeline realization; those front ends consume the same directives on adoption.
pub fn compile_datalog_advice(input: &PlannerInput, plans: &[RulePlan]) -> Result<round::Program> {
    compile_datalog_advice_checked(&checked_round(input)?, plans)
}

/// Reconstruct the common logical program, then ask the linked provider
/// to check its physical realization before changing any orders.
#[cfg(feature = "providers")]
pub(super) fn check_incumbent(
    input: &PlannerInput,
    production: Option<&Production>,
    check: impl FnOnce(&round::Program, &round::Program) -> Result<()>,
) -> Result<()> {
    const REJECT: &str = "cannot replay the compiler graph incumbent exactly; use direct graph emission";
    // Incumbent is constructed only after validating indices and erasure.
    if !matches!(input.checked_ir, CheckedIr::Datalog { source_form: record::SourceForm::Authored, .. }) {
        return Err(error(format!("{REJECT} (missing authored source)")));
    }
    let production = production.ok_or_else(|| error("Datalog advice needs a recorded Round"))?;
    let original = &production.original;
    let compiled = plans_with(input, original, |_| Ok(None))
        .and_then(|plans| production.compile(plans))
        .map_err(|reason| error(format!("{REJECT} ({reason})")))?;
    check(original, &compiled.planned)
        .and_then(|()| {
            // A Round specifies invocations, not their results. A consumed
            // VO can be well formed without being produced by that queue.
            for (id, hole) in original.holes.iter().enumerate() {
                let (_, actual) = replay_valuation(hole)?;
                if actual.to_token_stream().to_string() != input.holes[id].checked_vo {
                    return Err(error(format!("hole {id}: recorded valuation differs from macro replay")));
                }
            }
            Ok(())
        })
        .map_err(|reason| error(format!("{REJECT} ({reason})")))
}

fn plan_options(hole: &round::Hole) -> Result<cq_planning::PlanOptions> {
    let pipeline = hole.invocation_pipeline()?;
    let at = hole.plan.ok_or_else(|| error("advised hole lacks its planning invocation"))?;
    Ok(syn::parse2(pipeline.passes[at].arguments.clone())?)
}

/// The emitted source may omit the planning attachment. A pin must
/// survive this boundary even when the evidence-aware CQ planner chose
/// a legal valuation that the ordinary prefix would not reconstruct.
pub(super) fn replay_valuation(hole: &round::Hole) -> Result<(round::cq::Program, cq_lang_vo::Program)> {
    let options = plan_options(hole)?;
    let mut bare;
    let source = if hole.cq.declared_evidence.is_some() && options.order.is_none() {
        bare = hole.cq.clone();
        bare.declared_evidence = None;
        &bare
    } else {
        &hole.cq
    };
    Ok(cq_planning::prefix_valuation(source, &options)?)
}

/// The default `datalog!` pipeline with `plans` as the seminaive `plan(..)`
/// arguments, run by `compile_round` from the authored program: the recorded
/// source with its views and hoisted invariants erased (CK-DL-Specialize),
/// under the recorded driver, hoisting again where the recorded source did.
fn compile_datalog_advice_checked(original: &round::Program, plans: &[RulePlan]) -> Result<round::Program> {
    use cq_datalog_configuration::passes;
    let inc = &original.storage.seminaive;
    let (authored, specialization) = passes::replay_specialization(&inc.strata)?;
    let mut datalog = cq_datalog_configuration::DatalogConfiguration::default();
    if !specialization.is_empty() {
        datalog.specialize = Some(cq_stage::Invocation {
            path: syn::parse_quote!(::cq_datalog::passes::specialize),
            arguments: specialization,
        });
    }
    datalog.seminaive = Some(cq_stage::Invocation {
        path: syn::parse_quote!(::cq_datalog::passes::seminaive),
        arguments: replay_packet(inc, plans, None),
    });
    let pipeline = datalog.resolve_entry(!inc.strata.source.invariants.is_empty())?;
    let planned = cq_datalog_configuration::compile_round(&pipeline, authored.to_token_stream())?;
    for (old, new) in inc.variants.iter().zip(&planned.storage.seminaive.variants) {
        if (old.rejoin_payload || new.rejoin_payload) && old != new {
            return Err(error("advice changed the recorded split delta trace"));
        }
    }
    for hole in &planned.holes {
        let (normal, plan) = cq_planning::prefix_valuation(&hole.cq, &plan_options(hole)?)?;
        cq_lang_vo::contract::check(&normal, &plan)?;
    }
    Ok(planned)
}

fn demanded(program: &round::Program) -> BTreeSet<IndexDemand> {
    let source = &program.storage.seminaive.strata.source;
    let mut result = BTreeSet::new();
    for (version, layouts) in [(IndexVersion::Full, &program.context.layouts), (IndexVersion::Delta, &program.context.delta_layouts)] {
        for layout in layouts {
            let mut key = layout.columns[..layout.key].to_vec(); key.sort_unstable();
            result.insert(IndexDemand { logical_relation: symbol_name(&source.declarations[layout.relation].name), version, key });
        }
    }
    result
}

fn check_compiled(report: &AdviceReport, planned: &round::Program, actual: &BTreeSet<IndexDemand>) -> Result<()> {
    for hole in &report.holes {
        if let Some(constraint) = &hole.admission {
            let actual_owner = planned.context.strata.iter().flat_map(|s| s.seeds.iter().chain(&s.steps))
                .find(|rule| rule.variant == constraint.source_variant)
                .ok_or_else(|| error("advised program lost a constrained variant"))?.known;
            let expected_owner = match constraint.owner {
                AdmissionOwner::Admit => round::Admission::Admit,
                AdmissionOwner::InPlan => round::Admission::InPlan,
            };
            if actual_owner != expected_owner {
                return Err(error("compiled admission owner differs from the costed hole's fixed constraint"));
            }
        }
        // Only advice is checked: an unchanged hole keeps what production
        // already compiled, whatever the tool predicted for its demands.
        if hole.decision != Decision::Changed { continue; }
        for demand in &hole.candidates[hole.selected].plan.demands {
            if !actual.contains(demand) {
                return Err(error(format!("hole {} {:?}: advised Storage does not realize recorded candidate demand {demand:?}", hole.hole, hole.origin)));
            }
        }
    }
    Ok(())
}

/// Check adopted directives against the costed hole constraints before compiling.
/// Removing/changing a difference constraint cannot silently select another owner.
pub fn check_datalog_advice(input: &PlannerInput, report: &AdviceReport, plans: &[RulePlan]) -> Result<round::Program> {
    let program = checked_round(input)?;
    let expected = datalog_plans_checked(input, &program, report)?;
    if plans != expected {
        return Err(error("adopted advice differs from the recorded orders or fixed admission constraints"));
    }
    let planned = compile_datalog_advice_checked(&program, plans)?;
    check_compiled(report, &planned, &demanded(&planned))?;
    Ok(planned)
}

/// ProductionMemo.factorization: the compiler below a validated recording
/// takes exactly the ordered RulePlans. No policy, prices or paid indexes.
pub(super) struct Production {
    pub(super) original: Rc<round::Program>,
    last: RefCell<Option<Rc<Compiled>>>,
}

pub(super) struct Compiled {
    pub(super) orders: Vec<RulePlan>,
    pub(super) planned: round::Program,
    provisions: OnceCell<BTreeSet<IndexDemand>>,
}

impl Compiled {
    pub(super) fn provisions(&self) -> &BTreeSet<IndexDemand> {
        self.provisions.get_or_init(|| demanded(&self.planned))
    }
}

impl Production {
    pub(super) fn new(original: round::Program) -> Self {
        Self { original: Rc::new(original), last: RefCell::new(None) }
    }

    fn compile(&self, orders: Vec<RulePlan>) -> Result<Rc<Compiled>> {
        // ProductionMemo.lookup/replace: release the old Round on a miss
        // before constructing its successor. A rejected build leaves no hit.
        let mut slot = self.last.borrow_mut();
        if let Some(hit) = slot.as_ref().filter(|hit| hit.orders == orders) {
            return Ok(Rc::clone(hit));
        }
        *slot = None;
        let planned = compile_datalog_advice_checked(&self.original, &orders)?;
        let compiled = Rc::new(Compiled { orders, planned, provisions: OnceCell::new() });
        *slot = Some(Rc::clone(&compiled));
        Ok(compiled)
    }

    pub(super) fn compile_report(&self, input: &PlannerInput, report: &AdviceReport)
        -> Result<std::result::Result<Rc<Compiled>, String>>
    {
        // Each report must independently pass the admission and transport
        // checks. A hit is not evidence that this report can use the layouts.
        let plans = datalog_plans_checked(input, &self.original, report)?;
        let reparsed: AdviceList = syn::parse2(AdviceList(plans).to_token_stream())?;
        Ok(self.compile(reparsed.0)
            .map_err(|rejection| format!("production rejects its reads: {}", rejection.0)))
    }
}

#[test]
fn compilation_distinguishes_read_phases_and_preserves_live_winners() {
    let input = crate::export::compile_datalog(
        "struct Join;
         relation R(x:i64,y:i64) = (r);
         relation S(y:i64,z:i64) = (s);
         relation Out(x:i64,z:i64);
         output Out;
         Seed: Out(*x,*z) :- R(x,y), S(y,z);",
        record::Configuration {
            compiler_hash: record::sha256("production memo"),
            target: record::Target::Cpu,
            invocation: "join".into(),
        },
    ).unwrap();
    let record = super::Recording::new(&input);
    let production = record.validate().unwrap().unwrap();
    let build = |text: &str| production.compile(vec![syn::parse_str(text).unwrap()]);
    let forward = "Seed, order(R@0,S@1)";
    let winner = build(forward).unwrap();
    assert!(Rc::ptr_eq(&winner, &build(forward).unwrap()));
    // Same first reads, but the partial lookup names no real column.
    assert!(build("Seed, order(R@0,S@1(absent),S@1)").is_err());
    let restored = build(forward).unwrap();
    assert!(!Rc::ptr_eq(&winner, &restored));
    assert_eq!(winner.planned, restored.planned);
    let reverse = build("Seed, order(S@1,R@0)").unwrap();
    assert_eq!(reverse.planned.storage.seminaive.variants[0].order, [1, 0]);
    assert_eq!(winner.planned.storage.seminaive.variants[0].order, [0, 1]);
    assert_ne!(reverse.provisions(), winner.provisions());
}

/// The advice text of a report, with the compilation of its Datalog advice.
pub(super) fn render(input: &PlannerInput, report: &AdviceReport, compiled: Option<&Compiled>) -> Result<(String, String)> {
    check_report(input, report)?;
    let mut text = format!("// static advice; dataset {}\n// input {}; evidence {}; target {}\n", report.dataset_hash, report.input_hash, report.evidence_hash, report.target);
    for fact in [&report.target_constants.build_per_row_h, &report.target_constants.merge_per_row_m].into_iter()
        .chain(&report.target_constants.index_per_group_g).chain(&report.target_constants.scan_per_row_s) {
        text.push_str(&format!("// declared unit cost {}: {:?}; provenance {}\n",
            fact.id.escape_debug(), fact.value, fact.provenance.method.escape_debug()));
    }
    for hole in &report.holes {
        text.push_str(&format!("// hole {} {:?}: {}; candidates={}\n", hole.hole, hole.decision, hole.reason.escape_debug(), hole.candidates.len()));
        if !hole.citations.is_empty() {
            text.push_str("// citations: "); text.push_str(&hole.citations.iter().map(|id| id.escape_debug().to_string()).collect::<Vec<_>>().join(", ")); text.push('\n');
        }
        if let Some(admission) = &hole.admission {
            text.push_str(&format!("// admission held fixed: {:?}; hint {:?}; {}\n",
                admission.owner, admission.hint, admission.alternative_owner.escape_debug()));
        }
    }
    match &input.checked_ir {
        CheckedIr::Cq {} => {
            let choice = report.holes.first().ok_or_else(|| error("CQ report lacks its hole"))?;
            if choice.decision == Decision::Changed {
                let source: round::cq::Program = syn::parse_str(&input.source)?;
                let selectors = selectors(&source.query, None, &choice.candidates[choice.selected].plan)?;
                let selected = selectors.iter().map(|atom| {
                    let relation = &atom.relation;
                    let position = syn::Index::from(atom.occurrence.expect("positional selector"));
                    let columns = atom.columns.as_ref().map(|columns| quote!((#(#columns),*)));
                    quote!(#relation @ #position #columns)
                }).collect::<Vec<_>>();
                let options = cq_planning::PlanOptions { order: Some(selectors), ..Default::default() };
                let (normal, planned) = cq_planning::prefix_valuation(&source, &options)?;
                cq_lang_vo::contract::check(&normal, &planned)?;
                text.push_str(&quote!(plan(order(#(#selected),*));).to_string()); text.push('\n');
            }
            Ok((text, "shared production CQ planning and VO-Order; target realization required on adoption".into()))
        }
        CheckedIr::Datalog { .. } => {
            let compiled = compiled.ok_or_else(|| error("Datalog advice is rendered from its compilation"))?;
            check_compiled(report, &compiled.planned, compiled.provisions())?;
            text.push_str("// Complete replacement for existing authored directives; never append duplicate rule/variant advice.\n");
            for plan in &compiled.orders { text.push_str(&quote!(plan(#plan);).to_string()); text.push('\n'); }
            Ok((text, "production Source/Seminaive/Storage/Fork/CQ/VO-Order with recorded driver; target-specific realization required on adoption".into()))
        }
    }
}

/// PS-Advise: the directives production accepts for a program's planned
/// holes, and the holes whose plan it rejects, each with the reason.
pub struct Advised {
    pub plans: Vec<RulePlan>,
    pub adopted: Vec<usize>,
    pub rejected: Vec<(usize, String)>,
}

/// PS-Advise: decide every rule hole for a target and adopt its orders.
pub fn advise(planner: &Planner<'_>, target: &str) -> Result<Advised> {
    let planned = planner.decide(target)?.into_iter().enumerate()
        .filter_map(|(hole, decided)| decided.map(|decided| (hole, decided.order.candidate))).collect();
    adopt(planner.input(), &planned)
}

/// Compile valuations (by hole) as advice through production. Where
/// production rejects them together, each is compiled alone and the
/// rejected ones keep their variant's own directives.
pub fn adopt(input: &PlannerInput, valuations: &BTreeMap<usize, Candidate>) -> Result<Advised> {
    let program = checked_round(input)?;
    let mut chosen: BTreeMap<usize, &Candidate> = valuations.iter().map(|(hole, candidate)| (*hole, candidate)).collect();
    let mut rejected = Vec::new();
    let plans = match compile_plans_for(input, &program, &chosen) {
        Ok(plans) => plans,
        Err(_) => {
            let holes: Vec<usize> = chosen.keys().copied().collect();
            let alone = each_alone(input, &holes, |program, &hole|
                Ok(compile_plans_for(input, program, &BTreeMap::from([(hole, chosen[&hole])])).err()))?;
            rejected = holes.iter().zip(alone).filter_map(|(&hole, reason)| Some((hole, reason?.0))).collect();
            for (hole, _) in &rejected { chosen.remove(hole); }
            compile_plans_for(input, &program, &chosen)?
        }
    };
    Ok(Advised { plans, adopted: chosen.keys().copied().collect(), rejected })
}
