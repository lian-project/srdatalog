//! Versioned, deterministic input for an external planner.
//!
//! Canonical compiler-language text is authoritative, including all opaque
//! expressions, premises, reductions and invocation queues. JSON projections
//! are checked against that text, not against a replay of the scheduler.
use cq_lang_cq as cq;
use cq_lang_datalog_round as round;
use cq_lang_vo as vo;
use cq_syntax::symbol_name;
use quote::ToTokens;
use std::collections::BTreeSet;
use cq_cost_model::record::*;

fn require(condition: bool, message: &str) -> Result<()> {
    if condition { Ok(()) } else { Err(ExportError(message.into())) }
}
fn text(value: &(impl ToTokens + ?Sized)) -> String { value.to_token_stream().to_string() }
thread_local! {
    // A program repeats one evidence document in every hole: the last
    // document checked and serialized on this thread is kept.
    static CANONICAL: std::cell::RefCell<Option<(std::sync::Arc<cq_evidence::DatasetEvidence>, String)>> = const { std::cell::RefCell::new(None) };
}
fn canonical(document: &std::sync::Arc<cq_evidence::DatasetEvidence>) -> Result<String> {
    if let Some(json) = CANONICAL.with(|last| last.borrow().as_ref().filter(|(held, _)| std::sync::Arc::ptr_eq(held, document)).map(|(_, json)| json.clone())) {
        return Ok(json);
    }
    let json = document.canonical_json().map_err(|e| ExportError(e.to_string()))?;
    CANONICAL.with(|last| *last.borrow_mut() = Some((std::sync::Arc::clone(document), json.clone())));
    Ok(json)
}

fn evidence(record: Option<&cq_syntax::declared_evidence::DeclaredEvidence>) -> Result<Option<Evidence>> {
    record.map(|record| Ok(Evidence {
        canonical_json: canonical(&record.document)?,
        attachment_ir: text(record),
        bindings: record.bindings.iter().map(|binding| EvidenceBinding {
            input_relation: symbol_name(&binding.relation),
            dataset_relation: binding.source.clone(),
            view: match binding.view {
                cq_syntax::declared_evidence::EvidenceView::Full => EvidenceView::Full,
                cq_syntax::declared_evidence::EvidenceView::Delta => EvidenceView::Delta,
                cq_syntax::declared_evidence::EvidenceView::Subset => EvidenceView::Subset,
            },
            columns: binding.columns.iter().map(|column| EvidenceColumn {
                input_column: symbol_name(&column.column),
                dataset_column: column.source.clone(),
            }).collect(),
        }).collect(),
    })).transpose()
}
fn dataset(record: Option<&cq_syntax::declared_evidence::DeclaredEvidence>) -> Result<DatasetIdentity> {
    match record {
        None => Ok(DatasetIdentity::Unbound {}),
        Some(record) => {
            let canonical = canonical(&record.document)?;
            Ok(DatasetIdentity::Bound {
                dataset_hash: record.document.dataset.hash.clone(),
                schema_hash: record.document.dataset.schema_hash.clone(),
                evidence_hash: sha256(canonical),
            })
        }
    }
}
fn identity(source: &str, program: &impl ToTokens, config: &Configuration, dataset: DatasetIdentity) -> Result<Identity> {
    check_hash(&config.compiler_hash)?;
    require(!config.invocation.trim().is_empty(), "configuration invocation must not be blank")?;
    Ok(Identity {
        source_hash: sha256(source), program_hash: sha256(text(program)),
        compiler_hash: config.compiler_hash.clone(),
        configuration_hash: sha256(serde_json::to_vec(config)?), dataset,
        checked_records_hash: String::new(),
    })
}

fn scope(body: &cq::CommaList<cq::BodyItem>, steps: &[vo::Step], analysis: &vo::Analysis) -> Result<Scope> {
    let clauses = body.iter().enumerate().map(|(index, item)| {
        let kind = match item {
            cq::BodyItem::Positive { .. } => ClauseKind::Atom,
            cq::BodyItem::Block(_) => ClauseKind::Block,
            cq::BodyItem::Equality(_) => ClauseKind::Equality,
            cq::BodyItem::Constraint(_) => ClauseKind::Constraint,
            cq::BodyItem::Filter(_) => ClauseKind::OpaqueGuard,
            cq::BodyItem::Let(_) => ClauseKind::OpaqueLet,
            cq::BodyItem::For(_) => ClauseKind::OpaqueFor,
            cq::BodyItem::Negation(_) => ClauseKind::Negation,
            _ => return Err(ExportError("unsupported clause at checked normal-form boundary".into())),
        };
        Ok(Clause { index, kind, ir: text(item), opaque: item.rust_step().map(|rust| OpaqueBindings {
            observed_free_names: rust.free_variables.names.into_iter().collect(),
            conservative_environment: rust.free_variables.opaque,
            bindings: rust.bindings.iter().map(symbol_name).collect(),
        }) })
    }).collect::<Result<Vec<_>>>()?;
    let mut records = Vec::with_capacity(steps.len());
    for (index, step) in steps.iter().enumerate() {
        let facts = &analysis.order[index];
        let mut record = Step {
            index, ir: text(step), required: facts.required.iter().cloned().collect(),
            provides: facts.provides.iter().cloned().collect(),
            bound_before: analysis.bound_before[index].clone(),
            provided_before: analysis.provided_before[index].iter().cloned().collect(),
            introduces: analysis.introduces[index].clone(), atom: facts.atom,
            preprocessing: facts.preprocessing, occurrence: None,
            block_kind: None, block_placement: None, domain_requires: Vec::new(), branches: Vec::new(),
        };
        match step {
            vo::Step::Atom(atom, _) => record.occurrence = Some(occurrence_path(&atom.clause)),
            vo::Step::Block(block, _) => {
                let clause = block.source.clause();
                record.occurrence = Some(occurrence_path(&block.source.clause));
                record.block_kind = Some(match block.kind { cq::blocks::Kind::Union => "union", cq::blocks::Kind::Fallback => "fallback" }.into());
                record.block_placement = Some(text(&block.placement));
                record.domain_requires = analysis.domain_requires.get(&clause).into_iter().flatten().cloned().collect();
                let cq::BodyItem::Block(source) = &body[clause] else {
                    return Err(ExportError("checked block has no candidate scope".into()));
                };
                for ((source, branch), facts) in source.branches.iter().zip(&block.branches).zip(&analysis.branches[&clause]) {
                    record.branches.push(scope(&source.body, &branch.steps, facts)?);
                }
            }
            _ => {}
        }
        records.push(record);
    }
    Ok(Scope {
        positive_clauses: body.iter().enumerate().filter_map(|(i, item)| matches!(item, cq::BodyItem::Positive { .. } | cq::BodyItem::Block(_)).then_some(i)).collect(),
        clauses, steps: records,
    })
}

fn occurrence_path(path: &cq_syntax::Occurrence) -> Vec<usize> {
    path.0.iter().map(|part| part.parse().expect("checked occurrence ordinal")).collect()
}
fn step_paths(steps: &[vo::Step], wanted: &[usize], prefix: &[usize], result: &mut Vec<Vec<usize>>) {
    for (index, step) in steps.iter().enumerate() {
        let mut path = prefix.to_vec();
        path.push(index);
        match step {
            vo::Step::Atom(atom, _) if occurrence_path(&atom.clause) == wanted => result.push(path),
            vo::Step::Block(block, _) => {
                if occurrence_path(&block.source.clause) == wanted { result.push(path.clone()); }
                for (branch, body) in block.branches.iter().enumerate() {
                    let mut nested = path.clone(); nested.push(branch);
                    step_paths(&body.steps, wanted, &nested, result);
                }
            }
            _ => {}
        }
    }
}
fn map_occurrences(source: &cq::CommaList<cq::BodyItem>, normal: &cq::CommaList<cq::BodyItem>, source_prefix: &[usize], normal_prefix: &[usize], steps: &[vo::Step], records: &mut Vec<Occurrence>) -> Result<()> {
    let positives = |body: &cq::CommaList<cq::BodyItem>| body.iter().enumerate().filter_map(|(i, item)| matches!(item, cq::BodyItem::Positive { .. } | cq::BodyItem::Block(_)).then_some(i)).collect::<Vec<_>>();
    let original = positives(source);
    let normalized = positives(normal);
    require(original.len() == normalized.len(), "normalization changed candidate occurrence coverage")?;
    for (a, b) in original.into_iter().zip(normalized) {
        let mut source_path = source_prefix.to_vec(); source_path.push(a);
        let mut normalized_path = normal_prefix.to_vec(); normalized_path.push(b);
        match (&source[a], &normal[b]) {
            (cq::BodyItem::Positive { atom: old }, cq::BodyItem::Positive { atom }) => {
                let mut vo_steps = Vec::new(); step_paths(steps, &normalized_path, &[], &mut vo_steps);
                require(!vo_steps.is_empty(), "candidate occurrence has no checked VO read")?;
                records.push(Occurrence { source_path, normalized_path, logical_relation: symbol_name(&old.relation), input_relation: symbol_name(&atom.relation), columns: (0..old.args.len()).collect(), version: Version::Full, demand: None, vo_steps });
            }
            (cq::BodyItem::Block(old), cq::BodyItem::Block(new)) => {
                require(old.branches.len() == new.branches.len(), "normalization changed branch coverage")?;
                for (branch, (old, new)) in old.branches.iter().zip(&new.branches).enumerate() {
                    let mut sp = source_path.clone(); sp.push(branch);
                    let mut np = normalized_path.clone(); np.push(branch);
                    map_occurrences(&old.body, &new.body, &sp, &np, steps, records)?;
                }
            }
            _ => return Err(ExportError("normalization changed occurrence kind".into())),
        }
    }
    Ok(())
}

/// Mechanical source-to-proof-reference translation. There is exactly one step
/// per source clause, in source order; no eager predicate placement or ranking occurs.
/// The production reference checker, not this adapter, supplies binding facts.
fn reference_steps(
    body: &cq::CommaList<cq::BodyItem>,
    context: &BTreeSet<String>,
    parent: Option<(&cq_syntax::Occurrence, usize)>,
) -> Result<Vec<vo::Step>> {
    let mut written = context.clone();
    let mut result = Vec::with_capacity(body.len());
    for (index, item) in body.iter().enumerate() {
        let path = match parent {
            Some((path, branch)) => path.child(branch, index),
            None => cq_syntax::Occurrence::new(index),
        };
        let step = match item {
            cq::BodyItem::Positive { atom } => {
                written.extend(atom.variables().map(symbol_name));
                vo::Step::Atom(vo::Subatom {
                    relation: atom.relation.clone(), at: Default::default(),
                    clause: path, paren: Default::default(),
                    access: None,
                    columns: atom.variables().cloned().map(vo::Column::Variable).collect(),
                }, Default::default())
            }
            cq::BodyItem::Block(block) => {
                let facts = block.analyze(&written);
                let context = facts.free.keys().cloned().collect();
                let mut branches = Vec::with_capacity(block.branches.len());
                for (branch, source) in block.branches.iter().enumerate() {
                    branches.push(vo::blocks::Branch {
                        brace: source.brace,
                        steps: reference_steps(&source.body, &context, Some((&path, branch)))?,
                    });
                }
                written.extend(facts.interface.keys().cloned());
                vo::Step::Block(vo::blocks::Block {
                    source: vo::Subatom {
                        relation: syn::Ident::new("block", proc_macro2::Span::call_site()),
                        at: Default::default(), clause: path, paren: Default::default(),
                        access: None,
                        columns: facts.free.values().chain(facts.interface.values())
                            .cloned().map(vo::Column::Variable).collect(),
                    },
                    placement: if facts.rust { vo::Placement::Correlated } else { vo::Placement::Decorrelated },
                    kind: block.kind, branches,
                }, Default::default())
            }
            cq::BodyItem::Equality(value) => vo::Step::Equality(value.clone(), Default::default()),
            cq::BodyItem::Constraint(value) => vo::Step::Constraint(value.clone(), Default::default()),
            cq::BodyItem::Negation(value) => vo::Step::Negation(value.clone(), Default::default()),
            cq::BodyItem::Filter(value) => vo::Step::Guard(value.clone(), Default::default()),
            cq::BodyItem::Let(value) => vo::Step::Let(value.clone(), Default::default()),
            cq::BodyItem::For(value) => vo::Step::For(value.clone(), Default::default()),
            _ => return Err(ExportError("non-normal clause in candidate reference".into())),
        };
        if let Some(rust) = item.rust_step() {
            written.extend(rust.bindings.iter().map(symbol_name));
        }
        result.push(step);
    }
    Ok(result)
}

fn hole(source: &cq::Program, normal: &cq::Program, id: usize, plan: &vo::Program, origin: Origin) -> Result<Hole> {
    cq::contract::check(source)?;
    let analysis = vo::contract::check(normal, plan)?;
    // Check the supplied normalization; do not replace the recorded CQ.
    require(cq::normal::normalize(source)? == *normal, "checked VO source differs from this complete normalized candidate")?;
    let reference = reference_steps(&normal.query.body, &BTreeSet::new(), None)?;
    let reference_analysis = vo::order::analyze_reference(normal, &reference)?;
    let mut occurrences = Vec::new();
    map_occurrences(&source.query.body, &normal.query.body, &[], &[], &plan.valuation.steps, &mut occurrences)?;
    let checked_vo = text(plan);
    Ok(Hole {
        id, origin, source_cq: text(source), normalized_cq: text(normal),
        vo_hash: sha256(&checked_vo), checked_vo, captures_ir: text(&normal.query.captures),
        ordering_ir: plan.valuation.ordering.as_ref().map(text), evidence: evidence(normal.declared_evidence.as_ref())?,
        candidate: scope(&normal.query.body, &plan.valuation.steps, &analysis)?, occurrences,
        candidate_reference: scope(&normal.query.body, &reference, &reference_analysis)?,
    })
}

fn seal(mut record: PlannerInput) -> Result<PlannerInput> {
    record.identity.checked_records_hash = sha256(serde_json::to_vec(&(
        &record.checked_ir, &record.holes, &record.layouts,
    ))?);
    record.input_hash.clear();
    record.input_hash = sha256(serde_json::to_vec(&record)?);
    Ok(record)
}
/// Project a consumed checked CQ/VO pair. Does not select an order or a provider.
pub fn export_cq(source: &str, normal: &cq::Program, plan: &vo::Program, configuration: Configuration) -> Result<PlannerInput> {
    let mut program: cq::Program = syn::parse_str(source)?;
    // Numeric attachments may themselves cite program_hash. Exclude only this
    // nonsemantic attachment, retaining legacy keys and authored ordering.
    let declared = program.declared_evidence.take();
    let identity = identity(source, &program, &configuration, dataset(declared.as_ref())?)?;
    program.declared_evidence = declared;
    seal(PlannerInput {
        schema: SCHEMA.into(), identity, configuration, source: source.into(), checked_ir: CheckedIr::Cq {},
        holes: vec![hole(&program, normal, 0, plan, Origin::Cq {})?], layouts: Vec::new(), input_hash: String::new(),
    })
}

/// Importing the same checked records in memory or via files must bind the
/// same cost evidence. The records themselves have a separate identity.
pub fn consumed_configuration(language: &str, compiler_hash: String, target: Target) -> Configuration {
    Configuration {
        compiler_hash, target,
        invocation: format!("cq-cost export {language}: consumed checked records"),
    }
}

/// Project the complete checked Round and the normalized CQ/VO pairs consumed
/// for every hole. Missing key/seed/steady holes and unrelated programs are errors.
pub fn export_datalog(source: &str, program: &round::Program, plans: &[(cq::Program, vo::Program)], configuration: Configuration) -> Result<PlannerInput> {
    use round::storage::text::Text;
    round::contract::check(program)?;
    match configuration.target {
        Target::Cpu => require(
            program.storage.device.is_none() && program.execution.is_empty()
                && program.holes.iter().all(|hole| hole.interface != round::HoleInterface::Batch),
            "CPU target conflicts with recorded device, batch or parallel execution",
        )?,
        Target::CpuPar => {
            let partitioned: BTreeSet<_> = program.execution.iter().map(|entry| entry.hole).collect();
            let scans_covered = program.context.strata.iter()
                .flat_map(|stratum| stratum.seeds.iter().chain(&stratum.steps))
                .filter(|rule| rule.scan.is_some())
                .all(|rule| partitioned.contains(&rule.hole));
            require(
                program.storage.device.is_none() && scans_covered
                    && program.execution.iter().all(|entry| entry.strategy == "rayon_sharded")
                    && program.holes.iter().all(|hole| hole.interface != round::HoleInterface::Batch),
                "CPU-par target requires rayon_sharded certificates for every eligible scan and no device/batch holes",
            )?;
        }
        Target::Gpu => require(
            program.storage.device.is_some() && program.execution.is_empty()
                && program.holes.iter().all(|hole| hole.interface == round::HoleInterface::Batch),
            "GPU target requires recorded device storage and batch holes without CPU execution",
        )?,
    }
    require(plans.len() == program.holes.len(), "export requires exactly one checked VO per Round hole")?;
    let mut parsed: round::seminaive::source::Program = syn::parse_str(source)?;
    let original = &program.storage.seminaive.strata.source;
    // CK-DL-Specialize: erasing the views (WF-DL-Specialization), then the
    // hoisted invariants (DL-InvariantProjection) recovers the authored source exactly.
    let mut authored = round::seminaive::source::invariants::erase(&round::seminaive::source::views::erase(original)?)?;
    let source_form = if parsed == authored {
        SourceForm::Authored
    } else if &parsed == original {
        SourceForm::Recorded
    } else {
        return Err(ExportError("Round embeds a different source program: neither its recorded source nor that source with its views and hoisted invariants erased (CK-DL-Specialize)".into()));
    };
    let declared = parsed.declared_evidence.take();
    authored.declared_evidence = None;
    let identity = identity(source, &authored, &configuration, dataset(declared.as_ref())?)?;
    let mut origins = vec![None; plans.len()];
    // DL-ViewGuard: per rule hole, the number of guard occurrences fork removed.
    let mut guards = vec![0; plans.len()];
    for (stratum, component) in program.context.strata.iter().enumerate() {
        for (seed, rules) in [(true, &component.seeds), (false, &component.steps)] {
            for rule in rules {
                let variant = &program.storage.seminaive.variants[rule.variant];
                require(origins[rule.hole].is_none(), "a Round hole has multiple owners")?;
                guards[rule.hole] = rule.guards.len();
                origins[rule.hole] = Some(Origin::Rule {
                    stratum, seed, variant: rule.variant, source_rule: variant.rule,
                    source_label: original.labels[variant.rule].as_ref().map(symbol_name),
                    head_relation: rule.head, original_delta: variant.delta,
                    driver: text(&program.storage.seminaive.driver), permutation: variant.order.clone(),
                    authored: variant.authored, admission: rule.known.text().to_string(),
                    fanout: rule.fanout.iter().map(|f| f.text().to_string()).collect(),
                });
            }
        }
        for (key, owner) in component.keys.iter().enumerate() {
            require(origins[owner.hole].is_none(), "a key hole has multiple owners")?;
            origins[owner.hole] = Some(Origin::NegativeKey { stratum, key, relation: owner.relation });
        }
        // DL-ViewHole: a stratum's view holes scan their base member's delta.
        for entry in &component.view_holes {
            let base = program.context.owner(entry.view);
            require(entry.scan.source == round::InputSource::Delta(base), "a view hole scans its base's delta")?;
            require(origins[entry.hole].is_none(), "a view hole has multiple owners")?;
            origins[entry.hole] = Some(Origin::View { view: entry.view, base, scan: ViewScan::Delta { stratum } });
        }
    }
    // DL-ViewHole: a view load scans its base's canonical full layout.
    for entry in &program.context.view_loads {
        let base = program.context.owner(entry.view);
        let layout = program.context.relations[base].providers.canonical_layout();
        require(entry.scan.source == round::InputSource::Layout(layout), "a view load scans its base's canonical layout")?;
        require(origins[entry.hole].is_none(), "a view load has multiple owners")?;
        origins[entry.hole] = Some(Origin::View { view: entry.view, base, scan: ViewScan::Load { layout } });
    }
    let mut holes = Vec::with_capacity(plans.len());
    for (id, ((input, (normal, plan)), origin)) in program.holes.iter().zip(plans).zip(origins).enumerate() {
        let origin = origin.ok_or_else(|| ExportError("unowned Round hole".into()))?;
        let mut record = hole(&input.cq, normal, id, plan, origin)?;
        if let Origin::Rule { variant, source_rule, original_delta, .. } = &record.origin {
            let variant_index = *variant;
            let variant = &program.storage.seminaive.variants[variant_index];
            // DL-ViewGuard: the hole's CQ body is the variant body without its
            // guard occurrences, recorded as Storage guard reads; map each hole
            // position to the variant position it keeps.
            let mut guarded: Vec<usize> = program.storage.reads.iter()
                .filter(|r| r.variant == variant_index && round::storage::guard_read(&r.kind).is_some())
                .map(|r| r.position)
                .collect();
            guarded.sort_unstable();
            require(guarded.len() == guards[id], "Round hole guards differ from the variant's Storage guard reads")?;
            let kept: Vec<usize> = (0..variant.query.body.len()).filter(|p| !guarded.contains(p)).collect();
            // Prove the projection is complete before handing it to a model
            // that only needs the preserved original occurrence ordinals.
            let rule = &original.rules[*source_rule];
            let expected = variant.order.iter().copied().filter(|&position| {
                !matches!(rule.body.iter().nth(position), Some(cq::BodyItem::Positive { atom }) if original.guard(&atom.relation))
            });
            require(expected.eq(kept.iter().map(|&position| variant.order[position])),
                "source occurrence/permutation correspondence is incomplete")?;
            for occurrence in &mut record.occurrences {
                // Datalog's source contract has flat rule bodies. No source
                // occurrence identity is inferred from a generated alias name.
                require(occurrence.source_path.len() == 1, "nested Datalog occurrence lacks source correspondence")?;
                let position = *kept.get(occurrence.source_path[0])
                    .ok_or_else(|| ExportError("hole occurrence lies outside its variant body".into()))?;
                let original_position = variant.order[position];
                let cq::BodyItem::Positive { atom } = &original.rules[*source_rule].body[original_position] else {
                    return Err(ExportError("variant occurrence has no positive source clause".into()));
                };
                let read = program.storage.reads.iter().find(|r| r.variant == variant_index && r.position == position)
                    .ok_or_else(|| ExportError("positive occurrence lacks checked Storage demand".into()))?;
                occurrence.source_path[0] = original_position;
                occurrence.logical_relation = symbol_name(&atom.relation);
                occurrence.columns = read.columns.clone();
                occurrence.version = if *original_delta == Some(original_position) { Version::Delta } else { Version::Full };
                occurrence.demand = Some(Demand { kind: symbol_name(&read.kind), index: read.index, columns: read.columns.clone() });
            }
        } else if let Origin::NegativeKey { relation, .. } = record.origin {
            for occurrence in &mut record.occurrences {
                occurrence.logical_relation = symbol_name(&original.declarations[relation].name);
                // Key construction reads the canonical complete relation layout;
                // a negated relation is never a view, so it has one.
                occurrence.columns = program.context.layouts[program.context.relations[relation].providers.canonical_layout()].columns.clone();
            }
        } else if let Origin::View { base, scan, .. } = record.origin {
            // DL-ViewHole: the hole's one occurrence is Fork's whole scan of
            // the base, not a Storage read; it has no demand.
            require(record.occurrences.len() == 1, "a view hole has exactly one scan occurrence")?;
            let occurrence = &mut record.occurrences[0];
            occurrence.logical_relation = symbol_name(&original.declarations[base].name);
            match scan {
                ViewScan::Delta { .. } => occurrence.version = Version::Delta,
                // The scan declares the layout's columns in its order.
                ViewScan::Load { layout } => occurrence.columns = program.context.layouts[layout].columns.clone(),
            }
        }
        holes.push(record);
    }
    let mut layouts = Vec::new();
    for (version, entries) in [(Version::Full, &program.context.layouts), (Version::Delta, &program.context.delta_layouts)] {
        for (index, layout) in entries.iter().enumerate() {
            layouts.push(Layout {
                version, index, logical_relation: symbol_name(&original.declarations[layout.relation].name),
                input_relation: symbol_name(&layout.name), columns: layout.columns.clone(), key: layout.key,
                provider_ir: layout.provider.text().to_string(), hasher_ir: layout.hasher.text().to_string(),
                maintenance: symbol_name(&layout.maintenance), protocol_ir: layout.protocol.text().to_string(),
            });
        }
    }
    seal(PlannerInput { schema: SCHEMA.into(), identity, configuration, source: source.into(),
        checked_ir: CheckedIr::Datalog { round: text(program), source_form }, holes, layouts, input_hash: String::new() })
}

/// Produce a checked valuation environment for explicit orders. Keep the
/// recorded Round (including the target, layouts and variant identities).
/// Only Fork knows the CQ spelling; user selectors never see these names.
pub(crate) fn with_orders(
    input: &PlannerInput,
    program: &round::Program,
    orders: &std::collections::BTreeMap<usize, &[usize]>,
) -> Result<PlannerInput> {
    let plans = input.holes.iter().map(|hole| {
        let Some(order) = orders.get(&hole.id) else { return checked_plan(hole) };
        let source = &program.holes[hole.id].cq;
        // map_occurrences preserves source traversal order, even when
        // normalization introduces clauses or Fork removes view guards.
        let reads = source.query.body.iter().enumerate().filter_map(|(i, item)| {
            let cq::BodyItem::Positive { atom } = item else { return None };
            Some((i, &atom.relation))
        }).zip(&hole.occurrences).map(|(read, o)| (o.source_path[0], read))
            .collect::<std::collections::BTreeMap<_, _>>();
        let selectors = order.iter().map(|position| {
            let &(i, name) = reads.get(position).ok_or_else(|| ExportError("missing source read".into()))?;
            let clause = syn::Index::from(i);
            Ok(quote::quote!(#name @ #clause))
        }).collect::<Result<Vec<_>>>()?;
        let mut options: cq_planning::PlanOptions = syn::parse2(quote::quote!(order(#(#selectors),*)))?;
        options.ordering = hole.ordering_ir.as_deref().map(syn::parse_str).transpose()?;
        Ok(cq_planning::prefix_valuation(source, &options)?)
    }).collect::<Result<Vec<_>>>()?;
    export_datalog(&input.source, program, &plans, input.configuration.clone())
}

fn checked_plan(hole: &Hole) -> Result<(cq::Program, vo::Program)> {
    let normal = syn::parse_str(&hole.normalized_cq)?;
    let valuation = syn::parse::Parser::parse_str(
        |input: syn::parse::ParseStream| vo::Program::parse(input, &normal), &hole.checked_vo,
    )?;
    Ok((normal, valuation))
}

/// Recheck serialized records against the compiler's complete language contracts.
pub trait CheckInput {
    fn check(&self) -> Result<()>;
    fn check_against(&self, expected: &Identity) -> Result<()>;
    fn canonical_json(&self) -> Result<String>;
}
/// The parsed witness belongs to this borrow, never to an input_hash lookup.
pub(crate) struct Recording<'a> {
    input: &'a PlannerInput,
    checked: std::cell::OnceCell<Result<Option<std::rc::Rc<round::Program>>>>,
}

impl<'a> Recording<'a> {
    pub(crate) fn new(input: &'a PlannerInput) -> Self {
        Self { input, checked: Default::default() }
    }

    pub(crate) fn input(&self) -> &'a PlannerInput { self.input }

    pub(crate) fn validate(&self) -> Result<Option<&std::rc::Rc<round::Program>>> {
        self.checked.get_or_init(|| validate(self.input).map(|p| p.map(std::rc::Rc::new)))
            .as_ref().map(Option::as_ref).map_err(Clone::clone)
    }
}

/// Recheck full IR and every projection, without rerunning any producer.
pub(crate) fn validate(input: &PlannerInput) -> Result<Option<round::Program>> {
    require(input.schema == SCHEMA, "unsupported planner-input version")?;
    let plans = input.holes.iter().map(checked_plan).collect::<Result<Vec<_>>>()?;
    let (expected, program) = match &input.checked_ir {
        CheckedIr::Cq {} => {
            require(plans.len() == 1, "CQ requires exactly one complete checked VO")?;
            (export_cq(&input.source, &plans[0].0, &plans[0].1, input.configuration.clone())?, None)
        }
        CheckedIr::Datalog { round, .. } => {
            let round: round::Program = syn::parse_str(round)?;
            (export_datalog(&input.source, &round, &plans, input.configuration.clone())?, Some(round))
        }
    };
    require(input == &expected, "planner input identity, candidate, occurrence or checked-record projection differs")?;
    Ok(program)
}

impl CheckInput for PlannerInput {
    fn check(&self) -> Result<()> {
        validate(self).map(drop)
    }
    /// Binding a later result to a compilation requires an out-of-band expected
    /// identity; a self-consistent digest is not an authenticity certificate.
    fn check_against(&self, expected: &Identity) -> Result<()> {
        self.check()?;
        require(&self.identity == expected, "planner input belongs to a different source/compiler/configuration/dataset")
    }
    fn canonical_json(&self) -> Result<String> {
        self.check()?;
        Ok(serde_json::to_string(self)?)
    }
}

pub fn parse_json(input: &str) -> Result<PlannerInput> {
    let record: PlannerInput = serde_json::from_str(input)?;
    record.check()?;
    Ok(record)
}

/// A front-end convenience, explicitly separate from record-only export.
pub fn compile_cq(source: &str, options: &cq_planning::PlanOptions, configuration: Configuration) -> Result<PlannerInput> {
    require(configuration.target == Target::Cpu, "compile_cq constructs only the CPU route; export a consumed backend-neutral VO for another target")?;
    let parsed: cq::Program = syn::parse_str(source)?;
    let (normal, plan) = cq_planning::prefix_valuation(&parsed, options)?;
    export_cq(source, &normal, &plan, configuration)
}
/// Compile the production `datalog!` route with the default pipeline.
/// Custom pass queues should supply their actual Round and VOs to
/// `export_datalog` instead.
pub fn compile_datalog(source: &str, configuration: Configuration) -> Result<PlannerInput> {
    compile_datalog_with(source, configuration, cq_datalog_configuration::DatalogConfiguration::default())
}
/// The production route with `seminaive(driver(..))`, so the costed
/// incumbent is the order the target runs.
pub fn compile_datalog_with_driver(source: &str, configuration: Configuration, driver: cq_datalog_seminaive::DriverPolicy) -> Result<PlannerInput> {
    let mut datalog = cq_datalog_configuration::DatalogConfiguration::default();
    datalog.seminaive = Some(cq_stage::Invocation {
        path: syn::parse_quote!(::cq_datalog::passes::seminaive),
        arguments: cq_datalog_configuration::passes::seminaive_packet(driver, &[]),
    });
    compile_datalog_with(source, configuration, datalog)
}
/// The Round `datalog!` compiles from the authored `source` under `datalog`,
/// by the same resolved pass list and pass bodies (`compile_round`); a
/// configuration naming any non-default pass is rejected.
pub fn compile_datalog_with(source: &str, configuration: Configuration, datalog: cq_datalog_configuration::DatalogConfiguration) -> Result<PlannerInput> {
    require(configuration.target == Target::Cpu, "compile_datalog constructs only the CPU route; supply consumed target Round/VO records")?;
    let pipeline = datalog.resolve_entry(false)?;
    let round = cq_datalog_configuration::compile_round(&pipeline, syn::parse_str(source)?)?;
    let mut plans = Vec::with_capacity(round.holes.len());
    for hole in &round.holes {
        let pipeline = hole.invocation_pipeline()?;
        let plan = hole.plan.ok_or_else(|| ExportError("Round hole has no planning invocation".into()))?;
        let options: cq_planning::PlanOptions = syn::parse2(pipeline.passes[plan].arguments.clone())?;
        plans.push(cq_planning::prefix_valuation(&hole.cq, &options)?);
    }
    export_datalog(source, &round, &plans, configuration)
}
