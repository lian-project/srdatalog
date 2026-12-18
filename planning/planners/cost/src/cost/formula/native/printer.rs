//! Editable schedules. Packages print their own decisions; the shared writer
//! owns source identities, grouping, indentation and the input/plan check.
use super::super::{PlannerInput, schedule::Relations};
use super::{
    BTreeMap, ExecutionModel, ExpansionPolicy, Origin, PhysicalPlan, Result, Write, error,
};
use cq_cost_model::HoleAdvice;
use std::fmt::Display;

/// One source rule variant, including its selected candidate and provenance.
pub struct Rule<'a> {
    pub input: &'a PlannerInput,
    pub plan: &'a PhysicalPlan,
    pub advice: &'a HoleAdvice,
    pub variant: usize,
    relations: &'a Relations,
}

impl Rule<'_> {
    /// Spell an occurrence in this variant using its authored relation name.
    pub fn relation(&self, position: usize) -> Result<String> {
        self.relations.display(self.variant, position)
    }
}

/// Append operations without the trailing semicolon. Emitting nothing leaves
/// no empty rule or delta block in the schedule.
pub struct Statements<'a> {
    text: &'a mut String,
    indent: &'static str,
}

impl Statements<'_> {
    pub fn push(&mut self, operation: impl Display) {
        writeln!(self.text, "{}{operation};", self.indent).unwrap();
    }
}

type Global<'a> = dyn Fn(&PlannerInput, &PhysicalPlan, &mut Statements<'_>) -> Result<()> + 'a;
type PerRule<'a> = dyn Fn(&Rule<'_>, &mut Statements<'_>) -> Result<()> + 'a;

/// Start empty with `default` or extend `standard`. Renderers may borrow
/// application decisions that are not part of the native physical plan.
#[derive(Default)]
pub struct Printer<'a> {
    globals: Vec<Box<Global<'a>>>,
    rules: Vec<Box<PerRule<'a>>>,
}

impl<'a> Printer<'a> {
    pub fn standard() -> Self {
        let mut printer = Self::default();
        core(&mut printer);
        serial(&mut printer);
        parallel(&mut printer);
        device(&mut printer);
        printer
    }

    pub fn global(
        &mut self,
        render: impl Fn(&PlannerInput, &PhysicalPlan, &mut Statements<'_>) -> Result<()> + 'a,
    ) {
        self.globals.push(Box::new(render));
    }

    pub fn rule(&mut self, render: impl Fn(&Rule<'_>, &mut Statements<'_>) -> Result<()> + 'a) {
        self.rules.push(Box::new(render));
    }

    /// Whole-plan operations precede rules. Within each scope renderers run
    /// in registration order, including when several contribute to one delta.
    pub fn render(&self, input: &PlannerInput, plan: &PhysicalPlan) -> Result<String> {
        if input.input_hash != plan.report.input_hash {
            return Err(error("cannot print a plan for another input"));
        }
        let mut out = String::new();
        for render in &self.globals {
            render(
                input,
                plan,
                &mut Statements {
                    text: &mut out,
                    indent: "",
                },
            )?;
        }
        if self.rules.is_empty() {
            return Ok(out);
        }
        let relations = Relations::new(input)?;
        // Planning order can interleave versions of a rule. A shared head
        // relation is not enough to identify the source rule.
        let mut rules = BTreeMap::new();
        for advice in &plan.report.holes {
            let Origin::Rule {
                source_rule,
                source_label,
                original_delta,
                variant,
                ..
            } = &advice.origin
            else {
                continue;
            };
            let (_, versions) = rules
                .entry(*source_rule)
                .or_insert_with(|| (source_label.as_deref(), Vec::new()));
            versions.push((*original_delta, *variant, advice));
        }
        let mut body = String::new();
        for (rule, (label, versions)) in rules {
            let mut opened = false;
            for (delta, variant, advice) in versions {
                let context = Rule {
                    input,
                    plan,
                    advice,
                    variant,
                    relations: &relations,
                };
                body.clear();
                let mut statements = Statements {
                    text: &mut body,
                    indent: if delta.is_some() { "        " } else { "    " },
                };
                for render in &self.rules {
                    render(&context, &mut statements)?;
                }
                if body.is_empty() {
                    continue;
                }
                if !opened {
                    opened = true;
                    if !out.is_empty() {
                        out.push('\n');
                    }
                    if let Some(name) = label.filter(|s| syn::parse_str::<syn::Ident>(s).is_ok()) {
                        writeln!(out, "rule({name}) {{").unwrap();
                    } else {
                        writeln!(out, "rule({rule}) {{").unwrap();
                    }
                }
                if let Some(at) = delta {
                    writeln!(out, "    delta({}) {{", context.relation(at)?).unwrap();
                    out.push_str(&body);
                    out.push_str("    }\n");
                } else {
                    out.push_str(&body);
                }
            }
            if opened {
                out.push_str("}\n");
            }
        }
        Ok(out)
    }
}

pub fn core(printer: &mut Printer<'_>) {
    printer.rule(|rule, out| {
        let order = &rule.advice.candidates[rule.advice.selected].plan.order;
        if rule.plan.tuning.valuations.contains_key(&rule.variant) {
            out.push("original(valuation)");
        } else if order.len() > 1 {
            let mut names = rule.relation(order[0])?;
            for &position in &order[1..] {
                names.push_str(", ");
                names.push_str(&rule.relation(position)?);
            }
            out.push(format_args!("join_order({names})"));
        }
        Ok(())
    });
}

pub fn serial(printer: &mut Printer<'_>) {
    printer.global(|_, plan, out| {
        if let Some(rates) = plan.tuning.host_rates {
            out.push(format_args!(
                "execution_costs(pull({}, {}), push({}, {}))",
                rates.pull.startup, rates.pull.per_work, rates.push.startup, rates.push.per_work
            ));
        }
        Ok(())
    });
    printer.rule(|rule, out| {
        if let Some(s) = rule.plan.serial.get(&rule.variant) {
            let model = match s.execution_model {
                ExecutionModel::Push => "push",
                ExecutionModel::Pull => "pull",
            };
            out.push(format_args!("execution_model({model})"));
        }
        Ok(())
    });
}

pub fn parallel(printer: &mut Printer<'_>) {
    printer.rule(|rule, out| {
        if let Some(s) = rule
            .plan
            .parallel
            .as_ref()
            .and_then(|p| p.variants.get(&rule.variant))
        {
            out.push(format_args!("grain_size({})", s.grain_size));
            out.push(format_args!(
                "sequential_threshold({})",
                s.sequential_threshold
            ));
            out.push(format_args!("chunks_per_worker({})", s.chunks_per_worker));
        }
        Ok(())
    });
}

pub fn device(printer: &mut Printer<'_>) {
    printer.global(|_, plan, out| {
        if let Some(sweep) = plan.tuning.sweep {
            out.push(if sweep {
                "recursion(sweep)"
            } else {
                "recursion(rounds)"
            });
        }
        for (relation, policy) in &plan.maintenance {
            out.push(format_args!("size_ratio({relation}, {})", policy.ratio));
        }
        Ok(())
    });
    printer.rule(|rule, out| {
        if let Some(s) = rule.plan.scheduling.get(&rule.variant) {
            out.push(format_args!("factor_root({})", s.factor_root));
            out.push(format_args!("split_levels({})", s.split_levels));
            out.push(format_args!("distribute_roots({})", s.distribute_roots));
            out.push(format_args!(
                "reserve_previous_output({})",
                s.reserve_previous_output
            ));
            match s.expansion_pool {
                ExpansionPolicy::Shared => out.push("expansion_pool(shared)"),
                ExpansionPolicy::Private => out.push("expansion_pool(private)"),
                ExpansionPolicy::ResumePasses(n) => out.push(format_args!("resume_passes({n})")),
            }
        }
        Ok(())
    });
}
