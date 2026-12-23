//! Editable schedules. Packages print their own decisions; the shared writer
//! owns source identities, grouping, indentation and the input/plan check.
use super::super::{Origin, PhysicalPlan, PlannerInput, Result, error, schedule::Relations};
use cq_cost_model::HoleAdvice;
use std::{collections::BTreeMap, fmt::{Display, Write}};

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
    pub fn require(&mut self, property: impl Display, value: impl Display) {
        self.push(format_args!("require {property} == {value}"));
    }
}

type Global<'a> = dyn Fn(&PlannerInput, &PhysicalPlan, &mut Statements<'_>) -> Result<()> + 'a;
type PerRule<'a> = dyn Fn(&Rule<'_>, &mut Statements<'_>) -> Result<()> + 'a;

/// Start empty with `default` or extend the stock `standard` printer. Renderers may borrow
/// application decisions that are not part of the native physical plan.
#[derive(Default)]
pub struct Printer<'a> {
    globals: Vec<Box<Global<'a>>>,
    rules: Vec<Box<PerRule<'a>>>,
}

impl<'a> Printer<'a> {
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
        if rule.plan.tuning.constraints.valuations.contains_key(&rule.variant) {
            out.push("original(valuation)");
        } else if order.len() > 1 {
            let mut names = rule.relation(order[0])?;
            for &position in &order[1..] {
                names.push_str(", ");
                names.push_str(&rule.relation(position)?);
            }
            out.require("join_order", format_args!("[{names}]"));
        }
        Ok(())
    });
}

#[cfg(feature = "stock")]
pub use stock::{device, parallel, serial};

#[cfg(feature = "stock")]
mod stock {
    use super::{Printer, core};
    use super::super::StockConstraints;
    use super::super::super::schedule::packages;

    impl<'a> Printer<'a> {
        pub fn standard() -> Self {
            let mut printer = Self::default();
            core(&mut printer);
            for package in super::super::stock::all() {
                (package.print)(&mut printer);
            }
            printer
        }
    }

    pub fn serial(printer: &mut Printer<'_>) {
        printer.global(|_, plan, out| {
            if let Some(rates) = plan.tuning.details.get::<StockConstraints>().and_then(|p| p.host_rates) {
                out.push(format_args!("execution_costs({rates})"));
            }
            Ok(())
        });
        printer.rule_property::<packages::QueryExecution>("");
    }

    pub fn parallel(printer: &mut Printer<'_>) {
        printer.rule_property::<packages::GrainSize>("");
        printer.rule_property::<packages::SequentialThreshold>("");
        printer.rule_property::<packages::ChunksPerWorker>("");
    }

    pub fn device(printer: &mut Printer<'_>) {
        printer.global(|_, plan, out| {
            if let Some(sweep) = plan.tuning.details.get::<StockConstraints>().and_then(|p| p.sweep) {
                out.require("recursion", if sweep { "sweep" } else { "rounds" });
            }
            if let Some(report) = plan.details.get::<super::super::StockReport>() {
                for (relation, policy) in &report.maintenance {
                    out.require(format_args!("size_ratio({relation})"), policy.ratio);
                }
            }
            Ok(())
        });
        printer.rule_property::<packages::FactorRoot>("");
        printer.rule_property::<packages::SplitLevels>("");
        printer.rule_property::<packages::DistributeRoots>("");
        printer.rule_property::<packages::ReservePreviousOutput>("");
        printer.rule_property::<packages::ExpansionPool>("");
    }
}
