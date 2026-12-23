use cq_cost::cost::formula::{CodegenPlan, PhysicalPlan, schedule::RuleProperty};
use cq_cost_model::record::{ExportError, Origin, Result, Target};
use quote::ToTokens;

pub(crate) struct Width;
impl RuleProperty for Width {
    type Value = usize;
    type Plan = CodegenPlan;
    const NAME: &'static str = "width";
    fn validate(target: Target, _: &Origin, n: &usize) -> Result<()> {
        if target == Target::Cpu && matches!(n, 8 | 32) { Ok(()) }
        else { Err(ExportError("unsupported batch".into())) }
    }
    fn output(plan: &CodegenPlan) -> Option<&Self::Plan> { Some(plan) }
    fn selected(plan: &Self::Plan, variant: usize) -> Option<usize> {
        let queue = plan.assembly.queue(variant)?;
        let call = queue.stage.as_ref()?;
        let syn::Expr::Call(expr) = syn::parse2(call.arguments.clone()).ok()? else { return None };
        let n = syn::parse2::<syn::LitInt>(expr.args.first()?.to_token_stream()).ok()?.base10_parse().ok()?;
        (call.to_token_stream().to_string() == vectorize(n).to_token_stream().to_string()).then_some(n)
    }
    fn reported(plan: &PhysicalPlan, _: usize) -> Result<Option<usize>> { Ok(Some(size(plan))) }
}

pub(crate) fn vectorize(n: usize) -> cq_stage::Invocation {
    let size = syn::Index::from(n);
    syn::parse_quote!(::mini_linq::passes::vectorize(batch(#size)))
}

pub(crate) fn size(plan: &PhysicalPlan) -> usize {
    let cfg: cq_datalog_configuration::DatalogConfiguration =
        syn::parse_str(&plan.pipeline).unwrap();
    let call = cfg.cq.unwrap().stage.unwrap();
    let syn::Expr::Call(expr) = syn::parse2(call.arguments).unwrap() else {
        panic!("expected batch(n)")
    };
    syn::parse2::<syn::LitInt>(expr.args[0].to_token_stream())
        .unwrap()
        .base10_parse()
        .unwrap()
}
