//! Named pipeline adapters for checked GPU Datalog realization.
use proc_macro::TokenStream;

#[proc_macro]
pub fn device_storage(input: TokenStream) -> TokenStream {
    cq_stage::rewrite::<cq_lang_datalog_storage::Program>(
        input.into(),
        cq_gpu_datalog_core::storage::compile_with,
    )
    .into()
}

/// `print_rounds(resume_passes("rule@delta", "rule@delta" => passes, ...), balance_expansions("rule@delta", ...), work_sharing("rule@delta", ...), manual("rule@delta" => path["read", ...], ...), observe("rule@delta" => path, ...), recursion(bitvector_closure))`.
/// Each section is optional. `resume_passes` selects the generated GPU resume-pass plan
/// (two passes unless `=> passes`, at least two) and cannot replace a manual
/// version. Observers may accompany either. A manual hook lists the hole inputs
/// it takes, in its parameter order, as read descriptions (`delta R`,
/// `R[columns]`, `keys R`; the scan first): the printer binds them by description
/// and rejects a missing or undeclared input.
/// Guarded linear propagation over input edges and private closures read
/// only for cycle membership are planned automatically.
/// `recursion(rounds)` keeps ordinary rounds; `recursion(bitvector_closure)` requests
/// immediate per-key closure for all supported linear strata.
/// `recursion(adaptive, 1, 3)` restricts automatic selection to the listed
/// Seminaive step variants and checks their eligibility on replay.
/// `balance_expansions` requests grid-wide lists for eligible first and final expansions.
/// `work_sharing` allows the listed versions to retain eligible expansion pools.
/// An empty list requests private expansion throughout. Cooperative witness
/// chains retain their pools, and resume-pass versions use separate descriptors.
/// `resident("Edge", ...)` binds immutable numeric EDB declarations to borrowed
/// `ResidentInput` handles. Other inputs and all derived relations stay fresh.
/// Without a list the ordinary structural selection applies. An allowlisted
/// version can still lose its pool, e.g. a single expansion without CompactRoots.
#[proc_macro]
pub fn print_rounds(input: TokenStream) -> TokenStream {
    cq_stage::pass::<cq_lang_datalog_round::Program, syn::Expr>(input.into(), |source, args| {
        cq_gpu_datalog_core::print::pass(source, &hooks(args)?)
    })
    .into()
}

fn hooks(args: proc_macro2::TokenStream) -> syn::Result<cq_gpu_datalog_core::print::HoleHooks> {
    use syn::parse::{ParseStream, Parser};
    let parse = |input: ParseStream| {
        let mut hooks = cq_gpu_datalog_core::print::HoleHooks::default();
        while !input.is_empty() {
            let name: syn::Ident = input.parse()?;
            if name == "recursion" {
                let content;
                syn::parenthesized!(content in input);
                let strategy: syn::Ident = content.parse()?;
                use cq_gpu_datalog_core::print::Recursion;
                let plan = if strategy == "adaptive" {
                    let mut variants = std::collections::BTreeSet::new();
                    loop {
                        content.parse::<syn::Token![,]>()?;
                        let index: syn::Index = content.parse()?;
                        if !variants.insert(index.index as usize) {
                            return Err(syn::Error::new_spanned(index, "duplicate adaptive recursion variant"));
                        }
                        if content.is_empty() { break; }
                    }
                    Recursion::Adaptive(variants)
                } else if strategy == "bitvector_closure" && content.is_empty() {
                    Recursion::BitvectorClosure
                } else if strategy == "rounds" && content.is_empty() {
                    Recursion::Rounds
                } else {
                    return Err(syn::Error::new_spanned(strategy, "expected recursion(bitvector_closure), recursion(rounds) or recursion(adaptive, variants...)"));
                };
                if hooks.recursion.replace(plan).is_some() {
                    return Err(syn::Error::new_spanned(strategy, "duplicate recursion strategy"));
                }
                if !input.is_empty() {
                    input.parse::<syn::Token![,]>()?;
                }
                continue;
            }
            if name != "resume_passes" && name != "manual" && name != "observe" && name != "balance_expansions" && name != "work_sharing" && name != "resident" {
                return Err(syn::Error::new_spanned(name, "expected resume_passes(...), balance_expansions(...), work_sharing(...), resident(...), manual(...), observe(...) or recursion(bitvector_closure)"));
            }
            let content;
            syn::parenthesized!(content in input);
            if name == "work_sharing" {
                hooks.work_sharing.get_or_insert_with(Default::default);
            }
            while !content.is_empty() {
                let label: syn::LitStr = content.parse()?;
                let key = label.value();
                let duplicate = if name == "resident" {
                    !hooks.resident.insert(key)
                } else if name == "balance_expansions" {
                    !hooks.balance_expansions.insert(key)
                } else if name == "work_sharing" {
                    !hooks.work_sharing.as_mut().expect("the work_sharing section is recorded").insert(key)
                } else if name == "resume_passes" {
                    let passes = if content.peek(syn::Token![=>]) {
                        content.parse::<syn::Token![=>]>()?;
                        let passes: syn::LitInt = content.parse()?;
                        let value: u32 = passes.base10_parse()?;
                        if value < 2 {
                            return Err(syn::Error::new_spanned(passes, "`resume_passes` needs at least two passes"));
                        }
                        value
                    } else {
                        2
                    };
                    hooks.resume_passes.insert(key, passes).is_some()
                } else {
                    content.parse::<syn::Token![=>]>()?;
                    let path: syn::Path = content.parse()?;
                    if name == "manual" {
                        let list;
                        syn::bracketed!(list in content);
                        let reads = syn::punctuated::Punctuated::<syn::LitStr, syn::Token![,]>::parse_terminated(&list)?
                            .iter()
                            .map(syn::LitStr::value)
                            .collect();
                        let hook = cq_gpu_datalog_core::print::ManualHook { path, reads };
                        hooks.manual.insert(key, hook).is_some()
                    } else {
                        hooks.observe.insert(key, path).is_some()
                    }
                };
                if duplicate {
                    let message = format!("duplicate {name} label `{}`", label.value());
                    return Err(syn::Error::new_spanned(label, message));
                }
                if !content.is_empty() {
                    content.parse::<syn::Token![,]>()?;
                }
            }
            if !input.is_empty() {
                input.parse::<syn::Token![,]>()?;
            }
        }
        Ok(hooks)
    };
    parse.parse2(args)
}

#[proc_macro]
pub fn bind_inputs(input: TokenStream) -> TokenStream {
    cq_stage::Structures::<cq_lang_structures::physical::Program, cq_lang_structures::Program>::rewrite(
        input.into(),
        |physical: &cq_lang_structures::physical::Program, source: &cq_lang_structures::Program, args| {
            let target = cq_gpu_datalog_core::bind_inputs(physical, source, args)?;
            Ok((physical.clone(), target))
        },
    )
    .into()
}

#[proc_macro]
pub fn bind_round(input: TokenStream) -> TokenStream {
    cq_stage::rewrite::<cq_lang_datalog_round::Program>(
        input.into(),
        cq_gpu_datalog_core::bindings::rewrite,
    )
    .into()
}

#[cfg(test)]
mod tests {
    use super::hooks;

    #[test]
    fn resume_pass_labels_are_bare_strings_with_optional_passes_and_can_be_observed() {
        let parsed = hooks(r#"observe("A@0" => watch), resume_passes("A@0", "B@seed" => 3,)"#.parse().unwrap()).unwrap();
        assert_eq!(parsed.resume_passes.len(), 2);
        assert!(parsed.resume_passes.get("A@0") == Some(&2) && parsed.observe.contains_key("A@0"));
        assert_eq!(parsed.resume_passes.get("B@seed"), Some(&3));
        assert!(hooks(r#"resume_passes("A@0" => watch)"#.parse().unwrap()).is_err());
        assert!(hooks(r#"resume_passes("A@0" => 1)"#.parse().unwrap()).is_err());
    }

    #[test]
    fn rejects_duplicate_resume_pass_labels_across_sections() {
        let error = hooks(r#"resume_passes("A@0"), resume_passes("A@0")"#.parse().unwrap()).err().unwrap();
        assert!(error.to_string().contains("duplicate resume_passes label `A@0`"));
    }

    #[test]
    fn an_empty_work_sharing_allowlist_differs_from_an_omitted_section() {
        assert!(hooks(r#"balance_expansions("A@0")"#.parse().unwrap()).unwrap().work_sharing.is_none());
        assert!(hooks("work_sharing()".parse().unwrap()).unwrap().work_sharing.is_some_and(|share| share.is_empty()));
        let parsed = hooks(r#"recursion(bitvector_closure), work_sharing("A@0", "B@seed")"#.parse().unwrap()).unwrap();
        use cq_gpu_datalog_core::print::Recursion;
        assert!(parsed.recursion == Some(Recursion::BitvectorClosure) && parsed.work_sharing.is_some_and(|share| share.len() == 2 && share.contains("B@seed")));
        assert_eq!(hooks("recursion(rounds)".parse().unwrap()).unwrap().recursion, Some(Recursion::Rounds));
        assert_eq!(hooks("recursion(adaptive, 5, 1)".parse().unwrap()).unwrap().recursion,
            Some(Recursion::Adaptive([1, 5].into())));
        assert!(hooks("recursion(adaptive, 1, 1)".parse().unwrap()).is_err());
        assert!(hooks("recursion(bitvector_closure), recursion(rounds)".parse().unwrap()).is_err());
        let error = hooks(r#"work_sharing("A@0"), work_sharing("A@0")"#.parse().unwrap()).err().unwrap();
        assert!(error.to_string().contains("duplicate work_sharing label `A@0`"));
    }

    #[test]
    fn manual_hooks_declare_their_inputs_in_parameter_order() {
        let parsed = hooks(r#"manual("A@0" => my::hole["delta A", "E[1, 0]"])"#.parse().unwrap()).unwrap();
        assert_eq!(parsed.manual["A@0"].reads, ["delta A", "E[1, 0]"]);
        assert!(hooks(r#"manual("A@0" => my::hole)"#.parse().unwrap()).is_err());
    }
}
