use cq_stage::{Language, OutputConsumer};
use cq_stage_schedule::{Boundary, Queue, Registry};
use proc_macro2::TokenStream;
use quote::{ToTokens, quote};
use syn::{LitInt, Token, parse::Parse, parse::ParseStream, parse_quote};

// A private image package. Layout passes may change row padding, never payload size.
#[derive(Clone, Debug, PartialEq, Eq)]
struct Row<const ALIGN: u32> {
    bytes: u32,
    pitch: u32,
    consumer: Option<OutputConsumer>,
}

type Raw = Row<1>;
type Packed = Row<4>;
type Dma = Row<16>;

impl<const ALIGN: u32> Parse for Row<ALIGN> {
    fn parse(input: ParseStream<'_>) -> syn::Result<Self> {
        let bytes = input.parse::<LitInt>()?.base10_parse()?;
        input.parse::<Token![,]>()?;
        Ok(Self {
            bytes,
            pitch: input.parse::<LitInt>()?.base10_parse()?,
            consumer: OutputConsumer::parse_optional(input)?,
        })
    }
}

impl<const ALIGN: u32> ToTokens for Row<ALIGN> {
    fn to_tokens(&self, tokens: &mut TokenStream) {
        let Self {
            bytes,
            pitch,
            consumer,
        } = self;
        tokens.extend(quote!(#bytes, #pitch #consumer));
    }
}

impl<const ALIGN: u32> Language for Row<ALIGN> {
    fn check(&self) -> syn::Result<()> {
        if self.pitch < self.bytes || self.pitch % ALIGN != 0 {
            return Err(syn::Error::new_spanned(self, "invalid row pitch"));
        }
        Ok(())
    }

    fn check_rewrite(source: &Self, target: &Self) -> syn::Result<()> {
        if source.bytes != target.bytes {
            return Err(syn::Error::new_spanned(target, "changed payload size"));
        }
        Ok(())
    }

    fn output_consumer(&self) -> Option<&OutputConsumer> {
        self.consumer.as_ref()
    }
}

impl Boundary for Dma {
    type Program = Self;

    fn path() -> syn::Path {
        parse_quote!(image::restore)
    }

    fn fresh(input: &Self) -> Self {
        input.clone()
    }

    fn same(input: &Self, other: &Self) -> bool {
        input == other
    }

    fn packet(_: &Self, output: &Self) -> TokenStream {
        output.to_token_stream()
    }

    fn restore(_: &Self, args: TokenStream) -> syn::Result<Self> {
        syn::parse2(args)
    }
}

#[derive(Debug, PartialEq, Eq)]
struct Padding(u32);

// Prefix.report: encode the publishing instruction's index in the actual
// report. A consumed input carries the next index, not the producer's.
fn transition<const IN: u32, const OUT: u32>(
    reg: &mut Registry,
    path: syn::Path,
) -> syn::Result<()> {
    reg.step(path, |row: &Row<IN>, args, ctx| {
        let action = syn::parse2::<LitInt>(args)?.base10_parse::<usize>()?;
        match action {
            0 => {}
            1 => ctx.report(|| {
                Ok(Packed {
                    bytes: row.bytes,
                    pitch: row.pitch,
                    consumer: None,
                })
            })?,
            2 => ctx.report_input::<Packed>()?,
            _ => unreachable!(),
        }
        Ok(Row::<OUT> {
            bytes: row.bytes,
            pitch: row.pitch + 4,
            consumer: None,
        })
    })
}

#[test]
fn linked_reports_match_provenance() -> syn::Result<()> {
    use std::fmt::Write;
    let mut registry = Registry::default();
    transition::<1, 1>(&mut registry, parse_quote!(aa))?;
    transition::<1, 4>(&mut registry, parse_quote!(ab))?;
    transition::<4, 1>(&mut registry, parse_quote!(ba))?;
    transition::<4, 4>(&mut registry, parse_quote!(bb))?;
    let source: Raw = parse_quote!(0, 0);
    let mut proof = String::from(
        "From Stdlib Require Import List.\nFrom Calculus Require Prefix.\nImport ListNotations.\n",
    );
    for case in 0..216 {
        let mut ops = Vec::new();
        let mut trace = Vec::new();
        let mut input = false;
        let mut digits = case;
        for _ in 0..3 {
            let output = digits % 2 != 0;
            let action = digits / 2 % 3;
            digits /= 6;
            let path: syn::Path = match (input, output) {
                (false, false) => parse_quote!(aa),
                (false, true) => parse_quote!(ab),
                (true, false) => parse_quote!(ba),
                (true, true) => parse_quote!(bb),
            };
            ops.push(cq_stage::Invocation {
                path,
                arguments: quote!(#action),
            });
            let name = ["Silent", "Direct", "ReportInput"][action];
            trace.push(format!("Prefix.observe {input} {output} Prefix.{name}"));
            input = output;
        }
        let mut expected = Vec::new();
        for owner in 0..=3 {
            let pipeline = cq_stage::Pipeline {
                passes: ops.clone(),
                ..Default::default()
            };
            let report =
                registry.observe::<Packed>(Queue::new(&source, pipeline), 3, Some(owner))?;
            expected
                .push(report.map_or_else(|| "None".into(), |r| format!("Some {}", r.pitch / 4)));
        }
        writeln!(proof, "Example prefix_{case} : map (fun i => Prefix.report true i [{}]) [0;1;2;3] = [{}]. Proof. vm_compute. reflexivity. Qed.", trace.join(";"), expected.join(";")).unwrap();
    }
    if let Some(path) = std::env::var_os("CQ_ROCQ_PREFIX") {
        std::fs::write(path, proof).unwrap();
    }
    Ok(())
}

fn image() -> syn::Result<Registry> {
    let mut reg = Registry::default();
    reg.step(parse_quote!(image::pack), |row: &Raw, args, ctx| {
        let pitch = syn::parse2::<LitInt>(args)?.base10_parse::<u32>()?;
        ctx.report(|| Ok(Padding(pitch.saturating_sub(row.bytes))))?;
        Ok(Packed {
            bytes: row.bytes,
            pitch,
            consumer: row.consumer.clone(),
        })
    })?;
    reg.step(parse_quote!(image::pad), |_: &Packed, args, ctx| {
        let row: Packed = syn::parse2(args)?;
        ctx.report(|| Ok(Padding(row.pitch.saturating_sub(row.bytes))))?;
        Ok(row)
    })?;
    reg.step(parse_quote!(image::upload), |row: &Packed, _, ctx| {
        ctx.report_input::<Packed>()?;
        let consumer = ctx.bind_consumer().or_else(|| row.consumer.clone());
        ctx.report(|| {
            consumer
                .clone()
                .ok_or_else(|| syn::Error::new_spanned(row, "no screen bound"))
        })?;
        Ok(Dma {
            bytes: row.bytes,
            pitch: row.pitch.next_multiple_of(16),
            consumer,
        })
    })?;
    reg.step(parse_quote!(image::download), |row: &Dma, _, ctx| {
        let packed = Packed {
            bytes: row.bytes,
            pitch: row.pitch,
            consumer: row.consumer.clone(),
        };
        ctx.report(|| Ok(packed.clone()))?;
        Ok(packed)
    })?;
    reg.boundary::<Dma>()?;
    Ok(reg)
}

#[test]
fn direct_reports_and_consumed_operands_have_distinct_owners() -> syn::Result<()> {
    let reg = image()?;
    let source: Raw = parse_quote!(5, 5);
    let queue = || {
        Queue::new(
            &source,
            parse_quote!(pipeline {
                image::pack(8), image::pad(5, 12), image::upload,
                image::download, image::upload, device::submit
            }),
        )
    };
    assert_eq!(reg.observe::<Padding>(queue(), 5, None)?, Some(Padding(7)));
    assert_eq!(
        reg.observe::<Padding>(queue(), 5, Some(0))?,
        Some(Padding(3))
    );
    // Only asking for the upload's screen report requires a screen.
    assert_eq!(
        reg.observe::<OutputConsumer>(queue(), 5, Some(2))
            .unwrap_err()
            .to_string(),
        "no screen bound"
    );

    // The producer is not a report until a consumer actually accepts its operand.
    assert_eq!(reg.observe::<Packed>(queue(), 2, Some(0))?, None);
    assert_eq!(
        reg.observe::<Packed>(queue(), 5, Some(0))?,
        Some(parse_quote!(5, 12))
    );
    // Upload produced Dma. A later direct writer returning Packed, even followed
    // by another upload, cannot turn that earlier invocation into a producer.
    assert_eq!(reg.observe::<Packed>(queue(), 5, Some(2))?, None);
    assert_eq!(
        reg.observe::<Packed>(queue(), 5, Some(3))?,
        Some(parse_quote!(5, 16))
    );
    Ok(())
}

#[test]
fn a_private_graph_selects_and_replays_a_region_without_the_stock_planner() -> syn::Result<()> {
    use cq_schedule::symbolic::Bindings;
    use cq_stage_schedule::{Stages, residual};
    let mut lib = cq_schedule_graph::Library::<()>::default();
    lib.translation("pack", |raw: &Raw, args| {
        Ok(Packed {
            bytes: raw.bytes,
            pitch: syn::parse2::<LitInt>(args)?.base10_parse()?,
            consumer: None,
        })
    })?;
    lib.translation("upload", |packed: &Packed, _| {
        Ok(Dma {
            bytes: packed.bytes,
            pitch: packed.pitch.next_multiple_of(16),
            consumer: None,
        })
    })?;
    lib.rewrite("corrupt", |dma: &Dma, _| {
        Ok(Dma {
            bytes: 1,
            ..dma.clone()
        })
    })?;
    let registry = image()?;
    let input: Raw = parse_quote!(5, 5);
    let pipeline: cq_stage::Pipeline = parse_quote!(pipeline {
        image::pack(24), image::upload, device::submit
    });
    let (source, original, position) =
        registry.region::<Raw, Dma>(Queue::new(&input, pipeline.clone()))?;
    let graph = "alignment <- {wide, compact}; match alignment {
        wide => { fn(x) { p <- pack[24](x); d <- upload(p); return d; } }
        compact => { fn(x) { p <- pack[8](x); d <- upload(p); return d; } }
    }";
    let plan = || lib.search::<_, Dma, _>((), graph, || Ok(source.program.clone()));
    let (receipt, chosen) = plan()?
        .select(&Bindings::new(), |dma| Ok(dma.pitch))
        .unwrap();
    assert_eq!(receipt["alignment"], "compact");
    assert_eq!(plan()?.replay(&receipt).unwrap(), chosen);
    assert_eq!((original.pitch, chosen.pitch), (32, 16));
    let mut scheduled = pipeline;
    scheduled
        .passes
        .insert(position, residual::<Dma>(&original, &chosen)?.unwrap());
    let (restored, _) = registry.project::<Dma>(Queue::new(&input, scheduled))?;
    assert_eq!(restored, chosen);
    let bad = lib.compile_graph::<Dma, Dma, _>((), "fn(x) { y <- corrupt(x); return y; }")?;
    assert_eq!(bad(chosen).unwrap_err().to_string(), "changed payload size");
    Ok(())
}

#[test]
fn a_wrapped_rewrite_preserves_the_continuation_slot() -> syn::Result<()> {
    let mut reg = image()?;
    reg.before(
        parse_quote!(image::expand),
        |args| Ok((syn::parse2(args)?, quote!(32))),
        |row: &Dma, args, _| {
            Ok(Dma {
                pitch: syn::parse2::<LitInt>(args)?.base10_parse()?,
                ..row.clone()
            })
        },
    )?;
    let source: Raw = parse_quote!(5, 5);
    let queue = || {
        Queue::new(
            &source,
            parse_quote!(pipeline {
                image::pack(8), image::upload, image::expand(image::download)
            }),
        )
    };
    let (result, position) = reg.project::<Dma>(queue())?;
    assert_eq!(position, 2);
    assert_eq!(result.pitch, 32);
    let direct = reg.observe::<Packed>(queue(), 3, Some(2))?.unwrap();
    assert_eq!(direct.pitch, 32);
    Ok(())
}

#[test]
fn reports_do_not_bypass_language_or_rewrite_checks() -> syn::Result<()> {
    let reg = image()?;
    let source: Raw = parse_quote!(5, 5);
    let invalid = Queue::new(&source, parse_quote!(pipeline { image::pack(9) }));
    assert_eq!(
        reg.observe::<Padding>(invalid, 1, None)
            .unwrap_err()
            .to_string(),
        "invalid row pitch"
    );
    let changed = Queue::new(
        &source,
        parse_quote!(pipeline { image::pack(8), image::pad(6, 12) }),
    );
    assert_eq!(
        reg.observe::<Padding>(changed, 2, None)
            .unwrap_err()
            .to_string(),
        "changed payload size"
    );
    Ok(())
}

#[test]
fn region_captures_last_operand_and_pending_demand_before_binding() -> syn::Result<()> {
    let reg = image()?;
    let source: Raw = parse_quote!(5, 5);
    let demand: OutputConsumer = parse_quote!(output_consumer {
        "screen"; head ["red", "green"]; value_reads ["green"];
    });
    let queue = |tail: TokenStream| {
        Queue::new(
            &source,
            parse_quote!(pipeline {
                image::pack(8), image::pad(5, 12), image::upload, #tail device::submit
            } #demand),
        )
    };
    let (input, reference, position) = reg.region::<Packed, Dma>(queue(quote!()))?;
    assert_eq!(input.program, parse_quote!(5, 12));
    assert_eq!(input.consumer.as_ref(), Some(&demand));
    assert_eq!(reference, parse_quote!(5, 16 #demand));
    assert_eq!(position, 3);

    let residual = |row: &Dma| {
        let args = Dma::packet(&reference, row);
        queue(quote!(image::restore(#args),))
    };
    let alternative: Dma = parse_quote!(5, 32 #demand);
    let (restored, position) = reg.project::<Dma>(residual(&alternative))?;
    assert_eq!(restored, alternative);
    assert_eq!(position, 4);
    let changed = residual(&parse_quote!(6, 32 #demand));
    assert_eq!(
        reg.project::<Dma>(changed).unwrap_err().to_string(),
        "changed payload size"
    );
    Ok(())
}

#[test]
fn missing_paths_fail_linking_before_any_prefix_callback() -> syn::Result<()> {
    let mut reg = image()?;
    reg.step(
        parse_quote!(image::start),
        |_: &Raw, _, _| -> syn::Result<Packed> { panic!("ran an unlinked prefix") },
    )?;
    let source: Raw = parse_quote!(5, 5);
    let queue = || {
        Queue::new(
            &source,
            parse_quote!(pipeline { image::start, other::pad, image::upload }),
        )
    };
    assert!(reg.observe::<Packed>(queue(), 3, Some(0)).is_err());
    assert!(reg.project::<Dma>(queue()).is_err());
    assert!(reg.region::<Packed, Dma>(queue()).is_err());
    Ok(())
}
