//! Time the sequential SCC intervals within Ascent's run(), after initial
//! index construction and before output conversion or validation.
#![recursion_limit = "2048"]
use datalog_codeql_blocks::{
    Blocks, Graph, Result,
    dominance::{self, Edge},
};
use std::{env, path::Path, time::Duration};

macro_rules! timed {
    ($program:ident) => {{
        $program.run();
        let elapsed: Duration = $program.scc_times.iter().sum();
        eprintln!("phase\tfixpoint\t{:.9}", elapsed.as_secs_f64());
    }};
}

// Keep the exact two closure plans from the GPU engine. In particular,
// parent is a relation, not a map: 417 FFmpeg nodes have multiple parents.
macro_rules! closure {
    ($name:ident, $engine:path, {$($body:tt)*}) => {
        pub fn $name(input: &[Edge], sources: std::ops::Range<usize>) -> Vec<Edge> {
            $engine! {
                struct Closure;
                relation parent(u32, u32);
                relation window(usize, usize);
                relation strict(u32, u32);
                $($body)*
            }
            let mut p = Closure {
                parent: input.iter().copied().collect(),
                window: [(sources.start, sources.end)].into_iter().collect(),
                ..Default::default()
            };
            timed!(p);
            p.strict.into_iter().collect()
        }
    };
}

macro_rules! blocks {
    ($name:ident, $engine:path, {$($walk:tt)*}, {$($reach:tt)*}) => {
        pub fn $name(graph: Graph) -> Blocks {
            $engine! {
                struct Analysis;
                relation node(u32);
                relation ext(u32,u32);
                relation adapt(u32,u32);
                relation root(u32);
                relation body(u32);
                relation handler(u32,u32);
                relation incoming(u32);
                relation outgoing(u32);
                relation split(u32);
                relation start(u32);
                relation step(u32,u32);
                relation primitive(u32,u32,u32);
                relation continues(u32);
                relation primitive_edge(u32,u32);
                relation has_pred(u32);
                relation extra(u32);
                relation entry(u32);
                relation broken(u32);
                relation relabel(u32,u32,u32);
                relation member(u32,u32,u32);
                relation next(u32);
                relation last(u32,u32,u32);
                relation length(u32,u32);
                relation edge(u32,u32);
                relation path(u32,u32);
                relation in_loop(u32);
                relation reached(u32);
                relation reached_node(u32);
                relation reachable(u32);
                relation unreachable(u32);

                incoming(n) <-- ext(_,n);
                outgoing(n) <-- ext(n,_);
                split(n) <-- ext(n,a), ext(n,b), if a != b, node(n), node(a), node(b);
                start(n) <-- root(n);
                start(n) <-- ext(a,n), ext(b,n), if a != b;
                start(n) <-- split(a), ext(a,n);
                start(n) <-- outgoing(n), !incoming(n);
                step(a,n) <-- ext(a,n), !start(n);
                $($walk)*
                continues(n) <-- step(n,_);
                primitive_edge(b,s) <-- primitive(n,b,_), !continues(n), ext(n,s), start(s);
                has_pred(n) <-- adapt(_,n);
                extra(n) <-- node(n), outgoing(n), !has_pred(n), !start(n);
                entry(n) <-- start(n), node(n);
                entry(n) <-- extra(n);
                broken(b) <-- primitive(n,b,_), extra(n);
                relabel(b,b,0) <-- broken(b), entry(b);
                relabel(b,b,0) <-- extra(b);
                relabel(n,b,p+1) <-- relabel(a,b,p), ext(a,n), node(n), !entry(n);
                member(n,b,p) <-- primitive(n,b,p), !broken(b), entry(b), node(n);
                member(n,b,p) <-- relabel(n,b,p);
                next(n) <-- ext(n,a), node(a), !entry(a);
                last(n,b,p) <-- member(n,b,p), !next(n);
                length(b,p+1) <-- last(_,b,p);
                edge(b,s) <-- last(n,b,_), adapt(n,s), entry(s);
                path(b,s) <-- edge(b,s);
                path(b,t) <-- path(b,s), edge(s,t);
                in_loop(b) <-- path(b,b);
                reached(b) <-- entry(b), body(b);
                reached(h) <-- reached(b), member(t,b,_), handler(h,t), entry(h);
                reached(s) <-- reached(b), edge(b,s);
                unreachable(n) <-- member(n,b,_), !reached(b);
                $($reach)*
                reachable(n) <-- node(n), !incoming(n), !outgoing(n);
            }
            let mut p = Analysis {
                node: graph.nodes.into_iter().collect(),
                ext: graph.extended.into_iter().collect(),
                adapt: graph.adapted.into_iter().collect(),
                root: graph.roots.into_iter().collect(),
                body: graph.bodies.into_iter().collect(),
                handler: graph.handlers.into_iter().collect(),
                ..Default::default()
            };
            timed!(p);
            Blocks {
                primitive_members: p.primitive.into_iter().map(Into::into).collect(),
                primitive_edges: p.primitive_edge.into_iter().map(Into::into).collect(),
                members: p.member.into_iter().map(Into::into).collect(),
                edges: p.edge.into_iter().map(Into::into).collect(),
                lengths: p.length.into_iter().map(Into::into).collect(),
                reachable_blocks: p.reached.into_iter().map(Into::into).collect(),
                loop_blocks: p.in_loop.into_iter().map(Into::into).collect(),
                reachable_nodes: p.reachable.into_iter().map(Into::into).collect(),
                unreachable_nodes: p.unreachable.into_iter().map(Into::into).collect(),
            }
        }
    };
}

macro_rules! engine {
    ($module:ident, $engine:path) => {
        mod $module {
            use super::*;
            closure!(linear, $engine, {
                strict(n,d) <-- window(lo,hi), parent(n,d), if (*lo..*hi).contains(&(*n as usize));
                strict(n,d) <-- strict(n,p), parent(p,d);
            });
            closure!(seeded, $engine, {
                relation two(u32,u32);
                relation four(u32,u32);
                relation eight(u32,u32);
                relation up_to_two(u32,u32);
                relation up_to_four(u32,u32);
                two(n,d) <-- parent(n,p), parent(p,d);
                four(n,d) <-- two(n,p), two(p,d);
                eight(n,d) <-- four(n,p), four(p,d);
                up_to_two(n,d) <-- parent(n,d);
                up_to_two(n,d) <-- two(n,d);
                up_to_four(n,d) <-- up_to_two(n,d);
                up_to_four(n,d) <-- two(n,p), up_to_two(p,d);
                strict(n,d) <-- window(lo,hi), up_to_four(n,d), if (*lo..*hi).contains(&(*n as usize));
                strict(n,d) <-- window(lo,hi), four(n,p), if (*lo..*hi).contains(&(*n as usize)), up_to_four(p,d);
                strict(n,d) <-- strict(n,p), eight(p,d);
            });
            blocks!(walk, $engine, {
                primitive(b,b,0) <-- start(b);
                primitive(n,b,p+1) <-- primitive(a,b,p), step(a,n);
            }, {
                reached_node(n) <-- root(n);
                reached_node(n) <-- reached_node(a), adapt(a,n);
                reachable(n) <-- reached_node(n);
            });
            blocks!(contract, $engine, {
                relation two(u32,u32);
                relation four(u32,u32);
                relation eight(u32,u32);
                relation sixteen(u32,u32);
                relation anchor(u32,u32,u32);
                relation every8(u32,u32,u32);
                relation every4(u32,u32,u32);
                relation every2(u32,u32,u32);
                two(x,z) <-- step(x,y), step(y,z);
                four(x,z) <-- two(x,y), two(y,z);
                eight(x,z) <-- four(x,y), four(y,z);
                sixteen(x,z) <-- eight(x,y), eight(y,z);
                anchor(b,b,0) <-- start(b);
                anchor(n,b,p+16) <-- anchor(a,b,p), sixteen(a,n);
                every8(n,b,p) <-- anchor(n,b,p);
                every8(n,b,p+8) <-- anchor(a,b,p), eight(a,n);
                every4(n,b,p) <-- every8(n,b,p);
                every4(n,b,p+4) <-- every8(a,b,p), four(a,n);
                every2(n,b,p) <-- every4(n,b,p);
                every2(n,b,p+2) <-- every4(a,b,p), two(a,n);
                primitive(n,b,p) <-- every2(n,b,p);
                primitive(n,b,p+1) <-- every2(a,b,p), step(a,n);
            }, {
                reached_node(n) <-- root(n);
                reached_node(s) <-- reached_node(b), edge(b,s);
                reachable(b) <-- reached_node(b);
                reachable(n) <-- reached_node(b), member(n,b,_), has_pred(n);
            });
        }
    };
}

engine!(seq, ascent::ascent);
engine!(par, ascent::ascent_par);

fn main() -> Result<()> {
    let args: Vec<_> = env::args().skip(1).collect();
    let usage = "usage: codeql-blocks-ascent seq|par walk|contract DIR  OR  seq|par linear|seeded FILE.u32 ...";
    if args.len() < 3 {
        return Err(usage.into());
    }
    let parallel = match args[0].as_str() {
        "seq" => false,
        "par" => true,
        _ => return Err(usage.into()),
    };
    eprintln!(
        "engine\t{}\tthreads={}",
        args[0],
        if parallel {
            rayon::current_num_threads()
        } else {
            1
        }
    );
    for input in &args[2..] {
        let path = Path::new(input);
        eprintln!("plan\t{}\t{}", args[1], input);
        match args[1].as_str() {
            "walk" | "contract" if args.len() == 3 => {
                let graph = datalog_codeql_blocks::load(path)?;
                let run = match (parallel, args[1].as_str()) {
                    (true, "contract") => par::contract,
                    (false, "contract") => seq::contract,
                    (true, _) => par::walk,
                    (false, _) => seq::walk,
                };
                datalog_codeql_blocks::verify(path, run(graph))?;
            }
            "linear" | "seeded" => {
                let edges = dominance::load(path)?;
                let run = match (parallel, args[1].as_str()) {
                    (true, "seeded") => par::seeded,
                    (false, "seeded") => seq::seeded,
                    (true, _) => par::linear,
                    (false, _) => seq::linear,
                };
                let mut count = 0usize;
                for sources in dominance::windows(path, &edges)? {
                    let pairs = run(&edges, sources.clone());
                    count += pairs.len();
                    dominance::verify(&edges, pairs, sources)?;
                }
                eprintln!("exact\t{}\t{count}", args[1]);
            }
            _ => return Err(usage.into()),
        }
    }
    Ok(())
}
