//! CodeQL 2.25.5, cpp/controlflow/{internal/PrimitiveBasicBlocks,BasicBlocks,
//! internal/ConstantExprs}.qll. Both plans take the same extended and pruned
//! node-level CFGs. No block labels, lengths or reachability facts are inputs.
#![recursion_limit = "4096"]
#![allow(non_snake_case, unused_variables)]

#[cfg(not(feature = "counts"))]
pub use datalog_codeql_blocks::Blocks as Output;
#[cfg(feature = "counts")]
pub type Output = [(&'static str, usize); 9];

macro_rules! plan {
    ($($args:tt)*) => {
        #[cfg(not(feature = "counts"))]
        emit_plan!([], $($args)*);
        #[cfg(feature = "counts")]
        emit_plan!([(counts)], $($args)*);
    };
}

#[cfg_attr(cq_plan_slots, cq_datalog::plan_template(cq_datalog::datalog, gpu, [blocks.$name]))]
macro_rules! emit_plan {
    ([$($options:tt)*], $name:ident, {$($decl:tt)*}, {$($walk:tt)*}, {$($reach:tt)*}) => {
        pub mod $name {
        use super::Output;
        use datalog_codeql_blocks::Graph;

        #[cfg(not(feature = "counts"))]
        pub fn run(graph: Graph) -> Output {
            run_borrowed(&graph)
        }

        pub fn run_borrowed(graph: &Graph) -> Output {
            let (Primitive, PEdge, Member, Edge, Length, Reached, Loop, Reachable, Unreachable) = cq_datalog::datalog! {
                pipeline {
                    seminaive = ::cq_datalog::passes::seminaive(driver(delta_first););
                    storage_rewrites = [::cq_datalog_canonical::canonical(ordered), ::cq_gpu_datalog::device_storage];
                    cq = pipeline {
                        physical = [::cq_gpu_sequence::capture_constants];
                        structures = [::cq_gpu_datalog::bind_inputs, ::cq_gpu_sequence::bind_runs, ::cq_gpu_sequence::select_catalog];
                        sequence = ::mini_linq::passes::sequence;
                        decompose = [::cq_gpu_sequence::decompose, ::cq_gpu_sequence::output(reserve_previous), ::cq_gpu_sequence::roots(spread)];
                        stage = ::cq_gpu_sequence::stage;
                        grade = ::cq_gpu_sequence::machine_grade;
                        print = ::cq_gpu_sequence::translate_arena;
                    };
                    terminals = [::cq_gpu_sequence::translate_arena => batch];
                    round = [::cq_gpu_datalog::bind_round(binding = 5, head_cursor)];
                    print = ::cq_gpu_datalog::print_rounds $($options)*;
                }
                struct CppBlocks;
                relation Node(n:u32) = (graph.nodes);
                relation Ext(a:u32,b:u32) = (graph.extended);
                relation Adapt(a:u32,b:u32) = (graph.adapted);
                relation Root(n:u32) = (graph.roots);
                relation Body(n:u32) = (graph.bodies);
                relation Catch(h:u32,t:u32) = (graph.handlers);
                relation Incoming(n:u32);
                relation Outgoing(n:u32);
                relation Split(n:u32);
                relation Start(n:u32);
                relation Step(a:u32,b:u32);
                $($decl)*
                relation Primitive(n:u32,b:u32,p:u32);
                relation Continues(n:u32);
                relation PEdge(b:u32,s:u32);
                relation HasPred(n:u32);
                relation Extra(n:u32);
                relation Entry(n:u32);
                relation Broken(b:u32);
                relation Relabel(n:u32,b:u32,p:u32);
                relation Member(n:u32,b:u32,p:u32);
                relation Next(n:u32);
                relation Last(n:u32,b:u32,p:u32);
                relation Length(b:u32,l:u32);
                relation Edge(b:u32,s:u32);
                relation Path(b:u32,s:u32);
                relation Loop(b:u32);
                relation Reached(b:u32);
                relation ReachedNode(n:u32);
                relation Reachable(n:u32);
                relation Unreachable(n:u32);
                output Primitive, PEdge, Member, Edge, Length, Reached, Loop, Reachable, Unreachable;

                // PrimitiveBasicBlocks.qll:31-89. Existence of two distinct
                // endpoints implements strictcount > 1 under set semantics.
                Incoming(n) :- Ext(_,n);
                Outgoing(n) :- Ext(n,_);
                Split(n) :- Ext(n,a), Ext(n,b), where a != b, Node(n), Node(a), Node(b);
                Start(n) :- Root(n);
                Start(n) :- Ext(a,n), Ext(b,n), where a != b;
                Start(n) :- Split(a), Ext(a,n);
                Start(n) :- Outgoing(n), !Incoming(n);
                Step(a,n) :- Ext(a,n), !Start(n);
                $($walk)*
                Continues(n) :- Step(n,_);
                PEdge(b,s) :- Primitive(n,b,_), !Continues(n), Ext(n,s), Start(s);

                // BasicBlocks.qll:60-131. A pruned incoming edge can split a
                // block. Reuse unsplit members, just as the QL implementation does.
                HasPred(n) :- Adapt(_,n);
                Extra(n) :- Node(n), Outgoing(n), !HasPred(n), !Start(n);
                Entry(n) :- Start(n), Node(n);
                Entry(n) :- Extra(n);
                Broken(b) :- Primitive(n,b,_), Extra(n);
                Relabel(b,b,p) :- Broken(b), Entry(b), let p: u32 = 0;
                Relabel(b,b,p) :- Extra(b), let p: u32 = 0;
                Relabel(n,b,q) :- Relabel(a,b,p), Ext(a,n), Node(n), !Entry(n), let q: u32 = *p + 1;
                Member(n,b,p) :- Primitive(n,b,p), !Broken(b), Entry(b), Node(n);
                Member(n,b,p) :- Relabel(n,b,p);
                // An internal node has exactly one following member. Its
                // absence identifies position length-1, including singleton blocks.
                Next(n) :- Ext(n,a), Node(a), !Entry(a);
                Last(n,b,p) :- Member(n,b,p), !Next(n);
                Length(b,l) :- Last(_,b,p), let l: u32 = *p + 1;
                Edge(b,s) :- Last(n,b,_), Adapt(n,s), Entry(s);

                // BasicBlocks.qll:224-253. Positive closure, not reflexive.
                Path(b,s) :- Edge(b,s);
                Path(b,t) :- Path(b,s), Edge(s,t);
                Loop(b) :- Path(b,b);
                Reached(b) :- Entry(b), Body(b);
                Reached(h) :- Reached(b), Member(t,b,_), Catch(h,t), Entry(h);
                Reached(s) :- Reached(b), Edge(b,s);
                Unreachable(n) :- Member(n,b,_), !Reached(b);
                // ConstantExprs.qll:56-60,308-314. Isolated nodes are
                // reachable here: this is NOT the complement of unreachable().
                $($reach)*
                Reachable(n) :- Node(n), !Incoming(n), !Outgoing(n);
            };
            #[cfg(feature = "counts")]
            let out = [
                ("primitiveMembers", Primitive),
                ("primitiveEdges", PEdge),
                ("members", Member),
                ("edges", Edge),
                ("lengths", Length),
                ("reachableBlocks", Reached),
                ("loopBlocks", Loop),
                ("reachableNodes", Reachable),
                ("unreachableNodes", Unreachable),
            ];
            #[cfg(not(feature = "counts"))]
            let out = Output {
                primitive_members: Primitive.map(|r| [r.0,r.1,r.2]).collect(),
                primitive_edges: PEdge.map(|r| [r.0,r.1]).collect(),
                members: Member.map(|r| [r.0,r.1,r.2]).collect(),
                edges: Edge.map(|r| [r.0,r.1]).collect(),
                lengths: Length.map(|r| [r.0,r.1]).collect(),
                reachable_blocks: Reached.map(|r| [r.0]).collect(),
                loop_blocks: Loop.map(|r| [r.0]).collect(),
                reachable_nodes: Reachable.map(|r| [r.0]).collect(),
                unreachable_nodes: Unreachable.map(|r| [r.0]).collect(),
            };
            out
        }
        }
    };
}

plan!(linear, {}, {
    Primitive(b,b,p) :- Start(b), let p: u32 = 0;
    Primitive(n,b,q) :- Primitive(a,b,p), Step(a,n), let q: u32 = *p + 1;
}, {
    ReachedNode(n) :- Root(n);
    ReachedNode(n) :- ReachedNode(a), Adapt(a,n);
    Reachable(n) :- ReachedNode(n);
});

// Step cannot cross an entry, hence powers of Step remain partial functions
// on block interiors. Walk anchors 16 positions apart. Expand bits 3..0 of
// the offset independently, so even a short final segment needs no padding.
include!("../../../../applications/codeql-blocks/gpu/src/stride.rs");

stride_plan!(stride, {
    ReachedNode(n) :- Root(n);
    ReachedNode(n) :- ReachedNode(a), Adapt(a,n);
    Reachable(n) :- ReachedNode(n);
});

// Traverse only the contracted CFG. Each internal node has one extended
// predecessor. If that edge is pruned, Extra starts a new block unless
// the node is a terminal; HasPred excludes exactly those pruned terminals.
// Keep Root independent of Body: node reachability seeds handlers directly.
stride_plan!(contract, {
    ReachedNode(b) :- Root(b);
    ReachedNode(s) :- ReachedNode(b), Edge(b,s);
    Reachable(b) :- ReachedNode(b);
    Reachable(n) :- ReachedNode(b), Member(n,b,_), HasPred(n);
});
