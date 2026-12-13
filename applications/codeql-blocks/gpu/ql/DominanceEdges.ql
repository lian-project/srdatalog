/** Immediate edges feeding the two strict transitive closures in Dominance.qll. */
import cpp
import semmle.code.cpp.controlflow.Dominance

query predicate parent(ControlFlowNode n, ControlFlowNode d) { iDominates(d, n) }
query predicate postParent(ControlFlowNode n, ControlFlowNode d) { iPostDominates(d, n) }
