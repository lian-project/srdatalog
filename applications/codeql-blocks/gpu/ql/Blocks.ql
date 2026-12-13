/** C++ control-flow analysis. The raw graph and reference answers use the same entity ids. */
import cpp
import semmle.code.cpp.controlflow.internal.PrimitiveBasicBlocks

query predicate nodes(ControlFlowNode n) { any() }
query predicate extended(ControlFlowNodeBase a, ControlFlowNodeBase b) { successors_extended(a, b) }
query predicate adapted(ControlFlowNode a, ControlFlowNode b) { a.getASuccessor() = b }
query predicate roots(ControlFlowNode n) { exists(Function f | f.getEntryPoint() = n) or n instanceof Handler }
query predicate bodies(ControlFlowNode n) { exists(Function f | f.getBlock() = n) }
query predicate handlers(Handler h, TryStmt t) { h.getTryStmt() = t }

query predicate primitiveMembers(ControlFlowNodeBase n, PrimitiveBasicBlock b, int pos) {
  b.getNode(pos) = n
}
query predicate primitiveEdges(PrimitiveBasicBlock b, PrimitiveBasicBlock s) { b.getASuccessor() = s }
query predicate members(ControlFlowNode n, BasicBlock b, int pos) { b.getNode(pos) = n }
query predicate edges(BasicBlock b, BasicBlock s) { b.getASuccessor() = s }
query predicate lengths(BasicBlock b, int len) { b.length() = len }
query predicate reachableBlocks(BasicBlock b) { b.isReachable() }
query predicate loopBlocks(BasicBlock b) { b.inLoop() }
query predicate reachableNodes(ControlFlowNode n) { reachable(n) }
query predicate unreachableNodes(ControlFlowNode n) { unreachable(n) }
