// Maintained by hand: edit rules and their atom order here (conventions in lib.rs). Ported from the pinned Souffle source:
// ddisasm.dl sha256: 1e20f2b5d333fae72bbe078847cc77cb44ab49a4ad6dc33101566e4a6a0f3a0f
// 164 rules (160 source clauses + 2 input seeds + 2 liveness shortcuts), 99 source inputs, 41 IDBs, 37 outputs; dropped: DL:154 false body, DL:175 false body, DL:189 false body, DL:470 subsumption, DL:1518 subsumption, DL:1520 subsumption, DL:1522 subsumption
// Souffle .plan directives of the source, not applied: DL:1001 1:(3,1,2); DL:1022 1:(2,1); DL:1064 1:(3,1,2,4), 2:(4,1,2,3); DL:1187 1:(3,1,2); DL:1206 1:(2,1)
use std::io::Write as _;

/// Interned identities of every string literal in the source.
#[derive(Clone, Copy, Debug)]
pub struct Consts {
    pub s_ADD: u32,
    pub s_Call: u32,
    pub s_E: u32,
    pub s_ELF: u32,
    pub s_GOTOFF: u32,
    pub s_Jump: u32,
    pub s_LEA: u32,
    pub s_LOAD: u32,
    pub s_MAX: u32,
    pub s_MIN: u32,
    pub s_NE: u32,
    pub s_NO: u32,
    pub s_NONE: u32,
    pub s_NS: u32,
    pub s_O: u32,
    pub s_P: u32,
    pub s_PCRelative: u32,
    pub s_PE: u32,
    pub s_R: u32,
    pub s_RIP: u32,
    pub s_S: u32,
    pub s_STORE: u32,
    pub s_SUB: u32,
    pub s_Unknown: u32,
    pub s_first: u32,
}
impl Consts {
    pub fn new(interner: &mut crate::Interner) -> Self {
        Self {
            s_ADD: interner.intern("ADD"),
            s_Call: interner.intern("Call"),
            s_E: interner.intern("E"),
            s_ELF: interner.intern("ELF"),
            s_GOTOFF: interner.intern("GOTOFF"),
            s_Jump: interner.intern("Jump"),
            s_LEA: interner.intern("LEA"),
            s_LOAD: interner.intern("LOAD"),
            s_MAX: interner.intern("MAX"),
            s_MIN: interner.intern("MIN"),
            s_NE: interner.intern("NE"),
            s_NO: interner.intern("NO"),
            s_NONE: interner.intern("NONE"),
            s_NS: interner.intern("NS"),
            s_O: interner.intern("O"),
            s_P: interner.intern("P"),
            s_PCRelative: interner.intern("PCRelative"),
            s_PE: interner.intern("PE"),
            s_R: interner.intern("R"),
            s_RIP: interner.intern("RIP"),
            s_S: interner.intern("S"),
            s_STORE: interner.intern("STORE"),
            s_SUB: interner.intern("SUB"),
            s_Unknown: interner.intern("Unknown"),
            s_first: interner.intern("first"),
        }
    }
}

/// Host inputs: every `.input`, source facts, and the memory image.
#[derive(Clone, Debug, Default)]
pub struct Facts {
    pub r_adjusts_stack_in_block: Vec<(u64, u64, u32, i64, )>,
    pub r_after_end: Vec<(u64, u64, )>,
    pub r_arch_call: Vec<(u64, u64, )>,
    pub r_arch_cmp_operation: Vec<(u32, )>,
    pub r_arch_cmp_zero_operation: Vec<(u32, )>,
    pub r_arch_condition_flags_reg: Vec<(u32, )>,
    pub r_arch_conditional: Vec<(u64, u32, )>,
    pub r_arch_extend_load: Vec<(u64, u64, u64, )>,
    pub r_arch_extend_reg: Vec<(u64, u32, u64, u64, )>,
    pub r_arch_jump: Vec<(u64, )>,
    pub r_arch_memory_access: Vec<(u32, u64, u64, u64, u32, u32, u32, i64, i64, )>,
    pub r_arch_move_reg_imm: Vec<(u64, u32, i64, u64, )>,
    pub r_arch_move_reg_reg: Vec<(u64, u32, u32, )>,
    pub r_arch_pc_relative_addr: Vec<(u64, u32, u64, )>,
    pub r_arch_reg_arithmetic_operation: Vec<(u64, u32, u32, i64, i64, )>,
    pub r_arch_reg_reg_arithmetic_operation: Vec<(u64, u32, u32, u32, i64, i64, )>,
    pub r_arch_register_size_bytes: Vec<(u32, u64, )>,
    pub r_arch_return_reg: Vec<(u32, )>,
    pub r_arch_stack_pointer: Vec<(u32, )>,
    pub r_arch_store_immediate: Vec<(u64, u64, u64, i64, u32, u32, i64, i64, )>,
    pub r_base_address: Vec<(u64, )>,
    pub r_base_relative_operation: Vec<(u64, u64, )>,
    pub r_binary_format: Vec<(u32, )>,
    pub r_block: Vec<(u64, )>,
    pub r_block_instruction_next: Vec<(u64, u64, u64, )>,
    pub r_block_last_instruction: Vec<(u64, u64, )>,
    pub r_call_tls_get_addr: Vec<(u64, u32, )>,
    pub r_cmp_immediate_to_reg: Vec<(u64, u32, u64, i64, )>,
    pub r_cmp_reg_to_reg: Vec<(u64, u32, u32, )>,
    pub r_code_in_block: Vec<(u64, u64, )>,
    pub r_conditional_jump: Vec<(u64, )>,
    pub r_data_access: Vec<(u64, u64, u32, u32, u32, i64, i64, u64, )>,
    pub r_data_segment: Vec<(u64, u64, )>,
    pub r_defined_symbol: Vec<(u64, u64, u32, u32, u32, u64, u32, u64, u32, )>,
    pub r_direct_call: Vec<(u64, u64, )>,
    pub r_direct_jump: Vec<(u64, u64, )>,
    pub r_got_reference_pointer: Vec<(u64, )>,
    pub r_got_section: Vec<(u32, )>,
    pub r_instruction: Vec<(u64, u64, u32, u32, u64, u64, u64, u64, u64, u64, )>,
    pub r_instruction_displacement_offset: Vec<(u64, u64, u64, u64, )>,
    pub r_instruction_get_dest_op: Vec<(u64, u64, u64, )>,
    pub r_instruction_get_op: Vec<(u64, u64, u64, )>,
    pub r_instruction_get_src_op: Vec<(u64, u64, u64, )>,
    pub r_instruction_has_relocation: Vec<(u64, u64, )>,
    pub r_inter_procedural_edge: Vec<(u64, u64, )>,
    pub r_is_padding: Vec<(u64, )>,
    pub r_is_xor_reset: Vec<(u64, )>,
    pub r_limit_reg_op: Vec<(u64, u32, u32, i64, )>,
    pub r_limit_type_map: Vec<(u32, u32, u32, i64, i64, )>,
    pub r_loaded_section: Vec<(u64, u64, u32, )>,
    pub r_lsda_callsite_addresses: Vec<(u64, u64, u64, )>,
    pub r_may_fallthrough: Vec<(u64, u64, )>,
    pub r_next: Vec<(u64, u64, )>,
    pub r_no_return_call_propagated: Vec<(u64, )>,
    pub r_no_value_reg_limit: Vec<(u64, )>,
    pub r_op_immediate: Vec<(u64, i64, u64, )>,
    pub r_op_immediate_and_reg: Vec<(u64, u32, u32, u64, i64, )>,
    pub r_op_indirect: Vec<(u64, u32, u32, u32, i64, i64, u64, )>,
    pub r_op_indirect_mapped: Vec<(u64, u32, u32, u32, i64, i64, u64, )>,
    pub r_op_regdirect: Vec<(u64, u32, )>,
    pub r_op_regdirect_contains_reg: Vec<(u64, u32, )>,
    pub r_pc_relative_operand: Vec<(u64, u64, u64, )>,
    pub r_possible_rva_operand: Vec<(u64, u64, u64, )>,
    pub r_reg_call: Vec<(u64, u32, )>,
    pub r_reg_def_use_block_last_def: Vec<(u64, u64, u32, )>,
    pub r_reg_def_use_def: Vec<(u64, u32, )>,
    pub r_reg_def_use_defined_in_block: Vec<(u64, u32, )>,
    pub r_reg_def_use_flow_def: Vec<(u64, u32, u64, i64, )>,
    pub r_reg_def_use_live_var_def: Vec<(u64, u32, u32, u64, )>,
    pub r_reg_def_use_ref_in_block: Vec<(u64, u32, )>,
    pub r_reg_def_use_return_block_end: Vec<(u64, u64, u64, u64, )>,
    pub r_reg_def_use_used: Vec<(u64, u32, u64, )>,
    pub r_reg_def_use_used_in_block: Vec<(u64, u64, u32, u64, )>,
    pub r_reg_jump: Vec<(u64, u32, )>,
    pub r_reg_map: Vec<(u32, u32, )>,
    pub r_reg_used_for: Vec<(u64, u32, u32, )>,
    pub r_register_access: Vec<(u64, u32, u32, )>,
    pub r_relative_address: Vec<(u64, u64, u64, u64, u64, u32, )>,
    pub r_relative_address_start: Vec<(u64, u64, u64, u64, u32, )>,
    pub r_relocation: Vec<(u64, u32, u32, i64, u64, u32, u32, )>,
    pub r_relocation_adjustment_total: Vec<(u64, i64, )>,
    pub r_simple_data_access_pattern: Vec<(u64, u64, u64, u64, )>,
    pub r_stack_base_reg_move: Vec<(u64, u64, u32, u32, )>,
    pub r_stack_def_use_block_last_def: Vec<(u64, u64, u32, i64, )>,
    pub r_stack_def_use_def: Vec<(u64, u32, i64, )>,
    pub r_stack_def_use_defined_in_block: Vec<(u64, u32, i64, )>,
    pub r_stack_def_use_live_var_def: Vec<(u64, u32, i64, u32, i64, u64, )>,
    pub r_stack_def_use_moves_limit: Vec<(u64, )>,
    pub r_stack_def_use_ref_in_block: Vec<(u64, u32, i64, )>,
    pub r_stack_def_use_used: Vec<(u64, u32, i64, u64, )>,
    pub r_stack_def_use_used_in_block: Vec<(u64, u64, u32, i64, u64, )>,
    pub r_step_limit: Vec<(u64, )>,
    pub r_symbol: Vec<(u64, u64, u32, u32, u32, u64, u32, u64, u32, )>,
    pub r_symbolic_expr_from_relocation: Vec<(u64, u64, u32, i64, u64, )>,
    pub r_take_address: Vec<(u64, u64, )>,
    pub r_tls_descriptor: Vec<(u64, u64, )>,
    pub r_tls_index: Vec<(u64, u64, )>,
    pub r_tls_segment: Vec<(u64, u64, u64, )>,
    pub r_track_register: Vec<(u32, )>,
    pub r_step_limit_small: Vec<(u64, )>,
    /// `(ea, width, unsigned, signed)` for every valid read (DL:356-358).
    pub r_mem: Vec<(u64, u64, u64, i64)>,
}

/// Source facts (DL clauses without body).
pub fn source_facts(facts: &mut Facts) {
    facts.r_step_limit_small.push((3u64, )); // DL:340
}

/// Read every `.input` file (Souffle TSV) from `dir`.
pub fn load_inputs(dir: &std::path::Path, interner: &mut crate::Interner, facts: &mut Facts) -> crate::Result<()> {
    facts.r_adjusts_stack_in_block = crate::read_facts(&dir.join("adjusts_stack_in_block.facts"), 4, |row| Ok((row.unsigned(0)?, row.unsigned(1)?, row.symbol(2)?, row.number(3)?, )), interner)?;
    facts.r_after_end = crate::read_facts(&dir.join("after_end.facts"), 2, |row| Ok((row.unsigned(0)?, row.unsigned(1)?, )), interner)?;
    facts.r_arch_call = crate::read_facts(&dir.join("arch.call.facts"), 2, |row| Ok((row.unsigned(0)?, row.unsigned(1)?, )), interner)?;
    facts.r_arch_cmp_operation = crate::read_facts(&dir.join("arch.cmp_operation.facts"), 1, |row| Ok((row.symbol(0)?, )), interner)?;
    facts.r_arch_cmp_zero_operation = crate::read_facts(&dir.join("arch.cmp_zero_operation.facts"), 1, |row| Ok((row.symbol(0)?, )), interner)?;
    facts.r_arch_condition_flags_reg = crate::read_facts(&dir.join("arch.condition_flags_reg.facts"), 1, |row| Ok((row.symbol(0)?, )), interner)?;
    facts.r_arch_conditional = crate::read_facts(&dir.join("arch.conditional.facts"), 2, |row| Ok((row.unsigned(0)?, row.symbol(1)?, )), interner)?;
    facts.r_arch_extend_load = crate::read_facts(&dir.join("arch.extend_load.facts"), 3, |row| Ok((row.unsigned(0)?, row.unsigned(1)?, row.unsigned(2)?, )), interner)?;
    facts.r_arch_extend_reg = crate::read_facts(&dir.join("arch.extend_reg.facts"), 4, |row| Ok((row.unsigned(0)?, row.symbol(1)?, row.unsigned(2)?, row.unsigned(3)?, )), interner)?;
    facts.r_arch_jump = crate::read_facts(&dir.join("arch.jump.facts"), 1, |row| Ok((row.unsigned(0)?, )), interner)?;
    facts.r_arch_memory_access = crate::read_facts(&dir.join("arch.memory_access.facts"), 9, |row| Ok((row.symbol(0)?, row.unsigned(1)?, row.unsigned(2)?, row.unsigned(3)?, row.symbol(4)?, row.symbol(5)?, row.symbol(6)?, row.number(7)?, row.number(8)?, )), interner)?;
    facts.r_arch_move_reg_imm = crate::read_facts(&dir.join("arch.move_reg_imm.facts"), 4, |row| Ok((row.unsigned(0)?, row.symbol(1)?, row.number(2)?, row.unsigned(3)?, )), interner)?;
    facts.r_arch_move_reg_reg = crate::read_facts(&dir.join("arch.move_reg_reg.facts"), 3, |row| Ok((row.unsigned(0)?, row.symbol(1)?, row.symbol(2)?, )), interner)?;
    facts.r_arch_pc_relative_addr = crate::read_facts(&dir.join("arch.pc_relative_addr.facts"), 3, |row| Ok((row.unsigned(0)?, row.symbol(1)?, row.unsigned(2)?, )), interner)?;
    facts.r_arch_reg_arithmetic_operation = crate::read_facts(&dir.join("arch.reg_arithmetic_operation.facts"), 5, |row| Ok((row.unsigned(0)?, row.symbol(1)?, row.symbol(2)?, row.number(3)?, row.number(4)?, )), interner)?;
    facts.r_arch_reg_reg_arithmetic_operation = crate::read_facts(&dir.join("arch.reg_reg_arithmetic_operation.facts"), 6, |row| Ok((row.unsigned(0)?, row.symbol(1)?, row.symbol(2)?, row.symbol(3)?, row.number(4)?, row.number(5)?, )), interner)?;
    facts.r_arch_register_size_bytes = crate::read_facts(&dir.join("arch.register_size_bytes.facts"), 2, |row| Ok((row.symbol(0)?, row.unsigned(1)?, )), interner)?;
    facts.r_arch_return_reg = crate::read_facts(&dir.join("arch.return_reg.facts"), 1, |row| Ok((row.symbol(0)?, )), interner)?;
    facts.r_arch_stack_pointer = crate::read_facts(&dir.join("arch.stack_pointer.facts"), 1, |row| Ok((row.symbol(0)?, )), interner)?;
    facts.r_arch_store_immediate = crate::read_facts(&dir.join("arch.store_immediate.facts"), 8, |row| Ok((row.unsigned(0)?, row.unsigned(1)?, row.unsigned(2)?, row.number(3)?, row.symbol(4)?, row.symbol(5)?, row.number(6)?, row.number(7)?, )), interner)?;
    facts.r_base_address = crate::read_facts(&dir.join("base_address.facts"), 1, |row| Ok((row.unsigned(0)?, )), interner)?;
    facts.r_base_relative_operation = crate::read_facts(&dir.join("base_relative_operation.facts"), 2, |row| Ok((row.unsigned(0)?, row.unsigned(1)?, )), interner)?;
    facts.r_binary_format = crate::read_facts(&dir.join("binary_format.facts"), 1, |row| Ok((row.symbol(0)?, )), interner)?;
    facts.r_block = crate::read_facts(&dir.join("block.facts"), 1, |row| Ok((row.unsigned(0)?, )), interner)?;
    facts.r_block_instruction_next = crate::read_facts(&dir.join("block_instruction_next.facts"), 3, |row| Ok((row.unsigned(0)?, row.unsigned(1)?, row.unsigned(2)?, )), interner)?;
    facts.r_block_last_instruction = crate::read_facts(&dir.join("block_last_instruction.facts"), 2, |row| Ok((row.unsigned(0)?, row.unsigned(1)?, )), interner)?;
    facts.r_call_tls_get_addr = crate::read_facts(&dir.join("call_tls_get_addr.facts"), 2, |row| Ok((row.unsigned(0)?, row.symbol(1)?, )), interner)?;
    facts.r_cmp_immediate_to_reg = crate::read_facts(&dir.join("cmp_immediate_to_reg.facts"), 4, |row| Ok((row.unsigned(0)?, row.symbol(1)?, row.unsigned(2)?, row.number(3)?, )), interner)?;
    facts.r_cmp_reg_to_reg = crate::read_facts(&dir.join("cmp_reg_to_reg.facts"), 3, |row| Ok((row.unsigned(0)?, row.symbol(1)?, row.symbol(2)?, )), interner)?;
    facts.r_code_in_block = crate::read_facts(&dir.join("code_in_block.facts"), 2, |row| Ok((row.unsigned(0)?, row.unsigned(1)?, )), interner)?;
    facts.r_conditional_jump = crate::read_facts(&dir.join("conditional_jump.facts"), 1, |row| Ok((row.unsigned(0)?, )), interner)?;
    facts.r_data_access = crate::read_facts(&dir.join("data_access.facts"), 8, |row| Ok((row.unsigned(0)?, row.unsigned(1)?, row.symbol(2)?, row.symbol(3)?, row.symbol(4)?, row.number(5)?, row.number(6)?, row.unsigned(7)?, )), interner)?;
    facts.r_data_segment = crate::read_facts(&dir.join("data_segment.facts"), 2, |row| Ok((row.unsigned(0)?, row.unsigned(1)?, )), interner)?;
    facts.r_defined_symbol = crate::read_facts(&dir.join("defined_symbol.facts"), 9, |row| Ok((row.unsigned(0)?, row.unsigned(1)?, row.symbol(2)?, row.symbol(3)?, row.symbol(4)?, row.unsigned(5)?, row.symbol(6)?, row.unsigned(7)?, row.symbol(8)?, )), interner)?;
    facts.r_direct_call = crate::read_facts(&dir.join("direct_call.facts"), 2, |row| Ok((row.unsigned(0)?, row.unsigned(1)?, )), interner)?;
    facts.r_direct_jump = crate::read_facts(&dir.join("direct_jump.facts"), 2, |row| Ok((row.unsigned(0)?, row.unsigned(1)?, )), interner)?;
    facts.r_got_reference_pointer = crate::read_facts(&dir.join("got_reference_pointer.facts"), 1, |row| Ok((row.unsigned(0)?, )), interner)?;
    facts.r_got_section = crate::read_facts(&dir.join("got_section.facts"), 1, |row| Ok((row.symbol(0)?, )), interner)?;
    facts.r_instruction = crate::read_facts(&dir.join("instruction.facts"), 10, |row| Ok((row.unsigned(0)?, row.unsigned(1)?, row.symbol(2)?, row.symbol(3)?, row.unsigned(4)?, row.unsigned(5)?, row.unsigned(6)?, row.unsigned(7)?, row.unsigned(8)?, row.unsigned(9)?, )), interner)?;
    facts.r_instruction_displacement_offset = crate::read_facts(&dir.join("instruction_displacement_offset.facts"), 4, |row| Ok((row.unsigned(0)?, row.unsigned(1)?, row.unsigned(2)?, row.unsigned(3)?, )), interner)?;
    facts.r_instruction_get_dest_op = crate::read_facts(&dir.join("instruction_get_dest_op.facts"), 3, |row| Ok((row.unsigned(0)?, row.unsigned(1)?, row.unsigned(2)?, )), interner)?;
    facts.r_instruction_get_op = crate::read_facts(&dir.join("instruction_get_op.facts"), 3, |row| Ok((row.unsigned(0)?, row.unsigned(1)?, row.unsigned(2)?, )), interner)?;
    facts.r_instruction_get_src_op = crate::read_facts(&dir.join("instruction_get_src_op.facts"), 3, |row| Ok((row.unsigned(0)?, row.unsigned(1)?, row.unsigned(2)?, )), interner)?;
    facts.r_instruction_has_relocation = crate::read_facts(&dir.join("instruction_has_relocation.facts"), 2, |row| Ok((row.unsigned(0)?, row.unsigned(1)?, )), interner)?;
    facts.r_inter_procedural_edge = crate::read_facts(&dir.join("inter_procedural_edge.facts"), 2, |row| Ok((row.unsigned(0)?, row.unsigned(1)?, )), interner)?;
    facts.r_is_padding = crate::read_facts(&dir.join("is_padding.facts"), 1, |row| Ok((row.unsigned(0)?, )), interner)?;
    facts.r_is_xor_reset = crate::read_facts(&dir.join("is_xor_reset.facts"), 1, |row| Ok((row.unsigned(0)?, )), interner)?;
    facts.r_limit_reg_op = crate::read_facts(&dir.join("limit_reg_op.facts"), 4, |row| Ok((row.unsigned(0)?, row.symbol(1)?, row.symbol(2)?, row.number(3)?, )), interner)?;
    facts.r_limit_type_map = crate::read_facts(&dir.join("limit_type_map.facts"), 5, |row| Ok((row.symbol(0)?, row.symbol(1)?, row.symbol(2)?, row.number(3)?, row.number(4)?, )), interner)?;
    facts.r_loaded_section = crate::read_facts(&dir.join("loaded_section.facts"), 3, |row| Ok((row.unsigned(0)?, row.unsigned(1)?, row.symbol(2)?, )), interner)?;
    facts.r_lsda_callsite_addresses = crate::read_facts(&dir.join("lsda_callsite_addresses.facts"), 3, |row| Ok((row.unsigned(0)?, row.unsigned(1)?, row.unsigned(2)?, )), interner)?;
    facts.r_may_fallthrough = crate::read_facts(&dir.join("may_fallthrough.facts"), 2, |row| Ok((row.unsigned(0)?, row.unsigned(1)?, )), interner)?;
    facts.r_next = crate::read_facts(&dir.join("next.facts"), 2, |row| Ok((row.unsigned(0)?, row.unsigned(1)?, )), interner)?;
    facts.r_no_return_call_propagated = crate::read_facts(&dir.join("no_return_call_propagated.facts"), 1, |row| Ok((row.unsigned(0)?, )), interner)?;
    facts.r_no_value_reg_limit = crate::read_facts(&dir.join("no_value_reg_limit.facts"), 1, |row| Ok((row.unsigned(0)?, )), interner)?;
    facts.r_op_immediate = crate::read_facts(&dir.join("op_immediate.facts"), 3, |row| Ok((row.unsigned(0)?, row.number(1)?, row.unsigned(2)?, )), interner)?;
    facts.r_op_immediate_and_reg = crate::read_facts(&dir.join("op_immediate_and_reg.facts"), 5, |row| Ok((row.unsigned(0)?, row.symbol(1)?, row.symbol(2)?, row.unsigned(3)?, row.number(4)?, )), interner)?;
    facts.r_op_indirect = crate::read_facts(&dir.join("op_indirect.facts"), 7, |row| Ok((row.unsigned(0)?, row.symbol(1)?, row.symbol(2)?, row.symbol(3)?, row.number(4)?, row.number(5)?, row.unsigned(6)?, )), interner)?;
    facts.r_op_indirect_mapped = crate::read_facts(&dir.join("op_indirect_mapped.facts"), 7, |row| Ok((row.unsigned(0)?, row.symbol(1)?, row.symbol(2)?, row.symbol(3)?, row.number(4)?, row.number(5)?, row.unsigned(6)?, )), interner)?;
    facts.r_op_regdirect = crate::read_facts(&dir.join("op_regdirect.facts"), 2, |row| Ok((row.unsigned(0)?, row.symbol(1)?, )), interner)?;
    facts.r_op_regdirect_contains_reg = crate::read_facts(&dir.join("op_regdirect_contains_reg.facts"), 2, |row| Ok((row.unsigned(0)?, row.symbol(1)?, )), interner)?;
    facts.r_pc_relative_operand = crate::read_facts(&dir.join("pc_relative_operand.facts"), 3, |row| Ok((row.unsigned(0)?, row.unsigned(1)?, row.unsigned(2)?, )), interner)?;
    facts.r_possible_rva_operand = crate::read_facts(&dir.join("possible_rva_operand.facts"), 3, |row| Ok((row.unsigned(0)?, row.unsigned(1)?, row.unsigned(2)?, )), interner)?;
    facts.r_reg_call = crate::read_facts(&dir.join("reg_call.facts"), 2, |row| Ok((row.unsigned(0)?, row.symbol(1)?, )), interner)?;
    facts.r_reg_def_use_block_last_def = crate::read_facts(&dir.join("reg_def_use.block_last_def.facts"), 3, |row| Ok((row.unsigned(0)?, row.unsigned(1)?, row.symbol(2)?, )), interner)?;
    facts.r_reg_def_use_def = crate::read_facts(&dir.join("reg_def_use.def.facts"), 2, |row| Ok((row.unsigned(0)?, row.symbol(1)?, )), interner)?;
    facts.r_reg_def_use_defined_in_block = crate::read_facts(&dir.join("reg_def_use.defined_in_block.facts"), 2, |row| Ok((row.unsigned(0)?, row.symbol(1)?, )), interner)?;
    facts.r_reg_def_use_flow_def = crate::read_facts(&dir.join("reg_def_use.flow_def.facts"), 4, |row| Ok((row.unsigned(0)?, row.symbol(1)?, row.unsigned(2)?, row.number(3)?, )), interner)?;
    facts.r_reg_def_use_live_var_def = crate::read_facts(&dir.join("reg_def_use.live_var_def.facts"), 4, |row| Ok((row.unsigned(0)?, row.symbol(1)?, row.symbol(2)?, row.unsigned(3)?, )), interner)?;
    facts.r_reg_def_use_ref_in_block = crate::read_facts(&dir.join("reg_def_use.ref_in_block.facts"), 2, |row| Ok((row.unsigned(0)?, row.symbol(1)?, )), interner)?;
    facts.r_reg_def_use_return_block_end = crate::read_facts(&dir.join("reg_def_use.return_block_end.facts"), 4, |row| Ok((row.unsigned(0)?, row.unsigned(1)?, row.unsigned(2)?, row.unsigned(3)?, )), interner)?;
    facts.r_reg_def_use_used = crate::read_facts(&dir.join("reg_def_use.used.facts"), 3, |row| Ok((row.unsigned(0)?, row.symbol(1)?, row.unsigned(2)?, )), interner)?;
    facts.r_reg_def_use_used_in_block = crate::read_facts(&dir.join("reg_def_use.used_in_block.facts"), 4, |row| Ok((row.unsigned(0)?, row.unsigned(1)?, row.symbol(2)?, row.unsigned(3)?, )), interner)?;
    facts.r_reg_jump = crate::read_facts(&dir.join("reg_jump.facts"), 2, |row| Ok((row.unsigned(0)?, row.symbol(1)?, )), interner)?;
    facts.r_reg_map = crate::read_facts(&dir.join("reg_map.facts"), 2, |row| Ok((row.symbol(0)?, row.symbol(1)?, )), interner)?;
    facts.r_reg_used_for = crate::read_facts(&dir.join("reg_used_for.facts"), 3, |row| Ok((row.unsigned(0)?, row.symbol(1)?, row.symbol(2)?, )), interner)?;
    facts.r_register_access = crate::read_facts(&dir.join("register_access.facts"), 3, |row| Ok((row.unsigned(0)?, row.symbol(1)?, row.symbol(2)?, )), interner)?;
    facts.r_relative_address = crate::read_facts(&dir.join("relative_address.facts"), 6, |row| Ok((row.unsigned(0)?, row.unsigned(1)?, row.unsigned(2)?, row.unsigned(3)?, row.unsigned(4)?, row.symbol(5)?, )), interner)?;
    facts.r_relative_address_start = crate::read_facts(&dir.join("relative_address_start.facts"), 5, |row| Ok((row.unsigned(0)?, row.unsigned(1)?, row.unsigned(2)?, row.unsigned(3)?, row.symbol(4)?, )), interner)?;
    facts.r_relocation = crate::read_facts(&dir.join("relocation.facts"), 7, |row| Ok((row.unsigned(0)?, row.symbol(1)?, row.symbol(2)?, row.number(3)?, row.unsigned(4)?, row.symbol(5)?, row.symbol(6)?, )), interner)?;
    facts.r_relocation_adjustment_total = crate::read_facts(&dir.join("relocation_adjustment_total.facts"), 2, |row| Ok((row.unsigned(0)?, row.number(1)?, )), interner)?;
    facts.r_simple_data_access_pattern = crate::read_facts(&dir.join("simple_data_access_pattern.facts"), 4, |row| Ok((row.unsigned(0)?, row.unsigned(1)?, row.unsigned(2)?, row.unsigned(3)?, )), interner)?;
    facts.r_stack_base_reg_move = crate::read_facts(&dir.join("stack_base_reg_move.facts"), 4, |row| Ok((row.unsigned(0)?, row.unsigned(1)?, row.symbol(2)?, row.symbol(3)?, )), interner)?;
    facts.r_stack_def_use_block_last_def = crate::read_facts(&dir.join("stack_def_use.block_last_def.facts"), 3, |row| Ok((row.unsigned(0)?, row.unsigned(1)?, row.record(2)?.0, row.record(2)?.1, )), interner)?;
    facts.r_stack_def_use_def = crate::read_facts(&dir.join("stack_def_use.def.facts"), 2, |row| Ok((row.unsigned(0)?, row.record(1)?.0, row.record(1)?.1, )), interner)?;
    facts.r_stack_def_use_defined_in_block = crate::read_facts(&dir.join("stack_def_use.defined_in_block.facts"), 2, |row| Ok((row.unsigned(0)?, row.record(1)?.0, row.record(1)?.1, )), interner)?;
    facts.r_stack_def_use_live_var_def = crate::read_facts(&dir.join("stack_def_use.live_var_def.facts"), 4, |row| Ok((row.unsigned(0)?, row.record(1)?.0, row.record(1)?.1, row.record(2)?.0, row.record(2)?.1, row.unsigned(3)?, )), interner)?;
    facts.r_stack_def_use_moves_limit = crate::read_facts(&dir.join("stack_def_use.moves_limit.facts"), 1, |row| Ok((row.unsigned(0)?, )), interner)?;
    facts.r_stack_def_use_ref_in_block = crate::read_facts(&dir.join("stack_def_use.ref_in_block.facts"), 2, |row| Ok((row.unsigned(0)?, row.record(1)?.0, row.record(1)?.1, )), interner)?;
    facts.r_stack_def_use_used = crate::read_facts(&dir.join("stack_def_use.used.facts"), 3, |row| Ok((row.unsigned(0)?, row.record(1)?.0, row.record(1)?.1, row.unsigned(2)?, )), interner)?;
    facts.r_stack_def_use_used_in_block = crate::read_facts(&dir.join("stack_def_use.used_in_block.facts"), 4, |row| Ok((row.unsigned(0)?, row.unsigned(1)?, row.record(2)?.0, row.record(2)?.1, row.unsigned(3)?, )), interner)?;
    facts.r_step_limit = crate::read_facts(&dir.join("step_limit.facts"), 1, |row| Ok((row.unsigned(0)?, )), interner)?;
    facts.r_symbol = crate::read_facts(&dir.join("symbol.facts"), 9, |row| Ok((row.unsigned(0)?, row.unsigned(1)?, row.symbol(2)?, row.symbol(3)?, row.symbol(4)?, row.unsigned(5)?, row.symbol(6)?, row.unsigned(7)?, row.symbol(8)?, )), interner)?;
    facts.r_symbolic_expr_from_relocation = crate::read_facts(&dir.join("symbolic_expr_from_relocation.facts"), 5, |row| Ok((row.unsigned(0)?, row.unsigned(1)?, row.symbol(2)?, row.number(3)?, row.unsigned(4)?, )), interner)?;
    facts.r_take_address = crate::read_facts(&dir.join("take_address.facts"), 2, |row| Ok((row.unsigned(0)?, row.unsigned(1)?, )), interner)?;
    facts.r_tls_descriptor = crate::read_facts(&dir.join("tls_descriptor.facts"), 2, |row| Ok((row.unsigned(0)?, row.unsigned(1)?, )), interner)?;
    facts.r_tls_index = crate::read_facts(&dir.join("tls_index.facts"), 2, |row| Ok((row.unsigned(0)?, row.unsigned(1)?, )), interner)?;
    facts.r_tls_segment = crate::read_facts(&dir.join("tls_segment.facts"), 3, |row| Ok((row.unsigned(0)?, row.unsigned(1)?, row.unsigned(2)?, )), interner)?;
    facts.r_track_register = crate::read_facts(&dir.join("track_register.facts"), 1, |row| Ok((row.symbol(0)?, )), interner)?;
    Ok(())
}
/// Inputs as stored word codes (`cq_word`): `u32` unsigned, `i32` number.
#[derive(Clone, Debug, Default)]
pub struct Coded {
    /// Certified paths over input blocks, not additional control-flow edges.
    pub r_live_shortcut: Vec<(u32, u32)>,
    /// Disjoint inclusive address-code ranges and their maximum segment ends.
    pub r_segment_cover: Vec<(u32, u32, u32)>,
    pub r_adjusts_stack_in_block: Vec<(u32, u32, u32, i32, )>,
    pub r_after_end: Vec<(u32, u32, )>,
    pub r_arch_call: Vec<(u32, u32, )>,
    pub r_arch_cmp_operation: Vec<(u32, )>,
    pub r_arch_cmp_zero_operation: Vec<(u32, )>,
    pub r_arch_condition_flags_reg: Vec<(u32, )>,
    pub r_arch_conditional: Vec<(u32, u32, )>,
    pub r_arch_extend_load: Vec<(u32, u32, u32, )>,
    pub r_arch_extend_reg: Vec<(u32, u32, u32, u32, )>,
    pub r_arch_jump: Vec<(u32, )>,
    pub r_arch_memory_access: Vec<(u32, u32, u32, u32, u32, u32, u32, i32, i32, )>,
    pub r_arch_move_reg_imm: Vec<(u32, u32, i32, u32, )>,
    pub r_arch_move_reg_reg: Vec<(u32, u32, u32, )>,
    pub r_arch_pc_relative_addr: Vec<(u32, u32, u32, )>,
    pub r_arch_reg_arithmetic_operation: Vec<(u32, u32, u32, i32, i32, )>,
    pub r_arch_reg_reg_arithmetic_operation: Vec<(u32, u32, u32, u32, i32, i32, )>,
    pub r_arch_register_size_bytes: Vec<(u32, u32, )>,
    pub r_arch_return_reg: Vec<(u32, )>,
    pub r_arch_stack_pointer: Vec<(u32, )>,
    pub r_arch_store_immediate: Vec<(u32, u32, u32, i32, u32, u32, i32, i32, )>,
    pub r_base_address: Vec<(u32, )>,
    pub r_base_relative_operation: Vec<(u32, u32, )>,
    pub r_binary_format: Vec<(u32, )>,
    pub r_block: Vec<(u32, )>,
    pub r_block_instruction_next: Vec<(u32, u32, u32, )>,
    pub r_block_last_instruction: Vec<(u32, u32, )>,
    pub r_call_tls_get_addr: Vec<(u32, u32, )>,
    pub r_cmp_immediate_to_reg: Vec<(u32, u32, u32, i32, )>,
    pub r_cmp_reg_to_reg: Vec<(u32, u32, u32, )>,
    pub r_code_in_block: Vec<(u32, u32, )>,
    pub r_conditional_jump: Vec<(u32, )>,
    pub r_data_access: Vec<(u32, u32, u32, u32, u32, i32, i32, u32, )>,
    pub r_data_segment: Vec<(u32, u32, )>,
    pub r_defined_symbol: Vec<(u32, u32, u32, u32, u32, u32, u32, u32, u32, )>,
    pub r_direct_call: Vec<(u32, u32, )>,
    pub r_direct_jump: Vec<(u32, u32, )>,
    pub r_got_reference_pointer: Vec<(u32, )>,
    pub r_got_section: Vec<(u32, )>,
    pub r_instruction: Vec<(u32, u32, u32, u32, u32, u32, u32, u32, u32, u32, )>,
    pub r_instruction_displacement_offset: Vec<(u32, u32, u32, u32, )>,
    pub r_instruction_get_dest_op: Vec<(u32, u32, u32, )>,
    pub r_instruction_get_op: Vec<(u32, u32, u32, )>,
    pub r_instruction_get_src_op: Vec<(u32, u32, u32, )>,
    pub r_instruction_has_relocation: Vec<(u32, u32, )>,
    pub r_inter_procedural_edge: Vec<(u32, u32, )>,
    pub r_is_padding: Vec<(u32, )>,
    pub r_is_xor_reset: Vec<(u32, )>,
    pub r_limit_reg_op: Vec<(u32, u32, u32, i32, )>,
    pub r_limit_type_map: Vec<(u32, u32, u32, i32, i32, )>,
    pub r_loaded_section: Vec<(u32, u32, u32, )>,
    pub r_lsda_callsite_addresses: Vec<(u32, u32, u32, )>,
    pub r_may_fallthrough: Vec<(u32, u32, )>,
    pub r_next: Vec<(u32, u32, )>,
    pub r_no_return_call_propagated: Vec<(u32, )>,
    pub r_no_value_reg_limit: Vec<(u32, )>,
    pub r_op_immediate: Vec<(u32, i32, u32, )>,
    pub r_op_immediate_and_reg: Vec<(u32, u32, u32, u32, i32, )>,
    pub r_op_indirect: Vec<(u32, u32, u32, u32, i32, i32, u32, )>,
    pub r_op_indirect_mapped: Vec<(u32, u32, u32, u32, i32, i32, u32, )>,
    pub r_op_regdirect: Vec<(u32, u32, )>,
    pub r_op_regdirect_contains_reg: Vec<(u32, u32, )>,
    pub r_pc_relative_operand: Vec<(u32, u32, u32, )>,
    pub r_possible_rva_operand: Vec<(u32, u32, u32, )>,
    pub r_reg_call: Vec<(u32, u32, )>,
    pub r_reg_def_use_block_last_def: Vec<(u32, u32, u32, )>,
    pub r_reg_def_use_def: Vec<(u32, u32, )>,
    pub r_reg_def_use_defined_in_block: Vec<(u32, u32, )>,
    pub r_reg_def_use_flow_def: Vec<(u32, u32, u32, i32, )>,
    pub r_reg_def_use_live_var_def: Vec<(u32, u32, u32, u32, )>,
    pub r_reg_def_use_ref_in_block: Vec<(u32, u32, )>,
    pub r_reg_def_use_return_block_end: Vec<(u32, u32, u32, u32, )>,
    pub r_reg_def_use_used: Vec<(u32, u32, u32, )>,
    pub r_reg_def_use_used_in_block: Vec<(u32, u32, u32, u32, )>,
    pub r_reg_jump: Vec<(u32, u32, )>,
    pub r_reg_map: Vec<(u32, u32, )>,
    pub r_reg_used_for: Vec<(u32, u32, u32, )>,
    pub r_register_access: Vec<(u32, u32, u32, )>,
    pub r_relative_address: Vec<(u32, u32, u32, u32, u32, u32, )>,
    pub r_relative_address_start: Vec<(u32, u32, u32, u32, u32, )>,
    pub r_relocation: Vec<(u32, u32, u32, i32, u32, u32, u32, )>,
    pub r_relocation_adjustment_total: Vec<(u32, i32, )>,
    pub r_simple_data_access_pattern: Vec<(u32, u32, u32, u32, )>,
    pub r_stack_base_reg_move: Vec<(u32, u32, u32, u32, )>,
    pub r_stack_def_use_block_last_def: Vec<(u32, u32, u32, i32, )>,
    pub r_stack_def_use_def: Vec<(u32, u32, i32, )>,
    pub r_stack_def_use_defined_in_block: Vec<(u32, u32, i32, )>,
    pub r_stack_def_use_live_var_def: Vec<(u32, u32, i32, u32, i32, u32, )>,
    pub r_stack_def_use_moves_limit: Vec<(u32, )>,
    pub r_stack_def_use_ref_in_block: Vec<(u32, u32, i32, )>,
    pub r_stack_def_use_used: Vec<(u32, u32, i32, u32, )>,
    pub r_stack_def_use_used_in_block: Vec<(u32, u32, u32, i32, u32, )>,
    pub r_step_limit: Vec<(u32, )>,
    pub r_symbol: Vec<(u32, u32, u32, u32, u32, u32, u32, u32, u32, )>,
    pub r_symbolic_expr_from_relocation: Vec<(u32, u32, u32, i32, u32, )>,
    pub r_take_address: Vec<(u32, u32, )>,
    pub r_tls_descriptor: Vec<(u32, u32, )>,
    pub r_tls_index: Vec<(u32, u32, )>,
    pub r_tls_segment: Vec<(u32, u32, u32, )>,
    pub r_track_register: Vec<(u32, )>,
    pub r_step_limit_small: Vec<(u32, )>,
    pub r_mem: Vec<(u32, u32, u32, i32)>,
}

/// Every distinct numeric input word (the static dictionary domain), sorted.
pub fn input_words(facts: &Facts) -> Vec<u64> {
    ::fact_ingest::set([
        ::fact_ingest::words(&facts.r_adjusts_stack_in_block, |r, words: &mut Vec<u64>| { let mut add = |word| words.push(word); add(r.0); add(r.1); add(r.3 as u64); }),
        ::fact_ingest::words(&facts.r_after_end, |r, words: &mut Vec<u64>| { let mut add = |word| words.push(word); add(r.0); add(r.1); }),
        ::fact_ingest::words(&facts.r_arch_call, |r, words: &mut Vec<u64>| { let mut add = |word| words.push(word); add(r.0); add(r.1); }),
        ::fact_ingest::words(&facts.r_arch_conditional, |r, words: &mut Vec<u64>| { let mut add = |word| words.push(word); add(r.0); }),
        ::fact_ingest::words(&facts.r_arch_extend_load, |r, words: &mut Vec<u64>| { let mut add = |word| words.push(word); add(r.0); add(r.1); add(r.2); }),
        ::fact_ingest::words(&facts.r_arch_extend_reg, |r, words: &mut Vec<u64>| { let mut add = |word| words.push(word); add(r.0); add(r.2); add(r.3); }),
        ::fact_ingest::words(&facts.r_arch_jump, |r, words: &mut Vec<u64>| { let mut add = |word| words.push(word); add(r.0); }),
        ::fact_ingest::words(&facts.r_arch_memory_access, |r, words: &mut Vec<u64>| { let mut add = |word| words.push(word); add(r.1); add(r.2); add(r.3); add(r.7 as u64); add(r.8 as u64); }),
        ::fact_ingest::words(&facts.r_arch_move_reg_imm, |r, words: &mut Vec<u64>| { let mut add = |word| words.push(word); add(r.0); add(r.2 as u64); add(r.3); }),
        ::fact_ingest::words(&facts.r_arch_move_reg_reg, |r, words: &mut Vec<u64>| { let mut add = |word| words.push(word); add(r.0); }),
        ::fact_ingest::words(&facts.r_arch_pc_relative_addr, |r, words: &mut Vec<u64>| { let mut add = |word| words.push(word); add(r.0); add(r.2); }),
        ::fact_ingest::words(&facts.r_arch_reg_arithmetic_operation, |r, words: &mut Vec<u64>| { let mut add = |word| words.push(word); add(r.0); add(r.3 as u64); add(r.4 as u64); }),
        ::fact_ingest::words(&facts.r_arch_reg_reg_arithmetic_operation, |r, words: &mut Vec<u64>| { let mut add = |word| words.push(word); add(r.0); add(r.4 as u64); add(r.5 as u64); }),
        ::fact_ingest::words(&facts.r_arch_register_size_bytes, |r, words: &mut Vec<u64>| { let mut add = |word| words.push(word); add(r.1); }),
        ::fact_ingest::words(&facts.r_arch_store_immediate, |r, words: &mut Vec<u64>| { let mut add = |word| words.push(word); add(r.0); add(r.1); add(r.2); add(r.3 as u64); add(r.6 as u64); add(r.7 as u64); }),
        ::fact_ingest::words(&facts.r_base_address, |r, words: &mut Vec<u64>| { let mut add = |word| words.push(word); add(r.0); }),
        ::fact_ingest::words(&facts.r_base_relative_operation, |r, words: &mut Vec<u64>| { let mut add = |word| words.push(word); add(r.0); add(r.1); }),
        ::fact_ingest::words(&facts.r_block, |r, words: &mut Vec<u64>| { let mut add = |word| words.push(word); add(r.0); }),
        ::fact_ingest::words(&facts.r_block_instruction_next, |r, words: &mut Vec<u64>| { let mut add = |word| words.push(word); add(r.0); add(r.1); add(r.2); }),
        ::fact_ingest::words(&facts.r_block_last_instruction, |r, words: &mut Vec<u64>| { let mut add = |word| words.push(word); add(r.0); add(r.1); }),
        ::fact_ingest::words(&facts.r_call_tls_get_addr, |r, words: &mut Vec<u64>| { let mut add = |word| words.push(word); add(r.0); }),
        ::fact_ingest::words(&facts.r_cmp_immediate_to_reg, |r, words: &mut Vec<u64>| { let mut add = |word| words.push(word); add(r.0); add(r.2); add(r.3 as u64); }),
        ::fact_ingest::words(&facts.r_cmp_reg_to_reg, |r, words: &mut Vec<u64>| { let mut add = |word| words.push(word); add(r.0); }),
        ::fact_ingest::words(&facts.r_code_in_block, |r, words: &mut Vec<u64>| { let mut add = |word| words.push(word); add(r.0); add(r.1); }),
        ::fact_ingest::words(&facts.r_conditional_jump, |r, words: &mut Vec<u64>| { let mut add = |word| words.push(word); add(r.0); }),
        ::fact_ingest::words(&facts.r_data_access, |r, words: &mut Vec<u64>| { let mut add = |word| words.push(word); add(r.0); add(r.1); add(r.5 as u64); add(r.6 as u64); add(r.7); }),
        ::fact_ingest::words(&facts.r_data_segment, |r, words: &mut Vec<u64>| { let mut add = |word| words.push(word); add(r.0); add(r.1); }),
        ::fact_ingest::words(&facts.r_defined_symbol, |r, words: &mut Vec<u64>| { let mut add = |word| words.push(word); add(r.0); add(r.1); add(r.5); add(r.7); }),
        ::fact_ingest::words(&facts.r_direct_call, |r, words: &mut Vec<u64>| { let mut add = |word| words.push(word); add(r.0); add(r.1); }),
        ::fact_ingest::words(&facts.r_direct_jump, |r, words: &mut Vec<u64>| { let mut add = |word| words.push(word); add(r.0); add(r.1); }),
        ::fact_ingest::words(&facts.r_got_reference_pointer, |r, words: &mut Vec<u64>| { let mut add = |word| words.push(word); add(r.0); }),
        ::fact_ingest::words(&facts.r_instruction, |r, words: &mut Vec<u64>| { let mut add = |word| words.push(word); add(r.0); add(r.1); add(r.4); add(r.5); add(r.6); add(r.7); add(r.8); add(r.9); }),
        ::fact_ingest::words(&facts.r_instruction_displacement_offset, |r, words: &mut Vec<u64>| { let mut add = |word| words.push(word); add(r.0); add(r.1); add(r.2); add(r.3); }),
        ::fact_ingest::words(&facts.r_instruction_get_dest_op, |r, words: &mut Vec<u64>| { let mut add = |word| words.push(word); add(r.0); add(r.1); add(r.2); }),
        ::fact_ingest::words(&facts.r_instruction_get_op, |r, words: &mut Vec<u64>| { let mut add = |word| words.push(word); add(r.0); add(r.1); add(r.2); }),
        ::fact_ingest::words(&facts.r_instruction_get_src_op, |r, words: &mut Vec<u64>| { let mut add = |word| words.push(word); add(r.0); add(r.1); add(r.2); }),
        ::fact_ingest::words(&facts.r_instruction_has_relocation, |r, words: &mut Vec<u64>| { let mut add = |word| words.push(word); add(r.0); add(r.1); }),
        ::fact_ingest::words(&facts.r_inter_procedural_edge, |r, words: &mut Vec<u64>| { let mut add = |word| words.push(word); add(r.0); add(r.1); }),
        ::fact_ingest::words(&facts.r_is_padding, |r, words: &mut Vec<u64>| { let mut add = |word| words.push(word); add(r.0); }),
        ::fact_ingest::words(&facts.r_is_xor_reset, |r, words: &mut Vec<u64>| { let mut add = |word| words.push(word); add(r.0); }),
        ::fact_ingest::words(&facts.r_limit_reg_op, |r, words: &mut Vec<u64>| { let mut add = |word| words.push(word); add(r.0); add(r.3 as u64); }),
        ::fact_ingest::words(&facts.r_limit_type_map, |r, words: &mut Vec<u64>| { let mut add = |word| words.push(word); add(r.3 as u64); add(r.4 as u64); }),
        ::fact_ingest::words(&facts.r_loaded_section, |r, words: &mut Vec<u64>| { let mut add = |word| words.push(word); add(r.0); add(r.1); }),
        ::fact_ingest::words(&facts.r_lsda_callsite_addresses, |r, words: &mut Vec<u64>| { let mut add = |word| words.push(word); add(r.0); add(r.1); add(r.2); }),
        ::fact_ingest::words(&facts.r_may_fallthrough, |r, words: &mut Vec<u64>| { let mut add = |word| words.push(word); add(r.0); add(r.1); }),
        ::fact_ingest::words(&facts.r_next, |r, words: &mut Vec<u64>| { let mut add = |word| words.push(word); add(r.0); add(r.1); }),
        ::fact_ingest::words(&facts.r_no_return_call_propagated, |r, words: &mut Vec<u64>| { let mut add = |word| words.push(word); add(r.0); }),
        ::fact_ingest::words(&facts.r_no_value_reg_limit, |r, words: &mut Vec<u64>| { let mut add = |word| words.push(word); add(r.0); }),
        ::fact_ingest::words(&facts.r_op_immediate, |r, words: &mut Vec<u64>| { let mut add = |word| words.push(word); add(r.0); add(r.1 as u64); add(r.2); }),
        ::fact_ingest::words(&facts.r_op_immediate_and_reg, |r, words: &mut Vec<u64>| { let mut add = |word| words.push(word); add(r.0); add(r.3); add(r.4 as u64); }),
        ::fact_ingest::words(&facts.r_op_indirect, |r, words: &mut Vec<u64>| { let mut add = |word| words.push(word); add(r.0); add(r.4 as u64); add(r.5 as u64); add(r.6); }),
        ::fact_ingest::words(&facts.r_op_indirect_mapped, |r, words: &mut Vec<u64>| { let mut add = |word| words.push(word); add(r.0); add(r.4 as u64); add(r.5 as u64); add(r.6); }),
        ::fact_ingest::words(&facts.r_op_regdirect, |r, words: &mut Vec<u64>| { let mut add = |word| words.push(word); add(r.0); }),
        ::fact_ingest::words(&facts.r_op_regdirect_contains_reg, |r, words: &mut Vec<u64>| { let mut add = |word| words.push(word); add(r.0); }),
        ::fact_ingest::words(&facts.r_pc_relative_operand, |r, words: &mut Vec<u64>| { let mut add = |word| words.push(word); add(r.0); add(r.1); add(r.2); }),
        ::fact_ingest::words(&facts.r_possible_rva_operand, |r, words: &mut Vec<u64>| { let mut add = |word| words.push(word); add(r.0); add(r.1); add(r.2); }),
        ::fact_ingest::words(&facts.r_reg_call, |r, words: &mut Vec<u64>| { let mut add = |word| words.push(word); add(r.0); }),
        ::fact_ingest::words(&facts.r_reg_def_use_block_last_def, |r, words: &mut Vec<u64>| { let mut add = |word| words.push(word); add(r.0); add(r.1); }),
        ::fact_ingest::words(&facts.r_reg_def_use_def, |r, words: &mut Vec<u64>| { let mut add = |word| words.push(word); add(r.0); }),
        ::fact_ingest::words(&facts.r_reg_def_use_defined_in_block, |r, words: &mut Vec<u64>| { let mut add = |word| words.push(word); add(r.0); }),
        ::fact_ingest::words(&facts.r_reg_def_use_flow_def, |r, words: &mut Vec<u64>| { let mut add = |word| words.push(word); add(r.0); add(r.2); add(r.3 as u64); }),
        ::fact_ingest::words(&facts.r_reg_def_use_live_var_def, |r, words: &mut Vec<u64>| { let mut add = |word| words.push(word); add(r.0); add(r.3); }),
        ::fact_ingest::words(&facts.r_reg_def_use_ref_in_block, |r, words: &mut Vec<u64>| { let mut add = |word| words.push(word); add(r.0); }),
        ::fact_ingest::words(&facts.r_reg_def_use_return_block_end, |r, words: &mut Vec<u64>| { let mut add = |word| words.push(word); add(r.0); add(r.1); add(r.2); add(r.3); }),
        ::fact_ingest::words(&facts.r_reg_def_use_used, |r, words: &mut Vec<u64>| { let mut add = |word| words.push(word); add(r.0); add(r.2); }),
        ::fact_ingest::words(&facts.r_reg_def_use_used_in_block, |r, words: &mut Vec<u64>| { let mut add = |word| words.push(word); add(r.0); add(r.1); add(r.3); }),
        ::fact_ingest::words(&facts.r_reg_jump, |r, words: &mut Vec<u64>| { let mut add = |word| words.push(word); add(r.0); }),
        ::fact_ingest::words(&facts.r_reg_used_for, |r, words: &mut Vec<u64>| { let mut add = |word| words.push(word); add(r.0); }),
        ::fact_ingest::words(&facts.r_register_access, |r, words: &mut Vec<u64>| { let mut add = |word| words.push(word); add(r.0); }),
        ::fact_ingest::words(&facts.r_relative_address, |r, words: &mut Vec<u64>| { let mut add = |word| words.push(word); add(r.0); add(r.1); add(r.2); add(r.3); add(r.4); }),
        ::fact_ingest::words(&facts.r_relative_address_start, |r, words: &mut Vec<u64>| { let mut add = |word| words.push(word); add(r.0); add(r.1); add(r.2); add(r.3); }),
        ::fact_ingest::words(&facts.r_relocation, |r, words: &mut Vec<u64>| { let mut add = |word| words.push(word); add(r.0); add(r.3 as u64); add(r.4); }),
        ::fact_ingest::words(&facts.r_relocation_adjustment_total, |r, words: &mut Vec<u64>| { let mut add = |word| words.push(word); add(r.0); add(r.1 as u64); }),
        ::fact_ingest::words(&facts.r_simple_data_access_pattern, |r, words: &mut Vec<u64>| { let mut add = |word| words.push(word); add(r.0); add(r.1); add(r.2); add(r.3); }),
        ::fact_ingest::words(&facts.r_stack_base_reg_move, |r, words: &mut Vec<u64>| { let mut add = |word| words.push(word); add(r.0); add(r.1); }),
        ::fact_ingest::words(&facts.r_stack_def_use_block_last_def, |r, words: &mut Vec<u64>| { let mut add = |word| words.push(word); add(r.0); add(r.1); add(r.3 as u64); }),
        ::fact_ingest::words(&facts.r_stack_def_use_def, |r, words: &mut Vec<u64>| { let mut add = |word| words.push(word); add(r.0); add(r.2 as u64); }),
        ::fact_ingest::words(&facts.r_stack_def_use_defined_in_block, |r, words: &mut Vec<u64>| { let mut add = |word| words.push(word); add(r.0); add(r.2 as u64); }),
        ::fact_ingest::words(&facts.r_stack_def_use_live_var_def, |r, words: &mut Vec<u64>| { let mut add = |word| words.push(word); add(r.0); add(r.2 as u64); add(r.4 as u64); add(r.5); }),
        ::fact_ingest::words(&facts.r_stack_def_use_moves_limit, |r, words: &mut Vec<u64>| { let mut add = |word| words.push(word); add(r.0); }),
        ::fact_ingest::words(&facts.r_stack_def_use_ref_in_block, |r, words: &mut Vec<u64>| { let mut add = |word| words.push(word); add(r.0); add(r.2 as u64); }),
        ::fact_ingest::words(&facts.r_stack_def_use_used, |r, words: &mut Vec<u64>| { let mut add = |word| words.push(word); add(r.0); add(r.2 as u64); add(r.3); }),
        ::fact_ingest::words(&facts.r_stack_def_use_used_in_block, |r, words: &mut Vec<u64>| { let mut add = |word| words.push(word); add(r.0); add(r.1); add(r.3 as u64); add(r.4); }),
        ::fact_ingest::words(&facts.r_step_limit, |r, words: &mut Vec<u64>| { let mut add = |word| words.push(word); add(r.0); }),
        ::fact_ingest::words(&facts.r_symbol, |r, words: &mut Vec<u64>| { let mut add = |word| words.push(word); add(r.0); add(r.1); add(r.5); add(r.7); }),
        ::fact_ingest::words(&facts.r_symbolic_expr_from_relocation, |r, words: &mut Vec<u64>| { let mut add = |word| words.push(word); add(r.0); add(r.1); add(r.3 as u64); add(r.4); }),
        ::fact_ingest::words(&facts.r_take_address, |r, words: &mut Vec<u64>| { let mut add = |word| words.push(word); add(r.0); add(r.1); }),
        ::fact_ingest::words(&facts.r_tls_descriptor, |r, words: &mut Vec<u64>| { let mut add = |word| words.push(word); add(r.0); add(r.1); }),
        ::fact_ingest::words(&facts.r_tls_index, |r, words: &mut Vec<u64>| { let mut add = |word| words.push(word); add(r.0); add(r.1); }),
        ::fact_ingest::words(&facts.r_tls_segment, |r, words: &mut Vec<u64>| { let mut add = |word| words.push(word); add(r.0); add(r.1); add(r.2); }),
        ::fact_ingest::words(&facts.r_step_limit_small, |r, words: &mut Vec<u64>| { let mut add = |word| words.push(word); add(r.0); }),
        ::fact_ingest::words(&facts.r_mem, |r, words: &mut Vec<u64>| { let mut add = |word| words.push(word); add(r.0); add(r.1); add(r.2); add(r.3 as u64); }),
    ])
}

/// Encode loaded inputs; `words` must hold every `input_words` word.
pub fn encode(facts: Facts, words: &::cq_word::Dictionary) -> Coded {
    let shortcuts = crate::liveness::shortcuts(&facts);
    let mut segments = ::fact_ingest::map(facts.r_data_segment, |(b, e)| (crate::code_u(words, b), crate::code_u(words, e)));
    Coded {
        r_live_shortcut: ::fact_ingest::map(shortcuts, |(p, b)| (crate::code_u(words, p), crate::code_u(words, b))),
        r_segment_cover: crate::segments::cover(&mut segments),
        r_adjusts_stack_in_block: ::fact_ingest::map(facts.r_adjusts_stack_in_block, |r| (crate::code_u(words, r.0), crate::code_u(words, r.1), r.2, crate::code_n(words, r.3), )),
        r_after_end: ::fact_ingest::map(facts.r_after_end, |r| (crate::code_u(words, r.0), crate::code_u(words, r.1), )),
        r_arch_call: ::fact_ingest::map(facts.r_arch_call, |r| (crate::code_u(words, r.0), crate::code_u(words, r.1), )),
        r_arch_cmp_operation: ::fact_ingest::map(facts.r_arch_cmp_operation, |r| (r.0, )),
        r_arch_cmp_zero_operation: ::fact_ingest::map(facts.r_arch_cmp_zero_operation, |r| (r.0, )),
        r_arch_condition_flags_reg: ::fact_ingest::map(facts.r_arch_condition_flags_reg, |r| (r.0, )),
        r_arch_conditional: ::fact_ingest::map(facts.r_arch_conditional, |r| (crate::code_u(words, r.0), r.1, )),
        r_arch_extend_load: ::fact_ingest::map(facts.r_arch_extend_load, |r| (crate::code_u(words, r.0), crate::code_u(words, r.1), crate::code_u(words, r.2), )),
        r_arch_extend_reg: ::fact_ingest::map(facts.r_arch_extend_reg, |r| (crate::code_u(words, r.0), r.1, crate::code_u(words, r.2), crate::code_u(words, r.3), )),
        r_arch_jump: ::fact_ingest::map(facts.r_arch_jump, |r| (crate::code_u(words, r.0), )),
        r_arch_memory_access: ::fact_ingest::map(facts.r_arch_memory_access, |r| (r.0, crate::code_u(words, r.1), crate::code_u(words, r.2), crate::code_u(words, r.3), r.4, r.5, r.6, crate::code_n(words, r.7), crate::code_n(words, r.8), )),
        r_arch_move_reg_imm: ::fact_ingest::map(facts.r_arch_move_reg_imm, |r| (crate::code_u(words, r.0), r.1, crate::code_n(words, r.2), crate::code_u(words, r.3), )),
        r_arch_move_reg_reg: ::fact_ingest::map(facts.r_arch_move_reg_reg, |r| (crate::code_u(words, r.0), r.1, r.2, )),
        r_arch_pc_relative_addr: ::fact_ingest::map(facts.r_arch_pc_relative_addr, |r| (crate::code_u(words, r.0), r.1, crate::code_u(words, r.2), )),
        r_arch_reg_arithmetic_operation: ::fact_ingest::map(facts.r_arch_reg_arithmetic_operation, |r| (crate::code_u(words, r.0), r.1, r.2, crate::code_n(words, r.3), crate::code_n(words, r.4), )),
        r_arch_reg_reg_arithmetic_operation: ::fact_ingest::map(facts.r_arch_reg_reg_arithmetic_operation, |r| (crate::code_u(words, r.0), r.1, r.2, r.3, crate::code_n(words, r.4), crate::code_n(words, r.5), )),
        r_arch_register_size_bytes: ::fact_ingest::map(facts.r_arch_register_size_bytes, |r| (r.0, crate::code_u(words, r.1), )),
        r_arch_return_reg: ::fact_ingest::map(facts.r_arch_return_reg, |r| (r.0, )),
        r_arch_stack_pointer: ::fact_ingest::map(facts.r_arch_stack_pointer, |r| (r.0, )),
        r_arch_store_immediate: ::fact_ingest::map(facts.r_arch_store_immediate, |r| (crate::code_u(words, r.0), crate::code_u(words, r.1), crate::code_u(words, r.2), crate::code_n(words, r.3), r.4, r.5, crate::code_n(words, r.6), crate::code_n(words, r.7), )),
        r_base_address: ::fact_ingest::map(facts.r_base_address, |r| (crate::code_u(words, r.0), )),
        r_base_relative_operation: ::fact_ingest::map(facts.r_base_relative_operation, |r| (crate::code_u(words, r.0), crate::code_u(words, r.1), )),
        r_binary_format: ::fact_ingest::map(facts.r_binary_format, |r| (r.0, )),
        r_block: ::fact_ingest::map(facts.r_block, |r| (crate::code_u(words, r.0), )),
        r_block_instruction_next: ::fact_ingest::map(facts.r_block_instruction_next, |r| (crate::code_u(words, r.0), crate::code_u(words, r.1), crate::code_u(words, r.2), )),
        r_block_last_instruction: ::fact_ingest::map(facts.r_block_last_instruction, |r| (crate::code_u(words, r.0), crate::code_u(words, r.1), )),
        r_call_tls_get_addr: ::fact_ingest::map(facts.r_call_tls_get_addr, |r| (crate::code_u(words, r.0), r.1, )),
        r_cmp_immediate_to_reg: ::fact_ingest::map(facts.r_cmp_immediate_to_reg, |r| (crate::code_u(words, r.0), r.1, crate::code_u(words, r.2), crate::code_n(words, r.3), )),
        r_cmp_reg_to_reg: ::fact_ingest::map(facts.r_cmp_reg_to_reg, |r| (crate::code_u(words, r.0), r.1, r.2, )),
        r_code_in_block: ::fact_ingest::map(facts.r_code_in_block, |r| (crate::code_u(words, r.0), crate::code_u(words, r.1), )),
        r_conditional_jump: ::fact_ingest::map(facts.r_conditional_jump, |r| (crate::code_u(words, r.0), )),
        r_data_access: ::fact_ingest::map(facts.r_data_access, |r| (crate::code_u(words, r.0), crate::code_u(words, r.1), r.2, r.3, r.4, crate::code_n(words, r.5), crate::code_n(words, r.6), crate::code_u(words, r.7), )),
        r_data_segment: segments,
        r_defined_symbol: ::fact_ingest::map(facts.r_defined_symbol, |r| (crate::code_u(words, r.0), crate::code_u(words, r.1), r.2, r.3, r.4, crate::code_u(words, r.5), r.6, crate::code_u(words, r.7), r.8, )),
        r_direct_call: ::fact_ingest::map(facts.r_direct_call, |r| (crate::code_u(words, r.0), crate::code_u(words, r.1), )),
        r_direct_jump: ::fact_ingest::map(facts.r_direct_jump, |r| (crate::code_u(words, r.0), crate::code_u(words, r.1), )),
        r_got_reference_pointer: ::fact_ingest::map(facts.r_got_reference_pointer, |r| (crate::code_u(words, r.0), )),
        r_got_section: ::fact_ingest::map(facts.r_got_section, |r| (r.0, )),
        r_instruction: ::fact_ingest::map(facts.r_instruction, |r| (crate::code_u(words, r.0), crate::code_u(words, r.1), r.2, r.3, crate::code_u(words, r.4), crate::code_u(words, r.5), crate::code_u(words, r.6), crate::code_u(words, r.7), crate::code_u(words, r.8), crate::code_u(words, r.9), )),
        r_instruction_displacement_offset: ::fact_ingest::map(facts.r_instruction_displacement_offset, |r| (crate::code_u(words, r.0), crate::code_u(words, r.1), crate::code_u(words, r.2), crate::code_u(words, r.3), )),
        r_instruction_get_dest_op: ::fact_ingest::map(facts.r_instruction_get_dest_op, |r| (crate::code_u(words, r.0), crate::code_u(words, r.1), crate::code_u(words, r.2), )),
        r_instruction_get_op: ::fact_ingest::map(facts.r_instruction_get_op, |r| (crate::code_u(words, r.0), crate::code_u(words, r.1), crate::code_u(words, r.2), )),
        r_instruction_get_src_op: ::fact_ingest::map(facts.r_instruction_get_src_op, |r| (crate::code_u(words, r.0), crate::code_u(words, r.1), crate::code_u(words, r.2), )),
        r_instruction_has_relocation: ::fact_ingest::map(facts.r_instruction_has_relocation, |r| (crate::code_u(words, r.0), crate::code_u(words, r.1), )),
        r_inter_procedural_edge: ::fact_ingest::map(facts.r_inter_procedural_edge, |r| (crate::code_u(words, r.0), crate::code_u(words, r.1), )),
        r_is_padding: ::fact_ingest::map(facts.r_is_padding, |r| (crate::code_u(words, r.0), )),
        r_is_xor_reset: ::fact_ingest::map(facts.r_is_xor_reset, |r| (crate::code_u(words, r.0), )),
        r_limit_reg_op: ::fact_ingest::map(facts.r_limit_reg_op, |r| (crate::code_u(words, r.0), r.1, r.2, crate::code_n(words, r.3), )),
        r_limit_type_map: ::fact_ingest::map(facts.r_limit_type_map, |r| (r.0, r.1, r.2, crate::code_n(words, r.3), crate::code_n(words, r.4), )),
        r_loaded_section: ::fact_ingest::map(facts.r_loaded_section, |r| (crate::code_u(words, r.0), crate::code_u(words, r.1), r.2, )),
        r_lsda_callsite_addresses: ::fact_ingest::map(facts.r_lsda_callsite_addresses, |r| (crate::code_u(words, r.0), crate::code_u(words, r.1), crate::code_u(words, r.2), )),
        r_may_fallthrough: ::fact_ingest::map(facts.r_may_fallthrough, |r| (crate::code_u(words, r.0), crate::code_u(words, r.1), )),
        r_next: ::fact_ingest::map(facts.r_next, |r| (crate::code_u(words, r.0), crate::code_u(words, r.1), )),
        r_no_return_call_propagated: ::fact_ingest::map(facts.r_no_return_call_propagated, |r| (crate::code_u(words, r.0), )),
        r_no_value_reg_limit: ::fact_ingest::map(facts.r_no_value_reg_limit, |r| (crate::code_u(words, r.0), )),
        r_op_immediate: ::fact_ingest::map(facts.r_op_immediate, |r| (crate::code_u(words, r.0), crate::code_n(words, r.1), crate::code_u(words, r.2), )),
        r_op_immediate_and_reg: ::fact_ingest::map(facts.r_op_immediate_and_reg, |r| (crate::code_u(words, r.0), r.1, r.2, crate::code_u(words, r.3), crate::code_n(words, r.4), )),
        r_op_indirect: ::fact_ingest::map(facts.r_op_indirect, |r| (crate::code_u(words, r.0), r.1, r.2, r.3, crate::code_n(words, r.4), crate::code_n(words, r.5), crate::code_u(words, r.6), )),
        r_op_indirect_mapped: ::fact_ingest::map(facts.r_op_indirect_mapped, |r| (crate::code_u(words, r.0), r.1, r.2, r.3, crate::code_n(words, r.4), crate::code_n(words, r.5), crate::code_u(words, r.6), )),
        r_op_regdirect: ::fact_ingest::map(facts.r_op_regdirect, |r| (crate::code_u(words, r.0), r.1, )),
        r_op_regdirect_contains_reg: ::fact_ingest::map(facts.r_op_regdirect_contains_reg, |r| (crate::code_u(words, r.0), r.1, )),
        r_pc_relative_operand: ::fact_ingest::map(facts.r_pc_relative_operand, |r| (crate::code_u(words, r.0), crate::code_u(words, r.1), crate::code_u(words, r.2), )),
        r_possible_rva_operand: ::fact_ingest::map(facts.r_possible_rva_operand, |r| (crate::code_u(words, r.0), crate::code_u(words, r.1), crate::code_u(words, r.2), )),
        r_reg_call: ::fact_ingest::map(facts.r_reg_call, |r| (crate::code_u(words, r.0), r.1, )),
        r_reg_def_use_block_last_def: ::fact_ingest::map(facts.r_reg_def_use_block_last_def, |r| (crate::code_u(words, r.0), crate::code_u(words, r.1), r.2, )),
        r_reg_def_use_def: ::fact_ingest::map(facts.r_reg_def_use_def, |r| (crate::code_u(words, r.0), r.1, )),
        r_reg_def_use_defined_in_block: ::fact_ingest::map(facts.r_reg_def_use_defined_in_block, |r| (crate::code_u(words, r.0), r.1, )),
        r_reg_def_use_flow_def: ::fact_ingest::map(facts.r_reg_def_use_flow_def, |r| (crate::code_u(words, r.0), r.1, crate::code_u(words, r.2), crate::code_n(words, r.3), )),
        r_reg_def_use_live_var_def: ::fact_ingest::map(facts.r_reg_def_use_live_var_def, |r| (crate::code_u(words, r.0), r.1, r.2, crate::code_u(words, r.3), )),
        r_reg_def_use_ref_in_block: ::fact_ingest::map(facts.r_reg_def_use_ref_in_block, |r| (crate::code_u(words, r.0), r.1, )),
        r_reg_def_use_return_block_end: ::fact_ingest::map(facts.r_reg_def_use_return_block_end, |r| (crate::code_u(words, r.0), crate::code_u(words, r.1), crate::code_u(words, r.2), crate::code_u(words, r.3), )),
        r_reg_def_use_used: ::fact_ingest::map(facts.r_reg_def_use_used, |r| (crate::code_u(words, r.0), r.1, crate::code_u(words, r.2), )),
        r_reg_def_use_used_in_block: ::fact_ingest::map(facts.r_reg_def_use_used_in_block, |r| (crate::code_u(words, r.0), crate::code_u(words, r.1), r.2, crate::code_u(words, r.3), )),
        r_reg_jump: ::fact_ingest::map(facts.r_reg_jump, |r| (crate::code_u(words, r.0), r.1, )),
        r_reg_map: ::fact_ingest::map(facts.r_reg_map, |r| (r.0, r.1, )),
        r_reg_used_for: ::fact_ingest::map(facts.r_reg_used_for, |r| (crate::code_u(words, r.0), r.1, r.2, )),
        r_register_access: ::fact_ingest::map(facts.r_register_access, |r| (crate::code_u(words, r.0), r.1, r.2, )),
        r_relative_address: ::fact_ingest::map(facts.r_relative_address, |r| (crate::code_u(words, r.0), crate::code_u(words, r.1), crate::code_u(words, r.2), crate::code_u(words, r.3), crate::code_u(words, r.4), r.5, )),
        r_relative_address_start: ::fact_ingest::map(facts.r_relative_address_start, |r| (crate::code_u(words, r.0), crate::code_u(words, r.1), crate::code_u(words, r.2), crate::code_u(words, r.3), r.4, )),
        r_relocation: ::fact_ingest::map(facts.r_relocation, |r| (crate::code_u(words, r.0), r.1, r.2, crate::code_n(words, r.3), crate::code_u(words, r.4), r.5, r.6, )),
        r_relocation_adjustment_total: ::fact_ingest::map(facts.r_relocation_adjustment_total, |r| (crate::code_u(words, r.0), crate::code_n(words, r.1), )),
        r_simple_data_access_pattern: ::fact_ingest::map(facts.r_simple_data_access_pattern, |r| (crate::code_u(words, r.0), crate::code_u(words, r.1), crate::code_u(words, r.2), crate::code_u(words, r.3), )),
        r_stack_base_reg_move: ::fact_ingest::map(facts.r_stack_base_reg_move, |r| (crate::code_u(words, r.0), crate::code_u(words, r.1), r.2, r.3, )),
        r_stack_def_use_block_last_def: ::fact_ingest::map(facts.r_stack_def_use_block_last_def, |r| (crate::code_u(words, r.0), crate::code_u(words, r.1), r.2, crate::code_n(words, r.3), )),
        r_stack_def_use_def: ::fact_ingest::map(facts.r_stack_def_use_def, |r| (crate::code_u(words, r.0), r.1, crate::code_n(words, r.2), )),
        r_stack_def_use_defined_in_block: ::fact_ingest::map(facts.r_stack_def_use_defined_in_block, |r| (crate::code_u(words, r.0), r.1, crate::code_n(words, r.2), )),
        r_stack_def_use_live_var_def: ::fact_ingest::map(facts.r_stack_def_use_live_var_def, |r| (crate::code_u(words, r.0), r.1, crate::code_n(words, r.2), r.3, crate::code_n(words, r.4), crate::code_u(words, r.5), )),
        r_stack_def_use_moves_limit: ::fact_ingest::map(facts.r_stack_def_use_moves_limit, |r| (crate::code_u(words, r.0), )),
        r_stack_def_use_ref_in_block: ::fact_ingest::map(facts.r_stack_def_use_ref_in_block, |r| (crate::code_u(words, r.0), r.1, crate::code_n(words, r.2), )),
        r_stack_def_use_used: ::fact_ingest::map(facts.r_stack_def_use_used, |r| (crate::code_u(words, r.0), r.1, crate::code_n(words, r.2), crate::code_u(words, r.3), )),
        r_stack_def_use_used_in_block: ::fact_ingest::map(facts.r_stack_def_use_used_in_block, |r| (crate::code_u(words, r.0), crate::code_u(words, r.1), r.2, crate::code_n(words, r.3), crate::code_u(words, r.4), )),
        r_step_limit: ::fact_ingest::map(facts.r_step_limit, |r| (crate::code_u(words, r.0), )),
        r_symbol: ::fact_ingest::map(facts.r_symbol, |r| (crate::code_u(words, r.0), crate::code_u(words, r.1), r.2, r.3, r.4, crate::code_u(words, r.5), r.6, crate::code_u(words, r.7), r.8, )),
        r_symbolic_expr_from_relocation: ::fact_ingest::map(facts.r_symbolic_expr_from_relocation, |r| (crate::code_u(words, r.0), crate::code_u(words, r.1), r.2, crate::code_n(words, r.3), crate::code_u(words, r.4), )),
        r_take_address: ::fact_ingest::map(facts.r_take_address, |r| (crate::code_u(words, r.0), crate::code_u(words, r.1), )),
        r_tls_descriptor: ::fact_ingest::map(facts.r_tls_descriptor, |r| (crate::code_u(words, r.0), crate::code_u(words, r.1), )),
        r_tls_index: ::fact_ingest::map(facts.r_tls_index, |r| (crate::code_u(words, r.0), crate::code_u(words, r.1), )),
        r_tls_segment: ::fact_ingest::map(facts.r_tls_segment, |r| (crate::code_u(words, r.0), crate::code_u(words, r.1), crate::code_u(words, r.2), )),
        r_track_register: ::fact_ingest::map(facts.r_track_register, |r| (r.0, )),
        r_step_limit_small: ::fact_ingest::map(facts.r_step_limit_small, |r| (crate::code_u(words, r.0), )),
        r_mem: ::fact_ingest::map(facts.r_mem, |r| (crate::code_u(words, r.0), crate::code_u(words, r.1), crate::code_u(words, r.2), crate::code_n(words, r.3), )),
    }
}

/// Every `.output` plus `.printsize`-only derived relations, flattened, as word codes.
#[derive(Clone, Debug, Default)]
pub struct Results {
    pub r_value_reg: Vec<(u32, u32, u32, u32, i32, i32, u32, )>,
    pub r_base_relative_jump: Vec<(u32, u32, )>,
    pub r_base_relative_operand: Vec<(u32, u32, u32, )>,
    pub r_block_next: Vec<(u32, u32, u32, )>,
    pub r_cmp_defines: Vec<(u32, u32, u32, )>,
    pub r_compare_and_jump_immediate: Vec<(u32, u32, u32, u32, i32, )>,
    pub r_compare_and_jump_indirect: Vec<(u32, u32, u32, u32, i32, )>,
    pub r_compare_and_jump_register: Vec<(u32, u32, u32, u32, u32, )>,
    pub r_const_value_reg_used: Vec<(u32, u32, u32, u32, i32, )>,
    pub r_def_used_for_address: Vec<(u32, u32, u32, )>,
    pub r_flags_and_jump_pair: Vec<(u32, u32, u32, )>,
    pub r_got_relative_operand: Vec<(u32, u32, u32, )>,
    pub r_jump_table_element_access: Vec<(u32, u32, u32, u32, )>,
    pub r_jump_table_max: Vec<(u32, u32, )>,
    pub r_jump_table_signed: Vec<(u32, u32, )>,
    pub r_jump_table_start: Vec<(u32, u32, u32, u32, i32, )>,
    pub r_jump_table_target: Vec<(u32, u32, )>,
    pub r_last_value_reg_limit: Vec<(u32, u32, u32, i32, u32, u32, )>,
    pub r_reg_def_use_def_used: Vec<(u32, u32, u32, u32, )>,
    pub r_reg_def_use_live_var_at_block_end: Vec<(u32, u32, u32, )>,
    pub r_reg_def_use_live_var_at_prior_used: Vec<(u32, u32, u32, )>,
    pub r_reg_def_use_live_var_used: Vec<(u32, u32, u32, u32, u32, u32, )>,
    pub r_reg_def_use_return_val_used: Vec<(u32, u32, u32, u32, u32, )>,
    pub r_reg_has_base_image: Vec<(u32, u32, )>,
    pub r_reg_has_got: Vec<(u32, u32, )>,
    pub r_reg_reg_arithmetic_operation_defs: Vec<(u32, u32, u32, u32, u32, u32, i32, i32, )>,
    pub r_relative_jump_table_entry_candidate: Vec<(u32, u32, u32, u32, u32, i32, i32, )>,
    pub r_stack_def_use_def_used: Vec<(u32, u32, i32, u32, u32, i32, u32, )>,
    pub r_stack_def_use_live_var_at_block_end: Vec<(u32, u32, u32, i32, )>,
    pub r_stack_def_use_live_var_at_prior_used: Vec<(u32, u32, u32, i32, )>,
    pub r_stack_def_use_live_var_used: Vec<(u32, u32, i32, u32, i32, u32, u32, u32, )>,
    pub r_stack_def_use_live_var_used_in_block: Vec<(u32, u32, u32, i32, u32, i32, u32, u32, u32, )>,
    pub r_tls_desc_call: Vec<(u32, u32, u32, )>,
    pub r_tls_get_addr: Vec<(u32, u32, u32, )>,
    pub r_value_reg_edge: Vec<(u32, u32, u32, u32, i32, i32, )>,
    pub r_value_reg_limit: Vec<(u32, u32, u32, i32, u32, )>,
    pub r_value_reg_unsupported: Vec<(u32, u32, )>,
    pub r_base_relative_operation: Vec<(u32, u32, )>,
}

pub const OUTPUTS: [&str; 37] = ["value_reg", "base_relative_jump", "base_relative_operand", "block_next", "cmp_defines", "compare_and_jump_immediate", "compare_and_jump_indirect", "compare_and_jump_register", "const_value_reg_used", "def_used_for_address", "flags_and_jump_pair", "got_relative_operand", "jump_table_element_access", "jump_table_max", "jump_table_signed", "jump_table_start", "jump_table_target", "last_value_reg_limit", "reg_def_use_def_used", "reg_def_use_live_var_at_block_end", "reg_def_use_live_var_at_prior_used", "reg_def_use_live_var_used", "reg_def_use_return_val_used", "reg_has_base_image", "reg_has_got", "reg_reg_arithmetic_operation_defs", "relative_jump_table_entry_candidate", "stack_def_use_def_used", "stack_def_use_live_var_at_block_end", "stack_def_use_live_var_at_prior_used", "stack_def_use_live_var_used", "stack_def_use_live_var_used_in_block", "tls_desc_call", "tls_get_addr", "value_reg_edge", "value_reg_limit", "value_reg_unsupported"];
pub const RETURNED: [&str; 38] = ["value_reg", "base_relative_jump", "base_relative_operand", "block_next", "cmp_defines", "compare_and_jump_immediate", "compare_and_jump_indirect", "compare_and_jump_register", "const_value_reg_used", "def_used_for_address", "flags_and_jump_pair", "got_relative_operand", "jump_table_element_access", "jump_table_max", "jump_table_signed", "jump_table_start", "jump_table_target", "last_value_reg_limit", "reg_def_use_def_used", "reg_def_use_live_var_at_block_end", "reg_def_use_live_var_at_prior_used", "reg_def_use_live_var_used", "reg_def_use_return_val_used", "reg_has_base_image", "reg_has_got", "reg_reg_arithmetic_operation_defs", "relative_jump_table_entry_candidate", "stack_def_use_def_used", "stack_def_use_live_var_at_block_end", "stack_def_use_live_var_at_prior_used", "stack_def_use_live_var_used", "stack_def_use_live_var_used_in_block", "tls_desc_call", "tls_get_addr", "value_reg_edge", "value_reg_limit", "value_reg_unsupported", "base_relative_operation"];

impl Results {
    pub fn counts(&self) -> Vec<(&'static str, usize)> {
        vec![("value_reg", self.r_value_reg.len()), ("base_relative_jump", self.r_base_relative_jump.len()), ("base_relative_operand", self.r_base_relative_operand.len()), ("block_next", self.r_block_next.len()), ("cmp_defines", self.r_cmp_defines.len()), ("compare_and_jump_immediate", self.r_compare_and_jump_immediate.len()), ("compare_and_jump_indirect", self.r_compare_and_jump_indirect.len()), ("compare_and_jump_register", self.r_compare_and_jump_register.len()), ("const_value_reg_used", self.r_const_value_reg_used.len()), ("def_used_for_address", self.r_def_used_for_address.len()), ("flags_and_jump_pair", self.r_flags_and_jump_pair.len()), ("got_relative_operand", self.r_got_relative_operand.len()), ("jump_table_element_access", self.r_jump_table_element_access.len()), ("jump_table_max", self.r_jump_table_max.len()), ("jump_table_signed", self.r_jump_table_signed.len()), ("jump_table_start", self.r_jump_table_start.len()), ("jump_table_target", self.r_jump_table_target.len()), ("last_value_reg_limit", self.r_last_value_reg_limit.len()), ("reg_def_use_def_used", self.r_reg_def_use_def_used.len()), ("reg_def_use_live_var_at_block_end", self.r_reg_def_use_live_var_at_block_end.len()), ("reg_def_use_live_var_at_prior_used", self.r_reg_def_use_live_var_at_prior_used.len()), ("reg_def_use_live_var_used", self.r_reg_def_use_live_var_used.len()), ("reg_def_use_return_val_used", self.r_reg_def_use_return_val_used.len()), ("reg_has_base_image", self.r_reg_has_base_image.len()), ("reg_has_got", self.r_reg_has_got.len()), ("reg_reg_arithmetic_operation_defs", self.r_reg_reg_arithmetic_operation_defs.len()), ("relative_jump_table_entry_candidate", self.r_relative_jump_table_entry_candidate.len()), ("stack_def_use_def_used", self.r_stack_def_use_def_used.len()), ("stack_def_use_live_var_at_block_end", self.r_stack_def_use_live_var_at_block_end.len()), ("stack_def_use_live_var_at_prior_used", self.r_stack_def_use_live_var_at_prior_used.len()), ("stack_def_use_live_var_used", self.r_stack_def_use_live_var_used.len()), ("stack_def_use_live_var_used_in_block", self.r_stack_def_use_live_var_used_in_block.len()), ("tls_desc_call", self.r_tls_desc_call.len()), ("tls_get_addr", self.r_tls_get_addr.len()), ("value_reg_edge", self.r_value_reg_edge.len()), ("value_reg_limit", self.r_value_reg_limit.len()), ("value_reg_unsupported", self.r_value_reg_unsupported.len()), ("base_relative_operation", self.r_base_relative_operation.len())]
    }
    /// Write each `.output` as Souffle TSV (`NAME.csv`) into `dir`, decoding words.
    pub fn write(&self, dir: &std::path::Path, interner: &crate::Interner, words: &::cq_word::Dictionary) -> crate::Result<()> {
        crate::write_rows(&dir.join("value_reg.csv"), &self.r_value_reg, |out, row| writeln!(out, "{}\t{}\t{}\t{}\t{}\t{}\t{}", words.dec_u(row.0), interner.name(row.1), words.dec_u(row.2), interner.name(row.3), words.dec_n(row.4), words.dec_n(row.5), words.dec_u(row.6)))?;
        crate::write_rows(&dir.join("base_relative_jump.csv"), &self.r_base_relative_jump, |out, row| writeln!(out, "{}\t{}", words.dec_u(row.0), words.dec_u(row.1)))?;
        crate::write_rows(&dir.join("base_relative_operand.csv"), &self.r_base_relative_operand, |out, row| writeln!(out, "{}\t{}\t{}", words.dec_u(row.0), words.dec_u(row.1), words.dec_u(row.2)))?;
        crate::write_rows(&dir.join("block_next.csv"), &self.r_block_next, |out, row| writeln!(out, "{}\t{}\t{}", words.dec_u(row.0), words.dec_u(row.1), words.dec_u(row.2)))?;
        crate::write_rows(&dir.join("cmp_defines.csv"), &self.r_cmp_defines, |out, row| writeln!(out, "{}\t{}\t{}", words.dec_u(row.0), words.dec_u(row.1), interner.name(row.2)))?;
        crate::write_rows(&dir.join("compare_and_jump_immediate.csv"), &self.r_compare_and_jump_immediate, |out, row| writeln!(out, "{}\t{}\t{}\t{}\t{}", words.dec_u(row.0), words.dec_u(row.1), interner.name(row.2), interner.name(row.3), words.dec_n(row.4)))?;
        crate::write_rows(&dir.join("compare_and_jump_indirect.csv"), &self.r_compare_and_jump_indirect, |out, row| writeln!(out, "{}\t{}\t{}\t{}\t{}", words.dec_u(row.0), words.dec_u(row.1), interner.name(row.2), words.dec_u(row.3), words.dec_n(row.4)))?;
        crate::write_rows(&dir.join("compare_and_jump_register.csv"), &self.r_compare_and_jump_register, |out, row| writeln!(out, "{}\t{}\t{}\t{}\t{}", words.dec_u(row.0), words.dec_u(row.1), interner.name(row.2), interner.name(row.3), interner.name(row.4)))?;
        crate::write_rows(&dir.join("const_value_reg_used.csv"), &self.r_const_value_reg_used, |out, row| writeln!(out, "{}\t{}\t{}\t{}\t{}", words.dec_u(row.0), words.dec_u(row.1), words.dec_u(row.2), interner.name(row.3), words.dec_n(row.4)))?;
        crate::write_rows(&dir.join("def_used_for_address.csv"), &self.r_def_used_for_address, |out, row| writeln!(out, "{}\t{}\t{}", words.dec_u(row.0), interner.name(row.1), interner.name(row.2)))?;
        crate::write_rows(&dir.join("flags_and_jump_pair.csv"), &self.r_flags_and_jump_pair, |out, row| writeln!(out, "{}\t{}\t{}", words.dec_u(row.0), words.dec_u(row.1), interner.name(row.2)))?;
        crate::write_rows(&dir.join("got_relative_operand.csv"), &self.r_got_relative_operand, |out, row| writeln!(out, "{}\t{}\t{}", words.dec_u(row.0), words.dec_u(row.1), words.dec_u(row.2)))?;
        crate::write_rows(&dir.join("jump_table_element_access.csv"), &self.r_jump_table_element_access, |out, row| writeln!(out, "{}\t{}\t{}\t{}", words.dec_u(row.0), words.dec_u(row.1), words.dec_u(row.2), interner.name(row.3)))?;
        crate::write_rows(&dir.join("jump_table_max.csv"), &self.r_jump_table_max, |out, row| writeln!(out, "{}\t{}", words.dec_u(row.0), words.dec_u(row.1)))?;
        crate::write_rows(&dir.join("jump_table_signed.csv"), &self.r_jump_table_signed, |out, row| writeln!(out, "{}\t{}", words.dec_u(row.0), words.dec_u(row.1)))?;
        crate::write_rows(&dir.join("jump_table_start.csv"), &self.r_jump_table_start, |out, row| writeln!(out, "{}\t{}\t{}\t{}\t{}", words.dec_u(row.0), words.dec_u(row.1), words.dec_u(row.2), words.dec_u(row.3), words.dec_n(row.4)))?;
        crate::write_rows(&dir.join("jump_table_target.csv"), &self.r_jump_table_target, |out, row| writeln!(out, "{}\t{}", words.dec_u(row.0), words.dec_u(row.1)))?;
        crate::write_rows(&dir.join("last_value_reg_limit.csv"), &self.r_last_value_reg_limit, |out, row| writeln!(out, "{}\t{}\t{}\t{}\t{}\t{}", words.dec_u(row.0), words.dec_u(row.1), interner.name(row.2), words.dec_n(row.3), interner.name(row.4), words.dec_u(row.5)))?;
        crate::write_rows(&dir.join("reg_def_use_def_used.csv"), &self.r_reg_def_use_def_used, |out, row| writeln!(out, "{}\t{}\t{}\t{}", words.dec_u(row.0), interner.name(row.1), words.dec_u(row.2), words.dec_u(row.3)))?;
        crate::write_rows(&dir.join("reg_def_use_live_var_at_block_end.csv"), &self.r_reg_def_use_live_var_at_block_end, |out, row| writeln!(out, "{}\t{}\t{}", words.dec_u(row.0), words.dec_u(row.1), interner.name(row.2)))?;
        crate::write_rows(&dir.join("reg_def_use_live_var_at_prior_used.csv"), &self.r_reg_def_use_live_var_at_prior_used, |out, row| writeln!(out, "{}\t{}\t{}", words.dec_u(row.0), words.dec_u(row.1), interner.name(row.2)))?;
        crate::write_rows(&dir.join("reg_def_use_live_var_used.csv"), &self.r_reg_def_use_live_var_used, |out, row| writeln!(out, "{}\t{}\t{}\t{}\t{}\t{}", words.dec_u(row.0), interner.name(row.1), interner.name(row.2), words.dec_u(row.3), words.dec_u(row.4), words.dec_u(row.5)))?;
        crate::write_rows(&dir.join("reg_def_use_return_val_used.csv"), &self.r_reg_def_use_return_val_used, |out, row| writeln!(out, "{}\t{}\t{}\t{}\t{}", words.dec_u(row.0), words.dec_u(row.1), interner.name(row.2), words.dec_u(row.3), words.dec_u(row.4)))?;
        crate::write_rows(&dir.join("reg_has_base_image.csv"), &self.r_reg_has_base_image, |out, row| writeln!(out, "{}\t{}", words.dec_u(row.0), interner.name(row.1)))?;
        crate::write_rows(&dir.join("reg_has_got.csv"), &self.r_reg_has_got, |out, row| writeln!(out, "{}\t{}", words.dec_u(row.0), interner.name(row.1)))?;
        crate::write_rows(&dir.join("reg_reg_arithmetic_operation_defs.csv"), &self.r_reg_reg_arithmetic_operation_defs, |out, row| writeln!(out, "{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}", words.dec_u(row.0), interner.name(row.1), words.dec_u(row.2), interner.name(row.3), words.dec_u(row.4), interner.name(row.5), words.dec_n(row.6), words.dec_n(row.7)))?;
        crate::write_rows(&dir.join("relative_jump_table_entry_candidate.csv"), &self.r_relative_jump_table_entry_candidate, |out, row| writeln!(out, "{}\t{}\t{}\t{}\t{}\t{}\t{}", words.dec_u(row.0), words.dec_u(row.1), words.dec_u(row.2), words.dec_u(row.3), words.dec_u(row.4), words.dec_n(row.5), words.dec_n(row.6)))?;
        crate::write_rows(&dir.join("stack_def_use_def_used.csv"), &self.r_stack_def_use_def_used, |out, row| writeln!(out, "{}\t[{}, {}]\t{}\t[{}, {}]\t{}", words.dec_u(row.0), interner.name(row.1), words.dec_n(row.2), words.dec_u(row.3), interner.name(row.4), words.dec_n(row.5), words.dec_u(row.6)))?;
        crate::write_rows(&dir.join("stack_def_use_live_var_at_block_end.csv"), &self.r_stack_def_use_live_var_at_block_end, |out, row| writeln!(out, "{}\t{}\t[{}, {}]", words.dec_u(row.0), words.dec_u(row.1), interner.name(row.2), words.dec_n(row.3)))?;
        crate::write_rows(&dir.join("stack_def_use_live_var_at_prior_used.csv"), &self.r_stack_def_use_live_var_at_prior_used, |out, row| writeln!(out, "{}\t{}\t[{}, {}]", words.dec_u(row.0), words.dec_u(row.1), interner.name(row.2), words.dec_n(row.3)))?;
        crate::write_rows(&dir.join("stack_def_use_live_var_used.csv"), &self.r_stack_def_use_live_var_used, |out, row| writeln!(out, "{}\t[{}, {}]\t[{}, {}]\t{}\t{}\t{}", words.dec_u(row.0), interner.name(row.1), words.dec_n(row.2), interner.name(row.3), words.dec_n(row.4), words.dec_u(row.5), words.dec_u(row.6), words.dec_u(row.7)))?;
        crate::write_rows(&dir.join("stack_def_use_live_var_used_in_block.csv"), &self.r_stack_def_use_live_var_used_in_block, |out, row| writeln!(out, "{}\t{}\t[{}, {}]\t[{}, {}]\t{}\t{}\t{}", words.dec_u(row.0), words.dec_u(row.1), interner.name(row.2), words.dec_n(row.3), interner.name(row.4), words.dec_n(row.5), words.dec_u(row.6), words.dec_u(row.7), words.dec_u(row.8)))?;
        crate::write_rows(&dir.join("tls_desc_call.csv"), &self.r_tls_desc_call, |out, row| writeln!(out, "{}\t{}\t{}", words.dec_u(row.0), words.dec_u(row.1), words.dec_u(row.2)))?;
        crate::write_rows(&dir.join("tls_get_addr.csv"), &self.r_tls_get_addr, |out, row| writeln!(out, "{}\t{}\t{}", words.dec_u(row.0), words.dec_u(row.1), words.dec_u(row.2)))?;
        crate::write_rows(&dir.join("value_reg_edge.csv"), &self.r_value_reg_edge, |out, row| writeln!(out, "{}\t{}\t{}\t{}\t{}\t{}", words.dec_u(row.0), interner.name(row.1), words.dec_u(row.2), interner.name(row.3), words.dec_n(row.4), words.dec_n(row.5)))?;
        crate::write_rows(&dir.join("value_reg_limit.csv"), &self.r_value_reg_limit, |out, row| writeln!(out, "{}\t{}\t{}\t{}\t{}", words.dec_u(row.0), words.dec_u(row.1), interner.name(row.2), words.dec_n(row.3), interner.name(row.4)))?;
        crate::write_rows(&dir.join("value_reg_unsupported.csv"), &self.r_value_reg_unsupported, |out, row| writeln!(out, "{}\t{}", words.dec_u(row.0), interner.name(row.1)))?;
        Ok(())
    }
}

/// Instantiate the full program with the selected compiler pipeline.
#[macro_export]
macro_rules! ddisasm_full_engine {
    ($name:ident, $words:ty, pipeline { $($pipeline:tt)* }) => {
#[allow(non_snake_case, unused_variables, clippy::all)]
pub fn $name(facts: $crate::Coded, consts: $crate::Consts, words: $words) -> $crate::Results {
    let (r_value_reg, r_base_relative_jump, r_base_relative_operand, r_block_next, r_cmp_defines, r_compare_and_jump_immediate, r_compare_and_jump_indirect, r_compare_and_jump_register, r_const_value_reg_used, r_def_used_for_address, r_flags_and_jump_pair, r_got_relative_operand, r_jump_table_element_access, r_jump_table_max, r_jump_table_signed, r_jump_table_start, r_jump_table_target, r_last_value_reg_limit, r_reg_def_use_def_used, r_reg_def_use_live_var_at_block_end, r_reg_def_use_live_var_at_prior_used, r_reg_def_use_live_var_used, r_reg_def_use_return_val_used, r_reg_has_base_image, r_reg_has_got, r_reg_reg_arithmetic_operation_defs, r_relative_jump_table_entry_candidate, r_stack_def_use_def_used, r_stack_def_use_live_var_at_block_end, r_stack_def_use_live_var_at_prior_used, r_stack_def_use_live_var_used, r_stack_def_use_live_var_used_in_block, r_tls_desc_call, r_tls_get_addr, r_value_reg_edge, r_value_reg_limit, r_value_reg_unsupported, r_base_relative_operation,) = ::cq_datalog::datalog! {
        pipeline { $($pipeline)* }
        struct DdisasmFull;
        relation r_adjusts_stack_in_block(c0: u32, c1: u32, c2: u32, c3: i32) = (facts.r_adjusts_stack_in_block);
        relation r_after_end(c0: u32, c1: u32) = (facts.r_after_end);
        relation r_arch_call(c0: u32, c1: u32) = (facts.r_arch_call);
        relation r_arch_cmp_operation(c0: u32) = (facts.r_arch_cmp_operation);
        relation r_arch_cmp_zero_operation(c0: u32) = (facts.r_arch_cmp_zero_operation);
        relation r_arch_condition_flags_reg(c0: u32) = (facts.r_arch_condition_flags_reg);
        relation r_arch_conditional(c0: u32, c1: u32) = (facts.r_arch_conditional);
        relation r_arch_extend_load(c0: u32, c1: u32, c2: u32) = (facts.r_arch_extend_load);
        relation r_arch_extend_reg(c0: u32, c1: u32, c2: u32, c3: u32) = (facts.r_arch_extend_reg);
        relation r_arch_jump(c0: u32) = (facts.r_arch_jump);
        relation r_arch_memory_access(c0: u32, c1: u32, c2: u32, c3: u32, c4: u32, c5: u32, c6: u32, c7: i32, c8: i32) = (facts.r_arch_memory_access);
        relation r_arch_move_reg_imm(c0: u32, c1: u32, c2: i32, c3: u32) = (facts.r_arch_move_reg_imm);
        relation r_arch_move_reg_reg(c0: u32, c1: u32, c2: u32) = (facts.r_arch_move_reg_reg);
        relation r_arch_pc_relative_addr(c0: u32, c1: u32, c2: u32) = (facts.r_arch_pc_relative_addr);
        relation r_arch_reg_arithmetic_operation(c0: u32, c1: u32, c2: u32, c3: i32, c4: i32) = (facts.r_arch_reg_arithmetic_operation);
        relation r_arch_reg_reg_arithmetic_operation(c0: u32, c1: u32, c2: u32, c3: u32, c4: i32, c5: i32) = (facts.r_arch_reg_reg_arithmetic_operation);
        relation r_arch_register_size_bytes(c0: u32, c1: u32) = (facts.r_arch_register_size_bytes);
        relation r_arch_return_reg(c0: u32) = (facts.r_arch_return_reg);
        relation r_arch_stack_pointer(c0: u32) = (facts.r_arch_stack_pointer);
        relation r_arch_store_immediate(c0: u32, c1: u32, c2: u32, c3: i32, c4: u32, c5: u32, c6: i32, c7: i32) = (facts.r_arch_store_immediate);
        relation r_base_address(c0: u32) = (facts.r_base_address);
        relation r_base_relative_operation_input(c0: u32, c1: u32) = (facts.r_base_relative_operation);
        relation r_binary_format(c0: u32) = (facts.r_binary_format);
        relation r_block(c0: u32) = (facts.r_block);
        relation r_block_instruction_next(c0: u32, c1: u32, c2: u32) = (facts.r_block_instruction_next);
        relation r_block_last_instruction(c0: u32, c1: u32) = (facts.r_block_last_instruction);
        relation r_call_tls_get_addr(c0: u32, c1: u32) = (facts.r_call_tls_get_addr);
        relation r_cmp_immediate_to_reg(c0: u32, c1: u32, c2: u32, c3: i32) = (facts.r_cmp_immediate_to_reg);
        relation r_cmp_reg_to_reg(c0: u32, c1: u32, c2: u32) = (facts.r_cmp_reg_to_reg);
        relation r_code_in_block(c0: u32, c1: u32) = (facts.r_code_in_block);
        relation r_conditional_jump(c0: u32) = (facts.r_conditional_jump);
        relation r_data_access(c0: u32, c1: u32, c2: u32, c3: u32, c4: u32, c5: i32, c6: i32, c7: u32) = (facts.r_data_access);
        relation r_data_segment(c0: u32, c1: u32) = (facts.r_data_segment);
        relation r_defined_symbol(c0: u32, c1: u32, c2: u32, c3: u32, c4: u32, c5: u32, c6: u32, c7: u32, c8: u32) = (facts.r_defined_symbol);
        relation r_direct_call(c0: u32, c1: u32) = (facts.r_direct_call);
        relation r_direct_jump(c0: u32, c1: u32) = (facts.r_direct_jump);
        relation r_got_reference_pointer(c0: u32) = (facts.r_got_reference_pointer);
        relation r_got_section(c0: u32) = (facts.r_got_section);
        relation r_instruction(c0: u32, c1: u32, c2: u32, c3: u32, c4: u32, c5: u32, c6: u32, c7: u32, c8: u32, c9: u32) = (facts.r_instruction);
        relation r_instruction_displacement_offset(c0: u32, c1: u32, c2: u32, c3: u32) = (facts.r_instruction_displacement_offset);
        relation r_instruction_get_dest_op(c0: u32, c1: u32, c2: u32) = (facts.r_instruction_get_dest_op);
        relation r_instruction_get_op(c0: u32, c1: u32, c2: u32) = (facts.r_instruction_get_op);
        relation r_instruction_get_src_op(c0: u32, c1: u32, c2: u32) = (facts.r_instruction_get_src_op);
        relation r_instruction_has_relocation(c0: u32, c1: u32) = (facts.r_instruction_has_relocation);
        relation r_inter_procedural_edge(c0: u32, c1: u32) = (facts.r_inter_procedural_edge);
        relation r_is_padding(c0: u32) = (facts.r_is_padding);
        relation r_is_xor_reset(c0: u32) = (facts.r_is_xor_reset);
        relation r_limit_reg_op(c0: u32, c1: u32, c2: u32, c3: i32) = (facts.r_limit_reg_op);
        relation r_limit_type_map(c0: u32, c1: u32, c2: u32, c3: i32, c4: i32) = (facts.r_limit_type_map);
        relation r_loaded_section(c0: u32, c1: u32, c2: u32) = (facts.r_loaded_section);
        relation r_lsda_callsite_addresses(c0: u32, c1: u32, c2: u32) = (facts.r_lsda_callsite_addresses);
        relation r_may_fallthrough(c0: u32, c1: u32) = (facts.r_may_fallthrough);
        relation r_next(c0: u32, c1: u32) = (facts.r_next);
        relation r_no_return_call_propagated(c0: u32) = (facts.r_no_return_call_propagated);
        relation r_no_value_reg_limit_input(c0: u32) = (facts.r_no_value_reg_limit);
        relation r_op_immediate(c0: u32, c1: i32, c2: u32) = (facts.r_op_immediate);
        relation r_op_immediate_and_reg(c0: u32, c1: u32, c2: u32, c3: u32, c4: i32) = (facts.r_op_immediate_and_reg);
        relation r_op_indirect(c0: u32, c1: u32, c2: u32, c3: u32, c4: i32, c5: i32, c6: u32) = (facts.r_op_indirect);
        relation r_op_indirect_mapped(c0: u32, c1: u32, c2: u32, c3: u32, c4: i32, c5: i32, c6: u32) = (facts.r_op_indirect_mapped);
        relation r_op_regdirect(c0: u32, c1: u32) = (facts.r_op_regdirect);
        relation r_op_regdirect_contains_reg(c0: u32, c1: u32) = (facts.r_op_regdirect_contains_reg);
        relation r_pc_relative_operand(c0: u32, c1: u32, c2: u32) = (facts.r_pc_relative_operand);
        relation r_possible_rva_operand(c0: u32, c1: u32, c2: u32) = (facts.r_possible_rva_operand);
        relation r_reg_call(c0: u32, c1: u32) = (facts.r_reg_call);
        relation r_reg_def_use_block_last_def(c0: u32, c1: u32, c2: u32) = (facts.r_reg_def_use_block_last_def);
        relation r_reg_def_use_def(c0: u32, c1: u32) = (facts.r_reg_def_use_def);
        relation r_reg_def_use_defined_in_block(c0: u32, c1: u32) = (facts.r_reg_def_use_defined_in_block);
        relation r_reg_def_use_flow_def(c0: u32, c1: u32, c2: u32, c3: i32) = (facts.r_reg_def_use_flow_def);
        relation r_reg_def_use_live_var_def(c0: u32, c1: u32, c2: u32, c3: u32) = (facts.r_reg_def_use_live_var_def);
        relation r_reg_def_use_ref_in_block(c0: u32, c1: u32) = (facts.r_reg_def_use_ref_in_block);
        relation r_reg_def_use_return_block_end(c0: u32, c1: u32, c2: u32, c3: u32) = (facts.r_reg_def_use_return_block_end);
        relation r_reg_def_use_used(c0: u32, c1: u32, c2: u32) = (facts.r_reg_def_use_used);
        relation r_reg_def_use_used_in_block(c0: u32, c1: u32, c2: u32, c3: u32) = (facts.r_reg_def_use_used_in_block);
        relation r_reg_jump(c0: u32, c1: u32) = (facts.r_reg_jump);
        relation r_reg_map(c0: u32, c1: u32) = (facts.r_reg_map);
        relation r_reg_used_for(c0: u32, c1: u32, c2: u32) = (facts.r_reg_used_for);
        relation r_register_access(c0: u32, c1: u32, c2: u32) = (facts.r_register_access);
        relation r_relative_address(c0: u32, c1: u32, c2: u32, c3: u32, c4: u32, c5: u32) = (facts.r_relative_address);
        relation r_relative_address_start(c0: u32, c1: u32, c2: u32, c3: u32, c4: u32) = (facts.r_relative_address_start);
        relation r_relocation(c0: u32, c1: u32, c2: u32, c3: i32, c4: u32, c5: u32, c6: u32) = (facts.r_relocation);
        relation r_relocation_adjustment_total(c0: u32, c1: i32) = (facts.r_relocation_adjustment_total);
        relation r_simple_data_access_pattern(c0: u32, c1: u32, c2: u32, c3: u32) = (facts.r_simple_data_access_pattern);
        relation r_stack_base_reg_move(c0: u32, c1: u32, c2: u32, c3: u32) = (facts.r_stack_base_reg_move);
        relation r_stack_def_use_block_last_def(c0: u32, c1: u32, c2: u32, c3: i32) = (facts.r_stack_def_use_block_last_def);
        relation r_stack_def_use_def(c0: u32, c1: u32, c2: i32) = (facts.r_stack_def_use_def);
        relation r_stack_def_use_defined_in_block(c0: u32, c1: u32, c2: i32) = (facts.r_stack_def_use_defined_in_block);
        relation r_stack_def_use_live_var_def(c0: u32, c1: u32, c2: i32, c3: u32, c4: i32, c5: u32) = (facts.r_stack_def_use_live_var_def);
        relation r_stack_def_use_moves_limit(c0: u32) = (facts.r_stack_def_use_moves_limit);
        relation r_stack_def_use_ref_in_block(c0: u32, c1: u32, c2: i32) = (facts.r_stack_def_use_ref_in_block);
        relation r_stack_def_use_used(c0: u32, c1: u32, c2: i32, c3: u32) = (facts.r_stack_def_use_used);
        relation r_stack_def_use_used_in_block(c0: u32, c1: u32, c2: u32, c3: i32, c4: u32) = (facts.r_stack_def_use_used_in_block);
        relation r_step_limit(c0: u32) = (facts.r_step_limit);
        relation r_symbol(c0: u32, c1: u32, c2: u32, c3: u32, c4: u32, c5: u32, c6: u32, c7: u32, c8: u32) = (facts.r_symbol);
        relation r_symbolic_expr_from_relocation(c0: u32, c1: u32, c2: u32, c3: i32, c4: u32) = (facts.r_symbolic_expr_from_relocation);
        relation r_take_address(c0: u32, c1: u32) = (facts.r_take_address);
        relation r_tls_descriptor(c0: u32, c1: u32) = (facts.r_tls_descriptor);
        relation r_tls_index(c0: u32, c1: u32) = (facts.r_tls_index);
        relation r_tls_segment(c0: u32, c1: u32, c2: u32) = (facts.r_tls_segment);
        relation r_track_register(c0: u32) = (facts.r_track_register);
        relation r_step_limit_small(c0: u32) = (facts.r_step_limit_small);
        relation r_mem(ea: u32, width: u32, unsigned: u32, signed: i32) = (facts.r_mem);
        relation r_live_shortcut(c0: u32, c1: u32) = (facts.r_live_shortcut);
        relation r_segment_cover(lo: u32, hi: u32, peak: u32) = (facts.r_segment_cover);
        relation r_value_reg(c0: u32, c1: u32, c2: u32, c3: u32, c4: i32, c5: i32, c6: u32);
        relation r_base_relative_jump(c0: u32, c1: u32);
        relation r_base_relative_operand(c0: u32, c1: u32, c2: u32);
        relation r_block_next(c0: u32, c1: u32, c2: u32);
        relation r_cmp_defines(c0: u32, c1: u32, c2: u32);
        relation r_compare_and_jump_immediate(c0: u32, c1: u32, c2: u32, c3: u32, c4: i32);
        relation r_compare_and_jump_indirect(c0: u32, c1: u32, c2: u32, c3: u32, c4: i32);
        relation r_compare_and_jump_register(c0: u32, c1: u32, c2: u32, c3: u32, c4: u32);
        relation r_const_value_reg_used(c0: u32, c1: u32, c2: u32, c3: u32, c4: i32);
        relation r_def_used_for_address(c0: u32, c1: u32, c2: u32);
        relation r_flags_and_jump_pair(c0: u32, c1: u32, c2: u32);
        relation r_got_relative_operand(c0: u32, c1: u32, c2: u32);
        relation r_jump_table_element_access(c0: u32, c1: u32, c2: u32, c3: u32);
        relation r_jump_table_max(c0: u32, c1: u32);
        relation r_jump_table_signed(c0: u32, c1: u32);
        relation r_jump_table_start(c0: u32, c1: u32, c2: u32, c3: u32, c4: i32);
        relation r_jump_table_target(c0: u32, c1: u32);
        relation r_last_value_reg_limit(c0: u32, c1: u32, c2: u32, c3: i32, c4: u32, c5: u32);
        relation r_reg_def_use_def_used(c0: u32, c1: u32, c2: u32, c3: u32);
        relation r_reg_def_use_live_var_at_block_end(c0: u32, c1: u32, c2: u32);
        relation r_reg_def_use_live_var_at_prior_used(c0: u32, c1: u32, c2: u32);
        relation r_reg_def_use_live_var_used(c0: u32, c1: u32, c2: u32, c3: u32, c4: u32, c5: u32);
        relation r_reg_def_use_return_val_used(c0: u32, c1: u32, c2: u32, c3: u32, c4: u32);
        relation r_reg_has_base_image(c0: u32, c1: u32);
        relation r_reg_has_got(c0: u32, c1: u32);
        relation r_reg_reg_arithmetic_operation_defs(c0: u32, c1: u32, c2: u32, c3: u32, c4: u32, c5: u32, c6: i32, c7: i32);
        relation r_relative_jump_table_entry_candidate(c0: u32, c1: u32, c2: u32, c3: u32, c4: u32, c5: i32, c6: i32);
        relation r_stack_def_use_def_used(c0: u32, c1: u32, c2: i32, c3: u32, c4: u32, c5: i32, c6: u32);
        relation r_stack_def_use_live_var_at_block_end(c0: u32, c1: u32, c2: u32, c3: i32);
        relation r_stack_def_use_live_var_at_prior_used(c0: u32, c1: u32, c2: u32, c3: i32);
        relation r_stack_def_use_live_var_used(c0: u32, c1: u32, c2: i32, c3: u32, c4: i32, c5: u32, c6: u32, c7: u32);
        relation r_stack_def_use_live_var_used_in_block(c0: u32, c1: u32, c2: u32, c3: i32, c4: u32, c5: i32, c6: u32, c7: u32, c8: u32);
        relation r_tls_desc_call(c0: u32, c1: u32, c2: u32);
        relation r_tls_get_addr(c0: u32, c1: u32, c2: u32);
        relation r_value_reg_edge(c0: u32, c1: u32, c2: u32, c3: u32, c4: i32, c5: i32);
        relation r_value_reg_limit(c0: u32, c1: u32, c2: u32, c3: i32, c4: u32);
        relation r_value_reg_unsupported(c0: u32, c1: u32);
        relation r_base_relative_operation(c0: u32, c1: u32);
        relation r_no_value_reg_limit(c0: u32);
        relation r_range689_src(c0: u32, c1: u32, c2: u32, c3: u32, c4: u32, c5: u32);
        relation r_range689_elem(c0: u32, c1: u32, c2: u32, c3: u32);
        output r_value_reg, r_base_relative_jump, r_base_relative_operand, r_block_next, r_cmp_defines, r_compare_and_jump_immediate, r_compare_and_jump_indirect, r_compare_and_jump_register, r_const_value_reg_used, r_def_used_for_address, r_flags_and_jump_pair, r_got_relative_operand, r_jump_table_element_access, r_jump_table_max, r_jump_table_signed, r_jump_table_start, r_jump_table_target, r_last_value_reg_limit, r_reg_def_use_def_used, r_reg_def_use_live_var_at_block_end, r_reg_def_use_live_var_at_prior_used, r_reg_def_use_live_var_used, r_reg_def_use_return_val_used, r_reg_has_base_image, r_reg_has_got, r_reg_reg_arithmetic_operation_defs, r_relative_jump_table_entry_candidate, r_stack_def_use_def_used, r_stack_def_use_live_var_at_block_end, r_stack_def_use_live_var_at_prior_used, r_stack_def_use_live_var_used, r_stack_def_use_live_var_used_in_block, r_tls_desc_call, r_tls_get_addr, r_value_reg_edge, r_value_reg_limit, r_value_reg_unsupported, r_base_relative_operation;
        L0261_no_value_reg_limit_input: r_no_value_reg_limit(*v_c0) :- r_no_value_reg_limit_input(v_c0);
        L0193_base_relative_operation_input: r_base_relative_operation(*v_c0, *v_c1) :- r_base_relative_operation_input(v_c0, v_c1);
        L0367_block_next: r_block_next(*v_Block, *v_EA, *v_Block2) :- r_block_last_instruction(v_Block, v_EA), r_may_fallthrough(v_EA, v_Block2), r_block(v_Block2), !r_no_return_call_propagated(v_EA), !r_inter_procedural_edge(v_EA, v_Block2);
        L0373_block_next: r_block_next(*v_Block, *v_EA, *v_Block2) :- r_lsda_callsite_addresses(v_Beg, v_End, v_Block2), r_block_last_instruction(v_Block, v_EA), r_block(v_Block2), where v_EA >= v_Beg, where v_EA < v_End;
        L0379_block_next: r_block_next(*v_Block, *v_EA, *v_EA_next) :- r_block_last_instruction(v_Block, v_EA), r_direct_jump(v_EA, v_EA_next), !r_inter_procedural_edge(v_EA, v_EA_next);
        L0383_compare_and_jump_immediate: r_compare_and_jump_immediate(*v_EA, *v_EA, *v_CC, *v_Reg, (0i32)) :- r_instruction(v_EA, _, _, v_Operation, _, _, _, _, _, _), r_arch_cmp_zero_operation(v_Operation), r_arch_jump(v_EA), r_arch_conditional(v_EA, v_CC), r_instruction_get_op(v_EA, _, v_Op), r_op_regdirect_contains_reg(v_Op, v_Reg);
        L0390_compare_and_jump_immediate: r_compare_and_jump_immediate(*v_EA, *v_EA, *v_CC, *v_Reg, (0i32)) :- r_instruction(v_EA, _, _, v_Operation, _, _, _, _, _, _), r_arch_cmp_zero_operation(v_Operation), r_arch_jump(v_EA), r_arch_conditional(v_EA, v_CC), r_instruction_get_op(v_EA, _, v_Op), r_register_access(v_EA, v_RegIn, consts.s_R), r_reg_map(v_RegIn, v_Reg), !r_op_regdirect_contains_reg(v_Op, v_Reg);
        L0399_compare_and_jump_register: r_compare_and_jump_register(*v_EA, *v_EA, *v_CC, *v_Reg1, *v_Reg2) :- r_cmp_reg_to_reg(v_EA, v_Reg1, v_Reg2), r_arch_jump(v_EA), r_arch_conditional(v_EA, v_CC);
        L0403_def_used_for_address: r_def_used_for_address(*v_EA, *v_Reg, consts.s_PCRelative) :- r_arch_pc_relative_addr(v_EA, v_Reg, _);
        L0405_got_relative_operand: r_got_relative_operand(*v_EA, *v_Index, words.intern_u(((words.dec_u((*v_TargetEA)) as i64).wrapping_add(words.dec_n((*v_Addend))).wrapping_add(words.dec_n((*v_Adjustment))) as u64))) :- r_relocation(v__tmp_53, consts.s_GOTOFF, v_Symbol, v_Addend, v_SymbolIndex, _, _), r_relocation_adjustment_total(v__tmp_53, v_Adjustment), r_symbol(v_TargetEA, _, _, _, _, _, _, v_SymbolIndex, v_Symbol), r_instruction_displacement_offset(v_EA, v_Index, v_DisplacementOffset, _), if words.dec_u((*v__tmp_53)) == words.dec_u((*v_EA)).wrapping_add(words.dec_u((*v_DisplacementOffset)));
        L0411_jump_table_element_access: r_jump_table_element_access(*v_EA, *v_Size, ((*v_TableStart) as u32), (*v_RegIndex)) :- r_data_access(v_EA, _, consts.s_NONE, consts.s_NONE, v_RegIndex, v__tmp_69, v_TableStart, v_Size), r_data_segment(v_Beg, v_End), where v_RegIndex != consts.s_NONE, if words.dec_n((*v__tmp_69)) == (words.dec_u((*v_Size)) as i64), let v_rank1: u32 = ((*v_TableStart) as u32), where v_rank1 >= v_Beg, where v_rank1 <= v_End;
        L0418_jump_table_element_access: r_jump_table_element_access(*v_EA, (1u32), ((*v_TableStart) as u32), (*v_RegBase)) :- r_data_access(v_EA, _, consts.s_NONE, v_RegBase, consts.s_NONE, _, v_TableStart, (1u32)), r_data_segment(v_Beg, v_End), where v_RegBase != consts.s_NONE, let v_rank1: u32 = ((*v_TableStart) as u32), where v_rank1 >= v_Beg, where v_rank1 <= v_End;
        L0424_reg_def_use_def_used: r_reg_def_use_def_used(*v_EA_def, *v_Var, *v_EA_used, *v_Index) :- r_reg_def_use_used(v_EA_used, v_Var, v_Index), r_reg_def_use_block_last_def(v_EA_used, v_EA_def, v_Var);
        L0427_reg_def_use_live_var_used: r_reg_def_use_live_var_used(*v_Block, *v_Var, *v_Var, *v_EA_used, *v_Index, (0u32)) :- r_reg_def_use_used_in_block(v_Block, v_EA_used, v_Var, v_Index), !r_reg_def_use_block_last_def(v_EA_used, _, v_Var);
        L0430_reg_has_base_image: r_reg_has_base_image(*v_EA, *v_Reg) :- r_base_address(v_ImageBase), r_pc_relative_operand(v_EA, _, v_ImageBase), r_code_in_block(v_EA, _), r_reg_def_use_def(v_EA, v_Reg), r_instruction(v_EA, _, _, consts.s_LEA, _, _, _, _, _, _);
        L0437_reg_has_base_image: r_reg_has_base_image(*v_EA_code, *v_Reg) :- r_binary_format(consts.s_PE), r_base_address(v_ImageBase), r_code_in_block(v_EA_code, _), r_arch_memory_access(consts.s_LOAD, v_EA_code, _, _, _, _, _, _, _), r_pc_relative_operand(v_EA_code, _, v_EA_data), r_mem(v_EA_data, (8u32), _, v_fs1), r_reg_def_use_def(v_EA_code, v_Reg), if words.dec_u((*v_ImageBase)) == (words.dec_n((*v_fs1)) as u64);
        L0446_relative_jump_table_entry_candidate: r_relative_jump_table_entry_candidate(*v_EA, *v_TableStart, (1u32), *v_Ref, *v_Dest, (4i32), (0i32)) :- r_relative_address(v_EA, (1u32), v_TableStart, v_Ref, v_Dest, consts.s_first), r_relative_address_start(v_Ref, (4u32), _, _, _), r_loaded_section(v_Start, v_End, _), where v_Dest < v_TableStart, where v_Ref >= v_Start, where v_Ref < v_End, where v_Dest >= v_Start, where v_Dest < v_End;
        L0455_stack_def_use_def_used: r_stack_def_use_def_used(*v_EA_def, *v_Var__BaseReg, *v_Var__StackPos, *v_EA_used, *v_Var__BaseReg, *v_Var__StackPos, *v_Index) :- r_stack_def_use_used(v_EA_used, v_Var__BaseReg, v_Var__StackPos, v_Index), r_stack_def_use_block_last_def(v_EA_used, v_EA_def, v_Var__BaseReg, v_Var__StackPos);
        L0458_stack_def_use_live_var_used_in_block: r_stack_def_use_live_var_used_in_block(*v_Block, *v_EA_used, *v_BaseReg, *v_StackPos, *v_BaseReg, *v_StackPos, *v_EA_used, *v_Index, (0u32)) :- r_stack_def_use_used_in_block(v_Block, v_EA_used, v_BaseReg, v_StackPos, v_Index);
        L0460_value_reg: r_value_reg(*v_EA, *v_Reg, *v_EA, consts.s_NONE, (0i32), ((*v_Val) as i32), (1u32)) :- r_arch_pc_relative_addr(v_EA, v_Reg, v_Val), r_track_register(v_Reg);
        L0463_value_reg: r_value_reg(*v_EA, *v_Reg, *v_EA, consts.s_NONE, (0i32), words.intern_n((words.dec_u((*v_EA)).wrapping_add(words.dec_u((*v_Size))) as i64).wrapping_add(words.dec_n((*v_Offset)))), (1u32)) :- r_code_in_block(v_EA, _), r_arch_reg_arithmetic_operation(v_EA, v_Reg, consts.s_RIP, (1i32), v_Offset), r_instruction(v_EA, v_Size, _, _, _, _, _, _, _, _), r_track_register(v_Reg), !r_instruction_has_relocation(v_EA, _);
        L0476_base_relative_jump: r_base_relative_jump(*v_EA_relop, *v_EA) :- r_reg_jump(v_EA, _), r_base_relative_operation(v_EA_relop, v_EA);
        L0479_base_relative_operand: r_base_relative_operand(*v_EA_used, *v_Op_index, *v_RVA) :- r_reg_has_base_image(v_EA_def, v_Reg), r_reg_def_use_def_used(v_EA_def, v_Reg, v_EA_used, v_Op_index), r_possible_rva_operand(v_EA_used, v_Op_index, v_RVA);
        L0484_base_relative_operand: r_base_relative_operand(*v_EA_def2, *v_Op_index_access, *v_RVA) :- r_reg_has_base_image(v_EA_def1, v_Reg1), r_reg_def_use_def_used(v_EA_def1, v_Reg1, v_EA, _), r_data_access(v_EA_def2, v_Op_index_access, consts.s_NONE, consts.s_NONE, _, (4i32), v_Offset, _), r_reg_def_use_def_used(v_EA_def2, v_Reg2, v_EA, _), r_possible_rva_operand(v_EA_def2, v_Op_index_access, v_RVA), r_data_access(v_EA, _, consts.s_NONE, v_Reg1, v_Reg2, (1i32), _, _), where v_Offset > 0i32;
        L0493_base_relative_operand: r_base_relative_operand(*v_EA_def2, *v_Op_index_access, *v_RVA) :- r_reg_has_base_image(v_EA_def1, v_Reg1), r_reg_def_use_def_used(v_EA_def1, v_Reg1, v_EA, _), r_data_access(v_EA_def2, v_Op_index_access, consts.s_NONE, consts.s_NONE, _, (4i32), v_Offset, _), r_reg_def_use_def_used(v_EA_def2, v_Reg2, v_EA, _), r_possible_rva_operand(v_EA_def2, v_Op_index_access, v_RVA), r_data_access(v_EA, _, consts.s_NONE, v_Reg2, v_Reg1, (1i32), _, _), where v_Offset > 0i32;
        L0502_base_relative_operand: r_base_relative_operand(*v_EA_def1, *v_Op_index, ((*v_Value) as u32)) :- r_reg_has_base_image(v_EA_def2, v_Reg2), r_reg_def_use_def_used(v_EA_def2, v_Reg2, v_EA, _), r_arch_reg_reg_arithmetic_operation(v_EA, v_Reg1, v_Reg1, v_Reg2, (1i32), (0i32)), r_reg_def_use_def_used(v_EA_def1, v_Reg1, v_EA, _), r_instruction_get_op(v_EA_def1, v_Op_index, v_Op), r_instruction(v_EA_def1, _, _, consts.s_LEA, _, _, _, _, _, _), r_op_indirect(v_Op, _, _, _, _, v_Value, _), where v_Value > 0i32;
        L0513_base_relative_operand: r_base_relative_operand(*v_EA_def1, *v_Op_index, ((*v_Value) as u32)) :- r_reg_has_base_image(v_EA_def2, v_Reg2), r_reg_def_use_def_used(v_EA_def2, v_Reg2, v_EA, v_Op_index_access), r_data_access(v_EA, v_Op_index_access, consts.s_NONE, v_Reg2, v_Reg1, (1i32), (0i32), _), r_reg_def_use_def_used(v_EA_def1, v_Reg1, v_EA, _), r_instruction_get_op(v_EA_def1, v_Op_index, v_Op), r_instruction(v_EA_def1, _, _, consts.s_LEA, _, _, _, _, _, _), r_op_indirect(v_Op, _, _, _, _, v_Value, _), !r_instruction(v_EA, _, _, consts.s_LEA, _, _, _, _, _, _), where v_Value > 0i32;
        L0525_base_relative_operand: r_base_relative_operand(*v_EA_def1, *v_Op_index, ((*v_Value) as u32)) :- r_reg_has_base_image(v_EA_def2, v_Reg2), r_reg_def_use_def_used(v_EA_def2, v_Reg2, v_EA, v_Op_index_access), r_data_access(v_EA, v_Op_index_access, consts.s_NONE, v_Reg1, v_Reg2, (1i32), (0i32), _), r_reg_def_use_def_used(v_EA_def1, v_Reg1, v_EA, _), r_instruction_get_op(v_EA_def1, v_Op_index, v_Op), r_instruction(v_EA_def1, _, _, consts.s_LEA, _, _, _, _, _, _), r_op_indirect(v_Op, _, _, _, _, v_Value, _), !r_instruction(v_EA, _, _, consts.s_LEA, _, _, _, _, _, _), where v_Value > 0i32;
        L0537_base_relative_operation: r_base_relative_operation(*v_EA_relop, *v_EA_inst) :- r_base_relative_operand(v_EA_relop, _, _), r_reg_def_use_def_used(v_EA_relop, _, v_EA_inst, _);
        L0541_base_relative_operation: r_base_relative_operation(*v_EA_relop, *v_EA_next) :- r_base_relative_operand(v_EA_relop, _, _), r_reg_def_use_def_used(v_EA_relop, _, v_EA_inst, _), r_reg_def_use_def_used(v_EA_inst, _, v_EA_next, _);
        L0546_block_next: r_block_next(*v_Block, *v_EA, *v_Dest) :- r_block_last_instruction(v_Block, v_EA), r_jump_table_target(v_EA, v_Dest);
        L0550_cmp_defines: r_cmp_defines(*v_EA_jmp, *v_EA_dst, *v_Reg) :- r_compare_and_jump_immediate(_, v_EA_jmp, consts.s_E, v_Reg, _), r_direct_jump(v_EA_jmp, v_EA_dst);
        L0554_cmp_defines: r_cmp_defines(*v_EA_jmp, *v_EA_dst, *v_Reg) :- r_compare_and_jump_immediate(_, v_EA_jmp, consts.s_NE, v_Reg, _), r_may_fallthrough(v_EA_jmp, v_EA_dst);
        L0558_compare_and_jump_immediate: r_compare_and_jump_immediate(*v_EA_cmp, *v_EA_jmp, *v_CC, *v_Reg, *v_Immediate) :- r_flags_and_jump_pair(v_EA_cmp, v_EA_jmp, v_CC), r_instruction(v_EA_cmp, _, _, v_Operation, _, _, _, _, _, _), r_arch_cmp_operation(v_Operation), r_cmp_immediate_to_reg(v_EA_cmp, v_Reg, _, v_Immediate);
        L0564_compare_and_jump_indirect: r_compare_and_jump_indirect(*v_EA_cmp, *v_EA_jmp, *v_CC, *v_IndirectOp, *v_Immediate) :- r_flags_and_jump_pair(v_EA_cmp, v_EA_jmp, v_CC), r_instruction(v_EA_cmp, _, _, v_CmpOperation, _, _, _, _, _, _), r_arch_cmp_operation(v_CmpOperation), r_instruction_get_op(v_EA_cmp, _, v_IndirectOp), r_op_indirect(v_IndirectOp, _, _, _, _, _, _), r_instruction_get_op(v_EA_cmp, _, v_ImmOp), r_op_immediate(v_ImmOp, v_Immediate, _);
        L0573_compare_and_jump_register: r_compare_and_jump_register(*v_EA_cmp, *v_EA_jmp, *v_CC, *v_Reg1, *v_Reg2) :- r_flags_and_jump_pair(v_EA_cmp, v_EA_jmp, v_CC), r_cmp_reg_to_reg(v_EA_cmp, v_Reg1, v_Reg2);
        L0577_const_value_reg_used: r_const_value_reg_used(*v_UsedEA, *v_EADef, *v_EARegDef, *v_Reg, *v_Value) :- r_value_reg(v_EARegDef, v_Reg, v_EADef, consts.s_NONE, (0i32), v_Value, _), r_reg_def_use_def_used(v_EARegDef, v_Reg, v_UsedEA, _);
        L0581_def_used_for_address: r_def_used_for_address(*v_EA_def, *v_Reg, *v_Type) :- r_reg_def_use_def_used(v_EA_def, v_Reg, v_EA, _), r_reg_used_for(v_EA, v_Reg, v_Type);
        L0585_def_used_for_address: r_def_used_for_address(*v_EA_def, *v_Reg, *v_Type) :- r_def_used_for_address(v_EA_used, _, v_Type), r_reg_def_use_def_used(v_EA_def, v_Reg, v_EA_used, _);
        L0589_def_used_for_address: r_def_used_for_address(*v_EA_def, *v_Reg1, *v_Type) :- r_def_used_for_address(v_EALoad, v_Reg2, v_Type), r_arch_memory_access(consts.s_LOAD, v_EALoad, _, _, v_Reg2, v_RegBaseLoad, consts.s_NONE, _, v_StackPosLoad), r_stack_def_use_def_used(v_EAStore, v_RegBaseStore, v_StackPosStore, v_EALoad, v_RegBaseLoad, v_StackPosLoad, _), r_arch_memory_access(consts.s_STORE, v_EAStore, _, _, v_Reg1, v_RegBaseStore, consts.s_NONE, _, v_StackPosStore), r_reg_def_use_def_used(v_EA_def, v_Reg1, v_EAStore, _);
        L0598_flags_and_jump_pair: r_flags_and_jump_pair(*v_EA_flags, *v_EA_jmp, *v_CC) :- r_arch_condition_flags_reg(v_Reg), r_reg_def_use_def_used(v_EA_flags, v_Reg, v_EA_jmp, _), r_arch_jump(v_EA_jmp), r_arch_conditional(v_EA_jmp, v_CC);
        L0604_got_relative_operand: r_got_relative_operand(*v_EA3, *v_Index, ((*v_Dest) as u32)) :- r_reg_has_got(v_EA1, v_Reg1), r_reg_def_use_def_used(v_EA1, v_Reg1, v_EA2, _), r_arch_reg_reg_arithmetic_operation(v_EA2, v_Reg3, v_Reg1, v_Reg2, v_Mult, (0i32)), r_reg_def_use_def_used(v_EA2, v_Reg3, v_EA3, _), r_op_immediate_and_reg(v_EA3, _, v_Reg3, v_Index, _), r_value_reg(v_EA3, v_Reg3, _, v_Reg2, v_Mult, v_Dest, _);
        L0612_got_relative_operand: r_got_relative_operand(*v_EA, *v_Index, words.intern_u(words.dec_u((*v_Got)).wrapping_add((words.dec_n((*v_Offset)) as u64)))) :- r_reg_has_got(v_EA_base, v_Reg), r_reg_def_use_def_used(v_EA_base, v_Reg, v_EA, v_Index), r_instruction_get_op(v_EA, v_Index, v_Op), r_op_indirect_mapped(v_Op, consts.s_NONE, v_Reg, _, _, v_Offset, _), r_got_reference_pointer(v_Got), where v_Offset != 0i32;
        L0620_got_relative_operand: r_got_relative_operand(*v_EA, *v_Index, words.intern_u(words.dec_u((*v_Got)).wrapping_add((words.dec_n((*v_Offset)) as u64)))) :- r_reg_has_got(v_EA_base, v_Reg), r_reg_def_use_def_used(v_EA_base, v_Reg, v_EA, v_Index), r_instruction_get_op(v_EA, v_Index, v_Op), r_op_indirect_mapped(v_Op, consts.s_NONE, _, v_Reg, (1i32), v_Offset, _), r_got_reference_pointer(v_Got), where v_Offset != 0i32;
        L0628_jump_table_element_access: r_jump_table_element_access(*v_EA, *v_Size, *v_TableStartAddr, consts.s_NONE) :- r_pc_relative_operand(v_EA, (1u32), v_TableStartAddr), r_data_access(v_EA, _, _, _, _, _, _, v_Size), r_def_used_for_address(v_EA, _, consts.s_Jump), r_reg_def_use_def_used(v_EA, v_Reg1, v_EA_add, _), r_reg_def_use_def_used(v_EA2, v_Reg2, v_EA_add, _), r_take_address(v_EA2, v_TableStartAddr), r_arch_reg_reg_arithmetic_operation(v_EA_add, _, v_Reg2, v_Reg1, (1i32), (0i32)), r_data_segment(v_Beg, v_End), where v_TableStartAddr >= v_Beg, where v_TableStartAddr <= v_End;
        L0641_jump_table_element_access: r_jump_table_element_access(*v_EA, *v_Size, *v_TableStartAddr, consts.s_NONE) :- r_pc_relative_operand(v_EA, (1u32), v_TableStartAddr), r_data_access(v_EA, _, _, _, _, _, _, v_Size), r_def_used_for_address(v_EA, _, consts.s_Call), r_reg_def_use_def_used(v_EA, v_Reg1, v_EA_add, _), r_reg_def_use_def_used(v_EA2, v_Reg2, v_EA_add, _), r_take_address(v_EA2, v_TableStartAddr), r_arch_reg_reg_arithmetic_operation(v_EA_add, _, v_Reg2, v_Reg1, (1i32), (0i32)), r_data_segment(v_Beg, v_End), where v_TableStartAddr >= v_Beg, where v_TableStartAddr <= v_End;
        L0654_jump_table_element_access: r_jump_table_element_access(*v_EA, *v_Size, ((*v_TableStart) as u32), (*v_RegBase)) :- r_data_access(v_EA, _, consts.s_NONE, v_RegBase, v_RegIndex, (1i32), (0i32), v_Size), r_data_segment(v_Beg, v_End), let v_RegIndex_nn: u32 = (*v_RegIndex), r_const_value_reg_used(v_EA, _, _, v_RegIndex_nn, v_TableStart), where v_RegBase != consts.s_NONE, where v_RegIndex != consts.s_NONE, if (words.dec_n((*v_TableStart)) as u64) >= words.dec_u((*v_Beg)), if (words.dec_n((*v_TableStart)) as u64) <= words.dec_u((*v_End)), let v_rank1: u32 = words.rank_u((words.dec_n((*v_TableStart)) as u64)), where v_rank1 >= v_Beg, where v_rank1 <= v_End;
        L0664_jump_table_element_access: r_jump_table_element_access(*v_EA, *v_Size, words.intern_u((words.dec_n((*v_Base)).wrapping_add(words.dec_n((*v_Offset))) as u64)), (*v_RegIndex)) :- r_data_access(v_EA, _, consts.s_NONE, v_RegBase, v_RegIndex, v__tmp_70, v_Offset, v_Size), r_data_segment(v_Beg, v_End), let v_RegBase_nn: u32 = (*v_RegBase), r_const_value_reg_used(v_EA, _, _, v_RegBase_nn, v_Base), where v_RegBase != consts.s_NONE, where v_RegIndex != consts.s_NONE, if words.dec_n((*v__tmp_70)) == (words.dec_u((*v_Size)) as i64), if (words.dec_n((*v_Base)).wrapping_add(words.dec_n((*v_Offset))) as u64) >= words.dec_u((*v_Beg)), if (words.dec_n((*v_Base)).wrapping_add(words.dec_n((*v_Offset))) as u64) <= words.dec_u((*v_End)), let v_rank1: u32 = words.rank_u((words.dec_n((*v_Base)).wrapping_add(words.dec_n((*v_Offset))) as u64)), where v_rank1 >= v_Beg, where v_rank1 <= v_End;
        L0675_jump_table_max: r_jump_table_max(*v_TableStart, words.intern_u(words.dec_u((*v_TableStart)).wrapping_add((words.dec_n((*v_Value)) as u64).wrapping_mul(words.dec_u((*v_Size)))))) :- r_jump_table_element_access(v_EA, v_Size, v_TableStart, v_RegIndex), r_code_in_block(v_EA, v_Block), r_last_value_reg_limit(_, v_Block, v_RegIndex, v_Value, consts.s_MAX, _), !r_reg_def_use_block_last_def(v_EA, _, v_RegIndex), where v_Value >= 0i32;
        L0682_jump_table_max: r_jump_table_max(*v_TableStart, words.intern_u(words.dec_u((*v_TableStart)).wrapping_add((words.dec_n((*v_Value)) as u64).wrapping_mul(words.dec_u((*v_Size)))))) :- r_jump_table_element_access(v_EA, v_Size, v_TableStart, v_RegIndex), r_code_in_block(v_EA, _), r_reg_def_use_block_last_def(v_EA, v_EA_def, v_RegIndex), r_last_value_reg_limit(v_EA_def, _, v_RegIndex, v_Value, consts.s_MAX, _), where v_Value >= 0i32;
        L0689_range689_src: r_range689_src(*v_TableStart1, words.intern_u((*v_RangeEnd)), *v_Size1, *v_Size1, *v_Size2, *v_TableStart2) :- r_jump_table_element_access(v_EA1, v_Size1, v_TableStart1, _), r_jump_table_max(v_TableStart1, v_TableEnd1), r_reg_def_use_def_used(v_EA1, v_Reg, v_EA2, _), r_jump_table_element_access(v_EA2, v_Size2, v_TableStart2, v_Reg), let v_RangeEnd: u64 = words.dec_u((*v_TableEnd1)).wrapping_add(words.dec_u((*v_Size1))), where v_EA1 != v_EA2, where v_TableStart1 != v_TableStart2;
        L0689_range689_elem_seed: r_range689_elem(*v_RangeFrom, *v_RangeEnd, *v_RangeStep, *v_RangeFrom) :- r_range689_src(v_RangeFrom, v_RangeEnd, v_RangeStep, _, _, _), where v_RangeStep > 0u32, if words.dec_u((*v_RangeFrom)) < words.dec_u((*v_RangeEnd));
        L0689_range689_elem_seed0: r_range689_elem(*v_RangeFrom, *v_RangeEnd, (0u32), *v_RangeFrom) :- r_range689_src(v_RangeFrom, v_RangeEnd, (0u32), _, _, _), where v_RangeFrom != v_RangeEnd;
        L0689_range689_elem_step: r_range689_elem(*v_RangeFrom, *v_RangeEnd, *v_RangeStep, words.intern_u((*v_RangeNext))) :- r_range689_elem(v_RangeFrom, v_RangeEnd, v_RangeStep, v_RangeX), let v_RangeNext: u64 = words.dec_u((*v_RangeX)).wrapping_add(words.dec_u((*v_RangeStep))), where v_RangeStep > 0u32, if (*v_RangeNext) < words.dec_u((*v_RangeEnd)), if (*v_RangeNext) > words.dec_u((*v_RangeX));
        L0689_jump_table_max: r_jump_table_max(*v_TableStart2, words.intern_u(words.dec_u((*v_TableStart2)).wrapping_add(words.dec_u((*v_fu1)).wrapping_mul(words.dec_u((*v_Size2)))))) :- r_range689_elem(v_RangeFrom, v_RangeEnd, v_RangeStep, v_generator_0), r_range689_src(v_RangeFrom, v_RangeEnd, v_RangeStep, v_Size1, v_Size2, v_TableStart2), r_mem(v_generator_0, v_Size1, v_fu1, _);
        L0699_jump_table_signed: r_jump_table_signed(*v_TableStart, *v_Signed) :- r_jump_table_element_access(v_EA, v_Size, v_TableStart, _), let v__tmp_71: u32 = words.lookup_u((8u64).wrapping_mul(words.dec_u((*v_Size)))), r_arch_extend_load(v_EA, v_Signed, v__tmp_71);
        L0704_jump_table_signed: r_jump_table_signed(*v_TableStart, *v_Signed) :- r_jump_table_element_access(v_EA, v_Size, v_TableStart, _), r_value_reg(v_EA_used, _, v_EA, v_Reg, _, _, _), let v__tmp_72: u32 = words.lookup_u((8u64).wrapping_mul(words.dec_u((*v_Size)))), r_arch_extend_reg(v_EA_used, v_Reg, v_Signed, v__tmp_72);
        L0710_jump_table_signed: r_jump_table_signed(*v_TableStart, (0u32)) :- r_jump_table_element_access(v_EA, _, v_TableStart, _), r_instruction_get_dest_op(v_EA, _, v_DstOp), r_op_regdirect(v_DstOp, v_DefReg), r_reg_map(v_DefReg, v_DefRegMapped), r_value_reg(v_EA_used, _, v_EA, v_DefRegMapped, _, _, _), r_instruction_get_src_op(v_EA_used, _, v_Op), r_op_regdirect(v_Op, v_UsedReg), r_reg_map(v_UsedReg, v_DefRegMapped), r_arch_register_size_bytes(v_DefReg, v_DefSize), r_arch_register_size_bytes(v_UsedReg, v_UsedSize), where v_UsedSize > v_DefSize;
        L0723_jump_table_signed: r_jump_table_signed(*v_TableStart, (1u32)) :- r_jump_table_element_access(_, (8u32), v_TableStart, _);
        L0727_jump_table_start: r_jump_table_start(*v_EA_jump, (4u32), words.intern_u(words.dec_u((*v_ImageBase)).wrapping_add(words.dec_u((*v_Value)))), *v_ImageBase, (1i32)) :- r_base_address(v_ImageBase), r_base_relative_jump(v_EA_base, v_EA_jump), r_base_relative_operand(v_EA_base, _, v_Value);
        L0732_jump_table_start: r_jump_table_start(*v_EA_jump, *v_Size, *v_TableStart, ((*v_Base) as u32), *v_Scale) :- r_jump_table_element_access(v_EA, v_Size, v_TableStart, _), r_value_reg(v_EA_add, v_RegJump, v_EA, v_Reg, v_Scale, v_Base, _), r_reg_def_use_def_used(v_EA_add, v_RegJump, v_EA_jump, _), r_reg_call(v_EA_jump, _), r_code_in_block(v_EA_jump, _), where v_Reg != consts.s_NONE;
        L0740_jump_table_start: r_jump_table_start(*v_EA_jump, *v_Size, *v_TableStart, ((*v_Base) as u32), *v_Scale) :- r_jump_table_element_access(v_EA, v_Size, v_TableStart, _), r_value_reg(v_EA_add, v_RegJump, v_EA, v_Reg, v_Scale, v_Base, _), r_reg_def_use_def_used(v_EA_add, v_RegJump, v_EA_jump, _), r_reg_call(v_EA_jump, _), r_code_in_block(v_EA_jump, _), where v_Reg != consts.s_NONE;
        L0748_jump_table_start: r_jump_table_start(*v_EA_jump, *v_Size, *v_TableStart, ((*v_Base) as u32), *v_Scale) :- r_jump_table_element_access(v_EA, v_Size, v_TableStart, _), r_value_reg(v_EA_add, v_RegJump, v_EA, v_Reg, v_Scale, v_Base, _), r_reg_def_use_def_used(v_EA_add, v_RegJump, v_EA_jump, _), r_reg_jump(v_EA_jump, _), r_code_in_block(v_EA_jump, _), where v_Reg != consts.s_NONE;
        L0756_jump_table_start: r_jump_table_start(*v_EA_jump, *v_Size, ((*v_TableReference) as u32), ((*v_TableReference) as u32), (1i32)) :- r_reg_jump(v_EA_jump, _), r_code_in_block(v_EA_jump, _), r_reg_def_use_def_used(v_EA_base, v_Reg, v_EA_jump, _), r_instruction(v_EA_base, _, _, consts.s_ADD, _, _, _, _, _, _), r_jump_table_element_access(v_EA_base, v_Size, v__tmp_73, _), r_const_value_reg_used(v_EA_base, _, _, v_Reg, v_TableReference), if words.dec_u((*v__tmp_73)) == (words.dec_n((*v_TableReference)) as u64);
        L0766_jump_table_start: r_jump_table_start(*v_EA_jump, *v_Size, ((*v_TableReference) as u32), ((*v_TableReference) as u32), (-1i32)) :- r_reg_jump(v_EA_jump, _), r_code_in_block(v_EA_jump, _), r_reg_def_use_def_used(v_EA_base, v_Reg, v_EA_jump, _), r_instruction(v_EA_base, _, _, consts.s_SUB, _, _, _, _, _, _), r_jump_table_element_access(v_EA_base, v_Size, v__tmp_74, _), r_const_value_reg_used(v_EA_base, _, _, v_Reg, v_TableReference), if words.dec_u((*v__tmp_74)) == (words.dec_n((*v_TableReference)) as u64);
        L0776_jump_table_start: r_jump_table_start(*v_EA_jump, *v_Size, *v_TableStart, ((*v_TableReference) as u32), (1i32)) :- r_reg_jump(v_EA_jump, _), r_code_in_block(v_EA_jump, _), r_reg_def_use_def_used(v_EA_base, v_Reg, v_EA_jump, _), r_instruction(v_EA_base, _, _, consts.s_ADD, _, _, _, _, _, _), r_jump_table_element_access(v_EA_base, v_Size, v_TableStart, _), r_const_value_reg_used(v_EA_base, _, _, v_Reg, v_TableReference), let v__tmp_153: u32 = ((*v_TableReference) as u32), r_code_in_block(v__tmp_153, _);
        L0787_jump_table_start: r_jump_table_start(*v_EA_jump, *v_Size, *v_TableStart, ((*v_TableReference) as u32), (-1i32)) :- r_reg_jump(v_EA_jump, _), r_code_in_block(v_EA_jump, _), r_reg_def_use_def_used(v_EA_base, v_Reg, v_EA_jump, _), r_instruction(v_EA_base, _, _, consts.s_SUB, _, _, _, _, _, _), r_jump_table_element_access(v_EA_base, v_Size, v_TableStart, _), r_const_value_reg_used(v_EA_base, _, _, v_Reg, v_TableReference), let v__tmp_154: u32 = ((*v_TableReference) as u32), r_code_in_block(v__tmp_154, _);
        L0798_jump_table_target: r_jump_table_target(*v_EA, *v_Dest) :- r_jump_table_start(v_EA, v_Size, v_TableStart, _, _), r_relative_jump_table_entry_candidate(_, v_TableStart, v_Size, _, v_Dest, _, _);
        L0802_last_value_reg_limit: r_last_value_reg_limit(*v_From, *v_To, *v_Reg, *v_Value, *v_LimitType, (0u32)) :- r_value_reg_limit(v_From, v_To, v_Reg, v_Value, v_LimitType);
        L0805_last_value_reg_limit: r_last_value_reg_limit(*v_BlockEnd, *v_BlockNext, *v_PropagatedReg, *v_PropagatedVal, *v_PropagatedType, words.intern_u(words.dec_u((*v_Steps)).wrapping_add((1u64)))) :- r_step_limit_small(v_StepLimit), r_last_value_reg_limit(_, v_EA, v_PropagatedReg, v_PropagatedVal, v_PropagatedType, v_Steps), r_code_in_block(v_EA, v_Block), r_block_next(v_Block, v_BlockEnd, v_BlockNext), if words.dec_u((*v_Steps)) <= words.dec_u((*v_StepLimit)), !r_reg_def_use_defined_in_block(v_Block, v_PropagatedReg), !r_conditional_jump(v_BlockEnd);
        L0814_last_value_reg_limit: r_last_value_reg_limit(*v_BlockEnd, *v_BlockNext, *v_PropagatedReg, *v_PropagatedVal, *v_PropagatedType, words.intern_u(words.dec_u((*v_Steps)).wrapping_add((1u64)))) :- r_step_limit_small(v_StepLimit), r_last_value_reg_limit(_, v_EA, v_PropagatedReg, v_PropagatedVal, v_PropagatedType, v_Steps), r_code_in_block(v_EA, v_Block), r_block_next(v_Block, v_BlockEnd, v_BlockNext), r_no_value_reg_limit(v_BlockEnd), if words.dec_u((*v_Steps)) <= words.dec_u((*v_StepLimit)), !r_reg_def_use_defined_in_block(v_Block, v_PropagatedReg);
        L0823_last_value_reg_limit: r_last_value_reg_limit(*v_BlockEnd, *v_BlockNext, *v_PropagatedReg, *v_PropagatedVal, *v_PropagatedType, words.intern_u(words.dec_u((*v_Steps)).wrapping_add((1u64)))) :- r_step_limit_small(v_StepLimit), r_last_value_reg_limit(_, v_EA, v_PropagatedReg, v_PropagatedVal, v_PropagatedType, v_Steps), r_code_in_block(v_EA, v_Block), r_block_next(v_Block, v_BlockEnd, v_BlockNext), r_cmp_defines(v_BlockEnd, v_BlockNext, v_Reg), if words.dec_u((*v_Steps)) <= words.dec_u((*v_StepLimit)), !r_reg_def_use_defined_in_block(v_Block, v_PropagatedReg), where v_Reg != v_PropagatedReg;
        L0833_last_value_reg_limit: r_last_value_reg_limit(*v_BlockEnd, *v_BlockNext, *v_PropagatedReg, *v_PropagatedVal, *v_PropagatedType, words.intern_u(words.dec_u((*v_Steps)).wrapping_add((1u64)))) :- r_step_limit_small(v_StepLimit), r_last_value_reg_limit(_, v_EA, v_PropagatedReg, v_PropagatedVal, v_PropagatedType, v_Steps), r_code_in_block(v_EA, v_Block), r_block_next(v_Block, v_BlockEnd, v_BlockNext), r_cmp_defines(v_BlockEnd, v_BlockNext, v_Reg), if words.dec_u((*v_Steps)) <= words.dec_u((*v_StepLimit)), !r_reg_def_use_defined_in_block(v_Block, v_PropagatedReg), where v_Reg != v_PropagatedReg;
        L0843_last_value_reg_limit: r_last_value_reg_limit(*v_BlockEnd, *v_BlockNext, *v_PropagatedReg, *v_PropagatedVal, *v_PropagatedType, words.intern_u(words.dec_u((*v_Steps)).wrapping_add((1u64)))) :- r_step_limit_small(v_StepLimit), r_last_value_reg_limit(_, v_EA, v_PropagatedReg, v_PropagatedVal, v_PropagatedType, v_Steps), r_code_in_block(v_EA, v_Block), r_block_next(v_Block, v_BlockEnd, v_BlockNext), r_cmp_defines(v_BlockEnd, v_DefinedNext, v_PropagatedReg), if words.dec_u((*v_Steps)) <= words.dec_u((*v_StepLimit)), !r_reg_def_use_defined_in_block(v_Block, v_PropagatedReg), where v_BlockNext != v_DefinedNext;
        L0853_last_value_reg_limit: r_last_value_reg_limit(*v_BlockEnd, *v_BlockNext, *v_PropagatedReg, *v_PropagatedVal, *v_PropagatedType, words.intern_u(words.dec_u((*v_Steps)).wrapping_add((1u64)))) :- r_step_limit_small(v_StepLimit), r_last_value_reg_limit(_, v_EA, v_PropagatedReg, v_PropagatedVal, v_PropagatedType, v_Steps), r_code_in_block(v_EA, v_Block), r_block_next(v_Block, v_BlockEnd, v_BlockNext), r_value_reg_limit(v_BlockEnd, v_BlockNext, v_Reg, _, _), if words.dec_u((*v_Steps)) <= words.dec_u((*v_StepLimit)), !r_reg_def_use_defined_in_block(v_Block, v_PropagatedReg), where v_Reg != v_PropagatedReg;
        L0863_last_value_reg_limit: r_last_value_reg_limit(*v_BlockEnd, *v_BlockNext, *v_PropagatedReg, *v_PropagatedVal, consts.s_MAX, words.intern_u(words.dec_u((*v_Steps)).wrapping_add((1u64)))) :- r_step_limit_small(v_StepLimit), r_last_value_reg_limit(_, v_EA, v_PropagatedReg, v_PropagatedVal, consts.s_MAX, v_Steps), r_code_in_block(v_EA, v_Block), r_block_next(v_Block, v_BlockEnd, v_BlockNext), r_value_reg_limit(v_BlockEnd, v_BlockNext, v_PropagatedReg, v_Val, consts.s_MAX), if words.dec_u((*v_Steps)) <= words.dec_u((*v_StepLimit)), !r_reg_def_use_defined_in_block(v_Block, v_PropagatedReg), if words.dec_n((*v_PropagatedVal)) < words.dec_n((*v_Val));
        L0875_last_value_reg_limit: r_last_value_reg_limit(*v_BlockEnd, *v_BlockNext, *v_PropagatedReg, *v_PropagatedVal, consts.s_MIN, words.intern_u(words.dec_u((*v_Steps)).wrapping_add((1u64)))) :- r_step_limit_small(v_StepLimit), r_last_value_reg_limit(_, v_EA, v_PropagatedReg, v_PropagatedVal, consts.s_MIN, v_Steps), r_code_in_block(v_EA, v_Block), r_block_next(v_Block, v_BlockEnd, v_BlockNext), r_value_reg_limit(v_BlockEnd, v_BlockNext, v_PropagatedReg, v_Val, consts.s_MIN), if words.dec_u((*v_Steps)) <= words.dec_u((*v_StepLimit)), !r_reg_def_use_defined_in_block(v_Block, v_PropagatedReg), if words.dec_n((*v_PropagatedVal)) > words.dec_n((*v_Val));
        L0887_last_value_reg_limit: r_last_value_reg_limit(*v_BlockEnd, *v_EA_next, *v_DstReg, words.intern_n(words.dec_n((*v_PropagatedVal)).wrapping_add(words.dec_n((*v_Offset)))), *v_PropagatedType, words.intern_u(words.dec_u((*v_Steps)).wrapping_add((1u64)))) :- r_step_limit_small(v_StepLimit), r_last_value_reg_limit(_, v_EA, v_SrcReg, v_PropagatedVal, v_PropagatedType, v_Steps), r_code_in_block(v_EA, v_Block), r_block_last_instruction(v_Block, v_BlockEnd), r_limit_reg_op(v_BlockEnd, v_DstReg, v_SrcReg, v_Offset), r_code_in_block(v_BlockEnd, v_Block), r_block_next(v_Block, v_BlockEnd, v_EA_next), if words.dec_u((*v_Steps)) <= words.dec_u((*v_StepLimit)), where v_EA <= v_BlockEnd, where v_BlockEnd <= v_BlockEnd, !r_reg_def_use_block_last_def(v_BlockEnd, _, v_SrcReg);
        L0900_last_value_reg_limit: r_last_value_reg_limit(*v_BlockEnd, *v_EA_next, *v_DstReg, words.intern_n(words.dec_n((*v_PropagatedVal)).wrapping_add(words.dec_n((*v_Offset)))), *v_PropagatedType, words.intern_u(words.dec_u((*v_Steps)).wrapping_add((1u64)))) :- r_step_limit_small(v_StepLimit), r_last_value_reg_limit(v_From, v_EA, v_SrcReg, v_PropagatedVal, v_PropagatedType, v_Steps), r_code_in_block(v_EA, v_Block), r_block_last_instruction(v_Block, v_BlockEnd), r_limit_reg_op(v_BlockEnd, v_DstReg, v_SrcReg, v_Offset), r_code_in_block(v_BlockEnd, v_Block), r_block_next(v_Block, v_BlockEnd, v_EA_next), r_reg_def_use_block_last_def(v_BlockEnd, v_From, v_SrcReg), if words.dec_u((*v_Steps)) <= words.dec_u((*v_StepLimit)), where v_EA <= v_BlockEnd, where v_BlockEnd <= v_BlockEnd;
        L0913_last_value_reg_limit: r_last_value_reg_limit(*v_EA_mov, *v_EA_next, *v_DstReg, words.intern_n(words.dec_n((*v_PropagatedVal)).wrapping_add(words.dec_n((*v_Offset)))), *v_PropagatedType, words.intern_u(words.dec_u((*v_Steps)).wrapping_add((1u64)))) :- r_step_limit_small(v_StepLimit), r_last_value_reg_limit(v_From, v_EA, v_SrcReg, v_PropagatedVal, v_PropagatedType, v_Steps), r_code_in_block(v_EA, v_Block), r_block_last_instruction(v_Block, v_BlockEnd), r_limit_reg_op(v_EA_mov, v_DstReg, v_SrcReg, v_Offset), r_code_in_block(v_EA_mov, v_Block), r_code_in_block(v_EA_mov, v_inlined_Block_193), r_may_fallthrough(v_EA_mov, v_EA_next), r_code_in_block(v_EA_next, v_inlined_Block_193), r_reg_def_use_block_last_def(v_EA_mov, v_From, v_SrcReg), if words.dec_u((*v_Steps)) <= words.dec_u((*v_StepLimit)), where v_EA <= v_EA_mov, where v_EA_mov <= v_BlockEnd, where v_EA_mov != v_BlockEnd;
        L0929_last_value_reg_limit: r_last_value_reg_limit(*v_EA_mov, *v_EA_next, *v_DstReg, words.intern_n(words.dec_n((*v_PropagatedVal)).wrapping_add(words.dec_n((*v_Offset)))), *v_PropagatedType, words.intern_u(words.dec_u((*v_Steps)).wrapping_add((1u64)))) :- r_step_limit_small(v_StepLimit), r_last_value_reg_limit(_, v_EA, v_SrcReg, v_PropagatedVal, v_PropagatedType, v_Steps), r_code_in_block(v_EA, v_Block), r_block_last_instruction(v_Block, v_BlockEnd), r_limit_reg_op(v_EA_mov, v_DstReg, v_SrcReg, v_Offset), r_code_in_block(v_EA_mov, v_Block), r_code_in_block(v_EA_mov, v_inlined_Block_194), r_may_fallthrough(v_EA_mov, v_EA_next), r_code_in_block(v_EA_next, v_inlined_Block_194), if words.dec_u((*v_Steps)) <= words.dec_u((*v_StepLimit)), where v_EA <= v_EA_mov, where v_EA_mov <= v_BlockEnd, where v_EA_mov != v_BlockEnd, !r_reg_def_use_block_last_def(v_EA_mov, _, v_SrcReg);
        L0945_no_value_reg_limit: r_no_value_reg_limit(*v_EA_jmp) :- r_compare_and_jump_immediate(_, v_EA_jmp, consts.s_O, _, _);
        L0948_no_value_reg_limit: r_no_value_reg_limit(*v_EA_jmp) :- r_compare_and_jump_immediate(_, v_EA_jmp, consts.s_NO, _, _);
        L0951_no_value_reg_limit: r_no_value_reg_limit(*v_EA_jmp) :- r_compare_and_jump_immediate(_, v_EA_jmp, consts.s_P, _, _);
        L0954_no_value_reg_limit: r_no_value_reg_limit(*v_EA_jmp) :- r_compare_and_jump_immediate(_, v_EA_jmp, consts.s_PE, _, _);
        L0957_no_value_reg_limit: r_no_value_reg_limit(*v_EA_jmp) :- r_compare_and_jump_immediate(_, v_EA_jmp, consts.s_S, _, _);
        L0960_no_value_reg_limit: r_no_value_reg_limit(*v_EA_jmp) :- r_compare_and_jump_immediate(_, v_EA_jmp, consts.s_NS, _, _);
        L0964_no_value_reg_limit: r_no_value_reg_limit(*v_EA_jmp) :- r_compare_and_jump_register(v_EA_cmp, v_EA_jmp, _, v_Reg1, v_Reg2), !r_reg_def_use_block_last_def(v_EA_cmp, _, v_Reg1), !r_reg_def_use_block_last_def(v_EA_cmp, _, v_Reg2);
        L0969_no_value_reg_limit: r_no_value_reg_limit(*v_EA_jmp) :- r_compare_and_jump_register(v_EA_cmp, v_EA_jmp, _, v_Reg1, v_Reg2), r_reg_def_use_block_last_def(v_EA_cmp, v_EA, v_Reg1), !r_reg_def_use_block_last_def(v_EA_cmp, _, v_Reg2), !r_arch_move_reg_imm(v_EA, v_Reg1, _, _);
        L0975_no_value_reg_limit: r_no_value_reg_limit(*v_EA_jmp) :- r_compare_and_jump_register(v_EA_cmp, v_EA_jmp, _, v_Reg1, v_Reg2), r_reg_def_use_block_last_def(v_EA_cmp, v_EA, v_Reg2), !r_reg_def_use_block_last_def(v_EA_cmp, _, v_Reg1), !r_arch_move_reg_imm(v_EA, v_Reg2, _, _);
        L0981_no_value_reg_limit: r_no_value_reg_limit(*v_EA_jmp) :- r_compare_and_jump_register(v_EA_cmp, v_EA_jmp, _, v_Reg1, v_Reg2), r_reg_def_use_block_last_def(v_EA_cmp, v_EA, v_Reg1), r_reg_def_use_block_last_def(v_EA_cmp, _, v_Reg2), !r_arch_move_reg_imm(v_EA, v_Reg1, _, _), !r_arch_move_reg_imm(v_EA, v_Reg2, _, _);
        L0988_no_value_reg_limit: r_no_value_reg_limit(*v_EA_jmp) :- r_flags_and_jump_pair(v_EA_cmp, v_EA_jmp, _), r_instruction(v_EA_cmp, _, _, v_Operation, _, _, _, _, _, _), !r_arch_cmp_operation(v_Operation);
        L0993_reg_def_use_def_used: r_reg_def_use_def_used(*v_EA_def, *v_Var, *v_EA_used, *v_Index) :- r_reg_def_use_used(v_EA_used, v_Var, v_Index), r_reg_def_use_block_last_def(v_EA_used, v_EA_def, v_Var);
        L0997_reg_def_use_def_used: r_reg_def_use_def_used(*v_EA_def, *v_VarIdentity, *v_EA_used, *v_Index) :- r_reg_def_use_live_var_at_block_end(v_Block, v_BlockUsed, v_Var), r_reg_def_use_live_var_def(v_Block, v_VarIdentity, v_Var, v_EA_def), r_reg_def_use_live_var_used(v_BlockUsed, v_Var, v_Var, v_EA_used, v_Index, _);
        L1003_reg_def_use_def_used: r_reg_def_use_def_used(*v_EA_def, *v_Var, *v_Next_EA_used, *v_NextIndex) :- r_reg_def_use_live_var_at_prior_used(v_EA_used, v_NextUsedBlock, v_Var), r_reg_def_use_def_used(v_EA_def, v_Var, v_EA_used, _), r_reg_def_use_live_var_used(v_NextUsedBlock, v_Var, v_Var, v_Next_EA_used, v_NextIndex, _);
        L1008_reg_def_use_def_used: r_reg_def_use_def_used(*v_EA_def, *v_Reg, *v_EA_used, *v_Index) :- r_reg_def_use_return_val_used(_, v_Callee, v_Reg, v_EA_used, v_Index), r_reg_def_use_return_block_end(v_Callee, _, _, v_BlockEnd), r_reg_def_use_block_last_def(v_BlockEnd, v_EA_def, v_Reg);
        L1013_reg_def_use_live_var_at_block_end: r_reg_def_use_live_var_at_block_end(*v_PrevBlock, *v_Block, *v_Var) :- r_block_next(v_PrevBlock, v_PrevBlockEnd, v_Block), r_reg_def_use_live_var_used(v_Block, v_Var, _, _, _, _), !r_reg_def_use_flow_def(v_PrevBlockEnd, v_Var, v_Block, _);
        L1018_reg_def_use_live_var_at_block_end: r_reg_def_use_live_var_at_block_end(*v_PrevBlock, *v_BlockUsed, *v_Var) :- r_reg_def_use_live_var_at_block_end(v_Block, v_BlockUsed, v_Var), r_block_next(v_PrevBlock, _, v_Block), !r_reg_def_use_ref_in_block(v_Block, v_Var);
        L1018_reg_def_use_live_var_at_block_end_shortcut: r_reg_def_use_live_var_at_block_end(*v_PrevBlock, *v_BlockUsed, *v_Var) :- r_reg_def_use_live_var_at_block_end(v_Block, v_BlockUsed, v_Var), r_live_shortcut(v_PrevBlock, v_Block);
        L1024_reg_def_use_live_var_at_prior_used: r_reg_def_use_live_var_at_prior_used(*v_EA_used, *v_BlockUsed, *v_Var) :- r_reg_def_use_live_var_at_block_end(v_Block, v_BlockUsed, v_Var), r_reg_def_use_used_in_block(v_Block, v_EA_used, v_Var, _), !r_reg_def_use_defined_in_block(v_Block, v_Var);
        L1029_reg_def_use_live_var_used: r_reg_def_use_live_var_used(*v_RetBlock, *v_Reg, *v_Reg, *v_EA_used, *v_Index, (1u32)) :- r_reg_def_use_return_block_end(v_Callee, _, v_RetBlock, v_RetBlockEnd), r_reg_def_use_return_val_used(_, v_Callee, v_Reg, v_EA_used, v_Index), !r_reg_def_use_block_last_def(v_RetBlockEnd, _, v_Reg);
        L1034_reg_def_use_return_val_used: r_reg_def_use_return_val_used(*v_EA_call, *v_Callee, *v_Reg, *v_EA_used, *v_Index_used) :- r_arch_return_reg(v_Reg), r_reg_def_use_def_used(v_EA_call, v_Reg, v_EA_used, v_Index_used), r_direct_call(v_EA_call, v_Callee);
        L1039_reg_has_base_image: r_reg_has_base_image(*v_EA, *v_Reg) :- r_reg_has_base_image(v_EA2, v_Reg2), r_reg_def_use_def_used(v_EA2, v_Reg2, v_EA, _), r_arch_move_reg_reg(v_EA, v_Reg, v_Reg2);
        L1044_reg_has_base_image: r_reg_has_base_image(*v_EA, *v_Reg) :- r_reg_has_base_image(v_EA2, v_Reg2), r_reg_def_use_def_used(v_EA2, v_Reg2, v_EA, _), r_arch_reg_reg_arithmetic_operation(v_EA, v_Reg, v_Reg2, _, v_Mult, (0i32)), where v_Mult > 1i32;
        L1050_reg_has_got: r_reg_has_got(*v_EA, *v_Reg) :- r_value_reg(v_EA, v_Reg, _, consts.s_NONE, _, v_Offset, _), r_got_section(v_Name), let v__tmp_88: u32 = ((*v_Offset) as u32), r_loaded_section(v__tmp_88, _, v_Name);
        L1056_reg_reg_arithmetic_operation_defs: r_reg_reg_arithmetic_operation_defs(*v_EA, *v_Reg_def, *v_EA_def1, *v_Reg1, *v_EA_def2, *v_Reg2, *v_Mult, *v_Offset) :- r_def_used_for_address(v_EA, v_Reg_def, _), r_arch_reg_reg_arithmetic_operation(v_EA, v_Reg_def, v_Reg1, v_Reg2, v_Mult, v_Offset), r_reg_def_use_def_used(v_EA_def1, v_Reg1, v_EA, _), r_reg_def_use_def_used(v_EA_def2, v_Reg2, v_EA, _), where v_Reg1 != v_Reg2, where v_EA != v_EA_def1, where v_EA != v_EA_def2;
        L1066_relative_jump_table_entry_candidate: r_relative_jump_table_entry_candidate(*v_TableStart, *v_TableStart, *v_Size, *v_Reference, *v__tmp_318, *v_Scale, (0i32)) :- r_jump_table_start(_, v_Size, v_TableStart, v_Reference, v_Scale), r_mem(v_TableStart, v_Size, v_fu1, _), r_jump_table_signed(v_TableStart, (0u32)), r_loaded_section(v_SectionStart, v_SectionEnd, _), let v__tmp_318: u32 = words.lookup_u(words.dec_u((*v_Reference)).wrapping_add(words.dec_u((*v_fu1)))), r_code_in_block(v__tmp_318, _), where v_TableStart >= v_SectionStart, where v_TableStart < v_SectionEnd;
        L1077_relative_jump_table_entry_candidate: r_relative_jump_table_entry_candidate(*v_TableStart, *v_TableStart, *v_Size, *v_Reference, *v_Dest, *v_Scale, (0i32)) :- r_jump_table_start(_, v_Size, v_TableStart, v_Reference, v_Scale), r_mem(v_TableStart, v_Size, v_fu1, _), r_jump_table_signed(v_TableStart, (0u32)), r_after_end(v_Dest, v_inlined_End_1119), r_code_in_block(v_Dest, _), r_loaded_section(v_SectionStart, v_SectionEnd, _), let v_inlined_Dest_1119: u32 = words.lookup_u(words.dec_u((*v_Reference)).wrapping_add(words.dec_u((*v_fu1)))), r_is_padding(v_inlined_Dest_1119), r_after_end(v_inlined_Dest_1119, v_inlined_End_1119), !r_is_padding(v_Dest), where v_TableStart >= v_SectionStart, where v_TableStart < v_SectionEnd;
        L1092_relative_jump_table_entry_candidate: r_relative_jump_table_entry_candidate(*v_TableStart, *v_TableStart, *v_Size, *v_Reference, *v__tmp_319, *v_Scale, (0i32)) :- r_jump_table_start(_, v_Size, v_TableStart, v_Reference, v_Scale), r_mem(v_TableStart, v_Size, _, v_fs1), r_jump_table_signed(v_TableStart, (1u32)), r_loaded_section(v_SectionStart, v_SectionEnd, _), let v__tmp_319: u32 = words.lookup_u(((words.dec_u((*v_Reference)) as i64).wrapping_add(words.dec_n((*v_Scale)).wrapping_mul(words.dec_n((*v_fs1)))) as u64)), r_code_in_block(v__tmp_319, _), where v_TableStart >= v_SectionStart, where v_TableStart < v_SectionEnd;
        L1103_relative_jump_table_entry_candidate: r_relative_jump_table_entry_candidate(*v_TableStart, *v_TableStart, *v_Size, *v_Reference, *v_Dest, *v_Scale, (0i32)) :- r_jump_table_start(_, v_Size, v_TableStart, v_Reference, v_Scale), r_mem(v_TableStart, v_Size, _, v_fs1), r_jump_table_signed(v_TableStart, (1u32)), r_after_end(v_Dest, v_inlined_End_1121), r_code_in_block(v_Dest, _), r_loaded_section(v_SectionStart, v_SectionEnd, _), let v_inlined_Dest_1121: u32 = words.lookup_u(((words.dec_u((*v_Reference)) as i64).wrapping_add(words.dec_n((*v_Scale)).wrapping_mul(words.dec_n((*v_fs1)))) as u64)), r_is_padding(v_inlined_Dest_1121), r_after_end(v_inlined_Dest_1121, v_inlined_End_1121), !r_is_padding(v_Dest), where v_TableStart >= v_SectionStart, where v_TableStart < v_SectionEnd;
        L1118_relative_jump_table_entry_candidate: r_relative_jump_table_entry_candidate(*v_t2, *v_TableStart, *v_Size, *v_Reference, *v__tmp_320, *v_Scale, *v_Offset) :- r_relative_jump_table_entry_candidate(v_LastEA, v_TableStart, v_Size, v_Reference, _, v_Scale, v_Offset), r_jump_table_max(v_TableStart, v_TableEnd), r_segment_cover(v_BegData, v_LastStart, v_EndData), r_jump_table_signed(v_TableStart, (0u32)), let v_t2: u32 = words.lookup_u(words.dec_u((*v_LastEA)).wrapping_add(words.dec_u((*v_Size)))), r_mem(v_t2, v_Size, v_fu1, _), let v__tmp_320: u32 = words.lookup_u(words.dec_u((*v_Reference)).wrapping_add(words.dec_u((*v_fu1)))), r_code_in_block(v__tmp_320, _), !r_symbol(v_t2, _, _, _, _, _, _, _, _), if words.dec_u((*v_TableEnd)) >= words.dec_u((*v_LastEA)).wrapping_add(words.dec_u((*v_Size))), where v_BegData <= v_TableStart, where v_TableStart <= v_LastStart, if words.dec_u((*v_LastEA)).wrapping_add(words.dec_u((*v_Size))).wrapping_add(words.dec_u((*v_Size))) <= words.dec_u((*v_EndData));
        L1132_relative_jump_table_entry_candidate: r_relative_jump_table_entry_candidate(*v_t2, *v_TableStart, *v_Size, *v_Reference, *v_Dest, *v_Scale, *v_Offset) :- r_relative_jump_table_entry_candidate(v_LastEA, v_TableStart, v_Size, v_Reference, _, v_Scale, v_Offset), r_jump_table_max(v_TableStart, v_TableEnd), r_segment_cover(v_BegData, v_LastStart, v_EndData), r_jump_table_signed(v_TableStart, (0u32)), r_after_end(v_Dest, v_inlined_End_1123), r_code_in_block(v_Dest, _), let v_t2: u32 = words.lookup_u(words.dec_u((*v_LastEA)).wrapping_add(words.dec_u((*v_Size)))), r_mem(v_t2, v_Size, v_fu1, _), let v_inlined_Dest_1123: u32 = words.lookup_u(words.dec_u((*v_Reference)).wrapping_add(words.dec_u((*v_fu1)))), r_is_padding(v_inlined_Dest_1123), r_after_end(v_inlined_Dest_1123, v_inlined_End_1123), !r_symbol(v_t2, _, _, _, _, _, _, _, _), if words.dec_u((*v_TableEnd)) >= words.dec_u((*v_LastEA)).wrapping_add(words.dec_u((*v_Size))), where v_BegData <= v_TableStart, where v_TableStart <= v_LastStart, if words.dec_u((*v_LastEA)).wrapping_add(words.dec_u((*v_Size))).wrapping_add(words.dec_u((*v_Size))) <= words.dec_u((*v_EndData)), !r_is_padding(v_Dest);
        L1150_relative_jump_table_entry_candidate: r_relative_jump_table_entry_candidate(*v_t2, *v_TableStart, *v_Size, *v_Reference, *v__tmp_321, *v_Scale, *v_Offset) :- r_relative_jump_table_entry_candidate(v_LastEA, v_TableStart, v_Size, v_Reference, _, v_Scale, v_Offset), r_jump_table_max(v_TableStart, v_TableEnd), r_segment_cover(v_BegData, v_LastStart, v_EndData), r_jump_table_signed(v_TableStart, (1u32)), let v_t2: u32 = words.lookup_u(words.dec_u((*v_LastEA)).wrapping_add(words.dec_u((*v_Size)))), r_mem(v_t2, v_Size, _, v_fs1), let v__tmp_321: u32 = words.lookup_u(((words.dec_u((*v_Reference)) as i64).wrapping_add(words.dec_n((*v_Scale)).wrapping_mul(words.dec_n((*v_fs1)))) as u64)), r_code_in_block(v__tmp_321, _), !r_symbol(v_t2, _, _, _, _, _, _, _, _), if words.dec_u((*v_TableEnd)) >= words.dec_u((*v_LastEA)).wrapping_add(words.dec_u((*v_Size))), where v_BegData <= v_TableStart, where v_TableStart <= v_LastStart, if words.dec_u((*v_LastEA)).wrapping_add(words.dec_u((*v_Size))).wrapping_add(words.dec_u((*v_Size))) <= words.dec_u((*v_EndData));
        L1165_relative_jump_table_entry_candidate: r_relative_jump_table_entry_candidate(*v_t2, *v_TableStart, *v_Size, *v_Reference, *v_Dest, *v_Scale, *v_Offset) :- r_relative_jump_table_entry_candidate(v_LastEA, v_TableStart, v_Size, v_Reference, _, v_Scale, v_Offset), r_jump_table_max(v_TableStart, v_TableEnd), r_segment_cover(v_BegData, v_LastStart, v_EndData), r_jump_table_signed(v_TableStart, (1u32)), r_after_end(v_Dest, v_inlined_End_1125), r_code_in_block(v_Dest, _), let v_t2: u32 = words.lookup_u(words.dec_u((*v_LastEA)).wrapping_add(words.dec_u((*v_Size)))), r_mem(v_t2, v_Size, _, v_fs1), let v_inlined_Dest_1125: u32 = words.lookup_u(((words.dec_u((*v_Reference)) as i64).wrapping_add(words.dec_n((*v_Scale)).wrapping_mul(words.dec_n((*v_fs1)))) as u64)), r_is_padding(v_inlined_Dest_1125), r_after_end(v_inlined_Dest_1125, v_inlined_End_1125), !r_symbol(v_t2, _, _, _, _, _, _, _, _), if words.dec_u((*v_TableEnd)) >= words.dec_u((*v_LastEA)).wrapping_add(words.dec_u((*v_Size))), where v_BegData <= v_TableStart, where v_TableStart <= v_LastStart, if words.dec_u((*v_LastEA)).wrapping_add(words.dec_u((*v_Size))).wrapping_add(words.dec_u((*v_Size))) <= words.dec_u((*v_EndData)), !r_is_padding(v_Dest);
        L1183_stack_def_use_def_used: r_stack_def_use_def_used(*v_EA_def, *v_VarDef__BaseReg, *v_VarDef__StackPos, *v_EA_used, *v_VarUsed__BaseReg, *v_VarUsed__StackPos, *v_Index) :- r_stack_def_use_live_var_at_block_end(v_Block, v_BlockUsed, v_Var__BaseReg, v_Var__StackPos), r_stack_def_use_live_var_def(v_Block, v_VarDef__BaseReg, v_VarDef__StackPos, v_Var__BaseReg, v_Var__StackPos, v_EA_def), r_stack_def_use_live_var_used(v_BlockUsed, v_Var__BaseReg, v_Var__StackPos, v_VarUsed__BaseReg, v_VarUsed__StackPos, v_EA_used, v_Index, _);
        L1189_stack_def_use_def_used: r_stack_def_use_def_used(*v_EA_def, *v_DefVar__BaseReg, *v_DefVar__StackPos, *v_EA_used, *v_UsedVar__BaseReg, *v_UsedVar__StackPos, *v_Index) :- r_stack_def_use_live_var_used_in_block(_, v_EA, v_DefVar__BaseReg, v_DefVar__StackPos, v_UsedVar__BaseReg, v_UsedVar__StackPos, v_EA_used, v_Index, _), r_may_fallthrough(v_EA_def, v_EA), r_code_in_block(v_EA_def, v_Block), r_code_in_block(v_EA, v_Block), r_stack_def_use_def(v_EA_def, v_DefVar__BaseReg, v_DefVar__StackPos);
        L1196_stack_def_use_def_used: r_stack_def_use_def_used(*v_EA_def, *v_VarDef__BaseReg, *v_VarDef__StackPos, *v_Next_EA_used, *v_VarUsed__BaseReg, *v_VarUsed__StackPos, *v_NextIndex) :- r_stack_def_use_live_var_at_prior_used(v_EA_used, v_NextUsedBlock, v_Var__BaseReg, v_Var__StackPos), r_stack_def_use_def_used(v_EA_def, v_VarDef__BaseReg, v_VarDef__StackPos, v_EA_used, v_Var__BaseReg, v_Var__StackPos, _), r_stack_def_use_live_var_used(v_NextUsedBlock, v_Var__BaseReg, v_Var__StackPos, v_VarUsed__BaseReg, v_VarUsed__StackPos, v_Next_EA_used, v_NextIndex, _);
        L1201_stack_def_use_live_var_at_block_end: r_stack_def_use_live_var_at_block_end(*v_PrevBlock, *v_BlockUsed, *v_inlined_BaseReg_374, *v_inlined_StackPos_374) :- r_stack_def_use_live_var_at_block_end(v_Block, v_BlockUsed, v_inlined_BaseReg_374, v_inlined_StackPos_374), r_block_next(v_PrevBlock, _, v_Block), !r_stack_def_use_ref_in_block(v_Block, v_inlined_BaseReg_374, v_inlined_StackPos_374), !r_reg_def_use_defined_in_block(v_Block, v_inlined_BaseReg_374);
        L1201_stack_def_use_live_var_at_block_end_shortcut: r_stack_def_use_live_var_at_block_end(*v_PrevBlock, *v_BlockUsed, *v_BaseReg, *v_StackPos) :- r_stack_def_use_live_var_at_block_end(v_Block, v_BlockUsed, v_BaseReg, v_StackPos), r_live_shortcut(v_PrevBlock, v_Block);
        L1208_stack_def_use_live_var_at_block_end: r_stack_def_use_live_var_at_block_end(*v_PrevBlock, *v_Block, *v_Var__BaseReg, *v_Var__StackPos) :- r_block_next(v_PrevBlock, _, v_Block), r_stack_def_use_live_var_used(v_Block, v_Var__BaseReg, v_Var__StackPos, _, _, _, _, _);
        L1212_stack_def_use_live_var_at_prior_used: r_stack_def_use_live_var_at_prior_used(*v_EA_used, *v_BlockUsed, *v_inlined_BaseReg_375, *v_inlined_StackPos_375) :- r_stack_def_use_live_var_at_block_end(v_Block, v_BlockUsed, v_inlined_BaseReg_375, v_inlined_StackPos_375), r_stack_def_use_used_in_block(v_Block, v_EA_used, v_inlined_BaseReg_375, v_inlined_StackPos_375, _), !r_reg_def_use_defined_in_block(v_Block, v_inlined_BaseReg_375), !r_stack_def_use_defined_in_block(v_Block, v_inlined_BaseReg_375, v_inlined_StackPos_375);
        L1218_stack_def_use_live_var_used: r_stack_def_use_live_var_used(*v_Block, *v_LiveVar__BaseReg, *v_LiveVar__StackPos, *v_UsedVar__BaseReg, *v_UsedVar__StackPos, *v_EA_used, *v_Index, *v_Moves) :- r_stack_def_use_live_var_used_in_block(v_Block, v_Block, v_LiveVar__BaseReg, v_LiveVar__StackPos, v_UsedVar__BaseReg, v_UsedVar__StackPos, v_EA_used, v_Index, v_Moves);
        L1221_stack_def_use_live_var_used_in_block: r_stack_def_use_live_var_used_in_block(*v_Block, *v_NextEA, *v_BaseReg, *v_StackPos, *v_VarUsed__BaseReg, *v_VarUsed__StackPos, *v_EA_used, *v_Index, words.intern_u(words.dec_u((*v_Moves)).wrapping_add((1u64)))) :- r_adjusts_stack_in_block(v_Block, _, v_BaseReg, _), r_stack_def_use_live_var_at_block_end(v_Block, v_BlockUsed, v_BaseReg, v_StackPos), r_stack_def_use_live_var_used(v_BlockUsed, v_BaseReg, v_StackPos, v_VarUsed__BaseReg, v_VarUsed__StackPos, v_EA_used, v_Index, v_Moves), r_stack_def_use_moves_limit(v_MovesLimit), r_block_last_instruction(v_Block, v_LastEA), r_next(v_LastEA, v_NextEA), if words.dec_u((*v_Moves)) <= words.dec_u((*v_MovesLimit));
        L1230_stack_def_use_live_var_used_in_block: r_stack_def_use_live_var_used_in_block(*v_Block, *v_NextEA, *v_BaseReg, *v_StackPos, *v_VarUsed__BaseReg, *v_VarUsed__StackPos, *v_EA_used, *v_Index, words.intern_u(words.dec_u((*v_Moves)).wrapping_add((1u64)))) :- r_stack_base_reg_move(v_Block, _, _, v_BaseReg), r_stack_def_use_live_var_at_block_end(v_Block, v_BlockUsed, v_BaseReg, v_StackPos), r_stack_def_use_live_var_used(v_BlockUsed, v_BaseReg, v_StackPos, v_VarUsed__BaseReg, v_VarUsed__StackPos, v_EA_used, v_Index, v_Moves), r_stack_def_use_moves_limit(v_MovesLimit), r_block_last_instruction(v_Block, v_LastEA), r_next(v_LastEA, v_NextEA), if words.dec_u((*v_Moves)) <= words.dec_u((*v_MovesLimit));
        L1239_stack_def_use_live_var_used_in_block: r_stack_def_use_live_var_used_in_block(*v_Block, *v_EA, *v_BaseReg, *v_StackPos, *v_FinalBaseReg, *v_FinalStackPos, *v_EA_used, *v_Index, *v_Moves) :- r_stack_def_use_live_var_used_in_block(v_Block, v_Next, v_BaseReg, v_StackPos, v_FinalBaseReg, v_FinalStackPos, v_EA_used, v_Index, v_Moves), r_block_instruction_next(v_Block, v_EA, v_Next), !r_reg_def_use_def(v_EA, v_BaseReg), !r_stack_def_use_def(v_EA, v_BaseReg, v_StackPos);
        L1245_stack_def_use_live_var_used_in_block: r_stack_def_use_live_var_used_in_block(*v_Block, *v_EA, *v_BaseReg, words.intern_n(words.dec_n((*v_StackPos)).wrapping_add(words.dec_n((*v_Offset)))), *v_UsedVar__BaseReg, *v_UsedVar__StackPos, *v_EA_used, *v_Index, *v_Moves) :- r_stack_def_use_live_var_used_in_block(v_Block, v_Next, v_BaseReg, v_StackPos, v_UsedVar__BaseReg, v_UsedVar__StackPos, v_EA_used, v_Index, v_Moves), r_block_instruction_next(v_Block, v_EA, v_Next), r_adjusts_stack_in_block(_, v_EA, v_BaseReg, v_Offset), r_arch_stack_pointer(v_BaseReg), !r_stack_def_use_def(v_EA, v_BaseReg, v_StackPos), if words.dec_n((*v_StackPos)).wrapping_add(words.dec_n((*v_Offset))) >= (0i64);
        L1253_stack_def_use_live_var_used_in_block: r_stack_def_use_live_var_used_in_block(*v_Block, *v_EA, *v_BaseReg, words.intern_n(words.dec_n((*v_StackPos)).wrapping_add(words.dec_n((*v_Offset)))), *v_UsedVar__BaseReg, *v_UsedVar__StackPos, *v_EA_used, *v_Index, *v_Moves) :- r_stack_def_use_live_var_used_in_block(v_Block, v_Next, v_BaseReg, v_StackPos, v_UsedVar__BaseReg, v_UsedVar__StackPos, v_EA_used, v_Index, v_Moves), r_block_instruction_next(v_Block, v_EA, v_Next), r_adjusts_stack_in_block(_, v_EA, v_BaseReg, v_Offset), !r_arch_stack_pointer(v_BaseReg), !r_stack_def_use_def(v_EA, v_BaseReg, v_StackPos);
        L1260_stack_def_use_live_var_used_in_block: r_stack_def_use_live_var_used_in_block(*v_Block, *v_EA, *v_SrcBaseReg, *v_StackPos, *v_UsedVar__BaseReg, *v_UsedVar__StackPos, *v_EA_used, *v_Index, *v_Moves) :- r_stack_def_use_live_var_used_in_block(v_Block, v_Next, v_DstBaseReg, v_StackPos, v_UsedVar__BaseReg, v_UsedVar__StackPos, v_EA_used, v_Index, v_Moves), r_block_instruction_next(v_Block, v_EA, v_Next), r_stack_base_reg_move(_, v_EA, v_SrcBaseReg, v_DstBaseReg);
        L1265_tls_desc_call: r_tls_desc_call(*v_Load, *v_Call, words.intern_u(words.dec_u((*v_Start)).wrapping_add(words.dec_u((*v_Offset))))) :- r_tls_segment(v_Start, _, _), r_tls_descriptor(v_EA, v_Offset), r_pc_relative_operand(v_Load, _, v_EA), r_arch_call(v_Call, _), let v__tmp_137: i32 = ((*v_EA) as i32), r_const_value_reg_used(v_Call, v_Load, _, _, v__tmp_137);
        L1273_tls_desc_call: r_tls_desc_call(*v_Load, *v_Call, words.intern_u(words.dec_u((*v_Start)).wrapping_add(words.dec_u((*v_Offset))))) :- r_tls_segment(v_Start, _, _), r_tls_descriptor(v_EA, v_Offset), r_got_relative_operand(v_Load, _, v_EA), r_arch_call(v_Call, _), let v__tmp_138: i32 = ((*v_EA) as i32), r_const_value_reg_used(v_Call, v_Load, _, _, v__tmp_138);
        L1281_tls_get_addr: r_tls_get_addr(*v_Load, *v_Call, words.intern_u(words.dec_u((*v_Start)).wrapping_add(words.dec_u((*v_Offset))))) :- r_binary_format(consts.s_ELF), r_pc_relative_operand(v_Load, _, v_EA), r_tls_index(v_EA, v_Offset), r_reg_def_use_def_used(v_Load, v_Reg, v_Call, _), r_call_tls_get_addr(v_Call, v_Reg), r_tls_segment(v_Start, _, _);
        L1289_value_reg: r_value_reg(*v_EA, *v_Reg, *v_EA, consts.s_NONE, (0i32), *v_Immediate, (1u32)) :- r_def_used_for_address(v_EA, v_Reg, _), r_arch_move_reg_imm(v_EA, v_Reg, v_Immediate, _), !r_instruction_has_relocation(v_EA, _);
        L1294_value_reg: r_value_reg(*v_EA, *v_Reg, *v_EA, consts.s_NONE, (0i32), (0i32), (1u32)) :- r_def_used_for_address(v_EA, v_Reg, _), r_is_xor_reset(v_EA);
        L1298_value_reg: r_value_reg(*v_EA, *v_Reg, *v_EA, consts.s_NONE, (0i32), *v_Immediate, (1u32)) :- r_def_used_for_address(v_EA, v_Reg, _), r_reg_def_use_flow_def(v_EA, v_Reg, _, v_Immediate);
        L1302_value_reg: r_value_reg(*v_EA, *v_Reg, *v_EA, *v_Reg, (1i32), (0i32), (1u32)) :- r_def_used_for_address(v_EA, v_Reg, _), r_value_reg_unsupported(v_EA, v_Reg);
        L1306_value_reg: r_value_reg(*v_EA, *v_Reg, *v_EA, *v_Reg, (1i32), (0i32), (1u32)) :- r_def_used_for_address(v_EA, v_Reg, _), r_value_reg_unsupported(v_EA, v_Reg);
        L1310_value_reg: r_value_reg(*v_EA, *v_Reg, *v_EA_from, consts.s_Unknown, *v_Immediate, *v_Base, words.intern_u(words.dec_u((*v_Steps)).wrapping_add((1u64)))) :- r_step_limit(v_StepLimit), r_value_reg(v_EA, v_Reg, v_EA_from, consts.s_NONE, (0i32), v_Base, v_Steps), r_value_reg_edge(v_EA, v_Reg, v_EA, v_Reg, (1i32), v_Immediate), if words.dec_u((*v_Steps)) <= words.dec_u((*v_StepLimit)).wrapping_sub((2u64)), where v_Immediate != 0i32;
        L1317_value_reg: r_value_reg(*v_EA1, *v_Reg1, *v_EA3, *v_Reg3, words.intern_n(words.dec_n((*v_Multiplier)).wrapping_mul(words.dec_n((*v_Multiplier2)))), words.intern_n(words.dec_n((*v_Offset2)).wrapping_mul(words.dec_n((*v_Multiplier))).wrapping_add(words.dec_n((*v_Offset)))), words.intern_u(words.dec_u((*v_Steps)).wrapping_add((1u64)))) :- r_step_limit(v_StepLimit), r_value_reg(v_EA2, v_Reg2, v_EA3, v_Reg3, v_Multiplier2, v_Offset2, v_Steps), r_value_reg_edge(v_EA1, v_Reg1, v_EA2, v_Reg2, v_Multiplier, v_Offset), if words.dec_u((*v_Steps)) <= words.dec_u((*v_StepLimit)).wrapping_sub((2u64)), where v_EA1 > v_EA2;
        L1324_value_reg: r_value_reg(*v_EA1, *v_Reg1, *v_EA3, *v_Reg3, words.intern_n(words.dec_n((*v_Multiplier)).wrapping_mul(words.dec_n((*v_Multiplier2)))), words.intern_n(words.dec_n((*v_Offset2)).wrapping_mul(words.dec_n((*v_Multiplier))).wrapping_add(words.dec_n((*v_Offset)))), words.intern_u(words.dec_u((*v_Steps)).wrapping_add((5u64)))) :- r_step_limit(v_StepLimit), r_value_reg(v_EA2, v_Reg2, v_EA3, v_Reg3, v_Multiplier2, v_Offset2, v_Steps), r_value_reg_edge(v_EA1, v_Reg1, v_EA2, v_Reg2, v_Multiplier, v_Offset), if words.dec_u((*v_Steps)) <= words.dec_u((*v_StepLimit)).wrapping_sub((6u64)), where v_EA1 < v_EA2;
        L1331_value_reg: r_value_reg(*v_EA, *v_Reg, *v_EA, consts.s_NONE, (0i32), ((*v_Address) as i32), (1u32)) :- r_arch_return_reg(v_Reg), r_tls_get_addr(_, v_EA, v_Address);
        L1335_value_reg: r_value_reg(*v_EA, *v_Reg, *v_EA, consts.s_NONE, (0i32), ((*v_Address) as i32), (1u32)) :- r_arch_return_reg(v_Reg), r_tls_desc_call(_, v_EA, v_Address);
        L1339_value_reg: r_value_reg(*v_EA, *v_Reg, *v_EA, consts.s_NONE, (0i32), ((*v_Address) as i32), (1u32)) :- r_def_used_for_address(v_EA, v_Reg, _), r_instruction_has_relocation(v_EA, v_EA_rel), r_symbolic_expr_from_relocation(v_EA_rel, _, _, _, v_Address);
        L1344_value_reg: r_value_reg(*v_EA, *v_Reg, *v_EA, consts.s_NONE, (0i32), ((*v_Offset) as i32), (1u32)) :- r_binary_format(consts.s_ELF), r_got_relative_operand(v_EA, (1u32), v_Offset), r_instruction(v_EA, _, _, consts.s_LEA, _, v_Op2, (0u32), (0u32), _, _), r_op_regdirect_contains_reg(v_Op2, v_Reg), r_track_register(v_Reg);
        L1351_value_reg: r_value_reg(*v_EA, *v_Reg_def, *v_EA_third, *v_Reg3, words.intern_n(words.dec_n((*v_Mult1)).wrapping_add(words.dec_n((*v_Mult)).wrapping_mul(words.dec_n((*v_Mult2))))), words.intern_n(words.dec_n((*v_Offset)).wrapping_add(words.dec_n((*v_Offset1))).wrapping_add(words.dec_n((*v_Offset2)).wrapping_mul(words.dec_n((*v_Mult))))), words.intern_u(words.dec_u((*v_Steps1)).max(words.dec_u((*v_Steps2))).wrapping_add((2u64)))) :- r_step_limit(v_StepLimit), r_reg_reg_arithmetic_operation_defs(v_EA, v_Reg_def, v_EA_def1, v_Reg1, v_EA_def2, v_Reg2, v_Mult, v_Offset), r_value_reg(v_EA_def1, v_Reg1, v_EA_third, v_Reg3, v_Mult1, v_Offset1, v_Steps1), r_value_reg(v_EA_def2, v_Reg2, v_EA_third, v_Reg3, v_Mult2, v_Offset2, v_Steps2), if words.dec_u((*v_Steps1)) <= words.dec_u((*v_StepLimit)).wrapping_sub((3u64)), where v_EA != v_EA_third, if words.dec_u((*v_Steps2)) <= words.dec_u((*v_StepLimit)).wrapping_sub((3u64));
        L1360_value_reg: r_value_reg(*v_EA, *v_Reg_def, *v_EA_third, *v_Reg3, words.intern_n(words.dec_n((*v_Mult)).wrapping_mul(words.dec_n((*v_Mult2)))), words.intern_n(words.dec_n((*v_Offset)).wrapping_add(words.dec_n((*v_Offset1))).wrapping_add(words.dec_n((*v_Offset2)).wrapping_mul(words.dec_n((*v_Mult))))), words.intern_u(words.dec_u((*v_Steps1)).max(words.dec_u((*v_Steps2))).wrapping_add((2u64)))) :- r_step_limit(v_StepLimit), r_reg_reg_arithmetic_operation_defs(v_EA, v_Reg_def, v_EA_def1, v_Reg1, v_EA_def2, v_Reg2, v_Mult, v_Offset), r_value_reg(v_EA_def1, v_Reg1, _, consts.s_NONE, _, v_Offset1, v_Steps1), r_value_reg(v_EA_def2, v_Reg2, v_EA_third, v_Reg3, v_Mult2, v_Offset2, v_Steps2), if words.dec_u((*v_Steps1)) <= words.dec_u((*v_StepLimit)).wrapping_sub((3u64)), if words.dec_u((*v_Steps2)) <= words.dec_u((*v_StepLimit)).wrapping_sub((3u64)), where v_EA != v_EA_third, where v_Reg3 != consts.s_NONE;
        L1370_value_reg: r_value_reg(*v_EA, *v_Reg_def, *v_EA_third, *v_Reg3, *v_Mult1, words.intern_n(words.dec_n((*v_Offset)).wrapping_add(words.dec_n((*v_Offset1))).wrapping_add(words.dec_n((*v_Offset2)).wrapping_mul(words.dec_n((*v_Mult))))), words.intern_u(words.dec_u((*v_Steps1)).max(words.dec_u((*v_Steps2))).wrapping_add((2u64)))) :- r_step_limit(v_StepLimit), r_reg_reg_arithmetic_operation_defs(v_EA, v_Reg_def, v_EA_def1, v_Reg1, v_EA_def2, v_Reg2, v_Mult, v_Offset), r_value_reg(v_EA_def2, v_Reg2, _, consts.s_NONE, _, v_Offset2, v_Steps2), r_value_reg(v_EA_def1, v_Reg1, v_EA_third, v_Reg3, v_Mult1, v_Offset1, v_Steps1), if words.dec_u((*v_Steps2)) <= words.dec_u((*v_StepLimit)).wrapping_sub((3u64)), if words.dec_u((*v_Steps1)) <= words.dec_u((*v_StepLimit)).wrapping_sub((3u64)), where v_Reg3 != consts.s_NONE, where v_EA != v_EA_third;
        L1380_value_reg: r_value_reg(*v_EALoad, *v_Reg2, *v_EALoad, consts.s_NONE, (0i32), *v_Immediate, (1u32)) :- r_arch_store_immediate(v_EAStore, _, _, v_Immediate, v_RegBaseStore, consts.s_NONE, _, v_StackPosStore), r_stack_def_use_def_used(v_EAStore, v_RegBaseStore, v_StackPosStore, v_EALoad, v_RegBaseLoad, v_StackPosLoad, _), r_arch_memory_access(consts.s_LOAD, v_EALoad, _, _, v_Reg2, v_RegBaseLoad, consts.s_NONE, _, v_StackPosLoad), r_def_used_for_address(v_EALoad, v_Reg2, _);
        L1387_value_reg: r_value_reg(*v_EA, *v_Reg, *v_EA, consts.s_NONE, (0i32), ((*v_TargetAddr) as i32), (1u32)) :- r_def_used_for_address(v_EA, v_Reg, _), r_arch_memory_access(consts.s_LOAD, v_EA, v_SrcOp, _, v_Reg, _, _, _, _), r_simple_data_access_pattern(v_MemAddr, v_SrcOp, v_Size, v_EA), r_symbolic_expr_from_relocation(v_MemAddr, v_Size, v_Symbol, _, v_TargetAddr), r_defined_symbol(_, _, _, _, _, _, _, _, v_Symbol), where v_Size >= 4u32, where v_Size <= 8u32, if (words.dec_u((*v_TargetAddr)) as i64) >= (0i64);
        L1397_value_reg: r_value_reg(*v_EA, *v_Reg, *v_EA, consts.s_NONE, (0i32), *v_fs1, (1u32)) :- r_def_used_for_address(v_EA, v_Reg, _), r_arch_memory_access(consts.s_LOAD, v_EA, v_SrcOp, _, v_Reg, _, _, _, _), r_simple_data_access_pattern(v_MemAddr, v_SrcOp, v_Size, v_EA), r_mem(v_MemAddr, v_Size, _, v_fs1), where v_Size >= 4u32, where v_Size <= 8u32, if words.dec_n((*v_fs1)) >= (0i64), !r_symbolic_expr_from_relocation(v_MemAddr, _, _, _, _);
        L1407_value_reg_edge: r_value_reg_edge(*v_EA, *v_Reg, *v_EA_prev, *v_Reg_origin, (1i32), (0i32)) :- r_def_used_for_address(v_EA_prev, v_Reg_origin, _), r_reg_def_use_def_used(v_EA_prev, v_Reg_origin, v_EA, _), r_arch_move_reg_reg(v_EA, v_Reg, v_Reg_origin), r_track_register(v_Reg), where v_EA != v_EA_prev;
        L1414_value_reg_edge: r_value_reg_edge(*v_EA, *v_Dst, *v_EA_prev, *v_Src, *v_Mult, *v_Immediate) :- r_def_used_for_address(v_EA_prev, v_Src, _), r_reg_def_use_def_used(v_EA_prev, v_Src, v_EA, _), r_arch_reg_arithmetic_operation(v_EA, v_Dst, v_Src, v_Mult, v_Immediate), r_track_register(v_Dst);
        L1420_value_reg_edge: r_value_reg_edge(*v_EALoad, *v_Reg2, *v_EAPrev, *v_Reg1, (1i32), (0i32)) :- r_stack_def_use_def_used(v_EAStore, v_RegBaseStore, v_StackPosStore, v_EALoad, v_RegBaseLoad, v_StackPosLoad, _), r_arch_memory_access(consts.s_STORE, v_EAStore, _, _, v_Reg1, v_RegBaseStore, consts.s_NONE, _, v_StackPosStore), r_arch_memory_access(consts.s_LOAD, v_EALoad, _, _, v_Reg2, v_RegBaseLoad, consts.s_NONE, _, v_StackPosLoad), r_reg_def_use_def_used(v_EAPrev, v_Reg1, v_EAStore, _);
        L1428_value_reg_limit: r_value_reg_limit(*v_EA_jmp, *v_EA_branch, *v_Reg, words.intern_n(words.dec_n((*v_Immediate)).wrapping_add(words.dec_n((*v_BranchOffset)))), *v_BranchLT) :- r_compare_and_jump_immediate(_, v_EA_jmp, v_CC, v_Reg, v_Immediate), r_track_register(v_Reg), r_limit_type_map(v_CC, v_BranchLT, _, v_BranchOffset, _), r_direct_jump(v_EA_jmp, v_EA_branch), r_may_fallthrough(v_EA_jmp, _);
        L1435_value_reg_limit: r_value_reg_limit(*v_EA_jmp, *v_EA_fallthrough, *v_Reg, words.intern_n(words.dec_n((*v_Immediate)).wrapping_add(words.dec_n((*v_FallthroughOffset)))), *v_FallthroughLT) :- r_compare_and_jump_immediate(_, v_EA_jmp, v_CC, v_Reg, v_Immediate), r_track_register(v_Reg), r_limit_type_map(v_CC, _, v_FallthroughLT, _, v_FallthroughOffset), r_direct_jump(v_EA_jmp, _), r_may_fallthrough(v_EA_jmp, v_EA_fallthrough);
        L1442_value_reg_limit: r_value_reg_limit(*v_EA_jmp, *v_EA_branch, *v_Reg2, words.intern_n(words.dec_n((*v_Immediate)).wrapping_add(words.dec_n((*v_Offset1)))), *v_LT1) :- r_compare_and_jump_register(v_EA_cmp, v_EA_jmp, v_CC, v_Reg1, v_Reg2), r_limit_type_map(v_CC, v_LT1, _, v_Offset1, _), r_reg_def_use_block_last_def(v_EA_cmp, v_EA_regdef, v_Reg1), r_arch_move_reg_imm(v_EA_regdef, v_Reg1, v_Immediate, _), r_track_register(v_Reg2), r_direct_jump(v_EA_jmp, v_EA_branch), r_may_fallthrough(v_EA_jmp, _);
        L1451_value_reg_limit: r_value_reg_limit(*v_EA_jmp, *v_EA_branch, *v_Reg1, words.intern_n(words.dec_n((*v_Immediate)).wrapping_add(words.dec_n((*v_Offset2)))), *v_LT2) :- r_compare_and_jump_register(v_EA_cmp, v_EA_jmp, v_CC, v_Reg1, v_Reg2), r_limit_type_map(v_CC, _, v_LT2, _, v_Offset2), r_reg_def_use_block_last_def(v_EA_cmp, v_EA_regdef, v_Reg2), r_arch_move_reg_imm(v_EA_regdef, v_Reg2, v_Immediate, _), r_track_register(v_Reg1), r_direct_jump(v_EA_jmp, v_EA_branch), r_may_fallthrough(v_EA_jmp, _);
        L1460_value_reg_limit: r_value_reg_limit(*v_EA_jmp, *v_EA_fallthrough, *v_Reg2, words.intern_n(words.dec_n((*v_Immediate)).wrapping_add(words.dec_n((*v_Offset2)))), *v_LT2) :- r_compare_and_jump_register(v_EA_cmp, v_EA_jmp, v_CC, v_Reg1, v_Reg2), r_limit_type_map(v_CC, _, v_LT2, _, v_Offset2), r_reg_def_use_block_last_def(v_EA_cmp, v_EA_regdef, v_Reg1), r_arch_move_reg_imm(v_EA_regdef, v_Reg1, v_Immediate, _), r_track_register(v_Reg2), r_direct_jump(v_EA_jmp, _), r_may_fallthrough(v_EA_jmp, v_EA_fallthrough);
        L1469_value_reg_limit: r_value_reg_limit(*v_EA_jmp, *v_EA_fallthrough, *v_Reg1, words.intern_n(words.dec_n((*v_Immediate)).wrapping_add(words.dec_n((*v_Offset1)))), *v_LT1) :- r_compare_and_jump_register(v_EA_cmp, v_EA_jmp, v_CC, v_Reg1, v_Reg2), r_limit_type_map(v_CC, v_LT1, _, v_Offset1, _), r_reg_def_use_block_last_def(v_EA_cmp, v_EA_regdef, v_Reg2), r_arch_move_reg_imm(v_EA_regdef, v_Reg2, v_Immediate, _), r_track_register(v_Reg1), r_direct_jump(v_EA_jmp, _), r_may_fallthrough(v_EA_jmp, v_EA_fallthrough);
        L1478_value_reg_limit: r_value_reg_limit(*v_EA_target, *v_EA_limited, *v_Reg, words.intern_n(words.dec_n((*v_Immediate)).wrapping_add(words.dec_n((*v_BranchOffset)))), *v_BranchLT) :- r_compare_and_jump_indirect(v_EA_cmp, v_EA_jmp, v_CC, v_IndirectOp, v_Immediate), r_limit_type_map(v_CC, v_BranchLT, _, v_BranchOffset, _), r_next(v_EA_cmp, v_EA_jmp), r_direct_jump(v_EA_jmp, v_EA_target), r_arch_memory_access(consts.s_LOAD, v_EA_target, _, _, v_Reg, _, _, _, _), r_track_register(v_Reg), r_instruction_get_op(v_EA_target, _, v_IndirectOp), r_code_in_block(v_EA_target, v_inlined_Block_887), r_may_fallthrough(v_EA_target, v_EA_limited), r_code_in_block(v_EA_limited, v_inlined_Block_887);
        L1490_value_reg_limit: r_value_reg_limit(*v_EA_target, *v_EA_limited, *v_Reg, words.intern_n(words.dec_n((*v_Immediate)).wrapping_add(words.dec_n((*v_FallthroughOffset)))), *v_FallthroughLT) :- r_compare_and_jump_indirect(v_EA_cmp, v_EA_jmp, v_CC, v_IndirectOp, v_Immediate), r_limit_type_map(v_CC, _, v_FallthroughLT, _, v_FallthroughOffset), r_next(v_EA_cmp, v_EA_jmp), r_may_fallthrough(v_EA_jmp, v_EA_target), r_arch_memory_access(consts.s_LOAD, v_EA_target, _, _, v_Reg, _, _, _, _), r_track_register(v_Reg), r_instruction_get_op(v_EA_target, _, v_IndirectOp), r_code_in_block(v_EA_target, v_inlined_Block_888), r_may_fallthrough(v_EA_target, v_EA_limited), r_code_in_block(v_EA_limited, v_inlined_Block_888);
        L1502_value_reg_unsupported: r_value_reg_unsupported(*v_EA, *v_Reg) :- r_def_used_for_address(v_EA, v_Reg, _), r_arch_move_reg_reg(v_EA, v_Dst, v_Src), r_track_register(v_Dst), !r_track_register(v_Src);
        L1507_value_reg_unsupported: r_value_reg_unsupported(*v_EA, *v_Reg) :- r_def_used_for_address(v_EA, v_Reg, _), r_arch_call(v_EA, _);
        L1510_value_reg_unsupported: r_value_reg_unsupported(*v_EA, *v_Reg) :- r_def_used_for_address(v_EA, v_Reg, _), r_arch_memory_access(consts.s_LOAD, v_EA, _, _, v_Reg, v_RegBase, _, _, _), where v_RegBase != consts.s_NONE;
        L1514_value_reg_unsupported: r_value_reg_unsupported(*v_EA, *v_Reg) :- r_def_used_for_address(v_EA, v_Reg, _), r_arch_memory_access(consts.s_LOAD, v_EA, _, _, v_Reg, _, v_RegIndex, _, _), where v_RegIndex != consts.s_NONE;
    };
    $crate::Results {
        r_value_reg: r_value_reg.collect(),
        r_base_relative_jump: r_base_relative_jump.collect(),
        r_base_relative_operand: r_base_relative_operand.collect(),
        r_block_next: r_block_next.collect(),
        r_cmp_defines: r_cmp_defines.collect(),
        r_compare_and_jump_immediate: r_compare_and_jump_immediate.collect(),
        r_compare_and_jump_indirect: r_compare_and_jump_indirect.collect(),
        r_compare_and_jump_register: r_compare_and_jump_register.collect(),
        r_const_value_reg_used: r_const_value_reg_used.collect(),
        r_def_used_for_address: r_def_used_for_address.collect(),
        r_flags_and_jump_pair: r_flags_and_jump_pair.collect(),
        r_got_relative_operand: r_got_relative_operand.collect(),
        r_jump_table_element_access: r_jump_table_element_access.collect(),
        r_jump_table_max: r_jump_table_max.collect(),
        r_jump_table_signed: r_jump_table_signed.collect(),
        r_jump_table_start: r_jump_table_start.collect(),
        r_jump_table_target: r_jump_table_target.collect(),
        r_last_value_reg_limit: r_last_value_reg_limit.collect(),
        r_reg_def_use_def_used: r_reg_def_use_def_used.collect(),
        r_reg_def_use_live_var_at_block_end: r_reg_def_use_live_var_at_block_end.collect(),
        r_reg_def_use_live_var_at_prior_used: r_reg_def_use_live_var_at_prior_used.collect(),
        r_reg_def_use_live_var_used: r_reg_def_use_live_var_used.collect(),
        r_reg_def_use_return_val_used: r_reg_def_use_return_val_used.collect(),
        r_reg_has_base_image: r_reg_has_base_image.collect(),
        r_reg_has_got: r_reg_has_got.collect(),
        r_reg_reg_arithmetic_operation_defs: r_reg_reg_arithmetic_operation_defs.collect(),
        r_relative_jump_table_entry_candidate: r_relative_jump_table_entry_candidate.collect(),
        r_stack_def_use_def_used: r_stack_def_use_def_used.collect(),
        r_stack_def_use_live_var_at_block_end: r_stack_def_use_live_var_at_block_end.collect(),
        r_stack_def_use_live_var_at_prior_used: r_stack_def_use_live_var_at_prior_used.collect(),
        r_stack_def_use_live_var_used: r_stack_def_use_live_var_used.collect(),
        r_stack_def_use_live_var_used_in_block: r_stack_def_use_live_var_used_in_block.collect(),
        r_tls_desc_call: r_tls_desc_call.collect(),
        r_tls_get_addr: r_tls_get_addr.collect(),
        r_value_reg_edge: r_value_reg_edge.collect(),
        r_value_reg_limit: r_value_reg_limit.collect(),
        r_value_reg_unsupported: r_value_reg_unsupported.collect(),
        r_base_relative_operation: r_base_relative_operation.collect(),
    }
}
    };
}
