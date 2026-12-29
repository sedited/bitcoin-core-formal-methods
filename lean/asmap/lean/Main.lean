import Asmap
import NetGroup
import CostBounds
import Common.BoundEmit

open Asmap
open NetGroup
open BoundEmit

private def exportedTheorems : List Lean.Name := [
  ``decodeType_pos_gt,
  ``decodeASN_bounds,
  ``decodeMatch_bounds,
  ``decodeJump_bounds,
  ``matchLen_bounds,
  ``sanityCheck_implies_interpret_some,
  ``checkStandardAsmap_implies_interpret_ipv6_some,
  ``getMappedAS_empty,
  ``getMappedAS_non_clearnet,
  ``getGroup_mapped_format,
  ``getGroup_same_as_same_group,
  ``getGroup_linked_ipv4_equiv,
  ``getGroup_non_clearnet_isolation,
  ``getGroup_internal_format,
  ``decodeMantissaWithCost_spec,
  ``decodeBitsAuxWithCost_spec,
  ``decodeTypeWithCost_spec,
  ``decodeASNWithCost_spec,
  ``decodeMatchWithCost_spec,
  ``decodeJumpWithCost_spec,
  ``matchBitsWithCost_spec,
  ``checkPaddingWithCost_spec,
  ``interpretLoopWithCost_spec,
  ``interpretWithCost_spec,
  ``interpretWithCost_sanity_total,
  ``sanityLoopWithCost_spec,
  ``sanityCheckAsmapWithCost_spec,
  ``checkStandardAsmapWithCost_spec,
  ``getGroup_length_bound,
  ``getMappedASWithCost_spec,
  ``getGroupWithCost_spec,
  ``interpret_ipv6_mainnet_bound,
  ``interpret_ipv4_mainnet_bound,
  ``interpret_40m_bit_asmap_bound,
  ``sanityCheck_mainnet_5mib_bound,
  ``getGroup_mainnet_5mib_bound,
  ``getGroup_interpretCalls_witness,
  ``interpret_ipv6_ipBitReads_witness,
  ``interpret_ipv4_ipBitReads_witness,
  ``interpret_working_bytes_eq,
  ``interpret_heap_bytes_eq,
  ``getGroup_interpretCalls_le,
  ``getGroup_length_le_max_output,
  ``getGroup_length_le_output_cap,
  ``interpret_ipv6_mainnet_ipBitReads_le,
  ``interpret_ipv4_mainnet_ipBitReads_le,
  ``interpret_ipv6_mainnet_steps_le,
  ``interpret_40m_bit_asmap_steps_le,
  ``sanityCheck_mainnet_5mib_steps_le,
  ``sanityCheck_mainnet_5mib_jumpStack_le,
  ``sanityCheck_mainnet_5mib_workingBytes_le,
  ``getGroup_mainnet_5mib_steps_le,
  ``getGroup_mainnet_5mib_workingBytes_le
]

private def exportedBounds : List BoundSpec := [
  boundEq2Tight "interpret_working_bytes" interpret_working_bytes_eq ByteArray.empty ByteArray.empty,
  boundEq2Tight "interpret_heap_bytes" interpret_heap_bytes_eq ByteArray.empty ByteArray.empty,
  boundLe2Tight "get_group_max_interpret_calls" getGroup_interpretCalls_le getGroup_interpretCalls_witness,
  boundLe2 "get_group_max_output_bytes" getGroup_length_le_max_output,
  boundLe2 "get_group_output_cap_bytes" getGroup_length_le_output_cap,
  boundCondLe2Tight "mainnet_ipv6_ip_bit_reads" interpret_ipv6_mainnet_ipBitReads_le interpret_ipv6_ipBitReads_witness,
  boundCondLe2Tight "mainnet_ipv4_ip_bit_reads" interpret_ipv4_mainnet_ipBitReads_le interpret_ipv4_ipBitReads_witness,
  boundCondLe2 "mainnet_5mib_interpret_max_steps" interpret_ipv6_mainnet_steps_le,
  boundCondLe2 "mainnet_40m_bit_interpret_max_steps" interpret_40m_bit_asmap_steps_le,
  boundCondLe1 "mainnet_5mib_sanity_max_steps" sanityCheck_mainnet_5mib_steps_le,
  boundCondLe1 "mainnet_ipv6_sanity_max_jump_stack" sanityCheck_mainnet_5mib_jumpStack_le,
  boundCondLe1 "mainnet_ipv6_sanity_max_working_bytes" sanityCheck_mainnet_5mib_workingBytes_le,
  boundCondLe2 "mainnet_5mib_get_group_max_steps" getGroup_mainnet_5mib_steps_le,
  boundCondLe2 "mainnet_get_group_max_working_bytes" getGroup_mainnet_5mib_workingBytes_le
]

#guard validateSpecs exportedBounds exportedTheorems

private def zeroHeapCheck : ZeroHeapSpec :=
  zeroHeapSpec "lean_asmap_heap:zero_heap" "interpret_heap_bytes" "interpret_heap_bytes"
    interpret_heap_bytes_eq "interpret_working_bytes"
    "Lean asmap Interpret proves zero heap allocation"

#guard validateZeroHeapSpec zeroHeapCheck exportedBounds exportedTheorems

def main (args : List String) : IO UInt32 :=
  runCostBoundsMain "asmaplink" {
    pkg := "lean/asmap"
    theorems := exportedTheorems
    constants := [
      ("ipv4_bits", IPV4_BITS),
      ("ipv6_bits", IPV6_BITS),
      ("ipv4_bytes", IPV4_BYTES),
      ("ipv6_bytes", IPV6_BYTES),
      ("standard_asmap_bits", STANDARD_ASMAP_BITS),
      ("mainnet_asmap_max_bytes", MAINNET_ASMAP_MAX_BYTES),
      ("mainnet_asmap_max_bits", MAINNET_ASMAP_MAX_BITS),
      ("standard_40m_asmap_bytes", STANDARD_40M_ASMAP_BYTES),
      ("standard_40m_asmap_bits", STANDARD_40M_ASMAP_BITS),
      ("max_padding_bits", MAX_PADDING_BITS),
      ("interpret_step_slope", INTERPRET_STEP_SLOPE),
      ("sanity_step_slope", SANITY_STEP_SLOPE),
      ("interpret_working_bytes", INTERPRET_WORKING_BYTES),
      ("interpret_heap_bytes", INTERPRET_HEAP_BYTES),
      ("jump_stack_entry_bytes", JUMP_STACK_ENTRY_BYTES),
      ("sanity_frame_bytes", SANITY_FRAME_BYTES),
      ("get_mapped_as_const_steps", GET_MAPPED_AS_CONST_STEPS),
      ("get_mapped_as_ip_buf_bytes", GET_MAPPED_AS_IP_BUF_BYTES),
      ("get_group_const_steps", GET_GROUP_CONST_STEPS),
      ("max_group_output_bytes", MAX_GROUP_OUTPUT_BYTES),
      ("max_netgroup_output_cap", MAX_NETGROUP_OUTPUT_CAP)
    ]
    bounds := exportedBounds
    zeroHeapCheck := some zeroHeapCheck
  } args
