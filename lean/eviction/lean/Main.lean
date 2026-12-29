import Eviction
import Proofs
import Common.BoundEmit

open Eviction
open BoundEmit

private def exportedTheorems : List Lean.Name := [
  ``selectNodeToEvict_nil,
  ``selectNodeToEvict_mem,
  ``selectNodeToEvict_prefer_evict,
  ``selectNodeToEvict_some_iff,
  ``selectNodeToEvict_some_of_ge_29,
  ``selectNodeToEvict_surviving_optimality,
  ``protectEvictionCandidatesByRatio_length,
  ``protectEvictionCandidatesByRatio_mem,
  ``protectEvictionCandidatesByRatio_sorted,
  ``eraseLastKElements_length_le,
  ``eraseLastKElements_boundary_strict_perm,
  ``boundary_strict_any_sort_perm,
  ``decayPasses_le_log,
  ``maxEvictionSorts_le_log,
  ``selectNodeToEvictWithCost_spec,
  ``max_inbound_connections_eq,
  ``max_stress_peers_eq,
  ``ceilLog2_189,
  ``ceilLog2_2000,
  ``mainnet_inbound_bound,
  ``mainnet_inbound_comparisons_bound,
  ``mainnet_inbound_total_steps_bound,
  ``stress_peers_bound,
  ``stress_peers_comparisons_bound,
  ``stress_peers_total_steps_bound
]

private def exportedBounds : List BoundSpec := [
  boundExact "mainnet_n" max_inbound_connections_eq,
  boundExact "mainnet_ceil_log2" ceilLog2_189,
  boundCondLe1 "mainnet_max_comparisons" mainnet_inbound_comparisons_bound,
  boundCondLe1 "mainnet_max_total_steps" mainnet_inbound_total_steps_bound,
  boundExact "stress_n" max_stress_peers_eq,
  boundExact "stress_ceil_log2" ceilLog2_2000,
  boundCondLe1 "stress_max_comparisons" stress_peers_comparisons_bound,
  boundCondLe1 "stress_max_total_steps" stress_peers_total_steps_bound
]

#guard validateSpecs exportedBounds exportedTheorems

def main (args : List String) : IO UInt32 :=
  runCostBoundsMain "evictionlink" {
    pkg := "lean/eviction"
    theorems := exportedTheorems
    constants := [
      ("max_inbound_connections", MAX_INBOUND_CONNECTIONS),
      ("max_stress_peers", MAX_STRESS_PEERS),
      ("protect_netgroup_count", PROTECT_NETGROUP_COUNT),
      ("protect_min_ping_count", PROTECT_MIN_PING_COUNT),
      ("protect_tx_count", PROTECT_TX_COUNT),
      ("protect_block_relay_only_count", PROTECT_BLOCK_RELAY_ONLY_COUNT),
      ("protect_block_count", PROTECT_BLOCK_COUNT),
      ("fixed_protect_total", FIXED_PROTECT_TOTAL),
      ("disadvantaged_net_count", DISADVANTAGED_NET_COUNT),
      ("fixed_eviction_sorts", FIXED_EVICTION_SORTS),
      ("fixed_scan_slope", FIXED_SCAN_SLOPE),
      ("mainnet_max_disadvantaged_sorts", maxDisadvantagedSorts MAX_INBOUND_CONNECTIONS),
      ("mainnet_max_eviction_sorts", maxEvictionSorts MAX_INBOUND_CONNECTIONS),
      ("mainnet_max_scan_slope", maxScanSlope MAX_INBOUND_CONNECTIONS),
      ("stress_max_disadvantaged_sorts", maxDisadvantagedSorts MAX_STRESS_PEERS),
      ("stress_max_eviction_sorts", maxEvictionSorts MAX_STRESS_PEERS),
      ("stress_max_scan_slope", maxScanSlope MAX_STRESS_PEERS)
    ]
    bounds := exportedBounds
    coreConstChecks := [
      .le "lean_eviction_peers:mainnet_n" "inbound_peers" "peers" "mem.inbound" "bounds.mainnet_n"
        "Live default inbound peer count <= Lean eviction mainnet_n"
    ]
  } args
