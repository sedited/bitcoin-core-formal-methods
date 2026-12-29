import RbfPolicy
import Proofs
import Common.BoundEmit

open Mempool
open BoundEmit

private def exportedTheorems : List Lean.Name := [
  ``replacementChecks_work_bounds,
  ``packageRbfChecks_work_bounds,
  ``acceptedRbf_no_cycle,
  ``rbf_no_cycle,
  ``paysForRBF_chain_fee_bound,
  ``improvesFeerateDiagram_iff_compareChunks_lt,
  ``replacementChecks_staging_bound,
  ``wellFormedPackage_staging_bound,
  ``replacementChecks_compare_steps_bound,
  ``packageRbfChecks_ok_witness,
  ``replacementChecks_staging_bound_spec,
  ``wellFormedPackage_staging_bound_spec,
  ``replacementChecks_compare_steps_bound_spec,
  ``packageRbfChecks_txns_length
]

private def exportedBounds : List BoundSpec := [
  boundCondLe1 "max_rbf_staging_txs" replacementChecks_staging_bound_spec,
  boundCondLe2 "max_pkg_staging_txs" wellFormedPackage_staging_bound_spec,
  boundCondExistsLe1 "max_rbf_compare_steps" replacementChecks_compare_steps_bound_spec,
  boundCondEq1Tight "package_rbf_count" packageRbfChecks_txns_length packageRbfChecks_ok_witness
]

#guard validateSpecs exportedBounds exportedTheorems

def main (args : List String) : IO UInt32 :=
  runCostBoundsMain "mempoollink" {
    pkg := "lean/rbf_diagram"
    theorems := exportedTheorems
    constants := [
      ("max_replacement_candidates", MAX_REPLACEMENT_CANDIDATES),
      ("max_cluster_count", MAX_CLUSTER_COUNT),
      ("max_cluster_size", MAX_CLUSTER_SIZE),
      ("max_package_count", MAX_PACKAGE_COUNT),
      ("max_package_weight", MAX_PACKAGE_WEIGHT)
    ]
    bounds := exportedBounds
    coreConstChecks := [
      .prod "lean_rbf_diagram_staging:max_rbf_staging_txs" "txs" "txs" "bounds.max_rbf_staging_txs" ["constants.max_replacement_candidates", "constants.max_cluster_count"]
        "Lean rbf_diagram max_rbf_staging_txs <= max_replacement_candidates * max_cluster_count and acyclic"
        (cmp := some "le") (requiredTheorems := ["acceptedRbf_no_cycle", "rbf_no_cycle"]),
      .eq "lean_rbf_diagram_core:max_replacement_candidates" "txs" "txs" "constants.max_replacement_candidates" "core.max_replacement_candidates"
        "Live Core MAX_REPLACEMENT_CANDIDATES == Lean rbf_diagram max_replacement_candidates",
      .eq "lean_rbf_diagram_core:max_cluster_count" "txs" "txs" "constants.max_cluster_count" "core.max_cluster_count_limit"
        "Live Core MAX_CLUSTER_COUNT_LIMIT == Lean rbf_diagram max_cluster_count"
    ]
  } args
