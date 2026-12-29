import ClusterLinearize.Proofs
import Common.BoundEmit

open ClusterLinearize
open BoundEmit

private def exportedTheorems : List Lean.Name := [
  ``optimize_step_bound,
  ``optimize_stops_at_budget,
  ``minimize_step_bound,
  ``budgeted_sfl_steps_bound,
  ``applyDependenciesWork_upper,
  ``applyDependenciesDepWork_bounds,
  ``budgeted_linearize_vs_uncosted_applyDependencies,
  ``uncosted_applyDependencies_exceeds_any_multiple,
  ``acceptable_opt_steps_bound,
  ``acceptable_min_steps_bound,
  ``acceptable_total_sfl_steps_bound,
  ``post_change_opt_steps_bound,
  ``post_change_min_steps_bound,
  ``post_change_total_sfl_steps_bound,
  ``dag_edges_le_max_per_cluster,
  ``dag_edges_max_per_cluster_witness
]

private def exportedBounds : List BoundSpec := [
  boundLe1 "acceptable_opt_steps_max" acceptable_opt_steps_bound,
  boundLe1 "acceptable_min_steps_max" acceptable_min_steps_bound,
  boundLe1 "acceptable_total_sfl_steps_max" acceptable_total_sfl_steps_bound,
  boundLe1 "post_change_opt_steps_max" post_change_opt_steps_bound,
  boundLe1 "post_change_min_steps_max" post_change_min_steps_bound,
  boundLe1 "post_change_total_sfl_steps_max" post_change_total_sfl_steps_bound,
  boundCondLe1Tight "max_apply_deps_edges_per_cluster" dag_edges_le_max_per_cluster dag_edges_max_per_cluster_witness
]

#guard validateSpecs exportedBounds exportedTheorems

def main (args : List String) : IO UInt32 :=
  runCostBoundsMain "clusterlinearizelink" {
    pkg := "lean/clusterlinearize"
    theorems := exportedTheorems
    constants := [
      ("max_cluster_count", MAX_CLUSTER_COUNT),
      ("acceptable_cost", ACCEPTABLE_COST),
      ("post_change_cost", POST_CHANGE_COST),
      ("max_edges_per_cluster", MAX_EDGES_PER_CLUSTER),
      ("opt_step_cost_divisor", OPT_STEP_COST_DIVISOR),
      ("min_step_cost_divisor", MIN_STEP_COST_DIVISOR)
    ]
    bounds := exportedBounds
    coreConstChecks := [
      .eq "lean_clusterlinearize_cap:max_cluster_count" "cluster_count" "txs" "core.max_cluster_count_limit" "constants.max_cluster_count"
        "Live Core MAX_CLUSTER_COUNT_LIMIT == Lean max_cluster_count"
    ]
  } args
