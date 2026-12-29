import Types
import Knapsack
import Proofs
import Common.BoundEmit

open CoinSelection
open BoundEmit

private def exportedTheorems : List Lean.Name := [
  ``bnb_hard_iteration_bound,
  ``bnb_default_iteration_bound,
  ``bnb_default_iteration_bound_packed,
  ``bnb_default_iteration_witness,
  ``bnb_default_backtrack_pops_bound,
  ``bnb_total_work_bound,
  ``bnb_default_total_work_bound,
  ``cg_hard_iteration_bound,
  ``cg_default_iteration_bound,
  ``cg_default_iteration_bound_packed,
  ``cg_default_iteration_witness,
  ``cg_default_backtrack_pops_bound,
  ``cg_total_work_bound,
  ``cg_default_total_work_bound,
  ``approximateBestSubset_iteration_bound,
  ``approximateBestSubset_default_iteration_bound,
  ``approximateBestSubset_default_iteration_bound_packed,
  ``approximateBestSubset_default_iteration_witness,
  ``combined_search_iteration_bound,
  ``combined_search_iteration_bound_packed
]

private def exportedBounds : List BoundSpec := [
  boundLe1Tight "bnb_max_evaluations" bnb_default_iteration_bound_packed bnb_default_iteration_witness,
  boundLe4 "bnb_max_backtrack_pops" bnb_default_backtrack_pops_bound,
  boundLe1Tight "coingrinder_max_evaluations" cg_default_iteration_bound_packed cg_default_iteration_witness,
  boundLe4 "coingrinder_max_backtrack_pops" cg_default_backtrack_pops_bound,
  boundLe1Tight "knapsack_max_repetitions" approximateBestSubset_default_iteration_bound_packed approximateBestSubset_default_iteration_witness,
  boundLe1 "combined_search_max_iterations" combined_search_iteration_bound_packed
]

#guard validateSpecs exportedBounds exportedTheorems

def main (args : List String) : IO UInt32 :=
  runCostBoundsMain "coinselectionlink" {
    pkg := "lean/coinselection"
    theorems := exportedTheorems
    constants := [
      ("bnb_total_tries", TOTAL_TRIES),
      ("coingrinder_total_tries", TOTAL_TRIES),
      ("knapsack_max_iterations", KNAPSACK_ITERATIONS)
    ]
    bounds := exportedBounds
    coreConstChecks := [
      .sum "lean_coinselection_iters:combined" "iterations" "iters" "bounds.combined_search_max_iterations" ["bounds.bnb_max_evaluations", "bounds.coingrinder_max_evaluations", "bounds.knapsack_max_repetitions"]
        "Lean coinselection combined_search_max_iterations <= sum of caps" (op := "le"),
      .eq "lean_coinselection_tries:bnb_total_tries" "tries" "tries" "constants.bnb_total_tries" "core.coinselection_total_tries"
        "Live Core coinselection TOTAL_TRIES == Lean bnb_total_tries",
      .eq "lean_coinselection_tries:coingrinder_total_tries" "tries" "tries" "constants.coingrinder_total_tries" "core.coinselection_total_tries"
        "Live Core coinselection TOTAL_TRIES == Lean coingrinder_total_tries",
      .eq "lean_coinselection_tries:bnb_max_evaluations" "tries" "tries" "bounds.bnb_max_evaluations" "core.coinselection_total_tries"
        "Live Core coinselection TOTAL_TRIES == Lean bnb_max_evaluations"
    ]
  } args
