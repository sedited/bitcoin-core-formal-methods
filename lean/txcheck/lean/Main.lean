import TxCheck.Core
import TxCheck.Verify
import TxCheck.Proofs
import Common.BoundEmit

open TxCheck TxVerify Proofs BoundEmit

private def TXCHECK_LINEAR_SLOPE : Nat := 2
private def TXCHECK_DUP_LOG_SLOPE : Nat := 1
private def TXCHECK_STEP_CONST : Nat := 4
private def CHECK_TX_INPUTS_STEP_SLOPE : Nat := 2
private def CHECK_TX_INPUTS_STEP_CONST : Nat := 3
private def HAVE_INPUTS_STEP_SLOPE : Nat := 1
private def HAVE_INPUTS_STEP_CONST : Nat := 1

private def exportedTheorems : List Lean.Name := [
  ``checkTransactionWithSteps_spec,
  ``checkNoDupPrevoutsSteps_spec,
  ``checkTxInputsWithSteps_spec,
  ``haveInputsSteps_spec,
  ``getTransactionSigOpCost_witness_discount,
  ``getTransactionSigOpCost_mono_flags,
  ``checkTransaction_sound,
  ``checkTxInputs_sound,
  ``checkTransaction_max_base_size,
  ``checkTransaction_max_base_size_witness,
  ``getTransactionSigOpCost_unit_bound,
  ``getTransactionSigOpCost_unit_witness,
  ``getTransactionSigOpCost_unit_bound_spec
]

private def exportedBounds : List BoundSpec := [
  boundCondLe1Tight "max_base_tx_bytes"
    checkTransaction_max_base_size
    checkTransaction_max_base_size_witness,
  boundCondLe1Tight "witness_sigop_discount_factor"
    getTransactionSigOpCost_unit_bound_spec
    getTransactionSigOpCost_unit_witness
]

#guard validateSpecs exportedBounds exportedTheorems

def main (args : List String) : IO UInt32 :=
  runCostBoundsMain "txchecklink" {
    pkg := "lean/txcheck"
    theorems := exportedTheorems
    constants := [
      ("witness_scale_factor", WITNESS_SCALE_FACTOR),
      ("max_block_weight", MAX_BLOCK_WEIGHT),
      ("max_pubkeys_per_multisig", MAX_PUBKEYS_PER_MULTISIG),
      ("coinbase_maturity", COINBASE_MATURITY),
      ("txcheck_linear_slope", TXCHECK_LINEAR_SLOPE),
      ("txcheck_dup_log_slope", TXCHECK_DUP_LOG_SLOPE),
      ("txcheck_step_const", TXCHECK_STEP_CONST),
      ("check_tx_inputs_step_slope", CHECK_TX_INPUTS_STEP_SLOPE),
      ("check_tx_inputs_step_const", CHECK_TX_INPUTS_STEP_CONST),
      ("have_inputs_step_slope", HAVE_INPUTS_STEP_SLOPE),
      ("have_inputs_step_const", HAVE_INPUTS_STEP_CONST)
    ]
    bounds := exportedBounds
    coreConstChecks := [
      .prod "lean_txcheck_weight:max_block_weight" "weight_wu" "wu" "core.max_block_weight" ["bounds.max_base_tx_bytes", "bounds.witness_sigop_discount_factor"]
        "Live Core MAX_BLOCK_WEIGHT == Lean txcheck max_base_tx_bytes * witness_sigop_discount_factor"
    ]
  } args
