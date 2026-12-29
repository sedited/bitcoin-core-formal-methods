import Common.Bytes
import Common.SigOps
import SigHash
import Verify

namespace SigOps

open Bytes SigHash Verify

def countWitnessSigOps (scriptSig scriptPubKey : List UInt8) (witness : List (List UInt8))
    (flags : VerifyFlags) : Nat :=
  countWitnessSigOpsIf flags.witness scriptSig scriptPubKey witness

def isCoinBase (tx : Tx) : Bool :=
  match tx.vin with
  | [ti] => ti.prevout.hash == zero32 && ti.prevout.n == 0xffffffff
  | _ => false

def getLegacySigOpCount (tx : Tx) : Nat :=
  legacySigOpCount (tx.vin.map (·.scriptSig)) (tx.vout.map (·.scriptPubKey))

def getP2SHSigOpCount (tx : Tx) (spent : List TxOut) : Nat :=
  if isCoinBase tx then 0
  else
    (tx.vin.zip spent).foldl
      (fun acc p =>
        if isPayToScriptHash p.2.scriptPubKey then
          acc + getP2SHScriptSigOpCount p.2.scriptPubKey p.1.scriptSig
        else acc)
      0

def getWitnessSigOpCount (tx : Tx) (spent : List TxOut) (flags : VerifyFlags) : Nat :=
  (tx.vin.zip spent).foldl
    (fun acc p => acc + countWitnessSigOps p.1.scriptSig p.2.scriptPubKey p.1.scriptWitness flags)
    0

def getTransactionSigOpCost (tx : Tx) (spent : List TxOut) (flags : VerifyFlags) : Nat :=
  txSigOpCost (isCoinBase tx) flags.p2sh
    (getLegacySigOpCount tx) (getP2SHSigOpCount tx spent) (getWitnessSigOpCount tx spent flags)

theorem witness_sigops_disabled_without_flag (ss spk : List UInt8)
    (witness : List (List UInt8)) (flags : VerifyFlags) (hf : flags.witness = false) :
    countWitnessSigOps ss spk witness flags = 0 := by
  simp [countWitnessSigOps, hf, countWitnessSigOpsIf_false]

theorem witness_sigops_p2sh_wrapped (ss spk redeem : List UInt8)
    (witness : List (List UInt8)) (flags : VerifyFlags) (wv : Nat) (wp : List UInt8)
    (hwit : flags.witness = true) (hp2sh : isPayToScriptHash spk = true)
    (hlast : lastPushDataAux ss [] = some redeem)
    (hwp : isWitnessProgram redeem = some (wv, wp)) :
    countWitnessSigOps ss spk witness flags = witnessSigOps wv wp witness := by
  unfold countWitnessSigOps countWitnessSigOpsIf countWitnessSigOpsRaw
  have hnotw := isPayToScriptHash_not_witnessProgram spk hp2sh
  simp [hwit, hnotw, hp2sh, hlast, hwp]

theorem tx_sigop_cost_coinbase_eq_legacy_scaled (tx : Tx) (spent : List TxOut)
    (flags : VerifyFlags) (hcb : isCoinBase tx = true) :
    getTransactionSigOpCost tx spent flags = getLegacySigOpCount tx * WITNESS_SCALE_FACTOR := by
  simp [getTransactionSigOpCost, hcb, txSigOpCost_coinbase]

theorem tx_sigop_cost_decomp (tx : Tx) (spent : List TxOut) (flags : VerifyFlags)
    (hncb : isCoinBase tx = false) :
    getTransactionSigOpCost tx spent flags =
      getLegacySigOpCount tx * WITNESS_SCALE_FACTOR +
      (if flags.p2sh then getP2SHSigOpCount tx spent * WITNESS_SCALE_FACTOR else 0) +
      getWitnessSigOpCount tx spent flags := by
  simp [getTransactionSigOpCost, hncb, txSigOpCost_nonCoinbase]

theorem countWitnessSigOps_mono_flags (ss spk : List UInt8) (witness : List (List UInt8))
    {f1 f2 : VerifyFlags} (hsub : f1.Subset f2) :
    countWitnessSigOps ss spk witness f1 ≤ countWitnessSigOps ss spk witness f2 :=
  countWitnessSigOpsIf_mono ss spk witness hsub.2.2.2.2.2.2.2.2.2.2.2.1

theorem tx_sigop_cost_mono_flags (tx : Tx) (spent : List TxOut)
    {f1 f2 : VerifyFlags} (hsub : f1.Subset f2) :
    getTransactionSigOpCost tx spent f1 ≤ getTransactionSigOpCost tx spent f2 :=
  txSigOpCost_mono (isCoinBase tx) hsub.1 (getLegacySigOpCount tx) (getP2SHSigOpCount tx spent) (by
    unfold getWitnessSigOpCount
    exact foldl_add_mono _ _
      (fun p => countWitnessSigOps_mono_flags p.1.scriptSig p.2.scriptPubKey p.1.scriptWitness hsub)
      (tx.vin.zip spent) 0 0 (Nat.le_refl 0))

end SigOps
