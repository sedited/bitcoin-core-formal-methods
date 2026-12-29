import ScriptCost.Core
import ScriptCost.SummaryTypes
import ScriptCost.ValEq
import ScriptCost.Unserialize
import ScriptCost.OpSummary
import ScriptCost.VerifyScript
import ScriptCost.Block
import ScriptCost.OpSuite

namespace ScriptCost

open Bytes Sha256 ScriptNum Timelock SigHash Secp256k1 Verify SigOps Cost BlockBounds

theorem tightLoopPartitionProp_proved : TightLoopPartitionProp := by
  intro rem st flags tx nIn amount txdata sv shc c base maxScLen hv hpre hsv hwf hrem hop hcur
  obtain ⟨part, eb, tw, hs, htight, hstk⟩ :=
    evalScriptLoopCost_tight_partition_bounds rem st flags tx nIn amount txdata sv shc c base maxScLen hv hpre hsv hwf hrem hop hcur
  exact ⟨part, eb, tw, ⟨hs, htight, hstk⟩⟩

theorem verifyScriptRealCost_coupled_bridge
    (tx : Tx) (nIn : Nat) (amount : Int64) (pre : PrecomputedTxData)
    (scriptSig scriptPubKey : List UInt8) (witness : List (List UInt8))
    (flags : VerifyFlags) (c : Cost)
    (baseBytes witBytes maxWu maxBase : Nat)
    (hv : validPrevoutHashes tx)
    (hpre : ValidPrecomputedHashes (some pre))
    (hbip143 : pre.bip143Ready = true)
    (hspent : ∀ so, pre.spentOutputs[nIn]? = some so → so.scriptPubKey = scriptPubKey)
    (hbaseMin : minInputBaseBytes ≤ baseBytes)
    (hbaseMax : baseBytes ≤ maxBase)
    (hwitLen : witness.length ≤ maxStackSize)
    (hwitTot : witnessTotalBytes witness ≤ witBytes)
    (hwitSer : witnessSerializeSize witness ≤ witBytes)
    (hwitMax : witBytes ≤ maxWu)
    (hweight : 4 * baseBytes + witBytes ≤ maxWu)
    (hssLen : scriptSig.length ≤ maxScriptSize)
    (hspkLen : scriptPubKey.length ≤ maxScriptSize)
    (hssBase : scriptSig.length ≤ baseBytes - minInputBaseBytes)
    (hsout : singleOutHashBytes tx nIn ≤ maxBase) :
    ∃ inp : CoupledInputSpec,
      inp.baseBytes = baseBytes ∧
      inp.witBytes ≤ witBytes ∧
      inp.singleOutBytes ≤ singleOutHashBytes tx nIn ∧
      inp.SingleInputValid maxWu maxBase flags.sigPushOnly ∧
      inp.FamilyValid flags.sigPushOnly ∧
      CostDeltaLe (inp.toCost (txBaseSize tx)) c
        (verifyScriptRealCost tx nIn amount (some pre) scriptSig scriptPubKey witness flags c).2 :=
  verifyScriptRealCost_to_coupledInputSpec tightLoopPartitionProp_proved evalScriptLoopCost_pushOnly_summary
    tx nIn amount pre scriptSig scriptPubKey witness flags c baseBytes witBytes maxWu maxBase
    hv hpre hbip143 hspent hbaseMin hbaseMax hwitLen hwitTot hwitSer hwitMax hweight hssLen hspkLen hssBase hsout

theorem verifyScriptRealCost_universal_bounds
    (tx : Tx) (nIn : Nat) (amount : Int64) (txdata : Option PrecomputedTxData)
    (scriptSig scriptPubKey : List UInt8) (witness : List (List UInt8))
    (flags : VerifyFlags) (c : Cost)
    (hv : validPrevoutHashes tx) (hpre : ValidPrecomputedHashes txdata) :
    CostDeltaLe (universalVerifyScriptCap tx nIn txdata witness flags) c
      (verifyScriptRealCost tx nIn amount txdata scriptSig scriptPubKey witness flags c).2 :=
  verifyScriptRealCost_universal_bounds_of_loop tightLoopPartitionProp_proved evalScriptLoopCost_pushOnly_summary
    tx nIn amount txdata scriptSig scriptPubKey witness flags c hv hpre

theorem verifyTxCost_universal_bounds (tx : Tx) (spent : List TxOut) (flags : VerifyFlags) (c : Cost)
    (hv : validPrevoutHashes tx) :
    CostDeltaLe (txCostCap universalVerifyScriptCap tx spent flags) c (verifyTxCost tx spent flags c).2 :=
  verifyTxCost_delta_le universalVerifyScriptCap
    (fun _ _ _ _ _ => rfl)
    (fun tx nIn amt txdata ss spk wit fl c' hv' hpre' =>
      verifyScriptRealCost_universal_bounds tx nIn amt txdata ss spk wit fl c' hv' hpre')
    tx spent flags c hv

theorem verifyBlockCost_universal_bounds (txs : List (Tx × List TxOut)) (flags : VerifyFlags) (c : Cost)
    (hv : ∀ p ∈ txs, validPrevoutHashes p.1) :
    CostDeltaLe (blockCostCap universalVerifyScriptCap txs flags) c (verifyBlockCost txs flags c).2 :=
  verifyBlockCost_delta_le universalVerifyScriptCap
    (fun _ _ _ _ _ => rfl)
    (fun tx nIn amt txdata ss spk wit fl c' hv' hpre' =>
      verifyScriptRealCost_universal_bounds tx nIn amt txdata ss spk wit fl c' hv' hpre')
    txs flags c hv

end ScriptCost
