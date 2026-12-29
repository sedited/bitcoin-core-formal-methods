import Cost
import ScriptCost.Core

namespace ScriptCost

open Bytes Sha256 ScriptNum Timelock SigHash Secp256k1 Verify SigOps Cost

def AllItemsLe520 (xs : List (List UInt8)) : Prop :=
  ∀ x ∈ xs, x.length ≤ 520

def StateWF (maxScLen : Nat) (st : EvalState) : Prop :=
  AllItemsLe520 st.stack ∧
  AllItemsLe520 st.altstack ∧
  st.pbegincodehash.length ≤ maxScLen

def ValidPrecomputedHashes (txdata : Option PrecomputedTxData) : Prop :=
  ∀ pre, txdata = some pre →
    pre.hashPrevouts.length = 32 ∧ pre.hashSequence.length = 32 ∧ pre.hashOutputs.length = 32

def bip143CacheReady (txdata : Option PrecomputedTxData) : Bool :=
  match txdata with
  | some pre => pre.bip143Ready
  | none => false

def singleOutHashBytes (tx : Tx) (nIn : Nat) : Nat :=
  match tx.vout[nIn]? with
  | some to_ => txOutSize to_ + 32
  | none => 0

def sighashPerCheckCap (tx : Tx) (nIn : Nat) (sv : SigVersion)
    (txdata : Option PrecomputedTxData) (maxScLen : Nat) : Nat :=
  match sv with
  | .base => txBaseSize tx + compactSizeLen maxScLen + maxScLen + 36
  | .witnessV0 =>
    let extraCap := if bip143CacheReady txdata then singleOutHashBytes tx nIn else txBaseSize tx + 96
    extraCap + 188 + compactSizeLen maxScLen + maxScLen
  | _ => txBaseSize tx + compactSizeLen maxScLen + maxScLen + 36

def tapSpentCap (txdata : Option PrecomputedTxData) (nIn : Nat) : Nat :=
  match txdata with
  | some pre =>
    match pre.spentOutputs[nIn]? with
    | some so => max 132 (40 + txOutSize so)
    | none => 132
  | none => 132

def tapSighashPerCheckCap (tx : Tx) (nIn : Nat) (txdata : Option PrecomputedTxData) : Nat :=
  176 + tapSpentCap txdata nIn + max 32 (singleOutHashBytes tx nIn)

def witnessTotalBytes (w : List (List UInt8)) : Nat :=
  w.foldl (fun acc x => acc + x.length) 0

def witnessProgramPeakCap (witness : List (List UInt8)) : Nat :=
  max (1003 * 544 + stackBytes witness) (2 * stackBytes witness + max 1632 (25 + witness.length))

def verifyScriptPeakCap (witness : List (List UInt8)) : Nat :=
  max 1090176 (witnessProgramPeakCap witness)

def stackPayloadBytes (s : List (List UInt8)) : Nat :=
  s.foldl (fun acc x => acc + x.length) 0

def statePeakCap (st : EvalState) : Nat :=
  if st.stack.length + st.altstack.length ≤ 1000 then 1003 * 544
  else max (1003 * 544) (stateAlloc st + max 1632 (25 + st.stack.length))

def stateStepExtra (st : EvalState) : Nat :=
  if st.stack.length + st.altstack.length ≤ 1000 then 0
  else st.stack.length

inductive OpCategory where
  | push
  | ripemd160
  | sha1
  | sha256
  | hash160
  | hash256
  | checksig
  | checkmultisig
  | rollPick
  | stackCopy
  | other
  deriving DecidableEq, Repr

def classifyOp (op : UInt8) : OpCategory :=
  let n := op.toNat
  if op ≤ 0x4e then .push
  else if n == 0xa6 then .ripemd160
  else if n == 0xa7 then .sha1
  else if n == 0xa8 then .sha256
  else if n == 0xa9 then .hash160
  else if n == 0xaa then .hash256
  else if n == 0xac || n == 0xad || n == 0xba then .checksig
  else if n == 0xae || n == 0xaf then .checkmultisig
  else if n == 0x79 || n == 0x7a then .rollPick
  else if n == 0x63 || n == 0x64 || n == 0x69 || n == 0x6b || n == 0x6c || n == 0x6e || n == 0x6f || n == 0x70 || n == 0x71 || n == 0x73 || n == 0x76 || n == 0x78 || n == 0x7d || n == 0x87 || n == 0x88 then .stackCopy
  else .other

structure OpPartition where
  pushBytes : Nat := 0
  pushOps : Nat := 0
  ripemd160Ops : Nat := 0
  sha1Ops : Nat := 0
  sha256Ops : Nat := 0
  hash160Ops : Nat := 0
  hash256Ops : Nat := 0
  checksigOps : Nat := 0
  checkmultisigOps : Nat := 0
  rollPickOps : Nat := 0
  stackCopyOps : Nat := 0
  otherOps : Nat := 0
  deriving DecidableEq, Repr

def OpPartition.zero : OpPartition := {}

def OpPartition.add (a b : OpPartition) : OpPartition :=
  { pushBytes := a.pushBytes + b.pushBytes
    pushOps := a.pushOps + b.pushOps
    ripemd160Ops := a.ripemd160Ops + b.ripemd160Ops
    sha1Ops := a.sha1Ops + b.sha1Ops
    sha256Ops := a.sha256Ops + b.sha256Ops
    hash160Ops := a.hash160Ops + b.hash160Ops
    hash256Ops := a.hash256Ops + b.hash256Ops
    checksigOps := a.checksigOps + b.checksigOps
    checkmultisigOps := a.checkmultisigOps + b.checkmultisigOps
    rollPickOps := a.rollPickOps + b.rollPickOps
    stackCopyOps := a.stackCopyOps + b.stackCopyOps
    otherOps := a.otherOps + b.otherOps }

def OpPartition.single (op : UInt8) (pushDataLen : Nat) : OpPartition :=
  match classifyOp op with
  | .push => { pushBytes := 1 + pushDataLen, pushOps := 1 }
  | .ripemd160 => { ripemd160Ops := 1 }
  | .sha1 => { sha1Ops := 1 }
  | .sha256 => { sha256Ops := 1 }
  | .hash160 => { hash160Ops := 1 }
  | .hash256 => { hash256Ops := 1 }
  | .checksig => { checksigOps := 1 }
  | .checkmultisig => { checkmultisigOps := 1 }
  | .rollPick => { rollPickOps := 1 }
  | .stackCopy => { stackCopyOps := 1 }
  | .other => { otherOps := 1 }

def OpPartition.totalBytes (p : OpPartition) : Nat :=
  p.pushBytes + p.ripemd160Ops + p.sha1Ops + p.sha256Ops + p.hash160Ops + p.hash256Ops +
  p.checksigOps + p.checkmultisigOps + p.rollPickOps + p.stackCopyOps + p.otherOps

def OpPartition.hashOps (p : OpPartition) : Nat :=
  p.ripemd160Ops + p.sha1Ops + p.sha256Ops + p.hash160Ops + p.hash256Ops

def OpPartition.sigOps (p : OpPartition) : Nat :=
  p.checksigOps + p.checkmultisigOps

structure LoopPartitionSummary (sv : SigVersion) (remLen maxScLen base : Nat)
    (tx : Tx) (nIn : Nat) (txdata : Option PrecomputedTxData)
    (st : EvalState) (c : Cost)
    (part : OpPartition) (ecdsaBudget tapWeightUsed : Nat)
    (res : Except ScriptError (EvalState × SigHashCache) × Cost) : Prop where
  bytes_le : part.totalBytes ≤ remLen
  steps_ge : c.steps ≤ res.2.steps
  sha256Bytes_ge : c.sha256Bytes ≤ res.2.sha256Bytes
  sha256Calls_ge : c.sha256Calls ≤ res.2.sha256Calls
  ripemd160Bytes_ge : c.ripemd160Bytes ≤ res.2.ripemd160Bytes
  ripemd160Calls_ge : c.ripemd160Calls ≤ res.2.ripemd160Calls
  sha1Bytes_ge : c.sha1Bytes ≤ res.2.sha1Bytes
  sha1Calls_ge : c.sha1Calls ≤ res.2.sha1Calls
  ecdsaChecks_ge : c.ecdsaChecks ≤ res.2.ecdsaChecks
  schnorrChecks_ge : c.schnorrChecks ≤ res.2.schnorrChecks
  findAndDeleteBytes_ge : c.findAndDeleteBytes ≤ res.2.findAndDeleteBytes
  stackCopyBytes_ge : c.stackCopyBytes ≤ res.2.stackCopyBytes
  tapTweaks_eq : res.2.tapTweaks = c.tapTweaks
  pubkeyParses_eq : res.2.pubkeyParses + c.ecdsaChecks + c.schnorrChecks =
    c.pubkeyParses + res.2.ecdsaChecks + res.2.schnorrChecks
  peakAlloc_le : res.2.peakAllocBytes ≤ max c.peakAllocBytes (base + statePeakCap st)
  post_state :
    match res.1 with
    | .error _ => res.2.curAllocBytes = base
    | .ok (stEnd, _) =>
      res.2.curAllocBytes = base + stateAlloc stEnd ∧
      StateWF maxScLen stEnd ∧
      (sv ≠ .tapscript → st.nOpCount ≤ stEnd.nOpCount ∧ stEnd.nOpCount ≤ 201) ∧
      (sv = .tapscript → stEnd.execdata.validationWeightLeft.toNat / 50 ≤ st.execdata.validationWeightLeft.toNat / 50) ∧
      (st.stack.length + st.altstack.length ≤ 1000 → stEnd.stack.length + stEnd.altstack.length ≤ 1000)
  tap_no_ecdsa : sv = .tapscript → res.2.ecdsaChecks = c.ecdsaChecks
  tap_no_fad : sv = .tapscript → res.2.findAndDeleteBytes = c.findAndDeleteBytes
  pre_no_schnorr : sv = .base ∨ sv = .witnessV0 → res.2.schnorrChecks = c.schnorrChecks
  w0_no_fad : sv = .witnessV0 → res.2.findAndDeleteBytes = c.findAndDeleteBytes
  ripemd160Calls_le : res.2.ripemd160Calls ≤ c.ripemd160Calls + part.ripemd160Ops + part.hash160Ops
  ripemd160Bytes_le : res.2.ripemd160Bytes ≤ c.ripemd160Bytes + part.ripemd160Ops * 520 + part.hash160Ops * 32
  sha1Calls_le : res.2.sha1Calls ≤ c.sha1Calls + part.sha1Ops
  sha1Bytes_le : res.2.sha1Bytes ≤ c.sha1Bytes + part.sha1Ops * 520
  stackCopyBytes_le :
    res.2.stackCopyBytes ≤ c.stackCopyBytes + stateStepExtra st + part.pushBytes +
      part.rollPickOps * 1520 + part.stackCopyOps * 1560
  tap_schnorr_le_ops : sv = .tapscript → res.2.schnorrChecks ≤ c.schnorrChecks + part.checksigOps
  tap_schnorr_le_weight : sv = .tapscript → res.2.schnorrChecks ≤ c.schnorrChecks + tapWeightUsed
  tap_weight_le : sv = .tapscript → tapWeightUsed ≤ st.execdata.validationWeightLeft.toNat / 50
  tap_weight_le_ops : sv = .tapscript → tapWeightUsed ≤ part.checksigOps
  tap_sha256Calls_le : sv = .tapscript →
    res.2.sha256Calls ≤ c.sha256Calls + part.sha256Ops + part.hash160Ops + 2 * part.hash256Ops + 2 * tapWeightUsed
  tap_sha256Bytes_le : sv = .tapscript →
    res.2.sha256Bytes ≤ c.sha256Bytes + part.sha256Ops * 520 + part.hash160Ops * 520 + part.hash256Ops * 552 +
      tapWeightUsed * tapSighashPerCheckCap tx nIn txdata
  tap_steps_le : sv = .tapscript →
    res.2.steps ≤ c.steps + part.totalBytes + part.otherOps
  pre_opcount_simplex : sv ≠ .tapscript →
    part.hashOps + part.rollPickOps + part.stackCopyOps + ecdsaBudget ≤ 201 - st.nOpCount
  pre_ecdsa_le : sv ≠ .tapscript → res.2.ecdsaChecks ≤ c.ecdsaChecks + ecdsaBudget
  pre_ecdsa_le_stack : sv ≠ .tapscript → ecdsaBudget ≤ st.stack.length + 4 * remLen
  pre_sha256Calls_le : sv ≠ .tapscript →
    res.2.sha256Calls ≤ c.sha256Calls + part.sha256Ops + part.hash160Ops + 2 * part.hash256Ops +
      ecdsaBudget * (if sv == .witnessV0 then (if bip143CacheReady txdata then 4 else 8) else 2)
  pre_sha256Bytes_le : sv ≠ .tapscript →
    res.2.sha256Bytes ≤ c.sha256Bytes + part.sha256Ops * 520 + part.hash160Ops * 520 + part.hash256Ops * 552 +
      ecdsaBudget * sighashPerCheckCap tx nIn sv txdata maxScLen
  pre_fad_le : sv ≠ .tapscript →
    res.2.findAndDeleteBytes ≤ c.findAndDeleteBytes + ecdsaBudget * (if sv == .base then maxScLen else 0)
  pre_steps_le : sv ≠ .tapscript →
    res.2.steps ≤ c.steps + part.totalBytes + ecdsaBudget + part.otherOps

abbrev LoopPartitionProp : Prop :=
  ∀ (rem : List UInt8) (st : EvalState) (flags : VerifyFlags)
    (tx : Tx) (nIn : Nat) (amount : Int64) (txdata : Option PrecomputedTxData)
    (sv : SigVersion) (shc : SigHashCache) (c : Cost) (base maxScLen : Nat),
    validPrevoutHashes tx →
    ValidPrecomputedHashes txdata →
    (sv = .base ∨ sv = .witnessV0 ∨ sv = .tapscript) →
    StateWF maxScLen st →
    rem.length ≤ maxScLen →
    (sv ≠ .tapscript → st.nOpCount ≤ 201) →
    c.curAllocBytes = base + stateAlloc st →
    ∃ (part : OpPartition) (ecdsaBudget tapWeightUsed : Nat),
      LoopPartitionSummary sv rem.length maxScLen base tx nIn txdata st c part ecdsaBudget tapWeightUsed
        (evalScriptLoopCost rem st flags (realCostChecker tx nIn amount txdata) sv shc c)

abbrev PushOnlyLoopProp : Prop :=
  ∀ (rem : List UInt8) (st : EvalState) (flags : VerifyFlags)
    (tx : Tx) (nIn : Nat) (amount : Int64) (txdata : Option PrecomputedTxData)
    (shc : SigHashCache) (c : Cost) (base maxScLen : Nat),
    validPrevoutHashes tx →
    ValidPrecomputedHashes txdata →
    isPushOnly rem = true →
    StateWF maxScLen st →
    rem.length ≤ maxScLen →
    st.nOpCount ≤ 201 →
    c.curAllocBytes = base + stateAlloc st →
    let res := evalScriptLoopCost rem st flags (realCostChecker tx nIn amount txdata) .base shc c
    let c' := res.2
    c'.steps ≤ c.steps + rem.length ∧
    c'.stackCopyBytes ≤ c.stackCopyBytes + rem.length ∧
    c'.sha256Bytes = c.sha256Bytes ∧
    c'.sha256Calls = c.sha256Calls ∧
    c'.ripemd160Bytes = c.ripemd160Bytes ∧
    c'.ripemd160Calls = c.ripemd160Calls ∧
    c'.sha1Bytes = c.sha1Bytes ∧
    c'.sha1Calls = c.sha1Calls ∧
    c'.ecdsaChecks = c.ecdsaChecks ∧
    c'.schnorrChecks = c.schnorrChecks ∧
    c'.tapTweaks = c.tapTweaks ∧
    c'.pubkeyParses = c.pubkeyParses ∧
    c'.findAndDeleteBytes = c.findAndDeleteBytes ∧
    c'.peakAllocBytes ≤ max c.peakAllocBytes (base + statePeakCap st) ∧
    match res.1 with
    | .error _ => c'.curAllocBytes = base
    | .ok (stEnd, _) =>
      c'.curAllocBytes = base + stateAlloc stEnd ∧
      StateWF maxScLen stEnd ∧
      stEnd.nOpCount = st.nOpCount ∧
      (st.stack.length + st.altstack.length ≤ 1000 → stEnd.stack.length + stEnd.altstack.length ≤ 1000)

end ScriptCost
