import Common.Bytes
import Ripemd160Sha1

namespace SigHash

open Bytes Sha256

structure OutPoint where
  hash : List UInt8
  n : UInt32
  deriving DecidableEq, Repr

structure TxIn where
  prevout : OutPoint
  scriptSig : List UInt8
  nSequence : UInt32
  scriptWitness : List (List UInt8)
  deriving DecidableEq, Repr

structure TxOut where
  nValue : Int64
  scriptPubKey : List UInt8
  deriving DecidableEq, Repr

structure Tx where
  version : UInt32
  vin : List TxIn
  vout : List TxOut
  nLockTime : UInt32
  deriving DecidableEq, Repr

inductive SigVersion where
  | base
  | witnessV0
  | taproot
  | tapscript
  deriving DecidableEq, Repr

inductive MissingDataBehavior where
  | assertFail
  | fail
  deriving DecidableEq, Repr

structure ExecData where
  tapleafHashInit : Bool := false
  tapleafHash : List UInt8 := List.replicate 32 0
  codeseparatorPosInit : Bool := false
  codeseparatorPos : UInt32 := 0xffffffff
  annexInit : Bool := false
  annexPresent : Bool := false
  annexHash : List UInt8 := List.replicate 32 0
  validationWeightLeftInit : Bool := false
  validationWeightLeft : Int := 0
  outputHash : Option (List UInt8) := none
  deriving DecidableEq, Repr

def uint256One : List UInt8 := 1 :: List.replicate 31 0

def serOutPoint (op : OutPoint) : List UInt8 :=
  op.hash ++ le32bytes op.n

def serTxOut (o : TxOut) : List UInt8 :=
  le64bytes o.nValue.toUInt64 ++ serBytes o.scriptPubKey

def nullTxOutBytes : List UInt8 :=
  le64bytes (Int64.ofInt (-1)).toUInt64 ++ serBytes []

def countCodeSepAux (s : List UInt8) (acc : Nat) : Nat :=
  match h : getScriptOp s with
  | .err _ => acc
  | .ok op _ rest =>
    have _ := getScriptOp_rest_lt h
    countCodeSepAux rest (if op == 0xab then acc + 1 else acc)
termination_by s.length

def stripCodeSepAux (s : List UInt8) (acc : List UInt8) : List UInt8 :=
  match h : getScriptOp s with
  | .err rest => acc ++ s.take (s.length - rest.length)
  | .ok op _ rest =>
    have _ := getScriptOp_rest_lt h
    if op == 0xab then
      stripCodeSepAux rest acc
    else
      stripCodeSepAux rest (acc ++ s.take (s.length - rest.length))
termination_by s.length

def serializeScriptCode (scriptCode : List UInt8) : List UInt8 :=
  let nSep := countCodeSepAux scriptCode 0
  compactSize (scriptCode.length - nSep) ++ stripCodeSepAux scriptCode []

def getPrevoutsBytes (tx : Tx) : List UInt8 :=
  tx.vin.foldl (fun acc ti => acc ++ serOutPoint ti.prevout) []

def getSequencesBytes (tx : Tx) : List UInt8 :=
  tx.vin.foldl (fun acc ti => acc ++ le32bytes ti.nSequence) []

def getOutputsBytes (tx : Tx) : List UInt8 :=
  tx.vout.foldl (fun acc to_ => acc ++ serTxOut to_) []

def getSpentAmountsBytes (spent : List TxOut) : List UInt8 :=
  spent.foldl (fun acc o => acc ++ le64bytes o.nValue.toUInt64) []

def getSpentScriptsBytes (spent : List TxOut) : List UInt8 :=
  spent.foldl (fun acc o => acc ++ serBytes o.scriptPubKey) []

structure PrecomputedTxData where
  prevoutsSingleHash : List UInt8 := zero32
  sequencesSingleHash : List UInt8 := zero32
  outputsSingleHash : List UInt8 := zero32
  spentAmountsSingleHash : List UInt8 := zero32
  spentScriptsSingleHash : List UInt8 := zero32
  bip341Ready : Bool := false
  hashPrevouts : List UInt8 := zero32
  hashSequence : List UInt8 := zero32
  hashOutputs : List UInt8 := zero32
  bip143Ready : Bool := false
  spentOutputs : List TxOut := []
  spentOutputsReady : Bool := false
  deriving DecidableEq, Repr

def precompFlags (tx : Tx) (spent : List TxOut) (force : Bool) : Bool × Bool :=
  let spentReady := !spent.isEmpty && spent.length == tx.vin.length
  Id.run do
    let mut u143 := force
    let mut u341 := force
    for i in [0:tx.vin.length] do
      if u143 && u341 then break
      match tx.vin[i]? with
      | none => pure ()
      | some ti =>
        if !ti.scriptWitness.isEmpty then
          let isTap :=
            match spent[i]? with
            | some so => spentReady && so.scriptPubKey.length == 34 && so.scriptPubKey.getD 0 0 == 0x51
            | none => false
          if isTap then u341 := true else u143 := true
    return (u143, u341)

def PrecomputedTxData.init (tx : Tx) (spent : List TxOut) (force : Bool := false) : PrecomputedTxData :=
  let spentReady := !spent.isEmpty && spent.length == tx.vin.length
  let fl := precompFlags tx spent force
  let uses143 := fl.1
  let uses341 := fl.2
  let prevSingle := if uses143 || uses341 then sha256 (getPrevoutsBytes tx) else zero32
  let seqSingle := if uses143 || uses341 then sha256 (getSequencesBytes tx) else zero32
  let outSingle := if uses143 || uses341 then sha256 (getOutputsBytes tx) else zero32
  let hp := if uses143 then sha256 prevSingle else zero32
  let hs := if uses143 then sha256 seqSingle else zero32
  let ho := if uses143 then sha256 outSingle else zero32
  let b341 := uses341 && spentReady
  let saSingle := if b341 then sha256 (getSpentAmountsBytes spent) else zero32
  let ssSingle := if b341 then sha256 (getSpentScriptsBytes spent) else zero32
  { prevoutsSingleHash := prevSingle
    sequencesSingleHash := seqSingle
    outputsSingleHash := outSingle
    spentAmountsSingleHash := saSingle
    spentScriptsSingleHash := ssSingle
    bip341Ready := b341
    hashPrevouts := hp
    hashSequence := hs
    hashOutputs := ho
    bip143Ready := uses143
    spentOutputs := spent
    spentOutputsReady := spentReady }

def isAnyoneCanPay (h : Int32) : Bool := (h.toUInt32 &&& 0x80) != 0
def isHashSingle (h : Int32) : Bool := (h.toUInt32 &&& 0x1f) == 3
def isHashNone (h : Int32) : Bool := (h.toUInt32 &&& 0x1f) == 2

def legacyPreimageBody (scriptCode : List UInt8) (tx : Tx) (nIn : Nat) (h : Int32) : List UInt8 :=
  let acp := isAnyoneCanPay h
  let hs := isHashSingle h
  let hn := isHashNone h
  let nInputs := if acp then 1 else tx.vin.length
  let serIn (i : Nat) : List UInt8 :=
    let idx := if acp then nIn else i
    match tx.vin[idx]? with
    | none => []
    | some ti =>
      let prev := serOutPoint ti.prevout
      let sc := if idx != nIn then serBytes [] else serializeScriptCode scriptCode
      let seq := if idx != nIn && (hs || hn) then le32bytes 0 else le32bytes ti.nSequence
      prev ++ sc ++ seq
  let inputsBytes := (List.range nInputs).foldl (fun acc i => acc ++ serIn i) []
  let nOutputs := if hn then 0 else if hs then nIn + 1 else tx.vout.length
  let serOut (o : Nat) : List UInt8 :=
    if hs && o != nIn then nullTxOutBytes
    else
      match tx.vout[o]? with
      | none => nullTxOutBytes
      | some to_ => serTxOut to_
  let outputsBytes := (List.range nOutputs).foldl (fun acc o => acc ++ serOut o) []
  le32bytes tx.version ++
  compactSize nInputs ++ inputsBytes ++
  compactSize nOutputs ++ outputsBytes ++
  le32bytes tx.nLockTime

def bip143PreimageBody (scriptCode : List UInt8) (tx : Tx) (nIn : Nat) (h : Int32)
    (amount : Int64) (cache : Option PrecomputedTxData) : List UInt8 :=
  let acp := isAnyoneCanPay h
  let hs := isHashSingle h
  let hn := isHashNone h
  let cacheReady := match cache with | some c => c.bip143Ready | none => false
  let hp :=
    if !acp then
      match cache with
      | some c => if cacheReady then c.hashPrevouts else hash256 (getPrevoutsBytes tx)
      | none => hash256 (getPrevoutsBytes tx)
    else zero32
  let hseq :=
    if !acp && !hs && !hn then
      match cache with
      | some c => if cacheReady then c.hashSequence else hash256 (getSequencesBytes tx)
      | none => hash256 (getSequencesBytes tx)
    else zero32
  let ho :=
    if !hs && !hn then
      match cache with
      | some c => if cacheReady then c.hashOutputs else hash256 (getOutputsBytes tx)
      | none => hash256 (getOutputsBytes tx)
    else if hs && nIn < tx.vout.length then
      match tx.vout[nIn]? with
      | some to_ => hash256 (serTxOut to_)
      | none => zero32
    else zero32
  let (prevBytes, seqBytes) :=
    match tx.vin[nIn]? with
    | some ti => (serOutPoint ti.prevout, le32bytes ti.nSequence)
    | none => (zero32 ++ le32bytes 0, le32bytes 0)
  le32bytes tx.version ++ hp ++ hseq ++ prevBytes ++ serBytes scriptCode ++
  le64bytes amount.toUInt64 ++ seqBytes ++ ho ++ le32bytes tx.nLockTime

def preimageBody (scriptCode : List UInt8) (tx : Tx) (nIn : Nat) (h : Int32)
    (amount : Int64) (sv : SigVersion) (cache : Option PrecomputedTxData := none) : List UInt8 :=
  match sv with
  | .witnessV0 => bip143PreimageBody scriptCode tx nIn h amount cache
  | _ => legacyPreimageBody scriptCode tx nIn h

def signatureHashUncached (scriptCode : List UInt8) (tx : Tx) (nIn : Nat) (h : Int32)
    (amount : Int64) (sv : SigVersion) (cache : Option PrecomputedTxData := none) : List UInt8 :=
  if sv != .witnessV0 && isHashSingle h && nIn ≥ tx.vout.length then
    uint256One
  else
    hash256 (preimageBody scriptCode tx nIn h amount sv cache ++ le32bytes h.toUInt32)

def cacheIndex (h : Int32) : Fin 6 :=
  let a := if isAnyoneCanPay h then 3 else 0
  let b := if isHashSingle h then 2 else if isHashNone h then 1 else 0
  ⟨a + b, by
    have ha : a = 0 ∨ a = 3 := by dsimp [a]; split <;> simp
    have hb : b = 0 ∨ b = 1 ∨ b = 2 := by dsimp [b]; split <;> (try split) <;> simp
    omega⟩

structure SigHashCache where
  entries : Fin 6 → Option (List UInt8 × HashWriter)

def SigHashCache.empty : SigHashCache := ⟨fun _ => none⟩

def SigHashCache.load (c : SigHashCache) (h : Int32) (scriptCode : List UInt8) : Option HashWriter :=
  match c.entries (cacheIndex h) with
  | some (sc, hw) => if sc == scriptCode then some hw else none
  | none => none

def SigHashCache.store (c : SigHashCache) (h : Int32) (scriptCode : List UInt8) (hw : HashWriter) : SigHashCache :=
  let idx := cacheIndex h
  ⟨fun i => if i == idx then some (scriptCode, hw) else c.entries i⟩

def signatureHashCached (scriptCode : List UInt8) (tx : Tx) (nIn : Nat) (h : Int32)
    (amount : Int64) (sv : SigVersion) (cache : Option PrecomputedTxData) (shc : SigHashCache) :
    List UInt8 × SigHashCache :=
  if sv != .witnessV0 && isHashSingle h && nIn ≥ tx.vout.length then
    (uint256One, shc)
  else
    match shc.load h scriptCode with
    | some hw => ((hw.write (le32bytes h.toUInt32)).getHash, shc)
    | none =>
      let body := preimageBody scriptCode tx nIn h amount sv cache
      let hw := HashWriter.empty.write body
      let shc' := shc.store h scriptCode hw
      ((hw.write (le32bytes h.toUInt32)).getHash, shc')

def computeTapleafHash (leafVersion : UInt8) (script : List UInt8) : List UInt8 :=
  taggedHash "TapLeaf" (leafVersion :: serBytes script)

def computeTapbranchHash (a b : List UInt8) : List UInt8 :=
  taggedHash "TapBranch" (if lexLt a b then a ++ b else b ++ a)

def computeTaprootMerkleRoot (control : List UInt8) (tapleafHash : List UInt8) : List UInt8 :=
  let pathLen := (control.length - 33) / 32
  (List.range pathLen).foldl
    (fun k i => computeTapbranchHash k ((control.drop (33 + 32 * i)).take 32))
    tapleafHash

def isValidSchnorrHashType (ht : UInt8) : Bool :=
  ht ≤ 0x03 || (ht ≥ 0x81 && ht ≤ 0x83)

def signatureHashSchnorrWith (ss0 : HashWriter) (execdata : ExecData) (tx : Tx) (inPos : Nat)
    (hashType : UInt8) (sv : SigVersion) (cache : PrecomputedTxData) : Option (List UInt8 × ExecData) :=
  let extFlag : Option UInt8 :=
    match sv with
    | .taproot => some 0
    | .tapscript => some 1
    | _ => none
  match extFlag with
  | none => none
  | some ef =>
    if !(cache.bip341Ready && cache.spentOutputsReady) then none
    else if !isValidSchnorrHashType hashType then none
    else if inPos ≥ tx.vin.length then none
    else
      let outputType : UInt8 := if hashType == 0 then 1 else hashType &&& 3
      let inputType : UInt8 := hashType &&& 0x80
      let ss1 := ss0.write ([0x00, hashType] ++ le32bytes tx.version ++ le32bytes tx.nLockTime)
      let ss2 :=
        if inputType != 0x80 then
          ss1.write (cache.prevoutsSingleHash ++ cache.spentAmountsSingleHash ++
                     cache.spentScriptsSingleHash ++ cache.sequencesSingleHash)
        else ss1
      let ss3 := if outputType == 1 then ss2.write cache.outputsSingleHash else ss2
      let haveAnnex := execdata.annexPresent
      let spendType : UInt8 := (ef <<< 1) + (if haveAnnex then 1 else 0)
      let ss4 := ss3.write [spendType]
      let ss5 :=
        if inputType == 0x80 then
          match tx.vin[inPos]?, cache.spentOutputs[inPos]? with
          | some ti, some so =>
            ss4.write (serOutPoint ti.prevout ++ serTxOut so ++ le32bytes ti.nSequence)
          | _, _ => ss4
        else
          ss4.write (le32bytes (UInt32.ofNat inPos))
      let ss6 := if haveAnnex then ss5.write execdata.annexHash else ss5
      let outRes : Option (HashWriter × ExecData) :=
        if outputType == 3 then
          if inPos ≥ tx.vout.length then none
          else
            match execdata.outputHash with
            | some oh => some (ss6.write oh, execdata)
            | none =>
              match tx.vout[inPos]? with
              | none => none
              | some to_ =>
                let oh := sha256 (serTxOut to_)
                some (ss6.write oh, { execdata with outputHash := some oh })
        else
          some (ss6, execdata)
      match outRes with
      | none => none
      | some (ss7, execdata') =>
        let ss8 :=
          match sv with
          | .tapscript => ss7.write (execdata'.tapleafHash ++ [0x00] ++ le32bytes execdata'.codeseparatorPos)
          | _ => ss7
        some (ss8.getSha256, execdata')

def signatureHashSchnorr (execdata : ExecData) (tx : Tx) (inPos : Nat) (hashType : UInt8)
    (sv : SigVersion) (cache : PrecomputedTxData) : Option (List UInt8 × ExecData) :=
  signatureHashSchnorrWith (HashWriter.tagged "TapSighash") execdata tx inPos hashType sv cache

inductive SchnorrParseRes where
  | ok (sig64 : List UInt8) (hashType : UInt8)
  | badSize
  | badHashType
  deriving DecidableEq, Repr

def parseSchnorrSig (sig : List UInt8) : SchnorrParseRes :=
  if sig.length == 64 then .ok sig 0x00
  else if sig.length == 65 then
    let ht := sig.getD 64 0
    if ht == 0x00 then .badHashType
    else .ok (sig.take 64) ht
  else .badSize

theorem cacheIndex_flags_eq {h1 h2 : Int32} (h : cacheIndex h1 = cacheIndex h2) :
    isAnyoneCanPay h1 = isAnyoneCanPay h2 ∧
    isHashSingle h1 = isHashSingle h2 ∧
    isHashNone h1 = isHashNone h2 := by
  have hv : (cacheIndex h1).val = (cacheIndex h2).val := congrArg Fin.val h
  unfold cacheIndex at hv
  simp only at hv
  have hmut1 : ¬ (isHashSingle h1 = true ∧ isHashNone h1 = true) := by
    intro ⟨hs, hn⟩
    unfold isHashSingle at hs
    unfold isHashNone at hn
    have h1s : (h1.toUInt32 &&& 0x1f) = 3 := by simpa using hs
    have h1n : (h1.toUInt32 &&& 0x1f) = 2 := by simpa using hn
    rw [h1s] at h1n; cases h1n
  have hmut2 : ¬ (isHashSingle h2 = true ∧ isHashNone h2 = true) := by
    intro ⟨hs, hn⟩
    unfold isHashSingle at hs
    unfold isHashNone at hn
    have h2s : (h2.toUInt32 &&& 0x1f) = 3 := by simpa using hs
    have h2n : (h2.toUInt32 &&& 0x1f) = 2 := by simpa using hn
    rw [h2s] at h2n; cases h2n
  cases ha1 : isAnyoneCanPay h1 <;> cases hs1 : isHashSingle h1 <;> cases hn1 : isHashNone h1 <;>
  cases ha2 : isAnyoneCanPay h2 <;> cases hs2 : isHashSingle h2 <;> cases hn2 : isHashNone h2 <;>
  simp_all

theorem preimageBody_eq_of_cacheIndex {sc : List UInt8} {tx : Tx} {nIn : Nat}
    {h1 h2 : Int32} {amount : Int64} {sv : SigVersion} {cache : Option PrecomputedTxData}
    (hidx : cacheIndex h1 = cacheIndex h2) :
    preimageBody sc tx nIn h1 amount sv cache = preimageBody sc tx nIn h2 amount sv cache := by
  rcases cacheIndex_flags_eq hidx with ⟨ha, hs, hn⟩
  cases sv <;> simp [preimageBody, legacyPreimageBody, bip143PreimageBody, ha, hs, hn]

def SigHashCache.Valid (shc : SigHashCache) (tx : Tx) (nIn : Nat) (amount : Int64)
    (sv : SigVersion) (cache : Option PrecomputedTxData) : Prop :=
  ∀ (i : Fin 6) (sc : List UInt8) (hw : HashWriter),
    shc.entries i = some (sc, hw) →
    ∀ (h : Int32), cacheIndex h = i → hw.Valid (preimageBody sc tx nIn h amount sv cache)

theorem SigHashCache.empty_valid (tx : Tx) (nIn : Nat) (amount : Int64)
    (sv : SigVersion) (cache : Option PrecomputedTxData) :
    SigHashCache.empty.Valid tx nIn amount sv cache := by
  intro i sc hw hemp
  simp [SigHashCache.empty] at hemp

theorem SigHashCache.store_valid {shc : SigHashCache} {tx : Tx} {nIn : Nat} {amount : Int64}
    {sv : SigVersion} {cache : Option PrecomputedTxData}
    (hv : shc.Valid tx nIn amount sv cache)
    (h0 : Int32) (sc0 : List UInt8) (hw0 : HashWriter)
    (hhw : hw0.Valid (preimageBody sc0 tx nIn h0 amount sv cache)) :
    (shc.store h0 sc0 hw0).Valid tx nIn amount sv cache := by
  intro i sc hw hent h hidx
  unfold store at hent
  simp only at hent
  split at hent
  · next heq =>
    have hi : i = cacheIndex h0 := by simpa using heq
    cases hent
    have hidx0 : cacheIndex h0 = cacheIndex h := by rw [← hi, ← hidx]
    rw [← preimageBody_eq_of_cacheIndex hidx0]
    exact hhw
  · exact hv i sc hw hent h hidx

theorem signatureHashCached_equiv (sc : List UInt8) (tx : Tx) (nIn : Nat) (h : Int32)
    (amount : Int64) (sv : SigVersion) (cache : Option PrecomputedTxData) (shc : SigHashCache)
    (hv : shc.Valid tx nIn amount sv cache) :
    (signatureHashCached sc tx nIn h amount sv cache shc).1 =
      signatureHashUncached sc tx nIn h amount sv cache ∧
    (signatureHashCached sc tx nIn h amount sv cache shc).2.Valid tx nIn amount sv cache := by
  unfold signatureHashCached signatureHashUncached
  split
  · exact ⟨rfl, hv⟩
  · cases hload : shc.load h sc with
    | some hw =>
      simp only
      unfold SigHashCache.load at hload
      cases hent : shc.entries (cacheIndex h) with
      | none => simp [hent] at hload
      | some p =>
        simp only [hent] at hload
        split at hload
        · next hsc =>
          cases hload
          have hscEq : p.1 = sc := by simpa using hsc
          have hhwValid := hv (cacheIndex h) p.1 p.2 hent h rfl
          rw [hscEq] at hhwValid
          have hw2 := HashWriter.write_valid hhwValid (le32bytes h.toUInt32)
          exact ⟨HashWriter.getHash_valid hw2, hv⟩
        · cases hload
    | none =>
      simp only
      have hbody := HashWriter.write_valid HashWriter.empty_valid (preimageBody sc tx nIn h amount sv cache)
      simp only [List.nil_append] at hbody
      have hfull := HashWriter.write_valid hbody (le32bytes h.toUInt32)
      refine ⟨HashWriter.getHash_valid hfull, ?_⟩
      exact SigHashCache.store_valid hv h sc _ hbody

def runCachedSeq (tx : Tx) (nIn : Nat) (amount : Int64) (sv : SigVersion)
    (cache : Option PrecomputedTxData) (shc : SigHashCache) :
    List (List UInt8 × Int32) → List (List UInt8)
  | [] => []
  | (sc, h) :: rest =>
    let (d, shc') := signatureHashCached sc tx nIn h amount sv cache shc
    d :: runCachedSeq tx nIn amount sv cache shc' rest

def runUncachedSeq (tx : Tx) (nIn : Nat) (amount : Int64) (sv : SigVersion)
    (cache : Option PrecomputedTxData) : List (List UInt8 × Int32) → List (List UInt8)
  | [] => []
  | (sc, h) :: rest =>
    signatureHashUncached sc tx nIn h amount sv cache :: runUncachedSeq tx nIn amount sv cache rest

theorem sigHashCache_seq_equiv (tx : Tx) (nIn : Nat) (amount : Int64) (sv : SigVersion)
    (cache : Option PrecomputedTxData) (shc : SigHashCache)
    (hv : shc.Valid tx nIn amount sv cache) (qs : List (List UInt8 × Int32)) :
    runCachedSeq tx nIn amount sv cache shc qs = runUncachedSeq tx nIn amount sv cache qs := by
  induction qs generalizing shc with
  | nil => rfl
  | cons q rest ih =>
    rcases q with ⟨sc, h⟩
    simp only [runCachedSeq, runUncachedSeq]
    have ⟨hd, hv'⟩ := signatureHashCached_equiv sc tx nIn h amount sv cache shc hv
    rw [hd, ih _ hv']

theorem sigHashCache_from_empty_seq_equiv (tx : Tx) (nIn : Nat) (amount : Int64) (sv : SigVersion)
    (cache : Option PrecomputedTxData) (qs : List (List UInt8 × Int32)) :
    runCachedSeq tx nIn amount sv cache SigHashCache.empty qs =
      runUncachedSeq tx nIn amount sv cache qs :=
  sigHashCache_seq_equiv tx nIn amount sv cache SigHashCache.empty
    (SigHashCache.empty_valid tx nIn amount sv cache) qs

theorem bip143_precomputed_equiv (sc : List UInt8) (tx : Tx) (nIn : Nat) (h : Int32)
    (amount : Int64) (spent : List TxOut) (force : Bool) :
    signatureHashUncached sc tx nIn h amount .witnessV0 (some (PrecomputedTxData.init tx spent force)) =
      signatureHashUncached sc tx nIn h amount .witnessV0 none := by
  unfold signatureHashUncached preimageBody bip143PreimageBody
  simp only [bne_self_eq_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  unfold PrecomputedTxData.init
  dsimp only
  by_cases hfl : (precompFlags tx spent force).1 = true
  · simp [hfl, hash256]
  · simp [hfl, hash256]

theorem legacy_sighash_single_oob (sc : List UInt8) (tx : Tx) (nIn : Nat) (h : Int32)
    (amount : Int64) (sv : SigVersion) (cache : Option PrecomputedTxData)
    (hsv : sv ≠ .witnessV0) (hsingle : isHashSingle h = true) (hoob : nIn ≥ tx.vout.length) :
    signatureHashUncached sc tx nIn h amount sv cache = uint256One := by
  unfold signatureHashUncached
  have hne : (sv != .witnessV0) = true := by simp [bne, hsv]
  simp [hne, hsingle, hoob]

theorem schnorr_sighash_single_oob_with (ss0 : HashWriter) (execdata : ExecData) (tx : Tx) (inPos : Nat)
    (hashType : UInt8) (sv : SigVersion) (cache : PrecomputedTxData)
    (hht : hashType = 0x03 ∨ hashType = 0x83) (hoob : inPos ≥ tx.vout.length) :
    signatureHashSchnorrWith ss0 execdata tx inPos hashType sv cache = none := by
  unfold signatureHashSchnorrWith
  cases sv with
  | base => rfl
  | witnessV0 => rfl
  | taproot =>
    dsimp only
    by_cases h1 : (!(cache.bip341Ready && cache.spentOutputsReady)) = true
    · simp [h1]
    · simp only [h1]
      by_cases h2 : (!isValidSchnorrHashType hashType) = true
      · simp [h2]
      · simp only [h2]
        by_cases h3 : inPos ≥ tx.vin.length
        · simp [h3]
        · simp only [h3, ↓reduceIte]
          rcases hht with rfl | rfl <;>
          simp only [show ((0x03 : UInt8) == 0) = false by decide,
            show ((0x83 : UInt8) == 0) = false by decide,
            show ((0x03 : UInt8) &&& 3) = 3 by decide,
            show ((0x83 : UInt8) &&& 3) = 3 by decide,
            beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, hoob]
  | tapscript =>
    dsimp only
    by_cases h1 : (!(cache.bip341Ready && cache.spentOutputsReady)) = true
    · simp [h1]
    · simp only [h1]
      by_cases h2 : (!isValidSchnorrHashType hashType) = true
      · simp [h2]
      · simp only [h2]
        by_cases h3 : inPos ≥ tx.vin.length
        · simp [h3]
        · simp only [h3, ↓reduceIte]
          rcases hht with rfl | rfl <;>
          simp only [show ((0x03 : UInt8) == 0) = false by decide,
            show ((0x83 : UInt8) == 0) = false by decide,
            show ((0x03 : UInt8) &&& 3) = 3 by decide,
            show ((0x83 : UInt8) &&& 3) = 3 by decide,
            beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, hoob]

theorem schnorr_sighash_single_oob (execdata : ExecData) (tx : Tx) (inPos : Nat)
    (hashType : UInt8) (sv : SigVersion) (cache : PrecomputedTxData)
    (hht : hashType = 0x03 ∨ hashType = 0x83) (hoob : inPos ≥ tx.vout.length) :
    signatureHashSchnorr execdata tx inPos hashType sv cache = none :=
  schnorr_sighash_single_oob_with (HashWriter.tagged "TapSighash") execdata tx inPos hashType sv cache hht hoob

theorem schnorr_output_hash_cache_equiv_with (ss0 : HashWriter) (execdata : ExecData) (tx : Tx) (inPos : Nat)
    (hashType : UInt8) (sv : SigVersion) (cache : PrecomputedTxData)
    (hvalid : ∀ oh, execdata.outputHash = some oh →
      ∃ to_, tx.vout[inPos]? = some to_ ∧ oh = sha256 (serTxOut to_)) :
    (signatureHashSchnorrWith ss0 execdata tx inPos hashType sv cache).map Prod.fst =
      (signatureHashSchnorrWith ss0 { execdata with outputHash := none } tx inPos hashType sv cache).map Prod.fst := by
  unfold signatureHashSchnorrWith
  cases sv with
  | base => rfl
  | witnessV0 => rfl
  | taproot =>
    dsimp only
    by_cases h1 : (!(cache.bip341Ready && cache.spentOutputsReady)) = true
    · simp only [h1, ↓reduceIte]
    · simp only [h1, Bool.false_eq_true, ↓reduceIte]
      by_cases h2 : (!isValidSchnorrHashType hashType) = true
      · simp only [h2, ↓reduceIte]
      · simp only [h2, Bool.false_eq_true, ↓reduceIte]
        by_cases h3 : inPos ≥ tx.vin.length
        · simp only [h3, ↓reduceIte]
        · simp only [h3, ↓reduceIte]
          by_cases h4 : ((if hashType == 0 then (1 : UInt8) else hashType &&& 3) == 3) = true
          · simp only [h4, ↓reduceIte]
            by_cases h5 : inPos ≥ tx.vout.length
            · simp only [h5, ↓reduceIte]
            · simp only [h5, ↓reduceIte]
              cases hoh : execdata.outputHash with
              | none => rfl
              | some oh =>
                rcases hvalid oh hoh with ⟨to_, hget, heq⟩
                dsimp only
                rw [hget, heq]
                rfl
          · simp only [h4, Bool.false_eq_true, ↓reduceIte]; rfl
  | tapscript =>
    dsimp only
    by_cases h1 : (!(cache.bip341Ready && cache.spentOutputsReady)) = true
    · simp only [h1, ↓reduceIte]
    · simp only [h1, Bool.false_eq_true, ↓reduceIte]
      by_cases h2 : (!isValidSchnorrHashType hashType) = true
      · simp only [h2, ↓reduceIte]
      · simp only [h2, Bool.false_eq_true, ↓reduceIte]
        by_cases h3 : inPos ≥ tx.vin.length
        · simp only [h3, ↓reduceIte]
        · simp only [h3, ↓reduceIte]
          by_cases h4 : ((if hashType == 0 then (1 : UInt8) else hashType &&& 3) == 3) = true
          · simp only [h4, ↓reduceIte]
            by_cases h5 : inPos ≥ tx.vout.length
            · simp only [h5, ↓reduceIte]
            · simp only [h5, ↓reduceIte]
              cases hoh : execdata.outputHash with
              | none => rfl
              | some oh =>
                rcases hvalid oh hoh with ⟨to_, hget, heq⟩
                dsimp only
                rw [hget, heq]
                rfl
          · simp only [h4, Bool.false_eq_true, ↓reduceIte]; rfl

theorem schnorr_output_hash_cache_equiv (execdata : ExecData) (tx : Tx) (inPos : Nat)
    (hashType : UInt8) (sv : SigVersion) (cache : PrecomputedTxData)
    (hvalid : ∀ oh, execdata.outputHash = some oh →
      ∃ to_, tx.vout[inPos]? = some to_ ∧ oh = sha256 (serTxOut to_)) :
    (signatureHashSchnorr execdata tx inPos hashType sv cache).map Prod.fst =
      (signatureHashSchnorr { execdata with outputHash := none } tx inPos hashType sv cache).map Prod.fst :=
  schnorr_output_hash_cache_equiv_with (HashWriter.tagged "TapSighash") execdata tx inPos hashType sv cache hvalid

theorem schnorr_65byte_default_rejected (sig : List UInt8)
    (hlen : sig.length = 65) (hlast : sig.getD 64 0 = 0x00) :
    parseSchnorrSig sig = .badHashType := by
  unfold parseSchnorrSig
  rw [hlast]
  simp [hlen]

theorem schnorr_64byte_default (sig : List UInt8) (hlen : sig.length = 64) :
    parseSchnorrSig sig = .ok sig 0x00 := by
  unfold parseSchnorrSig
  simp [hlen]

end SigHash
