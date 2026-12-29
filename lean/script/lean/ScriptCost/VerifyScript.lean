import Cost
import ScriptCost.Core
import ScriptCost.SummaryTypes
import BlockBounds.Types

namespace ScriptCost

open Bytes Sha256 ScriptNum Timelock SigHash Secp256k1 Verify SigOps Cost BlockBounds

structure TightLoopPartitionSummary (sv : SigVersion) (remLen maxScLen base : Nat)
    (tx : Tx) (nIn : Nat) (txdata : Option PrecomputedTxData)
    (st : EvalState) (c : Cost)
    (part : OpPartition) (ecdsaBudget tapWeightUsed : Nat)
    (res : Except ScriptError (EvalState × SigHashCache) × Cost) : Prop
    extends LoopPartitionSummary sv remLen maxScLen base tx nIn txdata st c part ecdsaBudget tapWeightUsed res where
  tap_sha256Bytes_tight : sv = .tapscript →
    res.2.sha256Bytes ≤ c.sha256Bytes + part.sha256Ops * 520 + part.hash160Ops * 520 + part.hash256Ops * 552 +
      tapWeightUsed * (176 + tapSpentCap txdata nIn) +
      (if tapWeightUsed > 0 ∧ st.execdata.outputHash.isNone then singleOutHashBytes tx nIn else 0)
  pre_ops_le_stack : sv ≠ .tapscript →
    part.hashOps + part.rollPickOps + part.stackCopyOps + ecdsaBudget ≤
      st.stack.length + st.altstack.length + 4 * remLen

abbrev TightLoopPartitionProp : Prop :=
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
      TightLoopPartitionSummary sv rem.length maxScLen base tx nIn txdata st c part ecdsaBudget tapWeightUsed
        (evalScriptLoopCost rem st flags (realCostChecker tx nIn amount txdata) sv shc c)

private theorem compactSizeLen_le_9 (n : Nat) : compactSizeLen n ≤ 9 := by
  unfold compactSizeLen
  split
  · omega
  · split
    · omega
    · split <;> omega

private theorem witnessTotalBytes_cons (x : List UInt8) (xs : List (List UInt8)) :
    witnessTotalBytes (x :: xs) = x.length + witnessTotalBytes xs := by
  unfold witnessTotalBytes; simp only [List.foldl_cons, Nat.zero_add]
  exact foldl_add_shift List.length xs x.length

private theorem witnessTotalBytes_append (a b : List (List UInt8)) :
    witnessTotalBytes (a ++ b) = witnessTotalBytes a + witnessTotalBytes b := by
  induction a with
  | nil => simp [witnessTotalBytes]
  | cons x xs ih => simp only [List.cons_append, witnessTotalBytes_cons, ih]; omega

private theorem witnessTotalBytes_reverse (xs : List (List UInt8)) :
    witnessTotalBytes xs.reverse = witnessTotalBytes xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.reverse_cons, witnessTotalBytes_append, witnessTotalBytes_cons, ih]
    unfold witnessTotalBytes; simp; omega

private theorem stackBytes_cons (x : List UInt8) (xs : List (List UInt8)) :
    stackBytes (x :: xs) = 24 + x.length + stackBytes xs := by
  unfold stackBytes
  have hfn : (fun acc (y : List UInt8) => acc + 24 + y.length) =
      (fun acc (y : List UInt8) => acc + (24 + y.length)) := by funext acc y; omega
  rw [hfn]; simp only [List.foldl_cons, Nat.zero_add]
  exact foldl_add_shift (fun y : List UInt8 => 24 + y.length) xs (24 + x.length)

private theorem stackBytes_eq (xs : List (List UInt8)) :
    stackBytes xs = 24 * xs.length + witnessTotalBytes xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [stackBytes_cons, witnessTotalBytes_cons, List.length_cons, ih]; omega

private theorem stackBytes_reverse (xs : List (List UInt8)) :
    stackBytes xs.reverse = stackBytes xs := by
  rw [stackBytes_eq, stackBytes_eq, List.length_reverse, witnessTotalBytes_reverse]

private theorem stackBytes_le_of_all520 {s : List (List UInt8)} (h : AllItemsLe520 s) :
    stackBytes s ≤ s.length * 544 := by
  induction s with
  | nil => simp [stackBytes]
  | cons x xs ih =>
    rw [stackBytes_cons, List.length_cons]
    have hx := h x (List.mem_cons_self ..)
    have hxs := ih (fun y hy => h y (List.mem_cons_of_mem x hy))
    omega

private def witnessSerPayload (w : List (List UInt8)) : Nat :=
  w.foldl (fun acc elem => acc + compactSizeLen elem.length + elem.length) 0

private theorem witnessSerPayload_cons (x : List UInt8) (xs : List (List UInt8)) :
    witnessSerPayload (x :: xs) = compactSizeLen x.length + x.length + witnessSerPayload xs := by
  unfold witnessSerPayload
  have hfn : (fun acc (elem : List UInt8) => acc + compactSizeLen elem.length + elem.length) =
      (fun acc (elem : List UInt8) => acc + (compactSizeLen elem.length + elem.length)) := by
    funext acc elem; omega
  rw [hfn]; simp only [List.foldl_cons, Nat.zero_add]
  exact foldl_add_shift (fun elem : List UInt8 => compactSizeLen elem.length + elem.length) xs
    (compactSizeLen x.length + x.length)

private theorem witnessSerPayload_append (a b : List (List UInt8)) :
    witnessSerPayload (a ++ b) = witnessSerPayload a + witnessSerPayload b := by
  induction a with
  | nil => simp [witnessSerPayload]
  | cons x xs ih => simp only [List.cons_append, witnessSerPayload_cons, ih]; omega

private theorem witnessSerPayload_reverse (xs : List (List UInt8)) :
    witnessSerPayload xs.reverse = witnessSerPayload xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.reverse_cons, witnessSerPayload_append, witnessSerPayload_cons, ih]
    unfold witnessSerPayload; simp; omega

private theorem witnessSerializeSize_reverse (w : List (List UInt8)) :
    witnessSerializeSize w.reverse = witnessSerializeSize w := by
  unfold witnessSerializeSize
  change compactSizeLen w.reverse.length + witnessSerPayload w.reverse =
    compactSizeLen w.length + witnessSerPayload w
  rw [List.length_reverse, witnessSerPayload_reverse]

private theorem allItemsLe520_of_any_false {s : List (List UInt8)}
    (h : s.any (fun elem => decide (elem.length > 520)) = false) : AllItemsLe520 s := by
  intro x hx
  have hfa : ∀ elem ∈ s, decide (elem.length > 520) = false := by simpa [List.any_eq_false] using h
  have := hfa x hx; simp only [decide_eq_false_iff_not, Nat.not_lt] at this; exact this

private theorem isWitnessProgram_isPushOnly {s : List UInt8} {wv : Nat} {wp : List UInt8}
    (h : isWitnessProgram s = some (wv, wp)) : isPushOnly s = true := by
  unfold isWitnessProgram at h
  by_cases hlen : (decide (s.length < 4) || decide (s.length > 42)) = true
  · simp [hlen] at h
  · have hlenf := Bool.eq_false_iff.mpr hlen
    simp only [hlenf, Bool.false_eq_true, ↓reduceIte] at h
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at hlenf
    cases s with
    | nil => simp at hlenf
    | cons b0 r0 =>
      cases r0 with
      | nil => simp at hlenf
      | cons b1 r1 =>
        simp only [List.getD_cons_zero, List.getD_cons_succ, List.length_cons] at h hlenf
        by_cases hb0 : (b0 != 0x00 && (decide (b0 < 0x51) || decide (b0 > 0x60))) = true
        · simp [hb0] at h
        · have hb0f := Bool.eq_false_iff.mpr hb0
          simp only [hb0f, Bool.false_eq_true, ↓reduceIte] at h
          by_cases hb1 : (b1.toNat + 2 != r1.length + 1 + 1) = true
          · simp [hb1] at h
          · have hb1_eq : b1.toNat = r1.length := by
              have := Bool.eq_false_iff.mpr hb1; simp only [bne_eq_false_iff_eq] at this; omega
            have hb0_ngt60 : ¬ (b0 > 0x60) := by
              simp only [Bool.and_eq_false_iff, bne_eq_false_iff_eq, Bool.or_eq_false_iff,
                decide_eq_false_iff_not] at hb0f
              rcases hb0f with rfl | ⟨_, hng⟩
              · decide
              · exact hng
            have hb1_lt4c : b1 < 0x4c := UInt8.lt_iff_toNat_lt.mpr (by have : (0x4c : UInt8).toNat = 76 := rfl; omega)
            have hb1_le4e : b1 ≤ 0x4e := UInt8.le_iff_toNat_le.mpr (by have : (0x4e : UInt8).toNat = 78 := rfl; omega)
            have hb1_ngt60 : ¬ (b1 > 0x60) := fun h' => by
              have : (0x60 : UInt8).toNat = 96 := rfl; have := UInt8.lt_iff_toNat_lt.mp h'; omega
            have hstep2 : isPushOnlyAux (b1 :: r1) = true := by
              unfold isPushOnlyAux
              simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
              have hg2 : getScriptOp (b1 :: r1) = .ok b1 (r1.take b1.toNat) (r1.drop b1.toNat) := by
                unfold getScriptOp; simp [hb1_le4e, hb1_lt4c, hb1_eq]
              rw [hg2, show r1.drop b1.toNat = [] by rw [hb1_eq]; exact List.drop_length]
              simp only [hb1_ngt60, ↓reduceIte]; unfold isPushOnlyAux; rfl
            unfold isPushOnly isPushOnlyAux
            simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
            have hg1 : getScriptOp (b0 :: b1 :: r1) = .ok b0 [] (b1 :: r1) := by
              simp only [Bool.and_eq_false_iff, bne_eq_false_iff_eq, Bool.or_eq_false_iff,
                decide_eq_false_iff_not] at hb0f
              rcases hb0f with rfl | ⟨hnl, _⟩
              · unfold getScriptOp; rfl
              · have hgt4e : ¬ (b0 ≤ 0x4e) := by
                  have : (0x51 : UInt8).toNat = 81 := rfl; have : (0x4e : UInt8).toNat = 78 := rfl
                  have : ¬ b0.toNat < 81 := fun h' => hnl (UInt8.lt_iff_toNat_lt.mpr h')
                  intro hle; have := UInt8.le_iff_toNat_le.mp hle; omega
                unfold getScriptOp; simp [hgt4e]
            rw [hg1]; simp only [hb0_ngt60, ↓reduceIte]; exact hstep2

private theorem isWitnessProgram_length {s : List UInt8} {wv : Nat} {wp : List UInt8}
    (h : isWitnessProgram s = some (wv, wp)) : s.length = wp.length + 2 ∧ s.length ≤ 42 := by
  unfold isWitnessProgram at h
  by_cases hlen : (decide (s.length < 4) || decide (s.length > 42)) = true
  · simp [hlen] at h
  · have hlenf := Bool.eq_false_iff.mpr hlen
    simp only [hlenf, Bool.false_eq_true, ↓reduceIte] at h
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at hlenf
    split at h; · cases h
    · split at h; · cases h
      · injection h with hpair
        have hdl : wp.length = s.length - 2 := by
          have hp := congrArg Prod.snd hpair; dsimp only at hp; rw [← hp, List.length_drop]
        omega

private theorem tapSpentCap_eq_132 {pre : PrecomputedTxData} {nIn : Nat} {spk : List UInt8}
    (hspent : ∀ so, pre.spentOutputs[nIn]? = some so → so.scriptPubKey = spk)
    (hlen : spk.length = 34) : tapSpentCap (some pre) nIn = 132 := by
  unfold tapSpentCap; dsimp only
  cases hg : pre.spentOutputs[nIn]? with
  | none => rfl
  | some so =>
    dsimp only; unfold txOutSize
    rw [hspent so hg, hlen]; decide

private theorem cost_zero_le (d : Cost) : Cost.le Cost.zero d :=
  ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _,
   Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _,
   Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩

private theorem costDeltaLe_self (d c : Cost) : CostDeltaLe d c c :=
  costDeltaLe_mono (cost_zero_le d) (costDeltaLe_zero c)

private theorem costDeltaLe_withTempAlloc_at {α : Type} {n : Nat} {d : Cost} {m : CostM α} {c : Cost}
    (hdcur : d.curAllocBytes = 0)
    (hm : CostDeltaLe d
      { c with curAllocBytes := c.curAllocBytes + n, peakAllocBytes := max c.peakAllocBytes (c.curAllocBytes + n) }
      (m { c with curAllocBytes := c.curAllocBytes + n, peakAllocBytes := max c.peakAllocBytes (c.curAllocBytes + n) }).2) :
    CostDeltaLe { d with peakAllocBytes := n + d.peakAllocBytes } c (withTempAlloc n m c).2 := by
  unfold withTempAlloc; simp only [Bind.bind, Pure.pure, alloc, free]
  rcases hm with ⟨hcur, ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15⟩⟩
  dsimp only [Cost.add] at hcur l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 l14 l15 ⊢
  refine ⟨by dsimp only; rw [hcur]; omega, ?_⟩
  unfold Cost.le Cost.add; dsimp only
  exact ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, by rw [hcur, hdcur]; omega, by omega⟩

private theorem costDeltaLe_withTempAlloc_pure_le {α : Type} {d : Cost} (n : Nat) (x : α) (c : Cost)
    (hn : n ≤ d.peakAllocBytes) : CostDeltaLe d c (withTempAlloc n (pure x) c).2 := by
  have h := costDeltaLe_withTempAlloc_at (d := Cost.zero) (n := n) (m := pure x) (c := c) rfl (costDeltaLe_zero _)
  refine costDeltaLe_mono ?_ h
  exact ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _,
         Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _,
         Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, by dsimp [Cost.zero]; omega⟩

private theorem costDeltaLe_tickSha256 (n calls : Nat) (c : Cost) :
    CostDeltaLe { sha256Bytes := n, sha256Calls := calls } c (tickSha256 n calls c).2 := by
  refine ⟨rfl, ?_⟩; unfold Cost.le Cost.add tickSha256; dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

private theorem costDeltaLe_tickTapTweak (c : Cost) :
    CostDeltaLe { steps := 1, tapTweaks := 1, pubkeyParses := 2 } c (tickTapTweak 1 c).2 := by
  refine ⟨rfl, ?_⟩; unfold Cost.le Cost.add tickTapTweak; dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

def stackPeakCap (stack : List (List UInt8)) : Nat :=
  if stack.length ≤ 1000 then 1003 * 544
  else max (1003 * 544) (stackBytes stack + max 1632 (25 + stack.length))

def stackStepExtra (stack : List (List UInt8)) : Nat :=
  if stack.length ≤ 1000 then 0 else stack.length

private theorem stackBytes_le_stackPeakCap {stack : List (List UInt8)} (h520 : AllItemsLe520 stack) :
    stackBytes stack ≤ stackPeakCap stack := by
  unfold stackPeakCap
  by_cases hlen : stack.length ≤ 1000
  · simp only [hlen, ↓reduceIte]
    exact Nat.le_trans (stackBytes_le_of_all520 h520) (Nat.le_trans (Nat.mul_le_mul_right 544 hlen) (by decide))
  · simp only [hlen, ↓reduceIte]; exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_max_right _ _)

def preEvalCostDelta (tx : Tx) (nIn : Nat) (sv : SigVersion)
    (txdata : Option PrecomputedTxData) (maxScLen peakCap stepExtra : Nat)
    (part : OpPartition) (ecdsaBudget : Nat) : Cost :=
  { steps := part.totalBytes + ecdsaBudget + part.otherOps
    sha256Bytes := part.sha256Ops * 520 + part.hash160Ops * 520 + part.hash256Ops * 552 +
      ecdsaBudget * sighashPerCheckCap tx nIn sv txdata maxScLen
    sha256Calls := part.sha256Ops + part.hash160Ops + 2 * part.hash256Ops +
      ecdsaBudget * (if sv == .witnessV0 then (if bip143CacheReady txdata then 4 else 8) else 2)
    ripemd160Bytes := part.ripemd160Ops * 520 + part.hash160Ops * 32
    ripemd160Calls := part.ripemd160Ops + part.hash160Ops
    sha1Bytes := part.sha1Ops * 520
    sha1Calls := part.sha1Ops
    ecdsaChecks := ecdsaBudget
    pubkeyParses := ecdsaBudget
    findAndDeleteBytes := ecdsaBudget * (if sv == .base then maxScLen else 0)
    stackCopyBytes := stepExtra + part.pushBytes + part.rollPickOps * 1520 + part.stackCopyOps * 1560
    peakAllocBytes := peakCap }

def tapEvalCostDelta (tx : Tx) (nIn : Nat) (txdata : Option PrecomputedTxData)
    (peakCap stepExtra : Nat) (outputHashNone : Bool)
    (part : OpPartition) (tapWeightUsed : Nat) : Cost :=
  { steps := part.totalBytes + part.otherOps
    sha256Bytes := part.sha256Ops * 520 + part.hash160Ops * 520 + part.hash256Ops * 552 +
      tapWeightUsed * (176 + tapSpentCap txdata nIn) +
      (if tapWeightUsed > 0 ∧ outputHashNone = true then singleOutHashBytes tx nIn else 0)
    sha256Calls := part.sha256Ops + part.hash160Ops + 2 * part.hash256Ops + 2 * tapWeightUsed
    ripemd160Bytes := part.ripemd160Ops * 520 + part.hash160Ops * 32
    ripemd160Calls := part.ripemd160Ops + part.hash160Ops
    sha1Bytes := part.sha1Ops * 520
    sha1Calls := part.sha1Ops
    schnorrChecks := tapWeightUsed
    pubkeyParses := tapWeightUsed
    stackCopyBytes := stepExtra + part.pushBytes + part.rollPickOps * 1520 + part.stackCopyOps * 1560
    peakAllocBytes := peakCap }

private def evalAfterLoop (r : Except ScriptError (EvalState × SigHashCache)) :
    CostM (Except ScriptError (List (List UInt8) × ExecData × SigHashCache)) :=
  match r with
  | .error e => pure (.error e)
  | .ok (stEnd, shc') => do
    free (stateAlloc stEnd)
    if !stEnd.vfExec.empty then pure (.error .unbalancedConditional)
    else pure (.ok (stEnd.stack, stEnd.execdata, shc'))

private theorem evalScriptCost_after_loop_cost (r : Except ScriptError (EvalState × SigHashCache) × Cost)
    (d c : Cost)
    (hpost : match r.1 with
      | .error _ => r.2.curAllocBytes = c.curAllocBytes
      | .ok (stEnd, _) => r.2.curAllocBytes = c.curAllocBytes + stateAlloc stEnd)
    (hle : Cost.le { r.2 with curAllocBytes := c.curAllocBytes } (Cost.add c d)) :
    CostDeltaLe d c (evalAfterLoop r.1 r.2).2 := by
  unfold evalAfterLoop
  cases h1 : r.1 with
  | error e =>
    rw [h1] at hpost
    have heq : r.2 = { r.2 with curAllocBytes := c.curAllocBytes } := by
      cases hr : r.2; simp only [hr] at hpost ⊢; rw [hpost]
    exact ⟨hpost, by rw [heq]; exact hle⟩
  | ok p =>
    rcases p with ⟨stEnd, shc'⟩
    rw [h1] at hpost; simp only [Bind.bind, Pure.pure, free]
    have hsub : r.2.curAllocBytes - stateAlloc stEnd = c.curAllocBytes := by omega
    have heq : { r.2 with curAllocBytes := r.2.curAllocBytes - stateAlloc stEnd } =
        { r.2 with curAllocBytes := c.curAllocBytes } := by rw [hsub]
    split <;> exact ⟨by dsimp only; exact hsub, by dsimp only; rw [heq]; exact hle⟩

private theorem evalScriptCost_after_loop_ok {r : Except ScriptError (EvalState × SigHashCache) × Cost}
    {s' : List (List UInt8)} {ed' : ExecData} {shc' : SigHashCache}
    (hok : (evalAfterLoop r.1 r.2).1 = .ok (s', ed', shc')) :
    ∃ stEnd shc'', r.1 = .ok (stEnd, shc'') ∧ stEnd.stack = s' := by
  unfold evalAfterLoop at hok
  cases h1 : r.1 with
  | error _ => rw [h1] at hok; cases hok
  | ok p =>
    rcases p with ⟨stEnd, shc''⟩
    rw [h1] at hok; simp only [Bind.bind, Pure.pure, free] at hok
    split at hok; · cases hok
    · injection hok with hp; injection hp with hs _; exact ⟨stEnd, shc'', rfl, hs⟩

theorem evalScriptCost_of_loop (hLoop : TightLoopPartitionProp)
    (stack : List (List UInt8)) (script : List UInt8) (flags : VerifyFlags)
    (tx : Tx) (nIn : Nat) (amount : Int64) (txdata : Option PrecomputedTxData)
    (sv : SigVersion) (ed : ExecData) (shc : SigHashCache) (c : Cost) (maxScLen : Nat)
    (hv : validPrevoutHashes tx) (hpre : ValidPrecomputedHashes txdata)
    (hsv : sv = .base ∨ sv = .witnessV0) (h520 : AllItemsLe520 stack)
    (hmax : script.length ≤ maxScLen ∨ 10000 ≤ maxScLen) :
    let res := evalScriptCost stack script flags (realCostChecker tx nIn amount txdata) sv ed shc c
    ∃ (part : OpPartition) (ecdsaBudget : Nat),
      part.totalBytes ≤ min script.length maxScLen ∧
      part.hashOps + part.rollPickOps + part.stackCopyOps + ecdsaBudget ≤ 201 ∧
      part.hashOps + part.rollPickOps + part.stackCopyOps + ecdsaBudget ≤
        stack.length + 4 * min script.length maxScLen ∧
      CostDeltaLe (preEvalCostDelta tx nIn sv txdata maxScLen (stackPeakCap stack) (stackStepExtra stack) part ecdsaBudget) c res.2 ∧
      (∀ s' ed' shc', res.1 = .ok (s', ed', shc') →
        AllItemsLe520 s' ∧ (stack.length ≤ 1000 → s'.length ≤ 1000)) := by
  have hneTap : sv ≠ .tapscript := by rcases hsv with rfl | rfl <;> decide
  have hsvBW : (sv == .base || sv == .witnessV0) = true := by rcases hsv with rfl | rfl <;> rfl
  unfold evalScriptCost; simp only [hsvBW, Bool.true_and, Bind.bind, Pure.pure]
  by_cases hbig : script.length > 10000
  · simp only [hbig, decide_true, ↓reduceIte]
    exact ⟨OpPartition.zero, 0, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _,
      costDeltaLe_self _ c, fun _ _ _ h => by cases h⟩
  · simp only [hbig, decide_false, Bool.false_eq_true, ↓reduceIte]
    have hscLe : script.length ≤ maxScLen := by rcases hmax with h | h <;> omega
    let st0 : EvalState :=
      { stack := stack, altstack := [], vfExec := ⟨0, none⟩, pbegincodehash := script,
        nOpCount := 0, opcodePos := 0,
        execdata := { ed with codeseparatorPos := 0xffffffff, codeseparatorPosInit := true } }
    let c0 : Cost :=
      { c with curAllocBytes := c.curAllocBytes + stackBytes stack,
               peakAllocBytes := max c.peakAllocBytes (c.curAllocBytes + stackBytes stack) }
    have hstAlloc : stateAlloc st0 = stackBytes stack := by simp [stateAlloc, st0, stackBytes]
    have hpk0 : statePeakCap st0 = stackPeakCap stack := by unfold statePeakCap stackPeakCap; simp [st0, hstAlloc]
    have hex0 : stateStepExtra st0 = stackStepExtra stack := by unfold stateStepExtra stackStepExtra; simp [st0]
    have hsb_le := stackBytes_le_stackPeakCap h520
    obtain ⟨part, ecdsa, _, hsum⟩ :=
      hLoop script st0 flags tx nIn amount txdata sv shc c0 c.curAllocBytes maxScLen
        hv hpre (hsv.elim Or.inl (fun h => Or.inr (Or.inl h)))
        ⟨h520, (fun _ h => nomatch h), hscLe⟩ hscLe (fun _ => Nat.zero_le 201) (by rw [hstAlloc])
    have hb := hsum.toLoopPartitionSummary
    have hbytes := hb.bytes_le
    have hopc := hb.pre_opcount_simplex hneTap
    have hops := hsum.pre_ops_le_stack hneTap
    simp only [st0, List.length_nil, Nat.add_zero, Nat.sub_zero] at hopc hops
    have hpost := hb.post_state
    refine ⟨part, ecdsa, by omega, hopc, by omega, ?_, ?_⟩
    · dsimp only [alloc]
      refine evalScriptCost_after_loop_cost
        (evalScriptLoopCost script st0 flags (realCostChecker tx nIn amount txdata) sv shc c0) _ c ?_ ?_
      · cases hr : (evalScriptLoopCost script st0 flags (realCostChecker tx nIn amount txdata) sv shc c0).1 with
        | error _ => rw [hr] at hpost; exact hpost
        | ok _ => rw [hr] at hpost; exact hpost.1
      · have h1 := hb.pre_steps_le hneTap; have h2 := hb.pre_sha256Bytes_le hneTap
        have h3 := hb.pre_sha256Calls_le hneTap; have h4 := hb.ripemd160Bytes_le
        have h5 := hb.ripemd160Calls_le; have h6 := hb.sha1Bytes_le; have h7 := hb.sha1Calls_le
        have h8 := hb.pre_ecdsa_le hneTap; have h9 := hb.pre_no_schnorr hsv
        have h10 := hb.tapTweaks_eq; have h11 := hb.pubkeyParses_eq
        have h12 := hb.pre_fad_le hneTap; have h13 := hb.stackCopyBytes_le; have h14 := hb.peakAlloc_le
        rw [hpk0] at h14; rw [hex0] at h13
        unfold Cost.le Cost.add preEvalCostDelta
        dsimp only [c0] at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 ⊢
        exact ⟨by omega, by omega, by omega, by omega, by omega, h6, h7, h8,
          by omega, by omega, by omega, h12, by omega, by omega, by omega⟩
    · intro s' ed' shc' hok; dsimp only [alloc] at hok
      obtain ⟨stEnd, _, hr, hsEq⟩ :=
        evalScriptCost_after_loop_ok (r := evalScriptLoopCost script st0 flags (realCostChecker tx nIn amount txdata) sv shc c0) hok
      rw [hr] at hpost; subst hsEq
      exact ⟨hpost.2.1.1, fun hlen => by have := hpost.2.2.2.2 (by simp [st0, hlen]); omega⟩

theorem evalScriptCost_tap_of_loop (hLoop : TightLoopPartitionProp)
    (stack : List (List UInt8)) (script : List UInt8) (flags : VerifyFlags)
    (tx : Tx) (nIn : Nat) (amount : Int64) (txdata : Option PrecomputedTxData)
    (ed : ExecData) (shc : SigHashCache) (c : Cost)
    (hv : validPrevoutHashes tx) (hpre : ValidPrecomputedHashes txdata)
    (h520 : AllItemsLe520 stack) (hlen : stack.length ≤ 1000) :
    let res := evalScriptCost stack script flags (realCostChecker tx nIn amount txdata) .tapscript ed shc c
    ∃ (part : OpPartition) (tapW : Nat),
      part.totalBytes ≤ script.length ∧
      tapW ≤ ed.validationWeightLeft.toNat / 50 ∧
      tapW ≤ part.checksigOps ∧
      CostDeltaLe (tapEvalCostDelta tx nIn txdata (1003 * 544) 0 ed.outputHash.isNone part tapW) c res.2 ∧
      (∀ s' ed' shc', res.1 = .ok (s', ed', shc') → AllItemsLe520 s' ∧ s'.length ≤ 1000) := by
  unfold evalScriptCost
  simp only [show (SigVersion.tapscript == .base || SigVersion.tapscript == .witnessV0) = false by decide,
    Bool.false_and, Bool.false_eq_true, ↓reduceIte, Bind.bind, Pure.pure]
  let st0 : EvalState :=
    { stack := stack, altstack := [], vfExec := ⟨0, none⟩, pbegincodehash := script,
      nOpCount := 0, opcodePos := 0,
      execdata := { ed with codeseparatorPos := 0xffffffff, codeseparatorPosInit := true } }
  let c0 : Cost :=
    { c with curAllocBytes := c.curAllocBytes + stackBytes stack,
             peakAllocBytes := max c.peakAllocBytes (c.curAllocBytes + stackBytes stack) }
  have hstAlloc : stateAlloc st0 = stackBytes stack := by simp [stateAlloc, st0, stackBytes]
  have hpk0 : statePeakCap st0 = 1003 * 544 := by unfold statePeakCap; simp [st0, hlen]
  have hex0 : stateStepExtra st0 = 0 := by unfold stateStepExtra; simp [st0, hlen]
  have hsb_le : stackBytes stack ≤ 1003 * 544 := by
    have h := stackBytes_le_stackPeakCap h520; unfold stackPeakCap at h; simp only [hlen, ↓reduceIte] at h; exact h
  obtain ⟨part, _, tapW, hsum⟩ :=
    hLoop script st0 flags tx nIn amount txdata .tapscript shc c0 c.curAllocBytes script.length
      hv hpre (Or.inr (Or.inr rfl)) ⟨h520, (fun _ h => nomatch h), Nat.le_refl _⟩
      (Nat.le_refl _) (fun h => (h rfl).elim) (by rw [hstAlloc])
  have hb := hsum.toLoopPartitionSummary
  have hpost := hb.post_state
  refine ⟨part, tapW, hb.bytes_le, hb.tap_weight_le rfl, hb.tap_weight_le_ops rfl, ?_, ?_⟩
  · dsimp only [alloc]
    refine evalScriptCost_after_loop_cost
      (evalScriptLoopCost script st0 flags (realCostChecker tx nIn amount txdata) .tapscript shc c0) _ c ?_ ?_
    · cases hr : (evalScriptLoopCost script st0 flags (realCostChecker tx nIn amount txdata) .tapscript shc c0).1 with
      | error _ => rw [hr] at hpost; exact hpost
      | ok _ => rw [hr] at hpost; exact hpost.1
    · have h1 := hb.tap_steps_le rfl; have h2 := hsum.tap_sha256Bytes_tight rfl
      have h3 := hb.tap_sha256Calls_le rfl; have h4 := hb.ripemd160Bytes_le
      have h5 := hb.ripemd160Calls_le; have h6 := hb.sha1Bytes_le; have h7 := hb.sha1Calls_le
      have h8 := hb.tap_no_ecdsa rfl; have h9 := hb.tap_schnorr_le_weight rfl
      have h10 := hb.tapTweaks_eq; have h11 := hb.pubkeyParses_eq
      have h12 := hb.tap_no_fad rfl; have h13 := hb.stackCopyBytes_le; have h14 := hb.peakAlloc_le
      rw [hpk0] at h14; rw [hex0] at h13
      unfold Cost.le Cost.add tapEvalCostDelta
      dsimp only [c0, st0] at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 ⊢
      exact ⟨by omega, by omega, by omega, by omega, by omega, h6, h7, by omega,
        h9, by omega, by omega, by omega, by omega, by omega, by omega⟩
  · intro s' ed' shc' hok; dsimp only [alloc] at hok
    obtain ⟨stEnd, _, hr, hsEq⟩ :=
      evalScriptCost_after_loop_ok (r := evalScriptLoopCost script st0 flags (realCostChecker tx nIn amount txdata) .tapscript shc c0) hok
    rw [hr] at hpost; subst hsEq
    exact ⟨hpost.2.1.1, by have := hpost.2.2.2.2 (by simp [st0, hlen]); omega⟩

theorem evalScriptCost_pushOnly_of_loop (hPush : PushOnlyLoopProp)
    (stack : List (List UInt8)) (script : List UInt8) (flags : VerifyFlags)
    (tx : Tx) (nIn : Nat) (amount : Int64) (txdata : Option PrecomputedTxData)
    (ed : ExecData) (shc : SigHashCache) (c : Cost)
    (hv : validPrevoutHashes tx) (hpre : ValidPrecomputedHashes txdata)
    (hpush : isPushOnly script = true) (h520 : AllItemsLe520 stack) :
    let res := evalScriptCost stack script flags (realCostChecker tx nIn amount txdata) .base ed shc c
    CostDeltaLe { steps := min script.length 10000, stackCopyBytes := min script.length 10000, peakAllocBytes := stackPeakCap stack } c res.2 ∧
    (∀ s' ed' shc', res.1 = .ok (s', ed', shc') →
      AllItemsLe520 s' ∧ (stack.length ≤ 1000 → s'.length ≤ 1000)) := by
  unfold evalScriptCost
  simp only [show (SigVersion.base == .base || SigVersion.base == .witnessV0) = true by decide,
    Bool.true_and, Bind.bind, Pure.pure]
  by_cases hbig : script.length > 10000
  · simp only [hbig, decide_true, ↓reduceIte]
    exact ⟨costDeltaLe_self _ c, fun _ _ _ h => by cases h⟩
  · simp only [hbig, decide_false, Bool.false_eq_true, ↓reduceIte]
    let st0 : EvalState :=
      { stack := stack, altstack := [], vfExec := ⟨0, none⟩, pbegincodehash := script,
        nOpCount := 0, opcodePos := 0,
        execdata := { ed with codeseparatorPos := 0xffffffff, codeseparatorPosInit := true } }
    let c0 : Cost :=
      { c with curAllocBytes := c.curAllocBytes + stackBytes stack,
               peakAllocBytes := max c.peakAllocBytes (c.curAllocBytes + stackBytes stack) }
    have hstAlloc : stateAlloc st0 = stackBytes stack := by simp [stateAlloc, st0, stackBytes]
    have hpk0 : statePeakCap st0 = stackPeakCap stack := by unfold statePeakCap stackPeakCap; simp [st0, hstAlloc]
    have hsb_le := stackBytes_le_stackPeakCap h520
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, hpost⟩ :=
      hPush script st0 flags tx nIn amount txdata shc c0 c.curAllocBytes script.length
        hv hpre hpush ⟨h520, (fun _ h => nomatch h), Nat.le_refl _⟩ (Nat.le_refl _) (Nat.zero_le 201) (by rw [hstAlloc])
    rw [hpk0] at h14
    refine ⟨?_, ?_⟩
    · dsimp only [alloc]
      refine evalScriptCost_after_loop_cost
        (evalScriptLoopCost script st0 flags (realCostChecker tx nIn amount txdata) .base shc c0) _ c ?_ ?_
      · cases hr : (evalScriptLoopCost script st0 flags (realCostChecker tx nIn amount txdata) .base shc c0).1 with
        | error _ => rw [hr] at hpost; exact hpost
        | ok _ => rw [hr] at hpost; exact hpost.1
      · unfold Cost.le Cost.add
        dsimp only [c0] at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 ⊢
        refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
          by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
    · intro s' ed' shc' hok; dsimp only [alloc] at hok
      obtain ⟨stEnd, _, hr, hsEq⟩ :=
        evalScriptCost_after_loop_ok (r := evalScriptLoopCost script st0 flags (realCostChecker tx nIn amount txdata) .base shc c0) hok
      rw [hr] at hpost; subst hsEq
      exact ⟨hpost.2.1.1, fun hlen => by have := hpost.2.2.2 (by simp [st0, hlen]); omega⟩

private def p2shStepDelta (op : UInt8) : Cost :=
  { steps := 1
    sha256Bytes := if op = 0xa9 then 520 else 0
    sha256Calls := if op = 0xa9 then 1 else 0
    ripemd160Bytes := if op = 0xa9 then 32 else 0
    ripemd160Calls := if op = 0xa9 then 1 else 0
    stackCopyBytes := if op = 0xa9 then 0 else 20 }

private def NonAllocLe (d c0 c1 : Cost) : Prop :=
  c1.steps ≤ c0.steps + d.steps ∧
  c1.sha256Bytes ≤ c0.sha256Bytes + d.sha256Bytes ∧
  c1.sha256Calls ≤ c0.sha256Calls + d.sha256Calls ∧
  c1.ripemd160Bytes ≤ c0.ripemd160Bytes + d.ripemd160Bytes ∧
  c1.ripemd160Calls ≤ c0.ripemd160Calls + d.ripemd160Calls ∧
  c1.sha1Bytes = c0.sha1Bytes ∧ c1.sha1Calls = c0.sha1Calls ∧
  c1.ecdsaChecks = c0.ecdsaChecks ∧ c1.schnorrChecks = c0.schnorrChecks ∧
  c1.tapTweaks = c0.tapTweaks ∧ c1.pubkeyParses = c0.pubkeyParses ∧
  c1.findAndDeleteBytes = c0.findAndDeleteBytes ∧
  c1.stackCopyBytes ≤ c0.stackCopyBytes + d.stackCopyBytes

private theorem nonAllocLe_trans {d1 d2 c0 c1 c2 : Cost}
    (h1 : NonAllocLe d1 c0 c1) (h2 : NonAllocLe d2 c1 c2) :
    NonAllocLe (Cost.add d1 d2) c0 c2 := by
  rcases h1 with ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13⟩
  rcases h2 with ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13⟩
  unfold NonAllocLe Cost.add; dsimp only
  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega,
    by omega, by omega, by omega, by omega, by omega, by omega⟩

private theorem evalOneOpCost_p2sh_op (st : EvalState) (op : UInt8) (pd rst : List UInt8)
    (flags : VerifyFlags) (cc : CostChecker) (shc0 : SigHashCache) (c0 : Cost)
    (hop : op = 0xa9 ∨ op = 0x14 ∨ op = 0x87) (hpd : pd.length ≤ 20)
    (h520 : op = 0xa9 → AllItemsLe520 st.stack)
    (h87 : op = 0x87 → st.vfExec.allTrue = false ∨ ∃ x2 r, st.stack = x2 :: r ∧ x2.length = 20) :
    NonAllocLe (p2shStepDelta op) c0 (evalOneOpCost st op pd rst flags cc .base shc0 c0).2 ∧
    (op = 0x14 → pd.length = 20 → ∀ st1 shc1,
      (evalOneOpCost st op pd rst flags cc .base shc0 c0).1 = .ok (st1, shc1) →
      st1.vfExec.allTrue = false ∨ ∃ x2 r', st1.stack = x2 :: r' ∧ x2.length = 20) := by
  have hdis : isDisabledOpcode op = false := by unfold isDisabledOpcode; rcases hop with rfl | rfl | rfl <;> decide
  have hcsep : (op == 0xab) = false := by rcases hop with rfl | rfl | rfl <;> decide
  have hcs : (op.toNat == 0xac || op.toNat == 0xad) = false := by rcases hop with rfl | rfl | rfl <;> decide
  have hba : (op.toNat == 0xba) = false := by rcases hop with rfl | rfl | rfl <;> decide
  have hms : (op.toNat == 0xae || op.toNat == 0xaf) = false := by rcases hop with rfl | rfl | rfl <;> decide
  have hcltv : (op.toNat == 0xb1) = false := by rcases hop with rfl | rfl | rfl <;> decide
  have hcsv : (op.toNat == 0xb2) = false := by rcases hop with rfl | rfl | rfl <;> decide
  have hpd520 : ¬ (pd.length > 520) := by omega
  unfold evalOneOpCost NonAllocLe p2shStepDelta
  simp only [Bind.bind, Pure.pure, tick, hpd520, ↓reduceIte]
  cases hnoc : nextOpCount .base op st.nOpCount with
  | error _ =>
    dsimp only [free]
    exact ⟨⟨by omega, by omega, by omega, by omega, by omega, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by omega⟩,
      fun _ _ _ _ h => by cases h⟩
  | ok nOp' =>
    simp only [hdis, hcsep, hcs, hba, hms, hcltv, hcsv, Bool.false_and, Bool.and_false,
      Bool.false_eq_true, ↓reduceIte, tickStackCopy, tickSha256, tickRipemd160, tickSha1]
    let st0 := { st with nOpCount := nOp' }
    have hhw : (opHashWork st0 op).1 ≤ (if op = 0xa9 then 520 else 0) ∧
        (opHashWork st0 op).2.1 ≤ (if op = 0xa9 then 32 else 0) ∧ (opHashWork st0 op).2.2 = 0 := by
      unfold opHashWork; split
      · exact ⟨Nat.zero_le _, Nat.zero_le _, rfl⟩
      · cases hs : st0.stack with
        | nil => exact ⟨Nat.zero_le _, Nat.zero_le _, rfl⟩
        | cons x xs =>
          dsimp only
          rcases hop with rfl | rfl | rfl
          · have hx := h520 rfl x (by have : st.stack = x :: xs := hs; rw [this]; exact List.mem_cons_self ..)
            simp; exact hx
          · simp
          · simp
    have hhc : (opHashCalls st0 op).1 ≤ (if op = 0xa9 then 1 else 0) ∧
        (opHashCalls st0 op).2.1 ≤ (if op = 0xa9 then 1 else 0) ∧ (opHashCalls st0 op).2.2 = 0 := by
      unfold opHashCalls; split
      · exact ⟨Nat.zero_le _, Nat.zero_le _, rfl⟩
      · cases st0.stack with
        | nil => exact ⟨Nat.zero_le _, Nat.zero_le _, rfl⟩
        | cons _ _ => dsimp only; rcases hop with rfl | rfl | rfl <;> decide
    have hex : opExtraSteps st0 op pd flags ≤ (if op = 0xa9 then 0 else 20) := by
      unfold opExtraSteps
      by_cases hfe : (!st0.vfExec.allTrue) = true
      · simp only [hfe, ↓reduceIte]; exact Nat.zero_le _
      · simp only [Bool.eq_false_iff.mpr hfe, Bool.false_eq_true, ↓reduceIte]
        rcases hop with rfl | rfl | rfl
        · simp [show ¬ ((0xa9 : UInt8) ≤ 0x4e) by decide]
        · simp [show (0x14 : UInt8) ≤ 0x4e by decide]; omega
        · simp only [show ¬ ((0x87 : UInt8) ≤ 0x4e) by decide, ↓reduceIte]
          rcases h87 rfl with hnf | ⟨x2, r, hstk, hlen20⟩
          · exfalso; apply hfe; simp [st0, hnf]
          · have : st0.stack = x2 :: r := hstk; rw [this]
            cases r with
            | nil => simp
            | cons x1 r' =>
              have := bytesCmpLen_le x1 x2
              simp only [show (0x87 : UInt8).toNat = 0x87 from rfl, show (0x87 : UInt8) ≠ 0xa9 by decide, ↓reduceIte]
              omega
    dsimp only [st0] at hhw hhc hex
    cases hbody : evalOneOpBody { st with nOpCount := nOp' } op pd rst flags cc.toChecker .base with
    | error _ =>
      dsimp only [free]
      exact ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega,
        rfl, rfl, rfl, rfl, rfl, by omega⟩, fun _ _ _ _ h => by cases h⟩
    | ok st1 =>
      let cmid : Cost :=
        { c0 with steps := c0.steps + 1
                  stackCopyBytes := c0.stackCopyBytes + opExtraSteps { st with nOpCount := nOp' } op pd flags
                  sha256Bytes := c0.sha256Bytes + (opHashWork { st with nOpCount := nOp' } op).1
                  sha256Calls := c0.sha256Calls + (opHashCalls { st with nOpCount := nOp' } op).1
                  ripemd160Bytes := c0.ripemd160Bytes + (opHashWork { st with nOpCount := nOp' } op).2.1
                  ripemd160Calls := c0.ripemd160Calls + (opHashCalls { st with nOpCount := nOp' } op).2.1
                  sha1Bytes := c0.sha1Bytes + (opHashWork { st with nOpCount := nOp' } op).2.2
                  sha1Calls := c0.sha1Calls + (opHashCalls { st with nOpCount := nOp' } op).2.2 }
      rcases adjustAlloc_nonalloc_eq (stateAlloc st) (stateAlloc st1) cmid with
        ⟨na1, na2, na3, na4, na5, na6, na7, na8, na9, na10⟩
      rcases adjustAlloc_nonalloc_calls_eq (stateAlloc st) (stateAlloc st1) cmid with ⟨nc1, nc2, nc3⟩
      dsimp only [cmid] at na1 na2 na3 na4 na5 na6 na7 na8 na9 na10 nc1 nc2 nc3
      have h14 : op = 0x14 → pd.length = 20 →
          st1.vfExec.allTrue = false ∨ ∃ x2 r', st1.stack = x2 :: r' ∧ x2.length = 20 := by
        intro hop14 hpd20; subst hop14; unfold evalOneOpBody at hbody
        cases hfe : st.vfExec.allTrue with
        | false =>
          simp only [hfe, Bool.false_and, Bool.false_or, Bool.false_eq_true, ↓reduceIte,
            show (decide ((0x63 : UInt8) ≤ 0x14) && decide ((0x14 : UInt8) ≤ 0x68)) = false by decide] at hbody
          injection hbody with hst1; subst hst1; exact Or.inl hfe
        | true =>
          simp only [hfe, show decide ((0x14 : UInt8) ≤ 0x4e) = true by decide, Bool.and_self, ↓reduceIte] at hbody
          by_cases hmin : (flags.minimalData && !checkMinimalPush pd 0x14) = true
          · simp only [hmin, ↓reduceIte] at hbody; cases hbody
          · simp only [Bool.eq_false_iff.mpr hmin, Bool.false_eq_true, ↓reduceIte] at hbody
            injection hbody with hst1; subst hst1; exact Or.inr ⟨pd, st.stack, rfl, hpd20⟩
      by_cases hgt : st1.stack.length + st1.altstack.length > 1000
      · simp only [hgt, ↓reduceIte]; dsimp only [free]
        exact ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega,
          na5, na6, na9, na10, na7, by omega⟩, fun _ _ _ _ h => by cases h⟩
      · simp only [hgt, ↓reduceIte]
        refine ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega,
          na5, na6, na9, na10, na7, by omega⟩, fun hop14 hpd20 st' shc' hok => ?_⟩
        injection hok with hp; injection hp with hst' _; subst hst'; exact h14 hop14 hpd20

theorem evalScriptCost_p2sh_of_loop (hLoop : TightLoopPartitionProp)
    (stack : List (List UInt8)) (script : List UInt8) (flags : VerifyFlags)
    (tx : Tx) (nIn : Nat) (amount : Int64) (txdata : Option PrecomputedTxData)
    (ed : ExecData) (shc : SigHashCache) (c : Cost)
    (hv : validPrevoutHashes tx) (hpre : ValidPrecomputedHashes txdata)
    (hp2sh : isPayToScriptHash script = true) (h520 : AllItemsLe520 stack) (hlen : stack.length ≤ 1000) :
    let res := evalScriptCost stack script flags (realCostChecker tx nIn amount txdata) .base ed shc c
    CostDeltaLe { steps := 3, sha256Bytes := 520, sha256Calls := 1, ripemd160Bytes := 32,
                  ripemd160Calls := 1, stackCopyBytes := 40, peakAllocBytes := 1003 * 544 } c res.2 ∧
    (∀ s' ed' shc', res.1 = .ok (s', ed', shc') → AllItemsLe520 s' ∧ s'.length ≤ 1000) := by
  obtain ⟨_, _, _, _, _, hdlGen, hpostGen⟩ :=
    evalScriptCost_of_loop hLoop stack script flags tx nIn amount txdata .base ed shc c
      10000 hv hpre (Or.inl rfl) h520 (Or.inr (Nat.le_refl _))
  have hpkGen : (evalScriptCost stack script flags (realCostChecker tx nIn amount txdata) .base ed shc c).2.peakAllocBytes ≤
      max c.peakAllocBytes (c.curAllocBytes + 1003 * 544) := by
    have h := hdlGen.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    unfold Cost.add preEvalCostDelta stackPeakCap at h; simp only [hlen, ↓reduceIte] at h; exact h
  unfold isPayToScriptHash at hp2sh; simp only [Bool.and_eq_true, beq_iff_eq] at hp2sh
  rcases hp2sh with ⟨⟨⟨hslen, hb0⟩, hb1⟩, hb22⟩
  cases script with
  | nil => simp at hslen
  | cons a0 r0 =>
    cases r0 with
    | nil => simp at hslen
    | cons a1 r1 =>
      simp only [List.getD_cons_zero, List.getD_cons_succ, List.length_cons] at hslen hb0 hb1 hb22
      subst hb0; subst hb1
      have hr1_len : r1.length = 21 := by omega
      have hdrop20 : r1.drop 20 = [0x87] := by
        have hlen_d : (r1.drop 20).length = 1 := by simp [hr1_len]
        cases hd : r1.drop 20 with
        | nil => simp [hd] at hlen_d
        | cons x xs =>
          cases xs with
          | cons _ _ => simp [hd] at hlen_d
          | nil =>
            have h1 : (r1.drop 20).getD 0 0 = r1.getD 20 0 := by
              simp only [List.getD_eq_getElem?_getD, List.getElem?_drop, Nat.add_zero]
            rw [hd] at h1; simp only [List.getD_cons_zero] at h1; rw [h1, hb22]
      have htake20 : (r1.take 20).length = 20 := by simp [hr1_len]
      have hg1 : getScriptOp (0xa9 :: 0x14 :: r1) = .ok 0xa9 [] (0x14 :: r1) := by unfold getScriptOp; rfl
      have hg2 : getScriptOp (0x14 :: r1) = .ok 0x14 (r1.take 20) [0x87] := by
        unfold getScriptOp; simp [show (0x14 : UInt8) ≤ 0x4e by decide, show (0x14 : UInt8) < 0x4c by decide, hr1_len]; exact hdrop20
      have hg3 : getScriptOp [0x87] = .ok 0x87 [] [] := by unfold getScriptOp; rfl
      have hna : NonAllocLe
          ({ steps := 3, sha256Bytes := 520, sha256Calls := 1,
             ripemd160Bytes := 32, ripemd160Calls := 1, stackCopyBytes := 40 } : Cost) c
          (evalScriptCost stack (0xa9 :: 0x14 :: r1) flags (realCostChecker tx nIn amount txdata) .base ed shc c).2 := by
        unfold evalScriptCost
        have hsz : ((SigVersion.base == .base || SigVersion.base == .witnessV0) &&
            decide ((0xa9 :: 0x14 :: r1).length > 10000)) = false := by simp [hr1_len]
        simp only [Bind.bind, Pure.pure, hsz, Bool.false_eq_true, ↓reduceIte, alloc]
        let st0 : EvalState :=
          { stack := stack, altstack := [], vfExec := ⟨0, none⟩, pbegincodehash := 0xa9 :: 0x14 :: r1,
            nOpCount := 0, opcodePos := 0,
            execdata := { ed with codeseparatorPos := 0xffffffff, codeseparatorPosInit := true } }
        let c0 : Cost :=
          { c with curAllocBytes := c.curAllocBytes + stackBytes stack,
                   peakAllocBytes := max c.peakAllocBytes (c.curAllocBytes + stackBytes stack) }
        let cc := realCostChecker tx nIn amount txdata
        have hlift : ∀ {d cEnd}, NonAllocLe d c0 cEnd →
            d.steps ≤ 3 → d.sha256Bytes ≤ 520 → d.sha256Calls ≤ 1 →
            d.ripemd160Bytes ≤ 32 → d.ripemd160Calls ≤ 1 → d.stackCopyBytes ≤ 40 →
            NonAllocLe ({ steps := 3, sha256Bytes := 520, sha256Calls := 1,
                          ripemd160Bytes := 32, ripemd160Calls := 1, stackCopyBytes := 40 } : Cost) c cEnd := by
          intro d cEnd ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13⟩ s1 s2 s3 s4 s5 s6
          dsimp only [c0] at a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13
          unfold NonAllocLe; dsimp only
          exact ⟨by omega, by omega, by omega, by omega, by omega, a6, a7, a8, a9, a10, a11, a12, by omega⟩
        have hloop : NonAllocLe
            ({ steps := 3, sha256Bytes := 520, sha256Calls := 1,
               ripemd160Bytes := 32, ripemd160Calls := 1, stackCopyBytes := 40 } : Cost) c
            (evalScriptLoopCost (0xa9 :: 0x14 :: r1) st0 flags cc .base shc c0).2 := by
          rw [evalScriptLoopCost_ok_op rfl hg1]; simp only [Bind.bind, Pure.pure]
          have h1 := (evalOneOpCost_p2sh_op st0 0xa9 [] (0x14 :: r1) flags cc shc c0
            (Or.inl rfl) (by decide) (fun _ => h520) (fun h => by cases h)).1
          cases (evalOneOpCost st0 0xa9 [] (0x14 :: r1) flags cc .base shc c0).1 with
          | error _ =>
            dsimp only
            exact hlift h1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          | ok p1 =>
            rcases p1 with ⟨st1, shc1⟩; dsimp only
            rw [evalScriptLoopCost_ok_op rfl hg2]; simp only [Bind.bind, Pure.pure]
            let c1 := (evalOneOpCost st0 0xa9 [] (0x14 :: r1) flags cc .base shc c0).2
            have h2 := evalOneOpCost_p2sh_op st1 0x14 (r1.take 20) [0x87] flags cc shc1 c1
              (Or.inr (Or.inl rfl)) (by omega) (fun h => by cases h) (fun h => by cases h)
            have h12 := nonAllocLe_trans h1 h2.1
            cases hr2 : (evalOneOpCost st1 0x14 (r1.take 20) [0x87] flags cc .base shc1 c1).1 with
            | error _ =>
              dsimp only
              exact hlift h12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            | ok p2 =>
              rcases p2 with ⟨st2, shc2⟩; dsimp only
              rw [evalScriptLoopCost_ok_op rfl hg3]; simp only [Bind.bind, Pure.pure]
              let c2 := (evalOneOpCost st1 0x14 (r1.take 20) [0x87] flags cc .base shc1 c1).2
              have h3 := (evalOneOpCost_p2sh_op st2 0x87 [] [] flags cc shc2 c2
                (Or.inr (Or.inr rfl)) (by decide) (fun h => by cases h)
                (fun _ => h2.2 rfl htake20 st2 shc2 hr2)).1
              have h123 := nonAllocLe_trans h12 h3
              cases (evalOneOpCost st2 0x87 [] [] flags cc .base shc2 c2).1 with
              | error _ =>
                dsimp only
                exact hlift h123 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
              | ok p3 =>
                rcases p3 with ⟨st3, shc3⟩; dsimp only
                have hnil : (evalScriptLoopCost [] st3 flags cc .base shc3
                    (evalOneOpCost st2 0x87 [] [] flags cc .base shc2 c2).2).2 =
                    (evalOneOpCost st2 0x87 [] [] flags cc .base shc2 c2).2 := by unfold evalScriptLoopCost; rfl
                rw [hnil]
                exact hlift h123 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        dsimp only [st0, c0, cc] at hloop
        cases (evalScriptLoopCost (0xa9 :: 0x14 :: r1) st0 flags cc .base shc c0).1 with
        | error _ => exact hloop
        | ok p => rcases p with ⟨stEnd, shc'⟩; dsimp only [free]; split <;> exact hloop
      rcases hna with ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13⟩
      refine ⟨⟨hdlGen.1, ?_⟩, fun s' ed' shc' hok =>
        ⟨(hpostGen s' ed' shc' hok).1, (hpostGen s' ed' shc' hok).2 hlen⟩⟩
      unfold Cost.le Cost.add; dsimp only
      exact ⟨n1, n2, n3, n4, n5, by omega, by omega, by omega, by omega, by omega,
        by omega, by omega, n13, by rw [hdlGen.1]; omega, hpkGen⟩

private theorem executeWitnessScriptCost_w0_bridge (hLoop : TightLoopPartitionProp)
    (stack : List (List UInt8)) (execScript : List UInt8) (flags : VerifyFlags)
    (tx : Tx) (nIn : Nat) (amount : Int64) (txdata : Option PrecomputedTxData)
    (ed : ExecData) (c : Cost)
    (hv : validPrevoutHashes tx) (hpre : ValidPrecomputedHashes txdata) :
    let res := executeWitnessScriptCost stack execScript flags .witnessV0 (realCostChecker tx nIn amount txdata) ed c
    ∃ (scLen : Nat) (part : OpPartition) (ecdsa : Nat) (peak : Nat),
      scLen = min execScript.length 10000 ∧ part.totalBytes ≤ scLen ∧
      part.hashOps + part.rollPickOps + part.stackCopyOps + ecdsa ≤ 201 ∧
      peak ≤ max (stackPeakCap stack) (stackBytes stack) ∧
      (stack.length ≤ 1000 → peak ≤ max (1003 * 544) (stackBytes stack)) ∧
      CostDeltaLe (preEvalCostDelta tx nIn .witnessV0 txdata scLen peak (stackStepExtra stack) part ecdsa) c res.2 := by
  unfold executeWitnessScriptCost
  simp only [show (SigVersion.witnessV0 == .tapscript) = false by decide,
    Bool.false_eq_true, ↓reduceIte, Bind.bind, Pure.pure]
  by_cases hany : stack.any (fun elem => decide (elem.length > 520)) = true
  · simp only [hany, ↓reduceIte]
    exact ⟨min execScript.length 10000, OpPartition.zero, 0, stackBytes stack, rfl,
      Nat.zero_le _, Nat.zero_le _, Nat.le_max_right _ _, fun _ => Nat.le_max_right _ _,
      costDeltaLe_withTempAlloc_pure_le _ _ c (Nat.le_refl _)⟩
  · have hanyf := Bool.eq_false_iff.mpr hany
    simp only [hanyf, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨part, ecdsa, hbytes, hopc, _, hdl, _⟩ :=
      evalScriptCost_of_loop hLoop stack execScript flags tx nIn amount txdata .witnessV0 ed SigHashCache.empty c
        (min execScript.length 10000) hv hpre (Or.inr rfl) (allItemsLe520_of_any_false hanyf) (by omega)
    rw [show min execScript.length (min execScript.length 10000) = min execScript.length 10000 by omega] at hbytes
    refine ⟨min execScript.length 10000, part, ecdsa, stackPeakCap stack, rfl, hbytes, hopc,
      Nat.le_max_left _ _, fun hl => by unfold stackPeakCap; simp only [hl, ↓reduceIte]; exact Nat.le_max_left _ _, ?_⟩
    cases (evalScriptCost stack execScript flags (realCostChecker tx nIn amount txdata) .witnessV0 ed SigHashCache.empty c).1 with
    | error _ => exact hdl
    | ok p =>
      rcases p with ⟨s', _, _⟩; dsimp only
      by_cases h1 : (s'.length != 1) = true
      · simp only [h1, ↓reduceIte]; exact hdl
      · simp only [Bool.eq_false_iff.mpr h1, Bool.false_eq_true, ↓reduceIte]
        cases s' with
        | nil => exact hdl
        | cons top r =>
          cases r with
          | nil => by_cases hcb : (!castToBool top) = true <;> simp only [hcb, Bool.false_eq_true, ↓reduceIte] <;> exact hdl
          | cons _ _ => exact hdl

private theorem executeWitnessScriptCost_tap_bridge (hLoop : TightLoopPartitionProp)
    (stack : List (List UInt8)) (execScript : List UInt8) (flags : VerifyFlags)
    (tx : Tx) (nIn : Nat) (amount : Int64) (txdata : Option PrecomputedTxData)
    (ed : ExecData) (c : Cost)
    (hv : validPrevoutHashes tx) (hpre : ValidPrecomputedHashes txdata) :
    let res := executeWitnessScriptCost stack execScript flags .tapscript (realCostChecker tx nIn amount txdata) ed c
    ∃ (part : OpPartition) (tapW : Nat) (peak : Nat),
      part.totalBytes ≤ execScript.length ∧ tapW ≤ ed.validationWeightLeft.toNat / 50 ∧
      tapW ≤ part.checksigOps ∧ peak ≤ max (1003 * 544) (stackBytes stack) ∧
      CostDeltaLe (tapEvalCostDelta tx nIn txdata peak 0 ed.outputHash.isNone part tapW) c res.2 := by
  unfold executeWitnessScriptCost
  simp only [beq_self_eq_true, ↓reduceIte, Bind.bind, Pure.pure]
  cases scanOpSuccessAux execScript with
  | none =>
    exact ⟨OpPartition.zero, 0, stackBytes stack, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _,
      Nat.le_max_right _ _, costDeltaLe_withTempAlloc_pure_le _ _ c (Nat.le_refl _)⟩
  | some b =>
    cases b with
    | true =>
      by_cases hd : flags.discourageOpSuccess = true <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] <;>
        exact ⟨OpPartition.zero, 0, stackBytes stack, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _,
          Nat.le_max_right _ _, costDeltaLe_withTempAlloc_pure_le _ _ c (Nat.le_refl _)⟩
    | false =>
      by_cases hgt : stack.length > 1000
      · simp only [hgt, ↓reduceIte]
        exact ⟨OpPartition.zero, 0, stackBytes stack, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _,
          Nat.le_max_right _ _, costDeltaLe_withTempAlloc_pure_le _ _ c (Nat.le_refl _)⟩
      · simp only [hgt, ↓reduceIte]
        by_cases hany : stack.any (fun elem => decide (elem.length > 520)) = true
        · simp only [hany, ↓reduceIte]
          exact ⟨OpPartition.zero, 0, stackBytes stack, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _,
            Nat.le_max_right _ _, costDeltaLe_withTempAlloc_pure_le _ _ c (Nat.le_refl _)⟩
        · have hanyf := Bool.eq_false_iff.mpr hany
          simp only [hanyf, Bool.false_eq_true, ↓reduceIte]
          obtain ⟨part, tapW, hbytes, hwLe, hwOps, hdl, _⟩ :=
            evalScriptCost_tap_of_loop hLoop stack execScript flags tx nIn amount txdata ed SigHashCache.empty c
              hv hpre (allItemsLe520_of_any_false hanyf) (by omega)
          refine ⟨part, tapW, 1003 * 544, hbytes, hwLe, hwOps, Nat.le_max_left _ _, ?_⟩
          cases (evalScriptCost stack execScript flags (realCostChecker tx nIn amount txdata) .tapscript ed SigHashCache.empty c).1 with
          | error _ => exact hdl
          | ok p =>
            rcases p with ⟨s', _, _⟩; dsimp only
            by_cases h1 : (s'.length != 1) = true
            · simp only [h1, ↓reduceIte]; exact hdl
            · simp only [Bool.eq_false_iff.mpr h1, Bool.false_eq_true, ↓reduceIte]
              cases s' with
              | nil => exact hdl
              | cons top r =>
                cases r with
                | nil => by_cases hcb : (!castToBool top) = true <;> simp only [hcb, Bool.false_eq_true, ↓reduceIte] <;> exact hdl
                | cons _ _ => exact hdl

private theorem signatureHashSchnorrCost_taproot_delta (ed : ExecData) (tx : Tx) (nIn : Nat)
    (ht : UInt8) (pre : PrecomputedTxData) (c : Cost)
    (hv : validPrevoutHashes tx) (hnone : ed.outputHash = none) :
    CostDeltaLe
      { sha256Bytes := 176 + tapSpentCap (some pre) nIn + singleOutHashBytes tx nIn, sha256Calls := 2 } c
      (signatureHashSchnorrCost ed tx nIn ht .taproot pre c).2 := by
  unfold signatureHashSchnorrCost; simp only [Bind.bind, Pure.pure]
  split
  · exact costDeltaLe_self _ c
  · refine costDeltaLe_mono ?_ (costDeltaLe_tickSha256 _ _ c)
    unfold Cost.le; dsimp only
    simp only [show (SigVersion.taproot == .tapscript) = false by decide, Bool.false_eq_true, ↓reduceIte]
    refine ⟨Nat.le_refl 0, ?_, ?_, Nat.le_refl 0, Nat.le_refl 0, Nat.le_refl 0, Nat.le_refl 0,
      Nat.le_refl 0, Nat.le_refl 0, Nat.le_refl 0, Nat.le_refl 0, Nat.le_refl 0, Nat.le_refl 0,
      Nat.le_refl 0, Nat.le_refl 0⟩
    · have h1 : (if ((ht &&& 0x80) != 0x80) = true then 128 + 4
          else match tx.vin[nIn]?, pre.spentOutputs[nIn]? with
            | some ti, some so => (serOutPoint ti.prevout).length + (serTxOut so).length + 4
            | _, _ => 0) ≤ tapSpentCap (some pre) nIn := by
        unfold tapSpentCap; dsimp only
        by_cases ha : ((ht &&& 0x80) != 0x80) = true
        · simp only [ha, ↓reduceIte]; cases pre.spentOutputs[nIn]? <;> dsimp only <;> omega
        · simp only [Bool.eq_false_iff.mpr ha, Bool.false_eq_true, ↓reduceIte]
          cases hti : tx.vin[nIn]? with
          | none => cases pre.spentOutputs[nIn]? <;> dsimp only <;> omega
          | some ti =>
            cases hso : pre.spentOutputs[nIn]? with
            | none => dsimp only; omega
            | some so =>
              dsimp only
              have hsp : (serOutPoint ti.prevout).length = 36 := by
                simp [serOutPoint, le32bytes, hv ti (List.mem_of_getElem? hti)]
              rw [hsp, serTxOut_length]
              exact Nat.le_trans (by omega : 36 + txOutSize so + 4 ≤ 40 + txOutSize so) (Nat.le_max_right _ _)
      have h2 : (if ((if ht == 0 then 1 else ht &&& 3) == 1) = true then 32 else 0) ≤ 32 := by
        by_cases hc : ((if ht == 0 then 1 else ht &&& 3) == 1) = true
        · simp only [hc, ↓reduceIte]; exact Nat.le_refl 32
        · simp only [Bool.eq_false_iff.mpr hc, Bool.false_eq_true, ↓reduceIte]; exact Nat.zero_le 32
      have h3 : (if ed.annexPresent = true then 32 else 0) ≤ 32 := by cases ed.annexPresent <;> simp
      have h4 : (if ((if ht == 0 then 1 else ht &&& 3) == 3 && decide (nIn < tx.vout.length)) = true then
          match ed.outputHash with
          | some _ => 32
          | none => match tx.vout[nIn]? with | some to_ => (serTxOut to_).length + 32 | none => 0
          else 0) ≤ singleOutHashBytes tx nIn := by
        by_cases hc : ((if ht == 0 then 1 else ht &&& 3) == 3 && decide (nIn < tx.vout.length)) = true
        · simp only [hc, ↓reduceIte, hnone]; unfold singleOutHashBytes
          cases tx.vout[nIn]? with
          | none => exact Nat.le_refl 0
          | some to_ => dsimp only; rw [serTxOut_length]; exact Nat.le_refl _
        · simp only [Bool.eq_false_iff.mpr hc, Bool.false_eq_true, ↓reduceIte]; exact Nat.zero_le _
      exact Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_right
        (Nat.add_le_add (Nat.add_le_add_left h1 (64 + 10)) h2) 1) h3) h4) 0) (by omega)
    · have h5 : (if ((if ht == 0 then 1 else ht &&& 3) == 3 && decide (nIn < tx.vout.length)) = true then
          match ed.outputHash with
          | some _ => 0
          | none => match tx.vout[nIn]? with | some _ => 1 | none => 0
          else 0) ≤ 1 := by
        by_cases hc : ((if ht == 0 then 1 else ht &&& 3) == 3 && decide (nIn < tx.vout.length)) = true
        · simp only [hc, ↓reduceIte]
          cases ed.outputHash with
          | none => cases tx.vout[nIn]? with | none => exact Nat.zero_le 1 | some _ => exact Nat.le_refl 1
          | some _ => exact Nat.zero_le 1
        · simp only [Bool.eq_false_iff.mpr hc, Bool.false_eq_true, ↓reduceIte]; exact Nat.zero_le 1
      exact Nat.add_le_add_left h5 1

private theorem checkSchnorr_keypath_bridge (tx : Tx) (nIn : Nat) (amount : Int64)
    (txdata : Option PrecomputedTxData) (sig program : List UInt8) (ed : ExecData) (c : Cost)
    (hv : validPrevoutHashes tx) (hnone : ed.outputHash = none) :
    let res := (realCostChecker tx nIn amount txdata).checkSchnorr sig program .taproot ed c
    ∃ (schnorr : Nat), schnorr ≤ 1 ∧ (schnorr = 1 → 64 ≤ sig.length) ∧
      CostDeltaLe
        { sha256Bytes := schnorr * (176 + tapSpentCap txdata nIn) +
            (if schnorr > 0 then singleOutHashBytes tx nIn else 0)
          sha256Calls := 2 * schnorr, schnorrChecks := schnorr, pubkeyParses := schnorr } c res.2 := by
  unfold realCostChecker; dsimp only
  by_cases hpk : (program.length != 32) = true
  · simp only [hpk, ↓reduceIte, Pure.pure]
    exact ⟨0, Nat.zero_le 1, (fun h => by cases h), costDeltaLe_self _ c⟩
  · simp only [Bool.eq_false_iff.mpr hpk, Bool.false_eq_true, ↓reduceIte]
    cases hp : parseSchnorrSig sig with
    | badSize => exact ⟨0, Nat.zero_le 1, (fun h => by cases h), costDeltaLe_self _ c⟩
    | badHashType => exact ⟨0, Nat.zero_le 1, (fun h => by cases h), costDeltaLe_self _ c⟩
    | ok sig64 ht =>
      have hsig64 : 64 ≤ sig.length := by
        unfold parseSchnorrSig at hp
        by_cases h64 : sig.length == 64
        · simp only [beq_iff_eq] at h64; omega
        · simp only [h64, Bool.false_eq_true, ↓reduceIte] at hp
          by_cases h65 : sig.length == 65
          · simp only [beq_iff_eq] at h65; omega
          · simp only [h65, Bool.false_eq_true, ↓reduceIte] at hp; cases hp
      cases txdata with
      | none => exact ⟨0, Nat.zero_le 1, (fun h => by cases h), costDeltaLe_self _ c⟩
      | some pre =>
        refine ⟨1, Nat.le_refl 1, fun _ => hsig64, ?_⟩
        simp only [Bind.bind, Pure.pure, Nat.one_mul, Nat.zero_lt_one, ↓reduceIte]
        have hsh := signatureHashSchnorrCost_taproot_delta ed tx nIn ht pre c hv hnone
        cases (signatureHashSchnorrCost ed tx nIn ht .taproot pre c).1 with
        | none =>
          refine costDeltaLe_mono ?_ hsh
          unfold Cost.le; dsimp only
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
        | some p =>
          rcases p with ⟨sh, ed'⟩; dsimp only
          have htick : CostDeltaLe { schnorrChecks := 1, pubkeyParses := 1 }
              (signatureHashSchnorrCost ed tx nIn ht .taproot pre c).2
              (tickSchnorr 1 (signatureHashSchnorrCost ed tx nIn ht .taproot pre c).2).2 := by
            refine ⟨rfl, ?_⟩; unfold Cost.le Cost.add tickSchnorr; dsimp only
            refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
          have hcomb := costDeltaLe_trans hsh htick rfl
          have hle : Cost.le
              (Cost.add { sha256Bytes := 176 + tapSpentCap (some pre) nIn + singleOutHashBytes tx nIn, sha256Calls := 2 }
                { schnorrChecks := 1, pubkeyParses := 1 })
              { sha256Bytes := 176 + tapSpentCap (some pre) nIn + singleOutHashBytes tx nIn,
                sha256Calls := 2, schnorrChecks := 1, pubkeyParses := 1 } := by
            unfold Cost.le Cost.add; dsimp only
            refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
          split <;> exact costDeltaLe_mono hle hcomb

inductive WitnessProgramOutcome (witness : List (List UInt8)) (witVer : Nat) (program : List UInt8)
    (isP2sh : Bool) (tx : Tx) (nIn : Nat) (txdata : Option PrecomputedTxData) (c c' : Cost) : Prop where
  | none (h : CostDeltaLe Cost.zero c c')
  | witnessV0 (scLen : Nat) (part : OpPartition) (ecdsa extraShaBytes extraShaCalls stepExtra peak : Nat)
      (hsc : scLen ≤ 10000) (hbytes : part.totalBytes ≤ scLen)
      (hopc : part.hashOps + part.rollPickOps + part.stackCopyOps + ecdsa ≤ 201)
      (hesha : extraShaBytes ≤ witnessTotalBytes witness) (hecalls : extraShaCalls ≤ 1)
      (hstep : stepExtra ≤ if witness.length ≤ 1000 then 0 else witness.length)
      (hpeakU : peak ≤ witnessProgramPeakCap witness)
      (hpeakS : witness.length ≤ 1000 → peak ≤ max (569632 + witnessTotalBytes witness) (24000 + witnessTotalBytes witness))
      (hcost : CostDeltaLe
        (Cost.add { sha256Bytes := extraShaBytes, sha256Calls := extraShaCalls }
          (preEvalCostDelta tx nIn .witnessV0 txdata scLen peak stepExtra part ecdsa)) c c')
  | taprootKeypath (schnorr annexBytes annexCalls peak : Nat)
      (hwv : witVer = 1) (hp32 : program.length = 32) (hnp2sh : isP2sh = false)
      (hsch : schnorr ≤ 1) (hschWit : schnorr = 1 → 64 ≤ witnessTotalBytes witness)
      (hannexSer : annexBytes ≤ witnessSerializeSize witness)
      (hannexTot : annexBytes ≤ witnessTotalBytes witness + 9) (hannexC : annexCalls ≤ 1)
      (hpeakU : peak ≤ witnessProgramPeakCap witness)
      (hpeakS : witness.length ≤ 1000 → peak ≤ 24000 + witnessTotalBytes witness)
      (hcost : CostDeltaLe
        { sha256Bytes := annexBytes + schnorr * (176 + tapSpentCap txdata nIn) +
            (if schnorr > 0 then singleOutHashBytes tx nIn else 0)
          sha256Calls := annexCalls + 2 * schnorr, schnorrChecks := schnorr,
          pubkeyParses := schnorr, peakAllocBytes := peak } c c')
  | taprootScriptpath (scriptLen : Nat) (part : OpPartition) (tapW setupShaBytes setupShaCalls peak : Nat)
      (hwv : witVer = 1) (hp32 : program.length = 32) (hnp2sh : isP2sh = false)
      (hser36 : 36 ≤ witnessSerializeSize witness) (hscWit : scriptLen ≤ witnessTotalBytes witness)
      (hbytes : part.totalBytes ≤ scriptLen) (htapW : tapW ≤ witnessSerializeSize witness / 50 + 1)
      (htapOps : tapW ≤ part.checksigOps) (hsetupSer : setupShaBytes ≤ 193 + 4 * witnessSerializeSize witness)
      (hsetupTot : setupShaBytes ≤ 16595 + witnessTotalBytes witness) (hsetupC : setupShaCalls ≤ 131)
      (hpeakU : peak ≤ witnessProgramPeakCap witness)
      (hpeakS : witness.length ≤ 1000 → peak ≤ max (569632 + witnessTotalBytes witness) (24000 + witnessTotalBytes witness))
      (hcost : CostDeltaLe
        (Cost.add { steps := 1, sha256Bytes := setupShaBytes, sha256Calls := setupShaCalls,
                    tapTweaks := 1, pubkeyParses := 2 }
          (tapEvalCostDelta tx nIn txdata peak 0 true part tapW)) c c')

private theorem verifyTaprootKeypath_bridge
    (witness : List (List UInt8)) (sig : List UInt8) (ed1 : ExecData) (program : List UInt8)
    (tx : Tx) (nIn : Nat) (amount : Int64) (txdata : Option PrecomputedTxData) (c c1 : Cost)
    (annexB annexC : Nat) (m : CostM (Except ScriptError Unit))
    (hv : validPrevoutHashes tx) (hprog : program.length = 32)
    (hannexC : annexC ≤ 1)
    (hannexSerPay : annexB + witnessSerPayload [sig] ≤ witnessSerPayload witness.reverse)
    (hannexTotDiff : annexB ≤ (if annexC = 0 then 0 else 9) + (witnessTotalBytes witness.reverse - witnessTotalBytes [sig]))
    (htot1 : witnessTotalBytes [sig] ≤ witnessTotalBytes witness.reverse)
    (hed1None : ed1.outputHash = none)
    (hdlA : CostDeltaLe { sha256Bytes := annexB, sha256Calls := annexC } c c1)
    (hm : ∀ s0, (m s0).2 = ((realCostChecker tx nIn amount txdata).checkSchnorr sig program .taproot ed1 s0).2) :
    WitnessProgramOutcome witness 1 program false tx nIn txdata c
      (withTempAlloc (stackBytes witness.reverse) m c1).2 := by
  have hsb_eq : stackBytes witness.reverse = stackBytes witness := stackBytes_reverse witness
  have htot_eq : witnessTotalBytes witness.reverse = witnessTotalBytes witness := witnessTotalBytes_reverse witness
  have hser_eq : witnessSerializeSize witness.reverse = witnessSerializeSize witness := witnessSerializeSize_reverse witness
  have hsb_peakU : stackBytes witness ≤ witnessProgramPeakCap witness := by unfold witnessProgramPeakCap; omega
  have hsb_peakS : witness.length ≤ 1000 → stackBytes witness ≤ 24000 + witnessTotalBytes witness := by
    intro hl; rw [stackBytes_eq]; omega
  have hannexSer : annexB ≤ witnessSerializeSize witness := by
    rw [← hser_eq]; unfold witnessSerializeSize; change annexB ≤ compactSizeLen _ + witnessSerPayload _; omega
  have hannexTot : annexB ≤ witnessTotalBytes witness + 9 := by
    rw [← htot_eq]; split at hannexTotDiff <;> omega
  let s0 : Cost :=
    { c1 with curAllocBytes := c1.curAllocBytes + stackBytes witness.reverse,
              peakAllocBytes := max c1.peakAllocBytes (c1.curAllocBytes + stackBytes witness.reverse) }
  obtain ⟨schnorr, hschLe, hsch64, hdlSch⟩ :=
    checkSchnorr_keypath_bridge tx nIn amount txdata sig program ed1 s0 hv hed1None
  have hschWit : schnorr = 1 → 64 ≤ witnessTotalBytes witness := by
    intro h1; have := hsch64 h1
    have hnil : witnessTotalBytes [] = 0 := rfl
    rw [htot_eq, witnessTotalBytes_cons, hnil] at htot1; omega
  have hinner : CostDeltaLe
      { sha256Bytes := schnorr * (176 + tapSpentCap txdata nIn) + (if schnorr > 0 then singleOutHashBytes tx nIn else 0),
        sha256Calls := 2 * schnorr, schnorrChecks := schnorr, pubkeyParses := schnorr } s0 (m s0).2 := by
    rw [hm s0]; exact hdlSch
  have hcomb := costDeltaLe_trans hdlA (costDeltaLe_withTempAlloc_at (n := stackBytes witness.reverse) (c := c1) rfl hinner) rfl
  refine .taprootKeypath schnorr annexB annexC (stackBytes witness) rfl hprog rfl hschLe hschWit
    hannexSer hannexTot hannexC hsb_peakU hsb_peakS (costDeltaLe_mono ?_ hcomb)
  unfold Cost.le Cost.add; dsimp only; rw [hsb_eq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

private theorem verifyTaprootScriptpath_bridge (hLoop : TightLoopPartitionProp)
    (witness : List (List UInt8)) (control script : List UInt8) (restStack : List (List UInt8))
    (ed1 : ExecData) (program : List UInt8) (flags : VerifyFlags)
    (tx : Tx) (nIn : Nat) (amount : Int64) (txdata : Option PrecomputedTxData) (c c1 : Cost)
    (annexB annexC : Nat)
    (hv : validPrevoutHashes tx) (hpre : ValidPrecomputedHashes txdata) (hprog : program.length = 32)
    (hannexC : annexC ≤ 1)
    (hannexSerPay : annexB + witnessSerPayload (control :: script :: restStack) ≤ witnessSerPayload witness.reverse)
    (hannexTotDiff : annexB ≤ (if annexC = 0 then 0 else 9) + (witnessTotalBytes witness.reverse - witnessTotalBytes (control :: script :: restStack)))
    (htot1 : witnessTotalBytes (control :: script :: restStack) ≤ witnessTotalBytes witness.reverse)
    (hsb1 : stackBytes (control :: script :: restStack) ≤ stackBytes witness.reverse)
    (hed1None : ed1.outputHash = none)
    (hdlA : CostDeltaLe { sha256Bytes := annexB, sha256Calls := annexC } c c1) :
    WitnessProgramOutcome witness 1 program false tx nIn txdata c
      (((if control.length < 33 || control.length > 33 + 32 * 128 || (control.length - 33) % 32 != 0 then
          withTempAlloc (stackBytes witness.reverse) (pure (.error .taprootWrongControlSize))
        else do
          let leafVer := control.getD 0 0 &&& 0xfe
          tickSha256 (64 + 1 + (serBytes script).length) 1
          let pathLen := (control.length - 33) / 32
          tickSha256 (pathLen * (64 + 64)) pathLen
          tickSha256 128 1
          let tapleafHash := computeTapleafHash leafVer script
          let tapOk ← (realCostChecker tx nIn amount txdata).verifyTaprootCommitment control program tapleafHash
          if !tapOk then withTempAlloc (stackBytes witness.reverse) (pure (.error .witnessProgramMismatch))
          else
            let execdata2 := { ed1 with tapleafHashInit := true, tapleafHash := tapleafHash }
            if leafVer == 0xc0 then
              let execdata3 :=
                { execdata2 with
                    validationWeightLeftInit := true,
                    validationWeightLeft := (witnessSerializeSize witness : Int) + 50 }
              withTempAlloc (24 + control.length + 24 + script.length)
                (executeWitnessScriptCost restStack script flags .tapscript (realCostChecker tx nIn amount txdata) execdata3)
            else if flags.discourageUpgradableTaprootVersion then
              withTempAlloc (stackBytes witness.reverse) (pure (.error .discourageUpgradableTaprootVersion))
            else withTempAlloc (stackBytes witness.reverse) (pure (.ok ()))) : CostM (Except ScriptError Unit)) c1).2 := by
  have hsb_eq : stackBytes witness.reverse = stackBytes witness := stackBytes_reverse witness
  have htot_eq : witnessTotalBytes witness.reverse = witnessTotalBytes witness := witnessTotalBytes_reverse witness
  have hser_eq : witnessSerializeSize witness.reverse = witnessSerializeSize witness := witnessSerializeSize_reverse witness
  have hsb_peakU : stackBytes witness ≤ witnessProgramPeakCap witness := by unfold witnessProgramPeakCap; omega
  have hsb_peakS : witness.length ≤ 1000 → stackBytes witness ≤ 24000 + witnessTotalBytes witness := by
    intro hl; rw [stackBytes_eq]; omega
  have hannexSer : annexB ≤ witnessSerializeSize witness := by
    rw [← hser_eq]; unfold witnessSerializeSize; change annexB ≤ compactSizeLen _ + witnessSerPayload _; omega
  have hannexTot : annexB ≤ witnessTotalBytes witness + 9 := by
    rw [← htot_eq]; split at hannexTotDiff <;> omega
  by_cases hctrl : (decide (control.length < 33) || decide (control.length > 33 + 32 * 128) ||
      (control.length - 33) % 32 != 0) = true
  · simp only [hctrl, ↓reduceIte]
    have hcomb := costDeltaLe_trans hdlA
      (costDeltaLe_withTempAlloc_pure_le (d := { peakAllocBytes := stackBytes witness }) (stackBytes witness.reverse)
        (Except.error ScriptError.taprootWrongControlSize : Except ScriptError Unit) c1 (by rw [hsb_eq]; exact Nat.le_refl _)) rfl
    refine .taprootKeypath 0 annexB annexC (stackBytes witness) rfl hprog rfl (Nat.zero_le 1) (fun h => by cases h)
      hannexSer hannexTot hannexC hsb_peakU hsb_peakS (costDeltaLe_mono ?_ hcomb)
    unfold Cost.le Cost.add; dsimp only
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
  · have hctrlf := Bool.eq_false_iff.mpr hctrl
    simp only [hctrlf, Bool.false_eq_true, ↓reduceIte, Bind.bind, Pure.pure]
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, bne_eq_false_iff_eq] at hctrlf
    let pathLen := (control.length - 33) / 32
    have hserPay1 : witnessSerPayload (control :: script :: restStack) =
        compactSizeLen control.length + control.length +
        (compactSizeLen script.length + script.length) + witnessSerPayload restStack := by
      rw [witnessSerPayload_cons, witnessSerPayload_cons]; omega
    have htot1Eq : witnessTotalBytes (control :: script :: restStack) =
        control.length + script.length + witnessTotalBytes restStack := by
      rw [witnessTotalBytes_cons, witnessTotalBytes_cons]; omega
    have hsb1Eq : stackBytes (control :: script :: restStack) =
        (24 + control.length + 24 + script.length) + stackBytes restStack := by
      rw [stackBytes_cons, stackBytes_cons]; omega
    have hser36 : 36 ≤ witnessSerializeSize witness := by
      rw [← hser_eq]; unfold witnessSerializeSize
      change 36 ≤ compactSizeLen witness.reverse.length + witnessSerPayload witness.reverse
      have := compactSizeLen_pos witness.reverse.length; have := compactSizeLen_pos control.length
      have := compactSizeLen_pos script.length; omega
    have hscWit : script.length ≤ witnessTotalBytes witness := by rw [← htot_eq]; omega
    let setupB := annexB + (64 + 1 + (serBytes script).length) + pathLen * (64 + 64) + 128
    let setupC := annexC + 1 + pathLen + 1
    have hsetupC : setupC ≤ 131 := by dsimp only [setupC, pathLen]; omega
    have hsetupSer : setupB ≤ 193 + 4 * witnessSerializeSize witness := by
      dsimp only [setupB, pathLen]; rw [serBytes_length, ← hser_eq]
      unfold witnessSerializeSize
      change annexB + (64 + 1 + (compactSizeLen script.length + script.length)) +
        (control.length - 33) / 32 * (64 + 64) + 128 ≤
        193 + 4 * (compactSizeLen witness.reverse.length + witnessSerPayload witness.reverse)
      omega
    have hsetupTot : setupB ≤ 16595 + witnessTotalBytes witness := by
      dsimp only [setupB, pathLen]; rw [serBytes_length, ← htot_eq]
      have := compactSizeLen_le_9 script.length; split at hannexTotDiff <;> omega
    let c2 := (tickTapTweak 1 (tickSha256 128 1 (tickSha256 (pathLen * (64 + 64)) pathLen
      (tickSha256 (64 + 1 + (serBytes script).length) 1 c1).2).2).2).2
    have hdlSetup : CostDeltaLe
        { steps := 1, sha256Bytes := setupB, sha256Calls := setupC, tapTweaks := 1, pubkeyParses := 2 } c c2 := by
      have h1 := costDeltaLe_trans hdlA (costDeltaLe_tickSha256 (64 + 1 + (serBytes script).length) 1 c1) rfl
      have h2 := costDeltaLe_trans h1 (costDeltaLe_tickSha256 (pathLen * (64 + 64)) pathLen _) rfl
      have h3 := costDeltaLe_trans h2 (costDeltaLe_tickSha256 128 1 _) rfl
      have h4 := costDeltaLe_trans h3 (costDeltaLe_tickTapTweak _) rfl
      refine costDeltaLe_mono ?_ h4
      unfold Cost.le Cost.add; dsimp only [setupB, setupC]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
    have hfail : ∀ (x : Except ScriptError Unit),
        WitnessProgramOutcome witness 1 program false tx nIn txdata c
          (withTempAlloc (stackBytes witness.reverse) (pure x) c2).2 := by
      intro x
      have hcomb := costDeltaLe_trans hdlSetup
        (costDeltaLe_withTempAlloc_pure_le (d := { peakAllocBytes := stackBytes witness }) (stackBytes witness.reverse) x c2 (by rw [hsb_eq]; exact Nat.le_refl _)) rfl
      refine .taprootScriptpath script.length OpPartition.zero 0 setupB setupC (stackBytes witness)
        rfl hprog rfl hser36 hscWit (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)
        hsetupSer hsetupTot hsetupC hsb_peakU (fun hl => Nat.le_trans (hsb_peakS hl) (Nat.le_max_right _ _))
        (costDeltaLe_mono ?_ hcomb)
      unfold Cost.le Cost.add tapEvalCostDelta; dsimp only
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
    dsimp only [realCostChecker, tickTapTweak] at hdlSetup hfail ⊢
    simp only [Bind.bind, Pure.pure] at hdlSetup hfail ⊢
    by_cases htok : (!Secp256k1.verifyTaprootCommitment control program (computeTapleafHash (control.getD 0 0 &&& 0xfe) script)) = true
    · simp only [htok, ↓reduceIte]; exact hfail (.error .witnessProgramMismatch)
    · simp only [Bool.eq_false_iff.mpr htok, Bool.false_eq_true, ↓reduceIte]
      by_cases hlv : ((control.getD 0 0 &&& 0xfe) == 0xc0) = true
      · simp only [hlv, ↓reduceIte]
        let ed3 : ExecData :=
          { ed1 with tapleafHashInit := true, tapleafHash := computeTapleafHash (control.getD 0 0 &&& 0xfe) script,
                     validationWeightLeftInit := true,
                     validationWeightLeft := (witnessSerializeSize witness : Int) + 50 }
        let pad := 24 + control.length + 24 + script.length
        let s0 : Cost :=
          { c2 with curAllocBytes := c2.curAllocBytes + pad,
                    peakAllocBytes := max c2.peakAllocBytes (c2.curAllocBytes + pad) }
        obtain ⟨part, tapW, peakIn, hbytes, hwLe, hwOps, hpkIn, hdlTap⟩ :=
          executeWitnessScriptCost_tap_bridge hLoop restStack script flags tx nIn amount txdata ed3 s0 hv hpre
        have hwLe' : tapW ≤ witnessSerializeSize witness / 50 + 1 := by
          have : ed3.validationWeightLeft.toNat = witnessSerializeSize witness + 50 := by dsimp only [ed3]; omega
          rw [this] at hwLe; omega
        have hed3None : ed3.outputHash.isNone = true := by dsimp only [ed3]; rw [hed1None]; rfl
        rw [hed3None] at hdlTap
        have hcomb := costDeltaLe_trans hdlSetup (costDeltaLe_withTempAlloc_at (n := pad) (c := c2) rfl hdlTap) rfl
        have hpeakU : pad + peakIn ≤ witnessProgramPeakCap witness := by
          unfold witnessProgramPeakCap
          have : pad ≤ stackBytes witness := by rw [← hsb_eq]; omega
          have : pad + stackBytes restStack ≤ stackBytes witness := by rw [← hsb_eq]; omega
          omega
        have hpeakS : witness.length ≤ 1000 →
            pad + peakIn ≤ max (569632 + witnessTotalBytes witness) (24000 + witnessTotalBytes witness) := by
          intro hl
          have : pad + 1003 * 544 ≤ 569632 + witnessTotalBytes witness := by dsimp only [pad]; rw [← htot_eq]; omega
          have : pad + stackBytes restStack ≤ 24000 + witnessTotalBytes witness := by
            have := hsb_peakS hl; rw [← hsb_eq] at this; omega
          omega
        refine .taprootScriptpath script.length part tapW setupB setupC (pad + peakIn)
          rfl hprog rfl hser36 hscWit hbytes hwLe' hwOps hsetupSer hsetupTot hsetupC hpeakU hpeakS
          (costDeltaLe_mono ?_ hcomb)
        unfold Cost.le Cost.add tapEvalCostDelta; dsimp only
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
      · simp only [Bool.eq_false_iff.mpr hlv, Bool.false_eq_true, ↓reduceIte]
        by_cases hdisc : flags.discourageUpgradableTaprootVersion = true
        · simp only [hdisc, ↓reduceIte]; exact hfail (.error .discourageUpgradableTaprootVersion)
        · simp only [Bool.eq_false_iff.mpr hdisc, Bool.false_eq_true, ↓reduceIte]; exact hfail (.ok ())

theorem verifyTaprootCost_bridge (hLoop : TightLoopPartitionProp)
    (witness : List (List UInt8)) (program : List UInt8) (flags : VerifyFlags)
    (tx : Tx) (nIn : Nat) (amount : Int64) (txdata : Option PrecomputedTxData) (c : Cost)
    (hv : validPrevoutHashes tx) (hpre : ValidPrecomputedHashes txdata)
    (hprog : program.length = 32) :
    WitnessProgramOutcome witness 1 program false tx nIn txdata c
      (verifyWitnessProgramCost witness 1 program flags (realCostChecker tx nIn amount txdata) false c).2 := by
  unfold verifyWitnessProgramCost
  simp only [show (1 == 0) = false by decide, beq_self_eq_true, hprog, Bool.not_false,
    Bool.and_self, Bool.false_eq_true, ↓reduceIte, Bind.bind, Pure.pure]
  cases flags.taproot with
  | false =>
    have hsb_eq : stackBytes witness.reverse = stackBytes witness := stackBytes_reverse witness
    have hsb_peakU : stackBytes witness ≤ witnessProgramPeakCap witness := by unfold witnessProgramPeakCap; omega
    have hsb_peakS : witness.length ≤ 1000 → stackBytes witness ≤ 24000 + witnessTotalBytes witness := by
      intro hl; rw [stackBytes_eq]; omega
    have hdl := costDeltaLe_withTempAlloc_pure_le (d := { peakAllocBytes := stackBytes witness })
      (stackBytes witness.reverse) (Except.ok () : Except ScriptError Unit) c (by rw [hsb_eq]; exact Nat.le_refl _)
    refine .taprootKeypath 0 0 0 (stackBytes witness) rfl hprog rfl (Nat.zero_le 1) (fun h => by cases h)
      (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) hsb_peakU hsb_peakS (costDeltaLe_mono ?_ hdl)
    unfold Cost.le; dsimp only
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    by_cases hemp : witness.reverse.isEmpty = true
    · simp only [hemp, ↓reduceIte]; exact .none (costDeltaLe_zero c)
    · simp only [Bool.eq_false_iff.mpr hemp, Bool.false_eq_true, ↓reduceIte]
      cases hrev : witness.reverse with
      | nil => simp [hrev] at hemp
      | cons a r =>
        cases r with
        | nil =>
          dsimp only
          rw [show stackBytes [a] = stackBytes witness.reverse by rw [hrev]]
          exact verifyTaprootKeypath_bridge witness a
            { ({} : ExecData) with annexInit := true, annexPresent := false }
            program tx nIn amount txdata c c 0 0 _ hv hprog
            (Nat.zero_le 1) (by rw [hrev]; omega) (by rw [hrev]; omega)
            (by rw [hrev]; exact Nat.le_refl _) rfl (costDeltaLe_self _ c)
            (fun s0 => by cases ((realCostChecker tx nIn amount txdata).checkSchnorr a program .taproot { annexInit := true } s0).1 <;> rfl)
        | cons b rest =>
          dsimp only
          by_cases ha : (!a.isEmpty && a.getD 0 0 == 0x50) = true
          · simp only [ha, ↓reduceIte]
            cases rest with
            | nil =>
              dsimp only
              rw [show stackBytes [a, b] = stackBytes witness.reverse by rw [hrev]]
              exact verifyTaprootKeypath_bridge witness b
                { ({} : ExecData) with annexInit := true, annexPresent := true, annexHash := sha256 (serBytes a) }
                program tx nIn amount txdata c (tickSha256 (serBytes a).length 1 c).2 (serBytes a).length 1 _
                hv hprog (Nat.le_refl 1)
                (by simp only [hrev, witnessSerPayload_cons, serBytes_length]; omega)
                (by simp only [hrev, witnessTotalBytes_cons, serBytes_length, show ¬ ((1 : Nat) = 0) by decide, ↓reduceIte]
                    have := compactSizeLen_le_9 a.length; omega)
                (by simp only [hrev, witnessTotalBytes_cons]; omega)
                rfl (costDeltaLe_tickSha256 _ 1 c)
                (fun s0 => by cases ((realCostChecker tx nIn amount txdata).checkSchnorr b program .taproot
                  { annexInit := true, annexPresent := true, annexHash := sha256 (serBytes a) } s0).1 <;> rfl)
            | cons s rs =>
              dsimp only
              have hsp := verifyTaprootScriptpath_bridge hLoop witness b s rs
                { ({} : ExecData) with annexInit := true, annexPresent := true, annexHash := sha256 (serBytes a) }
                program flags tx nIn amount txdata c (tickSha256 (serBytes a).length 1 c).2 (serBytes a).length 1
                hv hpre hprog (Nat.le_refl 1)
                (by simp only [hrev, witnessSerPayload_cons, serBytes_length]; omega)
                (by simp only [hrev, witnessTotalBytes_cons, serBytes_length, show ¬ ((1 : Nat) = 0) by decide, ↓reduceIte]
                    have := compactSizeLen_le_9 a.length; omega)
                (by simp only [hrev, witnessTotalBytes_cons]; omega)
                (by simp only [hrev, stackBytes_cons]; omega) rfl (costDeltaLe_tickSha256 _ 1 c)
              simpa only [hrev, Bind.bind, Pure.pure] using hsp
          · simp only [Bool.eq_false_iff.mpr ha, Bool.false_eq_true, ↓reduceIte]
            have hsp := verifyTaprootScriptpath_bridge hLoop witness a b rest
              { ({} : ExecData) with annexInit := true, annexPresent := false }
              program flags tx nIn amount txdata c c 0 0 hv hpre hprog
              (Nat.zero_le 1) (by rw [hrev]; omega) (by rw [hrev]; omega)
              (by rw [hrev]; exact Nat.le_refl _) (by rw [hrev]; exact Nat.le_refl _) rfl (costDeltaLe_self _ c)
            simpa only [hrev, Bind.bind, Pure.pure] using hsp

theorem verifyWitnessProgramCost_bridge (hLoop : TightLoopPartitionProp)
    (witness : List (List UInt8)) (witVer : Nat) (program : List UInt8)
    (flags : VerifyFlags) (tx : Tx) (nIn : Nat) (amount : Int64)
    (txdata : Option PrecomputedTxData) (isP2sh : Bool) (c : Cost)
    (hv : validPrevoutHashes tx) (hpre : ValidPrecomputedHashes txdata) :
    WitnessProgramOutcome witness witVer program isP2sh tx nIn txdata c
      (verifyWitnessProgramCost witness witVer program flags (realCostChecker tx nIn amount txdata) isP2sh c).2 := by
  have hsb_eq := stackBytes_reverse witness
  have htot_eq := witnessTotalBytes_reverse witness
  have hlen_eq : witness.reverse.length = witness.length := List.length_reverse
  have hsb_peakU : stackBytes witness ≤ witnessProgramPeakCap witness := by unfold witnessProgramPeakCap; omega
  have hsb_peakS : witness.length ≤ 1000 → stackBytes witness ≤ 24000 + witnessTotalBytes witness := by
    intro hl; rw [stackBytes_eq]; omega
  by_cases hw0 : (witVer == 0) = true
  · cases beq_iff_eq.mp hw0
    unfold verifyWitnessProgramCost; simp only [beq_self_eq_true, ↓reduceIte, Bind.bind, Pure.pure]
    by_cases hp32 : (program.length == 32) = true
    · simp only [hp32, ↓reduceIte]
      cases hrev : witness.reverse with
      | nil => exact .none (costDeltaLe_zero c)
      | cons execScript restStack =>
        have htot_cons : execScript.length + witnessTotalBytes restStack = witnessTotalBytes witness := by
          rw [← htot_eq, hrev, witnessTotalBytes_cons]
        have hsb_cons : 24 + execScript.length + stackBytes restStack = stackBytes witness := by
          rw [← hsb_eq, hrev, stackBytes_cons]
        have hlen_cons : restStack.length + 1 = witness.length := by rw [← hlen_eq, hrev, List.length_cons]
        have htick := costDeltaLe_tickSha256 execScript.length 1 c
        let c1 := (tickSha256 execScript.length 1 c).2
        by_cases hmm : (sha256 execScript != program) = true
        · simp only [hmm, ↓reduceIte]
          have hcomb := costDeltaLe_trans htick
            (costDeltaLe_withTempAlloc_pure_le (d := { peakAllocBytes := stackBytes witness })
              (stackBytes (execScript :: restStack)) (Except.error ScriptError.witnessProgramMismatch : Except ScriptError Unit) c1
              (by rw [← hrev, hsb_eq]; exact Nat.le_refl _)) rfl
          refine .witnessV0 0 OpPartition.zero 0 execScript.length 1 0 (stackBytes witness)
            (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (by omega) (Nat.le_refl 1)
            (Nat.zero_le _) hsb_peakU (fun hl => Nat.le_trans (hsb_peakS hl) (Nat.le_max_right _ _))
            (costDeltaLe_mono ?_ hcomb)
          unfold Cost.le Cost.add preEvalCostDelta; dsimp only
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
        · simp only [Bool.eq_false_iff.mpr hmm, Bool.false_eq_true, ↓reduceIte]
          let pad := 24 + execScript.length
          let s0 : Cost :=
            { c1 with curAllocBytes := c1.curAllocBytes + pad,
                      peakAllocBytes := max c1.peakAllocBytes (c1.curAllocBytes + pad) }
          obtain ⟨scLen, part, ecdsa, peakIn, hscEq, hbytes, hopc, hpkUIn, hpkSIn, hdlW0⟩ :=
            executeWitnessScriptCost_w0_bridge hLoop restStack execScript flags tx nIn amount txdata {} s0 hv hpre
          have hcomb := costDeltaLe_trans htick (costDeltaLe_withTempAlloc_at (n := pad) (c := c1) rfl hdlW0) rfl
          have hpeakU : pad + peakIn ≤ witnessProgramPeakCap witness := by
            unfold witnessProgramPeakCap
            have : stackPeakCap restStack ≤ max (1003 * 544) (stackBytes restStack + max 1632 (25 + restStack.length)) := by
              unfold stackPeakCap; split <;> omega
            omega
          have hpeakS : witness.length ≤ 1000 →
              pad + peakIn ≤ max (569632 + witnessTotalBytes witness) (24000 + witnessTotalBytes witness) := by
            intro hl; have := hpkSIn (by omega); have := hsb_peakS hl; omega
          have hstepLe : stackStepExtra restStack ≤ if witness.length ≤ 1000 then 0 else witness.length := by
            unfold stackStepExtra; split <;> split <;> omega
          refine .witnessV0 scLen part ecdsa execScript.length 1 (stackStepExtra restStack) (pad + peakIn)
            (by omega) hbytes hopc (by omega) (Nat.le_refl 1) hstepLe hpeakU hpeakS (costDeltaLe_mono ?_ hcomb)
          unfold Cost.le Cost.add preEvalCostDelta; dsimp only
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
    · simp only [Bool.eq_false_iff.mpr hp32, Bool.false_eq_true, ↓reduceIte]
      by_cases hp20 : (program.length == 20) = true
      · simp only [hp20, ↓reduceIte]
        by_cases hl2 : (witness.reverse.length != 2) = true
        · simp only [hl2, ↓reduceIte]
          have hta := costDeltaLe_withTempAlloc_pure_le (d := { peakAllocBytes := stackBytes witness })
            (stackBytes witness.reverse) (Except.error ScriptError.witnessProgramMismatch : Except ScriptError Unit) c (by rw [hsb_eq]; exact Nat.le_refl _)
          refine .witnessV0 0 OpPartition.zero 0 0 0 0 (stackBytes witness)
            (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)
            (Nat.zero_le _) hsb_peakU (fun hl => Nat.le_trans (hsb_peakS hl) (Nat.le_max_right _ _))
            (costDeltaLe_mono ?_ hta)
          unfold Cost.le Cost.add preEvalCostDelta; dsimp only
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
        · have hl2eq : witness.reverse.length = 2 := bne_eq_false_iff_eq.mp (Bool.eq_false_iff.mpr hl2)
          simp only [Bool.eq_false_iff.mpr hl2, Bool.false_eq_true, ↓reduceIte]
          obtain ⟨scLen, part, ecdsa, peakIn, hscEq, hbytes, hopc, _, hpkSIn, hdlW0⟩ :=
            executeWitnessScriptCost_w0_bridge hLoop witness.reverse ([0x76, 0xa9, 0x14] ++ program ++ [0x88, 0xac])
              flags tx nIn amount txdata {} c hv hpre
          have hpeakInLe : peakIn ≤ max (1003 * 544) (stackBytes witness) := by have h := hpkSIn (by omega); rwa [hsb_eq] at h
          have hstep0 : stackStepExtra witness.reverse = 0 := by unfold stackStepExtra; simp [hl2eq]
          rw [hstep0] at hdlW0
          refine .witnessV0 scLen part ecdsa 0 0 0 peakIn (by omega) hbytes hopc (Nat.zero_le _) (Nat.zero_le _)
            (Nat.zero_le _) (by unfold witnessProgramPeakCap; omega)
            (fun hl => by have := hsb_peakS hl; omega) (costDeltaLe_mono ?_ hdlW0)
          unfold Cost.le Cost.add preEvalCostDelta; dsimp only
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
      · simp only [Bool.eq_false_iff.mpr hp20, Bool.false_eq_true, ↓reduceIte]; exact .none (costDeltaLe_zero c)
  · by_cases htap : (witVer == 1 && program.length == 32 && !isP2sh) = true
    · simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at htap
      rcases htap with ⟨⟨rfl, hp32⟩, rfl⟩
      exact verifyTaprootCost_bridge hLoop witness program flags tx nIn amount txdata c hv hpre hp32
    · have hzero : (verifyWitnessProgramCost witness witVer program flags (realCostChecker tx nIn amount txdata) isP2sh c).2 = c := by
        unfold verifyWitnessProgramCost
        simp only [Bool.eq_false_iff.mpr hw0, Bool.eq_false_iff.mpr htap, Bool.false_eq_true, ↓reduceIte]
        split
        · rfl
        · split <;> rfl
      rw [hzero]; exact .none (costDeltaLe_zero c)

inductive VerifyScriptOutcome (scriptSig scriptPubKey : List UInt8) (witness : List (List UInt8))
    (flags : VerifyFlags) (tx : Tx) (nIn : Nat) (txdata : Option PrecomputedTxData) (c c' : Cost) : Prop where
  | legacy (ssLen spkLen : Nat) (part0 part1 : OpPartition) (ecdsa0 ecdsa1 : Nat)
      (ssPush : Bool) (extraSteps extraStackCopy : Nat)
      (hssLen : ssLen = min scriptSig.length 10000) (hspkLen : spkLen = min scriptPubKey.length 10000)
      (hspo : flags.sigPushOnly = true → ssPush = true)
      (hpushT : ssPush = true → part0 = OpPartition.zero ∧ ecdsa0 = 0 ∧ extraSteps ≤ ssLen ∧ extraStackCopy ≤ ssLen)
      (hpushF : ssPush = false → extraSteps = 0 ∧ extraStackCopy = 0 ∧ part0.totalBytes ≤ ssLen ∧
        part0.hashOps + part0.rollPickOps + part0.stackCopyOps + ecdsa0 ≤ 201 ∧
        part0.hashOps + part0.rollPickOps + part0.stackCopyOps + ecdsa0 ≤ 4 * ssLen)
      (hbytes1 : part1.totalBytes ≤ spkLen)
      (hopc1 : part1.hashOps + part1.rollPickOps + part1.stackCopyOps + ecdsa1 ≤ 201)
      (hcost : CostDeltaLe
        (Cost.add { steps := extraSteps, stackCopyBytes := extraStackCopy, peakAllocBytes := 1090176 }
          (Cost.add (preEvalCostDelta tx nIn .base txdata ssLen 1090176 0 part0 ecdsa0)
            (preEvalCostDelta tx nIn .base txdata spkLen 1090176 0 part1 ecdsa1))) c c')
  | p2sh (pk2Len : Nat) (part2 : OpPartition) (ecdsa2 : Nat)
      (hpk2 : pk2Len ≤ 520) (hbytes2 : part2.totalBytes ≤ pk2Len)
      (hopc2 : part2.hashOps + part2.rollPickOps + part2.stackCopyOps + ecdsa2 ≤ 201)
      (hcost : CostDeltaLe
        (Cost.add { steps := min scriptSig.length 10000 + 45, sha256Bytes := 520, sha256Calls := 1,
                    ripemd160Bytes := 32, ripemd160Calls := 1,
                    stackCopyBytes := min scriptSig.length 10000 + 82, peakAllocBytes := 1090176 }
          (preEvalCostDelta tx nIn .base txdata pk2Len 1090176 0 part2 ecdsa2)) c c')
  | witnessV0 (isP2sh : Bool) (scLen : Nat) (part : OpPartition) (ecdsa extraShaBytes extraShaCalls stepExtra peak : Nat)
      (hsc : scLen ≤ 10000) (hbytes : part.totalBytes ≤ scLen)
      (hopc : part.hashOps + part.rollPickOps + part.stackCopyOps + ecdsa ≤ 201)
      (hesha : extraShaBytes ≤ witnessTotalBytes witness) (hecalls : extraShaCalls ≤ 1)
      (hstep : stepExtra ≤ if witness.length ≤ 1000 then 0 else witness.length)
      (hpeakU : peak ≤ verifyScriptPeakCap witness)
      (hpeakS : witness.length ≤ 1000 → peak ≤ singleInputPeakCapBound (witnessTotalBytes witness))
      (hcost : CostDeltaLe
        (Cost.add { steps := if isP2sh then min scriptSig.length 10000 + 45 else 42,
                    sha256Bytes := (if isP2sh then 520 else 0) + extraShaBytes,
                    sha256Calls := (if isP2sh then 1 else 0) + extraShaCalls,
                    ripemd160Bytes := if isP2sh then 32 else 0,
                    ripemd160Calls := if isP2sh then 1 else 0,
                    stackCopyBytes := if isP2sh then min scriptSig.length 10000 + 82 else 42,
                    peakAllocBytes := peak }
          (preEvalCostDelta tx nIn .witnessV0 txdata scLen peak stepExtra part ecdsa)) c c')
  | taprootKeypath (schnorr annexBytes annexCalls peak : Nat) (hspk34 : scriptPubKey.length = 34)
      (hsch : schnorr ≤ 1) (hschWit : schnorr = 1 → 64 ≤ witnessTotalBytes witness)
      (hannexSer : annexBytes ≤ witnessSerializeSize witness)
      (hannexTot : annexBytes ≤ witnessTotalBytes witness + 9) (hannexC : annexCalls ≤ 1)
      (hpeakU : peak ≤ verifyScriptPeakCap witness)
      (hpeakS : witness.length ≤ 1000 → peak ≤ singleInputPeakCapBound (witnessTotalBytes witness))
      (hcost : CostDeltaLe
        { steps := 34
          sha256Bytes := annexBytes + schnorr * (176 + tapSpentCap txdata nIn) +
            (if schnorr > 0 then singleOutHashBytes tx nIn else 0)
          sha256Calls := annexCalls + 2 * schnorr, schnorrChecks := schnorr,
          pubkeyParses := schnorr, stackCopyBytes := 34, peakAllocBytes := peak } c c')
  | taprootScriptpath (scriptLen : Nat) (part : OpPartition) (tapW setupShaBytes setupShaCalls peak : Nat)
      (hspk34 : scriptPubKey.length = 34) (hser36 : 36 ≤ witnessSerializeSize witness)
      (hscWit : scriptLen ≤ witnessTotalBytes witness) (hbytes : part.totalBytes ≤ scriptLen)
      (htapW : tapW ≤ witnessSerializeSize witness / 50 + 1) (htapOps : tapW ≤ part.checksigOps)
      (hsetupSer : setupShaBytes ≤ 193 + 4 * witnessSerializeSize witness)
      (hsetupTot : setupShaBytes ≤ 16595 + witnessTotalBytes witness) (hsetupC : setupShaCalls ≤ 131)
      (hpeakU : peak ≤ verifyScriptPeakCap witness)
      (hpeakS : witness.length ≤ 1000 → peak ≤ singleInputPeakCapBound (witnessTotalBytes witness))
      (hcost : CostDeltaLe
        (Cost.add { steps := 35, sha256Bytes := setupShaBytes, sha256Calls := setupShaCalls,
                    tapTweaks := 1, pubkeyParses := 2, stackCopyBytes := 34, peakAllocBytes := peak }
          (tapEvalCostDelta tx nIn txdata peak 0 true part tapW)) c c')

private theorem peak_lift_single {p w : Nat} (h : p ≤ max (569632 + w) (24000 + w)) :
    max 1090176 p ≤ singleInputPeakCapBound w := by unfold singleInputPeakCapBound; omega

private theorem pure_ite2_cost {α : Type} (b1 b2 : Bool) (x1 x2 x3 : α) (c : Cost) :
    ((if b1 then (fun c => (x1, c)) else if b2 then (fun c => (x2, c)) else (fun c => (x3, c))) c).2 = c := by
  cases b1 <;> cases b2 <;> rfl

private theorem verifyScript_finish_cost {scriptSig scriptPubKey : List UInt8}
    {witness : List (List UInt8)} {flags : VerifyFlags} {tx : Tx} {nIn : Nat}
    {txdata : Option PrecomputedTxData} {c : Cost} {r : Except ScriptError (Bool × List (List UInt8)) × Cost}
    (h : VerifyScriptOutcome scriptSig scriptPubKey witness flags tx nIn txdata c r.2) :
    VerifyScriptOutcome scriptSig scriptPubKey witness flags tx nIn txdata c
      ((match r.1 with
        | .error e => pure (.error e)
        | .ok (hadW2, stack3) =>
          if flags.cleanStack && stack3.length != 1 then pure (.error .cleanStack)
          else if flags.witness && !hadW2 && !witness.isEmpty then pure (.error .witnessUnexpected)
          else pure (.ok ()) : CostM (Except ScriptError Unit)) r.2).2 := by
  cases r.1 with
  | error _ => exact h
  | ok p => rcases p with ⟨hadW2, stack3⟩; dsimp only [Pure.pure]; rw [pure_ite2_cost]; exact h

private theorem cost_le_add_p2sh_preEval (ssLen pad2 : Nat) (d2 : Cost)
    (hpad : pad2 ≤ 544544) (hpk2 : d2.peakAllocBytes = 1003 * 544) :
    Cost.le
      (Cost.add
        { steps := ssLen + 3, sha256Bytes := 520, sha256Calls := 1, ripemd160Bytes := 32,
          ripemd160Calls := 1, stackCopyBytes := ssLen + 40, peakAllocBytes := 1090176 }
        { d2 with peakAllocBytes := pad2 + d2.peakAllocBytes })
      (Cost.add
        { steps := ssLen + 45, sha256Bytes := 520, sha256Calls := 1, ripemd160Bytes := 32,
          ripemd160Calls := 1, stackCopyBytes := ssLen + 82, peakAllocBytes := 1090176 }
        { d2 with peakAllocBytes := 1090176 }) := by
  unfold Cost.le Cost.add; dsimp only
  exact ⟨by omega, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _,
    Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _,
    Nat.le_refl _, Nat.le_refl _, by omega, Nat.le_refl _, by omega⟩

private theorem cost_le_add_legacy_preEval (exSt exSc copyBytes : Nat) (d0 d1 : Cost)
    (hcb : copyBytes ≤ 544000) (hd0cur : d0.curAllocBytes = 0)
    (hpk0 : d0.peakAllocBytes = 1003 * 544) (hpk1 : d1.peakAllocBytes = 1003 * 544) :
    Cost.le
      (Cost.add
        (Cost.add { steps := exSt, stackCopyBytes := exSc, peakAllocBytes := 1003 * 544 } d0)
        { d1 with peakAllocBytes := copyBytes + d1.peakAllocBytes })
      (Cost.add
        { steps := exSt, stackCopyBytes := exSc, peakAllocBytes := 1090176 }
        (Cost.add { d0 with peakAllocBytes := 1090176 } { d1 with peakAllocBytes := 1090176 })) := by
  unfold Cost.le Cost.add; dsimp only
  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
    by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

private theorem verifyP2shStep2_bridge (hLoop : TightLoopPartitionProp) (hPush : PushOnlyLoopProp)
    (tx : Tx) (nIn : Nat) (amount : Int64) (txdata : Option PrecomputedTxData)
    (scriptSig scriptPubKey : List UInt8) (witness stack0 stack1 : List (List UInt8))
    (flags : VerifyFlags) (shc1 : SigHashCache) (c c1 : Cost)
    (hv : validPrevoutHashes tx) (hpre : ValidPrecomputedHashes txdata)
    (hfp2sh : flags.p2sh = true) (hp2shSpk : isPayToScriptHash scriptPubKey = true)
    (hssPo : isPushOnly scriptSig = true)
    (hs0_520 : AllItemsLe520 stack0) (hs0_len : stack0.length ≤ 1000)
    (hsb1_le : stackBytes stack1 ≤ 544000)
    (hdl01 : CostDeltaLe
      { steps := min scriptSig.length 10000 + 3, sha256Bytes := 520, sha256Calls := 1,
        ripemd160Bytes := 32, ripemd160Calls := 1,
        stackCopyBytes := min scriptSig.length 10000 + 40, peakAllocBytes := 1090176 } c c1) :
    VerifyScriptOutcome scriptSig scriptPubKey witness flags tx nIn txdata c
      (verifyWitnessStep2Cost scriptSig scriptPubKey witness stack0 stack1 false flags
        (realCostChecker tx nIn amount txdata) shc1 c1).2 := by
  let cc := realCostChecker tx nIn amount txdata
  let ssLen := min scriptSig.length 10000
  have hp2shOf : ∀ cEnd,
      CostDeltaLe
        { steps := ssLen + 45, sha256Bytes := 520, sha256Calls := 1, ripemd160Bytes := 32,
          ripemd160Calls := 1, stackCopyBytes := ssLen + 82, peakAllocBytes := 1090176 } c cEnd →
      VerifyScriptOutcome scriptSig scriptPubKey witness flags tx nIn txdata c cEnd := by
    intro cEnd hdl
    refine .p2sh 0 OpPartition.zero 0 (Nat.zero_le 520) (Nat.zero_le _) (Nat.zero_le _) (costDeltaLe_mono ?_ hdl)
    unfold Cost.le Cost.add preEvalCostDelta OpPartition.zero OpPartition.totalBytes; dsimp only [ssLen]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
  have hp2shOf01 : VerifyScriptOutcome scriptSig scriptPubKey witness flags tx nIn txdata c c1 := by
    refine hp2shOf c1 (costDeltaLe_mono ?_ hdl01)
    unfold Cost.le; dsimp only [ssLen]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
  unfold verifyWitnessStep2Cost
  simp only [hfp2sh, hp2shSpk, hssPo, Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bind.bind, Pure.pure]
  cases stack0 with
  | nil => exact hp2shOf01
  | cons pubKey2 restCopy =>
    dsimp only
    have hpk2_520 : pubKey2.length ≤ 520 := hs0_520 pubKey2 (List.mem_cons_self ..)
    have hrc_520 : AllItemsLe520 restCopy := fun x hx => hs0_520 x (List.mem_cons_of_mem pubKey2 hx)
    have hrc_len : restCopy.length ≤ 1000 := by simp at hs0_len; omega
    let pad2 := stackBytes stack1 + 24 + pubKey2.length
    have hpad2_le : pad2 ≤ 544544 := by dsimp only [pad2]; omega
    let s0_2 : Cost :=
      { c1 with curAllocBytes := c1.curAllocBytes + pad2,
                peakAllocBytes := max c1.peakAllocBytes (c1.curAllocBytes + pad2) }
    let r2 := withTempAlloc pad2 (evalScriptCost restCopy pubKey2 flags cc .base {} shc1) c1
    by_cases hp2w : (flags.witness && (isWitnessProgram pubKey2).isSome) = true
    · simp only [Bool.and_eq_true, Option.isSome_iff_exists] at hp2w
      rcases hp2w with ⟨hfw, ⟨⟨wv, wp⟩, hwp2⟩⟩
      have hp2 := evalScriptCost_pushOnly_of_loop hPush restCopy pubKey2 flags tx nIn amount txdata {} shc1 s0_2
        hv hpre (isWitnessProgram_isPushOnly hwp2) hrc_520
      have hpk2Cap : stackPeakCap restCopy = 1003 * 544 := by unfold stackPeakCap; simp [hrc_len]
      rw [hpk2Cap] at hp2
      have hdl012 := costDeltaLe_trans hdl01 (costDeltaLe_withTempAlloc_at (n := pad2) (c := c1) rfl hp2.1) rfl
      have hpk2Le42 := (isWitnessProgram_length hwp2).2
      have hdl012Clean : CostDeltaLe
          { steps := ssLen + 45, sha256Bytes := 520, sha256Calls := 1, ripemd160Bytes := 32,
            ripemd160Calls := 1, stackCopyBytes := ssLen + 82, peakAllocBytes := 1090176 } c r2.2 := by
        refine costDeltaLe_mono ?_ hdl012
        unfold Cost.le Cost.add; dsimp only [ssLen, pad2]
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
      change VerifyScriptOutcome scriptSig scriptPubKey witness flags tx nIn txdata c
        ((match r2.1 with
          | .error e => pure (.error e)
          | .ok (stackP2sh, _, _) =>
            match stackP2sh with
            | [] => pure (.error .evalFalse)
            | top2 :: _ =>
              if !castToBool top2 then pure (.error .evalFalse)
              else if flags.witness then
                match isWitnessProgram pubKey2 with
                | some (wv, wp) =>
                  if scriptSig != scriptPush pubKey2 then pure (.error .witnessMalleatedP2SH)
                  else do
                    let wr ← verifyWitnessProgramCost witness wv wp flags cc true
                    match wr with | .error e => pure (.error e) | .ok () => pure (.ok (true, stackP2sh.take 1))
                | none => pure (.ok (false, stackP2sh))
              else pure (.ok (false, stackP2sh)) : CostM (Except ScriptError (Bool × List (List UInt8)))) r2.2).2
      cases r2.1 with
      | error _ => exact hp2shOf r2.2 hdl012Clean
      | ok p2 =>
        rcases p2 with ⟨stackP2sh, _, _⟩
        cases stackP2sh with
        | nil => exact hp2shOf r2.2 hdl012Clean
        | cons top2 rest2 =>
          by_cases hcb2 : (!castToBool top2) = true
          · simp only [hcb2, ↓reduceIte]; exact hp2shOf r2.2 hdl012Clean
          · simp only [Bool.eq_false_iff.mpr hcb2, Bool.false_eq_true, ↓reduceIte, hfw, hwp2]
            by_cases hm2 : (scriptSig != scriptPush pubKey2) = true
            · simp only [hm2, ↓reduceIte]; exact hp2shOf r2.2 hdl012Clean
            · simp only [Bool.eq_false_iff.mpr hm2, Bool.false_eq_true, ↓reduceIte, Bind.bind, Pure.pure]
              have hwpB := verifyWitnessProgramCost_bridge hLoop witness wv wp flags tx nIn amount txdata true r2.2 hv hpre
              have hfin : VerifyScriptOutcome scriptSig scriptPubKey witness flags tx nIn txdata c
                  (verifyWitnessProgramCost witness wv wp flags cc true r2.2).2 := by
                cases hwpB with
                | none hdlW =>
                  refine hp2shOf _ (costDeltaLe_mono ?_ (costDeltaLe_trans hdl012Clean hdlW rfl))
                  unfold Cost.le Cost.add Cost.zero; dsimp only
                  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
                | witnessV0 scLen part ecdsa eB eC sE pk h1 h2 h3 h4 h5 h6 h7 h8 hdlW =>
                  refine .witnessV0 true scLen part ecdsa eB eC sE (max 1090176 pk) h1 h2 h3 h4 h5 h6
                    (by unfold verifyScriptPeakCap; omega) (fun hl => peak_lift_single (h8 hl))
                    (costDeltaLe_mono ?_ (costDeltaLe_trans hdl012Clean hdlW rfl))
                  unfold Cost.le Cost.add preEvalCostDelta; simp only [↓reduceIte]; dsimp only [ssLen]
                  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
                | taprootKeypath _ _ _ _ _ _ hnp _ _ _ _ _ _ _ _ => cases hnp
                | taprootScriptpath _ _ _ _ _ _ _ _ hnp _ _ _ _ _ _ _ _ _ _ _ => cases hnp
              cases (verifyWitnessProgramCost witness wv wp flags cc true r2.2).1 <;> exact hfin
    · obtain ⟨part2, ecdsa2, hbytes2, hopc2, _, hdl2, _⟩ :=
        evalScriptCost_of_loop hLoop restCopy pubKey2 flags tx nIn amount txdata .base {} shc1 s0_2
          pubKey2.length hv hpre (Or.inl rfl) hrc_520 (Or.inl (Nat.le_refl _))
      rw [Nat.min_self] at hbytes2
      have hpk2Cap : stackPeakCap restCopy = 1003 * 544 := by unfold stackPeakCap; simp [hrc_len]
      have hex2 : stackStepExtra restCopy = 0 := by unfold stackStepExtra; simp [hrc_len]
      rw [hpk2Cap, hex2] at hdl2
      have hdl012 := costDeltaLe_trans hdl01 (costDeltaLe_withTempAlloc_at (n := pad2) (c := c1) rfl hdl2) rfl
      have hfinP2sh : VerifyScriptOutcome scriptSig scriptPubKey witness flags tx nIn txdata c r2.2 :=
        .p2sh pubKey2.length part2 ecdsa2 hpk2_520 hbytes2 hopc2
          (costDeltaLe_mono (cost_le_add_p2sh_preEval ssLen pad2 _ hpad2_le rfl) hdl012)
      change VerifyScriptOutcome scriptSig scriptPubKey witness flags tx nIn txdata c
        ((match r2.1 with
          | .error e => pure (.error e)
          | .ok (stackP2sh, _, _) =>
            match stackP2sh with
            | [] => pure (.error .evalFalse)
            | top2 :: _ =>
              if !castToBool top2 then pure (.error .evalFalse)
              else if flags.witness then
                match isWitnessProgram pubKey2 with
                | some (wv, wp) =>
                  if scriptSig != scriptPush pubKey2 then pure (.error .witnessMalleatedP2SH)
                  else do
                    let wr ← verifyWitnessProgramCost witness wv wp flags cc true
                    match wr with | .error e => pure (.error e) | .ok () => pure (.ok (true, stackP2sh.take 1))
                | none => pure (.ok (false, stackP2sh))
              else pure (.ok (false, stackP2sh)) : CostM (Except ScriptError (Bool × List (List UInt8)))) r2.2).2
      cases r2.1 with
      | error _ => exact hfinP2sh
      | ok p2 =>
        rcases p2 with ⟨stackP2sh, _, _⟩
        cases stackP2sh with
        | nil => exact hfinP2sh
        | cons top2 rest2 =>
          by_cases hcb2 : (!castToBool top2) = true
          · simp only [hcb2, ↓reduceIte]; exact hfinP2sh
          · simp only [Bool.eq_false_iff.mpr hcb2, Bool.false_eq_true, ↓reduceIte]
            cases hfw : flags.witness with
            | false => exact hfinP2sh
            | true =>
              cases hwp2 : isWitnessProgram pubKey2 with
              | none => exact hfinP2sh
              | some _ => exfalso; apply hp2w; simp [hfw, hwp2]

private theorem verifyScriptRealCost_bridge (hLoop : TightLoopPartitionProp) (hPush : PushOnlyLoopProp)
    (tx : Tx) (nIn : Nat) (amount : Int64) (txdata : Option PrecomputedTxData)
    (scriptSig scriptPubKey : List UInt8) (witness : List (List UInt8))
    (flags : VerifyFlags) (c : Cost)
    (hv : validPrevoutHashes tx) (hpre : ValidPrecomputedHashes txdata) :
    VerifyScriptOutcome scriptSig scriptPubKey witness flags tx nIn txdata c
      (verifyScriptRealCost tx nIn amount txdata scriptSig scriptPubKey witness flags c).2 := by
  let cc := realCostChecker tx nIn amount txdata
  let ssLen := min scriptSig.length 10000
  let spkLen := min scriptPubKey.length 10000
  have hnil520 : AllItemsLe520 [] := fun _ h => nomatch h
  unfold verifyScriptRealCost verifyScriptCost
  by_cases hspo : (flags.sigPushOnly && !isPushOnly scriptSig) = true
  · simp only [hspo, ↓reduceIte, Pure.pure]
    exact .legacy ssLen spkLen OpPartition.zero OpPartition.zero 0 0 true 0 0 rfl rfl (fun _ => rfl)
      (fun _ => ⟨rfl, rfl, Nat.zero_le _, Nat.zero_le _⟩) (fun h => by cases h)
      (Nat.zero_le _) (Nat.zero_le _) (costDeltaLe_self _ c)
  · simp only [Bool.eq_false_iff.mpr hspo, Bool.false_eq_true, ↓reduceIte, Bind.bind, Pure.pure]
    have hspoPush : flags.sigPushOnly = true → isPushOnly scriptSig = true := by
      intro hf; have := Bool.eq_false_iff.mpr hspo; simp only [hf, Bool.true_and, Bool.not_eq_false'] at this; exact this
    have hstep0 :
        ∃ (part0 : OpPartition) (ecdsa0 : Nat) (ssPush : Bool) (exSt exSc : Nat),
          ssPush = isPushOnly scriptSig ∧
          (ssPush = true → part0 = OpPartition.zero ∧ ecdsa0 = 0 ∧ exSt ≤ ssLen ∧ exSc ≤ ssLen) ∧
          (ssPush = false → exSt = 0 ∧ exSc = 0 ∧ part0.totalBytes ≤ ssLen ∧
            part0.hashOps + part0.rollPickOps + part0.stackCopyOps + ecdsa0 ≤ 201 ∧
            part0.hashOps + part0.rollPickOps + part0.stackCopyOps + ecdsa0 ≤ 4 * ssLen) ∧
          CostDeltaLe
            (Cost.add { steps := exSt, stackCopyBytes := exSc, peakAllocBytes := 1003 * 544 }
              (preEvalCostDelta tx nIn .base txdata ssLen (1003 * 544) 0 part0 ecdsa0)) c
            (evalScriptCost [] scriptSig flags cc .base {} SigHashCache.empty c).2 ∧
          (∀ s0 ed0 shc0, (evalScriptCost [] scriptSig flags cc .base {} SigHashCache.empty c).1 = .ok (s0, ed0, shc0) →
            AllItemsLe520 s0 ∧ s0.length ≤ 1000) := by
      cases hpo : isPushOnly scriptSig with
      | true =>
        have hp := evalScriptCost_pushOnly_of_loop hPush [] scriptSig flags tx nIn amount txdata {} SigHashCache.empty c hv hpre hpo hnil520
        have hpk : stackPeakCap [] = 1003 * 544 := by unfold stackPeakCap; simp
        rw [hpk] at hp
        refine ⟨OpPartition.zero, 0, true, ssLen, ssLen, rfl,
          (fun _ => ⟨rfl, rfl, Nat.le_refl _, Nat.le_refl _⟩), (fun h => by cases h),
          costDeltaLe_mono ?_ hp.1,
          fun s0 ed0 shc0 hok => ⟨(hp.2 s0 ed0 shc0 hok).1, (hp.2 s0 ed0 shc0 hok).2 (Nat.zero_le 1000)⟩⟩
        unfold Cost.le Cost.add preEvalCostDelta OpPartition.zero OpPartition.totalBytes; dsimp only [ssLen]
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
      | false =>
        obtain ⟨part0, ecdsa0, hbytes0, hopc0, hops0, hdl0, hpost0⟩ :=
          evalScriptCost_of_loop hLoop [] scriptSig flags tx nIn amount txdata .base {} SigHashCache.empty c ssLen
            hv hpre (Or.inl rfl) hnil520 (by dsimp only [ssLen]; omega)
        rw [show min scriptSig.length ssLen = ssLen by dsimp only [ssLen]; omega] at hbytes0 hops0
        have hpk : stackPeakCap [] = 1003 * 544 := by unfold stackPeakCap; simp
        have hex : stackStepExtra [] = 0 := by unfold stackStepExtra; simp
        rw [hpk, hex] at hdl0
        refine ⟨part0, ecdsa0, false, 0, 0, rfl, (fun h => by cases h),
          (fun _ => ⟨rfl, rfl, hbytes0, hopc0, by simpa using hops0⟩), costDeltaLe_mono ?_ hdl0,
          fun s0 ed0 shc0 hok => ⟨(hpost0 s0 ed0 shc0 hok).1, (hpost0 s0 ed0 shc0 hok).2 (Nat.zero_le 1000)⟩⟩
        unfold Cost.le Cost.add preEvalCostDelta; dsimp only
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
    obtain ⟨part0, ecdsa0, ssPush, exSt, exSc, hssPushEq, hpushT, hpushF, hdl0, hpost0⟩ := hstep0
    let c0 := (evalScriptCost [] scriptSig flags cc .base {} SigHashCache.empty c).2
    cases hr0 : (evalScriptCost [] scriptSig flags cc .base {} SigHashCache.empty c).1 with
    | error _ =>
      refine .legacy ssLen spkLen part0 OpPartition.zero ecdsa0 0 ssPush exSt exSc rfl rfl
        (fun h => by rw [hssPushEq]; exact hspoPush h) hpushT hpushF (Nat.zero_le _) (Nat.zero_le _)
        (costDeltaLe_mono ?_ hdl0)
      unfold Cost.le Cost.add preEvalCostDelta OpPartition.zero OpPartition.totalBytes; dsimp only
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
    | ok p0 =>
      rcases p0 with ⟨stack0, ed0, shc0⟩; dsimp only
      obtain ⟨hs0_520, hs0_len⟩ := hpost0 stack0 ed0 shc0 hr0
      let copyBytes := if flags.p2sh then stackBytes stack0 else 0
      have hcopyLe : copyBytes ≤ 544000 := by
        dsimp only [copyBytes]; have := stackBytes_le_of_all520 hs0_520; split <;> omega
      let s0_1 : Cost :=
        { c0 with curAllocBytes := c0.curAllocBytes + copyBytes,
                  peakAllocBytes := max c0.peakAllocBytes (c0.curAllocBytes + copyBytes) }
      let r1 := withTempAlloc copyBytes (evalScriptCost stack0 scriptPubKey flags cc .base {} shc0) c0
      by_cases hwit1 : (flags.witness && (isWitnessProgram scriptPubKey).isSome && scriptSig.isEmpty) = true
      · simp only [Bool.and_eq_true, Option.isSome_iff_exists] at hwit1
        rcases hwit1 with ⟨⟨hfw, ⟨⟨wv, wp⟩, hwp⟩⟩, hssEmp⟩
        have hssNil : scriptSig = [] := List.isEmpty_iff.mp hssEmp
        have hnotp2sh : isPayToScriptHash scriptPubKey = false := by
          cases hp : isPayToScriptHash scriptPubKey
          · rfl
          · have := isPayToScriptHash_not_witnessProgram scriptPubKey hp; rw [hwp] at this; cases this
        obtain ⟨hspkEq, hspkLe42⟩ := isWitnessProgram_length hwp
        have hdl0Zero : CostDeltaLe { peakAllocBytes := 1003 * 544 } c c0 := by
          have hss0 : ssLen = 0 := by simp [ssLen, hssNil]
          have hpoT : isPushOnly scriptSig = true := by rw [hssNil]; unfold isPushOnly isPushOnlyAux; rfl
          rw [hpoT] at hssPushEq; obtain ⟨rfl, rfl, h1, h2⟩ := hpushT hssPushEq
          refine costDeltaLe_mono ?_ hdl0
          unfold Cost.le Cost.add preEvalCostDelta OpPartition.zero OpPartition.totalBytes; dsimp only
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
        have hp1 := evalScriptCost_pushOnly_of_loop hPush stack0 scriptPubKey flags tx nIn amount txdata {} shc0 s0_1
          hv hpre (isWitnessProgram_isPushOnly hwp) hs0_520
        have hpk1 : stackPeakCap stack0 = 1003 * 544 := by unfold stackPeakCap; simp [hs0_len]
        rw [hpk1] at hp1
        have hdl01Clean : CostDeltaLe
            { steps := scriptPubKey.length, stackCopyBytes := scriptPubKey.length, peakAllocBytes := 1090176 } c r1.2 := by
          refine costDeltaLe_mono ?_ (costDeltaLe_trans hdl0Zero (costDeltaLe_withTempAlloc_at (n := copyBytes) (c := c0) rfl hp1.1) rfl)
          unfold Cost.le Cost.add; dsimp only [copyBytes]
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
        have hlegOf01 : ∀ cEnd,
            CostDeltaLe { steps := scriptPubKey.length, stackCopyBytes := scriptPubKey.length, peakAllocBytes := 1090176 } c cEnd →
            VerifyScriptOutcome scriptSig scriptPubKey witness flags tx nIn txdata c cEnd := by
          intro cEnd hdl
          refine .legacy ssLen spkLen OpPartition.zero { pushBytes := scriptPubKey.length } 0 0 true 0 0 rfl rfl (fun _ => rfl)
            (fun _ => ⟨rfl, rfl, Nat.zero_le _, Nat.zero_le _⟩) (fun h => by cases h)
            (by simp [OpPartition.totalBytes, spkLen]; omega) (Nat.zero_le _) (costDeltaLe_mono ?_ hdl)
          unfold Cost.le Cost.add preEvalCostDelta OpPartition.zero OpPartition.totalBytes; dsimp only
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
        cases r1.1 with
        | error _ => exact hlegOf01 r1.2 hdl01Clean
        | ok p1 =>
          rcases p1 with ⟨stack1, _, _⟩
          cases stack1 with
          | nil => exact hlegOf01 r1.2 hdl01Clean
          | cons top1 rest1 =>
            by_cases hcb : (!castToBool top1) = true
            · simp only [hcb, ↓reduceIte]; exact hlegOf01 r1.2 hdl01Clean
            · simp only [Bool.eq_false_iff.mpr hcb, Bool.false_eq_true, ↓reduceIte]
              dsimp only [verifyWitnessStep1Cost, verifyWitnessStep2Cost]
              simp only [hfw, hwp, hssEmp, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                hnotp2sh, Bool.and_false, Bind.bind, Pure.pure]
              have hwpB := verifyWitnessProgramCost_bridge hLoop witness wv wp flags tx nIn amount txdata false r1.2 hv hpre
              have hfin : VerifyScriptOutcome scriptSig scriptPubKey witness flags tx nIn txdata c
                  (verifyWitnessProgramCost witness wv wp flags cc false r1.2).2 := by
                cases hwpB with
                | none hdlW =>
                  refine hlegOf01 _ (costDeltaLe_mono ?_ (costDeltaLe_trans hdl01Clean hdlW rfl))
                  unfold Cost.le Cost.add Cost.zero; dsimp only
                  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
                | witnessV0 scLen part ecdsa eB eC sE pk h1 h2 h3 h4 h5 h6 h7 h8 hdlW =>
                  refine .witnessV0 false scLen part ecdsa eB eC sE (max 1090176 pk) h1 h2 h3 h4 h5 h6
                    (by unfold verifyScriptPeakCap; omega) (fun hl => peak_lift_single (h8 hl))
                    (costDeltaLe_mono ?_ (costDeltaLe_trans hdl01Clean hdlW rfl))
                  unfold Cost.le Cost.add preEvalCostDelta; simp only [Bool.false_eq_true, ↓reduceIte]
                  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
                | taprootKeypath sch aB aC pk _ hp32 _ h1 h2 h3 h4 h5 h6 h7 hdlW =>
                  refine .taprootKeypath sch aB aC (max 1090176 pk) (by omega) h1 h2 h3 h4 h5
                    (by unfold verifyScriptPeakCap; omega)
                    (fun hl => by have := h7 hl; unfold singleInputPeakCapBound; omega)
                    (costDeltaLe_mono ?_ (costDeltaLe_trans hdl01Clean hdlW rfl))
                  unfold Cost.le Cost.add; dsimp only
                  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
                | taprootScriptpath scL part tapW sB sC pk _ hp32 _ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 hdlW =>
                  refine .taprootScriptpath scL part tapW sB sC (max 1090176 pk) (by omega) h1 h2 h3 h4 h5 h6 h7 h8
                    (by unfold verifyScriptPeakCap; omega) (fun hl => peak_lift_single (h10 hl))
                    (costDeltaLe_mono ?_ (costDeltaLe_trans hdl01Clean hdlW rfl))
                  unfold Cost.le Cost.add tapEvalCostDelta; dsimp only
                  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
              cases (verifyWitnessProgramCost witness wv wp flags cc false r1.2).1 with
              | error _ => exact hfin
              | ok _ =>
                dsimp only; rw [pure_ite2_cost]; exact hfin
      · by_cases hp2shCase : (flags.p2sh && isPayToScriptHash scriptPubKey && isPushOnly scriptSig) = true
        · simp only [Bool.and_eq_true] at hp2shCase
          rcases hp2shCase with ⟨⟨hfp2sh, hp2shSpk⟩, hssPo⟩
          have hnotwp := isPayToScriptHash_not_witnessProgram scriptPubKey hp2shSpk
          have hdl0Po : CostDeltaLe { steps := ssLen, stackCopyBytes := ssLen, peakAllocBytes := 1003 * 544 } c c0 := by
            rw [hssPo] at hssPushEq; obtain ⟨rfl, rfl, h1, h2⟩ := hpushT hssPushEq
            refine costDeltaLe_mono ?_ hdl0
            unfold Cost.le Cost.add preEvalCostDelta OpPartition.zero OpPartition.totalBytes; dsimp only
            refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
          have hp1 := evalScriptCost_p2sh_of_loop hLoop stack0 scriptPubKey flags tx nIn amount txdata {} shc0 s0_1 hv hpre hp2shSpk hs0_520 hs0_len
          have hdl01P2sh : CostDeltaLe
              { steps := ssLen + 3, sha256Bytes := 520, sha256Calls := 1, ripemd160Bytes := 32,
                ripemd160Calls := 1, stackCopyBytes := ssLen + 40, peakAllocBytes := 1090176 } c r1.2 := by
            refine costDeltaLe_mono ?_ (costDeltaLe_trans hdl0Po (costDeltaLe_withTempAlloc_at (n := copyBytes) (c := c0) rfl hp1.1) rfl)
            unfold Cost.le Cost.add; dsimp only [copyBytes]
            refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
          have hp2shOf01 : VerifyScriptOutcome scriptSig scriptPubKey witness flags tx nIn txdata c r1.2 := by
            refine .p2sh 0 OpPartition.zero 0 (Nat.zero_le 520) (Nat.zero_le _) (Nat.zero_le _) (costDeltaLe_mono ?_ hdl01P2sh)
            unfold Cost.le Cost.add preEvalCostDelta OpPartition.zero OpPartition.totalBytes; dsimp only [ssLen]
            refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
          cases hr1 : r1.1 with
          | error _ => exact hp2shOf01
          | ok p1 =>
            rcases p1 with ⟨stack1, ed1, shc1⟩
            have hst1_wf := hp1.2 stack1 ed1 shc1 (by dsimp only [r1] at hr1; rw [withTempAlloc_val] at hr1; exact hr1)
            have hsb1_le : stackBytes stack1 ≤ 544000 := by have := stackBytes_le_of_all520 hst1_wf.1; omega
            cases stack1 with
            | nil => exact hp2shOf01
            | cons top1 rest1 =>
              by_cases hcb : (!castToBool top1) = true
              · simp only [hcb, ↓reduceIte]; exact hp2shOf01
              · simp only [Bool.eq_false_iff.mpr hcb, Bool.false_eq_true, ↓reduceIte]
                have hw1_noop : verifyWitnessStep1Cost scriptSig scriptPubKey witness (top1 :: rest1) flags cc r1.2 =
                    (.ok (false, top1 :: rest1), r1.2) := by
                  unfold verifyWitnessStep1Cost; cases flags.witness <;> simp [hnotwp, Pure.pure]
                rw [hw1_noop]; dsimp only
                exact verifyScript_finish_cost
                  (r := verifyWitnessStep2Cost scriptSig scriptPubKey witness stack0 (top1 :: rest1) false flags cc shc1 r1.2)
                  (verifyP2shStep2_bridge hLoop hPush tx nIn amount txdata scriptSig scriptPubKey witness
                    stack0 (top1 :: rest1) flags shc1 c r1.2 hv hpre hfp2sh hp2shSpk hssPo hs0_520 hs0_len hsb1_le hdl01P2sh)
        · obtain ⟨part1, ecdsa1, hbytes1, hopc1, _, hdl1, _⟩ :=
            evalScriptCost_of_loop hLoop stack0 scriptPubKey flags tx nIn amount txdata .base {} shc0 s0_1 spkLen
              hv hpre (Or.inl rfl) hs0_520 (by dsimp only [spkLen]; omega)
          rw [show min scriptPubKey.length spkLen = spkLen by dsimp only [spkLen]; omega] at hbytes1
          have hpk1 : stackPeakCap stack0 = 1003 * 544 := by unfold stackPeakCap; simp [hs0_len]
          have hex1 : stackStepExtra stack0 = 0 := by unfold stackStepExtra; simp [hs0_len]
          rw [hpk1, hex1] at hdl1
          have hdl01 := costDeltaLe_trans hdl0 (costDeltaLe_withTempAlloc_at (n := copyBytes) (c := c0) rfl hdl1) rfl
          have hfinLeg : VerifyScriptOutcome scriptSig scriptPubKey witness flags tx nIn txdata c r1.2 :=
            .legacy ssLen spkLen part0 part1 ecdsa0 ecdsa1 ssPush exSt exSc rfl rfl
              (fun h => by rw [hssPushEq]; exact hspoPush h) hpushT hpushF hbytes1 hopc1
              (costDeltaLe_mono (cost_le_add_legacy_preEval exSt exSc copyBytes _ _ hcopyLe rfl rfl rfl) hdl01)
          cases r1.1 with
          | error _ => exact hfinLeg
          | ok p1 =>
            rcases p1 with ⟨stack1, _, shc1⟩
            cases stack1 with
            | nil => exact hfinLeg
            | cons top1 rest1 =>
              by_cases hcb : (!castToBool top1) = true
              · simp only [hcb, ↓reduceIte]; exact hfinLeg
              · simp only [Bool.eq_false_iff.mpr hcb, Bool.false_eq_true, ↓reduceIte]
                have hw1_cost : (verifyWitnessStep1Cost scriptSig scriptPubKey witness (top1 :: rest1) flags cc r1.2).2 = r1.2 := by
                  unfold verifyWitnessStep1Cost
                  cases hfw : flags.witness
                  · rfl
                  · cases hwp : isWitnessProgram scriptPubKey with
                    | none => rfl
                    | some _ =>
                      cases hssE : scriptSig.isEmpty with
                      | false => rfl
                      | true => exfalso; apply hwit1; simp [hfw, hwp, hssE]
                cases (verifyWitnessStep1Cost scriptSig scriptPubKey witness (top1 :: rest1) flags cc r1.2).1 with
                | error _ => rw [hw1_cost]; exact hfinLeg
                | ok wp1 =>
                  rcases wp1 with ⟨hadW1, stack2⟩; dsimp only; rw [hw1_cost]
                  have hw2_cost : (verifyWitnessStep2Cost scriptSig scriptPubKey witness stack0 stack2 hadW1 flags cc shc1 r1.2).2 = r1.2 := by
                    unfold verifyWitnessStep2Cost
                    by_cases hp2 : (flags.p2sh && isPayToScriptHash scriptPubKey) = true
                    · simp only [hp2, ↓reduceIte]
                      cases hpo : isPushOnly scriptSig with
                      | false => rfl
                      | true => exfalso; apply hp2shCase; simp [hp2, hpo]
                    · simp only [Bool.eq_false_iff.mpr hp2, Bool.false_eq_true, ↓reduceIte]; rfl
                  exact verifyScript_finish_cost
                    (r := verifyWitnessStep2Cost scriptSig scriptPubKey witness stack0 stack2 hadW1 flags cc shc1 r1.2)
                    (by rw [hw2_cost]; exact hfinLeg)

theorem verifyScriptRealCost_to_coupledInputSpec
    (hLoop : TightLoopPartitionProp) (hPush : PushOnlyLoopProp)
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
        (verifyScriptRealCost tx nIn amount (some pre) scriptSig scriptPubKey witness flags c).2 := by
  have hout := verifyScriptRealCost_bridge hLoop hPush tx nIn amount (some pre) scriptSig scriptPubKey witness flags c hv hpre
  cases hout with
  | legacy ssLen spkLen part0 part1 ecdsa0 ecdsa1 ssPush exSt exSc hssL hspkL hspo hpushT hpushF hbytes1 hopc1 hcost =>
    have hssEq : ssLen = scriptSig.length := by unfold maxScriptSize at hssLen; omega
    have hspkEq : spkLen = scriptPubKey.length := by unfold maxScriptSize at hspkLen; omega
    let scBytes := max ssLen spkLen
    have hscLe : scBytes ≤ maxScriptSize := by unfold maxScriptSize at hssLen hspkLen ⊢; omega
    have hcs0 : compactSizeLen ssLen ≤ compactSizeLen scBytes := compactSizeLen_mono (Nat.le_max_left _ _)
    have hcs1 : compactSizeLen spkLen ≤ compactSizeLen scBytes := compactSizeLen_mono (Nat.le_max_right _ _)
    have h0bounds :
        ecdsa0 ≤ (if flags.sigPushOnly then 0 else min maxOpsPerScript (4 * (baseBytes - minInputBaseBytes))) ∧
        part0.hashOps + part0.rollPickOps + part0.stackCopyOps + ecdsa0 ≤
          (if flags.sigPushOnly then 0 else min maxOpsPerScript (4 * (baseBytes - minInputBaseBytes))) ∧
        exSt + part0.totalBytes + ecdsa0 + part0.otherOps ≤ ecdsa0 + 2 * (baseBytes - minInputBaseBytes) ∧
        exSc + part0.pushBytes ≤ baseBytes - minInputBaseBytes := by
      cases ssPush with
      | true =>
        obtain ⟨rfl, rfl, h1, h2⟩ := hpushT rfl
        simp only [OpPartition.zero, OpPartition.hashOps, OpPartition.totalBytes]
        exact ⟨Nat.zero_le _, Nat.zero_le _, by omega, by omega⟩
      | false =>
        have hf : flags.sigPushOnly = false := by
          cases h : flags.sigPushOnly
          · rfl
          · exact (Bool.false_ne_true (hspo h)).elim
        obtain ⟨rfl, rfl, hb0, ho0, hst0⟩ := hpushF rfl
        simp only [hf, Bool.false_eq_true, ↓reduceIte]
        unfold maxOpsPerScript; unfold OpPartition.totalBytes at hb0 ⊢
        exact ⟨by omega, by omega, by omega, by omega⟩
    let hOps := part0.sha256Ops + part0.hash256Ops + (part1.sha256Ops + part1.hash256Ops)
    let h160Ops := part0.hash160Ops + part1.hash160Ops
    let rOps := part0.ripemd160Ops + part1.ripemd160Ops
    let s1Ops := part0.sha1Ops + part1.sha1Ops
    let scOps := part0.rollPickOps + part0.stackCopyOps + (part1.rollPickOps + part1.stackCopyOps)
    let stp := exSt + (part0.totalBytes + ecdsa0 + part0.otherOps) + (part1.totalBytes + ecdsa1 + part1.otherOps)
    let scB := exSc + (part0.pushBytes + part0.rollPickOps * 1520 + part0.stackCopyOps * 1560) +
      (part1.pushBytes + part1.rollPickOps * 1520 + part1.stackCopyOps * 1560)
    let inp : CoupledInputSpec :=
      { baseBytes := baseBytes, witBytes := 0, isTapscript := false, isWitnessV0 := false,
        steps := stp, ecdsaChecks := ecdsa0 + ecdsa1, scriptSigEcdsaChecks := ecdsa0,
        schnorrChecks := 0, tapTweaks := 0, uncachedLegacySigHashes := ecdsa0 + ecdsa1,
        uncachedWitV0SigHashes := 0, hashOps := hOps, hash160Ops := h160Ops, ripemd160Ops := rOps, sha1Ops := s1Ops,
        findAndDeleteSigs := ecdsa0 + ecdsa1, scriptCodeBytes := scBytes, singleOutBytes := 0,
        peakAllocBytes := 1090176, stackCopyOps := scOps, stackCopyBytes := scB, scriptBytes := 0, isP2sh := false }
    have hsumOps : max inp.ecdsaChecks inp.findAndDeleteSigs + inp.hashOps + (inp.hash160Ops - (if inp.isP2sh then 1 else 0)) +
        inp.ripemd160Ops + inp.sha1Ops + inp.stackCopyOps ≤
        maxOpsPerScript + (if flags.sigPushOnly || inp.isP2sh then 0 else min maxOpsPerScript (4 * (inp.baseBytes - minInputBaseBytes))) := by
      unfold maxOpsPerScript; dsimp only [inp, hOps, h160Ops, rOps, s1Ops, scOps]
      unfold OpPartition.hashOps at hopc1 h0bounds; unfold maxOpsPerScript at h0bounds
      cases hf : flags.sigPushOnly <;> simp only [hf, Bool.false_eq_true, Bool.or_false, ↓reduceIte] at h0bounds ⊢ <;> omega
    have hvalid : inp.Valid flags.sigPushOnly := by
      unfold CoupledInputSpec.Valid CoupledInputSpec.baseStepBound CoupledInputSpec.nonPushOpBound
        CoupledInputSpec.stackCopyCap singleInputPeakCapBound maxOpsPerScript maxScriptSize maxStackCopyPerOp
      dsimp only [inp, hOps, h160Ops, rOps, s1Ops, scOps, stp, scB]
      unfold OpPartition.hashOps at hopc1 h0bounds; unfold OpPartition.totalBytes at hbytes1 h0bounds ⊢
      unfold maxOpsPerScript at h0bounds
      cases hf : flags.sigPushOnly <;> simp only [hf, Bool.false_eq_true, ↓reduceIte] at h0bounds ⊢ <;>
        exact ⟨hbaseMin, rfl, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
          by omega, by omega, by omega, by omega, by omega, by omega, by omega, hscLe, by omega, by omega⟩
    refine ⟨inp, rfl, Nat.zero_le _, Nat.zero_le _,
      ⟨hvalid, hbaseMax, Nat.zero_le _, by unfold CoupledInputSpec.weightWu; dsimp only [inp]; omega,
        Nat.zero_le _, (fun h => by cases h), (fun h => by cases h),
        fun _ _ => ⟨rfl, rfl, rfl, rfl, hsumOps, (fun h => by cases h)⟩⟩,
      ⟨hvalid, h0bounds.1, (fun h => by cases h), (fun h => by cases h),
        fun _ _ => ⟨rfl, rfl, rfl, rfl, hsumOps⟩⟩,
      costDeltaLe_mono ?_ hcost⟩
    unfold Cost.le Cost.add CoupledInputSpec.toCost CoupledInputSpec.sha256Cost CoupledInputSpec.sha256CallsCost
      preEvalCostDelta sighashPerCheckCap maxElementSize
    dsimp only [inp, hOps, h160Ops, rOps, s1Ops, scOps, stp, scB]
    simp only [show (SigVersion.base == .base) = true by decide,
      show (SigVersion.base == .witnessV0) = false by decide, Bool.false_eq_true, ↓reduceIte]
    have hmul0 := Nat.mul_le_mul_left ecdsa0 (show txBaseSize tx + compactSizeLen ssLen + ssLen + 36 ≤ txBaseSize tx + compactSizeLen scBytes + scBytes + 36 by omega)
    have hmul1 := Nat.mul_le_mul_left ecdsa1 (show txBaseSize tx + compactSizeLen spkLen + spkLen + 36 ≤ txBaseSize tx + compactSizeLen scBytes + scBytes + 36 by omega)
    have hmulD : (ecdsa0 + ecdsa1) * (txBaseSize tx + compactSizeLen scBytes + scBytes + 36) =
        ecdsa0 * (txBaseSize tx + compactSizeLen scBytes + scBytes + 36) + ecdsa1 * (txBaseSize tx + compactSizeLen scBytes + scBytes + 36) := Nat.add_mul ..
    have hfad0 := Nat.mul_le_mul_left ecdsa0 (show ssLen ≤ scBytes from Nat.le_max_left _ _)
    have hfad1 := Nat.mul_le_mul_left ecdsa1 (show spkLen ≤ scBytes from Nat.le_max_right _ _)
    have hfadD : (ecdsa0 + ecdsa1) * scBytes = ecdsa0 * scBytes + ecdsa1 * scBytes := Nat.add_mul ..
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
  | p2sh pk2Len part2 ecdsa2 hpk2 hbytes2 hopc2 hcost =>
    let hOps := part2.sha256Ops + part2.hash256Ops
    let h160Ops := part2.hash160Ops + 1
    let rOps := part2.ripemd160Ops
    let stp := min scriptSig.length 10000 + 45 + (part2.totalBytes + ecdsa2 + part2.otherOps)
    let scB := min scriptSig.length 10000 + 82 + (part2.pushBytes + part2.rollPickOps * 1520 + part2.stackCopyOps * 1560)
    let inp : CoupledInputSpec :=
      { baseBytes := baseBytes, witBytes := 0, isTapscript := false, isWitnessV0 := false,
        steps := stp, ecdsaChecks := ecdsa2, scriptSigEcdsaChecks := 0, schnorrChecks := 0,
        tapTweaks := 0, uncachedLegacySigHashes := ecdsa2, uncachedWitV0SigHashes := 0,
        hashOps := hOps, hash160Ops := h160Ops, ripemd160Ops := rOps, sha1Ops := part2.sha1Ops, findAndDeleteSigs := ecdsa2,
        scriptCodeBytes := pk2Len, singleOutBytes := 0, peakAllocBytes := 1090176,
        stackCopyOps := part2.rollPickOps + part2.stackCopyOps, stackCopyBytes := scB, scriptBytes := 0, isP2sh := true }
    have hsumOps : max inp.ecdsaChecks inp.findAndDeleteSigs + inp.hashOps + (inp.hash160Ops - (if inp.isP2sh then 1 else 0)) +
        inp.ripemd160Ops + inp.sha1Ops + inp.stackCopyOps ≤
        maxOpsPerScript + (if flags.sigPushOnly || inp.isP2sh then 0 else min maxOpsPerScript (4 * (inp.baseBytes - minInputBaseBytes))) := by
      unfold maxOpsPerScript; dsimp only [inp, hOps, h160Ops, rOps]
      unfold OpPartition.hashOps at hopc2
      simp only [Bool.or_true, ↓reduceIte]; omega
    have hvalid : inp.Valid flags.sigPushOnly := by
      unfold CoupledInputSpec.Valid CoupledInputSpec.nonPushOpBound CoupledInputSpec.baseStepBound
        CoupledInputSpec.stackCopyCap singleInputPeakCapBound maxOpsPerScript maxScriptSize maxStackCopyPerOp
      dsimp only [inp, hOps, h160Ops, rOps, stp, scB]
      unfold OpPartition.hashOps at hopc2; unfold OpPartition.totalBytes at hbytes2 ⊢
      cases flags.sigPushOnly <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
        exact ⟨hbaseMin, rfl, Nat.zero_le _, by omega, by omega, by omega, by omega, by omega, by omega,
          by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
    refine ⟨inp, rfl, Nat.zero_le _, Nat.zero_le _,
      ⟨hvalid, hbaseMax, Nat.zero_le _, by unfold CoupledInputSpec.weightWu; dsimp only [inp]; omega,
        Nat.zero_le _, (fun h => by cases h), (fun h => by cases h),
        fun _ _ => ⟨rfl, rfl, rfl, rfl, hsumOps, fun _ => ⟨hpk2, rfl⟩⟩⟩,
      ⟨hvalid, Nat.zero_le _, (fun h => by cases h), (fun h => by cases h),
        fun _ _ => ⟨rfl, rfl, rfl, rfl, hsumOps⟩⟩,
      costDeltaLe_mono ?_ hcost⟩
    unfold Cost.le Cost.add CoupledInputSpec.toCost CoupledInputSpec.sha256Cost CoupledInputSpec.sha256CallsCost
      preEvalCostDelta sighashPerCheckCap maxElementSize
    dsimp only [inp, hOps, h160Ops, rOps, stp, scB]
    simp only [show (SigVersion.base == .base) = true by decide,
      show (SigVersion.base == .witnessV0) = false by decide, Bool.false_eq_true, ↓reduceIte]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
  | witnessV0 isP2sh scLen part ecdsa eB eC sE pk hsc hbytes hopc hesha hecalls hstep _ hpeakS hcost =>
    have hsE0 : sE = 0 := by unfold maxStackSize at hwitLen; simp only [hwitLen, ↓reduceIte] at hstep; omega
    have hpkLe : pk ≤ singleInputPeakCapBound witBytes := by have := hpeakS hwitLen; unfold singleInputPeakCapBound at this ⊢; omega
    let p2 : Nat := if isP2sh then 1 else 0
    let hOps := part.sha256Ops + part.hash256Ops
    let h160Ops := part.hash160Ops + p2
    let rOps := part.ripemd160Ops
    let stp := (if isP2sh then min scriptSig.length 10000 + 45 else 42) + (part.totalBytes + ecdsa + part.otherOps)
    let scB := (if isP2sh then min scriptSig.length 10000 + 82 else 42) + (part.pushBytes + part.rollPickOps * 1520 + part.stackCopyOps * 1560)
    let inp : CoupledInputSpec :=
      { baseBytes := baseBytes, witBytes := witBytes, isTapscript := false, isWitnessV0 := true,
        steps := stp, ecdsaChecks := ecdsa, scriptSigEcdsaChecks := 0, schnorrChecks := 0, tapTweaks := 0,
        uncachedLegacySigHashes := 0, uncachedWitV0SigHashes := ecdsa, hashOps := hOps, hash160Ops := h160Ops, ripemd160Ops := rOps,
        sha1Ops := part.sha1Ops, findAndDeleteSigs := 0, scriptCodeBytes := scLen,
        singleOutBytes := singleOutHashBytes tx nIn, peakAllocBytes := pk,
        stackCopyOps := part.rollPickOps + part.stackCopyOps, stackCopyBytes := scB, scriptBytes := 0, isP2sh := isP2sh }
    have hvalid : inp.Valid flags.sigPushOnly := by
      unfold CoupledInputSpec.Valid CoupledInputSpec.baseStepBound CoupledInputSpec.nonPushOpBound
        CoupledInputSpec.stackCopyCap maxOpsPerScript maxScriptSize maxStackCopyPerOp
      dsimp only [inp, hOps, h160Ops, rOps, stp, scB, p2]
      unfold OpPartition.hashOps at hopc; unfold OpPartition.totalBytes at hbytes ⊢
      cases isP2sh <;> cases flags.sigPushOnly <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
        exact ⟨hbaseMin, rfl, Nat.zero_le _, by omega, by omega, by omega, by omega, by omega, by omega,
          by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, hpkLe⟩
    have hw0Cond : inp.scriptSigEcdsaChecks = 0 ∧ inp.ecdsaChecks ≤ maxOpsPerScript ∧
        inp.uncachedLegacySigHashes = 0 ∧ inp.schnorrChecks = 0 ∧ inp.tapTweaks = 0 ∧ inp.findAndDeleteSigs = 0 ∧
        inp.ecdsaChecks + inp.hashOps + (inp.hash160Ops - (if inp.isP2sh then 1 else 0)) +
          inp.ripemd160Ops + inp.sha1Ops + inp.stackCopyOps ≤ maxOpsPerScript ∧
        inp.hashOps + inp.hash160Ops ≤ maxOpsPerScript + (if inp.isP2sh then 1 else 0) ∧
        inp.ripemd160Ops + inp.hash160Ops ≤ maxOpsPerScript + (if inp.isP2sh then 1 else 0) := by
      unfold maxOpsPerScript; dsimp only [inp, hOps, h160Ops, rOps, p2]; unfold OpPartition.hashOps at hopc
      cases isP2sh <;> exact ⟨rfl, by omega, rfl, rfl, rfl, rfl, by omega, by omega, by omega⟩
    refine ⟨inp, rfl, Nat.le_refl _, Nat.le_refl _,
      ⟨hvalid, hbaseMax, hwitMax, hweight, hsout, (fun h => by cases h), (fun _ => hw0Cond), (fun _ h => by cases h)⟩,
      ⟨hvalid, Nat.zero_le _, (fun h => by cases h), (fun _ => hw0Cond), (fun _ h => by cases h)⟩,
      costDeltaLe_mono ?_ hcost⟩
    unfold Cost.le Cost.add CoupledInputSpec.toCost CoupledInputSpec.sha256Cost CoupledInputSpec.sha256CallsCost
      preEvalCostDelta sighashPerCheckCap bip143CacheReady maxElementSize
    dsimp only [inp, hOps, h160Ops, rOps, stp, scB, p2]
    simp only [hbip143, ↓reduceIte, hsE0, show (SigVersion.witnessV0 == .base) = false by decide,
      show (SigVersion.witnessV0 == .witnessV0) = true by decide, Bool.false_eq_true]
    have hmulW0 := Nat.mul_le_mul_left ecdsa
      (show singleOutHashBytes tx nIn + 188 + compactSizeLen scLen + scLen ≤ 188 + compactSizeLen scLen + scLen + 32 + singleOutHashBytes tx nIn by omega)
    cases isP2sh <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
      (refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega)
  | taprootKeypath sch aB aC pk hspk34 hsch hschWit hannexSer _ hannexC _ hpeakS hcost =>
    have hpkLe : pk ≤ singleInputPeakCapBound witBytes := by have := hpeakS hwitLen; unfold singleInputPeakCapBound at this ⊢; omega
    have hcap132 := tapSpentCap_eq_132 hspent hspk34
    have hschLeWit : sch ≤ witBytes := by
      by_cases h0 : sch = 0
      · omega
      · have := hschWit (by omega); omega
    let inp : CoupledInputSpec :=
      { baseBytes := baseBytes, witBytes := witBytes, isTapscript := true, isWitnessV0 := false,
        steps := 34, ecdsaChecks := 0, scriptSigEcdsaChecks := 0, schnorrChecks := sch, tapTweaks := 0,
        uncachedLegacySigHashes := 0, uncachedWitV0SigHashes := 0, hashOps := 0, hash160Ops := 0, ripemd160Ops := 0,
        sha1Ops := 0, findAndDeleteSigs := 0, scriptCodeBytes := 0,
        singleOutBytes := singleOutHashBytes tx nIn, peakAllocBytes := pk,
        stackCopyOps := 0, stackCopyBytes := 34, scriptBytes := 0, isP2sh := false }
    have hvalid : inp.Valid flags.sigPushOnly := by
      unfold minInputBaseBytes at hbaseMin
      unfold CoupledInputSpec.Valid CoupledInputSpec.nonPushOpBound CoupledInputSpec.baseStepBound
        CoupledInputSpec.stackCopyCap CoupledInputSpec.weightWu tapscriptWeightPerSig minInputBaseBytes
        maxOpsPerScript maxScriptSize maxStackCopyPerOp
      dsimp only [inp]; simp only [Bool.false_eq_true, ↓reduceIte]
      exact ⟨hbaseMin, rfl, Nat.zero_le _, by omega, by omega, by omega, by omega, by omega, by omega,
        by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, hpkLe⟩
    refine ⟨inp, rfl, Nat.le_refl _, Nat.le_refl _,
      ⟨hvalid, hbaseMax, hwitMax, hweight, hsout,
        (fun _ => ⟨rfl, rfl, rfl, rfl, rfl, by dsimp only [inp]; omega⟩), (fun h => by cases h), (fun h => by cases h)⟩,
      ⟨hvalid, Nat.zero_le _,
        (fun _ => ⟨rfl, rfl, rfl, rfl, by dsimp only [inp]; omega⟩), (fun h => by cases h), (fun h => by cases h)⟩,
      costDeltaLe_mono ?_ hcost⟩
    unfold Cost.le CoupledInputSpec.toCost CoupledInputSpec.sha256Cost CoupledInputSpec.sha256CallsCost maxElementSize
    dsimp only [inp]; rw [hcap132]; simp only [↓reduceIte]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
  | taprootScriptpath scL part tapW sB sC pk hspk34 hser36 hscWit hbytes htapW htapOps hsetupSer _ hsetupC _ hpeakS hcost =>
    have hpkLe : pk ≤ singleInputPeakCapBound witBytes := by have := hpeakS hwitLen; unfold singleInputPeakCapBound at this ⊢; omega
    have hcap132 := tapSpentCap_eq_132 hspent hspk34
    let hOps := part.sha256Ops + part.hash256Ops
    let h160Ops := part.hash160Ops
    let rOps := part.ripemd160Ops
    let stp := 35 + part.totalBytes + part.otherOps
    let scB := 34 + part.pushBytes + part.rollPickOps * 1520 + part.stackCopyOps * 1560
    let inp : CoupledInputSpec :=
      { baseBytes := baseBytes, witBytes := witBytes, isTapscript := true, isWitnessV0 := false,
        steps := stp, ecdsaChecks := 0, scriptSigEcdsaChecks := 0, schnorrChecks := tapW, tapTweaks := 1,
        uncachedLegacySigHashes := 0, uncachedWitV0SigHashes := 0, hashOps := hOps, hash160Ops := h160Ops, ripemd160Ops := rOps,
        sha1Ops := part.sha1Ops, findAndDeleteSigs := 0, scriptCodeBytes := 0,
        singleOutBytes := singleOutHashBytes tx nIn, peakAllocBytes := pk,
        stackCopyOps := part.rollPickOps + part.stackCopyOps, stackCopyBytes := scB, scriptBytes := scL, isP2sh := false }
    have hsumTap : inp.schnorrChecks + inp.hashOps + inp.hash160Ops + inp.ripemd160Ops + inp.sha1Ops + inp.stackCopyOps ≤ inp.witBytes := by
      dsimp only [inp, hOps, h160Ops, rOps]; unfold OpPartition.totalBytes at hbytes; omega
    have hvalid : inp.Valid flags.sigPushOnly := by
      unfold minInputBaseBytes at hbaseMin
      unfold CoupledInputSpec.Valid CoupledInputSpec.nonPushOpBound CoupledInputSpec.baseStepBound
        CoupledInputSpec.stackCopyCap CoupledInputSpec.weightWu tapscriptWeightPerSig minTapscriptInputWu
        minInputBaseBytes maxOpsPerScript maxScriptSize maxStackCopyPerOp
      dsimp only [inp, hOps, h160Ops, rOps, stp, scB]; unfold OpPartition.totalBytes at hbytes ⊢
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact ⟨hbaseMin, rfl, Nat.zero_le _, by omega, by omega, by omega, by omega, by omega, by omega,
        by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, hpkLe⟩
    refine ⟨inp, rfl, Nat.le_refl _, Nat.le_refl _,
      ⟨hvalid, hbaseMax, hwitMax, hweight, hsout, (fun _ => ⟨rfl, rfl, rfl, rfl, rfl, hsumTap⟩),
        (fun h => by cases h), (fun h => by cases h)⟩,
      ⟨hvalid, Nat.zero_le _, (fun _ => ⟨rfl, rfl, rfl, rfl, by omega⟩),
        (fun h => by cases h), (fun h => by cases h)⟩,
      costDeltaLe_mono ?_ hcost⟩
    unfold Cost.le Cost.add CoupledInputSpec.toCost CoupledInputSpec.sha256Cost CoupledInputSpec.sha256CallsCost
      tapEvalCostDelta maxElementSize
    dsimp only [inp, hOps, h160Ops, rOps, stp, scB]; rw [hcap132]
    simp only [and_true, ↓reduceIte]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

theorem verifyScriptRealCost_family_valid
    (hLoop : TightLoopPartitionProp) (hPush : PushOnlyLoopProp)
    (tx : Tx) (nIn : Nat) (amount : Int64) (pre : PrecomputedTxData)
    (scriptSig scriptPubKey : List UInt8) (witness : List (List UInt8))
    (flags : VerifyFlags) (c : Cost) (baseBytes witBytes : Nat)
    (hv : validPrevoutHashes tx) (hpre : ValidPrecomputedHashes (some pre))
    (hbip143 : pre.bip143Ready = true)
    (hspent : ∀ so, pre.spentOutputs[nIn]? = some so → so.scriptPubKey = scriptPubKey)
    (hbaseMin : minInputBaseBytes ≤ baseBytes) (hwitLen : witness.length ≤ maxStackSize)
    (hwitTot : witnessTotalBytes witness ≤ witBytes) (hwitSer : witnessSerializeSize witness ≤ witBytes)
    (hssLen : scriptSig.length ≤ maxScriptSize) (hspkLen : scriptPubKey.length ≤ maxScriptSize)
    (hssBase : scriptSig.length ≤ baseBytes - minInputBaseBytes) :
    ∃ inp : CoupledInputSpec,
      inp.baseBytes = baseBytes ∧ inp.witBytes ≤ witBytes ∧
      inp.singleOutBytes ≤ singleOutHashBytes tx nIn ∧ inp.FamilyValid flags.sigPushOnly ∧
      CostDeltaLe (inp.toCost (txBaseSize tx)) c
        (verifyScriptRealCost tx nIn amount (some pre) scriptSig scriptPubKey witness flags c).2 := by
  obtain ⟨inp, hb, hw, hs, _, hfam, hcost⟩ :=
    verifyScriptRealCost_to_coupledInputSpec hLoop hPush tx nIn amount pre scriptSig scriptPubKey witness
      flags c baseBytes witBytes (4 * baseBytes + witBytes) (max baseBytes (singleOutHashBytes tx nIn))
      hv hpre hbip143 hspent hbaseMin (Nat.le_max_left _ _) hwitLen hwitTot hwitSer
      (by omega) (Nat.le_refl _) hssLen hspkLen hssBase (Nat.le_max_right _ _)
  exact ⟨inp, hb, hw, hs, hfam, hcost⟩

def witnessProgramSha256Cap (tx : Tx) (nIn : Nat) (txdata : Option PrecomputedTxData)
    (witness : List (List UInt8)) : Nat :=
  max (witnessTotalBytes witness + 201 * max 552 (sighashPerCheckCap tx nIn .witnessV0 txdata 10000))
    (16595 + witnessTotalBytes witness * 554 +
      (witnessSerializeSize witness / 50 + 1) * tapSighashPerCheckCap tx nIn txdata)

def verifyScriptSha256Cap (tx : Tx) (nIn : Nat) (txdata : Option PrecomputedTxData)
    (witness : List (List UInt8)) (flags : VerifyFlags) : Nat :=
  (if flags.sigPushOnly then 201 else 402) * max 552 (sighashPerCheckCap tx nIn .base txdata 10000) +
    201 * max 552 (sighashPerCheckCap tx nIn .base txdata 520) +
    witnessProgramSha256Cap tx nIn txdata witness

def universalSha256CallsCap (witness : List (List UInt8)) (flags : VerifyFlags) : Nat :=
  (if flags.sigPushOnly then 402 else 804) + 402 + max 1609 (131 + 2 * witnessTotalBytes witness)

def universalHash160CallsCap (witness : List (List UInt8)) : Nat :=
  603 + max 201 (witnessTotalBytes witness)

def universalVerifyScriptCap (tx : Tx) (nIn : Nat) (txdata : Option PrecomputedTxData)
    (witness : List (List UInt8)) (flags : VerifyFlags) : Cost :=
  { steps := 20520 * 1561 + witness.length + max 10000 (witnessTotalBytes witness) * 1561
    sha256Bytes := verifyScriptSha256Cap tx nIn txdata witness flags
    sha256Calls := universalSha256CallsCap witness flags
    ripemd160Bytes := 603 * 520 + max (201 * 520) (witnessTotalBytes witness * 520)
    ripemd160Calls := universalHash160CallsCap witness
    sha1Bytes := 603 * 520 + max (201 * 520) (witnessTotalBytes witness * 520)
    sha1Calls := universalHash160CallsCap witness
    ecdsaChecks := if flags.sigPushOnly then 201 else 402
    schnorrChecks := witnessSerializeSize witness / 50 + 1
    tapTweaks := 1
    pubkeyParses := (if flags.sigPushOnly then 201 else 402) + witnessSerializeSize witness / 50 + 3
    findAndDeleteBytes := if flags.sigPushOnly then 201 * 10000 else 402 * 10000
    stackCopyBytes := 20520 * 1561 + witness.length + max 10000 (witnessTotalBytes witness) * 1561
    peakAllocBytes := verifyScriptPeakCap witness }

private theorem sighashPerCheckCap_mono {tx : Tx} {nIn : Nat} {sv : SigVersion}
    {txdata : Option PrecomputedTxData} {a b : Nat} (h : a ≤ b) :
    sighashPerCheckCap tx nIn sv txdata a ≤ sighashPerCheckCap tx nIn sv txdata b := by
  have := compactSizeLen_mono h; unfold sighashPerCheckCap; cases sv <;> dsimp only <;> omega

private theorem mul_add_le_max_mul {a b c d m k : Nat}
    (ha : a ≤ m) (hb : b ≤ m) (hcd : c + d ≤ k) : c * a + d * b ≤ k * m := by
  have := Nat.mul_le_mul_left c ha; have := Nat.mul_le_mul_left d hb
  have h3 := Nat.mul_le_mul_right m hcd; rw [Nat.add_mul] at h3; omega

private theorem preEval_sha256Bytes_le {tx : Tx} {nIn : Nat} {sv : SigVersion}
    {txdata : Option PrecomputedTxData} {len lim : Nat} {part : OpPartition} {ecdsa : Nat}
    (hlen : len ≤ lim) (hopc : part.sha256Ops + part.hash160Ops + part.hash256Ops + ecdsa ≤ 201) :
    part.sha256Ops * 520 + part.hash160Ops * 520 + part.hash256Ops * 552 +
        ecdsa * sighashPerCheckCap tx nIn sv txdata len ≤
      201 * max 552 (sighashPerCheckCap tx nIn sv txdata lim) := by
  have h2 : part.sha256Ops * 520 + part.hash160Ops * 520 + part.hash256Ops * 552 ≤
      (part.sha256Ops + part.hash160Ops + part.hash256Ops) * 552 := by
    rw [Nat.add_mul, Nat.add_mul]
    exact Nat.add_le_add_right
      (Nat.add_le_add (Nat.mul_le_mul_left _ (by decide)) (Nat.mul_le_mul_left _ (by decide))) _
  have h1 := mul_add_le_max_mul (Nat.le_max_left 552 (sighashPerCheckCap tx nIn sv txdata lim))
    (Nat.le_trans (sighashPerCheckCap_mono hlen) (Nat.le_max_right 552 _)) hopc
  exact Nat.le_trans (Nat.add_le_add_right h2 _) h1

theorem verifyScriptRealCost_universal_bounds_of_loop
    (hLoop : TightLoopPartitionProp) (hPush : PushOnlyLoopProp)
    (tx : Tx) (nIn : Nat) (amount : Int64) (txdata : Option PrecomputedTxData)
    (scriptSig scriptPubKey : List UInt8) (witness : List (List UInt8))
    (flags : VerifyFlags) (c : Cost)
    (hv : validPrevoutHashes tx) (hpre : ValidPrecomputedHashes txdata) :
    CostDeltaLe (universalVerifyScriptCap tx nIn txdata witness flags) c
      (verifyScriptRealCost tx nIn amount txdata scriptSig scriptPubKey witness flags c).2 := by
  have hout := verifyScriptRealCost_bridge hLoop hPush tx nIn amount txdata scriptSig scriptPubKey witness flags c hv hpre
  have hpk1090 : 1090176 ≤ verifyScriptPeakCap witness := Nat.le_max_left _ _
  clear hLoop hPush hv hpre
  cases hout with
  | legacy ssLen spkLen part0 part1 ecdsa0 ecdsa1 ssPush exSt exSc hssL hspkL hspo hpushT hpushF hbytes1 hopc1 hcost =>
    refine costDeltaLe_mono ?_ hcost; clear hcost
    unfold OpPartition.hashOps at hopc1; unfold OpPartition.totalBytes at hbytes1
    have hfad1 := Nat.mul_le_mul_left ecdsa1 (show spkLen ≤ 10000 by omega)
    unfold Cost.le Cost.add universalVerifyScriptCap universalSha256CallsCap universalHash160CallsCap preEvalCostDelta; dsimp only
    simp only [show (SigVersion.base == .base) = true by decide,
      show (SigVersion.base == .witnessV0) = false by decide, Bool.false_eq_true, ↓reduceIte]
    unfold OpPartition.totalBytes
    cases ssPush with
    | true =>
      obtain ⟨rfl, rfl, h1, h2⟩ := hpushT rfl
      simp only [OpPartition.zero, Nat.zero_mul, Nat.add_zero, Nat.zero_add]
      cases hf : flags.sigPushOnly <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
        exact ⟨by omega,
          by
            have hsha1 := preEval_sha256Bytes_le (tx := tx) (nIn := nIn) (sv := .base) (txdata := txdata)
              (show spkLen ≤ 10000 by omega) (show part1.sha256Ops + part1.hash160Ops + part1.hash256Ops + ecdsa1 ≤ 201 by omega)
            have hbaseGe := Nat.mul_le_mul_right (max 552 (sighashPerCheckCap tx nIn .base txdata 10000))
              (show 201 ≤ if flags.sigPushOnly = true then 201 else 402 by cases flags.sigPushOnly <;> decide)
            unfold verifyScriptSha256Cap; simp only [hf, Bool.false_eq_true, ↓reduceIte] at hbaseGe ⊢
            exact Nat.le_trans hsha1 (Nat.le_trans hbaseGe (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))),
          by omega, by omega, by omega, by omega, by omega, by omega,
          Nat.zero_le _, Nat.zero_le _, by omega,
          Nat.le_trans hfad1 (Nat.mul_le_mul_right 10000 (by omega)),
          by omega, Nat.le_refl _, by omega⟩
    | false =>
      have hf : flags.sigPushOnly = false := by
        cases h : flags.sigPushOnly
        · rfl
        · exact (Bool.false_ne_true (hspo h)).elim
      obtain ⟨rfl, rfl, hb0, ho0, _⟩ := hpushF rfl
      simp only [hf, Bool.false_eq_true, ↓reduceIte]
      unfold OpPartition.hashOps at ho0; unfold OpPartition.totalBytes at hb0
      have hfad0 := Nat.mul_le_mul_left ecdsa0 (show ssLen ≤ 10000 by omega)
      exact ⟨by omega,
        by
          have hsha0 := preEval_sha256Bytes_le (tx := tx) (nIn := nIn) (sv := .base) (txdata := txdata)
            (show ssLen ≤ 10000 by omega) (show part0.sha256Ops + part0.hash160Ops + part0.hash256Ops + ecdsa0 ≤ 201 by omega)
          have hsha1 := preEval_sha256Bytes_le (tx := tx) (nIn := nIn) (sv := .base) (txdata := txdata)
            (show spkLen ≤ 10000 by omega) (show part1.sha256Ops + part1.hash160Ops + part1.hash256Ops + ecdsa1 ≤ 201 by omega)
          unfold verifyScriptSha256Cap; simp only [hf, Bool.false_eq_true, ↓reduceIte]
          have hadd := Nat.add_le_add hsha0 hsha1
          have h402 : 201 * max 552 (sighashPerCheckCap tx nIn .base txdata 10000) +
              201 * max 552 (sighashPerCheckCap tx nIn .base txdata 10000) =
              402 * max 552 (sighashPerCheckCap tx nIn .base txdata 10000) := by rw [← Nat.add_mul]
          rw [h402] at hadd
          exact Nat.le_trans (Nat.le_of_eq (Nat.zero_add _)) (Nat.le_trans hadd (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))),
        by omega, by omega, by omega, by omega, by omega, by omega,
        Nat.zero_le _, Nat.zero_le _, by omega, by omega, by omega, Nat.le_refl _, by omega⟩
  | p2sh pk2Len part2 ecdsa2 hpk2 hbytes2 hopc2 hcost =>
    refine costDeltaLe_mono ?_ hcost; clear hcost
    unfold OpPartition.hashOps at hopc2; unfold OpPartition.totalBytes at hbytes2
    have hfad2 := Nat.mul_le_mul_left ecdsa2 (show pk2Len ≤ 10000 by omega)
    unfold Cost.le Cost.add universalVerifyScriptCap universalSha256CallsCap universalHash160CallsCap preEvalCostDelta; dsimp only
    simp only [show (SigVersion.base == .base) = true by decide,
      show (SigVersion.base == .witnessV0) = false by decide, Bool.false_eq_true, ↓reduceIte]
    unfold OpPartition.totalBytes
    cases hf : flags.sigPushOnly <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
      exact ⟨by omega,
        by
          have hsha2 := preEval_sha256Bytes_le (tx := tx) (nIn := nIn) (sv := .base) (txdata := txdata)
            hpk2 (show part2.sha256Ops + part2.hash160Ops + part2.hash256Ops + ecdsa2 ≤ 201 by omega)
          have h520 : 520 ≤ (if flags.sigPushOnly = true then 201 else 402) * max 552 (sighashPerCheckCap tx nIn .base txdata 10000) :=
            Nat.le_trans (by decide : 520 ≤ 201 * 552)
              (Nat.mul_le_mul (by cases flags.sigPushOnly <;> decide) (Nat.le_max_left 552 _))
          unfold verifyScriptSha256Cap
          exact Nat.le_trans (Nat.add_le_add h520 hsha2) (Nat.le_add_right _ _),
        by omega, by omega, by omega, by omega, by omega, by omega,
        Nat.zero_le _, Nat.zero_le _, by omega, by omega, by omega, Nat.le_refl _, by omega⟩
  | witnessV0 isP2sh scLen part ecdsa eB eC sE pk hsc hbytes hopc hesha hecalls hstep hpeakU _ hcost =>
    refine costDeltaLe_mono ?_ hcost; clear hcost
    unfold OpPartition.hashOps at hopc; unfold OpPartition.totalBytes at hbytes
    have hstepBound : sE ≤ witness.length := by split at hstep <;> omega
    have hecCalls : ecdsa * (if bip143CacheReady txdata = true then 4 else 8) ≤ ecdsa * 8 := by split <;> omega
    unfold Cost.le Cost.add universalVerifyScriptCap universalSha256CallsCap universalHash160CallsCap preEvalCostDelta; dsimp only
    simp only [show (SigVersion.witnessV0 == .base) = false by decide,
      show (SigVersion.witnessV0 == .witnessV0) = true by decide, Bool.false_eq_true, ↓reduceIte]
    unfold OpPartition.totalBytes
    cases isP2sh <;> cases hf : flags.sigPushOnly <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
      exact ⟨by omega,
        by
          have hshaW0 := preEval_sha256Bytes_le (tx := tx) (nIn := nIn) (sv := .witnessV0) (txdata := txdata)
            hsc (show part.sha256Ops + part.hash160Ops + part.hash256Ops + ecdsa ≤ 201 by omega)
          have h520 : 520 ≤ (if flags.sigPushOnly = true then 201 else 402) * max 552 (sighashPerCheckCap tx nIn .base txdata 10000) :=
            Nat.le_trans (by decide : 520 ≤ 201 * 552)
              (Nat.mul_le_mul (by cases flags.sigPushOnly <;> decide) (Nat.le_max_left 552 _))
          have hwLe := Nat.le_max_left
            (witnessTotalBytes witness + 201 * max 552 (sighashPerCheckCap tx nIn .witnessV0 txdata 10000))
            (16595 + witnessTotalBytes witness * 554 + (witnessSerializeSize witness / 50 + 1) * tapSighashPerCheckCap tx nIn txdata)
          unfold verifyScriptSha256Cap witnessProgramSha256Cap
          simp only [hf, Bool.false_eq_true, ↓reduceIte] at h520 ⊢
          first
          | exact Nat.le_trans (Nat.add_le_add (by omega : 0 + eB ≤ witnessTotalBytes witness) hshaW0)
              (Nat.le_trans hwLe (Nat.le_add_left _ _))
          | (have h1 := Nat.add_le_add hesha hshaW0
             have h2 := Nat.le_trans h1 hwLe
             have h3 := Nat.add_le_add
               (Nat.le_trans h520 (Nat.le_add_right _ (201 * max 552 (sighashPerCheckCap tx nIn .base txdata 520)))) h2
             exact Nat.le_trans (Nat.le_of_eq (Nat.add_assoc 520 eB _)) h3),
        by omega, by omega, by omega, by omega, by omega, by omega,
        Nat.zero_le _, Nat.zero_le _, by omega, Nat.zero_le _, by omega, Nat.le_refl _, by omega⟩
  | taprootKeypath sch aB aC pk _ hsch _ _ hannexTot hannexC hpeakU _ hcost =>
    refine costDeltaLe_mono ?_ hcost; clear hcost
    unfold Cost.le universalVerifyScriptCap universalSha256CallsCap universalHash160CallsCap; dsimp only
    cases flags.sigPushOnly <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
      exact ⟨by omega,
        by
          have h1 : sch * (176 + tapSpentCap txdata nIn) + (if sch > 0 then singleOutHashBytes tx nIn else 0) ≤
              1 * tapSighashPerCheckCap tx nIn txdata := by
            change _ ≤ 1 * (176 + tapSpentCap txdata nIn + max 32 (singleOutHashBytes tx nIn))
            by_cases hs0 : sch = 0
            · simp [hs0]
            · have hs1 : sch = 1 := by omega
              subst hs1; simp; omega
          have hmulSch := Nat.le_trans h1 (Nat.mul_le_mul_right _ (show 1 ≤ witnessSerializeSize witness / 50 + 1 by omega))
          have haLe : aB ≤ 16595 + witnessTotalBytes witness * 554 := by omega
          have hwLe := Nat.le_max_right
            (witnessTotalBytes witness + 201 * max 552 (sighashPerCheckCap tx nIn .witnessV0 txdata 10000))
            (16595 + witnessTotalBytes witness * 554 + (witnessSerializeSize witness / 50 + 1) * tapSighashPerCheckCap tx nIn txdata)
          unfold verifyScriptSha256Cap witnessProgramSha256Cap
          exact Nat.le_trans (by rw [Nat.add_assoc]; exact Nat.add_le_add haLe hmulSch)
            (Nat.le_trans hwLe (Nat.le_add_left _ _)),
        by omega, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _,
        Nat.zero_le _, by omega, Nat.zero_le _, by omega, Nat.zero_le _, by omega, Nat.le_refl _, hpeakU⟩
  | taprootScriptpath scL part tapW sB sC pk _ _ hscWit hbytes htapW htapOps _ hsetupTot hsetupC hpeakU _ hcost =>
    refine costDeltaLe_mono ?_ hcost; clear hcost
    unfold OpPartition.totalBytes at hbytes
    unfold Cost.le Cost.add universalVerifyScriptCap universalSha256CallsCap universalHash160CallsCap tapEvalCostDelta; dsimp only
    unfold OpPartition.totalBytes
    cases flags.sigPushOnly <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
      exact ⟨by omega,
        by
          simp only [and_true]
          have h1 : tapW * (176 + tapSpentCap txdata nIn) +
              (if tapW > 0 then singleOutHashBytes tx nIn else 0) ≤
              tapW * tapSighashPerCheckCap tx nIn txdata := by
            change _ ≤ tapW * (176 + tapSpentCap txdata nIn + max 32 (singleOutHashBytes tx nIn))
            by_cases ht0 : tapW = 0
            · simp [ht0]
            · have hsLe := Nat.le_trans (Nat.le_max_right 32 (singleOutHashBytes tx nIn))
                (Nat.le_trans (by omega : max 32 (singleOutHashBytes tx nIn) ≤ 1 * max 32 (singleOutHashBytes tx nIn))
                  (Nat.mul_le_mul_right _ (show 1 ≤ tapW by omega)))
              have hdist := Nat.mul_add tapW (176 + tapSpentCap txdata nIn) (max 32 (singleOutHashBytes tx nIn))
              have hpos : tapW > 0 := by omega
              simp only [hpos, ↓reduceIte]; omega
          have hmulTap := Nat.le_trans h1 (Nat.mul_le_mul_right _ htapW)
          have hpreTap : sB + (part.sha256Ops * 520 + part.hash160Ops * 520 + part.hash256Ops * 552) ≤
              16595 + witnessTotalBytes witness * 554 := by omega
          have hwLe := Nat.le_max_right
            (witnessTotalBytes witness + 201 * max 552 (sighashPerCheckCap tx nIn .witnessV0 txdata 10000))
            (16595 + witnessTotalBytes witness * 554 + (witnessSerializeSize witness / 50 + 1) * tapSighashPerCheckCap tx nIn txdata)
          unfold verifyScriptSha256Cap witnessProgramSha256Cap
          have hcomb := Nat.add_le_add hpreTap hmulTap
          have hassoc : sB + (part.sha256Ops * 520 + part.hash160Ops * 520 + part.hash256Ops * 552 +
              tapW * (176 + tapSpentCap txdata nIn) + (if tapW > 0 then singleOutHashBytes tx nIn else 0)) =
              sB + (part.sha256Ops * 520 + part.hash160Ops * 520 + part.hash256Ops * 552) +
              (tapW * (176 + tapSpentCap txdata nIn) + (if tapW > 0 then singleOutHashBytes tx nIn else 0)) := by
            simp only [Nat.add_assoc]
          rw [hassoc]
          exact Nat.le_trans hcomb (Nat.le_trans hwLe (Nat.le_add_left _ _)),
        by omega, by omega, by omega, by omega, by omega, Nat.zero_le _,
        by omega, Nat.le_refl _, by omega, Nat.zero_le _, by omega, Nat.le_refl _, by omega⟩

end ScriptCost
