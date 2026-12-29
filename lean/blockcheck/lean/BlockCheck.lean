import BlockTypes
import WitnessCommit
import Common.Bytes
import Common.Sha256

namespace BlockCheck

def natToLEBytes (n : Nat) : List UInt8 :=
  if h : n = 0 then []
  else UInt8.ofNat (n % 256) :: natToLEBytes (n / 256)
termination_by n
decreasing_by omega

def serializeScriptNumNat (n : Nat) : List UInt8 :=
  let bs := natToLEBytes n
  match bs.getLast? with
  | none => []
  | some last => if (last &&& 0x80) != 0 then bs ++ [0x00] else bs

def encodeBip34Height (h : Nat) : List UInt8 :=
  if h == 0 then [0x00]
  else if h ≤ 16 then [UInt8.ofNat (0x50 + h)]
  else Bytes.scriptPush (serializeScriptNumNat h)

def findLastWitnessCommitment (voutScripts : List (List UInt8)) : Option (List UInt8) :=
  voutScripts.foldl (fun acc s => if isWitnessCommitmentScript s then some s else acc) none

def checkWitnessCommitment (ctx : ContextualBlockCtx) : Bool :=
  if ctx.segwitActive then
    match findLastWitnessCommitment ctx.coinbase.voutScripts with
    | none => !ctx.anyTxHasWitness
    | some commitScript =>
      let commitHash := (commitScript.drop 6).take 32
      match ctx.coinbase.witnessStack with
      | [nonce] =>
        ctx.coinbase.hasWitness &&
        nonce.length == 32 &&
        sha256d (ctx.witnessMerkleRoot ++ nonce) == commitHash
      | _ => false
  else
    !ctx.anyTxHasWitness

def contextualCheckBlock (ctx : ContextualBlockCtx) : Bool :=
  let bip34Ok :=
    if ctx.bip34Active then
      let expected := encodeBip34Height ctx.height
      ctx.coinbase.scriptSig.take expected.length == expected
    else
      true
  ctx.allTxsFinal &&
  bip34Ok &&
  checkWitnessCommitment ctx &&
  decide (ctx.blockWeight ≤ MAX_BLOCK_WEIGHT)

theorem bip34_height_zero_is_op0 : encodeBip34Height 0 = [0x00] := rfl

theorem bip34_height_small (h : Nat) (h1 : 1 ≤ h) (h16 : h ≤ 16) :
    encodeBip34Height h = [UInt8.ofNat (0x50 + h)] := by
  have h0 : h ≠ 0 := by omega
  simp [encodeBip34Height, h0, h16]

theorem natToLEBytes_zero : natToLEBytes 0 = [] := by
  rw [natToLEBytes]; simp

theorem natToLEBytes_ne_zero {n : Nat} (h : n ≠ 0) :
    natToLEBytes n = UInt8.ofNat (n % 256) :: natToLEBytes (n / 256) := by
  rw [natToLEBytes]; simp [h]

theorem bip34_height_17 : encodeBip34Height 17 = [0x01, 0x11] := by
  have hle : natToLEBytes 17 = [0x11] := by
    rw [natToLEBytes_ne_zero (by omega)]; simp only [Nat.reduceMod, Nat.reduceDiv]
    rw [natToLEBytes_zero]; rfl
  simp [encodeBip34Height, serializeScriptNumNat, hle, Bytes.scriptPush]

theorem bip34_height_127 : encodeBip34Height 127 = [0x01, 0x7f] := by
  have hle : natToLEBytes 127 = [0x7f] := by
    rw [natToLEBytes_ne_zero (by omega)]; simp only [Nat.reduceMod, Nat.reduceDiv]
    rw [natToLEBytes_zero]; rfl
  simp [encodeBip34Height, serializeScriptNumNat, hle, Bytes.scriptPush]

theorem bip34_height_128 : encodeBip34Height 128 = [0x02, 0x80, 0x00] := by
  have hle : natToLEBytes 128 = [0x80] := by
    rw [natToLEBytes_ne_zero (by omega)]; simp only [Nat.reduceMod, Nat.reduceDiv]
    rw [natToLEBytes_zero]; rfl
  simp [encodeBip34Height, serializeScriptNumNat, hle, Bytes.scriptPush]

theorem bip34_height_227836 : encodeBip34Height 227836 = [0x03, 0xfc, 0x79, 0x03] := by
  have hle : natToLEBytes 227836 = [0xfc, 0x79, 0x03] := by
    rw [natToLEBytes_ne_zero (by omega)]; simp only [Nat.reduceMod, Nat.reduceDiv]
    rw [natToLEBytes_ne_zero (by omega)]; simp only [Nat.reduceMod, Nat.reduceDiv]
    rw [natToLEBytes_ne_zero (by omega)]; simp only [Nat.reduceMod, Nat.reduceDiv]
    rw [natToLEBytes_zero]; rfl
  simp [encodeBip34Height, serializeScriptNumNat, hle, Bytes.scriptPush]

theorem contextualBlock_weight_bounded (ctx : ContextualBlockCtx)
    (h : contextualCheckBlock ctx = true) :
    ctx.blockWeight ≤ MAX_BLOCK_WEIGHT := by
  simp only [contextualCheckBlock, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.2

theorem contextualBlock_requires_all_final (ctx : ContextualBlockCtx)
    (h : contextualCheckBlock ctx = true) :
    ctx.allTxsFinal = true := by
  simp only [contextualCheckBlock, Bool.and_eq_true] at h
  exact h.1.1.1

theorem contextualBlock_bip34_prefix (ctx : ContextualBlockCtx)
    (hb34 : ctx.bip34Active = true)
    (h : contextualCheckBlock ctx = true) :
    ctx.coinbase.scriptSig.take (encodeBip34Height ctx.height).length =
      encodeBip34Height ctx.height := by
  simp only [contextualCheckBlock, hb34, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at h
  exact h.1.1.2

private theorem findLastWitnessCommitment_foldl_spec
    (xs : List (List UInt8)) (acc : Option (List UInt8)) (s : List UInt8)
    (h : xs.foldl (fun a x => if isWitnessCommitmentScript x then some x else a) acc = some s) :
    (acc = some s) ∨ (s ∈ xs ∧ isWitnessCommitmentScript s = true) := by
  induction xs generalizing acc with
  | nil =>
    exact Or.inl h
  | cons x rest ih =>
    simp only [List.foldl_cons] at h
    rcases ih _ h with hacc | ⟨hmem, hpred⟩
    · split at hacc
      · rename_i hx
        injection hacc with hxs
        subst hxs
        exact Or.inr ⟨List.mem_cons_self, hx⟩
      · exact Or.inl hacc
    · exact Or.inr ⟨List.mem_cons_of_mem x hmem, hpred⟩

theorem findLastWitnessCommitment_some_spec (xs : List (List UInt8)) (s : List UInt8)
    (h : findLastWitnessCommitment xs = some s) :
    s ∈ xs ∧ s.length ≥ MINIMUM_WITNESS_COMMITMENT ∧ s.take 6 = WITNESS_COMMITMENT_PREFIX := by
  rcases findLastWitnessCommitment_foldl_spec xs none s h with hnone | ⟨hmem, hpred⟩
  · cases hnone
  · simp only [isWitnessCommitmentScript, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hpred
    exact ⟨hmem, hpred.1, hpred.2⟩

theorem contextualBlock_segwit_requires_commit_if_witness (ctx : ContextualBlockCtx)
    (hseg : ctx.segwitActive = true)
    (hwit : ctx.anyTxHasWitness = true)
    (h : contextualCheckBlock ctx = true) :
    ∃ s ∈ ctx.coinbase.voutScripts,
      s.length ≥ MINIMUM_WITNESS_COMMITMENT ∧ s.take 6 = WITNESS_COMMITMENT_PREFIX := by
  simp only [contextualCheckBlock, Bool.and_eq_true] at h
  have hwc : checkWitnessCommitment ctx = true := h.1.2
  simp only [checkWitnessCommitment, hseg, ↓reduceIte] at hwc
  cases hfind : findLastWitnessCommitment ctx.coinbase.voutScripts with
  | none =>
    simp [hfind, hwit] at hwc
  | some s =>
    have ⟨hmem, hlen, hpre⟩ := findLastWitnessCommitment_some_spec _ _ hfind
    exact ⟨s, hmem, hlen, hpre⟩

theorem contextualBlock_no_witness_without_segwit (ctx : ContextualBlockCtx)
    (hseg : ctx.segwitActive = false)
    (h : contextualCheckBlock ctx = true) :
    ctx.anyTxHasWitness = false := by
  simp only [contextualCheckBlock, Bool.and_eq_true] at h
  have hwc : checkWitnessCommitment ctx = true := h.1.2
  simp only [checkWitnessCommitment, hseg, Bool.false_eq_true, ↓reduceIte, Bool.not_eq_true'] at hwc
  exact hwc

end BlockCheck
