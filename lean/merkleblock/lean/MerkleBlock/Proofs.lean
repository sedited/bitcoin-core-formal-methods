import MerkleBlock.Types
import MerkleBlock.Bits
import MerkleBlock.Tree
import ConsensusSer
import Merkle

namespace MerkleBlock

/-! # BIP 37 `CPartialMerkleTree` Soundness, Completeness, Wire Roundtrip, and CVE-2012-2459 Theorems

This module proves the core correctness and security properties of Bitcoin Core's
`CPartialMerkleTree` (`src/merkleblock.{h,cpp}`):

1. **Root Equivalence & CVE-2012-2459 Mutation Bridge** (`calcHash_root_eq_blockCheck_merkleRoot`,
   `computeMerkleRoot_not_mutated_iff_noDupSiblings`):
   `MerkleBlock.calcHash` at `(calcTreeHeight txids.length, 0)` equals
   `(BlockCheck.computeMerkleRoot txids).1`, and `BlockCheck`'s CVE-2012-2459 mutation flag is
   `false` if and only if no adjacent sibling hashes collide at any tree level.
2. **Build → Extract Completeness & Exact Recovery** (`traverseAndExtract_traverseAndBuild`,
   `extractMatches_buildPartialMerkleTree`):
   For any pair-compression function `compress`, `traverseAndExtractGeneric` on the `(vHash, vBits)`
   emitted by `traverseAndBuildGeneric` consumes the exact hash and bit counts, computes
   `calcHashGeneric`, and recovers the exact strictly increasing matched `(txid, index)` pairs.
3. **End-to-End Wire Roundtrip** (`extractMatches_unserialize_serialize`,
   `extractMatches_unserialize_serialize_build`):
   `Build → Serialize → Unserialize → ExtractMatches` recovers the exact same
   `(root, matchedTxids, matchedIndices)`, despite `unserializePartialMerkleTree` zero-padding
   `vBits` to a byte boundary.
4. **Extraction Soundness, Trailing-Data Rejection, and CVE-2012-2459 Protection**
   (`extractMatches_some_bounds`, `extractMatches_rejects_dup_siblings`,
   `extractMatches_rejects_unconsumed_hashes`, `extractMatches_rejects_unconsumed_bit_bytes`).
-/

/-! ### Section 1: List and Tree-Geometry Helpers -/

private theorem getD_eq_getElem {α : Type} (xs : List α) (i : Nat) (d : α)
    (hi : i < xs.length) :
    xs.getD i d = xs[i] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  rfl

private theorem getD_eq_default {α : Type} (xs : List α) (i : Nat) (d : α)
    (hi : xs.length ≤ i) :
    xs.getD i d = d := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hi]
  rfl

private theorem getD_append_left {α : Type} (xs ys : List α) (i : Nat) (d : α)
    (hi : i < xs.length) :
    (xs ++ ys).getD i d = xs.getD i d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

private theorem getD_append_right {α : Type} (xs ys : List α) (i : Nat) (d : α)
    (hi : xs.length ≤ i) :
    (xs ++ ys).getD i d = ys.getD (i - xs.length) d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_right hi]

private theorem getD_mid {α : Type} (pre mid post : List α) (i : Nat) (d : α)
    (hi : i < mid.length) :
    (pre ++ mid ++ post).getD (pre.length + i) d = mid.getD i d := by
  rw [List.append_assoc, getD_append_right pre (mid ++ post) (pre.length + i) d (Nat.le_add_right _ _)]
  simp only [Nat.add_sub_cancel_left]
  exact getD_append_left mid post i d hi

private theorem getD_mem_of_lt {α : Type} (xs : List α) (i : Nat) (d : α)
    (hi : i < xs.length) :
    xs.getD i d ∈ xs := by
  rw [getD_eq_getElem xs i d hi]
  exact List.getElem_mem hi

/-- Exact characterization of valid node positions at `height`: `pos` is within the tree width
    at `height` iff the leftmost leaf in subtree `(height, pos)` is `< n`. -/
theorem lt_calcTreeWidth_iff (n height pos : Nat) :
    pos < calcTreeWidth n height ↔ pos * 2 ^ height < n := by
  rw [calcTreeWidth_eq_div]
  have hp : 2 ^ height > 0 := Nat.two_pow_pos height
  constructor
  · intro hlt
    have hle : pos + 1 ≤ (n + 2 ^ height - 1) / 2 ^ height := hlt
    have hmul : (pos + 1) * 2 ^ height ≤ n + 2 ^ height - 1 :=
      (Nat.le_div_iff_mul_le hp).mp hle
    have hexp : (pos + 1) * 2 ^ height = pos * 2 ^ height + 2 ^ height := by
      rw [Nat.add_mul, Nat.one_mul]
    omega
  · intro hlt
    have hmul : (pos + 1) * 2 ^ height ≤ n + 2 ^ height - 1 := by
      rw [Nat.add_mul, Nat.one_mul]
      omega
    have hle : pos + 1 ≤ (n + 2 ^ height - 1) / 2 ^ height :=
      (Nat.le_div_iff_mul_le hp).mpr hmul
    omega

theorem left_child_lt_calcTreeWidth (n h pos : Nat)
    (hpos : pos < calcTreeWidth n (h + 1)) :
    pos * 2 < calcTreeWidth n h := by
  rw [lt_calcTreeWidth_iff] at hpos ⊢
  have hpow : 2 ^ (h + 1) = 2 * 2 ^ h := by rw [Nat.pow_succ, Nat.mul_comm]
  rw [hpow, ← Nat.mul_assoc] at hpos
  exact hpos

theorem calcTreeWidth_half (n k : Nat) :
    calcTreeWidth ((n + 1) / 2) k = calcTreeWidth n (k + 1) := by
  induction k with
  | zero =>
    rw [calcTreeWidth_zero_height, calcTreeWidth_succ, calcTreeWidth_zero_height]
  | succ k ih =>
    rw [calcTreeWidth_succ, calcTreeWidth_succ, ih]

theorem calcTreeHeight_zero : calcTreeHeight 0 = 0 := by
  have h := calcTreeHeight_le_of_le_pow 0 0 (by simp)
  omega

theorem calcTreeHeight_one : calcTreeHeight 1 = 0 := by
  have h := calcTreeHeight_le_of_le_pow 1 0 (by simp)
  omega

theorem calcTreeHeight_succ_half (n : Nat) (hn : n ≥ 2) :
    calcTreeHeight n = calcTreeHeight ((n + 1) / 2) + 1 := by
  have hge1 : calcTreeHeight n ≥ 1 := by
    match h0 : calcTreeHeight n with
    | 0 =>
      have hspec := calcTreeHeight_spec n
      rw [h0, calcTreeWidth_zero_height] at hspec
      omega
    | _ + 1 => omega
  have hle1 : calcTreeHeight n ≤ calcTreeHeight ((n + 1) / 2) + 1 := by
    match Nat.lt_or_ge (calcTreeHeight ((n + 1) / 2) + 1) (calcTreeHeight n) with
    | Or.inr hok => exact hok
    | Or.inl hlt =>
      have hmin := calcTreeHeight_minimal n (calcTreeHeight ((n + 1) / 2) + 1) hlt
      have hspec := calcTreeHeight_spec ((n + 1) / 2)
      rw [calcTreeWidth_half] at hspec
      omega
  have hle2 : calcTreeHeight ((n + 1) / 2) + 1 ≤ calcTreeHeight n := by
    match Nat.lt_or_ge (calcTreeHeight n - 1) (calcTreeHeight ((n + 1) / 2)) with
    | Or.inr hok => omega
    | Or.inl hlt =>
      have hmin := calcTreeHeight_minimal ((n + 1) / 2) (calcTreeHeight n - 1) hlt
      rw [calcTreeWidth_half] at hmin
      have hEq : calcTreeHeight n - 1 + 1 = calcTreeHeight n := by omega
      rw [hEq] at hmin
      have hspec := calcTreeHeight_spec n
      omega
  omega

theorem le_two_pow_calcTreeHeight (n : Nat) : n ≤ 2 ^ calcTreeHeight n :=
  (calcTreeWidth_le_one_iff n (calcTreeHeight n)).mp (calcTreeHeight_spec n)

theorem ceilDiv8_unpackBits_packBits (bits : List Bool) :
    ceilDiv8 (unpackBits (packBits bits)).length = ceilDiv8 bits.length := by
  rw [unpackBits_length, packBits_length]
  unfold ceilDiv8
  omega

/-! ### Section 2: `calcHash` Equivalence with `BlockCheck.computeMerkleRoot` and Mutation Bridge -/

/-- No adjacent sibling hashes collide at any tree level of `vTxid`. -/
def NoDupSiblings {α : Type} [BEq α] (compress : α → α → α) (default : α)
    (vTxid : List α) : Prop :=
  ∀ h pos, pos * 2 + 1 < calcTreeWidth vTxid.length h →
    (calcHashGeneric compress default h (pos * 2 + 1) vTxid ==
     calcHashGeneric compress default h (pos * 2) vTxid) = false

private theorem merkleStep_getD {α : Type} [BEq α] (compress : α → α → α) (default : α) :
    ∀ (xs : List α) (pos : Nat), pos < (xs.length + 1) / 2 →
      (BlockCheck.merkleStep compress xs).1.getD pos default =
        compress (xs.getD (pos * 2) default)
          (if pos * 2 + 1 < xs.length then xs.getD (pos * 2 + 1) default else xs.getD (pos * 2) default)
  | [], pos, hpos => by simp at hpos
  | [x], pos, hpos => by
    have hp0 : pos = 0 := by simp at hpos; omega
    subst hp0
    simp [BlockCheck.merkleStep]
  | x :: y :: rest, 0, _ => by
    simp [BlockCheck.merkleStep]
  | x :: y :: rest, pos + 1, hpos => by
    have hpos' : pos < (rest.length + 1) / 2 := by
      simp only [List.length_cons] at hpos
      omega
    have ih := merkleStep_getD compress default rest pos hpos'
    have hidx1 : (pos + 1) * 2 = pos * 2 + 2 := by omega
    have hidx2 : (pos + 1) * 2 + 1 = pos * 2 + 1 + 2 := by omega
    have hlen : (x :: y :: rest).length = rest.length + 2 := by simp
    simp only [BlockCheck.merkleStep, List.getD_cons_succ] at ih ⊢
    rw [ih, hidx2, hidx1, hlen]
    simp only [List.getD_cons_succ, Nat.add_lt_add_iff_right]

private theorem merkleStep_mutated_eq_false_iff {α : Type} [BEq α] [LawfulBEq α]
    (compress : α → α → α) (default : α) :
    ∀ (xs : List α),
      (BlockCheck.merkleStep compress xs).2 = false ↔
        ∀ pos, pos * 2 + 1 < xs.length →
          (xs.getD (pos * 2 + 1) default == xs.getD (pos * 2) default) = false
  | [] => by simp [BlockCheck.merkleStep]
  | [x] => by
    simp only [BlockCheck.merkleStep, List.length_singleton, true_iff]
    intro pos hlt
    omega
  | x :: y :: rest => by
    simp only [BlockCheck.merkleStep, Bool.or_eq_false_iff]
    rw [merkleStep_mutated_eq_false_iff compress default rest]
    constructor
    · rintro ⟨hxy, hrest⟩ pos hlt
      cases pos with
      | zero =>
        simp only [Nat.zero_mul, Nat.zero_add, List.getD_cons_zero, List.getD_cons_succ]
        rw [beq_eq_false_iff_ne] at hxy ⊢
        exact fun h => hxy h.symm
      | succ p =>
        have hlt' : p * 2 + 1 < rest.length := by
          simp only [List.length_cons] at hlt
          omega
        have h2 : (p + 1) * 2 + 1 = p * 2 + 1 + 2 := by omega
        have h1 : (p + 1) * 2 = p * 2 + 2 := by omega
        rw [h2, h1]
        simpa only [List.getD_cons_succ] using hrest p hlt'
    · intro hall
      refine ⟨?_, ?_⟩
      · have h0 := hall 0 (by simp)
        simp only [Nat.zero_mul, Nat.zero_add, List.getD_cons_zero, List.getD_cons_succ] at h0
        rw [beq_eq_false_iff_ne] at h0 ⊢
        exact fun h => h0 h.symm
      · intro p hlt
        have hp := hall (p + 1) (by simp only [List.length_cons]; omega)
        have h2 : (p + 1) * 2 + 1 = p * 2 + 1 + 2 := by omega
        have h1 : (p + 1) * 2 = p * 2 + 2 := by omega
        rw [h2, h1] at hp
        simpa only [List.getD_cons_succ] using hp

/-- Stepping up one level in `calcHashGeneric` equals applying `BlockCheck.merkleStep` to the
    leaf list. -/
theorem calcHashGeneric_succ_eq_merkleStep {α : Type} [BEq α]
    (compress : α → α → α) (default : α) :
    ∀ (h : Nat) (vTxid : List α) (pos : Nat),
      pos < calcTreeWidth vTxid.length (h + 1) →
      calcHashGeneric compress default (h + 1) pos vTxid =
        calcHashGeneric compress default h pos (BlockCheck.merkleStep compress vTxid).1
  | 0, vTxid, pos, hpos => by
    rw [calcTreeWidth_succ, calcTreeWidth_zero_height] at hpos
    unfold calcHashGeneric
    simp only [calcTreeWidth_zero_height]
    rw [merkleStep_getD compress default vTxid pos hpos]
    rfl
  | h + 1, vTxid, pos, hpos => by
    have hleftPos : pos * 2 < calcTreeWidth vTxid.length (h + 1) :=
      left_child_lt_calcTreeWidth vTxid.length (h + 1) pos hpos
    have hstepLen : (BlockCheck.merkleStep compress vTxid).1.length = (vTxid.length + 1) / 2 :=
      BlockCheck.merkleStep_length compress vTxid
    have hwidth : calcTreeWidth (BlockCheck.merkleStep compress vTxid).1.length h =
        calcTreeWidth vTxid.length (h + 1) := by
      rw [hstepLen, calcTreeWidth_half]
    conv => lhs; rw [calcHashGeneric]
    conv => rhs; rw [calcHashGeneric]
    rw [calcHashGeneric_succ_eq_merkleStep compress default h vTxid (pos * 2) hleftPos, hwidth]
    split
    · next hrightPos =>
      rw [calcHashGeneric_succ_eq_merkleStep compress default h vTxid (pos * 2 + 1) hrightPos]
    · rfl

/-- Generic root equivalence: `MerkleBlock.calcHashGeneric` at the top of the tree computes the
    exact same root as `BlockCheck.computeMerkleRootGeneric`. -/
theorem calcHashGeneric_root_eq_blockCheck {α : Type} [BEq α]
    (compress : α → α → α) (default : α) (vTxid : List α) :
    calcHashGeneric compress default (calcTreeHeight vTxid.length) 0 vTxid =
      (BlockCheck.computeMerkleRootGeneric compress default vTxid).1 := by
  induction hn : vTxid.length using Nat.strongRecOn generalizing vTxid with
  | ind n ih =>
    match vTxid with
    | [] =>
      simp only [List.length_nil] at hn
      subst hn
      simp [calcTreeHeight_zero, calcHashGeneric, BlockCheck.computeMerkleRootGeneric]
    | [x] =>
      simp only [List.length_singleton] at hn
      subst hn
      simp [calcTreeHeight_one, calcHashGeneric, BlockCheck.computeMerkleRootGeneric]
    | x :: y :: rest =>
      subst hn
      have hge2 : (x :: y :: rest).length ≥ 2 := by simp
      have hh := calcTreeHeight_succ_half (x :: y :: rest).length hge2
      let step := BlockCheck.merkleStep compress (x :: y :: rest)
      have hstepLen : step.1.length = ((x :: y :: rest).length + 1) / 2 :=
        BlockCheck.merkleStep_length compress (x :: y :: rest)
      have hlt : step.1.length < (x :: y :: rest).length := by
        rw [hstepLen]
        simp only [List.length_cons]
        omega
      have h0lt : 0 < calcTreeWidth (x :: y :: rest).length (calcTreeHeight step.1.length + 1) :=
        calcTreeWidth_pos (x :: y :: rest).length _ (by simp)
      rw [hh, ← hstepLen,
          calcHashGeneric_succ_eq_merkleStep compress default (calcTreeHeight step.1.length)
            (x :: y :: rest) 0 h0lt,
          ih step.1.length hlt step.1 rfl]
      rw [BlockCheck.computeMerkleRootGeneric]

/-- Concrete Bitcoin Core root equivalence: `MerkleBlock.calcHash` at `(calcTreeHeight, 0)`
    equals `(BlockCheck.computeMerkleRoot txids).1`. -/
theorem calcHash_root_eq_blockCheck_merkleRoot (txids : List Hash256) :
    calcHash (calcTreeHeight txids.length) 0 txids =
      (BlockCheck.computeMerkleRoot txids).1 :=
  calcHashGeneric_root_eq_blockCheck merkleCompress zeroHash txids

/-- Exact CVE-2012-2459 mutation equivalence: `BlockCheck.computeMerkleRootGeneric` reports
    `mutated = false` if and only if no adjacent sibling hashes collide at any level of the tree. -/
theorem computeMerkleRoot_not_mutated_iff_noDupSiblings {α : Type} [BEq α] [LawfulBEq α]
    (compress : α → α → α) (default : α) (vTxid : List α) :
    (BlockCheck.computeMerkleRootGeneric compress default vTxid).2 = false ↔
      NoDupSiblings compress default vTxid := by
  induction hn : vTxid.length using Nat.strongRecOn generalizing vTxid with
  | ind n ih =>
    match vTxid with
    | [] =>
      simp only [BlockCheck.computeMerkleRootGeneric, true_iff]
      intro h pos hlt
      simp only [List.length_nil] at hlt
      rw [calcTreeWidth_zero_txs] at hlt
      omega
    | [x] =>
      simp only [BlockCheck.computeMerkleRootGeneric, true_iff]
      intro h pos hlt
      simp only [List.length_singleton] at hlt
      rw [calcTreeWidth_one_tx] at hlt
      omega
    | x :: y :: rest =>
      rw [BlockCheck.computeMerkleRootGeneric]
      simp only [Bool.or_eq_false_iff]
      let step := BlockCheck.merkleStep compress (x :: y :: rest)
      have hstepLen : step.1.length = ((x :: y :: rest).length + 1) / 2 :=
        BlockCheck.merkleStep_length compress (x :: y :: rest)
      have hlt : step.1.length < n := by
        rw [hstepLen, ← hn]
        simp only [List.length_cons]
        omega
      rw [merkleStep_mutated_eq_false_iff compress default (x :: y :: rest),
          ih step.1.length hlt step.1 rfl]
      constructor
      · rintro ⟨h0, hrec⟩ h pos hpos
        cases h with
        | zero =>
          rw [calcTreeWidth_zero_height] at hpos
          simpa only [calcHashGeneric] using h0 pos hpos
        | succ h' =>
          have hpos' : pos * 2 + 1 < calcTreeWidth step.1.length h' := by
            rw [hstepLen, calcTreeWidth_half]
            exact hpos
          have hposL : pos * 2 < calcTreeWidth (x :: y :: rest).length (h' + 1) := by omega
          rw [calcHashGeneric_succ_eq_merkleStep compress default h' (x :: y :: rest) (pos * 2 + 1) hpos,
              calcHashGeneric_succ_eq_merkleStep compress default h' (x :: y :: rest) (pos * 2) hposL]
          exact hrec h' pos hpos'
      · intro hnodup
        refine ⟨?_, ?_⟩
        · intro pos hpos
          have h0 := hnodup 0 pos (by rw [calcTreeWidth_zero_height]; exact hpos)
          simpa only [calcHashGeneric] using h0
        · intro h' pos hpos'
          have hpos : pos * 2 + 1 < calcTreeWidth (x :: y :: rest).length (h' + 1) := by
            rw [hstepLen, calcTreeWidth_half] at hpos'
            exact hpos'
          have hposL : pos * 2 < calcTreeWidth (x :: y :: rest).length (h' + 1) := by omega
          have hstep := hnodup (h' + 1) pos hpos
          rw [calcHashGeneric_succ_eq_merkleStep compress default h' (x :: y :: rest) (pos * 2 + 1) hpos,
              calcHashGeneric_succ_eq_merkleStep compress default h' (x :: y :: rest) (pos * 2) hposL] at hstep
          exact hstep

theorem blockCheck_not_mutated_iff_noDupSiblings (txids : List Hash256) :
    (BlockCheck.computeMerkleRoot txids).2 = false ↔
      NoDupSiblings merkleCompress zeroHash txids :=
  computeMerkleRoot_not_mutated_iff_noDupSiblings merkleCompress zeroHash txids

/-! ### Section 3: Expected Subtree Matches and Exact Build → Extract Simulation -/

/-- Exact list of matched leaf indices inside subtree `(height, pos)`. -/
def subtreeIndices (nTransactions height pos : Nat) (vMatch : List Bool) : List Nat :=
  let start := pos * 2 ^ height
  let stop := min ((pos + 1) * 2 ^ height) nTransactions
  (List.range (stop - start)).filterMap fun i =>
    if vMatch.getD (start + i) false then some (start + i) else none

/-- Exact list of matched `(txids, indices)` inside subtree `(height, pos)`. -/
def subtreeMatches {α : Type} (default : α) (nTransactions height pos : Nat)
    (vTxid : List α) (vMatch : List Bool) : List α × List Nat :=
  let idxs := subtreeIndices nTransactions height pos vMatch
  (idxs.map (fun idx => vTxid.getD idx default), idxs)

/-- Exact matched leaf indices across all `n` leaves. -/
def expectedMatchedIndices (n : Nat) (vMatch : List Bool) : List Nat :=
  (List.range n).filterMap fun i =>
    if vMatch.getD i false then some i else none

/-- Exact matched transaction hashes across `vTxid`. -/
def expectedMatchedTxids {α : Type} (default : α) (vTxid : List α) (vMatch : List Bool) : List α :=
  (expectedMatchedIndices vTxid.length vMatch).map fun i => vTxid.getD i default

/-- Boolean predicate indicating whether `traverseAndBuildGeneric` expands any internal node in
    subtree `(height, pos)` whose left and right children have identical hashes (CVE-2012-2459). -/
def hasExpandedDupSibling {α : Type} [BEq α] (compress : α → α → α) (default : α)
    (vTxid : List α) (vMatch : List Bool) : Nat → Nat → Bool
  | 0, _ => false
  | h + 1, pos =>
    if !hasMatchInSubtree vTxid.length (h + 1) pos vMatch then false
    else
      let leftDup := hasExpandedDupSibling compress default vTxid vMatch h (pos * 2)
      if pos * 2 + 1 < calcTreeWidth vTxid.length h then
        let rightDup := hasExpandedDupSibling compress default vTxid vMatch h (pos * 2 + 1)
        let eqSib :=
          calcHashGeneric compress default h (pos * 2 + 1) vTxid ==
          calcHashGeneric compress default h (pos * 2) vTxid
        leftDup || rightDup || eqSib
      else
        leftDup

private theorem hasExpandedDupSibling_eq_false_of_noDup {α : Type} [BEq α]
    (compress : α → α → α) (default : α) (vTxid : List α) (vMatch : List Bool)
    (hnodup : NoDupSiblings compress default vTxid) :
    ∀ height pos, hasExpandedDupSibling compress default vTxid vMatch height pos = false
  | 0, _ => rfl
  | h + 1, pos => by
    unfold hasExpandedDupSibling
    dsimp only []
    split
    · rfl
    · split
      · next hright =>
        rw [hasExpandedDupSibling_eq_false_of_noDup compress default vTxid vMatch hnodup h (pos * 2),
            hasExpandedDupSibling_eq_false_of_noDup compress default vTxid vMatch hnodup h (pos * 2 + 1),
            hnodup h pos hright]
        rfl
      · exact hasExpandedDupSibling_eq_false_of_noDup compress default vTxid vMatch hnodup h (pos * 2)

private theorem hasMatchInSubtree_eq_false_imp_subtreeIndices_nil
    (n height pos : Nat) (vMatch : List Bool)
    (hfalse : hasMatchInSubtree n height pos vMatch = false) :
    subtreeIndices n height pos vMatch = [] := by
  unfold hasMatchInSubtree at hfalse
  dsimp only [] at hfalse
  simp only [Nat.shiftLeft_eq] at hfalse
  rw [List.any_eq_false] at hfalse
  unfold subtreeIndices
  dsimp only []
  rw [List.filterMap_eq_nil_iff]
  intro i hi
  simp only [hfalse i hi, Bool.false_eq_true, ↓reduceIte]

private theorem hasMatchInSubtree_zero (n pos : Nat) (vMatch : List Bool) (hpos : pos < n) :
    hasMatchInSubtree n 0 pos vMatch = vMatch.getD pos false := by
  unfold hasMatchInSubtree
  dsimp only []
  simp only [Nat.shiftLeft_eq, Nat.pow_zero, Nat.mul_one]
  have hmin : min (pos + 1) n = pos + 1 := Nat.min_eq_left hpos
  rw [hmin]
  have hsub : pos + 1 - pos = 1 := by omega
  rw [hsub]
  simp [List.range_succ]

private theorem subtreeIndices_zero (n pos : Nat) (vMatch : List Bool) (hpos : pos < n) :
    subtreeIndices n 0 pos vMatch = if vMatch.getD pos false then [pos] else [] := by
  unfold subtreeIndices
  dsimp only []
  simp only [Nat.pow_zero, Nat.mul_one]
  have hmin : min (pos + 1) n = pos + 1 := Nat.min_eq_left hpos
  rw [hmin]
  have hsub : pos + 1 - pos = 1 := by omega
  rw [hsub]
  simp only [List.range_succ, List.range_zero, List.nil_append, List.filterMap_cons,
    List.filterMap_nil, Nat.add_zero]
  cases h : vMatch.getD pos false <;> rfl

private theorem subtreeIndices_split_both (n h pos : Nat) (vMatch : List Bool)
    (hright : pos * 2 + 1 < calcTreeWidth n h) :
    subtreeIndices n (h + 1) pos vMatch =
      subtreeIndices n h (pos * 2) vMatch ++ subtreeIndices n h (pos * 2 + 1) vMatch := by
  unfold subtreeIndices
  dsimp only []
  have hmid_lt : (pos * 2 + 1) * 2 ^ h < n := (lt_calcTreeWidth_iff n h (pos * 2 + 1)).mp hright
  have hpow : 2 ^ (h + 1) = 2 * 2 ^ h := by rw [Nat.pow_succ, Nat.mul_comm]
  have hstart : pos * 2 ^ (h + 1) = pos * 2 * 2 ^ h := by rw [hpow, ← Nat.mul_assoc]
  have hend : (pos + 1) * 2 ^ (h + 1) = (pos * 2 + 1 + 1) * 2 ^ h := by
    rw [hpow, ← Nat.mul_assoc]
    congr 1
    omega
  have hmin_mid : min ((pos * 2 + 1) * 2 ^ h) n = (pos * 2 + 1) * 2 ^ h :=
    Nat.min_eq_left (Nat.le_of_lt hmid_lt)
  have hmid_le_end : (pos * 2 + 1) * 2 ^ h ≤ min ((pos + 1) * 2 ^ (h + 1)) n := by
    rw [hend]
    apply Nat.le_min.mpr
    constructor
    · exact Nat.mul_le_mul_right _ (by omega)
    · exact Nat.le_of_lt hmid_lt
  have hstart_le_mid : pos * 2 * 2 ^ h ≤ (pos * 2 + 1) * 2 ^ h :=
    Nat.mul_le_mul_right _ (by omega)
  have hsplit : min ((pos + 1) * 2 ^ (h + 1)) n - pos * 2 ^ (h + 1) =
      ((pos * 2 + 1) * 2 ^ h - pos * 2 * 2 ^ h) +
      (min ((pos * 2 + 1 + 1) * 2 ^ h) n - (pos * 2 + 1) * 2 ^ h) := by
    rw [hstart, hend]
    omega
  rw [hmin_mid, hsplit, List.range_add, List.filterMap_append, List.filterMap_map]
  congr 1
  · simp only [hstart]
  · congr 1
    funext i
    have hidx : pos * 2 ^ (h + 1) + ((pos * 2 + 1) * 2 ^ h - pos * 2 * 2 ^ h + i) =
        (pos * 2 + 1) * 2 ^ h + i := by
      rw [hstart]
      omega
    simp only [Function.comp_apply, hidx]

private theorem subtreeIndices_split_left_only (n h pos : Nat) (vMatch : List Bool)
    (hnoright : ¬ pos * 2 + 1 < calcTreeWidth n h) :
    subtreeIndices n (h + 1) pos vMatch = subtreeIndices n h (pos * 2) vMatch := by
  unfold subtreeIndices
  dsimp only []
  have hge : n ≤ (pos * 2 + 1) * 2 ^ h := by
    have hnot : ¬ (pos * 2 + 1) * 2 ^ h < n :=
      fun hlt => hnoright ((lt_calcTreeWidth_iff n h (pos * 2 + 1)).mpr hlt)
    omega
  have hpow : 2 ^ (h + 1) = 2 * 2 ^ h := by rw [Nat.pow_succ, Nat.mul_comm]
  have hstart : pos * 2 ^ (h + 1) = pos * 2 * 2 ^ h := by rw [hpow, ← Nat.mul_assoc]
  have hge2 : n ≤ (pos + 1) * 2 ^ (h + 1) := by
    have hle : (pos * 2 + 1) * 2 ^ h ≤ (pos + 1) * 2 ^ (h + 1) := by
      rw [hpow, ← Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ (by omega)
    omega
  rw [hstart, Nat.min_eq_right hge2, Nat.min_eq_right hge]

theorem subtreeIndices_root (n : Nat) (vMatch : List Bool) :
    subtreeIndices n (calcTreeHeight n) 0 vMatch = expectedMatchedIndices n vMatch := by
  unfold subtreeIndices expectedMatchedIndices
  dsimp only []
  have hle : n ≤ 2 ^ calcTreeHeight n := le_two_pow_calcTreeHeight n
  simp only [Nat.zero_mul, Nat.zero_add, Nat.one_mul, Nat.sub_zero, Nat.min_eq_right hle]

/-- Exact simulation of `traverseAndExtractGeneric` on the output of `traverseAndBuildGeneric`
    for ANY hash combiner `compress`, tracking exact hash/bit consumption, subtree root, matched
    pairs, and exact CVE-2012-2459 `bad` propagation. -/
theorem traverseAndExtract_traverseAndBuild_exact {α : Type} [BEq α]
    (compress : α → α → α) (default : α)
    (vTxid : List α) (vMatch : List Bool) :
    ∀ (height pos : Nat) (preH postH : List α) (preB postB : List Bool) (st : ExtractState α),
      pos < calcTreeWidth vTxid.length height →
      st.nBitsUsed = preB.length →
      st.nHashUsed = preH.length →
      let built := traverseAndBuildGeneric compress default vTxid.length height pos vTxid vMatch
      let exp := subtreeMatches default vTxid.length height pos vTxid vMatch
      traverseAndExtractGeneric compress default vTxid.length
          (preH ++ built.1 ++ postH) (preB ++ built.2 ++ postB) height pos st =
        (calcHashGeneric compress default height pos vTxid,
          { nBitsUsed := preB.length + built.2.length
            nHashUsed := preH.length + built.1.length
            matched := st.matched ++ exp.1
            indices := st.indices ++ exp.2
            bad := st.bad || hasExpandedDupSibling compress default vTxid vMatch height pos })
  | 0, pos, preH, postH, preB, postB, st, hpos, hbits, hhash => by
    rw [calcTreeWidth_zero_height] at hpos
    dsimp only []
    unfold traverseAndBuildGeneric
    dsimp only []
    unfold traverseAndExtractGeneric
    dsimp only []
    have hbitLt : ¬ st.nBitsUsed ≥ (preB ++ [hasMatchInSubtree vTxid.length 0 pos vMatch] ++ postB).length := by
      simp [hbits]
    have hhashLt : ¬ st.nHashUsed ≥ (preH ++ [calcHashGeneric compress default 0 pos vTxid] ++ postH).length := by
      simp [hhash]
    simp only [hbitLt, ↓reduceIte, hhashLt]
    have hgetB : (preB ++ [hasMatchInSubtree vTxid.length 0 pos vMatch] ++ postB).getD st.nBitsUsed false =
        hasMatchInSubtree vTxid.length 0 pos vMatch := by
      rw [hbits]
      have hmid := getD_mid preB [hasMatchInSubtree vTxid.length 0 pos vMatch] postB 0 false (by simp)
      simpa only [Nat.add_zero, List.getD_cons_zero] using hmid
    have hgetH : (preH ++ [calcHashGeneric compress default 0 pos vTxid] ++ postH).getD st.nHashUsed default =
        calcHashGeneric compress default 0 pos vTxid := by
      rw [hhash]
      have hmid := getD_mid preH [calcHashGeneric compress default 0 pos vTxid] postH 0 default (by simp)
      simpa only [Nat.add_zero, List.getD_cons_zero] using hmid
    rw [hgetB, hgetH, hasMatchInSubtree_zero vTxid.length pos vMatch hpos]
    unfold subtreeMatches
    rw [subtreeIndices_zero vTxid.length pos vMatch hpos]
    cases hv : vMatch.getD pos false <;>
      simp [hasExpandedDupSibling, calcHashGeneric, hbits, hhash]
  | h + 1, pos, preH, postH, preB, postB, st, hpos, hbits, hhash => by
    dsimp only []
    unfold traverseAndBuildGeneric
    dsimp only []
    cases hm : hasMatchInSubtree vTxid.length (h + 1) pos vMatch with
    | false =>
      simp only [Bool.not_false, ↓reduceIte]
      unfold traverseAndExtractGeneric
      dsimp only []
      have hbitLt : ¬ st.nBitsUsed ≥ (preB ++ [false] ++ postB).length := by simp [hbits]
      have hhashLt : ¬ st.nHashUsed ≥ (preH ++ [calcHashGeneric compress default (h + 1) pos vTxid] ++ postH).length := by
        simp [hhash]
      have hgetB : (preB ++ [false] ++ postB).getD st.nBitsUsed false = false := by
        rw [hbits]
        have hmid := getD_mid preB [false] postB 0 false (by simp)
        simpa only [Nat.add_zero, List.getD_cons_zero] using hmid
      have hgetH : (preH ++ [calcHashGeneric compress default (h + 1) pos vTxid] ++ postH).getD st.nHashUsed default =
          calcHashGeneric compress default (h + 1) pos vTxid := by
        rw [hhash]
        have hmid := getD_mid preH [calcHashGeneric compress default (h + 1) pos vTxid] postH 0 default (by simp)
        simpa only [Nat.add_zero, List.getD_cons_zero] using hmid
      simp only [hbitLt, ↓reduceIte, hgetB, Bool.not_false, hhashLt, hgetH]
      have hnil := hasMatchInSubtree_eq_false_imp_subtreeIndices_nil vTxid.length (h + 1) pos vMatch hm
      unfold subtreeMatches hasExpandedDupSibling
      simp [hnil, hm, hbits, hhash]
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      have hleftPos : pos * 2 < calcTreeWidth vTxid.length h :=
        left_child_lt_calcTreeWidth vTxid.length h pos hpos
      let leftBuilt := traverseAndBuildGeneric compress default vTxid.length h (pos * 2) vTxid vMatch
      by_cases hright : pos * 2 + 1 < calcTreeWidth vTxid.length h
      · simp only [hright, ↓reduceIte]
        let rightBuilt := traverseAndBuildGeneric compress default vTxid.length h (pos * 2 + 1) vTxid vMatch
        have hbitsRe : preB ++ (true :: (leftBuilt.2 ++ rightBuilt.2)) ++ postB =
            (preB ++ [true]) ++ leftBuilt.2 ++ (rightBuilt.2 ++ postB) := by
          simp [List.append_assoc]
        have hhashRe : preH ++ (leftBuilt.1 ++ rightBuilt.1) ++ postH =
            preH ++ leftBuilt.1 ++ (rightBuilt.1 ++ postH) := by
          simp [List.append_assoc]
        have hbitLt : ¬ st.nBitsUsed ≥ (preB ++ (true :: (leftBuilt.2 ++ rightBuilt.2)) ++ postB).length := by
          simp [hbits]
        have hgetB : (preB ++ (true :: (leftBuilt.2 ++ rightBuilt.2)) ++ postB).getD st.nBitsUsed false = true := by
          rw [hbitsRe, hbits]
          have hmid := getD_mid preB [true] (leftBuilt.2 ++ (rightBuilt.2 ++ postB)) 0 false (by simp)
          simp only [List.append_assoc, Nat.add_zero, List.getD_cons_zero] at hmid ⊢
          exact hmid
        unfold traverseAndExtractGeneric
        dsimp only []
        dsimp only [leftBuilt, rightBuilt] at hbitLt hgetB hhashRe hbitsRe
        simp only [hbitLt, ↓reduceIte, hgetB, Bool.not_true, Bool.false_eq_true]
        rw [hhashRe, hbitsRe]
        have ihL := traverseAndExtract_traverseAndBuild_exact compress default vTxid vMatch h (pos * 2)
          preH (rightBuilt.1 ++ postH) (preB ++ [true]) (rightBuilt.2 ++ postB)
          { st with nBitsUsed := st.nBitsUsed + 1 } hleftPos (by simp [hbits]) hhash
        dsimp only [] at ihL
        rw [ihL]
        simp only [hright, ↓reduceIte]
        have hbitsRe2 : (preB ++ [true]) ++ leftBuilt.2 ++ (rightBuilt.2 ++ postB) =
            (preB ++ [true] ++ leftBuilt.2) ++ rightBuilt.2 ++ postB := by
          simp [List.append_assoc]
        have hhashRe2 : preH ++ leftBuilt.1 ++ (rightBuilt.1 ++ postH) =
            (preH ++ leftBuilt.1) ++ rightBuilt.1 ++ postH := by
          simp [List.append_assoc]
        rw [hhashRe2, hbitsRe2]
        have ihR := traverseAndExtract_traverseAndBuild_exact compress default vTxid vMatch h (pos * 2 + 1)
          (preH ++ leftBuilt.1) postH (preB ++ [true] ++ leftBuilt.2) postB
          { nBitsUsed := (preB ++ [true]).length + leftBuilt.2.length
            nHashUsed := preH.length + leftBuilt.1.length
            matched := st.matched ++ (subtreeMatches default vTxid.length h (pos * 2) vTxid vMatch).1
            indices := st.indices ++ (subtreeMatches default vTxid.length h (pos * 2) vTxid vMatch).2
            bad := st.bad || hasExpandedDupSibling compress default vTxid vMatch h (pos * 2) }
          hright (by simp; omega) (by simp)
        dsimp only [] at ihR
        rw [ihR]
        have hsplitIdx := subtreeIndices_split_both vTxid.length h pos vMatch hright
        have hbad : (if (calcHashGeneric compress default h (pos * 2 + 1) vTxid ==
              calcHashGeneric compress default h (pos * 2) vTxid) = true then
            true else
            (st.bad || hasExpandedDupSibling compress default vTxid vMatch h (pos * 2)) ||
              hasExpandedDupSibling compress default vTxid vMatch h (pos * 2 + 1)) =
            (st.bad || hasExpandedDupSibling compress default vTxid vMatch (h + 1) pos) := by
          conv => rhs; rw [hasExpandedDupSibling]
          simp only [hm, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hright]
          cases st.bad <;>
            cases hasExpandedDupSibling compress default vTxid vMatch h (pos * 2) <;>
            cases hasExpandedDupSibling compress default vTxid vMatch h (pos * 2 + 1) <;>
            cases (calcHashGeneric compress default h (pos * 2 + 1) vTxid ==
              calcHashGeneric compress default h (pos * 2) vTxid) <;>
            rfl
        apply Prod.ext
        · simp [calcHashGeneric, hright]
        · cases heq : (calcHashGeneric compress default h (pos * 2 + 1) vTxid ==
              calcHashGeneric compress default h (pos * 2) vTxid)
          · simp only [Bool.false_eq_true, ↓reduceIte]
            simp only [heq, Bool.false_eq_true, ↓reduceIte] at hbad
            simp only [subtreeMatches, hsplitIdx, List.map_append, List.append_assoc,
              List.length_append, List.length_cons, List.length_nil]
            dsimp only [leftBuilt]
            congr 1 <;> first | omega | exact hbad
          · simp only [↓reduceIte]
            simp only [heq, ↓reduceIte] at hbad
            simp only [subtreeMatches, hsplitIdx, List.map_append, List.append_assoc,
              List.length_append, List.length_cons, List.length_nil]
            dsimp only [leftBuilt]
            congr 1 <;> first | omega | exact hbad
      · simp only [hright, ↓reduceIte]
        have hbitsRe : preB ++ (true :: leftBuilt.2) ++ postB =
            (preB ++ [true]) ++ leftBuilt.2 ++ postB := by
          simp [List.append_assoc]
        have hbitLt : ¬ st.nBitsUsed ≥ (preB ++ (true :: leftBuilt.2) ++ postB).length := by
          simp [hbits]
        have hgetB : (preB ++ (true :: leftBuilt.2) ++ postB).getD st.nBitsUsed false = true := by
          rw [hbitsRe, hbits]
          have hmid := getD_mid preB [true] (leftBuilt.2 ++ postB) 0 false (by simp)
          simp only [List.append_assoc, Nat.add_zero, List.getD_cons_zero] at hmid ⊢
          exact hmid
        unfold traverseAndExtractGeneric
        dsimp only []
        dsimp only [leftBuilt] at hbitLt hgetB hbitsRe
        simp only [hbitLt, ↓reduceIte, hgetB, Bool.not_true, Bool.false_eq_true]
        rw [hbitsRe]
        have ihL := traverseAndExtract_traverseAndBuild_exact compress default vTxid vMatch h (pos * 2)
          preH postH (preB ++ [true]) postB
          { st with nBitsUsed := st.nBitsUsed + 1 } hleftPos (by simp [hbits]) hhash
        dsimp only [] at ihL
        rw [ihL]
        simp only [hright, ↓reduceIte]
        have hsplitIdx := subtreeIndices_split_left_only vTxid.length h pos vMatch hright
        apply Prod.ext
        · simp [calcHashGeneric, hright]
        · conv => rhs; rw [hasExpandedDupSibling]
          simp only [hm, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hright,
            subtreeMatches, hsplitIdx, List.length_append, List.length_cons, List.length_nil]
          congr 1
          omega

/-- **Headline Theorem 1a (`traverseAndExtract_traverseAndBuild`)**:
    For ANY pair-compression function `compress`, running `traverseAndExtractGeneric` on the
    `(vHash, vBits)` emitted by `traverseAndBuildGeneric` (assuming no CVE-2012-2459 sibling
    collision in `vTxid`) consumes exact `vHash.length` hashes and `vBits.length` bits, keeps
    `bad = false`, returns `calcHashGeneric compress default height pos vTxid`, and recovers the
    exact matched `(txid, idx)` pairs in the subtree. -/
theorem traverseAndExtract_traverseAndBuild {α : Type} [BEq α]
    (compress : α → α → α) (default : α)
    (vTxid : List α) (vMatch : List Bool)
    (hnodup : NoDupSiblings compress default vTxid)
    (height pos : Nat) (preH postH : List α) (preB postB : List Bool) (st : ExtractState α)
    (hpos : pos < calcTreeWidth vTxid.length height)
    (hbits : st.nBitsUsed = preB.length)
    (hhash : st.nHashUsed = preH.length)
    (hbad : st.bad = false) :
    let built := traverseAndBuildGeneric compress default vTxid.length height pos vTxid vMatch
    let exp := subtreeMatches default vTxid.length height pos vTxid vMatch
    traverseAndExtractGeneric compress default vTxid.length
        (preH ++ built.1 ++ postH) (preB ++ built.2 ++ postB) height pos st =
      (calcHashGeneric compress default height pos vTxid,
        { nBitsUsed := preB.length + built.2.length
          nHashUsed := preH.length + built.1.length
          matched := st.matched ++ exp.1
          indices := st.indices ++ exp.2
          bad := false }) := by
  have h := traverseAndExtract_traverseAndBuild_exact compress default vTxid vMatch
    height pos preH postH preB postB st hpos hbits hhash
  rw [hbad, hasExpandedDupSibling_eq_false_of_noDup compress default vTxid vMatch hnodup height pos] at h
  simpa using h

/-! ### Section 4: Size Bounds and Well-Formedness of `buildPartialMerkleTree` -/

theorem traverseAndBuild_vHash_length_le {α : Type} (compress : α → α → α) (default : α)
    (n : Nat) (vTxid : List α) (vMatch : List Bool) :
    ∀ height pos, pos < calcTreeWidth n height →
      (traverseAndBuildGeneric compress default n height pos vTxid vMatch).1.length ≤
        min ((pos + 1) * 2 ^ height) n - pos * 2 ^ height
  | 0, pos, hpos => by
    rw [calcTreeWidth_zero_height] at hpos
    simp [traverseAndBuildGeneric]
    omega
  | h + 1, pos, hpos => by
    unfold traverseAndBuildGeneric
    dsimp only []
    have hstartLt : pos * 2 ^ (h + 1) < n := (lt_calcTreeWidth_iff n (h + 1) pos).mp hpos
    have hpow : 2 ^ (h + 1) = 2 * 2 ^ h := by rw [Nat.pow_succ, Nat.mul_comm]
    split
    · simp only [List.length_singleton]
      have hposPow : 2 ^ (h + 1) ≥ 1 := Nat.one_le_two_pow
      have hlt : pos * 2 ^ (h + 1) < (pos + 1) * 2 ^ (h + 1) := by
        rw [Nat.add_mul, Nat.one_mul]; omega
      omega
    · have hleftPos : pos * 2 < calcTreeWidth n h := left_child_lt_calcTreeWidth n h pos hpos
      have ihL := traverseAndBuild_vHash_length_le compress default n vTxid vMatch h (pos * 2) hleftPos
      split
      · next hright =>
        have ihR := traverseAndBuild_vHash_length_le compress default n vTxid vMatch h (pos * 2 + 1) hright
        have hmidLt : (pos * 2 + 1) * 2 ^ h < n := (lt_calcTreeWidth_iff n h (pos * 2 + 1)).mp hright
        simp only [List.length_append]
        have h1 : pos * 2 * 2 ^ h = pos * 2 ^ (h + 1) := by rw [hpow, ← Nat.mul_assoc]
        have h2 : (pos * 2 + 1 + 1) * 2 ^ h = (pos + 1) * 2 ^ (h + 1) := by
          rw [hpow, ← Nat.mul_assoc]; congr 1; omega
        have hle1 : pos * 2 * 2 ^ h ≤ (pos * 2 + 1) * 2 ^ h :=
          Nat.mul_le_mul_right _ (by omega)
        have hle2 : (pos * 2 + 1) * 2 ^ h ≤ (pos + 1) * 2 ^ (h + 1) := by
          rw [← h2]; exact Nat.mul_le_mul_right _ (by omega)
        omega
      · next hnoright =>
        have hge : n ≤ (pos * 2 + 1) * 2 ^ h := by
          have hnot : ¬ (pos * 2 + 1) * 2 ^ h < n :=
            fun hlt => hnoright ((lt_calcTreeWidth_iff n h (pos * 2 + 1)).mpr hlt)
          omega
        have h1 : pos * 2 * 2 ^ h = pos * 2 ^ (h + 1) := by rw [hpow, ← Nat.mul_assoc]
        have hle2 : (pos * 2 + 1) * 2 ^ h ≤ (pos + 1) * 2 ^ (h + 1) := by
          rw [hpow, ← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ (by omega)
        dsimp only []
        omega

theorem traverseAndBuild_vHash_le_vBits {α : Type} (compress : α → α → α) (default : α)
    (n : Nat) (vTxid : List α) (vMatch : List Bool) :
    ∀ height pos,
      (traverseAndBuildGeneric compress default n height pos vTxid vMatch).1.length ≤
        (traverseAndBuildGeneric compress default n height pos vTxid vMatch).2.length
  | 0, _ => by simp [traverseAndBuildGeneric]
  | h + 1, pos => by
    unfold traverseAndBuildGeneric
    dsimp only []
    split
    · simp
    · have ihL := traverseAndBuild_vHash_le_vBits compress default n vTxid vMatch h (pos * 2)
      split
      · have ihR := traverseAndBuild_vHash_le_vBits compress default n vTxid vMatch h (pos * 2 + 1)
        simp only [List.length_append, List.length_cons]
        omega
      · simp only [List.length_cons]
        omega

theorem traverseAndBuild_vBits_le_pow {α : Type} (compress : α → α → α) (default : α)
    (n : Nat) (vTxid : List α) (vMatch : List Bool) :
    ∀ height pos,
      (traverseAndBuildGeneric compress default n height pos vTxid vMatch).2.length ≤
        2 ^ (height + 1) - 1
  | 0, _ => by simp [traverseAndBuildGeneric]
  | h + 1, pos => by
    unfold traverseAndBuildGeneric
    dsimp only []
    have hpow : 2 ^ (h + 1) ≥ 1 := Nat.one_le_two_pow
    have hpow2 : 2 ^ (h + 2) = 2 * 2 ^ (h + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
    split
    · simp only [List.length_singleton]; omega
    · have ihL := traverseAndBuild_vBits_le_pow compress default n vTxid vMatch h (pos * 2)
      split
      · have ihR := traverseAndBuild_vBits_le_pow compress default n vTxid vMatch h (pos * 2 + 1)
        simp only [List.length_cons, List.length_append]
        omega
      · simp only [List.length_cons]
        omega

theorem calcHash_length_32 (txids : List Hash256) (h32 : ∀ h ∈ txids, h.length = 32) :
    ∀ height pos, (calcHash height pos txids).length = 32
  | 0, pos => by
    unfold calcHash calcHashGeneric
    by_cases hlt : pos < txids.length
    · rw [getD_eq_getElem txids pos zeroHash hlt]
      exact h32 _ (List.getElem_mem hlt)
    · rw [getD_eq_default txids pos zeroHash (Nat.le_of_not_lt hlt)]
      exact zeroHash_length
  | h + 1, pos => by
    unfold calcHash calcHashGeneric merkleCompress
    exact Sha256.hash256_length _

private theorem traverseAndBuild_hashes_length_32 (txids : List Hash256) (vMatch : List Bool)
    (h32 : ∀ h ∈ txids, h.length = 32) (n : Nat) :
    ∀ height pos h,
      h ∈ (traverseAndBuildGeneric merkleCompress zeroHash n height pos txids vMatch).1 →
      h.length = 32
  | 0, pos, h, hmem => by
    unfold traverseAndBuildGeneric at hmem
    dsimp only [] at hmem
    simp only [List.mem_singleton] at hmem
    subst hmem
    exact calcHash_length_32 txids h32 0 pos
  | ht + 1, pos, h, hmem => by
    unfold traverseAndBuildGeneric at hmem
    dsimp only [] at hmem
    split at hmem
    · simp only [List.mem_singleton] at hmem
      subst hmem
      exact calcHash_length_32 txids h32 (ht + 1) pos
    · split at hmem
      · simp only [List.mem_append] at hmem
        cases hmem with
        | inl hL => exact traverseAndBuild_hashes_length_32 txids vMatch h32 n ht (pos * 2) h hL
        | inr hR => exact traverseAndBuild_hashes_length_32 txids vMatch h32 n ht (pos * 2 + 1) h hR
      · exact traverseAndBuild_hashes_length_32 txids vMatch h32 n ht (pos * 2) h hmem

/-- Every `PartialMerkleTree` constructed by `buildPartialMerkleTree` from `1 ≤ |txids| ≤ MAX_PMT_TXS`
    32-byte hashes is serialization-well-formed (`WellFormed`). -/
theorem buildPartialMerkleTree_wellFormed (txids : List Hash256) (vMatch : List Bool)
    (hne : 1 ≤ txids.length) (hmax : txids.length ≤ MAX_PMT_TXS)
    (h32 : ∀ h ∈ txids, h.length = 32) :
    (buildPartialMerkleTree txids vMatch).WellFormed := by
  have hneEmpty : txids.isEmpty = false := by
    cases txids with
    | nil => simp at hne
    | cons _ _ => rfl
  unfold PartialMerkleTree.WellFormed buildPartialMerkleTree buildPartialMerkleTreeGeneric
  simp only [hneEmpty, Bool.false_eq_true, ↓reduceIte]
  refine ⟨?_, ?_, ?_⟩
  · have hpos : 0 < calcTreeWidth txids.length (calcTreeHeight txids.length) :=
      calcTreeWidth_pos txids.length _ (by omega)
    have hle := traverseAndBuild_vHash_length_le merkleCompress zeroHash txids.length txids vMatch
      (calcTreeHeight txids.length) 0 hpos
    have hpow := le_two_pow_calcTreeHeight txids.length
    simp only [Nat.zero_add, Nat.one_mul, Nat.zero_mul, Nat.sub_zero, Nat.min_eq_right hpow] at hle
    unfold MAX_PMT_TXS MAX_BLOCK_WEIGHT MIN_TRANSACTION_WEIGHT WITNESS_SCALE_FACTOR at hmax
    unfold MAX_SIZE ConsensusSer.MAX_SIZE
    omega
  · intro h hmem
    exact traverseAndBuild_hashes_length_32 txids vMatch h32 txids.length
      (calcTreeHeight txids.length) 0 h hmem
  · have hbits := traverseAndBuild_vBits_le_pow merkleCompress zeroHash txids.length txids vMatch
      (calcTreeHeight txids.length) 0
    have hht := calcTreeHeight_le_15 txids.length hmax
    have hpowLe : 2 ^ (calcTreeHeight txids.length + 1) ≤ 2 ^ 16 :=
      Nat.pow_le_pow_right (by omega) (by omega)
    unfold ceilDiv8 MAX_SIZE ConsensusSer.MAX_SIZE
    omega

/-! ### Section 5: Properties of `expectedMatchedIndices` and `extractMatches_buildPartialMerkleTree` -/

private theorem pairwise_lt_filterMap_id {f : Nat → Option Nat}
    (hf : ∀ x y, f x = some y → y = x) :
    ∀ {xs : List Nat}, xs.Pairwise (· < ·) → (xs.filterMap f).Pairwise (· < ·)
  | [], _ => List.Pairwise.nil
  | x :: xs, hp => by
    have ⟨hx, hxs⟩ := List.pairwise_cons.mp hp
    simp only [List.filterMap_cons]
    cases hfx : f x with
    | none => exact pairwise_lt_filterMap_id hf hxs
    | some y =>
      rw [List.pairwise_cons]
      refine ⟨?_, pairwise_lt_filterMap_id hf hxs⟩
      intro z hz
      rw [List.mem_filterMap] at hz
      rcases hz with ⟨w, hw, hfw⟩
      rw [hf x y hfx, hf w z hfw]
      exact hx w hw

theorem expectedMatchedIndices_pairwise (n : Nat) (vMatch : List Bool) :
    (expectedMatchedIndices n vMatch).Pairwise (· < ·) := by
  unfold expectedMatchedIndices
  apply pairwise_lt_filterMap_id
  · intro x y h
    split at h
    · exact (Option.some.inj h).symm
    · cases h
  · exact List.pairwise_lt_range

theorem expectedMatchedIndices_mem_iff (n : Nat) (vMatch : List Bool) (i : Nat) :
    i ∈ expectedMatchedIndices n vMatch ↔ i < n ∧ vMatch.getD i false = true := by
  unfold expectedMatchedIndices
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨x, hx, hfx⟩
    rw [List.mem_range] at hx
    split at hfx
    · next hm =>
      have hEq : x = i := Option.some.inj hfx
      subst hEq
      exact ⟨hx, hm⟩
    · cases hfx
  · rintro ⟨hi, hm⟩
    refine ⟨i, List.mem_range.mpr hi, ?_⟩
    simp only [hm, ↓reduceIte]

/-- Generic `build → extract` completeness theorem for ANY pair-compression function `compress`. -/
theorem extractMatchesGeneric_buildPartialMerkleTreeGeneric {α : Type} [BEq α]
    (compress : α → α → α) (default : α)
    (vTxid : List α) (vMatch : List Bool)
    (hne : 1 ≤ vTxid.length) (hmax : vTxid.length ≤ MAX_PMT_TXS)
    (hnodup : NoDupSiblings compress default vTxid) :
    let built := buildPartialMerkleTreeGeneric compress default vTxid vMatch
    extractMatchesGeneric compress default built.1.toNat built.2.1 built.2.2 =
      some (calcHashGeneric compress default (calcTreeHeight vTxid.length) 0 vTxid,
            expectedMatchedTxids default vTxid vMatch,
            expectedMatchedIndices vTxid.length vMatch) := by
  have hneEmpty : vTxid.isEmpty = false := by
    cases vTxid with
    | nil => simp at hne
    | cons _ _ => rfl
  have hu32 : (UInt32.ofNat vTxid.length).toNat = vTxid.length := by
    rw [UInt32.toNat_ofNat']
    unfold MAX_PMT_TXS MAX_BLOCK_WEIGHT MIN_TRANSACTION_WEIGHT WITNESS_SCALE_FACTOR at hmax
    exact Nat.mod_eq_of_lt (by omega)
  dsimp only []
  unfold buildPartialMerkleTreeGeneric
  simp only [hneEmpty, Bool.false_eq_true, ↓reduceIte, hu32]
  let rootBuilt := traverseAndBuildGeneric compress default vTxid.length (calcTreeHeight vTxid.length) 0 vTxid vMatch
  have h0lt : 0 < calcTreeWidth vTxid.length (calcTreeHeight vTxid.length) :=
    calcTreeWidth_pos vTxid.length _ (by omega)
  have hhashLeN : rootBuilt.1.length ≤ vTxid.length := by
    have hle := traverseAndBuild_vHash_length_le compress default vTxid.length vTxid vMatch
      (calcTreeHeight vTxid.length) 0 h0lt
    have hpow := le_two_pow_calcTreeHeight vTxid.length
    simp only [Nat.zero_add, Nat.one_mul, Nat.zero_mul, Nat.sub_zero, Nat.min_eq_right hpow] at hle
    exact hle
  have hhashLeBits : rootBuilt.1.length ≤ rootBuilt.2.length :=
    traverseAndBuild_vHash_le_vBits compress default vTxid.length vTxid vMatch
      (calcTreeHeight vTxid.length) 0
  unfold extractMatchesGeneric
  have hc1 : (vTxid.length == 0) = false := by
    rw [beq_eq_false_iff_ne]; omega
  have hc2 : ¬ vTxid.length > MAX_PMT_TXS := by omega
  have hc3 : ¬ rootBuilt.1.length > vTxid.length := by omega
  have hc4 : ¬ rootBuilt.2.length < rootBuilt.1.length := by omega
  dsimp only [rootBuilt] at hc3 hc4
  simp only [hc1, Bool.false_eq_true, ↓reduceIte, hc2, hc3, hc4]
  have hsim := traverseAndExtract_traverseAndBuild compress default vTxid vMatch hnodup
    (calcTreeHeight vTxid.length) 0 [] [] [] [] ⟨0, 0, [], [], false⟩ h0lt rfl rfl rfl
  simp only [List.nil_append, List.append_nil, List.length_nil, Nat.zero_add] at hsim
  rw [hsim]
  simp only [Bool.false_eq_true, ↓reduceIte, bne_self_eq_false]
  unfold subtreeMatches expectedMatchedTxids
  dsimp only []
  rw [subtreeIndices_root]

/-- Exact equality form of `extractMatches (buildPartialMerkleTree txids vMatch)`. -/
theorem extractMatches_buildPartialMerkleTree_eq (txids : List Hash256) (vMatch : List Bool)
    (hne : 1 ≤ txids.length) (hmax : txids.length ≤ MAX_PMT_TXS)
    (hnodup : NoDupSiblings merkleCompress zeroHash txids) :
    extractMatches (buildPartialMerkleTree txids vMatch) =
      some (calcHash (calcTreeHeight txids.length) 0 txids,
            expectedMatchedTxids zeroHash txids vMatch,
            expectedMatchedIndices txids.length vMatch) :=
  extractMatchesGeneric_buildPartialMerkleTreeGeneric merkleCompress zeroHash txids vMatch hne hmax hnodup

/-- **Headline Theorem 1b (`extractMatches_buildPartialMerkleTree`)**:
    For any non-empty list of transactions (`1 ≤ txids.length ≤ MAX_PMT_TXS`) with matching-length
    `vMatch` and no CVE-2012-2459 duplicate-sibling collision, `extractMatches (buildPartialMerkleTree txids vMatch)`
    returns `some (root, matchedTxids, matchedIndices)` where:
    - `root = calcHash (calcTreeHeight txids.length) 0 txids = (BlockCheck.computeMerkleRoot txids).1`,
    - `matchedIndices` are strictly increasing indices `< txids.length`,
    - `i ∈ matchedIndices ↔ vMatch[i] = true` for all `i < txids.length`, and
    - `matchedTxids` are the exact `txids[i]` for each `i ∈ matchedIndices`. -/
theorem extractMatches_buildPartialMerkleTree (txids : List Hash256) (vMatch : List Bool)
    (hne : 1 ≤ txids.length) (hmax : txids.length ≤ MAX_PMT_TXS)
    (hmlen : vMatch.length = txids.length)
    (hnodup : NoDupSiblings merkleCompress zeroHash txids) :
    ∃ root matchedTxids matchedIndices,
      extractMatches (buildPartialMerkleTree txids vMatch) =
        some (root, matchedTxids, matchedIndices) ∧
      root = calcHash (calcTreeHeight txids.length) 0 txids ∧
      root = (BlockCheck.computeMerkleRoot txids).1 ∧
      matchedIndices.Pairwise (· < ·) ∧
      (∀ i ∈ matchedIndices, i < txids.length) ∧
      (∀ i (hi : i < txids.length), i ∈ matchedIndices ↔ vMatch[i]'(by omega) = true) ∧
      ∃ hlen : matchedTxids.length = matchedIndices.length,
        ∀ k (hk : k < matchedIndices.length),
          ∃ hi : matchedIndices[k] < txids.length,
            matchedTxids[k]'(by omega) = txids[matchedIndices[k]]'hi := by
  refine ⟨calcHash (calcTreeHeight txids.length) 0 txids,
    expectedMatchedTxids zeroHash txids vMatch,
    expectedMatchedIndices txids.length vMatch,
    extractMatches_buildPartialMerkleTree_eq txids vMatch hne hmax hnodup,
    rfl,
    calcHash_root_eq_blockCheck_merkleRoot txids,
    expectedMatchedIndices_pairwise txids.length vMatch,
    ?_, ?_, ?_⟩
  · intro i hi
    exact ((expectedMatchedIndices_mem_iff txids.length vMatch i).mp hi).1
  · intro i hi
    rw [expectedMatchedIndices_mem_iff]
    have hget : vMatch.getD i false = vMatch[i]'(by omega) :=
      getD_eq_getElem vMatch i false (by omega)
    rw [hget]
    exact ⟨fun h => h.2, fun h => ⟨hi, h⟩⟩
  · refine ⟨by simp [expectedMatchedTxids], ?_⟩
    intro k hk
    have hlt : (expectedMatchedIndices txids.length vMatch)[k] < txids.length :=
      ((expectedMatchedIndices_mem_iff txids.length vMatch _).mp (List.getElem_mem hk)).1
    refine ⟨hlt, ?_⟩
    simp only [expectedMatchedTxids, List.getElem_map]
    exact getD_eq_getElem txids _ zeroHash hlt

/-! ### Section 6: Badness Monotonicity, Suffix-Extension Invariance, and Extraction Soundness -/

/-- Once `st.bad = true`, `traverseAndExtractGeneric` never clears the `bad` flag. -/
theorem traverseAndExtract_bad_monotone {α : Type} [BEq α]
    (compress : α → α → α) (default : α)
    (nTransactions : Nat) (vHash : List α) (vBits : List Bool) :
    ∀ height pos (st : ExtractState α),
      st.bad = true →
      (traverseAndExtractGeneric compress default nTransactions vHash vBits height pos st).2.bad = true
  | 0, pos, st, hbad => by
    unfold traverseAndExtractGeneric
    dsimp only []
    split
    · rfl
    · split
      · rfl
      · split <;> exact hbad
  | h + 1, pos, st, hbad => by
    unfold traverseAndExtractGeneric
    dsimp only []
    split
    · rfl
    · split
      · split
        · rfl
        · exact hbad
      · have ihL := traverseAndExtract_bad_monotone compress default nTransactions vHash vBits
          h (pos * 2) { st with nBitsUsed := st.nBitsUsed + 1 } hbad
        split
        · have ihR := traverseAndExtract_bad_monotone compress default nTransactions vHash vBits
            h (pos * 2 + 1)
            (traverseAndExtractGeneric compress default nTransactions vHash vBits h (pos * 2)
              { st with nBitsUsed := st.nBitsUsed + 1 }).2 ihL
          split
          · rfl
          · exact ihR
        · exact ihL

/-- If `traverseAndExtractGeneric` finishes with `bad = false`, appending arbitrary trailing
    hashes and trailing bits leaves its execution and output completely unchanged. -/
theorem traverseAndExtract_append_extra {α : Type} [BEq α]
    (compress : α → α → α) (default : α)
    (nTransactions : Nat) (vHash extraH : List α) (vBits extraB : List Bool) :
    ∀ height pos (st : ExtractState α),
      (traverseAndExtractGeneric compress default nTransactions vHash vBits height pos st).2.bad = false →
      traverseAndExtractGeneric compress default nTransactions
          (vHash ++ extraH) (vBits ++ extraB) height pos st =
        traverseAndExtractGeneric compress default nTransactions vHash vBits height pos st
  | 0, pos, st, hok => by
    unfold traverseAndExtractGeneric at hok ⊢
    dsimp only [] at hok ⊢
    by_cases hbit : st.nBitsUsed ≥ vBits.length
    · simp [hbit] at hok
    · have hbitLt : st.nBitsUsed < vBits.length := Nat.lt_of_not_ge hbit
      have hbitExt : ¬ st.nBitsUsed ≥ (vBits ++ extraB).length := by
        simp only [List.length_append]; omega
      have hgetB : (vBits ++ extraB).getD st.nBitsUsed false = vBits.getD st.nBitsUsed false :=
        getD_append_left vBits extraB st.nBitsUsed false hbitLt
      simp only [hbit, ↓reduceIte] at hok ⊢
      simp only [hbitExt, ↓reduceIte, hgetB]
      by_cases hhash : st.nHashUsed ≥ vHash.length
      · simp [hhash] at hok
      · have hhashLt : st.nHashUsed < vHash.length := Nat.lt_of_not_ge hhash
        have hhashExt : ¬ st.nHashUsed ≥ (vHash ++ extraH).length := by
          simp only [List.length_append]; omega
        have hgetH : (vHash ++ extraH).getD st.nHashUsed default = vHash.getD st.nHashUsed default :=
          getD_append_left vHash extraH st.nHashUsed default hhashLt
        simp only [hhash, ↓reduceIte, hhashExt, hgetH]
  | h + 1, pos, st, hok => by
    unfold traverseAndExtractGeneric at hok ⊢
    dsimp only [] at hok ⊢
    by_cases hbit : st.nBitsUsed ≥ vBits.length
    · simp [hbit] at hok
    · have hbitLt : st.nBitsUsed < vBits.length := Nat.lt_of_not_ge hbit
      have hbitExt : ¬ st.nBitsUsed ≥ (vBits ++ extraB).length := by
        simp only [List.length_append]; omega
      have hgetB : (vBits ++ extraB).getD st.nBitsUsed false = vBits.getD st.nBitsUsed false :=
        getD_append_left vBits extraB st.nBitsUsed false hbitLt
      simp only [hbit, ↓reduceIte] at hok ⊢
      simp only [hbitExt, ↓reduceIte, hgetB]
      by_cases hf : (!vBits.getD st.nBitsUsed false) = true
      · simp only [hf, ↓reduceIte] at hok ⊢
        by_cases hhash : st.nHashUsed ≥ vHash.length
        · simp [hhash] at hok
        · have hhashLt : st.nHashUsed < vHash.length := Nat.lt_of_not_ge hhash
          have hhashExt : ¬ st.nHashUsed ≥ (vHash ++ extraH).length := by
            simp only [List.length_append]; omega
          have hgetH : (vHash ++ extraH).getD st.nHashUsed default = vHash.getD st.nHashUsed default :=
            getD_append_left vHash extraH st.nHashUsed default hhashLt
          simp only [hhash, ↓reduceIte, hhashExt, hgetH]
      · simp only [hf, Bool.false_eq_true, ↓reduceIte] at hok ⊢
        let st0 := { st with nBitsUsed := st.nBitsUsed + 1 }
        let resL := traverseAndExtractGeneric compress default nTransactions vHash vBits h (pos * 2) st0
        by_cases hright : pos * 2 + 1 < calcTreeWidth nTransactions h
        · simp only [hright, ↓reduceIte] at hok ⊢
          let resR := traverseAndExtractGeneric compress default nTransactions vHash vBits h (pos * 2 + 1) resL.2
          have hRbad : resR.2.bad = false := by
            by_cases heq : (resR.1 == resL.1) = true
            · simp [resR, resL, st0, heq] at hok
            · simpa [resR, resL, st0, heq] using hok
          have hLbad : resL.2.bad = false := by
            cases hLb : resL.2.bad with
            | false => rfl
            | true =>
              have hbadR := traverseAndExtract_bad_monotone compress default nTransactions vHash vBits
                h (pos * 2 + 1) resL.2 hLb
              rw [hRbad] at hbadR
              cases hbadR
          have ihL := traverseAndExtract_append_extra compress default nTransactions
            vHash extraH vBits extraB h (pos * 2) st0 hLbad
          rw [ihL]
          have ihR := traverseAndExtract_append_extra compress default nTransactions
            vHash extraH vBits extraB h (pos * 2 + 1) resL.2 hRbad
          rw [ihR]
        · simp only [hright, ↓reduceIte] at hok ⊢
          have ihL := traverseAndExtract_append_extra compress default nTransactions
            vHash extraH vBits extraB h (pos * 2) st0 hok
          rw [ihL]

/-- Structural invariants of `traverseAndExtractGeneric`: every emitted hash comes from `vHash`,
    every emitted index lies in `[pos * 2^height, (pos + 1) * 2^height)` and `< nTransactions`,
    emitted indices are strictly increasing, and `matched.length = indices.length`. -/
theorem traverseAndExtract_invariants {α : Type} [BEq α]
    (compress : α → α → α) (default : α)
    (nTransactions : Nat) (vHash : List α) (vBits : List Bool) :
    ∀ height pos (st : ExtractState α),
      pos < calcTreeWidth nTransactions height →
      let st' := (traverseAndExtractGeneric compress default nTransactions vHash vBits height pos st).2
      ∃ newM newI,
        st'.matched = st.matched ++ newM ∧
        st'.indices = st.indices ++ newI ∧
        newM.length = newI.length ∧
        (∀ h ∈ newM, h ∈ vHash) ∧
        (∀ i ∈ newI, pos * 2 ^ height ≤ i ∧ i < (pos + 1) * 2 ^ height ∧ i < nTransactions) ∧
        newI.Pairwise (· < ·)
  | 0, pos, st, hpos => by
    rw [calcTreeWidth_zero_height] at hpos
    dsimp only []
    unfold traverseAndExtractGeneric
    dsimp only []
    split
    · exact ⟨[], [], by simp, by simp, rfl, by simp, by simp, List.Pairwise.nil⟩
    · split
      · exact ⟨[], [], by simp, by simp, rfl, by simp, by simp, List.Pairwise.nil⟩
      · next hhash =>
        have hhashLt : st.nHashUsed < vHash.length := Nat.lt_of_not_ge hhash
        split
        · refine ⟨[vHash.getD st.nHashUsed default], [pos], rfl, rfl, rfl, ?_, ?_, ?_⟩
          · intro h hm
            simp only [List.mem_singleton] at hm
            subst hm
            exact getD_mem_of_lt vHash st.nHashUsed default hhashLt
          · intro i hi
            simp only [List.mem_singleton] at hi
            subst hi
            simp only [Nat.pow_zero, Nat.mul_one]
            omega
          · exact List.pairwise_singleton _ _
        · exact ⟨[], [], by simp, by simp, rfl, by simp, by simp, List.Pairwise.nil⟩
  | h + 1, pos, st, hpos => by
    dsimp only []
    unfold traverseAndExtractGeneric
    dsimp only []
    split
    · exact ⟨[], [], by simp, by simp, rfl, by simp, by simp, List.Pairwise.nil⟩
    · split
      · split
        · exact ⟨[], [], by simp, by simp, rfl, by simp, by simp, List.Pairwise.nil⟩
        · exact ⟨[], [], by simp, by simp, rfl, by simp, by simp, List.Pairwise.nil⟩
      · have hleftPos : pos * 2 < calcTreeWidth nTransactions h :=
          left_child_lt_calcTreeWidth nTransactions h pos hpos
        let st0 := { st with nBitsUsed := st.nBitsUsed + 1 }
        let resL := traverseAndExtractGeneric compress default nTransactions vHash vBits h (pos * 2) st0
        rcases traverseAndExtract_invariants compress default nTransactions vHash vBits
          h (pos * 2) st0 hleftPos with
          ⟨mL, iL, hmL, hiL, hlenL, hmemL, hrangeL, hpL⟩
        have hpow : 2 ^ (h + 1) = 2 * 2 ^ h := by rw [Nat.pow_succ, Nat.mul_comm]
        split
        · next hright =>
          let resR := traverseAndExtractGeneric compress default nTransactions vHash vBits h (pos * 2 + 1) resL.2
          rcases traverseAndExtract_invariants compress default nTransactions vHash vBits
            h (pos * 2 + 1) resL.2 hright with
            ⟨mR, iR, hmR, hiR, hlenR, hmemR, hrangeR, hpR⟩
          have hmatched : (if (resR.1 == resL.1) = true then { resR.2 with bad := true } else resR.2).matched =
              st.matched ++ (mL ++ mR) := by
            split <;> dsimp only [resR, resL] <;> rw [hmR, hmL] <;> simp [st0, List.append_assoc]
          have hindices : (if (resR.1 == resL.1) = true then { resR.2 with bad := true } else resR.2).indices =
              st.indices ++ (iL ++ iR) := by
            split <;> dsimp only [resR, resL] <;> rw [hiR, hiL] <;> simp [st0, List.append_assoc]
          refine ⟨mL ++ mR, iL ++ iR, hmatched, hindices, by simp [hlenL, hlenR], ?_, ?_, ?_⟩
          · intro x hx
            simp only [List.mem_append] at hx
            exact hx.elim (hmemL x) (hmemR x)
          · intro i hi
            simp only [List.mem_append] at hi
            cases hi with
            | inl hiL' =>
              rcases hrangeL i hiL' with ⟨hlo, hhi, hn⟩
              have h1 : pos * 2 ^ (h + 1) = pos * 2 * 2 ^ h := by rw [hpow, ← Nat.mul_assoc]
              have h2 : (pos * 2 + 1) * 2 ^ h ≤ (pos + 1) * 2 ^ (h + 1) := by
                rw [hpow, ← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ (by omega)
              omega
            | inr hiR' =>
              rcases hrangeR i hiR' with ⟨hlo, hhi, hn⟩
              have h1 : pos * 2 ^ (h + 1) ≤ (pos * 2 + 1) * 2 ^ h := by
                rw [hpow, ← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ (by omega)
              have h2 : (pos * 2 + 1 + 1) * 2 ^ h = (pos + 1) * 2 ^ (h + 1) := by
                rw [hpow, ← Nat.mul_assoc]; congr 1; omega
              omega
          · rw [List.pairwise_append]
            refine ⟨hpL, hpR, ?_⟩
            intro a ha b hb
            have haHi := (hrangeL a ha).2.1
            have hbLo := (hrangeR b hb).1
            omega
        · refine ⟨mL, iL, by simpa [st0] using hmL, by simpa [st0] using hiL, hlenL, hmemL, ?_, hpL⟩
          intro i hi
          rcases hrangeL i hi with ⟨hlo, hhi, hn⟩
          have h1 : pos * 2 ^ (h + 1) = pos * 2 * 2 ^ h := by rw [hpow, ← Nat.mul_assoc]
          have h2 : (pos * 2 + 1) * 2 ^ h ≤ (pos + 1) * 2 ^ (h + 1) := by
            rw [hpow, ← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ (by omega)
          omega

/-- Generic extraction soundness bounds theorem. -/
theorem extractMatchesGeneric_some_bounds {α : Type} [BEq α]
    (compress : α → α → α) (default : α)
    (nTransactions : Nat) (vHash : List α) (vBits : List Bool)
    (root : α) (matched : List α) (idxs : List Nat)
    (hsome : extractMatchesGeneric compress default nTransactions vHash vBits =
      some (root, matched, idxs)) :
    1 ≤ nTransactions ∧
    nTransactions ≤ MAX_PMT_TXS ∧
    vHash.length ≤ nTransactions ∧
    vHash.length ≤ vBits.length ∧
    matched.length = idxs.length ∧
    (∀ i ∈ idxs, i < nTransactions) ∧
    idxs.Pairwise (· < ·) ∧
    (∀ h ∈ matched, h ∈ vHash) := by
  unfold extractMatchesGeneric at hsome
  by_cases hc1 : (nTransactions == 0) = true
  · simp [hc1] at hsome
  · simp only [hc1, Bool.false_eq_true, ↓reduceIte] at hsome
    by_cases hc2 : nTransactions > MAX_PMT_TXS
    · simp [hc2] at hsome
    · simp only [hc2, ↓reduceIte] at hsome
      by_cases hc3 : vHash.length > nTransactions
      · simp [hc3] at hsome
      · simp only [hc3, ↓reduceIte] at hsome
        by_cases hc4 : vBits.length < vHash.length
        · simp [hc4] at hsome
        · simp only [hc4, ↓reduceIte] at hsome
          have hne0 : nTransactions ≠ 0 := by
            intro h0; exact hc1 (by simp [h0])
          let res := traverseAndExtractGeneric compress default nTransactions vHash vBits
            (calcTreeHeight nTransactions) 0 ⟨0, 0, [], [], false⟩
          by_cases hbad : res.2.bad = true
          · simp [res, hbad] at hsome
          · dsimp only [res] at hbad
            simp only [hbad, Bool.false_eq_true, ↓reduceIte] at hsome
            by_cases hcb : (ceilDiv8 res.2.nBitsUsed != ceilDiv8 vBits.length) = true
            · simp [res, hcb] at hsome
            · dsimp only [res] at hcb
              simp only [hcb, Bool.false_eq_true, ↓reduceIte] at hsome
              by_cases hch : (res.2.nHashUsed != vHash.length) = true
              · simp [res, hch] at hsome
              · dsimp only [res] at hch
                simp only [hch, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hsome
                rcases hsome with ⟨_, hM, hI⟩
                have h0lt : 0 < calcTreeWidth nTransactions (calcTreeHeight nTransactions) :=
                  calcTreeWidth_pos nTransactions _ (by omega)
                rcases traverseAndExtract_invariants compress default nTransactions vHash vBits
                  (calcTreeHeight nTransactions) 0 ⟨0, 0, [], [], false⟩ h0lt with
                  ⟨newM, newI, hmEq, hiEq, hlen, hmem, hrange, hpw⟩
                simp only [List.nil_append] at hmEq hiEq
                rw [← hM, ← hI, hmEq, hiEq]
                refine ⟨by omega, by omega, by omega, by omega, hlen, ?_, hpw, hmem⟩
                intro i hi
                exact (hrange i hi).2.2

/-- **Headline Theorem 3a (`extractMatches_some_bounds`)**:
    Whenever `extractMatches pmt = some (root, matched, idxs)`, all BIP 37 consensus and
    structural soundness invariants hold:
    - `1 ≤ pmt.nTransactions.toNat ≤ MAX_PMT_TXS` (`16666`),
    - `pmt.vHash.length ≤ pmt.nTransactions.toNat` and `pmt.vHash.length ≤ pmt.vBits.length`,
    - `matched.length = idxs.length`,
    - every index in `idxs` is `< pmt.nTransactions.toNat` and `idxs` is strictly increasing,
    - every matched hash is drawn from `pmt.vHash`. -/
theorem extractMatches_some_bounds (pmt : PartialMerkleTree)
    (root : Hash256) (matched : List Hash256) (idxs : List Nat)
    (hsome : extractMatches pmt = some (root, matched, idxs)) :
    1 ≤ pmt.nTransactions.toNat ∧
    pmt.nTransactions.toNat ≤ MAX_PMT_TXS ∧
    pmt.vHash.length ≤ pmt.nTransactions.toNat ∧
    pmt.vHash.length ≤ pmt.vBits.length ∧
    matched.length = idxs.length ∧
    (∀ i ∈ idxs, i < pmt.nTransactions.toNat) ∧
    idxs.Pairwise (· < ·) ∧
    (∀ h ∈ matched, h ∈ pmt.vHash) :=
  extractMatchesGeneric_some_bounds merkleCompress zeroHash
    pmt.nTransactions.toNat pmt.vHash pmt.vBits root matched idxs hsome

/-! ### Section 7: End-to-End Wire Roundtrip (`Build → Serialize → Unserialize → ExtractMatches`) -/

/-- Zero-padding `pmt.vBits` to the next byte boundary via `unpackBits (packBits pmt.vBits)`
    preserves `extractMatches` whenever extraction succeeds. -/
theorem extractMatches_unpackBits_packBits (pmt : PartialMerkleTree)
    (res : Hash256 × List Hash256 × List Nat)
    (hsome : extractMatches pmt = some res) :
    extractMatches { pmt with vBits := unpackBits (packBits pmt.vBits) } = some res := by
  have hpadEq := unpackBits_packBits pmt.vBits
  have hceilEq := ceilDiv8_unpackBits_packBits pmt.vBits
  have hlenGe : pmt.vBits.length ≤ (unpackBits (packBits pmt.vBits)).length := by
    rw [hpadEq]; simp
  unfold extractMatches extractMatchesGeneric at hsome ⊢
  by_cases hc1 : (pmt.nTransactions.toNat == 0) = true
  · simp [hc1] at hsome
  · simp only [hc1, Bool.false_eq_true, ↓reduceIte] at hsome ⊢
    by_cases hc2 : pmt.nTransactions.toNat > MAX_PMT_TXS
    · simp [hc2] at hsome
    · simp only [hc2, ↓reduceIte] at hsome ⊢
      by_cases hc3 : pmt.vHash.length > pmt.nTransactions.toNat
      · simp [hc3] at hsome
      · simp only [hc3, ↓reduceIte] at hsome ⊢
        by_cases hc4 : pmt.vBits.length < pmt.vHash.length
        · simp [hc4] at hsome
        · have hc4' : ¬ (unpackBits (packBits pmt.vBits)).length < pmt.vHash.length := by omega
          simp only [hc4, ↓reduceIte] at hsome
          simp only [hc4', ↓reduceIte]
          let res0 := traverseAndExtractGeneric merkleCompress zeroHash
            pmt.nTransactions.toNat pmt.vHash pmt.vBits
            (calcTreeHeight pmt.nTransactions.toNat) 0 ⟨0, 0, [], [], false⟩
          by_cases hbad : res0.2.bad = true
          · simp [res0, hbad] at hsome
          · have hbadFalse : res0.2.bad = false := Bool.eq_false_iff.mpr hbad
            have htrav :
                traverseAndExtractGeneric merkleCompress zeroHash
                  pmt.nTransactions.toNat pmt.vHash (unpackBits (packBits pmt.vBits))
                  (calcTreeHeight pmt.nTransactions.toNat) 0 ⟨0, 0, [], [], false⟩ = res0 := by
              rw [hpadEq]
              simpa only [List.append_nil] using
                traverseAndExtract_append_extra merkleCompress zeroHash
                  pmt.nTransactions.toNat pmt.vHash [] pmt.vBits
                  (List.replicate ((8 - pmt.vBits.length % 8) % 8) false)
                  (calcTreeHeight pmt.nTransactions.toNat) 0 ⟨0, 0, [], [], false⟩ hbadFalse
            rw [htrav, hceilEq]
            exact hsome

/-- General wire roundtrip preservation for any well-formed `PartialMerkleTree` whose
    `extractMatches` succeeds. -/
theorem extractMatches_unserialize_serialize (pmt : PartialMerkleTree) (rest : List UInt8)
    (res : Hash256 × List Hash256 × List Nat)
    (hwf : pmt.WellFormed)
    (hsome : extractMatches pmt = some res) :
    unserializePartialMerkleTree (serializePartialMerkleTree pmt ++ rest) =
      some ({ pmt with vBits := unpackBits (packBits pmt.vBits) }, rest) ∧
    extractMatches { pmt with vBits := unpackBits (packBits pmt.vBits) } = some res :=
  ⟨partialMerkleTree_roundtrip pmt rest hwf,
   extractMatches_unpackBits_packBits pmt res hsome⟩

/-- **Headline Theorem 2 (`extractMatches_unserialize_serialize_build`)**:
    End-to-end wire roundtrip `Build → Serialize → Unserialize → ExtractMatches`:
    serializing a built `PartialMerkleTree`, deserializing it (which zero-pads `vBits` to a
    multiple of 8 bits), and calling `extractMatches` produces the exact same
    `(root, matchedTxids, matchedIndices)` as before serialization. -/
theorem extractMatches_unserialize_serialize_build
    (txids : List Hash256) (vMatch : List Bool) (rest : List UInt8)
    (hne : 1 ≤ txids.length) (hmax : txids.length ≤ MAX_PMT_TXS)
    (h32 : ∀ h ∈ txids, h.length = 32)
    (hnodup : NoDupSiblings merkleCompress zeroHash txids) :
    let pmt := buildPartialMerkleTree txids vMatch
    ∃ pmt',
      unserializePartialMerkleTree (serializePartialMerkleTree pmt ++ rest) = some (pmt', rest) ∧
      extractMatches pmt' = extractMatches pmt ∧
      extractMatches pmt' =
        some (calcHash (calcTreeHeight txids.length) 0 txids,
              expectedMatchedTxids zeroHash txids vMatch,
              expectedMatchedIndices txids.length vMatch) := by
  let pmt := buildPartialMerkleTree txids vMatch
  have hwf := buildPartialMerkleTree_wellFormed txids vMatch hne hmax h32
  have hex := extractMatches_buildPartialMerkleTree_eq txids vMatch hne hmax hnodup
  have ⟨hser, hex'⟩ := extractMatches_unserialize_serialize pmt rest _ hwf hex
  exact ⟨{ pmt with vBits := unpackBits (packBits pmt.vBits) }, hser, hex'.trans hex.symm, hex'⟩

/-- End-to-end `MerkleBlock` (80-byte header + `PartialMerkleTree`) wire roundtrip to
    `extractMatches`. -/
theorem merkleBlock_extractMatches_unserialize_serialize
    (header : ConsensusSer.BlockHeader)
    (txids : List Hash256) (vMatch : List Bool) (rest : List UInt8)
    (hhwf : header.WellFormed)
    (hne : 1 ≤ txids.length) (hmax : txids.length ≤ MAX_PMT_TXS)
    (h32 : ∀ h ∈ txids, h.length = 32)
    (hnodup : NoDupSiblings merkleCompress zeroHash txids) :
    let mb : MerkleBlock := { header, txn := buildPartialMerkleTree txids vMatch }
    ∃ mb',
      unserializeMerkleBlock (serializeMerkleBlock mb ++ rest) = some (mb', rest) ∧
      mb'.header = header ∧
      extractMatches mb'.txn =
        some (calcHash (calcTreeHeight txids.length) 0 txids,
              expectedMatchedTxids zeroHash txids vMatch,
              expectedMatchedIndices txids.length vMatch) := by
  let pmt := buildPartialMerkleTree txids vMatch
  let mb : MerkleBlock := { header, txn := pmt }
  have hwf : mb.WellFormed := ⟨hhwf, buildPartialMerkleTree_wellFormed txids vMatch hne hmax h32⟩
  have hex := extractMatches_buildPartialMerkleTree_eq txids vMatch hne hmax hnodup
  exact ⟨{ mb with txn := { pmt with vBits := unpackBits (packBits pmt.vBits) } },
    merkleBlock_roundtrip mb rest hwf,
    rfl,
    extractMatches_unpackBits_packBits pmt _ hex⟩

/-! ### Section 8: Trailing-Data Rejection (`vHash` and `vBits`) -/

/-- **Headline Theorem 3c (`extractMatches_rejects_unconsumed_hashes`)**:
    Appending any non-empty list of extra trailing hashes to a valid `PartialMerkleTree` causes
    `extractMatches` to return `none`. -/
theorem extractMatches_rejects_unconsumed_hashes (pmt : PartialMerkleTree)
    (extraHashes : List Hash256) (res : Hash256 × List Hash256 × List Nat)
    (hsome : extractMatches pmt = some res)
    (hextra : extraHashes ≠ []) :
    extractMatches { pmt with vHash := pmt.vHash ++ extraHashes } = none := by
  have hextraPos : extraHashes.length > 0 := by
    cases extraHashes with
    | nil => contradiction
    | cons _ _ => simp
  unfold extractMatches extractMatchesGeneric at hsome ⊢
  by_cases hc1 : (pmt.nTransactions.toNat == 0) = true
  · simp [hc1] at hsome
  · simp only [hc1, Bool.false_eq_true, ↓reduceIte] at hsome ⊢
    by_cases hc2 : pmt.nTransactions.toNat > MAX_PMT_TXS
    · simp [hc2] at hsome
    · simp only [hc2, ↓reduceIte] at hsome ⊢
      by_cases hc3 : pmt.vHash.length > pmt.nTransactions.toNat
      · simp [hc3] at hsome
      · simp only [hc3, ↓reduceIte] at hsome
        by_cases hc4 : pmt.vBits.length < pmt.vHash.length
        · simp [hc4] at hsome
        · simp only [hc4, ↓reduceIte] at hsome
          by_cases hc3' : (pmt.vHash ++ extraHashes).length > pmt.nTransactions.toNat
          · simp only [hc3', ↓reduceIte]
          · simp only [hc3', ↓reduceIte]
            by_cases hc4' : pmt.vBits.length < (pmt.vHash ++ extraHashes).length
            · simp only [hc4', ↓reduceIte]
            · simp only [hc4', ↓reduceIte]
              let res0 := traverseAndExtractGeneric merkleCompress zeroHash
                pmt.nTransactions.toNat pmt.vHash pmt.vBits
                (calcTreeHeight pmt.nTransactions.toNat) 0 ⟨0, 0, [], [], false⟩
              by_cases hbad : res0.2.bad = true
              · simp [res0, hbad] at hsome
              · have hbadFalse : res0.2.bad = false := Bool.eq_false_iff.mpr hbad
                dsimp only [res0] at hbad
                simp only [hbad, Bool.false_eq_true, ↓reduceIte] at hsome
                by_cases hcb : (ceilDiv8 res0.2.nBitsUsed != ceilDiv8 pmt.vBits.length) = true
                · simp [res0, hcb] at hsome
                · dsimp only [res0] at hcb
                  simp only [hcb, Bool.false_eq_true, ↓reduceIte] at hsome
                  by_cases hch : (res0.2.nHashUsed != pmt.vHash.length) = true
                  · simp [res0, hch] at hsome
                  · have husedEq : res0.2.nHashUsed = pmt.vHash.length := by
                      simpa [bne_iff_ne] using hch
                    have htrav :
                        traverseAndExtractGeneric merkleCompress zeroHash
                          pmt.nTransactions.toNat (pmt.vHash ++ extraHashes) pmt.vBits
                          (calcTreeHeight pmt.nTransactions.toNat) 0 ⟨0, 0, [], [], false⟩ = res0 := by
                      simpa only [List.append_nil] using
                        traverseAndExtract_append_extra merkleCompress zeroHash
                          pmt.nTransactions.toNat pmt.vHash extraHashes pmt.vBits []
                          (calcTreeHeight pmt.nTransactions.toNat) 0 ⟨0, 0, [], [], false⟩ hbadFalse
                    rw [htrav]
                    have hne : (res0.2.nHashUsed != (pmt.vHash ++ extraHashes).length) = true := by
                      rw [bne_iff_ne, husedEq, List.length_append]
                      omega
                    dsimp only [res0] at hne ⊢
                    simp only [hbad, hcb, hne, Bool.false_eq_true, ↓reduceIte]

/-- **Headline Theorem 3d (`extractMatches_rejects_unconsumed_bit_bytes`)**:
    Appending extra bits to `pmt.vBits` that increase `ceilDiv8 pmt.vBits.length` (i.e., adding
    one or more whole unused bit bytes) causes `extractMatches` to return `none`. -/
theorem extractMatches_rejects_unconsumed_bit_bytes (pmt : PartialMerkleTree)
    (extraBits : List Bool) (res : Hash256 × List Hash256 × List Nat)
    (hsome : extractMatches pmt = some res)
    (hbyte : ceilDiv8 (pmt.vBits.length + extraBits.length) ≠ ceilDiv8 pmt.vBits.length) :
    extractMatches { pmt with vBits := pmt.vBits ++ extraBits } = none := by
  unfold extractMatches extractMatchesGeneric at hsome ⊢
  by_cases hc1 : (pmt.nTransactions.toNat == 0) = true
  · simp [hc1] at hsome
  · simp only [hc1, Bool.false_eq_true, ↓reduceIte] at hsome ⊢
    by_cases hc2 : pmt.nTransactions.toNat > MAX_PMT_TXS
    · simp [hc2] at hsome
    · simp only [hc2, ↓reduceIte] at hsome ⊢
      by_cases hc3 : pmt.vHash.length > pmt.nTransactions.toNat
      · simp [hc3] at hsome
      · simp only [hc3, ↓reduceIte] at hsome ⊢
        by_cases hc4 : pmt.vBits.length < pmt.vHash.length
        · simp [hc4] at hsome
        · have hc4' : ¬ (pmt.vBits ++ extraBits).length < pmt.vHash.length := by
            simp only [List.length_append]; omega
          simp only [hc4, ↓reduceIte] at hsome
          simp only [hc4', ↓reduceIte]
          let res0 := traverseAndExtractGeneric merkleCompress zeroHash
            pmt.nTransactions.toNat pmt.vHash pmt.vBits
            (calcTreeHeight pmt.nTransactions.toNat) 0 ⟨0, 0, [], [], false⟩
          by_cases hbad : res0.2.bad = true
          · simp [res0, hbad] at hsome
          · have hbadFalse : res0.2.bad = false := Bool.eq_false_iff.mpr hbad
            dsimp only [res0] at hbad
            simp only [hbad, Bool.false_eq_true, ↓reduceIte] at hsome
            by_cases hcb : (ceilDiv8 res0.2.nBitsUsed != ceilDiv8 pmt.vBits.length) = true
            · simp [res0, hcb] at hsome
            · have hceilEq : ceilDiv8 res0.2.nBitsUsed = ceilDiv8 pmt.vBits.length := by
                simpa [bne_iff_ne] using hcb
              have htrav :
                  traverseAndExtractGeneric merkleCompress zeroHash
                    pmt.nTransactions.toNat pmt.vHash (pmt.vBits ++ extraBits)
                    (calcTreeHeight pmt.nTransactions.toNat) 0 ⟨0, 0, [], [], false⟩ = res0 := by
                simpa only [List.append_nil] using
                  traverseAndExtract_append_extra merkleCompress zeroHash
                    pmt.nTransactions.toNat pmt.vHash [] pmt.vBits extraBits
                    (calcTreeHeight pmt.nTransactions.toNat) 0 ⟨0, 0, [], [], false⟩ hbadFalse
              rw [htrav]
              have hne : (ceilDiv8 res0.2.nBitsUsed != ceilDiv8 (pmt.vBits ++ extraBits).length) = true := by
                rw [bne_iff_ne, hceilEq, List.length_append]
                exact Ne.symm hbyte
              dsimp only [res0] at hne ⊢
              simp only [hbad, hne, Bool.false_eq_true, ↓reduceIte]

/-- Corollary: appending 8 or more unused bits (at least one full byte) always causes
    `extractMatches` to return `none`. -/
theorem extractMatches_rejects_extra_bit_byte (pmt : PartialMerkleTree)
    (extraBits : List Bool) (res : Hash256 × List Hash256 × List Nat)
    (hsome : extractMatches pmt = some res)
    (hge8 : extraBits.length ≥ 8) :
    extractMatches { pmt with vBits := pmt.vBits ++ extraBits } = none :=
  extractMatches_rejects_unconsumed_bit_bytes pmt extraBits res hsome (by unfold ceilDiv8; omega)

/-- Corollary: appending any non-empty packed byte tail (`unpackBits extraBytes`) causes
    `extractMatches` to return `none`. -/
theorem extractMatches_rejects_unpacked_extra_bytes (pmt : PartialMerkleTree)
    (extraBytes : List UInt8) (res : Hash256 × List Hash256 × List Nat)
    (hsome : extractMatches pmt = some res)
    (hne : extraBytes ≠ []) :
    extractMatches { pmt with vBits := pmt.vBits ++ unpackBits extraBytes } = none := by
  apply extractMatches_rejects_extra_bit_byte pmt (unpackBits extraBytes) res hsome
  rw [unpackBits_length]
  cases extraBytes with
  | nil => contradiction
  | cons _ _ => simp; omega

/-! ### Section 9: CVE-2012-2459 Duplicate-Sibling Rejection -/

/-- Node-level CVE-2012-2459 check: at any expanded internal node `(h + 1, pos)` with a right
    sibling (`pos * 2 + 1 < calcTreeWidth nTransactions h`), if the extracted left and right
    child hashes are equal (`right == left`), `traverseAndExtractGeneric` sets `bad = true`. -/
theorem traverseAndExtract_sets_bad_on_dup_siblings {α : Type} [BEq α]
    (compress : α → α → α) (default : α)
    (nTransactions : Nat) (vHash : List α) (vBits : List Bool)
    (h pos : Nat) (st : ExtractState α)
    (hbit : st.nBitsUsed < vBits.length)
    (hdesc : vBits.getD st.nBitsUsed false = true)
    (hright : pos * 2 + 1 < calcTreeWidth nTransactions h)
    (hdup :
      let st0 := { st with nBitsUsed := st.nBitsUsed + 1 }
      let resL := traverseAndExtractGeneric compress default nTransactions vHash vBits h (pos * 2) st0
      let resR := traverseAndExtractGeneric compress default nTransactions vHash vBits h (pos * 2 + 1) resL.2
      (resR.1 == resL.1) = true) :
    (traverseAndExtractGeneric compress default nTransactions vHash vBits (h + 1) pos st).2.bad = true := by
  unfold traverseAndExtractGeneric
  dsimp only []
  have hge : ¬ st.nBitsUsed ≥ vBits.length := Nat.not_le.mpr hbit
  simp only [hge, ↓reduceIte, hdesc, Bool.not_true, Bool.false_eq_true, hright]
  dsimp only [] at hdup
  simp [hdup]

/-- **Headline Theorem 3b (`extractMatches_rejects_dup_siblings`)**:
    For ANY `PartialMerkleTree` whose root is an expanded internal node (`calcTreeHeight n = h + 1`,
    `vBits[0] = true`, `1 < calcTreeWidth n h`) with equal extracted left and right subtree hashes
    (`right == left`), `extractMatches` rejects the tree and returns `none`. -/
theorem extractMatches_rejects_dup_siblings (pmt : PartialMerkleTree) (h : Nat)
    (hht : calcTreeHeight pmt.nTransactions.toNat = h + 1)
    (hbit : 0 < pmt.vBits.length)
    (hdesc : pmt.vBits.getD 0 false = true)
    (hright : 1 < calcTreeWidth pmt.nTransactions.toNat h)
    (hdup :
      let st0 : ExtractState Hash256 := ⟨1, 0, [], [], false⟩
      let resL := traverseAndExtractGeneric merkleCompress zeroHash
        pmt.nTransactions.toNat pmt.vHash pmt.vBits h 0 st0
      let resR := traverseAndExtractGeneric merkleCompress zeroHash
        pmt.nTransactions.toNat pmt.vHash pmt.vBits h 1 resL.2
      (resR.1 == resL.1) = true) :
    extractMatches pmt = none := by
  unfold extractMatches extractMatchesGeneric
  split
  · rfl
  · split
    · rfl
    · split
      · rfl
      · split
        · rfl
        · rw [hht]
          have hbad := traverseAndExtract_sets_bad_on_dup_siblings merkleCompress zeroHash
            pmt.nTransactions.toNat pmt.vHash pmt.vBits h 0 ⟨0, 0, [], [], false⟩
            hbit hdesc (by simpa using hright) (by simpa using hdup)
          simp [hbad]

/-- Built-tree CVE-2012-2459 rejection: whenever `buildPartialMerkleTree` (for `txids.length ≤ MAX_PMT_TXS`)
    expands any internal node with identical left and right sibling hashes (`hasExpandedDupSibling = true`),
    `extractMatches` returns `none`. -/
theorem extractMatches_build_rejects_dup_siblings (txids : List Hash256) (vMatch : List Bool)
    (hmax : txids.length ≤ MAX_PMT_TXS)
    (hdup : hasExpandedDupSibling merkleCompress zeroHash txids vMatch (calcTreeHeight txids.length) 0 = true) :
    extractMatches (buildPartialMerkleTree txids vMatch) = none := by
  cases txids with
  | nil =>
    simp [buildPartialMerkleTree, buildPartialMerkleTreeGeneric, extractMatches, extractMatchesGeneric]
  | cons x rest =>
    have hu32 : (UInt32.ofNat (x :: rest).length).toNat = (x :: rest).length := by
      rw [UInt32.toNat_ofNat']
      unfold MAX_PMT_TXS MAX_BLOCK_WEIGHT MIN_TRANSACTION_WEIGHT WITNESS_SCALE_FACTOR at hmax
      exact Nat.mod_eq_of_lt (by omega)
    unfold buildPartialMerkleTree buildPartialMerkleTreeGeneric extractMatches extractMatchesGeneric
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, hu32]
    split
    · rfl
    · split
      · rfl
      · split
        · rfl
        · split
          · rfl
          · have h0lt : 0 < calcTreeWidth (x :: rest).length (calcTreeHeight (x :: rest).length) :=
              calcTreeWidth_pos (x :: rest).length _ (by simp)
            have hsim := traverseAndExtract_traverseAndBuild_exact merkleCompress zeroHash
              (x :: rest) vMatch (calcTreeHeight (x :: rest).length) 0 [] [] [] []
              ⟨0, 0, [], [], false⟩ h0lt rfl rfl
            simp only [List.nil_append, List.append_nil, List.length_nil, Nat.zero_add,
              Bool.false_or, hdup] at hsim
            rw [hsim]
            rfl

private theorem hasMatchInSubtree_replicate_true (n height pos : Nat)
    (hpos : pos < calcTreeWidth n height) :
    hasMatchInSubtree n height pos (List.replicate n true) = true := by
  unfold hasMatchInSubtree
  dsimp only []
  simp only [Nat.shiftLeft_eq]
  rw [List.any_eq_true]
  have hstart : pos * 2 ^ height < n := (lt_calcTreeWidth_iff n height pos).mp hpos
  have hpow : 2 ^ height ≥ 1 := Nat.one_le_two_pow
  have hstop : pos * 2 ^ height < min ((pos + 1) * 2 ^ height) n := by
    have hlt : pos * 2 ^ height < (pos + 1) * 2 ^ height := by
      rw [Nat.add_mul, Nat.one_mul]; omega
    exact Nat.lt_min.mpr ⟨hlt, hstart⟩
  refine ⟨0, List.mem_range.mpr (by omega), ?_⟩
  simp only [Nat.add_zero]
  rw [getD_eq_getElem (List.replicate n true) (pos * 2 ^ height) false (by simp; exact hstart)]
  exact List.getElem_replicate _

private theorem hasExpandedDupSibling_replicate_true_of_dup {α : Type} [BEq α]
    (compress : α → α → α) (default : α) (vTxid : List α) :
    ∀ (height pos k q : Nat),
      pos < calcTreeWidth vTxid.length height →
      k < height →
      pos * 2 ^ (height - k) ≤ q * 2 →
      q * 2 + 1 < (pos + 1) * 2 ^ (height - k) →
      q * 2 + 1 < calcTreeWidth vTxid.length k →
      (calcHashGeneric compress default k (q * 2 + 1) vTxid ==
       calcHashGeneric compress default k (q * 2) vTxid) = true →
      hasExpandedDupSibling compress default vTxid (List.replicate vTxid.length true) height pos = true
  | 0, _, _, _, _, hk, _, _, _, _ => by omega
  | h + 1, pos, k, q, hpos, hk, hlo, hhi, hqw, heq => by
    unfold hasExpandedDupSibling
    dsimp only []
    have hmatch := hasMatchInSubtree_replicate_true vTxid.length (h + 1) pos hpos
    simp only [hmatch, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    by_cases hkeq : k = h
    · subst hkeq
      have hsub : k + 1 - k = 1 := by omega
      rw [hsub, Nat.pow_one] at hlo hhi
      have hqp : q = pos := by omega
      subst hqp
      simp [hqw, heq]
    · have hklt : k < h := by omega
      have hsub : h + 1 - k = (h - k) + 1 := by omega
      have hpow : 2 ^ (h + 1 - k) = 2 * 2 ^ (h - k) := by
        rw [hsub, Nat.pow_succ, Nat.mul_comm]
      have hleftPos : pos * 2 < calcTreeWidth vTxid.length h :=
        left_child_lt_calcTreeWidth vTxid.length h pos hpos
      by_cases hside : q * 2 + 1 < (pos * 2 + 1) * 2 ^ (h - k)
      · have ihL := hasExpandedDupSibling_replicate_true_of_dup compress default vTxid
          h (pos * 2) k q hleftPos hklt
          (by rw [hpow, ← Nat.mul_assoc] at hlo; exact hlo)
          hside hqw heq
        split <;> simp [ihL]
      · have hrightLo : (pos * 2 + 1) * 2 ^ (h - k) ≤ q * 2 := by
          have h1 : h - k = (h - k - 1) + 1 := by omega
          have heven : ∃ m, (pos * 2 + 1) * 2 ^ (h - k) = 2 * m := by
            refine ⟨(pos * 2 + 1) * 2 ^ (h - k - 1), ?_⟩
            rw [h1, Nat.pow_succ]
            have : (pos * 2 + 1) * (2 ^ (h - k - 1) * 2) = 2 * ((pos * 2 + 1) * 2 ^ (h - k - 1)) := by
              rw [Nat.mul_comm (2 ^ (h - k - 1)) 2, ← Nat.mul_assoc, Nat.mul_comm (pos * 2 + 1) 2, Nat.mul_assoc]
            exact this
          rcases heven with ⟨m, hm⟩
          omega
        have hrightW : pos * 2 + 1 < calcTreeWidth vTxid.length h := by
          rw [lt_calcTreeWidth_iff]
          have hqLt : (q * 2 + 1) * 2 ^ k < vTxid.length := (lt_calcTreeWidth_iff vTxid.length k (q * 2 + 1)).mp hqw
          have hmul : (pos * 2 + 1) * 2 ^ h = (pos * 2 + 1) * 2 ^ (h - k) * 2 ^ k := by
            rw [Nat.mul_assoc, ← Nat.pow_add]
            congr 2; omega
          have hle : (pos * 2 + 1) * 2 ^ (h - k) * 2 ^ k ≤ (q * 2) * 2 ^ k :=
            Nat.mul_le_mul_right _ hrightLo
          have hlt2 : (q * 2) * 2 ^ k < (q * 2 + 1) * 2 ^ k := by
            have := Nat.two_pow_pos k
            rw [Nat.add_mul, Nat.one_mul]; omega
          omega
        have hrightHi : q * 2 + 1 < (pos * 2 + 1 + 1) * 2 ^ (h - k) := by
          rw [hpow, ← Nat.mul_assoc] at hhi
          have : (pos + 1) * 2 = pos * 2 + 1 + 1 := by omega
          rw [← this]; exact hhi
        have ihR := hasExpandedDupSibling_replicate_true_of_dup compress default vTxid
          h (pos * 2 + 1) k q hrightW hklt hrightLo hrightHi hqw heq
        simp [hrightW, ihR]

/-- **Full CVE-2012-2459 Consistency with `BlockCheck.computeMerkleRoot`**:
    Whenever `BlockCheck.computeMerkleRoot txids` flags a CVE-2012-2459 mutation
    (`mutated = true`) and `txids.length ≤ MAX_PMT_TXS`, building a full-match
    `PartialMerkleTree` triggers `bad = true` and `extractMatches` returns `none`. -/
theorem extractMatches_rejects_mutated_all_matched (txids : List Hash256)
    (hmax : txids.length ≤ MAX_PMT_TXS)
    (hmut : (BlockCheck.computeMerkleRoot txids).2 = true) :
    extractMatches (buildPartialMerkleTree txids (List.replicate txids.length true)) = none := by
  have hnotNoDup : ¬ NoDupSiblings merkleCompress zeroHash txids := by
    intro hnodup
    have hf := (blockCheck_not_mutated_iff_noDupSiblings txids).mpr hnodup
    rw [hmut] at hf
    cases hf
  have hex : ∃ k q, q * 2 + 1 < calcTreeWidth txids.length k ∧
      (calcHashGeneric merkleCompress zeroHash k (q * 2 + 1) txids ==
       calcHashGeneric merkleCompress zeroHash k (q * 2) txids) = true := by
    apply Classical.byContradiction
    intro hall
    apply hnotNoDup
    intro k q hqw
    cases heq : (calcHashGeneric merkleCompress zeroHash k (q * 2 + 1) txids ==
        calcHashGeneric merkleCompress zeroHash k (q * 2) txids) with
    | false => rfl
    | true => exact False.elim (hall ⟨k, q, hqw, heq⟩)
  rcases hex with ⟨k, q, hqw, heq⟩
  have hne : txids.length > 0 := by
    match hlen : txids.length with
    | 0 =>
      rw [hlen, calcTreeWidth_zero_txs] at hqw
      omega
    | _ + 1 => omega
  have hklt : k < calcTreeHeight txids.length := by
    match Nat.lt_or_ge k (calcTreeHeight txids.length) with
    | Or.inl hlt => exact hlt
    | Or.inr hge =>
      have hle : calcTreeWidth txids.length k ≤ 1 := by
        rw [calcTreeWidth_le_one_iff]
        have hpow1 := le_two_pow_calcTreeHeight txids.length
        have hpow2 := Nat.pow_le_pow_right (n := 2) (by omega) hge
        omega
      omega
  have h0lt : 0 < calcTreeWidth txids.length (calcTreeHeight txids.length) :=
    calcTreeWidth_pos txids.length _ hne
  have hhi : q * 2 + 1 < 1 * 2 ^ (calcTreeHeight txids.length - k) := by
    simp only [Nat.one_mul]
    have hqLt : (q * 2 + 1) * 2 ^ k < txids.length := (lt_calcTreeWidth_iff txids.length k (q * 2 + 1)).mp hqw
    have hpow := le_two_pow_calcTreeHeight txids.length
    have hmul : 2 ^ calcTreeHeight txids.length = 2 ^ (calcTreeHeight txids.length - k) * 2 ^ k := by
      rw [← Nat.pow_add]; congr 1; omega
    have hlt : (q * 2 + 1) * 2 ^ k < 2 ^ (calcTreeHeight txids.length - k) * 2 ^ k := by omega
    exact Nat.lt_of_mul_lt_mul_right hlt
  have hdup := hasExpandedDupSibling_replicate_true_of_dup merkleCompress zeroHash txids
    (calcTreeHeight txids.length) 0 k q h0lt hklt (by simp) hhi hqw heq
  exact extractMatches_build_rejects_dup_siblings txids (List.replicate txids.length true) hmax hdup

/-- Concrete Bitcoin Core 6-transaction CVE-2012-2459 witness: building a full-match
    `PartialMerkleTree` for `[t1, t2, t3, t4, t5, t6, t5, t6]` is rejected by `extractMatches`. -/
theorem extractMatches_rejects_cve_2012_2459_six_tx (t1 t2 t3 t4 t5 t6 : Hash256) :
    extractMatches
      (buildPartialMerkleTree [t1, t2, t3, t4, t5, t6, t5, t6] (List.replicate 8 true)) = none :=
  extractMatches_rejects_mutated_all_matched [t1, t2, t3, t4, t5, t6, t5, t6]
    (by unfold MAX_PMT_TXS MAX_BLOCK_WEIGHT MIN_TRANSACTION_WEIGHT WITNESS_SCALE_FACTOR; simp)
    (BlockCheck.merkle_cve_2012_2459_six_tx t1 t2 t3 t4 t5 t6).1

end MerkleBlock
