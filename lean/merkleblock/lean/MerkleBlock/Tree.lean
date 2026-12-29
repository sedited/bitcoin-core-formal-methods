import MerkleBlock.Types
import Common.Sha256
import Merkle

namespace MerkleBlock

/-! ### Tree geometry (`CalcTreeWidth`, `calcTreeHeight`, `src/merkleblock.h:74-76`) -/

/-- Number of nodes at `height` in a binary Merkle tree with `nTransactions` leaves,
    matching `CPartialMerkleTree::CalcTreeWidth` (`src/merkleblock.h:74-76`). -/
def calcTreeWidth (nTransactions height : Nat) : Nat :=
  (nTransactions + (1 <<< height) - 1) >>> height

theorem calcTreeWidth_eq_div (nTransactions height : Nat) :
    calcTreeWidth nTransactions height = (nTransactions + 2 ^ height - 1) / 2 ^ height := by
  unfold calcTreeWidth
  simp [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]

theorem calcTreeWidth_zero_height (n : Nat) : calcTreeWidth n 0 = n := by
  rw [calcTreeWidth_eq_div]
  simp

theorem calcTreeWidth_zero_txs (h : Nat) : calcTreeWidth 0 h = 0 := by
  rw [calcTreeWidth_eq_div]
  have hp : 2 ^ h ≥ 1 := Nat.one_le_two_pow
  exact Nat.div_eq_of_lt (by omega)

theorem calcTreeWidth_one_tx (h : Nat) : calcTreeWidth 1 h = 1 := by
  rw [calcTreeWidth_eq_div]
  have hp : 2 ^ h ≥ 1 := Nat.one_le_two_pow
  have h1 : 1 + 2 ^ h - 1 = 2 ^ h := by omega
  rw [h1, Nat.div_self hp]

theorem calcTreeWidth_succ (n h : Nat) :
    calcTreeWidth n (h + 1) = (calcTreeWidth n h + 1) / 2 := by
  rw [calcTreeWidth_eq_div, calcTreeWidth_eq_div]
  have hp : 2 ^ h > 0 := Nat.two_pow_pos h
  have hpow : 2 ^ (h + 1) = 2 ^ h * 2 := by rw [Nat.pow_succ]
  rw [hpow, ← Nat.div_div_eq_div_mul]
  have hadd : n + 2 ^ h * 2 - 1 = (n + 2 ^ h - 1) + 2 ^ h := by omega
  rw [hadd, Nat.add_div_right _ hp]

theorem calcTreeWidth_pos (n h : Nat) (hn : n > 0) : calcTreeWidth n h ≥ 1 := by
  rw [calcTreeWidth_eq_div]
  have hp : 2 ^ h > 0 := Nat.two_pow_pos h
  exact (Nat.le_div_iff_mul_le hp).mpr (by omega)

theorem calcTreeWidth_le_one_iff (n h : Nat) :
    calcTreeWidth n h ≤ 1 ↔ n ≤ 2 ^ h := by
  rw [calcTreeWidth_eq_div]
  have hp : 2 ^ h > 0 := Nat.two_pow_pos h
  constructor
  · intro hle
    have hlt : (n + 2 ^ h - 1) / 2 ^ h < 2 := by omega
    have hmul := (Nat.div_lt_iff_lt_mul hp).mp hlt
    omega
  · intro hle
    have hlt : n + 2 ^ h - 1 < 2 * 2 ^ h := by omega
    have hdiv := (Nat.div_lt_iff_lt_mul hp).mpr hlt
    omega

private theorem calcTreeWidth_gt_one_imp_pow_lt (n h : Nat)
    (hw : calcTreeWidth n h > 1) : 2 ^ h < n := by
  match Nat.lt_or_ge (2 ^ h) n with
  | Or.inl hlt => exact hlt
  | Or.inr hle =>
    have := (calcTreeWidth_le_one_iff n h).mpr hle
    omega

private def calcTreeHeightAux (nTransactions height : Nat) : Nat :=
  if h : calcTreeWidth nTransactions height > 1 then
    calcTreeHeightAux nTransactions (height + 1)
  else
    height
termination_by nTransactions - 2 ^ height
decreasing_by
  have hlt := calcTreeWidth_gt_one_imp_pow_lt nTransactions height h
  have hpos : 2 ^ height ≥ 1 := Nat.one_le_two_pow
  rw [Nat.pow_succ]
  omega

/-- Height of a Merkle tree with `nTransactions` leaves: the smallest `h` such that
    `calcTreeWidth nTransactions h ≤ 1` (`while (CalcTreeWidth(nHeight) > 1) nHeight++;`
    in `src/merkleblock.cpp:145-147, 170-172`). -/
def calcTreeHeight (nTransactions : Nat) : Nat :=
  calcTreeHeightAux nTransactions 0

private theorem calcTreeHeightAux_spec (n h : Nat) :
    calcTreeWidth n (calcTreeHeightAux n h) ≤ 1 := by
  induction hd : n - 2 ^ h using Nat.strongRecOn generalizing h with
  | ind d ih =>
    unfold calcTreeHeightAux
    split
    · next hw =>
      have hlt := calcTreeWidth_gt_one_imp_pow_lt n h hw
      have hpos : 2 ^ h ≥ 1 := Nat.one_le_two_pow
      have hsucc : 2 ^ (h + 1) = 2 * 2 ^ h := by rw [Nat.pow_succ, Nat.mul_comm]
      have hdec : n - 2 ^ (h + 1) < d := by omega
      exact ih (n - 2 ^ (h + 1)) hdec (h + 1) rfl
    · next hle => omega

private theorem calcTreeHeightAux_minimal (n h k : Nat)
    (hlo : h ≤ k) (hhi : k < calcTreeHeightAux n h) :
    calcTreeWidth n k > 1 := by
  induction hd : n - 2 ^ h using Nat.strongRecOn generalizing h with
  | ind d ih =>
    unfold calcTreeHeightAux at hhi
    split at hhi
    · next hw =>
      by_cases heq : k = h
      · subst heq; exact hw
      · have hlt := calcTreeWidth_gt_one_imp_pow_lt n h hw
        have hpos : 2 ^ h ≥ 1 := Nat.one_le_two_pow
        have hsucc : 2 ^ (h + 1) = 2 * 2 ^ h := by rw [Nat.pow_succ, Nat.mul_comm]
        have hdec : n - 2 ^ (h + 1) < d := by omega
        exact ih (n - 2 ^ (h + 1)) hdec (h + 1) (by omega) hhi rfl
    · omega

theorem calcTreeHeight_spec (n : Nat) :
    calcTreeWidth n (calcTreeHeight n) ≤ 1 :=
  calcTreeHeightAux_spec n 0

theorem calcTreeHeight_minimal (n k : Nat) (hk : k < calcTreeHeight n) :
    calcTreeWidth n k > 1 :=
  calcTreeHeightAux_minimal n 0 k (Nat.zero_le k) hk

theorem calcTreeHeight_le_of_le_pow (n h : Nat) (hle : n ≤ 2 ^ h) :
    calcTreeHeight n ≤ h := by
  match Nat.lt_or_ge h (calcTreeHeight n) with
  | Or.inr hok => exact hok
  | Or.inl hlt =>
    have hw := calcTreeHeight_minimal n h hlt
    have hw' := (calcTreeWidth_le_one_iff n h).mpr hle
    omega

/-- For any valid PMT transaction count (`≤ MAX_PMT_TXS = 16666`), tree height is at most 15. -/
theorem calcTreeHeight_le_15 (n : Nat) (hn : n ≤ MAX_PMT_TXS) :
    calcTreeHeight n ≤ 15 :=
  calcTreeHeight_le_of_le_pow n 15 (by unfold MAX_PMT_TXS MAX_BLOCK_WEIGHT MIN_TRANSACTION_WEIGHT WITNESS_SCALE_FACTOR at hn; omega)

/-! ### Merkle node hashing (`CalcHash`, `src/merkleblock.cpp:61-79`) -/

/-- Bitcoin double-SHA256 pair compression (`Hash(left, right)` in `src/merkleblock.cpp:77`). -/
def merkleCompress (left right : Hash256) : Hash256 :=
  Sha256.sha256d (left ++ right)

/-- `MerkleBlock.merkleCompress` is definitionally identical to `BlockCheck.merkleCompress`. -/
theorem merkleCompress_eq_blockCheck (left right : Hash256) :
    merkleCompress left right = BlockCheck.merkleCompress left right := rfl

/-- Generic node hash calculation (`CPartialMerkleTree::CalcHash` in `src/merkleblock.cpp:61-79`),
    parameterized by pair-compression function `compress` and out-of-bounds fallback `default`. -/
def calcHashGeneric {α : Type} (compress : α → α → α) (default : α)
    (height pos : Nat) (vTxid : List α) : α :=
  match height with
  | 0 => vTxid.getD pos default
  | h + 1 =>
    let left := calcHashGeneric compress default h (pos * 2) vTxid
    let right :=
      if pos * 2 + 1 < calcTreeWidth vTxid.length h then
        calcHashGeneric compress default h (pos * 2 + 1) vTxid
      else
        left
    compress left right

/-- Concrete Bitcoin SHA256d `CPartialMerkleTree::CalcHash` (`src/merkleblock.cpp:61-79`). -/
def calcHash (height pos : Nat) (vTxid : List Hash256) : Hash256 :=
  calcHashGeneric merkleCompress zeroHash height pos vTxid

/-! ### Tree construction (`TraverseAndBuild`, `src/merkleblock.cpp:82-98, 139-151`) -/

/-- Determine whether subtree `(height, pos)` covers at least one matched leaf index
    (`for (p = pos << height; p < (pos+1) << height && p < nTransactions; p++) fParentOfMatch |= vMatch[p]`,
    `src/merkleblock.cpp:84-86`). -/
def hasMatchInSubtree (nTransactions height pos : Nat) (vMatch : List Bool) : Bool :=
  let start := pos <<< height
  let stop := min ((pos + 1) <<< height) nTransactions
  (List.range (stop - start)).any (fun i => vMatch.getD (start + i) false)

/-- Generic depth-first traversal building `(vHash, vBits)` in exact `TraverseAndBuild` order
    (`src/merkleblock.cpp:82-98`). -/
def traverseAndBuildGeneric {α : Type} (compress : α → α → α) (default : α)
    (nTransactions : Nat) : Nat → Nat → List α → List Bool → List α × List Bool
  | height, pos, vTxid, vMatch =>
    let fParentOfMatch := hasMatchInSubtree nTransactions height pos vMatch
    match height with
    | 0 =>
      ([calcHashGeneric compress default 0 pos vTxid], [fParentOfMatch])
    | h + 1 =>
      if !fParentOfMatch then
        ([calcHashGeneric compress default (h + 1) pos vTxid], [false])
      else
        let (leftH, leftB) :=
          traverseAndBuildGeneric compress default nTransactions h (pos * 2) vTxid vMatch
        if pos * 2 + 1 < calcTreeWidth nTransactions h then
          let (rightH, rightB) :=
            traverseAndBuildGeneric compress default nTransactions h (pos * 2 + 1) vTxid vMatch
          (leftH ++ rightH, true :: (leftB ++ rightB))
        else
          (leftH, true :: leftB)

/-- Generic partial Merkle tree builder matching `CPartialMerkleTree(vTxid, vMatch)`
    (`src/merkleblock.cpp:139-151`). For an empty `txids` list (disallowed by C++ assert),
    returns `(0, [], [])`. -/
def buildPartialMerkleTreeGeneric {α : Type} (compress : α → α → α) (default : α)
    (txids : List α) (vMatch : List Bool) : UInt32 × List α × List Bool :=
  if txids.isEmpty then
    (0, [], [])
  else
    let nHeight := calcTreeHeight txids.length
    let (vHash, vBits) :=
      traverseAndBuildGeneric compress default txids.length nHeight 0 txids vMatch
    (UInt32.ofNat txids.length, vHash, vBits)

/-- Concrete Bitcoin `CPartialMerkleTree(vTxid, vMatch)` constructor
    (`src/merkleblock.cpp:139-151`). -/
def buildPartialMerkleTree (txids : List Hash256) (vMatch : List Bool) : PartialMerkleTree :=
  let (nTransactions, vHash, vBits) :=
    buildPartialMerkleTreeGeneric merkleCompress zeroHash txids vMatch
  { nTransactions, vHash, vBits }

/-! ### Tree extraction (`TraverseAndExtract` & `ExtractMatches`, `src/merkleblock.cpp:101-186`) -/

/-- Mutable traversal state threaded through `TraverseAndExtract`. -/
structure ExtractState (α : Type) where
  nBitsUsed : Nat
  nHashUsed : Nat
  matched : List α
  indices : List Nat
  bad : Bool
  deriving DecidableEq, Repr

/-- Generic depth-first extraction matching `CPartialMerkleTree::TraverseAndExtract`
    (`src/merkleblock.cpp:101-137`) line-for-line, including the CVE-2012-2459 `right == left`
    check (`src/merkleblock.cpp:126-130`). -/
def traverseAndExtractGeneric {α : Type} [BEq α] (compress : α → α → α) (default : α)
    (nTransactions : Nat) (vHash : List α) (vBits : List Bool) :
    Nat → Nat → ExtractState α → α × ExtractState α
  | height, pos, st =>
    if st.nBitsUsed ≥ vBits.length then
      (default, { st with bad := true })
    else
      let fParentOfMatch := vBits.getD st.nBitsUsed false
      let st := { st with nBitsUsed := st.nBitsUsed + 1 }
      match height with
      | 0 =>
        if st.nHashUsed ≥ vHash.length then
          (default, { st with bad := true })
        else
          let hash := vHash.getD st.nHashUsed default
          let st := { st with nHashUsed := st.nHashUsed + 1 }
          let st :=
            if fParentOfMatch then
              { st with matched := st.matched ++ [hash], indices := st.indices ++ [pos] }
            else
              st
          (hash, st)
      | h + 1 =>
        if !fParentOfMatch then
          if st.nHashUsed ≥ vHash.length then
            (default, { st with bad := true })
          else
            let hash := vHash.getD st.nHashUsed default
            (hash, { st with nHashUsed := st.nHashUsed + 1 })
        else
          let (left, st) :=
            traverseAndExtractGeneric compress default nTransactions vHash vBits h (pos * 2) st
          if pos * 2 + 1 < calcTreeWidth nTransactions h then
            let (right, st) :=
              traverseAndExtractGeneric compress default nTransactions vHash vBits h (pos * 2 + 1) st
            let st := if right == left then { st with bad := true } else st
            (compress left right, st)
          else
            (compress left left, st)

/-- Generic `CPartialMerkleTree::ExtractMatches` (`src/merkleblock.cpp:155-186`) matching
    Bitcoin Core `90895b370b` line-for-line:
    1. Rejects `nTransactions == 0`
    2. Rejects `nTransactions > MAX_PMT_TXS` (`MAX_BLOCK_WEIGHT / MIN_TRANSACTION_WEIGHT = 16666`)
    3. Rejects `vHash.length > nTransactions`
    4. Rejects `vBits.length < vHash.length`
    5. Runs `traverseAndExtractGeneric` from `(calcTreeHeight nTransactions, 0)`
    6. Rejects `st.bad == true` (bit/hash overflow or CVE-2012-2459 `right == left`)
    7. Rejects `ceilDiv8 st.nBitsUsed != ceilDiv8 vBits.length` (`CeilDiv(nBitsUsed, 8u) != CeilDiv(vBits.size(), 8u)`)
       (Note: Bitcoin Core `90895b370b` checks byte-count equality via `CeilDiv` and does NOT
       inspect unused padding bit values in the final byte.)
    8. Rejects `st.nHashUsed != vHash.length`
    Returns `some (merkleRoot, matchedTxids, matchedIndices)` on success, or `none` on failure. -/
def extractMatchesGeneric {α : Type} [BEq α] (compress : α → α → α) (default : α)
    (nTransactions : Nat) (vHash : List α) (vBits : List Bool) :
    Option (α × List α × List Nat) :=
  if nTransactions == 0 then none
  else if nTransactions > MAX_PMT_TXS then none
  else if vHash.length > nTransactions then none
  else if vBits.length < vHash.length then none
  else
    let nHeight := calcTreeHeight nTransactions
    let initSt : ExtractState α := ⟨0, 0, [], [], false⟩
    let (root, st) :=
      traverseAndExtractGeneric compress default nTransactions vHash vBits nHeight 0 initSt
    if st.bad then none
    else if ceilDiv8 st.nBitsUsed != ceilDiv8 vBits.length then none
    else if st.nHashUsed != vHash.length then none
    else some (root, st.matched, st.indices)

/-- Concrete Bitcoin Core `CPartialMerkleTree::ExtractMatches` (`src/merkleblock.cpp:155-186`).
    Returns `some (merkleRoot, matchedTxids, matchedIndices)` on success, or `none` on failure. -/
def extractMatches (pmt : PartialMerkleTree) :
    Option (Hash256 × List Hash256 × List Nat) :=
  extractMatchesGeneric merkleCompress zeroHash pmt.nTransactions.toNat pmt.vHash pmt.vBits

/-! ### Basic rejection lemmas matching `src/merkleblock.cpp:158-168` -/

theorem extractMatches_rejects_zero (pmt : PartialMerkleTree)
    (h : pmt.nTransactions = 0) : extractMatches pmt = none := by
  simp [extractMatches, extractMatchesGeneric, h]

theorem extractMatches_rejects_gt_max (pmt : PartialMerkleTree)
    (h : pmt.nTransactions.toNat > MAX_PMT_TXS) : extractMatches pmt = none := by
  unfold extractMatches extractMatchesGeneric
  have hne : (pmt.nTransactions.toNat == 0) = false := by
    simp only [beq_eq_false_iff_ne]
    unfold MAX_PMT_TXS MAX_BLOCK_WEIGHT MIN_TRANSACTION_WEIGHT WITNESS_SCALE_FACTOR at h
    omega
  simp [hne, h]

theorem extractMatches_rejects_too_many_hashes (pmt : PartialMerkleTree)
    (h : pmt.vHash.length > pmt.nTransactions.toNat) : extractMatches pmt = none := by
  unfold extractMatches extractMatchesGeneric
  split
  · rfl
  · split
    · rfl
    · rfl

theorem extractMatches_rejects_too_few_bits (pmt : PartialMerkleTree)
    (h : pmt.vBits.length < pmt.vHash.length) : extractMatches pmt = none := by
  unfold extractMatches extractMatchesGeneric
  split
  · rfl
  · split
    · rfl
    · split
      · rfl
      · rfl

end MerkleBlock
