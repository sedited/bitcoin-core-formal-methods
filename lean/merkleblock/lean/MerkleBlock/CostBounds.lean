import MerkleBlock.Types
import MerkleBlock.Bits
import MerkleBlock.Tree
import ConsensusSer

namespace MerkleBlock

open Bytes
open Common.CompactSize

/-! # BIP 37 `CPartialMerkleTree` & `CMerkleBlock` Cost & Wire-Size Ceilings

Formal worst-case bounds on tree height, visited nodes, packed bit-vector size,
SHA256d pair-compression count, and serialized wire size for Bitcoin Core's
`CPartialMerkleTree` and `CMerkleBlock` (`src/merkleblock.{h,cpp}`). -/

/-! ### Exported Cost-Bound Constants (`lean-cost-bounds-v1`) -/

/-- Maximum transaction count accepted by `CPartialMerkleTree::ExtractMatches`
    (`MAX_BLOCK_WEIGHT / MIN_TRANSACTION_WEIGHT = 4000000 / 240 = 16666`). -/
def PMT_MAX_TXS : Nat := MAX_PMT_TXS

/-- Maximum Merkle tree height for `n ≤ PMT_MAX_TXS`: `⌈log₂ 16666⌉ = 15`. -/
def PMT_MAX_TREE_HEIGHT : Nat := 15

/-- Maximum total nodes (leaves + internal nodes) in a Merkle tree with `n ≤ 16666` leaves:
    `∑_{h=0}^{15} calcTreeWidth 16666 h = 33341`. -/
def PMT_MAX_TREE_NODES : Nat := 33341

/-- Maximum packed bit-vector byte length for a valid PMT traversal:
    `ceilDiv8 33341 = 4168` bytes. -/
def PMT_MAX_BIT_BYTES : Nat := 4168

/-- Maximum internal Merkle nodes (= worst-case SHA256d pair compressions in `ExtractMatches`)
    at `n = 16666`: `33341 - 16666 = 16675`. -/
def PMT_MAX_COMPRESSIONS : Nat := 16675

/-- Maximum serialized wire size of a valid `CPartialMerkleTree`:
    `4 (nTransactions) + 3 (CompactSize |vHash|) + 32 * 16666 (vHash) + 3 (CompactSize |vBytes|) + 4168 (vBytes) = 537490` bytes. -/
def PMT_MAX_WIRE_BYTES : Nat := 537490

/-- Maximum serialized wire size of a valid `CMerkleBlock`:
    `80 (CBlockHeader) + 537490 (CPartialMerkleTree) = 537570` bytes. -/
def MERKLE_BLOCK_MAX_WIRE_BYTES : Nat := 537570

theorem PMT_MAX_TXS_eq : PMT_MAX_TXS = 16666 := rfl
theorem PMT_MAX_TREE_HEIGHT_eq : PMT_MAX_TREE_HEIGHT = 15 := rfl
theorem PMT_MAX_TREE_NODES_eq : PMT_MAX_TREE_NODES = 33341 := rfl
theorem PMT_MAX_BIT_BYTES_eq : PMT_MAX_BIT_BYTES = 4168 := rfl
theorem PMT_MAX_COMPRESSIONS_eq : PMT_MAX_COMPRESSIONS = 16675 := rfl
theorem PMT_MAX_WIRE_BYTES_eq : PMT_MAX_WIRE_BYTES = 537490 := rfl
theorem MERKLE_BLOCK_MAX_WIRE_BYTES_eq : MERKLE_BLOCK_MAX_WIRE_BYTES = 537570 := rfl

theorem PMT_MAX_WIRE_BYTES_lt_540kb : PMT_MAX_WIRE_BYTES < 540000 := by decide
theorem PMT_MAX_WIRE_BYTES_lt_MAX_SIZE : PMT_MAX_WIRE_BYTES < MAX_SIZE := by decide
theorem MERKLE_BLOCK_MAX_WIRE_BYTES_lt_MAX_SIZE : MERKLE_BLOCK_MAX_WIRE_BYTES < MAX_SIZE := by decide

/-! ### Tree Height Ceiling -/

/-- For any valid PMT transaction count (`n ≤ MAX_PMT_TXS = 16666`), tree height is at most 15. -/
theorem pmt_tree_height_le_15 (n : Nat) (hn : n ≤ MAX_PMT_TXS) :
    calcTreeHeight n ≤ PMT_MAX_TREE_HEIGHT :=
  calcTreeHeight_le_15 n hn

theorem calcTreeWidth_mono {n₁ n₂ : Nat} (h : Nat) (hle : n₁ ≤ n₂) :
    calcTreeWidth n₁ h ≤ calcTreeWidth n₂ h := by
  rw [calcTreeWidth_eq_div, calcTreeWidth_eq_div]
  exact Nat.div_le_div_right (by omega)

theorem calcTreeHeight_mono {n₁ n₂ : Nat} (hle : n₁ ≤ n₂) :
    calcTreeHeight n₁ ≤ calcTreeHeight n₂ := by
  apply calcTreeHeight_le_of_le_pow
  have h2 := (calcTreeWidth_le_one_iff n₂ (calcTreeHeight n₂)).mp (calcTreeHeight_spec n₂)
  omega

theorem calcTreeHeight_le_self (n : Nat) : calcTreeHeight n ≤ n :=
  calcTreeHeight_le_of_le_pow n n (Nat.le_of_lt Nat.lt_two_pow_self)

theorem calcTreeWidth_at_height (n : Nat) (hn : n ≥ 1) :
    calcTreeWidth n (calcTreeHeight n) = 1 := by
  have hlo := calcTreeWidth_pos n (calcTreeHeight n) (by omega)
  have hhi := calcTreeHeight_spec n
  omega

theorem calcTreeHeight_max_pmt_txs : calcTreeHeight MAX_PMT_TXS = 15 := by
  have hle : calcTreeHeight MAX_PMT_TXS ≤ 15 := calcTreeHeight_le_15 MAX_PMT_TXS (Nat.le_refl _)
  have hpow : MAX_PMT_TXS ≤ 2 ^ calcTreeHeight MAX_PMT_TXS :=
    (calcTreeWidth_le_one_iff MAX_PMT_TXS (calcTreeHeight MAX_PMT_TXS)).mp
      (calcTreeHeight_spec MAX_PMT_TXS)
  have hge : 15 ≤ calcTreeHeight MAX_PMT_TXS := by
    by_cases hlt : calcTreeHeight MAX_PMT_TXS ≤ 14
    · have h2 : 2 ^ calcTreeHeight MAX_PMT_TXS ≤ 2 ^ 14 :=
        Nat.pow_le_pow_right (by omega) hlt
      have hval : MAX_PMT_TXS = 16666 := rfl
      omega
    · omega
  omega

/-! ### Finite Range Sum Helpers -/

private def sumRange (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => sumRange f k + f k

private theorem sumRange_congr {f g : Nat → Nat} {k : Nat}
    (h : ∀ i, i < k → f i = g i) : sumRange f k = sumRange g k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [sumRange]
    rw [ih (fun i hi => h i (by omega)), h k (by omega)]

private theorem sumRange_const_one (k : Nat) : sumRange (fun _ => 1) k = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [sumRange, ih]

private theorem sumRange_add (f g : Nat → Nat) (k : Nat) :
    sumRange (fun i => f i + g i) k = sumRange f k + sumRange g k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [sumRange, ih]
    omega

private theorem sumRange_pairs_even (f : Nat → Nat) (k : Nat) :
    sumRange (fun p => f (p * 2) + f (p * 2 + 1)) k = sumRange f (2 * k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have h2 : 2 * (k + 1) = 2 * k + 1 + 1 := by omega
    rw [h2]
    simp only [sumRange, ih]
    have hk : k * 2 = 2 * k := by omega
    rw [hk]
    omega

private theorem sumRange_pairs (f : Nat → Nat) (w : Nat) :
    sumRange (fun p => f (p * 2) + if p * 2 + 1 < w then f (p * 2 + 1) else 0) ((w + 1) / 2) =
      sumRange f w := by
  by_cases heven : w % 2 = 0
  · have hw : w = 2 * (w / 2) := by omega
    have hdiv : (w + 1) / 2 = w / 2 := by omega
    rw [hdiv]
    have hcongr :
        sumRange (fun p => f (p * 2) + if p * 2 + 1 < w then f (p * 2 + 1) else 0) (w / 2) =
          sumRange (fun p => f (p * 2) + f (p * 2 + 1)) (w / 2) := by
      apply sumRange_congr
      intro p hp
      have hlt : p * 2 + 1 < w := by omega
      simp [hlt]
    rw [hcongr, sumRange_pairs_even, ← hw]
  · have hw : w = 2 * (w / 2) + 1 := by omega
    have hdiv : (w + 1) / 2 = w / 2 + 1 := by omega
    rw [hdiv, sumRange]
    have hcongr :
        sumRange (fun p => f (p * 2) + if p * 2 + 1 < w then f (p * 2 + 1) else 0) (w / 2) =
          sumRange (fun p => f (p * 2) + f (p * 2 + 1)) (w / 2) := by
      apply sumRange_congr
      intro p hp
      have hlt : p * 2 + 1 < w := by omega
      simp [hlt]
    rw [hcongr, sumRange_pairs_even]
    have hmul : w / 2 * 2 = 2 * (w / 2) := by omega
    rw [hmul]
    have hnotlt : ¬ (2 * (w / 2) + 1 < w) := by omega
    simp only [hnotlt, ↓reduceIte, Nat.add_zero]
    have hsum : sumRange f (2 * (w / 2)) + f (2 * (w / 2)) = sumRange f (2 * (w / 2) + 1) := rfl
    rw [hsum, ← hw]

/-! ### Subtree & Total Tree Node / Internal-Node / Leaf Counts -/

/-- Exact number of nodes in the full Merkle subtree rooted at `(height, pos)`,
    mirroring the recursion structure of `traverseAndBuildGeneric` and
    `traverseAndExtractGeneric`. -/
def subtreeNodeCount (n : Nat) : Nat → Nat → Nat
  | 0, _ => 1
  | h + 1, pos =>
    1 + subtreeNodeCount n h (pos * 2) +
      if pos * 2 + 1 < calcTreeWidth n h then
        subtreeNodeCount n h (pos * 2 + 1)
      else
        0

/-- Exact number of internal nodes (`height ≥ 1`) in the Merkle subtree rooted at `(height, pos)`.
    Each internal node performs at most one SHA256d pair compression during extraction. -/
def subtreeInternalCount (n : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | h + 1, pos =>
    1 + subtreeInternalCount n h (pos * 2) +
      if pos * 2 + 1 < calcTreeWidth n h then
        subtreeInternalCount n h (pos * 2 + 1)
      else
        0

/-- Exact number of leaves (`height = 0`) in the Merkle subtree rooted at `(height, pos)`. -/
def subtreeLeafCount (n : Nat) : Nat → Nat → Nat
  | 0, _ => 1
  | h + 1, pos =>
    subtreeLeafCount n h (pos * 2) +
      if pos * 2 + 1 < calcTreeWidth n h then
        subtreeLeafCount n h (pos * 2 + 1)
      else
        0

theorem subtreeLeafCount_pos (n : Nat) : ∀ (h pos : Nat), subtreeLeafCount n h pos ≥ 1
  | 0, _ => Nat.le_refl 1
  | h + 1, pos => by
    simp only [subtreeLeafCount]
    have ih := subtreeLeafCount_pos n h (pos * 2)
    omega

theorem subtreeNodeCount_eq_leaf_add_internal (n : Nat) :
    ∀ (h pos : Nat), subtreeNodeCount n h pos = subtreeLeafCount n h pos + subtreeInternalCount n h pos
  | 0, _ => rfl
  | h + 1, pos => by
    simp only [subtreeNodeCount, subtreeLeafCount, subtreeInternalCount]
    have ihL := subtreeNodeCount_eq_leaf_add_internal n h (pos * 2)
    split
    · have ihR := subtreeNodeCount_eq_leaf_add_internal n h (pos * 2 + 1)
      omega
    · omega

/-- Sum of level widths `∑_{k=0}^{h} calcTreeWidth n k`. -/
def treeNodesUpTo (n : Nat) : Nat → Nat
  | 0 => calcTreeWidth n 0
  | h + 1 => treeNodesUpTo n h + calcTreeWidth n (h + 1)

/-- Total number of nodes (leaves + internal nodes) in a binary Merkle tree with `n` leaves:
    `∑_{h=0}^{calcTreeHeight n} calcTreeWidth n h`. -/
def totalTreeNodes (n : Nat) : Nat :=
  treeNodesUpTo n (calcTreeHeight n)

/-- Sum of internal level widths `∑_{k=1}^{h} calcTreeWidth n k`. -/
def internalTreeNodesUpTo (n : Nat) : Nat → Nat
  | 0 => 0
  | h + 1 => internalTreeNodesUpTo n h + calcTreeWidth n (h + 1)

/-- Total number of internal nodes (`height ≥ 1`) in a binary Merkle tree with `n` leaves:
    `∑_{h=1}^{calcTreeHeight n} calcTreeWidth n h`. -/
def internalTreeNodes (n : Nat) : Nat :=
  internalTreeNodesUpTo n (calcTreeHeight n)

theorem treeNodesUpTo_eq_add_internal (n : Nat) :
    ∀ (h : Nat), treeNodesUpTo n h = n + internalTreeNodesUpTo n h
  | 0 => by simp [treeNodesUpTo, internalTreeNodesUpTo, calcTreeWidth_zero_height]
  | h + 1 => by
    simp only [treeNodesUpTo, internalTreeNodesUpTo, treeNodesUpTo_eq_add_internal n h]
    omega

theorem totalTreeNodes_eq_add_internal (n : Nat) :
    totalTreeNodes n = n + internalTreeNodes n :=
  treeNodesUpTo_eq_add_internal n (calcTreeHeight n)

theorem internalTreeNodes_eq_sub (n : Nat) :
    internalTreeNodes n = totalTreeNodes n - n := by
  have h := totalTreeNodes_eq_add_internal n
  omega

private theorem sumRange_subtreeNodeCount (n : Nat) :
    ∀ (h : Nat), sumRange (subtreeNodeCount n h) (calcTreeWidth n h) = treeNodesUpTo n h
  | 0 => by
    simp only [subtreeNodeCount, treeNodesUpTo]
    exact sumRange_const_one (calcTreeWidth n 0)
  | h + 1 => by
    have hcongr :
        sumRange (subtreeNodeCount n (h + 1)) (calcTreeWidth n (h + 1)) =
          sumRange (fun p => 1 + (subtreeNodeCount n h (p * 2) +
            if p * 2 + 1 < calcTreeWidth n h then subtreeNodeCount n h (p * 2 + 1) else 0))
            (calcTreeWidth n (h + 1)) :=
      sumRange_congr (fun p _ => by simp only [subtreeNodeCount]; omega)
    rw [hcongr, sumRange_add, sumRange_const_one, calcTreeWidth_succ, sumRange_pairs,
      sumRange_subtreeNodeCount n h]
    simp only [treeNodesUpTo, calcTreeWidth_succ]
    omega

private theorem sumRange_subtreeInternalCount (n : Nat) :
    ∀ (h : Nat), sumRange (subtreeInternalCount n h) (calcTreeWidth n h) = internalTreeNodesUpTo n h
  | 0 => by
    have hz : ∀ k, sumRange (fun _ => 0) k = 0 := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih => simp [sumRange, ih]
    simp only [subtreeInternalCount, internalTreeNodesUpTo]
    exact hz (calcTreeWidth n 0)
  | h + 1 => by
    have hcongr :
        sumRange (subtreeInternalCount n (h + 1)) (calcTreeWidth n (h + 1)) =
          sumRange (fun p => 1 + (subtreeInternalCount n h (p * 2) +
            if p * 2 + 1 < calcTreeWidth n h then subtreeInternalCount n h (p * 2 + 1) else 0))
            (calcTreeWidth n (h + 1)) :=
      sumRange_congr (fun p _ => by simp only [subtreeInternalCount]; omega)
    rw [hcongr, sumRange_add, sumRange_const_one, calcTreeWidth_succ, sumRange_pairs,
      sumRange_subtreeInternalCount n h]
    simp only [internalTreeNodesUpTo, calcTreeWidth_succ]
    omega

private theorem sumRange_subtreeLeafCount (n : Nat) :
    ∀ (h : Nat), sumRange (subtreeLeafCount n h) (calcTreeWidth n h) = n
  | 0 => by
    simp only [subtreeLeafCount, sumRange_const_one, calcTreeWidth_zero_height]
  | h + 1 => by
    rw [calcTreeWidth_succ]
    have heq :
        sumRange (subtreeLeafCount n (h + 1)) ((calcTreeWidth n h + 1) / 2) =
          sumRange (fun p => subtreeLeafCount n h (p * 2) +
            if p * 2 + 1 < calcTreeWidth n h then subtreeLeafCount n h (p * 2 + 1) else 0)
            ((calcTreeWidth n h + 1) / 2) := rfl
    rw [heq, sumRange_pairs, sumRange_subtreeLeafCount n h]

/-- At the root `(calcTreeHeight n, 0)` of any non-empty Merkle tree (`n ≥ 1`),
    `subtreeNodeCount` equals `totalTreeNodes n` exactly. -/
theorem subtreeNodeCount_root_eq_totalTreeNodes (n : Nat) (hn : n ≥ 1) :
    subtreeNodeCount n (calcTreeHeight n) 0 = totalTreeNodes n := by
  have hsum := sumRange_subtreeNodeCount n (calcTreeHeight n)
  rw [calcTreeWidth_at_height n hn] at hsum
  simpa [sumRange, totalTreeNodes] using hsum

/-- At the root `(calcTreeHeight n, 0)` of any non-empty Merkle tree (`n ≥ 1`),
    `subtreeInternalCount` equals `internalTreeNodes n` (`= totalTreeNodes n - n`) exactly. -/
theorem subtreeInternalCount_root_eq_internalTreeNodes (n : Nat) (hn : n ≥ 1) :
    subtreeInternalCount n (calcTreeHeight n) 0 = internalTreeNodes n := by
  have hsum := sumRange_subtreeInternalCount n (calcTreeHeight n)
  rw [calcTreeWidth_at_height n hn] at hsum
  simpa [sumRange, internalTreeNodes] using hsum

/-- At the root `(calcTreeHeight n, 0)` of any non-empty Merkle tree (`n ≥ 1`),
    `subtreeLeafCount` equals `n` exactly. -/
theorem subtreeLeafCount_root_eq (n : Nat) (hn : n ≥ 1) :
    subtreeLeafCount n (calcTreeHeight n) 0 = n := by
  have hsum := sumRange_subtreeLeafCount n (calcTreeHeight n)
  rw [calcTreeWidth_at_height n hn] at hsum
  simpa [sumRange] using hsum

/-! ### Closed-Form & Mainnet Node-Count Ceilings -/

/-- Tight level-sum invariant: `treeNodesUpTo n h + calcTreeWidth n h ≤ 2 * n + h`. -/
theorem treeNodesUpTo_add_width_le (n : Nat) :
    ∀ (h : Nat), treeNodesUpTo n h + calcTreeWidth n h ≤ 2 * n + h
  | 0 => by
    simp only [treeNodesUpTo, calcTreeWidth_zero_height]
    omega
  | h + 1 => by
    have ih := treeNodesUpTo_add_width_le n h
    have hsucc := calcTreeWidth_succ n h
    simp only [treeNodesUpTo]
    omega

/-- Exact closed-form upper bound on total Merkle tree nodes:
    `totalTreeNodes n ≤ 2 * n + calcTreeHeight n`. -/
theorem totalTreeNodes_le_two_mul_add_height (n : Nat) :
    totalTreeNodes n ≤ 2 * n + calcTreeHeight n := by
  have h := treeNodesUpTo_add_width_le n (calcTreeHeight n)
  unfold totalTreeNodes
  omega

/-- Universal linear upper bound on total Merkle tree nodes: `totalTreeNodes n ≤ 3 * n`. -/
theorem totalTreeNodes_le_three_mul (n : Nat) :
    totalTreeNodes n ≤ 3 * n := by
  have h1 := totalTreeNodes_le_two_mul_add_height n
  have h2 := calcTreeHeight_le_self n
  omega

/-- Closed-form upper bound on internal Merkle nodes:
    `internalTreeNodes n ≤ n + calcTreeHeight n`. -/
theorem internalTreeNodes_le_add_height (n : Nat) :
    internalTreeNodes n ≤ n + calcTreeHeight n := by
  have h1 := totalTreeNodes_le_two_mul_add_height n
  have h2 := totalTreeNodes_eq_add_internal n
  omega

private theorem treeNodesUpTo_mono_n {n₁ n₂ : Nat} (hle : n₁ ≤ n₂) :
    ∀ (h : Nat), treeNodesUpTo n₁ h ≤ treeNodesUpTo n₂ h
  | 0 => calcTreeWidth_mono 0 hle
  | h + 1 => by
    simp only [treeNodesUpTo]
    have ih := treeNodesUpTo_mono_n hle h
    have hw := calcTreeWidth_mono (h + 1) hle
    omega

private theorem treeNodesUpTo_mono_h (n : Nat) {h₁ h₂ : Nat} (hle : h₁ ≤ h₂) :
    treeNodesUpTo n h₁ ≤ treeNodesUpTo n h₂ := by
  induction h₂ with
  | zero =>
    have h0 : h₁ = 0 := by omega
    subst h0
    exact Nat.le_refl _
  | succ h₂ ih =>
    by_cases heq : h₁ = h₂ + 1
    · subst heq; exact Nat.le_refl _
    · have ih' := ih (by omega)
      simp only [treeNodesUpTo]
      omega

theorem totalTreeNodes_mono {n₁ n₂ : Nat} (hle : n₁ ≤ n₂) :
    totalTreeNodes n₁ ≤ totalTreeNodes n₂ := by
  unfold totalTreeNodes
  exact Nat.le_trans (treeNodesUpTo_mono_n hle (calcTreeHeight n₁))
    (treeNodesUpTo_mono_h n₂ (calcTreeHeight_mono hle))

private theorem internalTreeNodesUpTo_mono_n {n₁ n₂ : Nat} (hle : n₁ ≤ n₂) :
    ∀ (h : Nat), internalTreeNodesUpTo n₁ h ≤ internalTreeNodesUpTo n₂ h
  | 0 => Nat.le_refl 0
  | h + 1 => by
    simp only [internalTreeNodesUpTo]
    have ih := internalTreeNodesUpTo_mono_n hle h
    have hw := calcTreeWidth_mono (h + 1) hle
    omega

private theorem internalTreeNodesUpTo_mono_h (n : Nat) {h₁ h₂ : Nat} (hle : h₁ ≤ h₂) :
    internalTreeNodesUpTo n h₁ ≤ internalTreeNodesUpTo n h₂ := by
  induction h₂ with
  | zero =>
    have h0 : h₁ = 0 := by omega
    subst h0
    exact Nat.le_refl _
  | succ h₂ ih =>
    by_cases heq : h₁ = h₂ + 1
    · subst heq; exact Nat.le_refl _
    · have ih' := ih (by omega)
      simp only [internalTreeNodesUpTo]
      omega

theorem internalTreeNodes_mono {n₁ n₂ : Nat} (hle : n₁ ≤ n₂) :
    internalTreeNodes n₁ ≤ internalTreeNodes n₂ := by
  unfold internalTreeNodes
  exact Nat.le_trans (internalTreeNodesUpTo_mono_n hle (calcTreeHeight n₁))
    (internalTreeNodesUpTo_mono_h n₂ (calcTreeHeight_mono hle))

theorem totalTreeNodes_max_pmt_txs : totalTreeNodes MAX_PMT_TXS = PMT_MAX_TREE_NODES := by
  unfold totalTreeNodes
  rw [calcTreeHeight_max_pmt_txs]
  decide

theorem internalTreeNodes_max_pmt_txs : internalTreeNodes MAX_PMT_TXS = PMT_MAX_COMPRESSIONS := by
  unfold internalTreeNodes
  rw [calcTreeHeight_max_pmt_txs]
  decide

/-- Mainnet 4M WU ceiling on total Merkle tree nodes: for any `n ≤ MAX_PMT_TXS` (`16666`),
    `totalTreeNodes n ≤ 33341`. -/
theorem totalTreeNodes_mainnet_le (n : Nat) (hn : n ≤ MAX_PMT_TXS) :
    totalTreeNodes n ≤ PMT_MAX_TREE_NODES := by
  rw [← totalTreeNodes_max_pmt_txs]
  exact totalTreeNodes_mono hn

theorem ceilDiv8_mono {a b : Nat} (h : a ≤ b) : ceilDiv8 a ≤ ceilDiv8 b := by
  unfold ceilDiv8
  omega

/-- Mainnet 4M WU ceiling on packed `vBits` byte length: for any `n ≤ MAX_PMT_TXS` (`16666`),
    `ceilDiv8 (totalTreeNodes n) ≤ 4168`. -/
theorem totalTreeNodes_bitBytes_mainnet_le (n : Nat) (hn : n ≤ MAX_PMT_TXS) :
    ceilDiv8 (totalTreeNodes n) ≤ PMT_MAX_BIT_BYTES := by
  have h1 := ceilDiv8_mono (totalTreeNodes_mainnet_le n hn)
  have h2 : ceilDiv8 PMT_MAX_TREE_NODES = PMT_MAX_BIT_BYTES := by decide
  omega

/-- Mainnet 4M WU ceiling on internal Merkle nodes (`totalTreeNodes n - n`):
    for any `n ≤ MAX_PMT_TXS` (`16666`), `internalTreeNodes n ≤ 16675`. -/
theorem internalTreeNodes_mainnet_le (n : Nat) (hn : n ≤ MAX_PMT_TXS) :
    internalTreeNodes n ≤ PMT_MAX_COMPRESSIONS := by
  rw [← internalTreeNodes_max_pmt_txs]
  exact internalTreeNodes_mono hn

theorem totalTreeNodes_sub_mainnet_le (n : Nat) (hn : n ≤ MAX_PMT_TXS) :
    totalTreeNodes n - n ≤ PMT_MAX_COMPRESSIONS := by
  rw [← internalTreeNodes_eq_sub]
  exact internalTreeNodes_mainnet_le n hn

/-! ### Traversal Node, Bit, and Hash Bounds (`TraverseAndBuild` & `TraverseAndExtract`) -/

/-- Structural bounds on `traverseAndBuildGeneric`:
    emitted hashes are bounded by `subtreeLeafCount` and emitted bits by `subtreeNodeCount`. -/
theorem traverseAndBuildGeneric_bounds {α : Type} (compress : α → α → α) (default : α)
    (n : Nat) :
    ∀ (h pos : Nat) (vTxid : List α) (vMatch : List Bool),
      (traverseAndBuildGeneric compress default n h pos vTxid vMatch).1.length ≤
        subtreeLeafCount n h pos ∧
      (traverseAndBuildGeneric compress default n h pos vTxid vMatch).2.length ≤
        subtreeNodeCount n h pos
  | 0, pos, vTxid, vMatch => by
    simp [traverseAndBuildGeneric, subtreeLeafCount, subtreeNodeCount]
  | h + 1, pos, vTxid, vMatch => by
    unfold traverseAndBuildGeneric
    dsimp only
    split
    · have hleaf := subtreeLeafCount_pos n (h + 1) pos
      simp only [List.length_singleton, subtreeNodeCount]
      exact ⟨hleaf, by omega⟩
    · have ihL := traverseAndBuildGeneric_bounds compress default n h (pos * 2) vTxid vMatch
      rcases hL : traverseAndBuildGeneric compress default n h (pos * 2) vTxid vMatch with ⟨leftH, leftB⟩
      rw [hL] at ihL
      dsimp only at ihL ⊢
      split
      · next hRlt =>
        have ihR := traverseAndBuildGeneric_bounds compress default n h (pos * 2 + 1) vTxid vMatch
        rcases hR : traverseAndBuildGeneric compress default n h (pos * 2 + 1) vTxid vMatch with ⟨rightH, rightB⟩
        rw [hR] at ihR
        dsimp only at ihR ⊢
        simp only [List.length_append, List.length_cons, subtreeLeafCount, subtreeNodeCount, hRlt,
          ↓reduceIte]
        omega
      · next hRnot =>
        simp only [List.length_cons, subtreeLeafCount, subtreeNodeCount, hRnot, ↓reduceIte,
          Nat.add_zero]
        omega

/-- Any built `PartialMerkleTree` satisfies `vHash.length ≤ txids.length` and
    `vBits.length ≤ totalTreeNodes txids.length`. -/
theorem buildPartialMerkleTree_bounds (txids : List Hash256) (vMatch : List Bool) :
    (buildPartialMerkleTree txids vMatch).vHash.length ≤ txids.length ∧
    (buildPartialMerkleTree txids vMatch).vBits.length ≤ totalTreeNodes txids.length := by
  unfold buildPartialMerkleTree buildPartialMerkleTreeGeneric
  cases h : txids.isEmpty with
  | true =>
    simp
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hpos : txids.length ≥ 1 := by
      cases txids with
      | nil => simp at h
      | cons _ _ => simp
    have hb := traverseAndBuildGeneric_bounds merkleCompress zeroHash txids.length
      (calcTreeHeight txids.length) 0 txids vMatch
    rcases ht : traverseAndBuildGeneric merkleCompress zeroHash txids.length
        (calcTreeHeight txids.length) 0 txids vMatch with ⟨vH, vB⟩
    rw [ht] at hb
    dsimp only at hb ⊢
    rw [subtreeLeafCount_root_eq txids.length hpos,
      subtreeNodeCount_root_eq_totalTreeNodes txids.length hpos] at hb
    exact hb

/-- Structural bounds on `traverseAndExtractGeneric`:
    bits consumed increase by at most `subtreeNodeCount`, and hashes / matches consumed
    increase by at most `subtreeLeafCount`. -/
theorem traverseAndExtractGeneric_bounds {α : Type} [BEq α] (compress : α → α → α) (default : α)
    (n : Nat) (vHash : List α) (vBits : List Bool) :
    ∀ (h pos : Nat) (st : ExtractState α),
      let st' := (traverseAndExtractGeneric compress default n vHash vBits h pos st).2
      st.nBitsUsed ≤ st'.nBitsUsed ∧
      st'.nBitsUsed ≤ st.nBitsUsed + subtreeNodeCount n h pos ∧
      st.nHashUsed ≤ st'.nHashUsed ∧
      st'.nHashUsed ≤ st.nHashUsed + subtreeLeafCount n h pos ∧
      st.matched.length ≤ st'.matched.length ∧
      st'.matched.length ≤ st.matched.length + subtreeLeafCount n h pos
  | 0, pos, st => by
    unfold traverseAndExtractGeneric
    simp only [subtreeNodeCount, subtreeLeafCount]
    split
    · simp only; omega
    · split
      · simp only; omega
      · split <;> simp <;> omega
  | h + 1, pos, st => by
    unfold traverseAndExtractGeneric
    split
    · simp only; omega
    · dsimp only
      split
      · split
        · have hleaf := subtreeLeafCount_pos n (h + 1) pos
          simp only [subtreeNodeCount]
          omega
        · have hleaf := subtreeLeafCount_pos n (h + 1) pos
          simp only [subtreeNodeCount]
          omega
      · let st1 : ExtractState α := { st with nBitsUsed := st.nBitsUsed + 1 }
        have ihL := traverseAndExtractGeneric_bounds compress default n vHash vBits h (pos * 2) st1
        rcases hL : traverseAndExtractGeneric compress default n vHash vBits h (pos * 2) st1 with ⟨left, st2⟩
        rw [hL] at ihL
        dsimp only [st1] at ihL
        split
        · next hRlt =>
          have ihR := traverseAndExtractGeneric_bounds compress default n vHash vBits h (pos * 2 + 1) st2
          rcases hR : traverseAndExtractGeneric compress default n vHash vBits h (pos * 2 + 1) st2 with ⟨right, st3⟩
          rw [hR] at ihR
          dsimp only at ihR
          simp only [subtreeNodeCount, subtreeLeafCount, hRlt, ↓reduceIte]
          split
          · dsimp only; omega
          · omega
        · next hRnot =>
          simp only [subtreeNodeCount, subtreeLeafCount, hRnot, ↓reduceIte, Nat.add_zero]
          omega

/-- Total tree nodes visited (bits consumed) by `traverseAndExtractGeneric` starting from the
    root of an `n`-leaf tree (`n ≥ 1`) is bounded by `totalTreeNodes n`, and by `33341` whenever
    `n ≤ MAX_PMT_TXS`. -/
theorem pmt_traversal_nodes_bound {α : Type} [BEq α] (compress : α → α → α) (default : α)
    (n : Nat) (hn : n ≥ 1) (vHash : List α) (vBits : List Bool) :
    (traverseAndExtractGeneric compress default n vHash vBits (calcTreeHeight n) 0
      ⟨0, 0, [], [], false⟩).2.nBitsUsed ≤ totalTreeNodes n ∧
    (n ≤ MAX_PMT_TXS →
      (traverseAndExtractGeneric compress default n vHash vBits (calcTreeHeight n) 0
        ⟨0, 0, [], [], false⟩).2.nBitsUsed ≤ PMT_MAX_TREE_NODES) := by
  have hb := traverseAndExtractGeneric_bounds compress default n vHash vBits
    (calcTreeHeight n) 0 ⟨0, 0, [], [], false⟩
  have hroot := subtreeNodeCount_root_eq_totalTreeNodes n hn
  have hle : (traverseAndExtractGeneric compress default n vHash vBits (calcTreeHeight n) 0
      ⟨0, 0, [], [], false⟩).2.nBitsUsed ≤ totalTreeNodes n := by
    have h2 := hb.2.1
    dsimp only at h2
    omega
  exact ⟨hle, fun hmax => Nat.le_trans hle (totalTreeNodes_mainnet_le n hmax)⟩

/-- Any valid `extractMatches` call guarantees:
    1. `1 ≤ nTransactions ≤ MAX_PMT_TXS` (`16666`),
    2. `vHash.length ≤ nTransactions ≤ 16666`,
    3. `ceilDiv8 vBits.length ≤ ceilDiv8 (totalTreeNodes nTransactions) ≤ 4168`,
    4. `matched.length ≤ nTransactions ≤ 16666`. -/
theorem pmt_extractMatches_bounds (pmt : PartialMerkleTree)
    (root : Hash256) (matched : List Hash256) (indices : List Nat)
    (hok : extractMatches pmt = some (root, matched, indices)) :
    1 ≤ pmt.nTransactions.toNat ∧
    pmt.nTransactions.toNat ≤ PMT_MAX_TXS ∧
    pmt.vHash.length ≤ pmt.nTransactions.toNat ∧
    pmt.vHash.length ≤ PMT_MAX_TXS ∧
    ceilDiv8 pmt.vBits.length ≤ ceilDiv8 (totalTreeNodes pmt.nTransactions.toNat) ∧
    ceilDiv8 pmt.vBits.length ≤ PMT_MAX_BIT_BYTES ∧
    matched.length ≤ pmt.nTransactions.toNat := by
  unfold extractMatches extractMatchesGeneric at hok
  split at hok
  · cases hok
  · next hne0 =>
    split at hok
    · cases hok
    · next hnotgt =>
      split at hok
      · cases hok
      · next hhashle =>
        split at hok
        · cases hok
        · dsimp only at hok
          rcases ht : traverseAndExtractGeneric merkleCompress zeroHash pmt.nTransactions.toNat
              pmt.vHash pmt.vBits (calcTreeHeight pmt.nTransactions.toNat) 0 ⟨0, 0, [], [], false⟩ with
            ⟨r, st⟩
          rw [ht] at hok
          dsimp only at hok
          split at hok
          · cases hok
          · split at hok
            · cases hok
            · next hbitsEq =>
              split at hok
              · cases hok
              · injection hok with hpair
                injection hpair with _ hpair2
                injection hpair2 with hmatched _
                subst hmatched
                have hnPos : 1 ≤ pmt.nTransactions.toNat := by
                  simp only [beq_iff_eq] at hne0
                  omega
                have hnMax : pmt.nTransactions.toNat ≤ PMT_MAX_TXS := by
                  unfold PMT_MAX_TXS
                  omega
                have hvhLe : pmt.vHash.length ≤ pmt.nTransactions.toNat := by omega
                have hvhMax : pmt.vHash.length ≤ PMT_MAX_TXS := Nat.le_trans hvhLe hnMax
                have htrav := traverseAndExtractGeneric_bounds merkleCompress zeroHash
                  pmt.nTransactions.toNat pmt.vHash pmt.vBits (calcTreeHeight pmt.nTransactions.toNat) 0
                  ⟨0, 0, [], [], false⟩
                rw [ht] at htrav
                simp only [List.length_nil, Nat.zero_add] at htrav
                have hbitsUsedLe : st.nBitsUsed ≤ totalTreeNodes pmt.nTransactions.toNat := by
                  have hroot := subtreeNodeCount_root_eq_totalTreeNodes pmt.nTransactions.toNat hnPos
                  omega
                have hbitsBytesEq : ceilDiv8 st.nBitsUsed = ceilDiv8 pmt.vBits.length := by
                  by_cases heq : ceilDiv8 st.nBitsUsed = ceilDiv8 pmt.vBits.length
                  · exact heq
                  · exfalso
                    exact hbitsEq (bne_iff_ne.mpr heq)
                have hceilLe : ceilDiv8 pmt.vBits.length ≤ ceilDiv8 (totalTreeNodes pmt.nTransactions.toNat) := by
                  rw [← hbitsBytesEq]
                  exact ceilDiv8_mono hbitsUsedLe
                have hceilMax : ceilDiv8 pmt.vBits.length ≤ PMT_MAX_BIT_BYTES :=
                  Nat.le_trans hceilLe (totalTreeNodes_bitBytes_mainnet_le pmt.nTransactions.toNat hnMax)
                have hmatchedLe : st.matched.length ≤ pmt.nTransactions.toNat := by
                  have hleaf := subtreeLeafCount_root_eq pmt.nTransactions.toNat hnPos
                  omega
                exact ⟨hnPos, hnMax, hvhLe, hvhMax, hceilLe, hceilMax, hmatchedLe⟩

/-- Any valid `extractMatches` guarantees `pmt.vHash.length ≤ pmt.nTransactions.toNat` and
    `pmt.vHash.length ≤ MAX_PMT_TXS` (`16666`). -/
theorem pmt_vHash_le_nTransactions (pmt : PartialMerkleTree)
    (res : Hash256 × List Hash256 × List Nat)
    (hok : extractMatches pmt = some res) :
    pmt.vHash.length ≤ pmt.nTransactions.toNat ∧ pmt.vHash.length ≤ MAX_PMT_TXS := by
  rcases res with ⟨root, matched, indices⟩
  have hb := pmt_extractMatches_bounds pmt root matched indices hok
  exact ⟨hb.2.2.1, hb.2.2.2.1⟩

/-! ### SHA256d Pair-Compression Count Model & Ceiling (`ExtractMatches`) -/

/-- `traverseAndExtractGeneric` instrumented with its exact SHA256d pair-compression count
    (one `compress` invocation per internal node descended into). -/
def traverseAndExtractWithCompressions {α : Type} [BEq α] (compress : α → α → α) (default : α)
    (nTransactions : Nat) (vHash : List α) (vBits : List Bool) :
    Nat → Nat → ExtractState α → α × ExtractState α × Nat
  | height, pos, st =>
    if st.nBitsUsed ≥ vBits.length then
      (default, { st with bad := true }, 0)
    else
      let fParentOfMatch := vBits.getD st.nBitsUsed false
      let st := { st with nBitsUsed := st.nBitsUsed + 1 }
      match height with
      | 0 =>
        if st.nHashUsed ≥ vHash.length then
          (default, { st with bad := true }, 0)
        else
          let hash := vHash.getD st.nHashUsed default
          let st := { st with nHashUsed := st.nHashUsed + 1 }
          let st :=
            if fParentOfMatch then
              { st with matched := st.matched ++ [hash], indices := st.indices ++ [pos] }
            else
              st
          (hash, st, 0)
      | h + 1 =>
        if !fParentOfMatch then
          if st.nHashUsed ≥ vHash.length then
            (default, { st with bad := true }, 0)
          else
            let hash := vHash.getD st.nHashUsed default
            (hash, { st with nHashUsed := st.nHashUsed + 1 }, 0)
        else
          let (left, st, cLeft) :=
            traverseAndExtractWithCompressions compress default nTransactions vHash vBits h (pos * 2) st
          if pos * 2 + 1 < calcTreeWidth nTransactions h then
            let (right, st, cRight) :=
              traverseAndExtractWithCompressions compress default nTransactions vHash vBits h (pos * 2 + 1) st
            let st := if right == left then { st with bad := true } else st
            (compress left right, st, cLeft + cRight + 1)
          else
            (compress left left, st, cLeft + 1)

/-- `extractMatchesGeneric` instrumented with its exact SHA256d pair-compression count. -/
def extractMatchesWithCompressionsGeneric {α : Type} [BEq α] (compress : α → α → α) (default : α)
    (nTransactions : Nat) (vHash : List α) (vBits : List Bool) :
    Option (α × List α × List Nat) × Nat :=
  if nTransactions == 0 then (none, 0)
  else if nTransactions > MAX_PMT_TXS then (none, 0)
  else if vHash.length > nTransactions then (none, 0)
  else if vBits.length < vHash.length then (none, 0)
  else
    let nHeight := calcTreeHeight nTransactions
    let initSt : ExtractState α := ⟨0, 0, [], [], false⟩
    let (root, st, comps) :=
      traverseAndExtractWithCompressions compress default nTransactions vHash vBits nHeight 0 initSt
    if st.bad then (none, comps)
    else if ceilDiv8 st.nBitsUsed != ceilDiv8 vBits.length then (none, comps)
    else if st.nHashUsed != vHash.length then (none, comps)
    else (some (root, st.matched, st.indices), comps)

/-- Concrete `extractMatches` instrumented with its exact SHA256d pair-compression count. -/
def extractMatchesWithCompressions (pmt : PartialMerkleTree) :
    Option (Hash256 × List Hash256 × List Nat) × Nat :=
  extractMatchesWithCompressionsGeneric merkleCompress zeroHash
    pmt.nTransactions.toNat pmt.vHash pmt.vBits

theorem traverseAndExtractWithCompressions_spec {α : Type} [BEq α] (compress : α → α → α)
    (default : α) (n : Nat) (vHash : List α) (vBits : List Bool) :
    ∀ (h pos : Nat) (st : ExtractState α),
      (traverseAndExtractWithCompressions compress default n vHash vBits h pos st).1 =
        (traverseAndExtractGeneric compress default n vHash vBits h pos st).1 ∧
      (traverseAndExtractWithCompressions compress default n vHash vBits h pos st).2.1 =
        (traverseAndExtractGeneric compress default n vHash vBits h pos st).2 ∧
      (traverseAndExtractWithCompressions compress default n vHash vBits h pos st).2.2 ≤
        subtreeInternalCount n h pos
  | 0, pos, st => by
    unfold traverseAndExtractWithCompressions traverseAndExtractGeneric
    simp only [subtreeInternalCount]
    split
    · exact ⟨rfl, rfl, Nat.le_refl 0⟩
    · split
      · exact ⟨rfl, rfl, Nat.le_refl 0⟩
      · exact ⟨rfl, rfl, Nat.le_refl 0⟩
  | h + 1, pos, st => by
    unfold traverseAndExtractWithCompressions traverseAndExtractGeneric
    split
    · exact ⟨rfl, rfl, Nat.zero_le _⟩
    · dsimp only
      split
      · split
        · exact ⟨rfl, rfl, Nat.zero_le _⟩
        · exact ⟨rfl, rfl, Nat.zero_le _⟩
      · let st1 : ExtractState α := { st with nBitsUsed := st.nBitsUsed + 1 }
        have ihL := traverseAndExtractWithCompressions_spec compress default n vHash vBits h (pos * 2) st1
        rcases hLC : traverseAndExtractWithCompressions compress default n vHash vBits h (pos * 2) st1 with
          ⟨leftC, st2C, cLeft⟩
        rcases hLG : traverseAndExtractGeneric compress default n vHash vBits h (pos * 2) st1 with
          ⟨leftG, st2G⟩
        rw [hLC, hLG] at ihL
        dsimp only at ihL ⊢
        rcases ihL with ⟨rfl, rfl, hcL⟩
        split
        · next hRlt =>
          have ihR := traverseAndExtractWithCompressions_spec compress default n vHash vBits h (pos * 2 + 1) st2C
          rcases hRC : traverseAndExtractWithCompressions compress default n vHash vBits h (pos * 2 + 1) st2C with
            ⟨rightC, st3C, cRight⟩
          rcases hRG : traverseAndExtractGeneric compress default n vHash vBits h (pos * 2 + 1) st2C with
            ⟨rightG, st3G⟩
          rw [hRC, hRG] at ihR
          dsimp only at ihR ⊢
          rcases ihR with ⟨rfl, rfl, hcR⟩
          refine ⟨rfl, rfl, ?_⟩
          simp only [subtreeInternalCount, hRlt, ↓reduceIte]
          omega
        · next hRnot =>
          refine ⟨rfl, rfl, ?_⟩
          simp only [subtreeInternalCount, hRnot, ↓reduceIte, Nat.add_zero]
          omega

/-- Exact correspondence and compression ceiling for `extractMatchesWithCompressions`:
    the return value matches `extractMatches` identically, and total SHA256d pair compressions
    never exceed `totalTreeNodes n - n` (`≤ 16675` at 4M WU). -/
theorem extractMatchesWithCompressions_spec (pmt : PartialMerkleTree) :
    (extractMatchesWithCompressions pmt).1 = extractMatches pmt ∧
    (extractMatchesWithCompressions pmt).2 ≤
      totalTreeNodes pmt.nTransactions.toNat - pmt.nTransactions.toNat ∧
    (extractMatchesWithCompressions pmt).2 ≤ PMT_MAX_COMPRESSIONS := by
  unfold extractMatchesWithCompressions extractMatchesWithCompressionsGeneric
    extractMatches extractMatchesGeneric
  split
  · exact ⟨rfl, Nat.zero_le _, Nat.zero_le _⟩
  · next hne0 =>
    split
    · exact ⟨rfl, Nat.zero_le _, Nat.zero_le _⟩
    · next hnotgt =>
      split
      · exact ⟨rfl, Nat.zero_le _, Nat.zero_le _⟩
      · split
        · exact ⟨rfl, Nat.zero_le _, Nat.zero_le _⟩
        · dsimp only
          have hspec := traverseAndExtractWithCompressions_spec merkleCompress zeroHash
            pmt.nTransactions.toNat pmt.vHash pmt.vBits (calcTreeHeight pmt.nTransactions.toNat) 0
            ⟨0, 0, [], [], false⟩
          rcases hC : traverseAndExtractWithCompressions merkleCompress zeroHash
              pmt.nTransactions.toNat pmt.vHash pmt.vBits (calcTreeHeight pmt.nTransactions.toNat) 0
              ⟨0, 0, [], [], false⟩ with ⟨rootC, stC, comps⟩
          rcases hG : traverseAndExtractGeneric merkleCompress zeroHash
              pmt.nTransactions.toNat pmt.vHash pmt.vBits (calcTreeHeight pmt.nTransactions.toNat) 0
              ⟨0, 0, [], [], false⟩ with ⟨rootG, stG⟩
          rw [hC, hG] at hspec
          dsimp only at hspec ⊢
          rcases hspec with ⟨rfl, rfl, hcomps⟩
          have hnPos : pmt.nTransactions.toNat ≥ 1 := by
            simp only [beq_iff_eq] at hne0
            omega
          have hnMax : pmt.nTransactions.toNat ≤ MAX_PMT_TXS := by omega
          rw [subtreeInternalCount_root_eq_internalTreeNodes pmt.nTransactions.toNat hnPos] at hcomps
          have hsub : comps ≤ totalTreeNodes pmt.nTransactions.toNat - pmt.nTransactions.toNat := by
            rw [← internalTreeNodes_eq_sub]
            exact hcomps
          have hmax : comps ≤ PMT_MAX_COMPRESSIONS :=
            Nat.le_trans hcomps (internalTreeNodes_mainnet_le pmt.nTransactions.toNat hnMax)
          split
          · exact ⟨rfl, hsub, hmax⟩
          · split
            · exact ⟨rfl, hsub, hmax⟩
            · split
              · exact ⟨rfl, hsub, hmax⟩
              · exact ⟨rfl, hsub, hmax⟩

/-- Headline SHA256d pair-compression ceiling for `ExtractMatches`:
    bounded by internal nodes `totalTreeNodes n - n` and unconditionally `≤ 16675` at 4M WU. -/
theorem pmt_hash_compressions_le (pmt : PartialMerkleTree) :
    (extractMatchesWithCompressions pmt).2 ≤
      totalTreeNodes pmt.nTransactions.toNat - pmt.nTransactions.toNat ∧
    (extractMatchesWithCompressions pmt).2 ≤ PMT_MAX_COMPRESSIONS :=
  ⟨(extractMatchesWithCompressions_spec pmt).2.1, (extractMatchesWithCompressions_spec pmt).2.2⟩

/-! ### Wire-Size Ceilings (`CPartialMerkleTree` & `CMerkleBlock`) -/

/-- A well-formed `MerkleBlock` header always serializes to exactly 80 bytes. -/
theorem merkleBlock_header_exact_80 (mb : MerkleBlock) (hwf : mb.header.WellFormed) :
    (ConsensusSer.serializeBlockHeader mb.header).length = 80 :=
  ConsensusSer.blockHeader_len_80 mb.header hwf.1 hwf.2

private theorem compactSizeLen_le_3 (n : Nat) (hn : n ≤ 0xffff) :
    Bytes.compactSizeLen n ≤ 3 := by
  unfold Bytes.compactSizeLen
  split
  · omega
  · omega

private theorem serializeList_id_length_of_fixed (xs : List (List UInt8)) (k : Nat)
    (h : ∀ x ∈ xs, x.length = k) :
    (ConsensusSer.serializeList id xs).length = k * xs.length := by
  induction xs with
  | nil => simp [ConsensusSer.serializeList]
  | cons x rest ih =>
    simp only [ConsensusSer.serializeList, List.length_append, id_eq, List.length_cons]
    have hx := h x (List.mem_cons_self ..)
    have hrest := ih (fun y hy => h y (List.mem_cons_of_mem x hy))
    rw [hx, hrest, Nat.mul_succ]
    omega

/-- Exact serialized byte length of a `PartialMerkleTree` whose hashes are all 32 bytes. -/
theorem serializePartialMerkleTree_length (pmt : PartialMerkleTree)
    (hh32 : ∀ h ∈ pmt.vHash, h.length = 32) :
    (serializePartialMerkleTree pmt).length =
      4 +
      Bytes.compactSizeLen pmt.vHash.length +
      32 * pmt.vHash.length +
      Bytes.compactSizeLen (ceilDiv8 pmt.vBits.length) +
      ceilDiv8 pmt.vBits.length := by
  unfold serializePartialMerkleTree Bytes.serBytes
  simp only [List.length_append]
  have hle32 : (Bytes.le32bytes pmt.nTransactions).length = 4 := rfl
  have hcs1 : (Common.CompactSize.encode pmt.vHash.length).length =
      Bytes.compactSizeLen pmt.vHash.length :=
    Common.CompactSize.encode_length_eq pmt.vHash.length
  have hhashes : (ConsensusSer.serializeList id pmt.vHash).length = 32 * pmt.vHash.length :=
    serializeList_id_length_of_fixed pmt.vHash 32 hh32
  have hpack : (packBits pmt.vBits).length = ceilDiv8 pmt.vBits.length :=
    packBits_length pmt.vBits
  have hcs2 : (Bytes.compactSize (packBits pmt.vBits).length).length =
      Bytes.compactSizeLen (ceilDiv8 pmt.vBits.length) := by
    rw [hpack]
    exact Common.CompactSize.encode_length_eq (ceilDiv8 pmt.vBits.length)
  rw [hle32, hcs1, hhashes, hcs2, hpack]
  omega

/-- Wire-size ceiling from a packed bit-byte bound (`ceilDiv8 vBits.length ≤ 4168`):
    `(serializePartialMerkleTree pmt).length ≤ 537490` bytes. -/
theorem pmt_wire_bytes_bound_of_bitBytes (pmt : PartialMerkleTree)
    (hhLen : pmt.vHash.length ≤ PMT_MAX_TXS)
    (hh32 : ∀ h ∈ pmt.vHash, h.length = 32)
    (hbBytes : ceilDiv8 pmt.vBits.length ≤ PMT_MAX_BIT_BYTES) :
    (serializePartialMerkleTree pmt).length ≤ PMT_MAX_WIRE_BYTES := by
  rw [serializePartialMerkleTree_length pmt hh32]
  have hcs1 : Bytes.compactSizeLen pmt.vHash.length ≤ 3 :=
    compactSizeLen_le_3 pmt.vHash.length (by rw [PMT_MAX_TXS_eq] at hhLen; omega)
  have hcs2 : Bytes.compactSizeLen (ceilDiv8 pmt.vBits.length) ≤ 3 :=
    compactSizeLen_le_3 (ceilDiv8 pmt.vBits.length) (by rw [PMT_MAX_BIT_BYTES_eq] at hbBytes; omega)
  rw [PMT_MAX_TXS_eq] at hhLen
  rw [PMT_MAX_BIT_BYTES_eq] at hbBytes
  rw [PMT_MAX_WIRE_BYTES_eq]
  omega

/-- Headline `CPartialMerkleTree` wire-size ceiling:
    for any `PartialMerkleTree` with `vHash.length ≤ 16666`, all 32-byte hashes, and
    `vBits.length ≤ 33341`, `(serializePartialMerkleTree pmt).length ≤ 537490` bytes
    (`< 540 KB`, strictly `< MAX_SIZE`). -/
theorem pmt_valid_wire_bytes_bound (pmt : PartialMerkleTree)
    (hhLen : pmt.vHash.length ≤ PMT_MAX_TXS)
    (hh32 : ∀ h ∈ pmt.vHash, h.length = 32)
    (hbLen : pmt.vBits.length ≤ PMT_MAX_TREE_NODES) :
    (serializePartialMerkleTree pmt).length ≤ PMT_MAX_WIRE_BYTES := by
  have hbBytes : ceilDiv8 pmt.vBits.length ≤ PMT_MAX_BIT_BYTES := by
    have h1 := ceilDiv8_mono hbLen
    have h2 : ceilDiv8 PMT_MAX_TREE_NODES = PMT_MAX_BIT_BYTES := by decide
    omega
  exact pmt_wire_bytes_bound_of_bitBytes pmt hhLen hh32 hbBytes

/-- End-to-end wire-size ceiling directly from `extractMatches`:
    any `PartialMerkleTree` with 32-byte hashes accepted by `extractMatches`
    (even with up to 7 trailing padding bits in the final byte) serializes to at most
    `537490` bytes. -/
theorem pmt_extractMatches_wire_bytes_bound (pmt : PartialMerkleTree)
    (res : Hash256 × List Hash256 × List Nat)
    (hok : extractMatches pmt = some res)
    (hh32 : ∀ h ∈ pmt.vHash, h.length = 32) :
    (serializePartialMerkleTree pmt).length ≤ PMT_MAX_WIRE_BYTES := by
  rcases res with ⟨root, matched, indices⟩
  have hb := pmt_extractMatches_bounds pmt root matched indices hok
  exact pmt_wire_bytes_bound_of_bitBytes pmt hb.2.2.2.1 hh32 hb.2.2.2.2.2.1

/-- Headline `CMerkleBlock` wire-size ceiling:
    `(serializeMerkleBlock mb).length ≤ 80 + 537490 = 537570` bytes. -/
theorem merkleBlock_valid_wire_bytes_bound (mb : MerkleBlock)
    (hhdr : mb.header.WellFormed)
    (hhLen : mb.txn.vHash.length ≤ PMT_MAX_TXS)
    (hh32 : ∀ h ∈ mb.txn.vHash, h.length = 32)
    (hbLen : mb.txn.vBits.length ≤ PMT_MAX_TREE_NODES) :
    (serializeMerkleBlock mb).length ≤ MERKLE_BLOCK_MAX_WIRE_BYTES := by
  unfold serializeMerkleBlock
  rw [List.length_append, merkleBlock_header_exact_80 mb hhdr]
  have hpmt := pmt_valid_wire_bytes_bound mb.txn hhLen hh32 hbLen
  rw [PMT_MAX_WIRE_BYTES_eq] at hpmt
  rw [MERKLE_BLOCK_MAX_WIRE_BYTES_eq]
  omega

/-- End-to-end `CMerkleBlock` wire-size ceiling directly from `extractMatches`:
    `(serializeMerkleBlock mb).length ≤ 537570` bytes. -/
theorem merkleBlock_extractMatches_wire_bytes_bound (mb : MerkleBlock)
    (res : Hash256 × List Hash256 × List Nat)
    (hhdr : mb.header.WellFormed)
    (hok : extractMatches mb.txn = some res)
    (hh32 : ∀ h ∈ mb.txn.vHash, h.length = 32) :
    (serializeMerkleBlock mb).length ≤ MERKLE_BLOCK_MAX_WIRE_BYTES := by
  unfold serializeMerkleBlock
  rw [List.length_append, merkleBlock_header_exact_80 mb hhdr]
  have hpmt := pmt_extractMatches_wire_bytes_bound mb.txn res hok hh32
  rw [PMT_MAX_WIRE_BYTES_eq] at hpmt
  rw [MERKLE_BLOCK_MAX_WIRE_BYTES_eq]
  omega

/-! ### Built-Tree Well-Formedness & Wire-Size Corollary -/

private theorem merkleCompress_length (left right : Hash256) :
    (merkleCompress left right).length = 32 := rfl

private theorem list_getD_length_32 (xs : List Hash256) (h32 : ∀ h ∈ xs, h.length = 32)
    (i : Nat) : (xs.getD i zeroHash).length = 32 := by
  induction xs generalizing i with
  | nil => simp [zeroHash_length]
  | cons x rest ih =>
    cases i with
    | zero => exact h32 x (List.mem_cons_self ..)
    | succ j => exact ih (fun y hy => h32 y (List.mem_cons_of_mem x hy)) j

private theorem calcHash_length (txids : List Hash256) (h32 : ∀ h ∈ txids, h.length = 32) :
    ∀ (h pos : Nat), (calcHash h pos txids).length = 32
  | 0, pos => list_getD_length_32 txids h32 pos
  | _ + 1, _ => merkleCompress_length _ _

private theorem traverseAndBuild_hashes_32 (n : Nat) (txids : List Hash256)
    (h32 : ∀ h ∈ txids, h.length = 32) (vMatch : List Bool) :
    ∀ (h pos : Nat),
      ∀ x ∈ (traverseAndBuildGeneric merkleCompress zeroHash n h pos txids vMatch).1, x.length = 32
  | 0, pos => by
    intro x hx
    simp only [traverseAndBuildGeneric, List.mem_singleton] at hx
    subst hx
    exact calcHash_length txids h32 0 pos
  | h + 1, pos => by
    unfold traverseAndBuildGeneric
    dsimp only
    split
    · intro x hx
      simp only [List.mem_singleton] at hx
      subst hx
      exact calcHash_length txids h32 (h + 1) pos
    · have ihL := traverseAndBuild_hashes_32 n txids h32 vMatch h (pos * 2)
      rcases hL : traverseAndBuildGeneric merkleCompress zeroHash n h (pos * 2) txids vMatch with
        ⟨leftH, leftB⟩
      rw [hL] at ihL
      dsimp only at ihL ⊢
      split
      · have ihR := traverseAndBuild_hashes_32 n txids h32 vMatch h (pos * 2 + 1)
        rcases hR : traverseAndBuildGeneric merkleCompress zeroHash n h (pos * 2 + 1) txids vMatch with
          ⟨rightH, rightB⟩
        rw [hR] at ihR
        dsimp only at ihR ⊢
        intro x hx
        rcases List.mem_append.mp hx with hxL | hxR
        · exact ihL x hxL
        · exact ihR x hxR
      · exact ihL

/-- Every hash emitted by `buildPartialMerkleTree` has length 32 when input txids have length 32. -/
theorem buildPartialMerkleTree_hashes_32 (txids : List Hash256) (vMatch : List Bool)
    (h32 : ∀ h ∈ txids, h.length = 32) :
    ∀ h ∈ (buildPartialMerkleTree txids vMatch).vHash, h.length = 32 := by
  unfold buildPartialMerkleTree buildPartialMerkleTreeGeneric
  cases h : txids.isEmpty with
  | true => simp
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    have ih := traverseAndBuild_hashes_32 txids.length txids h32 vMatch
      (calcTreeHeight txids.length) 0
    rcases ht : traverseAndBuildGeneric merkleCompress zeroHash txids.length
        (calcTreeHeight txids.length) 0 txids vMatch with ⟨vH, vB⟩
    rw [ht] at ih
    exact ih

/-- Any `PartialMerkleTree` built from at most `16666` 32-byte txids is serialization
    `WellFormed` and serializes to at most `537490` bytes. -/
theorem buildPartialMerkleTree_wire_bytes_bound (txids : List Hash256) (vMatch : List Bool)
    (hmax : txids.length ≤ PMT_MAX_TXS) (h32 : ∀ h ∈ txids, h.length = 32) :
    (buildPartialMerkleTree txids vMatch).WellFormed ∧
    (serializePartialMerkleTree (buildPartialMerkleTree txids vMatch)).length ≤
      PMT_MAX_WIRE_BYTES := by
  have hb := buildPartialMerkleTree_bounds txids vMatch
  have hh32 := buildPartialMerkleTree_hashes_32 txids vMatch h32
  have hhLen : (buildPartialMerkleTree txids vMatch).vHash.length ≤ PMT_MAX_TXS :=
    Nat.le_trans hb.1 hmax
  have hbLen : (buildPartialMerkleTree txids vMatch).vBits.length ≤ PMT_MAX_TREE_NODES :=
    Nat.le_trans hb.2 (totalTreeNodes_mainnet_le txids.length hmax)
  have hwire := pmt_valid_wire_bytes_bound (buildPartialMerkleTree txids vMatch) hhLen hh32 hbLen
  have hwf : (buildPartialMerkleTree txids vMatch).WellFormed := by
    refine ⟨?_, hh32, ?_⟩
    · unfold MAX_SIZE ConsensusSer.MAX_SIZE
      rw [PMT_MAX_TXS_eq] at hhLen
      omega
    · have hc := ceilDiv8_mono hbLen
      have h2 : ceilDiv8 PMT_MAX_TREE_NODES = PMT_MAX_BIT_BYTES := by decide
      unfold MAX_SIZE ConsensusSer.MAX_SIZE
      rw [PMT_MAX_BIT_BYTES_eq] at h2
      omega
  exact ⟨hwf, hwire⟩

theorem totalTreeNodes_bitBytes_max_pmt_txs :
    ceilDiv8 (totalTreeNodes MAX_PMT_TXS) = PMT_MAX_BIT_BYTES := by
  rw [totalTreeNodes_max_pmt_txs]
  decide

theorem pmt_max_txs_tight :
    ∃ x : PartialMerkleTree × (Hash256 × List Hash256 × List Nat),
      extractMatches x.1 = some x.2 ∧ x.1.nTransactions.toNat = PMT_MAX_TXS := by
  let pmt : PartialMerkleTree :=
    { nTransactions := UInt32.ofNat MAX_PMT_TXS, vHash := [zeroHash], vBits := [false] }
  have hntx : pmt.nTransactions.toNat = MAX_PMT_TXS := by decide
  refine ⟨(pmt, (zeroHash, [], [])), ?_, hntx⟩
  unfold extractMatches extractMatchesGeneric
  rw [hntx, calcTreeHeight_max_pmt_txs]
  simp [pmt, traverseAndExtractGeneric, ceilDiv8, MAX_PMT_TXS_eq]

private theorem list_getD_replicate_true (k i : Nat) (hi : i < k) :
    (List.replicate k true).getD i false = true := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]
  simp [hi]

private theorem traverseAndExtractWithCompressions_allTrue {α : Type} [BEq α]
    (compress : α → α → α) (default : α) (n : Nat) (vHash : List α) (vBits : List Bool)
    (hallTrue : ∀ i, i < vBits.length → vBits.getD i false = true) :
    ∀ (h pos : Nat) (st : ExtractState α),
      st.nBitsUsed + subtreeNodeCount n h pos ≤ vBits.length →
      st.nHashUsed + subtreeLeafCount n h pos ≤ vHash.length →
      let res := traverseAndExtractWithCompressions compress default n vHash vBits h pos st
      res.2.1.nBitsUsed = st.nBitsUsed + subtreeNodeCount n h pos ∧
      res.2.1.nHashUsed = st.nHashUsed + subtreeLeafCount n h pos ∧
      res.2.2 = subtreeInternalCount n h pos
  | 0, pos, st, hb, hh => by
    unfold traverseAndExtractWithCompressions
    simp only [subtreeNodeCount, subtreeLeafCount, subtreeInternalCount] at hb hh ⊢
    have hblt : ¬(st.nBitsUsed ≥ vBits.length) := by omega
    have hhlt : ¬(st.nHashUsed ≥ vHash.length) := by omega
    simp only [hblt, hhlt, ↓reduceIte]
    split <;> simp
  | h + 1, pos, st, hb, hh => by
    unfold traverseAndExtractWithCompressions
    have hblt : ¬(st.nBitsUsed ≥ vBits.length) := by
      simp only [subtreeNodeCount] at hb; omega
    have hbit : vBits.getD st.nBitsUsed false = true := hallTrue st.nBitsUsed (by omega)
    simp only [hblt, hbit, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    let st1 : ExtractState α := { st with nBitsUsed := st.nBitsUsed + 1 }
    have hbL : st1.nBitsUsed + subtreeNodeCount n h (pos * 2) ≤ vBits.length := by
      simp only [st1, subtreeNodeCount] at hb ⊢; omega
    have hhL : st1.nHashUsed + subtreeLeafCount n h (pos * 2) ≤ vHash.length := by
      simp only [st1, subtreeLeafCount] at hh ⊢; omega
    have ihL := traverseAndExtractWithCompressions_allTrue compress default n vHash vBits hallTrue
      h (pos * 2) st1 hbL hhL
    rcases hL : traverseAndExtractWithCompressions compress default n vHash vBits h (pos * 2) st1 with
      ⟨left, st2, cLeft⟩
    rw [hL] at ihL
    dsimp only [st1] at ihL
    rcases ihL with ⟨hb2, hh2, hcL⟩
    by_cases hRlt : pos * 2 + 1 < calcTreeWidth n h
    · simp only [hRlt, ↓reduceIte]
      have hbR : st2.nBitsUsed + subtreeNodeCount n h (pos * 2 + 1) ≤ vBits.length := by
        simp only [subtreeNodeCount, hRlt, ↓reduceIte] at hb; omega
      have hhR : st2.nHashUsed + subtreeLeafCount n h (pos * 2 + 1) ≤ vHash.length := by
        simp only [subtreeLeafCount, hRlt, ↓reduceIte] at hh; omega
      have ihR := traverseAndExtractWithCompressions_allTrue compress default n vHash vBits hallTrue
        h (pos * 2 + 1) st2 hbR hhR
      rcases hR : traverseAndExtractWithCompressions compress default n vHash vBits h (pos * 2 + 1) st2 with
        ⟨right, st3, cRight⟩
      rw [hR] at ihR
      dsimp only at ihR
      rcases ihR with ⟨hb3, hh3, hcR⟩
      simp only [subtreeNodeCount, subtreeLeafCount, subtreeInternalCount, hRlt, ↓reduceIte]
      split
      · dsimp only; exact ⟨by omega, by omega, by omega⟩
      · exact ⟨by omega, by omega, by omega⟩
    · simp only [hRlt, ↓reduceIte, subtreeNodeCount, subtreeLeafCount, subtreeInternalCount, Nat.add_zero]
      exact ⟨by omega, by omega, by omega⟩

private theorem extractMatchesWithCompressionsGeneric_allTrue {α : Type} [BEq α]
    (compress : α → α → α) (default : α) (n : Nat) (vHash : List α) (vBits : List Bool)
    (hn1 : 1 ≤ n) (hnMax : n ≤ MAX_PMT_TXS)
    (hvh : vHash.length = n)
    (hvb : vBits.length = totalTreeNodes n)
    (hallTrue : ∀ i, i < vBits.length → vBits.getD i false = true) :
    (extractMatchesWithCompressionsGeneric compress default n vHash vBits).2 =
      internalTreeNodes n := by
  have hnodes : subtreeNodeCount n (calcTreeHeight n) 0 = totalTreeNodes n :=
    subtreeNodeCount_root_eq_totalTreeNodes n hn1
  have hleaves : subtreeLeafCount n (calcTreeHeight n) 0 = n :=
    subtreeLeafCount_root_eq n hn1
  have hint : subtreeInternalCount n (calcTreeHeight n) 0 = internalTreeNodes n :=
    subtreeInternalCount_root_eq_internalTreeNodes n hn1
  have htrav := traverseAndExtractWithCompressions_allTrue compress default n
    vHash vBits hallTrue (calcTreeHeight n) 0 ⟨0, 0, [], [], false⟩
    (by simp [hvb, hnodes]) (by simp [hvh, hleaves])
  have h1 : (n == 0) = false := by
    cases n with
    | zero => omega
    | succ _ => rfl
  have h2 : ¬(n > MAX_PMT_TXS) := by omega
  have h3 : ¬(vHash.length > n) := by omega
  have h4 : ¬(vBits.length < vHash.length) := by
    have htot := totalTreeNodes_eq_add_internal n
    omega
  unfold extractMatchesWithCompressionsGeneric
  simp only [h1, h2, h3, h4, Bool.false_eq_true, ↓reduceIte]
  rcases hC : traverseAndExtractWithCompressions compress default n
      vHash vBits (calcTreeHeight n) 0 ⟨0, 0, [], [], false⟩ with
    ⟨root, st, comps⟩
  rw [hC] at htrav
  dsimp only at htrav ⊢
  have hcomps : comps = internalTreeNodes n := by rw [htrav.2.2, hint]
  split
  · exact hcomps
  · split
    · exact hcomps
    · split
      · exact hcomps
      · exact hcomps

theorem pmt_hash_compressions_tight :
    ∃ pmt : PartialMerkleTree, (extractMatchesWithCompressions pmt).2 = PMT_MAX_COMPRESSIONS := by
  let pmt : PartialMerkleTree :=
    { nTransactions := UInt32.ofNat MAX_PMT_TXS
      vHash := List.replicate MAX_PMT_TXS zeroHash
      vBits := List.replicate PMT_MAX_TREE_NODES true }
  refine ⟨pmt, ?_⟩
  unfold extractMatchesWithCompressions
  have hntx : pmt.nTransactions.toNat = MAX_PMT_TXS := by
    simp [pmt, MAX_PMT_TXS_eq]
  rw [hntx]
  rw [extractMatchesWithCompressionsGeneric_allTrue merkleCompress zeroHash MAX_PMT_TXS
    pmt.vHash pmt.vBits
    (by rw [MAX_PMT_TXS_eq]; omega)
    (Nat.le_refl _)
    List.length_replicate
    (by rw [List.length_replicate, totalTreeNodes_max_pmt_txs])
    (fun i hi => by rw [List.length_replicate] at hi; exact list_getD_replicate_true _ i hi)]
  exact internalTreeNodes_max_pmt_txs

theorem pmt_valid_wire_bytes_tight :
    ∃ pmt : PartialMerkleTree,
      (pmt.vHash.length ≤ PMT_MAX_TXS ∧ (∀ h ∈ pmt.vHash, h.length = 32) ∧
        pmt.vBits.length ≤ PMT_MAX_TREE_NODES) ∧
      (serializePartialMerkleTree pmt).length = PMT_MAX_WIRE_BYTES := by
  let pmt : PartialMerkleTree :=
    { nTransactions := UInt32.ofNat PMT_MAX_TXS
      vHash := List.replicate PMT_MAX_TXS zeroHash
      vBits := List.replicate PMT_MAX_TREE_NODES true }
  have h32 : ∀ h ∈ pmt.vHash, h.length = 32 := by
    intro h hh
    rcases List.mem_replicate.mp hh with ⟨_, rfl⟩
    exact zeroHash_length
  refine ⟨pmt, ⟨by simp [pmt], h32, by simp [pmt]⟩, ?_⟩
  rw [serializePartialMerkleTree_length pmt h32]
  simp only [pmt, List.length_replicate]
  decide

theorem merkleBlock_valid_wire_bytes_tight :
    ∃ mb : MerkleBlock,
      (mb.header.WellFormed ∧ mb.txn.vHash.length ≤ PMT_MAX_TXS ∧
        (∀ h ∈ mb.txn.vHash, h.length = 32) ∧ mb.txn.vBits.length ≤ PMT_MAX_TREE_NODES) ∧
      (serializeMerkleBlock mb).length = MERKLE_BLOCK_MAX_WIRE_BYTES := by
  rcases pmt_valid_wire_bytes_tight with ⟨pmt, ⟨hhLen, hh32, hbLen⟩, hpmtLen⟩
  let hdr : ConsensusSer.BlockHeader :=
    { version := 0, prevBlock := zeroHash, merkleRoot := zeroHash, time := 0, bits := 0, nonce := 0 }
  have hhdr : hdr.WellFormed := ⟨zeroHash_length, zeroHash_length⟩
  let mb : MerkleBlock := { header := hdr, txn := pmt }
  refine ⟨mb, ⟨hhdr, hhLen, hh32, hbLen⟩, ?_⟩
  unfold serializeMerkleBlock
  rw [List.length_append, merkleBlock_header_exact_80 mb hhdr, hpmtLen,
    PMT_MAX_WIRE_BYTES_eq, MERKLE_BLOCK_MAX_WIRE_BYTES_eq]

theorem pmt_max_txs_bound
    (x : PartialMerkleTree × (Hash256 × List Hash256 × List Nat))
    (h : extractMatches x.1 = some x.2) :
    x.1.nTransactions.toNat ≤ PMT_MAX_TXS :=
  (pmt_extractMatches_bounds x.1 x.2.1 x.2.2.1 x.2.2.2 h).2.1

theorem pmt_tree_height_tight :
    ∃ n : Nat, n ≤ MAX_PMT_TXS ∧ calcTreeHeight n = PMT_MAX_TREE_HEIGHT :=
  ⟨MAX_PMT_TXS, Nat.le_refl _, calcTreeHeight_max_pmt_txs⟩

theorem pmt_max_tree_nodes_tight :
    ∃ n : Nat, n ≤ MAX_PMT_TXS ∧ totalTreeNodes n = PMT_MAX_TREE_NODES :=
  ⟨MAX_PMT_TXS, Nat.le_refl _, totalTreeNodes_max_pmt_txs⟩

theorem pmt_max_bit_bytes_tight :
    ∃ n : Nat, n ≤ MAX_PMT_TXS ∧ ceilDiv8 (totalTreeNodes n) = PMT_MAX_BIT_BYTES :=
  ⟨MAX_PMT_TXS, Nat.le_refl _, totalTreeNodes_bitBytes_max_pmt_txs⟩

theorem pmt_max_compressions_bound (pmt : PartialMerkleTree) :
    (extractMatchesWithCompressions pmt).2 ≤ PMT_MAX_COMPRESSIONS :=
  (pmt_hash_compressions_le pmt).2

theorem pmt_max_wire_bytes_bound (pmt : PartialMerkleTree)
    (h : pmt.vHash.length ≤ PMT_MAX_TXS ∧ (∀ x ∈ pmt.vHash, x.length = 32) ∧
      pmt.vBits.length ≤ PMT_MAX_TREE_NODES) :
    (serializePartialMerkleTree pmt).length ≤ PMT_MAX_WIRE_BYTES :=
  pmt_valid_wire_bytes_bound pmt h.1 h.2.1 h.2.2

theorem merkleBlock_max_wire_bytes_bound (mb : MerkleBlock)
    (h : mb.header.WellFormed ∧ mb.txn.vHash.length ≤ PMT_MAX_TXS ∧
      (∀ x ∈ mb.txn.vHash, x.length = 32) ∧ mb.txn.vBits.length ≤ PMT_MAX_TREE_NODES) :
    (serializeMerkleBlock mb).length ≤ MERKLE_BLOCK_MAX_WIRE_BYTES :=
  merkleBlock_valid_wire_bytes_bound mb h.1 h.2.1 h.2.2.1 h.2.2.2

end MerkleBlock
