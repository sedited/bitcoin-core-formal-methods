import BlockTypes
import Common.Sha256

namespace BlockCheck

/-- Single level of Bitcoin's Merkle tree reduction, matching one iteration of
    `ComputeMerkleRoot` in `src/consensus/merkle.cpp`.
    Adjacent pairs `(x, y)` are checked for equality (setting the mutation flag
    when `x == y`) before odd trailing elements are duplicated and compressed. -/
def merkleStep [BEq α] (compress : α → α → α) : List α → List α × Bool
  | [] => ([], false)
  | [x] => ([compress x x], false)
  | x :: y :: rest =>
    let (next, mutRest) := merkleStep compress rest
    (compress x y :: next, (x == y) || mutRest)

theorem merkleStep_length [BEq α] (compress : α → α → α) (hashes : List α) :
    (merkleStep compress hashes).1.length = (hashes.length + 1) / 2 := by
  match hashes with
  | [] => simp [merkleStep]
  | [_] => simp [merkleStep]
  | _ :: _ :: rest =>
    simp only [merkleStep, List.length_cons]
    have ih := merkleStep_length compress rest
    omega

/-- Generic Merkle root computation matching `ComputeMerkleRoot` in
    `src/consensus/merkle.cpp`, parameterized by pair-compression function
    `compress` and empty-list default value `default`. -/
def computeMerkleRootGeneric [BEq α] (compress : α → α → α) (default : α)
    (hashes : List α) : α × Bool :=
  match hashes with
  | [] => (default, false)
  | [h] => (h, false)
  | x :: y :: rest =>
    let step := merkleStep compress (x :: y :: rest)
    let recRes := computeMerkleRootGeneric compress default step.1
    (recRes.1, step.2 || recRes.2)
termination_by hashes.length
decreasing_by
  simp only [merkleStep_length, List.length_cons]
  omega

/-- Bitcoin double-SHA256 Merkle pair compression: `SHA256d(a || b)`. -/
def merkleCompress (a b : Hash256) : Hash256 :=
  sha256d (a ++ b)

/-- Compute the Merkle root and CVE-2012-2459 mutation flag for a list of
    32-byte hashes, matching `ComputeMerkleRoot` in `src/consensus/merkle.cpp`. -/
def computeMerkleRoot (hashes : List Hash256) : Hash256 × Bool :=
  computeMerkleRootGeneric merkleCompress zeroHash hashes

/-- Compute a block's transaction Merkle root and mutation flag, matching
    `BlockMerkleRoot` in `src/consensus/merkle.cpp`. -/
def blockMerkleRoot (txids : List Hash256) : Hash256 × Bool :=
  computeMerkleRoot txids

/-- Compute a block's witness Merkle root, matching `BlockWitnessMerkleRoot`
    in `src/consensus/merkle.cpp`: replaces the coinbase wtxid (index 0) with
    `zeroHash` when non-empty. -/
def blockWitnessMerkleRoot (wtxids : List Hash256) : Hash256 :=
  match wtxids with
  | [] => zeroHash
  | _ :: rest => (computeMerkleRoot (zeroHash :: rest)).1

/-! ### Basic Merkle Root Theorems -/

theorem merkle_empty : computeMerkleRoot [] = (zeroHash, false) := by
  simp [computeMerkleRoot, computeMerkleRootGeneric]

theorem merkle_singleton (h : Hash256) : computeMerkleRoot [h] = (h, false) := by
  simp [computeMerkleRoot, computeMerkleRootGeneric]

/-! ### CVE-2012-2459 Duplicate-Tail Mutation Theorems -/

theorem merkleStep_append_even [BEq α] (compress : α → α → α)
    (xs ys : List α) (heven : xs.length % 2 = 0) :
    merkleStep compress (xs ++ ys) =
      ((merkleStep compress xs).1 ++ (merkleStep compress ys).1,
       (merkleStep compress xs).2 || (merkleStep compress ys).2) := by
  match xs with
  | [] => simp [merkleStep]
  | [_] => simp at heven
  | a :: b :: rest =>
    simp only [List.cons_append, merkleStep]
    have hrest : rest.length % 2 = 0 := by simp at heven; omega
    rw [merkleStep_append_even compress rest ys hrest]
    simp [Bool.or_assoc]

theorem merkleStep_duplicate_tail [BEq α] [LawfulBEq α] (compress : α → α → α)
    (xs : List α) (h : α) (heven : xs.length % 2 = 0) :
    (merkleStep compress (xs ++ [h, h])).2 = true ∧
    (merkleStep compress (xs ++ [h, h])).1 = (merkleStep compress (xs ++ [h])).1 := by
  rw [merkleStep_append_even compress xs [h, h] heven,
      merkleStep_append_even compress xs [h] heven]
  simp [merkleStep]

theorem merkle_duplicate_pair_mutated (h : Hash256) :
    (computeMerkleRoot [h, h]).2 = true := by
  unfold computeMerkleRoot
  rw [computeMerkleRootGeneric]
  simp [merkleStep]

theorem merkle_duplicate_tail_always_mutated_generic [BEq α] [LawfulBEq α]
    (compress : α → α → α) (default : α)
    (xs : List α) (h : α) (heven : xs.length % 2 = 0) :
    (computeMerkleRootGeneric compress default (xs ++ [h, h])).2 = true := by
  have hstep := (merkleStep_duplicate_tail compress xs h heven).1
  match hxs : xs ++ [h, h] with
  | [] => simp at hxs
  | [_] =>
    have := congrArg List.length hxs
    simp at this
  | a :: b :: rest =>
    rw [computeMerkleRootGeneric]
    rw [← hxs]
    simp [hstep]

theorem merkle_duplicate_tail_mutated_generic [BEq α] [LawfulBEq α]
    (compress : α → α → α) (default : α)
    (xs : List α) (h : α) (heven : xs.length % 2 = 0) (hne : xs ≠ []) :
    (computeMerkleRootGeneric compress default (xs ++ [h, h])).2 = true ∧
    (computeMerkleRootGeneric compress default (xs ++ [h, h])).1 =
      (computeMerkleRootGeneric compress default (xs ++ [h])).1 := by
  have hmut := merkle_duplicate_tail_always_mutated_generic compress default xs h heven
  refine ⟨hmut, ?_⟩
  match xs with
  | [] => contradiction
  | [_] => simp at heven
  | a :: b :: rest =>
    have hstep := (merkleStep_duplicate_tail compress (a :: b :: rest) h heven).2
    simp only [List.cons_append]
    rw [computeMerkleRootGeneric, computeMerkleRootGeneric]
    simp only [← List.cons_append, hstep]

/-- **CVE-2012-2459**: For any odd-length list `xs ++ [h]` (`xs.length % 2 = 0`,
    `xs ≠ []`), appending a duplicate tail element `xs ++ [h, h]` produces the
    exact same Merkle root while triggering `mutated = true`. -/
theorem merkle_duplicate_tail_mutated (xs : List Hash256) (h : Hash256)
    (heven : xs.length % 2 = 0) (hne : xs ≠ []) :
    (computeMerkleRoot (xs ++ [h, h])).2 = true ∧
    (computeMerkleRoot (xs ++ [h, h])).1 = (computeMerkleRoot (xs ++ [h])).1 :=
  merkle_duplicate_tail_mutated_generic merkleCompress zeroHash xs h heven hne

/-- Even for an empty prefix (`[h, h]`), duplicating the tail triggers `mutated = true`. -/
theorem merkle_duplicate_tail_always_mutated (xs : List Hash256) (h : Hash256)
    (heven : xs.length % 2 = 0) :
    (computeMerkleRoot (xs ++ [h, h])).2 = true :=
  merkle_duplicate_tail_always_mutated_generic merkleCompress zeroHash xs h heven

/-- Generic 6-element CVE-2012-2459 witness: `[t1,t2,t3,t4,t5,t6,t5,t6]`
    collides with `[t1,t2,t3,t4,t5,t6]` and triggers `mutated = true`. -/
theorem merkle_cve_2012_2459_six_tx_generic [BEq α] [LawfulBEq α]
    (compress : α → α → α) (default : α) (t1 t2 t3 t4 t5 t6 : α) :
    (computeMerkleRootGeneric compress default [t1, t2, t3, t4, t5, t6, t5, t6]).2 = true ∧
    (computeMerkleRootGeneric compress default [t1, t2, t3, t4, t5, t6, t5, t6]).1 =
      (computeMerkleRootGeneric compress default [t1, t2, t3, t4, t5, t6]).1 := by
  rw [computeMerkleRootGeneric, computeMerkleRootGeneric]
  simp only [merkleStep]
  have htail := merkle_duplicate_tail_mutated_generic compress default
    [compress t1 t2, compress t3 t4] (compress t5 t6)
    (by simp) (List.cons_ne_nil _ _)
  simp only [List.cons_append, List.nil_append] at htail
  exact ⟨by simp [htail.1], htail.2⟩

/-- Exact formal witness of Bitcoin Core's 6-transaction CVE-2012-2459 example
    from `src/consensus/merkle.cpp`: `[1,2,3,4,5,6,5,6]` collides with
    `[1,2,3,4,5,6]` and is caught by `mutated = true`. -/
theorem merkle_cve_2012_2459_six_tx (t1 t2 t3 t4 t5 t6 : Hash256) :
    (computeMerkleRoot [t1, t2, t3, t4, t5, t6, t5, t6]).2 = true ∧
    (computeMerkleRoot [t1, t2, t3, t4, t5, t6, t5, t6]).1 =
      (computeMerkleRoot [t1, t2, t3, t4, t5, t6]).1 :=
  merkle_cve_2012_2459_six_tx_generic merkleCompress zeroHash t1 t2 t3 t4 t5 t6

/-! ### CVE-2012-2459 Non-Malleability (Injectivity) Theorems -/

/-- Strong single-level injectivity: assuming pair-compression `compress` is
    injective, if two lists reduce via `merkleStep` to the same next level `r`
    with `mutated = false`, they must be identical (even without assuming equal
    lengths). -/
theorem merkleStep_injective_of_no_mutation_strong [BEq α] [LawfulBEq α]
    (compress : α → α → α)
    (hinj : ∀ a b c d, compress a b = compress c d → a = c ∧ b = d)
    (xs ys : List α) (r : List α)
    (hx : merkleStep compress xs = (r, false))
    (hy : merkleStep compress ys = (r, false)) :
    xs = ys := by
  match xs, ys with
  | [], [] => rfl
  | [], [_] =>
    simp [merkleStep] at hx hy
    rw [← hx] at hy
    cases hy
  | [], _ :: _ :: _ =>
    simp [merkleStep] at hx hy
    rcases hy with ⟨hy1, _⟩
    rw [hx] at hy1
    cases hy1
  | [_], [] =>
    simp [merkleStep] at hx hy
    rw [← hy] at hx
    cases hx
  | _ :: _ :: _, [] =>
    simp [merkleStep] at hx hy
    rcases hx with ⟨hx1, _⟩
    rw [hy] at hx1
    cases hx1
  | [x], [y] =>
    simp [merkleStep] at hx hy
    rw [← hx] at hy
    have hxy := (List.cons.inj hy).1.symm
    have ⟨h1, _⟩ := hinj x x y y hxy
    simp [h1]
  | [x], [y1, y2] =>
    simp [merkleStep] at hx hy
    rcases hy with ⟨hy1, hy2⟩
    rw [← hx] at hy1
    have hxy := (List.cons.inj hy1).1.symm
    have ⟨h1, h2⟩ := hinj x x y1 y2 hxy
    have heq : y1 = y2 := h1.symm.trans h2
    subst heq
    simp at hy2
  | [x], y1 :: y2 :: y3 :: yrest =>
    simp [merkleStep] at hx hy
    rcases hy with ⟨hy1, _⟩
    rw [← hx] at hy1
    have htail := (List.cons.inj hy1).2
    have hlen := congrArg List.length htail
    rw [merkleStep_length] at hlen
    simp at hlen
    omega
  | [x1, x2], [y] =>
    simp [merkleStep] at hx hy
    rcases hx with ⟨hx1, hx2⟩
    rw [← hy] at hx1
    have hxy := (List.cons.inj hx1).1
    have ⟨h1, h2⟩ := hinj x1 x2 y y hxy
    have heq : x1 = x2 := h1.trans h2.symm
    subst heq
    simp at hx2
  | x1 :: x2 :: x3 :: xrest, [y] =>
    simp [merkleStep] at hx hy
    rcases hx with ⟨hx1, _⟩
    rw [← hy] at hx1
    have htail := (List.cons.inj hx1).2
    have hlen := congrArg List.length htail
    rw [merkleStep_length] at hlen
    simp at hlen
    omega
  | x1 :: x2 :: xrest, y1 :: y2 :: yrest =>
    simp only [merkleStep] at hx hy
    have hx' : compress x1 x2 :: (merkleStep compress xrest).1 = r ∧
               ((x1 == x2) || (merkleStep compress xrest).2) = false :=
      Prod.mk.inj hx
    have hy' : compress y1 y2 :: (merkleStep compress yrest).1 = r ∧
               ((y1 == y2) || (merkleStep compress yrest).2) = false :=
      Prod.mk.inj hy
    have hcons : compress x1 x2 :: (merkleStep compress xrest).1 =
                 compress y1 y2 :: (merkleStep compress yrest).1 :=
      hx'.1.trans hy'.1.symm
    have ⟨hhead, htail⟩ := List.cons.inj hcons
    have ⟨h1, h2⟩ := hinj x1 x2 y1 y2 hhead
    have hmx : (merkleStep compress xrest).2 = false := (Bool.or_eq_false_iff.mp hx'.2).2
    have hmy : (merkleStep compress yrest).2 = false := (Bool.or_eq_false_iff.mp hy'.2).2
    have hrest : xrest = yrest :=
      merkleStep_injective_of_no_mutation_strong compress hinj xrest yrest
        (merkleStep compress xrest).1
        (Prod.ext rfl hmx)
        (Prod.ext htail.symm hmy)
    rw [h1, h2, hrest]

/-- Single-level non-malleability theorem for `merkleStep`. -/
theorem merkleStep_injective_of_no_mutation [BEq α] [LawfulBEq α]
    (compress : α → α → α)
    (hinj : ∀ a b c d, compress a b = compress c d → a = c ∧ b = d)
    (xs ys : List α) (r : List α)
    (hx : merkleStep compress xs = (r, false))
    (hy : merkleStep compress ys = (r, false))
    (_hlen : xs.length = ys.length) :
    xs = ys :=
  merkleStep_injective_of_no_mutation_strong compress hinj xs ys r hx hy

/-- Number of `merkleStep` reduction rounds for a list of length `n`. -/
def merkleDepth (n : Nat) : Nat :=
  if n ≤ 1 then 0 else 1 + merkleDepth ((n + 1) / 2)
termination_by n
decreasing_by omega

/-- Full Merkle tree non-malleability for non-empty lists of equal tree depth:
    assuming no compression collisions, if `xs` and `ys` are non-empty, have the
    same tree depth, produce the same root, and neither sets `mutated`, then
    `xs = ys` (even if `xs.length` and `ys.length` differ, ruling out all
    CVE-2012-2459 tail-duplication attacks at any tree level). -/
theorem computeMerkleRootGeneric_injective_of_same_depth [BEq α] [LawfulBEq α]
    (compress : α → α → α) (default : α)
    (hinj : ∀ a b c d, compress a b = compress c d → a = c ∧ b = d)
    (d : Nat) :
    ∀ (xs ys : List α) (r : α),
      xs ≠ [] → ys ≠ [] →
      merkleDepth xs.length = d →
      merkleDepth ys.length = d →
      computeMerkleRootGeneric compress default xs = (r, false) →
      computeMerkleRootGeneric compress default ys = (r, false) →
      xs = ys := by
  induction d with
  | zero =>
    intro xs ys r hx_ne hy_ne hdx hdy hx hy
    match xs, ys with
    | [], _ => contradiction
    | _, [] => contradiction
    | [x], [y] =>
      simp only [computeMerkleRootGeneric] at hx hy
      have h1 := (Prod.mk.inj hx).1
      have h2 := (Prod.mk.inj hy).1
      rw [h1.trans h2.symm]
    | _ :: _ :: _, _ =>
      rw [merkleDepth] at hdx
      split at hdx <;> simp at *
    | _, _ :: _ :: _ =>
      rw [merkleDepth] at hdy
      split at hdy <;> simp at *
  | succ k ih =>
    intro xs ys r hx_ne hy_ne hdx hdy hx hy
    match xs, ys with
    | [], _ => contradiction
    | _, [] => contradiction
    | [_], _ =>
      rw [merkleDepth] at hdx
      simp at hdx
    | _, [_] =>
      rw [merkleDepth] at hdy
      simp at hdy
    | x1 :: x2 :: xrest, y1 :: y2 :: yrest =>
      rw [computeMerkleRootGeneric] at hx
      rw [computeMerkleRootGeneric] at hy
      have hx' := Prod.mk.inj hx
      have hy' := Prod.mk.inj hy
      have ⟨hstep_x, hrec_x⟩ := Bool.or_eq_false_iff.mp hx'.2
      have ⟨hstep_y, hrec_y⟩ := Bool.or_eq_false_iff.mp hy'.2
      let nx := (merkleStep compress (x1 :: x2 :: xrest)).1
      let ny := (merkleStep compress (y1 :: y2 :: yrest)).1
      have hnx_len : nx.length = ((x1 :: x2 :: xrest).length + 1) / 2 :=
        merkleStep_length compress (x1 :: x2 :: xrest)
      have hny_len : ny.length = ((y1 :: y2 :: yrest).length + 1) / 2 :=
        merkleStep_length compress (y1 :: y2 :: yrest)
      have hnx_ne : nx ≠ [] := by
        intro hnil
        rw [hnil] at hnx_len
        simp at hnx_len
        omega
      have hny_ne : ny ≠ [] := by
        intro hnil
        rw [hnil] at hny_len
        simp at hny_len
        omega
      have hdx' : merkleDepth nx.length = k := by
        rw [merkleDepth] at hdx
        have hgt : ¬ (x1 :: x2 :: xrest).length ≤ 1 := by simp
        simp only [hgt, ↓reduceIte] at hdx
        rw [hnx_len]
        omega
      have hdy' : merkleDepth ny.length = k := by
        rw [merkleDepth] at hdy
        have hgt : ¬ (y1 :: y2 :: yrest).length ≤ 1 := by simp
        simp only [hgt, ↓reduceIte] at hdy
        rw [hny_len]
        omega
      have hnext_eq : nx = ny :=
        ih nx ny r hnx_ne hny_ne hdx' hdy'
          (Prod.ext hx'.1 hrec_x)
          (Prod.ext hy'.1 hrec_y)
      exact merkleStep_injective_of_no_mutation_strong compress hinj
        (x1 :: x2 :: xrest) (y1 :: y2 :: yrest) nx
        (Prod.ext rfl hstep_x)
        (Prod.ext hnext_eq.symm hstep_y)

/-- **CVE-2012-2459 Non-Malleability Theorem**: assuming pair-compression
    `compress` is collision-free (injective), two lists of the same length that
    produce the same Merkle root with `mutated = false` must be identical. -/
theorem computeMerkleRootGeneric_injective_of_no_mutation [BEq α] [LawfulBEq α]
    (compress : α → α → α) (default : α)
    (hinj : ∀ a b c d, compress a b = compress c d → a = c ∧ b = d)
    (xs ys : List α) (r : α)
    (hlen : xs.length = ys.length)
    (hx : computeMerkleRootGeneric compress default xs = (r, false))
    (hy : computeMerkleRootGeneric compress default ys = (r, false)) :
    xs = ys := by
  cases xs with
  | nil =>
    cases ys with
    | nil => rfl
    | cons _ _ => simp at hlen
  | cons x xrest =>
    cases ys with
    | nil => simp at hlen
    | cons y yrest =>
      exact computeMerkleRootGeneric_injective_of_same_depth compress default hinj
        (merkleDepth (x :: xrest).length)
        (x :: xrest) (y :: yrest) r
        (List.cons_ne_nil _ _) (List.cons_ne_nil _ _)
        rfl (by rw [← hlen]) hx hy

/-! ### Witness Merkle Root Coinbase Independence -/

/-- Changing the coinbase transaction's wtxid (index 0) does not affect
    `blockWitnessMerkleRoot`. -/
theorem witnessMerkleRoot_coinbase_independent (cb₁ cb₂ : Hash256) (rest : List Hash256) :
    blockWitnessMerkleRoot (cb₁ :: rest) = blockWitnessMerkleRoot (cb₂ :: rest) :=
  rfl

/-- Updating index 0 via `List.set` does not affect `blockWitnessMerkleRoot`. -/
theorem witnessMerkleRoot_set_coinbase (wtxids : List Hash256) (h : Hash256) :
    blockWitnessMerkleRoot (wtxids.set 0 h) = blockWitnessMerkleRoot wtxids := by
  cases wtxids <;> rfl

end BlockCheck
