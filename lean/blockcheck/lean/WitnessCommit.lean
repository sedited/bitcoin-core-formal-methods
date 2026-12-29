import BlockTypes

namespace BlockCheck

/-- BIP 141 witness commitment scriptPubKey predicate, matching
    `GetWitnessCommitmentIndex` in `src/consensus/validation.h`:
    length ≥ 38 (`MINIMUM_WITNESS_COMMITMENT`) and 6-byte prefix
    `[0x6a, 0x24, 0xaa, 0x21, 0xa9, 0xed]` (`WITNESS_COMMITMENT_PREFIX`). -/
def isWitnessCommitmentScript (s : List UInt8) : Bool :=
  s.length >= MINIMUM_WITNESS_COMMITMENT && s.take 6 == WITNESS_COMMITMENT_PREFIX

/-- Tail-recursive scan over coinbase `vout` scriptPubKeys matching the loop in
    `GetWitnessCommitmentIndex` (`src/consensus/validation.h`). -/
def getWitnessCommitmentIndexAux (idx : Nat) (best : Int) : List (List UInt8) → Int
  | [] => best
  | s :: rest =>
    let best' := if isWitnessCommitmentScript s then (idx : Int) else best
    getWitnessCommitmentIndexAux (idx + 1) best' rest

/-- Return the highest index `i` in `voutScripts` where
    `isWitnessCommitmentScript (voutScripts[i]) = true`, or
    `NO_WITNESS_COMMITMENT` (`-1`) if none exists. Exact match to
    `GetWitnessCommitmentIndex` in Bitcoin Core. -/
def getWitnessCommitmentIndex (voutScripts : List (List UInt8)) : Int :=
  getWitnessCommitmentIndexAux 0 NO_WITNESS_COMMITMENT voutScripts

/-- Extract the 32-byte witness commitment hash at bytes `[6..38)` of a
    witness commitment scriptPubKey, matching `scriptPubKey[6]` in
    `CheckWitnessMalleation` (`src/validation.cpp`). -/
def extractCommitmentHash (s : List UInt8) : List UInt8 :=
  (s.drop 6).take 32

/-! ### Helper Lemmas -/

theorem getWitnessCommitmentIndexAux_append (idx : Nat) (best : Int)
    (xs ys : List (List UInt8)) :
    getWitnessCommitmentIndexAux idx best (xs ++ ys) =
      getWitnessCommitmentIndexAux (idx + xs.length)
        (getWitnessCommitmentIndexAux idx best xs) ys := by
  induction xs generalizing idx best with
  | nil => simp [getWitnessCommitmentIndexAux]
  | cons s rest ih =>
    simp only [List.cons_append, List.length_cons, getWitnessCommitmentIndexAux]
    rw [ih]
    congr 1
    omega

/-- Complete structural characterization of `getWitnessCommitmentIndexAux`:
    either no element of `vs` is a witness commitment script (and `best` is
    returned unchanged), or there is a unique highest matching index `k` in
    `vs` and `idx + k` is returned. -/
theorem getWitnessCommitmentIndexAux_spec (idx : Nat) (best : Int)
    (vs : List (List UInt8)) :
    (getWitnessCommitmentIndexAux idx best vs = best ∧
      ∀ s ∈ vs, isWitnessCommitmentScript s = false) ∨
    (∃ k, k < vs.length ∧
      getWitnessCommitmentIndexAux idx best vs = (idx + k : Int) ∧
      isWitnessCommitmentScript (vs[k]!) = true ∧
      ∀ j, k < j → j < vs.length → isWitnessCommitmentScript (vs[j]!) = false) := by
  induction vs generalizing idx best with
  | nil =>
    left
    exact ⟨rfl, fun _ h => nomatch h⟩
  | cons s rest ih =>
    simp only [getWitnessCommitmentIndexAux]
    let best' : Int := if isWitnessCommitmentScript s then (idx : Int) else best
    rcases ih (idx + 1) best' with ⟨hres, hnone⟩ | ⟨k, hk_lt, hres, hk_match, hk_max⟩
    · cases hs : isWitnessCommitmentScript s
      · left
        refine ⟨?_, ?_⟩
        · simpa [best', hs] using hres
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hmem
          · exact hs
          · exact hnone x hmem
      · right
        refine ⟨0, Nat.zero_lt_succ _, ?_, ?_, ?_⟩
        · simp only [best', hs, ↓reduceIte] at hres ⊢
          rw [hres]
          omega
        · simpa using hs
        · intro j hj_pos hj_lt
          cases j with
          | zero => omega
          | succ j' =>
            have hj'_lt : j' < rest.length := by simp at hj_lt; omega
            have hmem : rest[j']! ∈ rest := by
              rw [getElem!_pos rest j' hj'_lt]
              exact List.getElem_mem hj'_lt
            simpa using hnone (rest[j']!) hmem
    · right
      refine ⟨k + 1, Nat.succ_lt_succ hk_lt, ?_, ?_, ?_⟩
      · rw [hres]
        omega
      · simpa using hk_match
      · intro j hj_gt hj_lt
        cases j with
        | zero => omega
        | succ j' =>
          have hj'_gt : k < j' := by omega
          have hj'_lt : j' < rest.length := by simp at hj_lt; omega
          simpa using hk_max j' hj'_gt hj'_lt

/-! ### Main BIP 141 Witness Commitment Theorems -/

/-- `getWitnessCommitmentIndex vs = -1` if and only if no coinbase output
    matches the BIP 141 witness commitment pattern. -/
theorem witnessCommit_none_iff (vs : List (List UInt8)) :
    getWitnessCommitmentIndex vs = -1 ↔
      ∀ s ∈ vs, isWitnessCommitmentScript s = false := by
  unfold getWitnessCommitmentIndex NO_WITNESS_COMMITMENT
  rcases getWitnessCommitmentIndexAux_spec 0 (-1) vs with
    ⟨hres, hnone⟩ | ⟨k, hk_lt, hres, hk_match, _⟩
  · constructor
    · intro _; exact hnone
    · intro _; exact hres
  · constructor
    · intro hneg
      rw [hres] at hneg
      omega
    · intro hnone
      have hmem : vs[k]! ∈ vs := by
        rw [getElem!_pos vs k hk_lt]
        exact List.getElem_mem hk_lt
      have hf := hnone (vs[k]!) hmem
      rw [hk_match] at hf
      exact absurd hf (by decide)

/-- **BIP 141 Decoy-Resistance (`last wins`)**: if `s` is a valid witness
    commitment script, then `getWitnessCommitmentIndex (pfx ++ [s]) = pfx.length`
    regardless of any decoy witness commitments in `pfx`. -/
theorem witnessCommit_last_wins (pfx : List (List UInt8)) (s : List UInt8)
    (hs : isWitnessCommitmentScript s = true) :
    getWitnessCommitmentIndex (pfx ++ [s]) = (pfx.length : Int) := by
  unfold getWitnessCommitmentIndex
  rw [getWitnessCommitmentIndexAux_append]
  simp [getWitnessCommitmentIndexAux, hs]

/-- Whenever `getWitnessCommitmentIndex vs = i` with `i ≥ 0`, `i` is in bounds,
    points to a valid witness commitment script, and no strictly larger index
    matches. -/
theorem witnessCommit_in_bounds (vs : List (List UInt8)) (i : Int)
    (hi : getWitnessCommitmentIndex vs = i) (hge : i ≥ 0) :
    i.toNat < vs.length ∧
    isWitnessCommitmentScript (vs[i.toNat]!) = true ∧
    ∀ j, i.toNat < j → j < vs.length → isWitnessCommitmentScript (vs[j]!) = false := by
  unfold getWitnessCommitmentIndex NO_WITNESS_COMMITMENT at hi
  rcases getWitnessCommitmentIndexAux_spec 0 (-1) vs with
    ⟨hres, _⟩ | ⟨k, hk_lt, hres, hk_match, hk_max⟩
  · rw [hres] at hi
    omega
  · rw [hres] at hi
    have hk_eq : i.toNat = k := by omega
    rw [hk_eq]
    exact ⟨hk_lt, hk_match, hk_max⟩

/-- Any script shorter than 38 bytes (`MINIMUM_WITNESS_COMMITMENT`) fails
    `isWitnessCommitmentScript`. -/
theorem isWitnessCommitmentScript_of_short (s : List UInt8) (hshort : s.length < 38) :
    isWitnessCommitmentScript s = false := by
  unfold isWitnessCommitmentScript MINIMUM_WITNESS_COMMITMENT
  have hge : ¬ (s.length ≥ 38) := by omega
  simp [hge]

/-- Scripts shorter than 38 bytes are never selected by
    `getWitnessCommitmentIndex`. -/
theorem witnessCommit_ignores_short (vs : List (List UInt8)) (i : Int)
    (hi : getWitnessCommitmentIndex vs = i) (hge : i ≥ 0) :
    (vs[i.toNat]!).length ≥ 38 := by
  have ⟨_, hmatch, _⟩ := witnessCommit_in_bounds vs i hi hge
  unfold isWitnessCommitmentScript MINIMUM_WITNESS_COMMITMENT at hmatch
  have hlen := (Bool.and_eq_true _ _).mp hmatch |>.1
  exact of_decide_eq_true hlen

/-- If every script in `vs` has length `< 38`, no witness commitment is found. -/
theorem witnessCommit_all_short_none (vs : List (List UInt8))
    (hshort : ∀ s ∈ vs, s.length < 38) :
    getWitnessCommitmentIndex vs = -1 :=
  (witnessCommit_none_iff vs).mpr fun s hs =>
    isWitnessCommitmentScript_of_short s (hshort s hs)

/-- Appending a script shorter than 38 bytes cannot displace an earlier witness
    commitment. -/
theorem witnessCommit_append_short (pfx : List (List UInt8)) (s : List UInt8)
    (hshort : s.length < 38) :
    getWitnessCommitmentIndex (pfx ++ [s]) = getWitnessCommitmentIndex pfx := by
  unfold getWitnessCommitmentIndex
  rw [getWitnessCommitmentIndexAux_append]
  simp [getWitnessCommitmentIndexAux, isWitnessCommitmentScript_of_short s hshort]

/-- Every script passing `isWitnessCommitmentScript` yields a 32-byte hash
    from `extractCommitmentHash`. -/
theorem extractCommitmentHash_length (s : List UInt8)
    (hs : isWitnessCommitmentScript s = true) :
    (extractCommitmentHash s).length = 32 := by
  unfold isWitnessCommitmentScript MINIMUM_WITNESS_COMMITMENT at hs
  have hlen : s.length ≥ 38 := of_decide_eq_true ((Bool.and_eq_true _ _).mp hs).1
  unfold extractCommitmentHash
  simp only [List.length_take, List.length_drop]
  omega

end BlockCheck
