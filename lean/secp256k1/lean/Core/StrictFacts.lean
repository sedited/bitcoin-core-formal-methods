import Core.StrictImpl

namespace Core

structure Strict (sig : List UInt8) (ht : UInt8) : Prop where
  len9 : 8 ≤ sig.length
  len73 : sig.length ≤ 72
  b0 : sig[0]? = some 0x30
  b1 : (sig.getD 1 0).toNat = sig.length - 2
  b2 : sig[2]? = some 0x02
  lenR1 : 1 ≤ (sig.getD 3 0).toNat
  sTag : sig[(sig.getD 3 0).toNat + 4]? = some 0x02
  lenS1 : 1 ≤ (sig.getD ((sig.getD 3 0).toNat + 5) 0).toNat
  total : (sig.getD 3 0).toNat + (sig.getD ((sig.getD 3 0).toNat + 5) 0).toNat + 6 = sig.length

theorem at_append (sig : List UInt8) (ht : UInt8) (i : Nat) (h : i < sig.length) :
    at? (sig ++ [ht]) i = some (sig.getD i 0) := by
  simp [at?, List.getElem?_append_left h, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]

theorem getD_some (l : List UInt8) (i : Nat) (h : i < l.length) : l[i]? = some (l.getD i 0) := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]; rfl

theorem ite_false_ne {α : Type} (c : Prop) [Decidable c] (_x : Option α) (y : Option Bool)
    (h : (if c then (some false : Option Bool) else y) = some true) : ¬ c ∧ y = some true := by
  by_cases hc : c
  · simp [hc] at h
  · simp [hc] at h; exact ⟨hc, h⟩

theorem strict_facts (sig : List UInt8) (ht : UInt8) (h : is_valid_sig_encoding (sig ++ [ht]) = some true) :
    Strict sig ht := by
  have hlen : (sig ++ [ht]).length = sig.length + 1 := by simp
  unfold is_valid_sig_encoding at h
  simp only [hlen] at h
  obtain ⟨c1, h⟩ := ite_false_ne _ (none : Option Unit) _ h
  obtain ⟨c2, h⟩ := ite_false_ne _ (none : Option Unit) _ h
  simp only [at_append sig ht 0 (by omega), Option.bind_eq_bind, Option.bind_some] at h
  obtain ⟨c3, h⟩ := ite_false_ne _ (none : Option Unit) _ h
  simp only [at_append sig ht 1 (by omega), Option.bind_some] at h
  obtain ⟨c4, h⟩ := ite_false_ne _ (none : Option Unit) _ h
  simp only [at_append sig ht 3 (by omega), Option.bind_some] at h
  obtain ⟨c5, h⟩ := ite_false_ne _ (none : Option Unit) _ h
  have h5 : 5 + (sig.getD 3 0).toNat < sig.length := by
    rcases Nat.lt_or_ge (5 + (sig.getD 3 0).toNat) sig.length with h5 | h5
    · exact h5
    · exfalso
      have e : 5 + (sig.getD 3 0).toNat = sig.length := by omega
      have ha : at? (sig ++ [ht]) (5 + (sig.getD 3 0).toNat) = some ht := by rw [e]; simp [at?]
      simp only [ha, Option.bind_some] at h
      obtain ⟨c6, _⟩ := ite_false_ne _ (none : Option Unit) _ h
      omega
  simp only [at_append sig ht (5 + (sig.getD 3 0).toNat) h5, Option.bind_some] at h
  obtain ⟨c6, h⟩ := ite_false_ne _ (none : Option Unit) _ h
  simp only [at_append sig ht 2 (by omega), Option.bind_some] at h
  obtain ⟨c7, h⟩ := ite_false_ne _ (none : Option Unit) _ h
  obtain ⟨c8, h⟩ := ite_false_ne _ (none : Option Unit) _ h
  simp only [at_append sig ht 4 (by omega), Option.bind_some] at h
  obtain ⟨c9, h⟩ := ite_false_ne _ (none : Option Unit) _ h
  have hS : sig[(sig.getD 3 0).toNat + 4]? = some 0x02 ∧
      1 ≤ (sig.getD ((sig.getD 3 0).toNat + 5) 0).toNat := by
    have hg4 : sig[(sig.getD 3 0).toNat + 4]? = some (sig.getD ((sig.getD 3 0).toNat + 4) 0) := getD_some _ _ (by omega)
    split at h
    · simp only [at_append sig ht 5 (by omega), Option.bind_some] at h
      obtain ⟨_, h⟩ := ite_false_ne _ (none : Option Unit) _ h
      simp only [at_append sig ht ((sig.getD 3 0).toNat + 4) (by omega), Option.bind_some] at h
      obtain ⟨c10, h⟩ := ite_false_ne _ (none : Option Unit) _ h
      obtain ⟨c11, _⟩ := ite_false_ne _ (none : Option Unit) _ h
      refine ⟨?_, ?_⟩
      · rw [hg4]; simp only [Classical.not_not] at c10; rw [c10]
      · rw [Nat.add_comm _ 5]; omega
    · simp only [at_append sig ht ((sig.getD 3 0).toNat + 4) (by omega), Option.bind_some] at h
      obtain ⟨c10, h⟩ := ite_false_ne _ (none : Option Unit) _ h
      obtain ⟨c11, _⟩ := ite_false_ne _ (none : Option Unit) _ h
      refine ⟨?_, ?_⟩
      · rw [hg4]; simp only [Classical.not_not] at c10; rw [c10]
      · rw [Nat.add_comm _ 5]; omega
  have hg0 : sig[0]? = some (sig.getD 0 0) := getD_some _ _ (by omega)
  have hg2 : sig[2]? = some (sig.getD 2 0) := getD_some _ _ (by omega)
  exact {
    len9 := by omega
    len73 := by omega
    b0 := by rw [hg0]; simp only [Classical.not_not] at c3; rw [c3]
    b1 := by omega
    b2 := by rw [hg2]; simp only [Classical.not_not] at c7; rw [c7]
    lenR1 := by omega
    sTag := hS.1
    lenS1 := hS.2
    total := by rw [Nat.add_comm 5] at c6; omega }

end Core
