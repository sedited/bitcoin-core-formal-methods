import Gcs.Decode

namespace GcsBasic

open Bytes Bip158 GcsCore GcsBuild

theorem mem_emplace (l : List (List UInt8)) (e x : List UInt8) : x ∈ emplace l e ↔ x ∈ l ∨ x = e := by
  unfold emplace
  split
  · next h =>
    constructor
    · exact Or.inl
    · rintro (h' | h')
      · exact h'
      · rw [h']; exact h
  · simp

theorem nodup_emplace (l : List (List UInt8)) (e : List UInt8) (h : l.Nodup) : (emplace l e).Nodup := by
  unfold emplace
  split
  · exact h
  · next hn =>
    rw [List.nodup_append]
    refine ⟨h, List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩, ?_⟩
    intro a ha b hb
    rw [List.mem_singleton] at hb
    rw [hb]
    intro e'
    rw [e'] at ha
    exact hn ha

theorem fold_inner (keep : List UInt8 → Bool) : ∀ (scripts : List (List UInt8)) (s : List (List UInt8)), s.Nodup →
    (scripts.foldl (fun s script => if keep script then s else emplace s script) s).Nodup ∧
    ∀ x, x ∈ scripts.foldl (fun s script => if keep script then s else emplace s script) s ↔
      x ∈ s ∨ (x ∈ scripts ∧ keep x = false)
  | [], s, h => ⟨h, fun x => by simp⟩
  | sc :: scs, s, h => by
    simp only [List.foldl_cons]
    by_cases hk : keep sc = true
    · rw [ite_eq_left hk]
      obtain ⟨h1, h2⟩ := fold_inner keep scs s h
      refine ⟨h1, fun x => ?_⟩
      rw [h2]
      constructor
      · rintro (a | ⟨b, c⟩)
        · exact Or.inl a
        · exact Or.inr ⟨List.mem_cons_of_mem _ b, c⟩
      · rintro (a | ⟨b, c⟩)
        · exact Or.inl a
        · rcases List.mem_cons.mp b with e | b
          · subst e; rw [hk] at c; cases c
          · exact Or.inr ⟨b, c⟩
    · rw [ite_eq_right hk]
      obtain ⟨h1, h2⟩ := fold_inner keep scs (emplace s sc) (nodup_emplace s sc h)
      refine ⟨h1, fun x => ?_⟩
      rw [h2, mem_emplace]
      constructor
      · rintro ((a | e) | ⟨b, c⟩)
        · exact Or.inl a
        · subst e
          exact Or.inr ⟨List.mem_cons_self, by simpa using hk⟩
        · exact Or.inr ⟨List.mem_cons_of_mem _ b, c⟩
      · rintro (a | ⟨b, c⟩)
        · exact Or.inl (Or.inl a)
        · rcases List.mem_cons.mp b with e | b
          · exact Or.inl (Or.inr e)
          · exact Or.inr ⟨b, c⟩

theorem fold_outer (keep : List UInt8 → Bool) : ∀ (groups : List (List (List UInt8))) (s : List (List UInt8)), s.Nodup →
    (groups.foldl (fun s g => g.foldl (fun s script => if keep script then s else emplace s script) s) s).Nodup ∧
    ∀ x, x ∈ groups.foldl (fun s g => g.foldl (fun s script => if keep script then s else emplace s script) s) s ↔
      x ∈ s ∨ (x ∈ groups.flatten ∧ keep x = false)
  | [], s, h => ⟨h, fun x => by simp⟩
  | g :: gs, s, h => by
    simp only [List.foldl_cons]
    obtain ⟨a1, a2⟩ := fold_inner keep g s h
    obtain ⟨b1, b2⟩ := fold_outer keep gs _ a1
    refine ⟨b1, fun x => ?_⟩
    rw [b2, a2, List.flatten_cons, List.mem_append]
    constructor
    · rintro ((a | ⟨b, c⟩) | ⟨b, c⟩)
      · exact Or.inl a
      · exact Or.inr ⟨Or.inl b, c⟩
      · exact Or.inr ⟨Or.inr b, c⟩
    · rintro (a | ⟨(b | b), c⟩)
      · exact Or.inl (Or.inl a)
      · exact Or.inl (Or.inr ⟨b, c⟩)
      · exact Or.inr ⟨b, c⟩

theorem BasicFilterElements_spec (vtx vtxundo : List (List (List UInt8))) :
    (BasicFilterElements vtx vtxundo).Nodup ∧
    ∀ x, x ∈ BasicFilterElements vtx vtxundo ↔
      (x ∈ vtx.flatten ∧ x ≠ [] ∧ x.head? ≠ some GcsCore.OP_RETURN) ∨ (x ∈ vtxundo.flatten ∧ x ≠ []) := by
  obtain ⟨a1, a2⟩ := fold_outer (fun s => s.isEmpty || s.headD 0 == GcsCore.OP_RETURN) vtx [] List.nodup_nil
  obtain ⟨b1, b2⟩ := fold_outer (fun s => s.isEmpty) vtxundo _ a1
  refine ⟨b1, fun x => ?_⟩
  unfold BasicFilterElements
  rw [b2, a2]
  have k1 : ((x.isEmpty || x.headD 0 == GcsCore.OP_RETURN) = false) ↔ (x ≠ [] ∧ x.head? ≠ some GcsCore.OP_RETURN) := by
    cases x with
    | nil => simp
    | cons a r => simp
  have k2 : (x.isEmpty = false) ↔ x ≠ [] := by cases x <;> simp
  rw [k1, k2]
  simp

theorem basicItems_mem (outs prevs : List (List UInt8)) (x : List UInt8) :
    x ∈ basicItems outs prevs ↔ (x ∈ outs ∧ x ≠ [] ∧ x.head? ≠ some Bip158.OP_RETURN) ∨ (x ∈ prevs ∧ x ≠ []) := by
  unfold basicItems
  rw [List.mem_append, List.mem_filter, List.mem_filter]
  cases x with
  | nil => simp
  | cons a r => simp

theorem mem_dedup (l : List (List UInt8)) (x : List UInt8) : x ∈ dedup l ↔ x ∈ l := by
  induction l with
  | nil => simp [dedup]
  | cons y ys ih =>
    unfold dedup
    split
    · next h =>
      rw [ih]
      constructor
      · exact List.mem_cons_of_mem _
      · intro hx
        rcases List.mem_cons.mp hx with e | hx
        · rw [e]; exact h
        · exact hx
    · rw [List.mem_cons, List.mem_cons, ih]

theorem nodup_dedup (l : List (List UInt8)) : (dedup l).Nodup := by
  induction l with
  | nil => simp [dedup]
  | cons y ys ih =>
    unfold dedup
    split
    · exact ih
    · next h =>
      rw [List.nodup_cons, mem_dedup]
      exact ⟨h, ih⟩

theorem insertSorted_perm (x : Nat) (l : List Nat) : (Bip158.insertSorted x l).Perm (x :: l) := by
  induction l with
  | nil => exact List.Perm.refl _
  | cons y ys ih =>
    simp only [Bip158.insertSorted]
    split
    · exact List.Perm.refl _
    · exact (List.Perm.cons y ih).trans (List.Perm.swap x y ys)

theorem sort_perm (l : List Nat) : (Bip158.sort l).Perm l := by
  induction l with
  | nil => exact List.Perm.refl _
  | cons x xs ih => exact (insertSorted_perm x _).trans (List.Perm.cons x ih)

theorem insertSorted_sorted (x : Nat) (l : List Nat) (h : l.Pairwise (· ≤ ·)) :
    (Bip158.insertSorted x l).Pairwise (· ≤ ·) := by
  induction l with
  | nil => simp [Bip158.insertSorted]
  | cons y ys ih =>
    simp only [Bip158.insertSorted]
    rw [List.pairwise_cons] at h
    split
    · next hxy =>
      rw [List.pairwise_cons]
      refine ⟨?_, List.pairwise_cons.mpr h⟩
      intro z hz
      rcases List.mem_cons.mp hz with e | hz
      · omega
      · have := h.1 z hz; omega
    · next hxy =>
      rw [List.pairwise_cons]
      refine ⟨?_, ih h.2⟩
      intro z hz
      rcases List.mem_cons.mp ((insertSorted_perm x ys).subset hz) with e | hz
      · omega
      · exact h.1 z hz

theorem sort_sorted (l : List Nat) : (Bip158.sort l).Pairwise (· ≤ ·) := by
  induction l with
  | nil => simp [Bip158.sort]
  | cons x xs ih => exact insertSorted_sorted x _ ih

theorem sort_perm_eq (l1 l2 : List Nat) (h : l1.Perm l2) : Bip158.sort l1 = Bip158.sort l2 :=
  List.Perm.eq_of_pairwise (fun _ _ _ _ h1 h2 => Nat.le_antisymm h1 h2) (sort_sorted l1) (sort_sorted l2)
    ((sort_perm l1).trans (h.trans (sort_perm l2).symm))

theorem constructGcs_perm (key : List UInt8) (P M : Nat) (l1 l2 : List (List UInt8)) (h : l1.Perm l2) :
    constructGcs key P M l1 = constructGcs key P M l2 := by
  unfold constructGcs hashedSetConstruct
  rw [h.length_eq, sort_perm_eq _ _ (h.map _)]

theorem le64bytes_le64 (bs : List UInt8) (h : bs.length = 8) : le64bytes (le64 bs) = bs :=
  Bytes.le64bytes_le64_list bs h

theorem basic_key (hash : List UInt8) (hh : 16 ≤ hash.length) :
    le64bytes (BuildParams hash).m_siphash_k0 ++ le64bytes (BuildParams hash).m_siphash_k1 = hash.take 16 := by
  simp only [BuildParams, Common.SipHash.getUint64LE]
  rw [le64bytes_le64 _ (by simp; omega), le64bytes_le64 _ (by simp; omega)]
  rw [show 16 = 8 + 8 from rfl, List.take_add]
  simp

theorem BlockFilter_basic_eq_spec (block_hash : List UInt8) (hh : 16 ≤ block_hash.length)
    (vtx vtxundo : List (List (List UInt8))) (hN : (BasicFilterElements vtx vtxundo).length < 2 ^ 32) :
    ∃ f, BlockFilter block_hash vtx vtxundo = some f ∧
      f.m_encoded = basicFilter block_hash vtx.flatten vtxundo.flatten := by
  obtain ⟨f, h1, h2, _⟩ := build_spec (BuildParams block_hash) (BasicFilterElements vtx vtxundo) hN (by show (19 : UInt8).toNat < 64; decide)
  refine ⟨f, h1, ?_⟩
  rw [h2, basic_key _ hh]
  unfold basicFilter
  have hp : (BuildParams block_hash).m_P.toNat = basicP := rfl
  have hm : (BuildParams block_hash).m_M.toNat = basicM := rfl
  rw [hp, hm]
  apply constructGcs_perm
  obtain ⟨n1, m1⟩ := BasicFilterElements_spec vtx vtxundo
  rw [List.perm_ext_iff_of_nodup n1 (nodup_dedup _)]
  intro x
  rw [m1, mem_dedup, basicItems_mem]
  rfl

theorem constructGcs_order (key : List UInt8) (P M : Nat) (l1 l2 : List (List UInt8)) (h1 : l1.Nodup) (h2 : l2.Nodup)
    (h : ∀ x, x ∈ l1 ↔ x ∈ l2) : constructGcs key P M l1 = constructGcs key P M l2 :=
  constructGcs_perm key P M l1 l2 ((List.perm_ext_iff_of_nodup h1 h2).mpr h)

end GcsBasic
