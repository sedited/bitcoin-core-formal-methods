import ClusterLinearize.Proofs

open Common

namespace ClusterLinearize

@[simp] theorem ite_pure_yield {β : Type} (c : Prop) [Decidable c] (a b : β) :
    (if c then (pure (ForInStep.yield a) : Id (ForInStep β)) else pure (ForInStep.yield b)) =
      pure (ForInStep.yield (if c then a else b)) := by
  split <;> rfl

theorem maskHas_or (a b x : Nat) : maskHas (a ||| b) x = (maskHas a x || maskHas b x) := by
  rw [maskHas_eq_testBit, maskHas_eq_testBit, maskHas_eq_testBit, Nat.testBit_or]

theorem maskHas_and (a b x : Nat) : maskHas (a &&& b) x = (maskHas a x && maskHas b x) := by
  rw [maskHas_eq_testBit, maskHas_eq_testBit, maskHas_eq_testBit, Nat.testBit_and]

theorem maskHas_maskSub (a b x : Nat) : maskHas (maskSub a b) x = (maskHas a x && !maskHas b x) := by
  unfold maskSub
  rw [maskHas_eq_testBit, maskHas_eq_testBit, maskHas_eq_testBit, Nat.testBit_xor, Nat.testBit_and]
  cases a.testBit x <;> cases b.testBit x <;> rfl

theorem maskHas_one_shift (i x : Nat) : maskHas (1 <<< i) x = decide (i = x) := by
  have h := maskHas_maskSet 0 i x
  unfold maskSet at h
  rw [Nat.zero_or, maskHas_zero] at h
  simpa using h

theorem maskHas_maskReset (m i x : Nat) : maskHas (maskReset m i) x = (maskHas m x && !decide (i = x)) := by
  unfold maskReset
  rw [maskHas_maskSub, maskHas_one_shift]

theorem maskHas_maskFill (n x : Nat) : maskHas (maskFill n) x = decide (x < n) := by
  unfold maskFill
  rw [maskHas_eq_testBit, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow_sub_one]

theorem mask_ext {a b : Nat} (h : ∀ x, maskHas a x = maskHas b x) : a = b := by
  apply Nat.eq_of_testBit_eq
  intro i
  have := h i
  rwa [maskHas_eq_testBit, maskHas_eq_testBit] at this

theorem mask_ext_iff {a b : Nat} (h : ∀ x, maskHas a x = true ↔ maskHas b x = true) : a = b := by
  apply mask_ext
  intro x
  have := h x
  cases ha : maskHas a x <;> cases hb : maskHas b x <;> simp_all

theorem maskHas_maskSet_iff (m i x : Nat) : maskHas (maskSet m i) x = true ↔ maskHas m x = true ∨ i = x := by
  rw [maskHas_maskSet]; simp

theorem maskHas_or_iff (a b x : Nat) : maskHas (a ||| b) x = true ↔ maskHas a x = true ∨ maskHas b x = true := by
  rw [maskHas_or]; simp

theorem maskHas_and_iff (a b x : Nat) : maskHas (a &&& b) x = true ↔ maskHas a x = true ∧ maskHas b x = true := by
  rw [maskHas_and]; simp

theorem maskHas_maskSub_iff (a b x : Nat) : maskHas (maskSub a b) x = true ↔ maskHas a x = true ∧ maskHas b x = false := by
  rw [maskHas_maskSub]; simp

theorem maskHas_maskReset_iff (m i x : Nat) : maskHas (maskReset m i) x = true ↔ maskHas m x = true ∧ i ≠ x := by
  rw [maskHas_maskReset]; simp

theorem maskHas_one_shift_iff (i x : Nat) : maskHas (1 <<< i) x = true ↔ i = x := by
  rw [maskHas_one_shift]; simp

theorem maskOverlaps_iff (a b : Nat) :
    maskOverlaps a b = true ↔ ∃ x, maskHas a x = true ∧ maskHas b x = true := by
  unfold maskOverlaps
  constructor
  · intro h
    have hne : a &&& b ≠ 0 := by simpa using h
    have hex : ∃ x, (a &&& b).testBit x = true := by
      apply Classical.byContradiction
      intro hno
      apply hne
      apply Nat.eq_of_testBit_eq
      intro i
      simp only [Nat.zero_testBit]
      cases ht : (a &&& b).testBit i
      · rfl
      · exact absurd ⟨i, ht⟩ hno
    rcases hex with ⟨x, hx⟩
    refine ⟨x, ?_, ?_⟩
    · rw [maskHas_eq_testBit]; rw [Nat.testBit_and] at hx; simp_all
    · rw [maskHas_eq_testBit]; rw [Nat.testBit_and] at hx; simp_all
  · rintro ⟨x, hxa, hxb⟩
    have hx : maskHas (a &&& b) x = true := by rw [maskHas_and, hxa, hxb]; rfl
    simp only [bne_iff_ne, ne_eq]
    intro h0
    rw [h0, maskHas_zero] at hx
    contradiction

theorem maskHas_maskSet_self (m i : Nat) : maskHas (maskSet m i) i = true := by
  rw [maskHas_maskSet]; simp

theorem maskFirstAux_spec (m idx : Nat) (hm : m ≠ 0) :
    idx ≤ maskFirstAux m idx ∧ m.testBit (maskFirstAux m idx - idx) = true := by
  induction m using Nat.strongRecOn generalizing idx with
  | ind m ih =>
    unfold maskFirstAux
    simp only [hm, dite_false]
    by_cases hmod : m % 2 = 1
    · simp only [hmod, ite_true, Nat.le_refl, Nat.sub_self, Nat.testBit_zero, true_and]
      simp
    · simp only [hmod, ite_false]
      have hlt : m / 2 < m := Nat.div_lt_self (by omega) (by omega)
      have hm2 : m / 2 ≠ 0 := by omega
      have ⟨h1, h2⟩ := ih (m / 2) hlt (idx + 1) hm2
      refine ⟨by omega, ?_⟩
      have hstep : ∀ k, (m / 2).testBit k = m.testBit (k + 1) := by
        intro k
        rw [Nat.testBit, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
        rw [Nat.pow_succ, Nat.mul_comm, ← Nat.div_div_eq_div_mul]
      rw [hstep] at h2
      have heq : maskFirstAux (m / 2) (idx + 1) - (idx + 1) + 1 = maskFirstAux (m / 2) (idx + 1) - idx := by omega
      rwa [heq] at h2

theorem maskFirst_mem (m : Nat) (hm : m ≠ 0) : maskHas m (maskFirst m) = true := by
  unfold maskFirst
  have ⟨_, h2⟩ := maskFirstAux_spec m 0 hm
  rw [maskHas_eq_testBit]
  simpa using h2

theorem mask_ne_zero_of_mem {m x : Nat} (h : maskHas m x = true) : m ≠ 0 := by
  intro h0; rw [h0, maskHas_zero] at h; contradiction

theorem mask_eq_zero_iff (m : Nat) : m = 0 ↔ ∀ x, maskHas m x = false := by
  constructor
  · intro h x; rw [h, maskHas_zero]
  · intro h; apply mask_ext; intro x; rw [h x, maskHas_zero]

theorem perm_of_nodup_of_mem_iff {l1 l2 : List Nat} (h1 : l1.Nodup) (h2 : l2.Nodup)
    (h : ∀ x, x ∈ l1 ↔ x ∈ l2) : l1.Perm l2 :=
  (List.perm_ext_iff_of_nodup h1 h2).mpr h

theorem maskToList_perm_of_mem_iff {m : Nat} {l : List Nat} (hl : l.Nodup)
    (h : ∀ x, maskHas m x = true ↔ x ∈ l) : (maskToList m).Perm l :=
  perm_of_nodup_of_mem_iff (maskToList_nodup m) hl (fun x => by rw [mem_maskToList_iff]; exact h x)

theorem maskToList_or_perm {a b : Nat} (hdisj : ∀ x, maskHas a x = true → maskHas b x = false) :
    (maskToList (a ||| b)).Perm (maskToList a ++ maskToList b) := by
  apply maskToList_perm_of_mem_iff
  · rw [List.nodup_append]
    refine ⟨maskToList_nodup a, maskToList_nodup b, ?_⟩
    intro x hx y hy hxy
    subst hxy
    rw [mem_maskToList_iff] at hx hy
    rw [hdisj x hx] at hy
    contradiction
  · intro x
    rw [maskHas_or_iff, List.mem_append, mem_maskToList_iff, mem_maskToList_iff]

theorem maskToList_sub_perm {a b : Nat} (hsub : ∀ x, maskHas b x = true → maskHas a x = true) :
    (maskToList a).Perm (maskToList (maskSub a b) ++ maskToList b) := by
  have hnd : (maskToList (maskSub a b) ++ maskToList b).Nodup := by
    rw [List.nodup_append]
    refine ⟨maskToList_nodup _, maskToList_nodup _, ?_⟩
    intro x hx y hy hxy
    subst hxy
    rw [mem_maskToList_iff, maskHas_maskSub_iff] at hx
    rw [mem_maskToList_iff] at hy
    rw [hx.2] at hy
    contradiction
  apply maskToList_perm_of_mem_iff hnd
  intro x
  rw [List.mem_append, mem_maskToList_iff, mem_maskToList_iff, maskHas_maskSub_iff]
  constructor
  · intro h
    by_cases hb : maskHas b x = true
    · exact Or.inr hb
    · exact Or.inl ⟨h, by simpa using hb⟩
  · rintro (⟨h, _⟩ | h)
    · exact h
    · exact hsub x h

def maskFee (g : DepGraph) (m : Nat) : FeeFrac :=
  sumFeeFrac ((maskToList m).map g.feeRate)

theorem sumFeeFrac_perm' {a b : List FeeFrac} (hp : a.Perm b) :
    sumFeeFrac a = sumFeeFrac b := by
  induction hp with
  | nil => rfl
  | cons x _ ih => simp only [sumFeeFrac, ih]
  | swap x y l => simp only [sumFeeFrac, FeeFrac.add]; congr 1 <;> omega
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem maskFee_or (g : DepGraph) {a b : Nat} (hdisj : ∀ x, maskHas a x = true → maskHas b x = false) :
    maskFee g (a ||| b) = FeeFrac.add (maskFee g a) (maskFee g b) := by
  unfold maskFee
  rw [sumFeeFrac_perm' ((maskToList_or_perm hdisj).map g.feeRate), List.map_append, sumFeeFrac_append]

theorem maskFee_sub (g : DepGraph) {a b : Nat} (hsub : ∀ x, maskHas b x = true → maskHas a x = true) :
    maskFee g (maskSub a b) = FeeFrac.sub (maskFee g a) (maskFee g b) := by
  have h := sumFeeFrac_perm' ((maskToList_sub_perm hsub).map g.feeRate)
  unfold maskFee
  rw [List.map_append, sumFeeFrac_append] at h
  rw [h]
  generalize sumFeeFrac (List.map g.feeRate (maskToList (maskSub a b))) = X
  generalize sumFeeFrac (List.map g.feeRate (maskToList b)) = Y
  cases X; cases Y
  simp only [FeeFrac.sub, FeeFrac.add, FeeFrac.mk.injEq]
  omega

theorem maskFee_single (g : DepGraph) (i : Nat) : maskFee g (1 <<< i) = g.feeRate i := by
  unfold maskFee
  have hp : (maskToList (1 <<< i)).Perm [i] :=
    maskToList_perm_of_mem_iff (by simp) (fun x => by rw [maskHas_one_shift_iff]; simp [eq_comm])
  rw [sumFeeFrac_perm' (hp.map g.feeRate)]
  simp only [List.map_cons, List.map_nil, sumFeeFrac, FeeFrac.add, FeeFrac.empty, Int.add_zero]

theorem maskFee_zero (g : DepGraph) : maskFee g 0 = FeeFrac.empty := by
  unfold maskFee
  have : maskToList 0 = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro x hx; rw [mem_maskToList_iff, maskHas_zero] at hx; contradiction
  rw [this]; rfl

theorem getD_set! {α : Type} (a : Array α) (i j : Nat) (v d : α) :
    (a.set! i v).getD j d = if i = j ∧ i < a.size then v else a.getD j d := by
  simp only [Array.set!_eq_setIfInBounds, Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds]
  by_cases hij : i = j
  · subst hij
    by_cases hi : i < a.size
    · simp [hi]
    · simp [hi]
  · simp [hij]

theorem size_set! {α : Type} (a : Array α) (i : Nat) (v : α) : (a.set! i v).size = a.size := by
  simp

theorem getD_set!_self {α : Type} (a : Array α) (i : Nat) (v d : α) (hi : i < a.size) :
    (a.set! i v).getD i d = v := by
  rw [getD_set!]; simp [hi]

theorem getD_set!_ne {α : Type} (a : Array α) (i j : Nat) (v d : α) (hij : i ≠ j) :
    (a.set! i v).getD j d = a.getD j d := by
  rw [getD_set!]; simp [hij]

theorem foldl_set_const_size {α : Type} (L : List Nat) (arr : Array α) (v : α) :
    (L.foldl (fun b x => b.set! x v) arr).size = arr.size := by
  induction L generalizing arr with
  | nil => rfl
  | cons x xs ih => simp only [List.foldl_cons]; rw [ih, size_set!]

theorem foldl_set_const_getD {α : Type} (L : List Nat) (arr : Array α) (v d : α) (j : Nat) :
    (L.foldl (fun b x => b.set! x v) arr).getD j d = if j ∈ L ∧ j < arr.size then v else arr.getD j d := by
  induction L generalizing arr with
  | nil => simp only [List.foldl_nil, List.not_mem_nil, false_and, ite_false]
  | cons x xs ih =>
    simp only [List.foldl_cons]
    rw [ih, size_set!, getD_set!]
    by_cases hs : j < arr.size
    · by_cases hj : j ∈ xs
      · rw [ite_eq_left ⟨hj, hs⟩, ite_eq_left ⟨List.mem_cons_of_mem x hj, hs⟩]
      · rw [ite_eq_right (fun h => hj h.1)]
        by_cases hx : x = j
        · subst hx
          rw [ite_eq_left ⟨rfl, hs⟩, ite_eq_left ⟨List.mem_cons_self .., hs⟩]
        · rw [ite_eq_right (fun h => hx h.1), ite_eq_right]
          intro h
          rcases List.mem_cons.mp h.1 with h1 | h1
          · exact hx h1.symm
          · exact hj h1
    · rw [ite_eq_right (fun h => hs h.2), ite_eq_right (fun (h : x = j ∧ x < arr.size) => hs (h.1 ▸ h.2)), ite_eq_right (fun h => hs h.2)]

theorem foldl_pair {α β γ : Type} (L : List γ) (f : α → γ → α) (g : β → γ → β) (a : α) (b : β) :
    L.foldl (fun p x => (f p.1 x, g p.2 x)) (a, b) = (L.foldl f a, L.foldl g b) := by
  induction L generalizing a b with
  | nil => rfl
  | cons x xs ih => simp only [List.foldl_cons]; exact ih _ _

def updAt {α : Type} (d : α) (cond : α → Bool) (f : α → α) (b : Array α) (k : Nat) : Array α :=
  if cond (b.getD k d) then b.set! k (f (b.getD k d)) else b

theorem updAt_size {α : Type} (d : α) (cond : α → Bool) (f : α → α) (b : Array α) (k : Nat) :
    (updAt d cond f b k).size = b.size := by
  unfold updAt; split <;> simp

theorem updAt_getD {α : Type} (d : α) (cond : α → Bool) (f : α → α) (b : Array α) (k j : Nat) :
    (updAt d cond f b k).getD j d =
      if k = j ∧ k < b.size ∧ cond (b.getD k d) = true then f (b.getD k d) else b.getD j d := by
  unfold updAt
  split
  · rename_i h
    rw [getD_set!]
    by_cases hkj : k = j <;> by_cases hk : k < b.size <;> simp_all
  · rename_i h
    by_cases hkj : k = j <;> simp_all

theorem foldl_updAt_size {α : Type} (d : α) (cond : α → Bool) (f : α → α) (keys : List Nat) (b : Array α) :
    (keys.foldl (updAt d cond f) b).size = b.size := by
  induction keys generalizing b with
  | nil => rfl
  | cons k ks ih => simp only [List.foldl_cons]; rw [ih, updAt_size]

theorem foldl_updAt_getD {α : Type} (d : α) (cond : α → Bool) (f : α → α) (keys : List Nat)
    (hnd : keys.Nodup) (b : Array α) (j : Nat) :
    (keys.foldl (updAt d cond f) b).getD j d =
      if j ∈ keys ∧ j < b.size ∧ cond (b.getD j d) = true then f (b.getD j d) else b.getD j d := by
  induction keys generalizing b with
  | nil => simp only [List.foldl_nil, List.not_mem_nil, false_and, ite_false]
  | cons k ks ih =>
    rw [List.nodup_cons] at hnd
    simp only [List.foldl_cons]
    rw [ih hnd.2, updAt_size]
    by_cases hkj : k = j
    · subst hkj
      rw [ite_eq_right (fun h => hnd.1 h.1), updAt_getD]
      by_cases hc : k < b.size ∧ cond (b.getD k d) = true
      · rw [ite_eq_left ⟨rfl, hc⟩, ite_eq_left ⟨List.mem_cons_self .., hc⟩]
      · rw [ite_eq_right (fun h => hc h.2), ite_eq_right (fun h => hc h.2)]
    · have hk2 : (updAt d cond f b k).getD j d = b.getD j d := by
        rw [updAt_getD, ite_eq_right (fun h => hkj h.1)]
      rw [hk2]
      have hmem : j ∈ k :: ks ↔ j ∈ ks := by
        rw [List.mem_cons]
        constructor
        · rintro (h | h)
          · exact absurd h.symm hkj
          · exact h
        · exact Or.inr
      simp only [hmem]

end ClusterLinearize
