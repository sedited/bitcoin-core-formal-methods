import ClusterLinearize.ChunkProofs
import ClusterLinearize.Sfl

open Common
open Common.ChunkLinearize hiding chunkLinearization postLinearizePass postLinearize TopoValid chunkLinearization_sum chunkLinearization_allPos chunkLinearization_monotone postLinearizePass_preserves_topo_fwd postLinearizePass_preserves_topo_bwd postLinearize_preserves_topo postLinearizePass_fwd_never_worsens postLinearizePass_bwd_never_worsens postLinearize_never_worsens

namespace ClusterLinearize

theorem maskHas_eq_testBit (m i : Nat) : maskHas m i = m.testBit i := by
  unfold maskHas
  have hzero_iff : m &&& (1 <<< i) = 0 ↔ m.testBit i = false := by
    constructor
    · intro h0
      have htb := congrArg (fun x => x.testBit i) h0
      rw [Nat.testBit_and, Nat.zero_testBit, Nat.testBit_shiftLeft] at htb
      simp at htb
      exact htb
    · intro hf
      apply Nat.eq_of_testBit_eq
      intro j
      rw [Nat.testBit_and, Nat.zero_testBit, Nat.testBit_shiftLeft]
      by_cases hj : i = j
      · subst hj; simp [hf]
      · by_cases hle : i ≤ j
        · have h1 : (1 : Nat).testBit (j - i) = false := by
            rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
            have hpow : 2 ≤ 2 ^ (j - i) := by
              cases hsub : j - i with
              | zero => omega
              | succ k =>
                have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
                rw [Nat.pow_succ]; omega
            have : 1 / 2 ^ (j - i) = 0 := Nat.div_eq_of_lt (by omega)
            simp [this]
          simp [hle, h1]
        · simp [hle]
  cases h : m.testBit i
  · have h0 := hzero_iff.mpr h
    simp [h0]
  · have hne : m &&& (1 <<< i) ≠ 0 := by
      intro h0
      have := hzero_iff.mp h0
      rw [h] at this; contradiction
    simp [hne]

theorem maskHas_maskSet (m i j : Nat) :
    maskHas (maskSet m i) j = (maskHas m j || decide (i = j)) := by
  rw [maskHas_eq_testBit, maskHas_eq_testBit, maskSet, Nat.testBit_or, Nat.testBit_shiftLeft]
  by_cases h : i = j
  · subst h; simp
  · by_cases hle : i ≤ j
    · have hne : j - i ≠ 0 := by omega
      have h1 : (1 : Nat).testBit (j - i) = false := by
        rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
        have hpow : 2 ≤ 2 ^ (j - i) := by
          cases hsub : j - i with
          | zero => omega
          | succ k =>
            have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
            rw [Nat.pow_succ]; omega
        have : 1 / 2 ^ (j - i) = 0 := Nat.div_eq_of_lt (by omega)
        simp [this]
      simp [h, hle, h1]
    · simp [h, hle]

theorem maskHas_zero (i : Nat) : maskHas 0 i = false := by
  rw [maskHas_eq_testBit]; simp

theorem maskHas_listToMask_fold (xs : List Nat) (init j : Nat) :
    maskHas (xs.foldl (fun acc x => maskSet acc x) init) j =
      (maskHas init j || decide (j ∈ xs)) := by
  induction xs generalizing init with
  | nil => simp
  | cons x rest ih =>
    simp only [List.foldl_cons, ih, maskHas_maskSet, List.mem_cons]
    by_cases h2 : x = j
    · subst h2; simp
    · have h2' : j ≠ x := fun h => h2 h.symm
      simp [h2, h2']

theorem maskHas_listToMask (xs : List Nat) (j : Nat) :
    maskHas (listToMask xs) j = decide (j ∈ xs) := by
  unfold listToMask
  rw [maskHas_listToMask_fold, maskHas_zero]
  simp

theorem mem_maskToListAux_ge (m idx x : Nat) (hx : x ∈ maskToListAux m idx) : idx ≤ x := by
  induction m using Nat.strongRecOn generalizing idx with
  | ind m ih =>
    unfold maskToListAux at hx
    by_cases hm : m = 0
    · simp [hm] at hx
    · simp only [hm, dite_false] at hx
      have hlt : m / 2 < m := Nat.div_lt_self (by omega) (by omega)
      split at hx
      · simp only [List.mem_cons] at hx
        rcases hx with rfl | hx
        · omega
        · have := ih (m / 2) hlt (idx + 1) hx; omega
      · have := ih (m / 2) hlt (idx + 1) hx; omega

theorem maskToListAux_nodup (m idx : Nat) : (maskToListAux m idx).Nodup := by
  induction m using Nat.strongRecOn generalizing idx with
  | ind m ih =>
    unfold maskToListAux
    by_cases hm : m = 0
    · simp [hm]
    · simp only [hm, dite_false]
      have hlt : m / 2 < m := Nat.div_lt_self (by omega) (by omega)
      have hnd := ih (m / 2) hlt (idx + 1)
      split
      · rw [List.nodup_cons]
        refine ⟨?_, hnd⟩
        intro hmem
        have := mem_maskToListAux_ge (m / 2) (idx + 1) idx hmem
        omega
      · exact hnd

theorem maskToList_nodup (m : Nat) : (maskToList m).Nodup :=
  maskToListAux_nodup m 0

theorem mem_maskToListAux_iff (m idx x : Nat) :
    x ∈ maskToListAux m idx ↔ idx ≤ x ∧ m.testBit (x - idx) = true := by
  induction m using Nat.strongRecOn generalizing idx with
  | ind m ih =>
    unfold maskToListAux
    by_cases hm : m = 0
    · simp [hm]
    · simp only [hm, dite_false]
      have hlt : m / 2 < m := Nat.div_lt_self (by omega) (by omega)
      have ih' := ih (m / 2) hlt (idx + 1)
      have hstep : ∀ k, (m / 2).testBit k = m.testBit (k + 1) := by
        intro k
        rw [Nat.testBit, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
        rw [Nat.pow_succ, Nat.mul_comm, ← Nat.div_div_eq_div_mul]
      by_cases hmod : m % 2 = 1
      · simp only [hmod, ite_true, List.mem_cons, ih']
        constructor
        · rintro (rfl | ⟨hle, htb⟩)
          · refine ⟨Nat.le_refl _, ?_⟩
            rw [Nat.sub_self, Nat.testBit_zero]
            simp [hmod]
          · refine ⟨by omega, ?_⟩
            rw [hstep] at htb
            have heq : x - (idx + 1) + 1 = x - idx := by omega
            rwa [heq] at htb
        · rintro ⟨hle, htb⟩
          by_cases heq : x = idx
          · exact Or.inl heq
          · right
            refine ⟨by omega, ?_⟩
            rw [hstep]
            have heq2 : x - (idx + 1) + 1 = x - idx := by omega
            rwa [heq2]
      · simp only [hmod, ite_false, ih']
        have hmod0 : m % 2 = 0 := by omega
        constructor
        · rintro ⟨hle, htb⟩
          refine ⟨by omega, ?_⟩
          rw [hstep] at htb
          have heq : x - (idx + 1) + 1 = x - idx := by omega
          rwa [heq] at htb
        · rintro ⟨hle, htb⟩
          have hne : x ≠ idx := by
            intro h; subst h
            rw [Nat.sub_self, Nat.testBit_zero] at htb
            simp [hmod0] at htb
          refine ⟨by omega, ?_⟩
          rw [hstep]
          have heq2 : x - (idx + 1) + 1 = x - idx := by omega
          rwa [heq2]

theorem mem_maskToList_iff (m x : Nat) : x ∈ maskToList m ↔ maskHas m x = true := by
  unfold maskToList
  rw [mem_maskToListAux_iff, maskHas_eq_testBit]
  simp

theorem maskIsSubset_iff (a b : Nat) :
    maskIsSubset a b = true ↔ ∀ i, maskHas a i = true → maskHas b i = true := by
  unfold maskIsSubset
  rw [beq_iff_eq]
  constructor
  · intro h i hi
    rw [maskHas_eq_testBit] at hi ⊢
    have htb := congrArg (fun x => x.testBit i) h
    rw [Nat.testBit_and, hi] at htb
    simpa using htb
  · intro hall
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and]
    cases ha : a.testBit i
    · simp
    · have hb := hall i (by rw [maskHas_eq_testBit]; exact ha)
      rw [maskHas_eq_testBit] at hb
      simp [hb]

theorem maskHas_eq_bitInMask (m i : Nat) : maskHas m i = true ↔ bitInMask m i := by
  unfold maskHas bitInMask
  simp [bne_iff_ne]

def IsTopoFrom (g : DepGraph) : Nat → List Nat → Prop
  | _, [] => True
  | seen, x :: rest =>
    maskIsSubset (g.ancestors x) (maskSet seen x) = true ∧
    IsTopoFrom g (maskSet seen x) rest

theorem isTopoValid_eq_true_iff_from (g : DepGraph) (lin : List Nat) :
    g.isTopoValid lin = true ↔ IsTopoFrom g 0 lin := by
  unfold DepGraph.isTopoValid
  suffices h : ∀ (xs : List Nat) (seen : Nat),
      g.isTopoValidAux seen xs = true ↔ IsTopoFrom g seen xs by
    exact h lin 0
  intro xs
  induction xs with
  | nil => intro seen; simp [DepGraph.isTopoValidAux, IsTopoFrom]
  | cons x rest ih =>
    intro seen
    simp only [DepGraph.isTopoValidAux, IsTopoFrom]
    cases hsub : maskIsSubset (g.ancestors x) (maskSet seen x)
    · simp
    · simp [ih (maskSet seen x)]

theorem isTopoFrom_append (g : DepGraph) (a b : List Nat) (seen : Nat) :
    IsTopoFrom g seen (a ++ b) ↔
      IsTopoFrom g seen a ∧ IsTopoFrom g (a.foldl (fun s x => maskSet s x) seen) b := by
  induction a generalizing seen with
  | nil => simp [IsTopoFrom]
  | cons x rest ih =>
    simp only [List.cons_append, IsTopoFrom, List.foldl_cons, ih]
    exact ⟨fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, h3⟩, fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩⟩

theorem isTopoFrom_mono (g : DepGraph) (xs : List Nat) (s1 s2 : Nat)
    (hsub : ∀ i, maskHas s1 i = true → maskHas s2 i = true)
    (ht : IsTopoFrom g s1 xs) : IsTopoFrom g s2 xs := by
  induction xs generalizing s1 s2 with
  | nil => trivial
  | cons x rest ih =>
    rcases ht with ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · rw [maskIsSubset_iff] at h1 ⊢
      intro i hi
      have h1i := h1 i hi
      rw [maskHas_maskSet] at h1i ⊢
      rcases Bool.or_eq_true_iff.mp h1i with hm | heq
      · exact Bool.or_eq_true_iff.mpr (Or.inl (hsub i hm))
      · exact Bool.or_eq_true_iff.mpr (Or.inr heq)
    · apply ih (maskSet s1 x) (maskSet s2 x) _ h2
      intro i hi
      rw [maskHas_maskSet] at hi ⊢
      rcases Bool.or_eq_true_iff.mp hi with hm | heq
      · exact Bool.or_eq_true_iff.mpr (Or.inl (hsub i hm))
      · exact Bool.or_eq_true_iff.mpr (Or.inr heq)

theorem isTopoFrom_filter (g : DepGraph) (xs : List Nat) (p : Nat → Bool) (seen : Nat)
    (ht : IsTopoFrom g seen xs)
    (hclosed : ∀ x ∈ xs, p x = false → maskHas seen x = true) :
    IsTopoFrom g seen (xs.filter p) := by
  induction xs generalizing seen with
  | nil => simp [IsTopoFrom]
  | cons x rest ih =>
    rcases ht with ⟨hx, hrest⟩
    cases hpx : p x
    · simp only [List.filter_cons, hpx, Bool.false_eq_true, ite_false]
      have hxseen : maskHas seen x = true := hclosed x (List.mem_cons_self ..) hpx
      have hsub : ∀ i, maskHas (maskSet seen x) i = true → maskHas seen i = true := by
        intro i hi
        rw [maskHas_maskSet] at hi
        rcases Bool.or_eq_true_iff.mp hi with hm | heq
        · exact hm
        · have : x = i := of_decide_eq_true heq
          subst this; exact hxseen
      exact ih seen (isTopoFrom_mono g rest (maskSet seen x) seen hsub hrest)
        (fun y hy hpy => hclosed y (List.mem_cons_of_mem x hy) hpy)
    · simp only [List.filter_cons, hpx, ite_true, IsTopoFrom]
      refine ⟨hx, ih (maskSet seen x) hrest ?_⟩
      intro y hy hpy
      rw [maskHas_maskSet]
      exact Bool.or_eq_true_iff.mpr (Or.inl (hclosed y (List.mem_cons_of_mem x hy) hpy))

theorem isTopoFrom_iff_topoValid (g : DepGraph) (lin : List Nat)
    (hnd : lin.Nodup)
    (hclosed : ∀ x ∈ lin, ∀ a, maskHas (g.ancestors x) a = true → a ∈ lin) :
    IsTopoFrom g 0 lin ↔ TopoValid g lin := by
  suffices h : ∀ (xs : List Nat) (seen : Nat),
      xs.Nodup →
      (∀ x ∈ xs, maskHas seen x = false) →
      (∀ x ∈ xs, ∀ a, maskHas (g.ancestors x) a = true → maskHas seen a = true ∨ a ∈ xs) →
      (IsTopoFrom g seen xs ↔ TopoValid g xs) by
    exact h lin 0 hnd (fun _ _ => maskHas_zero _) (fun x hx a ha => Or.inr (hclosed x hx a ha))
  intro xs
  induction xs with
  | nil =>
    intro seen _ _ _
    simp [IsTopoFrom, TopoValid, Common.ChunkLinearize.TopoValid, noDepRel]
  | cons x rest ih =>
    intro seen hnd hdisj hcl
    rw [List.nodup_cons] at hnd
    rcases hnd with ⟨hxnot, hndRest⟩
    simp only [IsTopoFrom, TopoValid, Common.ChunkLinearize.TopoValid, noDepRel, DepGraph.toGraphOps]
    have hdisjRest : ∀ y ∈ rest, maskHas (maskSet seen x) y = false := by
      intro y hy
      rw [maskHas_maskSet]
      have h1 := hdisj y (List.mem_cons_of_mem x hy)
      have h2 : x ≠ y := fun heq => hxnot (heq ▸ hy)
      simp [h1, h2]
    have hclRest : ∀ y ∈ rest, ∀ a, maskHas (g.ancestors y) a = true →
        maskHas (maskSet seen x) a = true ∨ a ∈ rest := by
      intro y hy a ha
      rcases hcl y (List.mem_cons_of_mem x hy) a ha with hs | hm
      · left; rw [maskHas_maskSet]; simp [hs]
      · simp only [List.mem_cons] at hm
        rcases hm with rfl | hmr
        · left; rw [maskHas_maskSet]; simp
        · exact Or.inr hmr
    rw [ih (maskSet seen x) hndRest hdisjRest hclRest]
    constructor
    · rintro ⟨hsub, hrest⟩
      refine ⟨?_, hrest⟩
      intro v hv hbit
      have ha : maskHas (g.ancestors x) v = true := (maskHas_eq_bitInMask _ _).mpr hbit
      have hmv := (maskIsSubset_iff _ _).mp hsub v ha
      rw [maskHas_maskSet] at hmv
      have h1 := hdisj v (List.mem_cons_of_mem x hv)
      have h2 : x ≠ v := fun heq => hxnot (heq ▸ hv)
      simp [h1, h2] at hmv
    · rintro ⟨hno, hrest⟩
      refine ⟨?_, hrest⟩
      rw [maskIsSubset_iff]
      intro a ha
      rw [maskHas_maskSet]
      rcases hcl x (List.mem_cons_self ..) a ha with hs | hm
      · simp [hs]
      · simp only [List.mem_cons] at hm
        rcases hm with rfl | hmr
        · simp
        · exfalso
          exact hno a hmr ((maskHas_eq_bitInMask _ _).mp ha)

structure ValidAcyclic (g : DepGraph) : Prop where
  posSize : ∀ i, maskHas g.used i = true → 0 < (g.feeRate i).size
  ancRefl : ∀ i, maskHas g.used i = true → maskHas (g.ancestors i) i = true
  ancClosed : ∀ i p, maskHas g.used i = true → maskHas (g.ancestors i) p = true → maskHas g.used p = true
  ancTrans : ∀ i j k, maskHas g.used i = true →
    maskHas (g.ancestors i) j = true → maskHas (g.ancestors j) k = true → maskHas (g.ancestors i) k = true
  antisym : ∀ i j, maskHas g.used i = true → maskHas g.used j = true →
    maskHas (g.ancestors i) j = true → maskHas (g.ancestors j) i = true → i = j
  symm : ∀ i j, maskHas g.used i = true → maskHas g.used j = true →
    (maskHas (g.ancestors i) j = true ↔ maskHas (g.descendants j) i = true)

theorem exists_ready_tx (g : DepGraph) (hvalid : ValidAcyclic g)
    (rem : List Nat) (emittedMask : Nat)
    (hne : rem ≠ [])
    (hsub : ∀ x ∈ rem, maskHas g.used x = true)
    (hcover : ∀ i, maskHas g.used i = true → maskHas emittedMask i = true ∨ i ∈ rem) :
    ∃ tx ∈ rem, isReadyTx g emittedMask tx = true := by
  suffices h : ∀ (n : Nat) (s : List Nat), s.length ≤ n → s ≠ [] →
      (∀ x ∈ s, x ∈ rem) →
      (∀ x ∈ s, ∀ p ∈ rem, p ≠ x → maskHas (g.ancestors x) p = true → p ∈ s) →
      ∃ tx ∈ s, isReadyTx g emittedMask tx = true by
    have ⟨tx, htx, hready⟩ := h rem.length rem (Nat.le_refl _) hne (fun _ hx => hx) (fun _ _ _ hp _ _ => hp)
    exact ⟨tx, htx, hready⟩
  intro n
  induction n with
  | zero =>
    intro s hle hsne
    cases s with
    | nil => exact absurd rfl hsne
    | cons _ _ => simp at hle
  | succ k ih =>
    intro s hle hsne hsrem hdown
    cases s with
    | nil => exact absurd rfl hsne
    | cons x rest =>
      by_cases hrx : isReadyTx g emittedMask x = true
      · exact ⟨x, List.mem_cons_self .., hrx⟩
      · have hnot : ¬ (∀ p, maskHas (g.ancestors x) p = true → maskHas (maskSet emittedMask x) p = true) := by
          intro hall
          apply hrx
          unfold isReadyTx
          exact (maskIsSubset_iff _ _).mpr hall
        have hex : ∃ p ∈ rem, p ≠ x ∧ maskHas (g.ancestors x) p = true := by
          apply Classical.byContradiction
          intro hno
          apply hnot
          intro p hp
          have hpu := hvalid.ancClosed x p (hsub x (hsrem x (List.mem_cons_self ..))) hp
          rw [maskHas_maskSet]
          by_cases hpx : x = p
          · simp [hpx]
          · rcases hcover p hpu with hem | hprem
            · simp [hem]
            · exfalso
              exact hno ⟨p, hprem, Ne.symm hpx, hp⟩
        rcases hex with ⟨p0, hp0rem, hp0ne, hp0anc⟩
        let s' := rest.filter (fun y => decide (y ≠ x) && maskHas (g.ancestors x) y)
        have hp0s : p0 ∈ x :: rest := hdown x (List.mem_cons_self ..) p0 hp0rem hp0ne hp0anc
        have hp0rest : p0 ∈ rest := by
          simp only [List.mem_cons] at hp0s
          rcases hp0s with rfl | hr
          · exact absurd rfl hp0ne
          · exact hr
        have hp0s' : p0 ∈ s' := by
          simp [s', List.mem_filter, hp0rest, hp0ne, hp0anc]
        have hs'ne : s' ≠ [] := by
          intro hnil; rw [hnil] at hp0s'; simp at hp0s'
        have hs'len : s'.length ≤ k := by
          have hf := List.length_filter_le (fun y => decide (y ≠ x) && maskHas (g.ancestors x) y) rest
          simp only [List.length_cons] at hle
          change (List.filter (fun y => decide (y ≠ x) && maskHas (g.ancestors x) y) rest).length ≤ k
          omega
        have hs'rem : ∀ y ∈ s', y ∈ rem := by
          intro y hy
          simp only [s', List.mem_filter] at hy
          exact hsrem y (List.mem_cons_of_mem x hy.1)
        have hs'down : ∀ y ∈ s', ∀ q ∈ rem, q ≠ y → maskHas (g.ancestors y) q = true → q ∈ s' := by
          intro y hy q hqrem hqne hqanc
          simp only [s', List.mem_filter, Bool.and_eq_true, decide_eq_true_eq] at hy ⊢
          have hyu := hvalid.ancClosed x y (hsub x (hsrem x (List.mem_cons_self ..))) hy.2.2
          have hqancx := hvalid.ancTrans x y q (hsub x (hsrem x (List.mem_cons_self ..))) hy.2.2 hqanc
          have hqnex : q ≠ x := by
            intro hqx; subst hqx
            have hyx := hvalid.antisym q y (hsub q (hsrem q (List.mem_cons_self ..))) hyu hy.2.2 hqanc
            exact hy.2.1 hyx.symm
          have hqs : q ∈ x :: rest := hdown x (List.mem_cons_self ..) q hqrem hqnex hqancx
          simp only [List.mem_cons] at hqs
          rcases hqs with rfl | hqr
          · exact absurd rfl hqnex
          · exact ⟨hqr, hqnex, hqancx⟩
        have ⟨tx, htxs', htxr⟩ := ih s' hs'len hs'ne hs'rem hs'down
        simp only [s', List.mem_filter] at htxs'
        exact ⟨tx, List.mem_cons_of_mem x htxs'.1, htxr⟩

theorem pickBestBy_mem (better : Nat → Nat → Bool) (xs : List Nat) (x : Nat)
    (h : pickBestBy better xs = some x) : x ∈ xs := by
  cases xs with
  | nil => simp [pickBestBy] at h
  | cons a rest =>
    simp only [pickBestBy, Option.some.injEq] at h
    suffices hf : ∀ (ys : List Nat) (cur : Nat),
        cur ∈ a :: rest → (∀ y ∈ ys, y ∈ a :: rest) →
        ys.foldl (fun best y => if better y best then y else best) cur ∈ a :: rest by
      rw [← h]
      exact hf rest a (List.mem_cons_self ..) (fun y hy => List.mem_cons_of_mem a hy)
    intro ys
    induction ys with
    | nil => intro cur hcur _; exact hcur
    | cons y zs ih =>
      intro cur hcur hys
      simp only [List.foldl_cons]
      apply ih
      · split
        · exact hys y (List.mem_cons_self ..)
        · exact hcur
      · intro z hz; exact hys z (List.mem_cons_of_mem y hz)

theorem pickBestBy_isSome (better : Nat → Nat → Bool) (xs : List Nat) (hne : xs ≠ []) :
    ∃ x, pickBestBy better xs = some x := by
  cases xs with
  | nil => exact absurd rfl hne
  | cons a rest => exact ⟨_, rfl⟩

theorem pickNextTx_spec (g : DepGraph) (ord : Nat → Nat → Ordering) (st : SpanningForestState) (rem : List Nat)
    (emittedMask : Nat) (curChunk : Option Nat) (tx : Nat) (nc : Option Nat)
    (h : pickNextTx g ord st rem emittedMask curChunk = some (tx, nc)) :
    tx ∈ rem ∧ isReadyTx g emittedMask tx = true := by
  unfold pickNextTx at h
  have fromReady : ∀ (xs : List Nat),
      (∀ z ∈ xs, z ∈ rem ∧ isReadyTx g emittedMask z = true) →
      ∀ t, pickBestBy (txBetter g ord) xs = some t → t ∈ rem ∧ isReadyTx g emittedMask t = true := by
    intro xs hxs t ht
    exact hxs t (pickBestBy_mem _ xs t ht)
  have hreadyAll : ∀ z ∈ rem.filter (fun tx => isReadyTx g emittedMask tx),
      z ∈ rem ∧ isReadyTx g emittedMask z = true := by
    intro z hz; exact List.mem_filter.mp hz
  cases curChunk with
  | some c =>
    dsimp only at h
    cases hb1 : pickBestBy (txBetter g ord) ((rem.filter (fun tx => isReadyTx g emittedMask tx)).filter (fun tx => st.txChunkIdx.getD tx st.numTx == c)) with
    | some t =>
      rw [hb1] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, _⟩
      exact fromReady _ (fun z hz => hreadyAll z (List.mem_filter.mp hz).1) t hb1
    | none =>
      rw [hb1] at h
      cases hb2 : pickBestBy (txBetter g ord) (rem.filter (fun tx => isReadyTx g emittedMask tx)) with
      | some t =>
        rw [hb2] at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, _⟩
        exact fromReady _ hreadyAll t hb2
      | none => rw [hb2] at h; contradiction
  | none =>
    dsimp only at h
    cases hch : pickBestBy (chunkBetter st ord) ((maskToList st.chunkIdxs).filter (fun c =>
        chunkExternalReady g st emittedMask c &&
        (rem.filter (fun tx => isReadyTx g emittedMask tx)).any (fun tx => st.txChunkIdx.getD tx st.numTx == c))) with
    | some c =>
      rw [hch] at h
      dsimp only at h
      cases hb1 : pickBestBy (txBetter g ord) ((rem.filter (fun tx => isReadyTx g emittedMask tx)).filter (fun tx => st.txChunkIdx.getD tx st.numTx == c)) with
      | some t =>
        rw [hb1] at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, _⟩
        exact fromReady _ (fun z hz => hreadyAll z (List.mem_filter.mp hz).1) t hb1
      | none =>
        rw [hb1] at h
        dsimp only at h
        cases hb2 : pickBestBy (txBetter g ord) (rem.filter (fun tx => isReadyTx g emittedMask tx)) with
        | some t =>
          rw [hb2] at h
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, _⟩
          exact fromReady _ hreadyAll t hb2
        | none => rw [hb2] at h; contradiction
    | none =>
      rw [hch] at h
      dsimp only at h
      cases hb2 : pickBestBy (txBetter g ord) (rem.filter (fun tx => isReadyTx g emittedMask tx)) with
      | some t =>
        rw [hb2] at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, _⟩
        exact fromReady _ hreadyAll t hb2
      | none => rw [hb2] at h; contradiction

theorem pickNextTx_isSome (g : DepGraph) (ord : Nat → Nat → Ordering) (st : SpanningForestState) (rem : List Nat)
    (emittedMask : Nat) (curChunk : Option Nat)
    (hex : ∃ tx ∈ rem, isReadyTx g emittedMask tx = true) :
    ∃ p, pickNextTx g ord st rem emittedMask curChunk = some p := by
  rcases hex with ⟨tx0, htx0, hready0⟩
  have hrne : rem.filter (fun tx => isReadyTx g emittedMask tx) ≠ [] := by
    intro hnil
    have hm : tx0 ∈ rem.filter (fun tx => isReadyTx g emittedMask tx) :=
      List.mem_filter.mpr ⟨htx0, hready0⟩
    rw [hnil] at hm; simp at hm
  obtain ⟨tFallback, htFallback⟩ := pickBestBy_isSome (txBetter g ord) _ hrne
  unfold pickNextTx
  cases curChunk with
  | some c =>
    dsimp only
    cases hb1 : pickBestBy (txBetter g ord) ((rem.filter (fun tx => isReadyTx g emittedMask tx)).filter (fun tx => st.txChunkIdx.getD tx st.numTx == c)) with
    | some t =>
      exact ⟨_, rfl⟩
    | none =>
      simp only [htFallback]
      exact ⟨_, rfl⟩
  | none =>
    dsimp only
    cases pickBestBy (chunkBetter st ord) ((maskToList st.chunkIdxs).filter (fun c =>
        chunkExternalReady g st emittedMask c &&
        (rem.filter (fun tx => isReadyTx g emittedMask tx)).any (fun tx => st.txChunkIdx.getD tx st.numTx == c))) with
    | some c =>
      cases hb1 : pickBestBy (txBetter g ord) ((rem.filter (fun tx => isReadyTx g emittedMask tx)).filter (fun tx => st.txChunkIdx.getD tx st.numTx == c)) with
      | some t =>
        simp only [hb1]
        exact ⟨_, rfl⟩
      | none =>
        simp only [hb1, htFallback]
        exact ⟨_, rfl⟩
    | none =>
      simp only [htFallback]
      exact ⟨_, rfl⟩

theorem getLinearizationLoop_perm_and_topo (g : DepGraph) (ord : Nat → Nat → Ordering) (st : SpanningForestState)
    (hvalid : ValidAcyclic g) :
    ∀ (n : Nat) (rem : List Nat) (emittedMask : Nat) (curChunk : Option Nat) (accRev : List Nat),
      rem.length ≤ n →
      (∀ x ∈ rem, maskHas g.used x = true) →
      (∀ i, maskHas g.used i = true → maskHas emittedMask i = true ∨ i ∈ rem) →
      (∀ i, maskHas emittedMask i = true → i ∈ accRev) →
      (accRev.foldl (fun s x => maskSet s x) 0 = emittedMask) →
      IsTopoFrom g 0 accRev.reverse →
      (getLinearizationLoop g ord st rem emittedMask curChunk accRev).Perm (accRev.reverse ++ rem) ∧
      IsTopoFrom g 0 (getLinearizationLoop g ord st rem emittedMask curChunk accRev) := by
  intro n
  induction n with
  | zero =>
    intro rem emittedMask curChunk accRev hle _ _ _ _ htopo
    cases rem with
    | nil =>
      unfold getLinearizationLoop
      simp [htopo]
    | cons _ _ => simp at hle
  | succ k ih =>
    intro rem emittedMask curChunk accRev hle hsub hcov hmem hfold htopo
    cases rem with
    | nil =>
      unfold getLinearizationLoop
      simp [htopo]
    | cons r0 rs =>
      have hne : r0 :: rs ≠ [] := by simp
      have hex := exists_ready_tx g hvalid (r0 :: rs) emittedMask hne hsub hcov
      obtain ⟨⟨tx, nc⟩, hpick⟩ := pickNextTx_isSome g ord st (r0 :: rs) emittedMask curChunk hex
      have ⟨htxMem, htxReady⟩ := pickNextTx_spec g ord st (r0 :: rs) emittedMask curChunk tx nc hpick
      have hlenLt : ((r0 :: rs).erase tx).length < (r0 :: rs).length := by
        rw [List.length_erase_of_mem htxMem]
        simp
      have hunfold : getLinearizationLoop g ord st (r0 :: rs) emittedMask curChunk accRev =
          getLinearizationLoop g ord st ((r0 :: rs).erase tx) (maskSet emittedMask tx) nc (tx :: accRev) := by
        conv => lhs; unfold getLinearizationLoop
        simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, hpick, hlenLt, ↓reduceDIte]
      rw [hunfold]
      have hlen' : ((r0 :: rs).erase tx).length ≤ k := by
        rw [List.length_erase_of_mem htxMem]
        simp only [List.length_cons] at hle ⊢
        omega
      have hsub' : ∀ x ∈ (r0 :: rs).erase tx, maskHas g.used x = true :=
        fun x hx => hsub x (List.mem_of_mem_erase hx)
      have hcov' : ∀ i, maskHas g.used i = true →
          maskHas (maskSet emittedMask tx) i = true ∨ i ∈ (r0 :: rs).erase tx := by
        intro i hi
        rw [maskHas_maskSet]
        by_cases htxi : tx = i
        · left; simp [htxi]
        · rcases hcov i hi with hem | hrm
          · left; simp [hem]
          · right; exact (List.mem_erase_of_ne (Ne.symm htxi)).mpr hrm
      have hmem' : ∀ i, maskHas (maskSet emittedMask tx) i = true → i ∈ tx :: accRev := by
        intro i hi
        rw [maskHas_maskSet] at hi
        rcases Bool.or_eq_true_iff.mp hi with hm | heq
        · exact List.mem_cons_of_mem tx (hmem i hm)
        · have : tx = i := of_decide_eq_true heq
          subst this; exact List.mem_cons_self ..
      have hfold_comm : ∀ (xs : List Nat) (init a : Nat),
          xs.foldl (fun s x => maskSet s x) (maskSet init a) =
            maskSet (xs.foldl (fun s x => maskSet s x) init) a := by
        intro xs
        induction xs with
        | nil => intro init a; rfl
        | cons y ys ihy =>
          intro init a
          simp only [List.foldl_cons]
          have hms : maskSet (maskSet init a) y = maskSet (maskSet init y) a := by
            unfold maskSet
            rw [Nat.or_assoc, Nat.or_comm (1 <<< a) (1 <<< y), ← Nat.or_assoc]
          rw [hms, ihy]
      have hfold' : (tx :: accRev).foldl (fun s x => maskSet s x) 0 = maskSet emittedMask tx := by
        simp only [List.foldl_cons]
        rw [hfold_comm, hfold]
      have hfoldRev : accRev.reverse.foldl (fun s x => maskSet s x) 0 = emittedMask := by
        have hperm := List.reverse_perm accRev
        have hfold_eq : ∀ {l1 l2 : List Nat} (init : Nat), l1.Perm l2 →
            l1.foldl (fun s x => maskSet s x) init = l2.foldl (fun s x => maskSet s x) init := by
          intro l1 l2 init hp
          induction hp generalizing init with
          | nil => rfl
          | cons a _ ihp => simp only [List.foldl_cons]; exact ihp _
          | swap a b l =>
            simp only [List.foldl_cons]
            have hms : maskSet (maskSet init b) a = maskSet (maskSet init a) b := by
              unfold maskSet
              rw [Nat.or_assoc, Nat.or_comm (1 <<< b) (1 <<< a), ← Nat.or_assoc]
            rw [hms]
          | trans _ _ ih1 ih2 => exact (ih1 init).trans (ih2 init)
        exact (hfold_eq 0 hperm).trans hfold
      have htopo' : IsTopoFrom g 0 (tx :: accRev).reverse := by
        simp only [List.reverse_cons]
        rw [isTopoFrom_append]
        refine ⟨htopo, ?_⟩
        rw [hfoldRev]
        simp only [IsTopoFrom, and_true]
        exact htxReady
      have ⟨hpermRes, htopoRes⟩ := ih ((r0 :: rs).erase tx) (maskSet emittedMask tx) nc (tx :: accRev)
        hlen' hsub' hcov' hmem' hfold' htopo'
      refine ⟨?_, htopoRes⟩
      have hpermStep : List.Perm ((tx :: accRev).reverse ++ (r0 :: rs).erase tx) (accRev.reverse ++ (r0 :: rs)) := by
        simp only [List.reverse_cons, List.append_assoc, List.singleton_append]
        exact List.Perm.append_left accRev.reverse (List.perm_cons_erase htxMem).symm
      exact hpermRes.trans hpermStep

theorem getLinearization_perm (g : DepGraph) (ord : Nat → Nat → Ordering) (st : SpanningForestState)
    (hvalid : ValidAcyclic g) :
    (st.getLinearization g ord).Perm g.positionsList := by
  unfold SpanningForestState.getLinearization DepGraph.positionsList
  have h := getLinearizationLoop_perm_and_topo g ord st hvalid
    (maskToList g.used).length (maskToList g.used) 0 none []
    (Nat.le_refl _)
    (fun x hx => (mem_maskToList_iff g.used x).mp hx)
    (fun i hi => Or.inr ((mem_maskToList_iff g.used i).mpr hi))
    (fun i hi => by rw [maskHas_zero] at hi; contradiction)
    rfl
    (by simp [IsTopoFrom])
  simpa using h.1

theorem getLinearization_isTopoValid (g : DepGraph) (ord : Nat → Nat → Ordering) (st : SpanningForestState)
    (hvalid : ValidAcyclic g) :
    g.isTopoValid (st.getLinearization g ord) = true := by
  rw [isTopoValid_eq_true_iff_from]
  unfold SpanningForestState.getLinearization DepGraph.positionsList
  have h := getLinearizationLoop_perm_and_topo g ord st hvalid
    (maskToList g.used).length (maskToList g.used) 0 none []
    (Nat.le_refl _)
    (fun x hx => (mem_maskToList_iff g.used x).mp hx)
    (fun i hi => Or.inr ((mem_maskToList_iff g.used i).mpr hi))
    (fun i hi => by rw [maskHas_zero] at hi; contradiction)
    rfl
    (by simp [IsTopoFrom])
  exact h.2

theorem linearize_perm (g : DepGraph) (maxCost : Nat) (rngSeed : UInt64) (ord : Nat → Nat → Ordering)
    (oldLin : List Nat) (isTopo : Bool) (hvalid : ValidAcyclic g) :
    (linearize g maxCost rngSeed ord oldLin isTopo).1.Perm g.positionsList := by
  unfold linearize
  exact getLinearization_perm g ord _ hvalid

theorem linearize_isTopoValid (g : DepGraph) (maxCost : Nat) (rngSeed : UInt64) (ord : Nat → Nat → Ordering)
    (oldLin : List Nat) (isTopo : Bool) (hvalid : ValidAcyclic g) :
    g.isTopoValid (linearize g maxCost rngSeed ord oldLin isTopo).1 = true := by
  unfold linearize
  exact getLinearization_isTopoValid g ord _ hvalid

theorem bubbleGroupRev_perm_flat (cur : Group) (after before : List Group) :
    List.Perm (GroupsFlat (bubbleGroupRev cur after before).reverse)
      (GroupsFlat (before.reverse ++ [cur] ++ after)) := by
  induction before generalizing cur after with
  | nil =>
    simp [bubbleGroupRev, GroupsFlat, List.reverse_append]
  | cons prev rest ih =>
    simp only [bubbleGroupRev]
    split
    · split
      · let m : Group := {
          txs := prev.txs ++ cur.txs
          mask := prev.mask ||| cur.mask
          deps := prev.deps ||| cur.deps
          fr := FeeFrac.add prev.fr cur.fr }
        have h := ih m after
        have heq : GroupsFlat (rest.reverse ++ [m] ++ after) =
            GroupsFlat ((prev :: rest).reverse ++ [cur] ++ after) := by
          simp [m, GroupsFlat, List.map_append, List.flatten_append, List.append_assoc]
        rwa [heq] at h
      · have h := ih cur (prev :: after)
        have hstep : List.Perm (GroupsFlat (rest.reverse ++ [cur] ++ prev :: after))
            (GroupsFlat ((prev :: rest).reverse ++ [cur] ++ after)) := by
          simp only [GroupsFlat, List.reverse_cons, List.map_append, List.flatten_append,
            List.map_cons, List.flatten_cons, List.map_nil, List.flatten_nil, List.append_nil,
            List.append_assoc]
          apply List.Perm.append_left
          have hsw : List.Perm (cur.txs ++ (prev.txs ++ (after.map Group.txs).flatten))
              (prev.txs ++ (cur.txs ++ (after.map Group.txs).flatten)) := by
            rw [← List.append_assoc, ← List.append_assoc]
            exact List.Perm.append_right _ List.perm_append_comm
          exact hsw
        exact h.trans hstep
    · simp [GroupsFlat, List.reverse_append, List.map_append, List.flatten_append, List.append_assoc]

theorem postLinearizePass_perm (g : DepGraph) (rev : Bool) (lin : List Nat) :
    (postLinearizePass g rev lin).Perm lin := by
  unfold postLinearizePass Common.ChunkLinearize.postLinearizePass Common.ChunkLinearize.postLinearizePassGroups DepGraph.toGraphOps
  suffices h : ∀ (rem : List Nat) (accRev : List Group),
      List.Perm (GroupsFlat (rem.foldl (fun acc idx =>
        let fr0 := g.feeRate idx
        let fr := if rev then fr0.negFee else fr0
        let deps := if rev then g.descendants idx else g.ancestors idx
        bubbleGroupRev { txs := [idx], mask := 1 <<< idx, deps := deps, fr := fr } [] acc
      ) accRev).reverse) (GroupsFlat accRev.reverse ++ rem) by
    have hp := h (if rev then lin.reverse else lin) []
    simp only [GroupsFlat, List.reverse_nil, List.map_nil, List.flatten_nil, List.nil_append] at hp
    cases rev
    · simpa using hp
    · simp only [ite_true] at hp ⊢
      exact (List.reverse_perm _).trans (hp.trans (List.reverse_perm _))
  intro rem
  induction rem with
  | nil => intro accRev; simp
  | cons idx rest ih =>
    intro accRev
    simp only [List.foldl_cons]
    let cur : Group := {
      txs := [idx]
      mask := 1 <<< idx
      deps := if rev then g.descendants idx else g.ancestors idx
      fr := if rev then (g.feeRate idx).negFee else g.feeRate idx }
    have h1 := ih (bubbleGroupRev cur [] accRev)
    have h2 := bubbleGroupRev_perm_flat cur [] accRev
    simp only [List.append_nil, GroupsFlat, List.map_append, List.flatten_append,
      List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, cur] at h2
    have h3 : List.Perm (GroupsFlat (bubbleGroupRev cur [] accRev).reverse ++ rest)
        ((GroupsFlat accRev.reverse ++ [idx]) ++ rest) :=
      List.Perm.append_right rest h2
    simpa [List.append_assoc, cur] using h1.trans h3

theorem postLinearize_perm (g : DepGraph) (lin : List Nat) :
    (postLinearize g lin).Perm lin := by
  unfold postLinearize Common.ChunkLinearize.postLinearize
  exact (postLinearizePass_perm g false _).trans (postLinearizePass_perm g true lin)

theorem optimizeStep_optSteps (st : SpanningForestState) :
    (st.optimizeStep).1.optSteps = st.optSteps + 1 := by
  have hp : ∀ q sub steps, (st.pickChunkToOptimizeLoop q sub steps).1.optSteps = st.optSteps := by
    intro q
    induction q with
    | nil => intro sub steps; rfl
    | cons c rest ih =>
      intro sub steps
      simp only [SpanningForestState.pickChunkToOptimizeLoop]
      split
      · rfl
      · exact ih _ _
  have hpick : (st.pickChunkToOptimize).1.optSteps = st.optSteps := hp _ _ _
  have hdep : ∀ (s : SpanningForestState) c, (s.pickDependencyToSplit c).1.optSteps = s.optSteps := by
    intro s c; rfl
  have hact : ∀ (s : SpanningForestState) p c, (s.activate p c).1.optSteps = s.optSteps := by
    intro s p c; rfl
  have hdeact : ∀ (s : SpanningForestState) p c, (s.deactivate p c).1.optSteps = s.optSteps := by
    intro s p c; rfl
  have hmc : ∀ (s : SpanningForestState) t b, (s.mergeChunks t b).1.optSteps = s.optSteps := by
    intro s t b; unfold SpanningForestState.mergeChunks; dsimp only; split <;> rfl
  have hmcd : ∀ (s : SpanningForestState) d c m, (s.mergeChunksDirected d c m).1.optSteps = s.optSteps := by
    intro s d c m; unfold SpanningForestState.mergeChunksDirected; split <;> exact hmc _ _ _
  have hpmc : ∀ (s : SpanningForestState) d c, (s.pickMergeCandidate d c).1.optSteps = s.optSteps := by
    intro s d c; rfl
  have hms : ∀ (s : SpanningForestState) d c, (s.mergeStep d c).1.optSteps = s.optSteps := by
    intro s d c
    unfold SpanningForestState.mergeStep
    have h1 := hpmc s d c
    rcases h : s.pickMergeCandidate d c with ⟨s1, cand⟩
    rw [h] at h1; dsimp only at h1 ⊢
    cases cand with
    | none => exact h1
    | some m => exact (hmcd s1 d c m).trans h1
  have hmsq : ∀ (s : SpanningForestState) d c fuel, (s.mergeSequenceAux d c fuel).1.optSteps = s.optSteps := by
    intro s d c fuel
    induction fuel generalizing s c with
    | zero => rfl
    | succ k ih =>
      simp only [SpanningForestState.mergeSequenceAux]
      have h1 := hms s d c
      rcases h : s.mergeStep d c with ⟨s1, res⟩
      rw [h] at h1; dsimp only at h1 ⊢
      cases res with
      | none => exact h1
      | some m => exact (ih s1 m).trans h1
  have henq : ∀ (s : SpanningForestState) c, (s.enqueueSuboptimal c).optSteps = s.optSteps := by
    intro s c; unfold SpanningForestState.enqueueSuboptimal; split <;> rfl
  have hseq : ∀ (s : SpanningForestState) d c, (s.mergeSequence d c).optSteps = s.optSteps := by
    intro s d c; unfold SpanningForestState.mergeSequence; rw [henq]; exact hmsq s d c s.numTx
  have himp : ∀ (s : SpanningForestState) p c, (s.improve p c).optSteps = s.optSteps := by
    intro s p c
    unfold SpanningForestState.improve
    have h1 := hdeact s p c
    rcases h : s.deactivate p c with ⟨s1, pc, cc⟩
    rw [h] at h1; dsimp only at h1 ⊢
    split
    · rw [henq]; exact (hmc s1 cc pc).trans h1
    · rw [hseq, hseq]; exact h1
  unfold SpanningForestState.optimizeStep
  rcases h1 : st.pickChunkToOptimize with ⟨st1, cOpt⟩
  rw [h1] at hpick; dsimp only at hpick ⊢
  cases cOpt with
  | none => dsimp only; omega
  | some cIdx =>
    dsimp only
    let st1' : SpanningForestState := { st1 with optSteps := st1.optSteps + 1 }
    have h2 := hdep st1' cIdx
    rcases h3 : st1'.pickDependencyToSplit cIdx with ⟨st2, depOpt⟩
    rw [h3] at h2; dsimp only [st1'] at h2 ⊢
    cases depOpt with
    | none => dsimp only; omega
    | some pc => rw [himp]; omega

theorem optimizeLoop_step_bound (st : SpanningForestState) (maxCost : Nat) :
    st.optSteps ≤ (st.optimizeLoop maxCost).1.optSteps ∧
    4 * ((st.optimizeLoop maxCost).1.optSteps - st.optSteps) ≤ maxCost - st.cost + 3 := by
  suffices h : ∀ (d : Nat) (s : SpanningForestState), maxCost - s.cost ≤ d →
      s.optSteps ≤ (s.optimizeLoop maxCost).1.optSteps ∧
      4 * ((s.optimizeLoop maxCost).1.optSteps - s.optSteps) ≤ maxCost - s.cost + 3 by
    exact h (maxCost - st.cost) st (Nat.le_refl _)
  intro d
  induction d with
  | zero =>
    intro s hle
    have hge : ¬ s.cost < maxCost := by omega
    conv => lhs; unfold SpanningForestState.optimizeLoop
    conv => rhs; unfold SpanningForestState.optimizeLoop
    simp [hge]
  | succ k ih =>
    intro s hle
    by_cases hlt : s.cost < maxCost
    · have hunf : s.optimizeLoop maxCost =
          let res := s.optimizeStep
          if res.2 then res.1.optimizeLoop maxCost else (res.1, true) := by
        conv => lhs; unfold SpanningForestState.optimizeLoop
        simp [hlt]
      rw [hunf]
      have hc := optimizeStep_cost_gt s
      have hs := optimizeStep_optSteps s
      dsimp only
      split
      · have hd' : maxCost - s.optimizeStep.1.cost ≤ k := by omega
        have ⟨hge1, hb1⟩ := ih s.optimizeStep.1 hd'
        refine ⟨by omega, ?_⟩
        by_cases hlt2 : s.optimizeStep.1.cost < maxCost
        · omega
        · have hloop : s.optimizeStep.1.optimizeLoop maxCost = (s.optimizeStep.1, false) := by
            conv => lhs; unfold SpanningForestState.optimizeLoop
            simp [hlt2]
          rw [hloop]
          dsimp only
          omega
      · dsimp only
        omega
    · conv => lhs; unfold SpanningForestState.optimizeLoop
      conv => rhs; unfold SpanningForestState.optimizeLoop
      simp [hlt]

theorem optimize_step_bound (st : SpanningForestState) (maxCost : Nat) :
    (st.optimize maxCost).1.optSteps - st.optSteps ≤
      if st.cost < maxCost then (maxCost - st.cost) / 4 + 1 else 0 := by
  unfold SpanningForestState.optimize
  by_cases hlt : st.cost < maxCost
  · simp only [hlt, ite_true]
    have hstartCost : st.cost ≤ st.startOptimizing.cost := by
      unfold SpanningForestState.startOptimizing; dsimp only; omega
    have hstartSteps : st.startOptimizing.optSteps = st.optSteps := rfl
    have hc1 := optimizeStep_cost_gt st.startOptimizing
    have hs1 := optimizeStep_optSteps st.startOptimizing
    split
    · dsimp only; omega
    · have ⟨hge, hb⟩ := optimizeLoop_step_bound st.startOptimizing.optimizeStep.1 maxCost
      omega
  · simp [hlt]

theorem optimize_stops_at_budget (st : SpanningForestState) (maxCost : Nat)
    (hge : maxCost ≤ st.cost) :
    st.optimize maxCost = (st, false) := by
  unfold SpanningForestState.optimize
  have hnot : ¬ st.cost < maxCost := by omega
  simp [hnot]

theorem minimizeStep_minSteps (st : SpanningForestState)
    (h : (st.minimizeStep).2 = true) :
    (st.minimizeStep).1.minSteps = st.minSteps + 1 := by
  have hdeact : ∀ (s : SpanningForestState) p c, (s.deactivate p c).1.minSteps = s.minSteps := by
    intro s p c; rfl
  have hmc : ∀ (s : SpanningForestState) t b, (s.mergeChunks t b).1.minSteps = s.minSteps := by
    intro s t b; unfold SpanningForestState.mergeChunks; dsimp only; split <;> rfl
  have happly : ∀ (sMid : SpanningForestState) ci pi fl rest ha ct cand,
      (sMid.minimizeApply ci pi fl rest ha ct cand).1.minSteps = sMid.minSteps := by
    intro sMid ci pi fl rest ha ct cand
    unfold SpanningForestState.minimizeApply
    by_cases h1 : (!ha) = true
    · simp [h1]
    · simp only [h1, Bool.false_eq_true, ite_false]
      by_cases h2 : (ct == 0) = true
      · simp [h2]
      · simp only [h2, Bool.false_eq_true, ite_false]
        cases cand with
        | none => rfl
        | some pc =>
          rcases pc with ⟨parIdx, chlIdx⟩
          dsimp only
          have hd := hdeact sMid parIdx chlIdx
          generalize hde : sMid.deactivate parIdx chlIdx = de
          rw [hde] at hd
          rcases de with ⟨s1, pci, cci⟩
          dsimp only at hd ⊢
          by_cases h3 : maskOverlaps (s1.reachableUp.getD pci 0)
              (s1.setInfo.getD cci SetInfo.empty).transactions = true
          · simp only [h3, ite_true]; exact (hmc s1 cci pci).trans hd
          · simp only [h3, Bool.false_eq_true, ite_false]; exact hd
  unfold SpanningForestState.minimizeStep at h ⊢
  cases hq : st.nonminimalChunks with
  | nil => rw [hq] at h; contradiction
  | cons entry rest =>
    rcases entry with ⟨ci, pi, fl⟩
    dsimp only
    exact happly _ _ _ _ _ _ _ _

theorem minimizeLoop_step_bound (st : SpanningForestState) (maxCost : Nat) :
    st.minSteps ≤ (st.minimizeLoop maxCost).1.minSteps ∧
    11 * ((st.minimizeLoop maxCost).1.minSteps - st.minSteps) ≤ maxCost - st.cost + 10 := by
  suffices h : ∀ (d : Nat) (s : SpanningForestState), maxCost - s.cost ≤ d →
      s.minSteps ≤ (s.minimizeLoop maxCost).1.minSteps ∧
      11 * ((s.minimizeLoop maxCost).1.minSteps - s.minSteps) ≤ maxCost - s.cost + 10 by
    exact h (maxCost - st.cost) st (Nat.le_refl _)
  intro d
  induction d with
  | zero =>
    intro s hle
    have hge : ¬ s.cost < maxCost := by omega
    conv => lhs; unfold SpanningForestState.minimizeLoop
    conv => rhs; unfold SpanningForestState.minimizeLoop
    simp [hge]
  | succ k ih =>
    intro s hle
    by_cases hlt : s.cost < maxCost
    · have hunf : s.minimizeLoop maxCost =
          let res := s.minimizeStep
          if res.2 = true then res.1.minimizeLoop maxCost else (res.1, true) := by
        conv => lhs; unfold SpanningForestState.minimizeLoop
        simp [hlt]
      rw [hunf]
      dsimp only
      by_cases h2 : s.minimizeStep.2 = true
      · simp only [h2, ite_true]
        have hc := minimizeStep_cost_gt s h2
        have hs := minimizeStep_minSteps s h2
        have hd' : maxCost - s.minimizeStep.1.cost ≤ k := by omega
        have ⟨hge1, hb1⟩ := ih s.minimizeStep.1 hd'
        refine ⟨by omega, ?_⟩
        by_cases hlt2 : s.minimizeStep.1.cost < maxCost
        · omega
        · have hloop : s.minimizeStep.1.minimizeLoop maxCost = (s.minimizeStep.1, false) := by
            conv => lhs; unfold SpanningForestState.minimizeLoop
            simp [hlt2]
          rw [hloop]
          dsimp only
          omega
      · simp only [h2]
        have hnil : s.nonminimalChunks = [] := by
          unfold SpanningForestState.minimizeStep at h2
          cases hq : s.nonminimalChunks with
          | nil => rfl
          | cons entry rest =>
            rcases entry with ⟨ci, pi, fl⟩
            rw [hq] at h2
            dsimp only at h2
            exact absurd (minimizeApply_snd_true _ _ _ _ _ _ _ _) h2
        have hsame : s.minimizeStep = (s, false) := by
          unfold SpanningForestState.minimizeStep; rw [hnil]
        rw [hsame]; simp
    · conv => lhs; unfold SpanningForestState.minimizeLoop
      conv => rhs; unfold SpanningForestState.minimizeLoop
      simp [hlt]

theorem minimize_step_bound (st : SpanningForestState) (maxCost : Nat) :
    (st.minimize maxCost).1.minSteps - st.minSteps ≤
      if st.cost < maxCost then (maxCost - st.cost) / 11 + 1 else 0 := by
  unfold SpanningForestState.minimize
  by_cases hlt : st.cost < maxCost
  · simp only [hlt, ite_true]
    have hstartCost : st.cost ≤ st.startMinimizing.cost := by
      unfold SpanningForestState.startMinimizing; dsimp only; omega
    have hstartSteps : st.startMinimizing.minSteps = st.minSteps := rfl
    by_cases h2 : st.startMinimizing.minimizeStep.2 = true
    · simp only [h2, Bool.not_true, Bool.false_eq_true, ite_false]
      have hc1 := minimizeStep_cost_gt st.startMinimizing h2
      have hs1 := minimizeStep_minSteps st.startMinimizing h2
      have ⟨hge, hb⟩ := minimizeLoop_step_bound st.startMinimizing.minimizeStep.1 maxCost
      omega
    · simp only [Bool.not_eq_true', h2, ite_true]
      have hnil : st.startMinimizing.nonminimalChunks = [] := by
        unfold SpanningForestState.minimizeStep at h2
        cases hq : st.startMinimizing.nonminimalChunks with
        | nil => rfl
        | cons entry rest =>
          rcases entry with ⟨ci, pi, fl⟩
          rw [hq] at h2
          dsimp only at h2
          exact absurd (minimizeApply_snd_true _ _ _ _ _ _ _ _) h2
      have hsame : st.startMinimizing.minimizeStep = (st.startMinimizing, false) := by
        unfold SpanningForestState.minimizeStep; rw [hnil]
      rw [hsame]; dsimp only; omega
  · simp [hlt]

def applyDependenciesWork (clusterEdges : List Nat) : Nat :=
  clusterEdges.foldl (· + ·) 0

def applyDependenciesDepWork (clusters : List (Nat × Nat)) : Nat :=
  clusters.foldl (fun acc p => acc + p.1 * p.2) 0

theorem applyDependenciesWork_eq_sum (es : List Nat) :
    applyDependenciesWork es = es.sum := by
  unfold applyDependenciesWork
  suffices h : ∀ (xs : List Nat) (init : Nat), xs.foldl (· + ·) init = init + xs.sum by
    simpa using h es 0
  intro xs
  induction xs with
  | nil => intro init; simp
  | cons x rest ih =>
    intro init
    simp only [List.foldl_cons, List.sum_cons, ih]
    omega

theorem applyDependenciesWork_ge_len (es : List Nat) (h : ∀ e ∈ es, 1 ≤ e) :
    es.length ≤ applyDependenciesWork es := by
  rw [applyDependenciesWork_eq_sum]
  induction es with
  | nil => simp
  | cons x rest ih =>
    have hx := h x (List.mem_cons_self ..)
    have hr := ih (fun y hy => h y (List.mem_cons_of_mem x hy))
    simp only [List.length_cons, List.sum_cons]
    omega

theorem applyDependenciesWork_upper (es : List Nat) (k : Nat) (h : ∀ e ∈ es, e ≤ k) :
    applyDependenciesWork es ≤ k * es.length := by
  rw [applyDependenciesWork_eq_sum]
  induction es with
  | nil => simp
  | cons x rest ih =>
    have hx := h x (List.mem_cons_self ..)
    have hr := ih (fun y hy => h y (List.mem_cons_of_mem x hy))
    simp only [List.length_cons, List.sum_cons, Nat.mul_succ]
    omega

theorem applyDependenciesDepWork_bounds (cs : List (Nat × Nat)) (maxV : Nat)
    (hlo : ∀ p ∈ cs, 1 ≤ p.2) (hhi : ∀ p ∈ cs, p.2 ≤ maxV) :
    applyDependenciesWork (cs.map Prod.fst) ≤ applyDependenciesDepWork cs ∧
    applyDependenciesDepWork cs ≤ maxV * applyDependenciesWork (cs.map Prod.fst) := by
  rw [applyDependenciesWork_eq_sum]
  unfold applyDependenciesDepWork
  suffices h : ∀ (xs : List (Nat × Nat)) (init : Nat),
      (∀ p ∈ xs, 1 ≤ p.2) → (∀ p ∈ xs, p.2 ≤ maxV) →
      init + (xs.map Prod.fst).sum ≤ xs.foldl (fun acc p => acc + p.1 * p.2) init ∧
      xs.foldl (fun acc p => acc + p.1 * p.2) init ≤ init + maxV * (xs.map Prod.fst).sum by
    simpa using h cs 0 hlo hhi
  intro xs
  induction xs with
  | nil => intro init _ _; simp
  | cons p rest ih =>
    intro init h1 h2
    have hp1 := h1 p (List.mem_cons_self ..)
    have hp2 := h2 p (List.mem_cons_self ..)
    have hmul1 : p.1 ≤ p.1 * p.2 := Nat.le_mul_of_pos_right p.1 (by omega)
    have hmul2 : p.1 * p.2 ≤ maxV * p.1 := by
      rw [Nat.mul_comm maxV p.1]
      exact Nat.mul_le_mul_left p.1 hp2
    have ⟨ih1, ih2⟩ := ih (init + p.1 * p.2)
      (fun q hq => h1 q (List.mem_cons_of_mem p hq))
      (fun q hq => h2 q (List.mem_cons_of_mem p hq))
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, Nat.mul_add]
    omega

theorem budgeted_sfl_steps_bound (st : SpanningForestState) (maxCost : Nat) :
    let st1 := (st.optimize maxCost).1
    let st2 := (st1.minimize maxCost).1
    (st1.optSteps - st.optSteps) + (st2.minSteps - st1.minSteps) ≤ maxCost / 4 + maxCost / 11 + 2 := by
  have h1 := optimize_step_bound st maxCost
  have h2 := minimize_step_bound (st.optimize maxCost).1 maxCost
  dsimp only
  split at h1 <;> split at h2 <;> omega

theorem budgeted_linearize_vs_uncosted_applyDependencies
    (st : SpanningForestState) (maxCost : Nat) (N : Nat) (es : List Nat)
    (hlen : es.length = N) (hpos : ∀ e ∈ es, 1 ≤ e)
    (hN : maxCost / 4 + maxCost / 11 + 2 < N) :
    let st1 := (st.optimize maxCost).1
    let st2 := (st1.minimize maxCost).1
    (st1.optSteps - st.optSteps) + (st2.minSteps - st1.minSteps) < applyDependenciesWork es := by
  have hb := budgeted_sfl_steps_bound st maxCost
  have hw := applyDependenciesWork_ge_len es hpos
  rw [hlen] at hw
  dsimp only at hb ⊢
  omega

theorem uncosted_applyDependencies_exceeds_any_multiple
    (maxCost M : Nat) :
    ∃ N : Nat, 1 ≤ N ∧ ∀ es : List Nat, es.length = N → (∀ e ∈ es, 1 ≤ e) →
      M * (maxCost / 4 + maxCost / 11 + 2) < applyDependenciesWork es := by
  refine ⟨M * (maxCost / 4 + maxCost / 11 + 2) + 1, by omega, ?_⟩
  intro es hlen hpos
  have hw := applyDependenciesWork_ge_len es hpos
  omega

def MAX_CLUSTER_COUNT : Nat := 64
def ACCEPTABLE_COST : Nat := 75000
def POST_CHANGE_COST : Nat := 375000
def MAX_EDGES_PER_CLUSTER : Nat := MAX_CLUSTER_COUNT * (MAX_CLUSTER_COUNT - 1) / 2
def OPT_STEP_COST_DIVISOR : Nat := 4
def MIN_STEP_COST_DIVISOR : Nat := 11

theorem acceptable_opt_steps_bound (st : SpanningForestState) :
    (st.optimize ACCEPTABLE_COST).1.optSteps - st.optSteps ≤
      ACCEPTABLE_COST / OPT_STEP_COST_DIVISOR + 1 := by
  have h := optimize_step_bound st ACCEPTABLE_COST
  unfold ACCEPTABLE_COST OPT_STEP_COST_DIVISOR
  unfold ACCEPTABLE_COST at h
  split at h <;> omega

theorem acceptable_min_steps_bound (st : SpanningForestState) :
    (st.minimize ACCEPTABLE_COST).1.minSteps - st.minSteps ≤
      ACCEPTABLE_COST / MIN_STEP_COST_DIVISOR + 1 := by
  have h := minimize_step_bound st ACCEPTABLE_COST
  unfold ACCEPTABLE_COST MIN_STEP_COST_DIVISOR
  unfold ACCEPTABLE_COST at h
  split at h <;> omega

theorem acceptable_total_sfl_steps_bound (st : SpanningForestState) :
    let st1 := (st.optimize ACCEPTABLE_COST).1
    let st2 := (st1.minimize ACCEPTABLE_COST).1
    (st1.optSteps - st.optSteps) + (st2.minSteps - st1.minSteps) ≤
      ACCEPTABLE_COST / OPT_STEP_COST_DIVISOR + ACCEPTABLE_COST / MIN_STEP_COST_DIVISOR + 2 :=
  budgeted_sfl_steps_bound st ACCEPTABLE_COST

theorem post_change_opt_steps_bound (st : SpanningForestState) :
    (st.optimize POST_CHANGE_COST).1.optSteps - st.optSteps ≤
      POST_CHANGE_COST / OPT_STEP_COST_DIVISOR + 1 := by
  have h := optimize_step_bound st POST_CHANGE_COST
  unfold POST_CHANGE_COST OPT_STEP_COST_DIVISOR
  unfold POST_CHANGE_COST at h
  split at h <;> omega

theorem post_change_min_steps_bound (st : SpanningForestState) :
    (st.minimize POST_CHANGE_COST).1.minSteps - st.minSteps ≤
      POST_CHANGE_COST / MIN_STEP_COST_DIVISOR + 1 := by
  have h := minimize_step_bound st POST_CHANGE_COST
  unfold POST_CHANGE_COST MIN_STEP_COST_DIVISOR
  unfold POST_CHANGE_COST at h
  split at h <;> omega

theorem post_change_total_sfl_steps_bound (st : SpanningForestState) :
    let st1 := (st.optimize POST_CHANGE_COST).1
    let st2 := (st1.minimize POST_CHANGE_COST).1
    (st1.optSteps - st.optSteps) + (st2.minSteps - st1.minSteps) ≤
      POST_CHANGE_COST / OPT_STEP_COST_DIVISOR + POST_CHANGE_COST / MIN_STEP_COST_DIVISOR + 2 :=
  budgeted_sfl_steps_bound st POST_CHANGE_COST

private theorem sum_le_of_getElem_le :
    ∀ (xs : List Nat) (off : Nat),
      (∀ i (hi : i < xs.length), xs[i] ≤ off + i) →
      xs.sum ≤ xs.length * off + (List.range xs.length).sum
  | [], _, _ => by simp
  | x :: rest, off, h => by
    have hx : x ≤ off := by
      have h0 := h 0 (by simp)
      simp only [List.getElem_cons_zero, Nat.add_zero] at h0
      exact h0
    have hrest : ∀ i (hi : i < rest.length), rest[i] ≤ (off + 1) + i := by
      intro i hi
      have hi' : i + 1 < (x :: rest).length := by simp; omega
      have hget := h (i + 1) hi'
      simp only [List.getElem_cons_succ] at hget
      omega
    have ih := sum_le_of_getElem_le rest (off + 1) hrest
    have hrange : (List.range (rest.length + 1)).sum = (List.range rest.length).sum + rest.length := by
      rw [List.range_succ, List.sum_append]
      simp
    simp only [List.length_cons, List.sum_cons, hrange, Nat.mul_add, Nat.add_mul, Nat.one_mul, Nat.mul_one] at ih ⊢
    omega

private theorem range_sum_eq_tri (n : Nat) :
    (List.range n).sum = n * (n - 1) / 2 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [List.range_succ, List.sum_append, ih]
    simp only [List.sum_cons, List.sum_nil, Nat.add_zero, Nat.add_sub_cancel]
    have heven : 2 ∣ k * (k - 1) := by
      cases k with
      | zero => simp
      | succ m =>
        simp only [Nat.add_sub_cancel]
        by_cases hm : m % 2 = 0
        · refine ⟨(m + 1) * (m / 2), ?_⟩
          have hmul : 2 * ((m + 1) * (m / 2)) = (m + 1) * (2 * (m / 2)) := by
            rw [Nat.mul_left_comm]
          rw [hmul, show 2 * (m / 2) = m by omega]
        · refine ⟨((m + 1) / 2) * m, ?_⟩
          have hmul : 2 * (((m + 1) / 2) * m) = (2 * ((m + 1) / 2)) * m := by
            rw [Nat.mul_assoc]
          rw [hmul, show 2 * ((m + 1) / 2) = m + 1 by omega]
    obtain ⟨q, hq⟩ := heven
    have hq2 : (k + 1) * k = 2 * (q + k) := by
      cases k with
      | zero => omega
      | succ m =>
        simp only [Nat.add_sub_cancel] at hq
        have : (m + 1 + 1) * (m + 1) = (m + 1) * m + 2 * (m + 1) := by
          rw [Nat.mul_add, Nat.add_mul, Nat.one_mul, Nat.mul_one]; omega
        omega
    rw [hq, hq2]
    omega

theorem dag_edges_le_max_per_cluster (inDegs : List Nat)
    (h : inDegs.length ≤ MAX_CLUSTER_COUNT ∧ ∀ i (hi : i < inDegs.length), inDegs[i] ≤ i) :
    applyDependenciesWork inDegs ≤ MAX_EDGES_PER_CLUSTER := by
  rw [applyDependenciesWork_eq_sum]
  have h1 := sum_le_of_getElem_le inDegs 0 (by simpa using h.2)
  rw [Nat.mul_zero, Nat.zero_add, range_sum_eq_tri] at h1
  unfold MAX_EDGES_PER_CLUSTER MAX_CLUSTER_COUNT at *
  have hmono : inDegs.length * (inDegs.length - 1) ≤ 64 * 63 :=
    Nat.mul_le_mul h.1 (by omega)
  exact Nat.le_trans h1 (Nat.div_le_div_right hmono)

theorem dag_edges_max_per_cluster_witness :
    ∃ inDegs : List Nat,
      (inDegs.length ≤ MAX_CLUSTER_COUNT ∧ ∀ i (hi : i < inDegs.length), inDegs[i] ≤ i) ∧
      applyDependenciesWork inDegs = MAX_EDGES_PER_CLUSTER := by
  refine ⟨List.range MAX_CLUSTER_COUNT, ?_, ?_⟩
  · refine ⟨by simp, ?_⟩
    intro i hi
    simp [List.getElem_range]
  · rw [applyDependenciesWork_eq_sum, range_sum_eq_tri]
    rfl

end ClusterLinearize
