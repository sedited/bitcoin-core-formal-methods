import ClusterLinearize.Proofs

open Common

namespace ClusterLinearize


theorem sflOut_maskHas_maskSub (a b x : Nat) :
    maskHas (maskSub a b) x = (maskHas a x && !maskHas b x) := by
  unfold maskSub
  rw [maskHas_eq_testBit, maskHas_eq_testBit, maskHas_eq_testBit, Nat.testBit_xor, Nat.testBit_and]
  cases a.testBit x <;> cases b.testBit x <;> rfl

theorem sflOut_maskHas_maskReset (m i x : Nat) :
    maskHas (maskReset m i) x = true ↔ maskHas m x = true ∧ i ≠ x := by
  unfold maskReset
  rw [sflOut_maskHas_maskSub]
  have h := maskHas_maskSet 0 i x
  unfold maskSet at h
  rw [Nat.zero_or, maskHas_zero] at h
  rw [h]
  simp

theorem sflOut_forIn_inv (P : Nat → Prop) (l : List Nat) (init : Nat) (f : Nat → Nat → Nat)
    (hP : P init) (hstep : ∀ p ∈ l, ∀ s, P s → P (f p s)) :
    P (Id.run (forIn l init (fun p s => (pure (ForInStep.yield (f p s)) : Id (ForInStep Nat))))) := by
  induction l generalizing init with
  | nil => exact hP
  | cons a rest ih =>
    rw [List.forIn_cons]
    exact ih (f a init) (hstep a (List.mem_cons_self ..) init hP)
      (fun p hp s hs => hstep p (List.mem_cons_of_mem a hp) s hs)

theorem sflOut_reducedParents_inv (g : DepGraph) (hvalid : ValidAcyclic g) (y : Nat)
    (hy : maskHas g.used y = true) :
    (∀ x, maskHas (g.getReducedParents y) x = true → maskHas (maskReset (g.ancestors y) y) x = true) ∧
    (∀ a, maskHas (maskReset (g.ancestors y) y) a = true →
      ∃ r, maskHas (g.getReducedParents y) r = true ∧ maskHas (g.ancestors r) a = true) := by
  have hite : ∀ (p s : Nat), (if maskHas s p = true then
      (pure (ForInStep.yield (maskSet (maskSub s (g.ancestors p)) p)) : Id (ForInStep Nat))
      else pure (ForInStep.yield s)) =
      pure (ForInStep.yield (if maskHas s p = true then maskSet (maskSub s (g.ancestors p)) p else s)) := by
    intro p s
    split <;> rfl
  unfold DepGraph.getReducedParents
  simp only [hite]
  apply sflOut_forIn_inv (fun S =>
    (∀ x, maskHas S x = true → maskHas (maskReset (g.ancestors y) y) x = true) ∧
    (∀ a, maskHas (maskReset (g.ancestors y) y) a = true →
      ∃ r, maskHas S r = true ∧ maskHas (g.ancestors r) a = true))
  · refine ⟨fun x hx => hx, fun a ha => ⟨a, ha, ?_⟩⟩
    have ha' := (sflOut_maskHas_maskReset _ _ _).mp ha
    exact hvalid.ancRefl a (hvalid.ancClosed y a hy ha'.1)
  · intro p hp s ⟨hA, hB⟩
    have hpI : maskHas (maskReset (g.ancestors y) y) p = true := (mem_maskToList_iff _ _).mp hp
    have hpu : maskHas g.used p = true :=
      hvalid.ancClosed y p hy ((sflOut_maskHas_maskReset _ _ _).mp hpI).1
    split
    · refine ⟨?_, ?_⟩
      · intro x hx
        rw [maskHas_maskSet, sflOut_maskHas_maskSub] at hx
        rcases Bool.or_eq_true_iff.mp hx with h1 | h1
        · exact hA x (Bool.and_eq_true_iff.mp h1).1
        · have : p = x := of_decide_eq_true h1
          subst this; exact hpI
      · intro a ha
        obtain ⟨r, hr, hra⟩ := hB a ha
        by_cases hpr : maskHas (g.ancestors p) r = true
        · refine ⟨p, ?_, hvalid.ancTrans p r a hpu hpr hra⟩
          rw [maskHas_maskSet]; simp
        · refine ⟨r, ?_, hra⟩
          rw [maskHas_maskSet, sflOut_maskHas_maskSub]
          simp [hr, hpr]
    · exact ⟨hA, hB⟩

theorem reducedParents_sub_anc (g : DepGraph) (hvalid : ValidAcyclic g) (y x : Nat)
    (hy : maskHas g.used y = true) (hx : maskHas (g.getReducedParents y) x = true) :
    maskHas (g.ancestors y) x = true ∧ x ≠ y := by
  have h := (sflOut_maskHas_maskReset _ _ _).mp ((sflOut_reducedParents_inv g hvalid y hy).1 x hx)
  exact ⟨h.1, fun e => h.2 e.symm⟩

theorem anc_exists_reducedParent (g : DepGraph) (hvalid : ValidAcyclic g) (y x : Nat)
    (hy : maskHas g.used y = true) (hx : maskHas (g.ancestors y) x = true) (hne : x ≠ y) :
    ∃ r, maskHas (g.getReducedParents y) r = true ∧ maskHas (g.ancestors r) x = true :=
  (sflOut_reducedParents_inv g hvalid y hy).2 x
    ((sflOut_maskHas_maskReset _ _ _).mpr ⟨hx, fun e => hne e.symm⟩)

theorem sflOut_anc_measure (g : DepGraph) (hvalid : ValidAcyclic g) (y r : Nat)
    (hy : maskHas g.used y = true) (hr : maskHas (g.ancestors y) r = true) (hne : r ≠ y) :
    (maskToList (g.ancestors r)).length < (maskToList (g.ancestors y)).length := by
  have hru := hvalid.ancClosed y r hy hr
  have hsub : maskToList (g.ancestors r) ⊆ (maskToList (g.ancestors y)).erase y := by
    intro z hz
    have hz' := (mem_maskToList_iff _ _).mp hz
    rw [(maskToList_nodup _).mem_erase_iff]
    refine ⟨?_, (mem_maskToList_iff _ _).mpr (hvalid.ancTrans y r z hy hr hz')⟩
    intro hzy
    subst hzy
    exact hne (hvalid.antisym r z hru hy hz' hr)
  have hle := (maskToList_nodup _).length_le_of_subset hsub
  have hyin : y ∈ maskToList (g.ancestors y) := (mem_maskToList_iff _ _).mpr (hvalid.ancRefl y hy)
  rw [List.length_erase_of_mem hyin] at hle
  have : 0 < (maskToList (g.ancestors y)).length := List.length_pos_of_mem hyin
  omega

theorem sflOut_anc_topo (g : DepGraph) (hvalid : ValidAcyclic g) (slot rank : Nat → Nat)
    (fee : Nat → FeeFrac)
    (hpos : ∀ x, maskHas g.used x = true → 0 < (fee (slot x)).size)
    (htopo : ∀ x y, maskHas g.used x = true → maskHas g.used y = true →
      maskHas (g.getReducedParents y) x = true → slot x ≠ slot y →
      rank (slot x) < rank (slot y) ∧ feeRateLe (fee (slot y)) (fee (slot x)) = true) :
    ∀ y x, maskHas g.used y = true → maskHas (g.ancestors y) x = true → slot x ≠ slot y →
      rank (slot x) < rank (slot y) ∧ feeRateLe (fee (slot y)) (fee (slot x)) = true := by
  suffices h : ∀ n y, (maskToList (g.ancestors y)).length < n → maskHas g.used y = true →
      ∀ x, maskHas (g.ancestors y) x = true → slot x ≠ slot y →
      rank (slot x) < rank (slot y) ∧ feeRateLe (fee (slot y)) (fee (slot x)) = true by
    intro y x hy hx hs
    exact h _ y (Nat.lt_succ_self _) hy x hx hs
  intro n
  induction n with
  | zero => intro y h; omega
  | succ k ih =>
    intro y hlt hy x hx hs
    have hxy : x ≠ y := by intro e; subst e; exact hs rfl
    have hxu := hvalid.ancClosed y x hy hx
    obtain ⟨r, hrp, hrx⟩ := anc_exists_reducedParent g hvalid y x hy hx hxy
    obtain ⟨hyr, hry⟩ := reducedParents_sub_anc g hvalid y r hy hrp
    have hru := hvalid.ancClosed y r hy hyr
    have hm := sflOut_anc_measure g hvalid y r hy hyr hry
    by_cases hsr : slot r = slot y
    · have hxr : slot x ≠ slot r := by rw [hsr]; exact hs
      have := ih r (by omega) hru x hrx hxr
      rw [hsr] at this
      exact this
    · have h1 := htopo r y hru hy hrp hsr
      by_cases hxr : slot x = slot r
      · rw [hxr]; exact h1
      · have h2 := ih r (by omega) hru x hrx hxr
        refine ⟨by omega, ?_⟩
        exact feeRateLe_trans _ _ _ (hpos y hy) (hpos r hru) (hpos x hxu) h1.2 h2.2

theorem sflOut_exists_ready_in (g : DepGraph) (hvalid : ValidAcyclic g)
    (rem : List Nat) (emittedMask : Nat)
    (hsub : ∀ x ∈ rem, maskHas g.used x = true)
    (hcover : ∀ i, maskHas g.used i = true → maskHas emittedMask i = true ∨ i ∈ rem) :
    ∀ (n : Nat) (s : List Nat), s.length ≤ n → s ≠ [] →
      (∀ x ∈ s, x ∈ rem) →
      (∀ x ∈ s, ∀ p ∈ rem, p ≠ x → maskHas (g.ancestors x) p = true → p ∈ s) →
      ∃ tx ∈ s, isReadyTx g emittedMask tx = true := by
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

theorem sflOut_cmp_true (fa fb : FeeFrac) (x : Bool)
    (h : (match feeRateCompare fa fb with
      | .gt => true
      | .lt => false
      | .eq => x) = true) : feeRateLe fb fa = true := by
  unfold feeRateCompare at h
  unfold feeRateLe
  simp only [decide_eq_true_eq]
  rcases Int.lt_trichotomy (fa.fee * fb.size) (fb.fee * fa.size) with hl | he | hg
  · simp [compare, compareOfLessAndEq, hl] at h
  · omega
  · omega

theorem sflOut_cmp_false (fa fb : FeeFrac) (x : Bool)
    (h : (match feeRateCompare fa fb with
      | .gt => true
      | .lt => false
      | .eq => x) = false) : feeRateLe fa fb = true := by
  unfold feeRateCompare at h
  unfold feeRateLe
  simp only [decide_eq_true_eq]
  rcases Int.lt_trichotomy (fa.fee * fb.size) (fb.fee * fa.size) with hl | he | hg
  · omega
  · omega
  · have hn : ¬ (fa.fee * fb.size < fb.fee * fa.size) := by omega
    have hn2 : ¬ (fa.fee * fb.size = fb.fee * fa.size) := by omega
    simp [compare, compareOfLessAndEq, hn, hn2] at h

theorem sflOut_chunkBetter_true (st : SpanningForestState) (ord : Nat → Nat → Ordering) (a b : Nat)
    (h : chunkBetter st ord a b = true) :
    feeRateLe (st.setInfo.getD b SetInfo.empty).feerate (st.setInfo.getD a SetInfo.empty).feerate = true :=
  sflOut_cmp_true _ _ _ h

theorem sflOut_chunkBetter_false (st : SpanningForestState) (ord : Nat → Nat → Ordering) (a b : Nat)
    (h : chunkBetter st ord a b = false) :
    feeRateLe (st.setInfo.getD a SetInfo.empty).feerate (st.setInfo.getD b SetInfo.empty).feerate = true :=
  sflOut_cmp_false _ _ _ h

theorem sflOut_pickBest_chunk (st : SpanningForestState) (ord : Nat → Nat → Ordering) (l : List Nat)
    (hpos : ∀ c ∈ l, 0 < (st.setInfo.getD c SetInfo.empty).feerate.size) (b : Nat)
    (h : pickBestBy (chunkBetter st ord) l = some b) :
    ∀ c ∈ l, feeRateLe (st.setInfo.getD c SetInfo.empty).feerate
      (st.setInfo.getD b SetInfo.empty).feerate = true := by
  cases l with
  | nil => simp [pickBestBy] at h
  | cons a rest =>
    simp only [pickBestBy, Option.some.injEq] at h
    have key : ∀ (ys : List Nat) (cur : Nat) (seen : List Nat), cur ∈ a :: rest →
        (∀ y ∈ ys, y ∈ a :: rest) → (∀ z ∈ seen, z ∈ a :: rest) →
        (∀ z ∈ seen, feeRateLe (st.setInfo.getD z SetInfo.empty).feerate
          (st.setInfo.getD cur SetInfo.empty).feerate = true) →
        ∀ z ∈ seen ++ ys, feeRateLe (st.setInfo.getD z SetInfo.empty).feerate
          (st.setInfo.getD (ys.foldl (fun best y => if chunkBetter st ord y best then y else best) cur)
            SetInfo.empty).feerate = true := by
      intro ys
      induction ys with
      | nil => intro cur seen _ _ _ hle z hz; simp at hz; exact hle z hz
      | cons y zs ih =>
        intro cur seen hcur hys hseen hle
        simp only [List.foldl_cons]
        have hy : y ∈ a :: rest := hys y (List.mem_cons_self ..)
        have hrw : seen ++ y :: zs = (seen ++ [y]) ++ zs := by simp
        rw [hrw]
        have hzs : ∀ w ∈ zs, w ∈ a :: rest := fun w hw => hys w (List.mem_cons_of_mem y hw)
        have hseen' : ∀ z ∈ seen ++ [y], z ∈ a :: rest := by
          intro z hz
          simp only [List.mem_append, List.mem_singleton] at hz
          rcases hz with hz | rfl
          · exact hseen z hz
          · exact hy
        cases hb : chunkBetter st ord y cur
        · simp only [Bool.false_eq_true, ↓reduceIte]
          apply ih cur _ hcur hzs hseen'
          intro z hz
          simp only [List.mem_append, List.mem_singleton] at hz
          rcases hz with hz | rfl
          · exact hle z hz
          · exact sflOut_chunkBetter_false st ord z cur hb
        · simp only [↓reduceIte]
          apply ih y _ hy hzs hseen'
          intro z hz
          simp only [List.mem_append, List.mem_singleton] at hz
          rcases hz with hz | rfl
          · exact feeRateLe_trans _ _ _ (hpos z (hseen z hz)) (hpos cur hcur) (hpos y hy)
              (hle z hz) (sflOut_chunkBetter_true st ord y cur hb)
          · exact feeRateLe_refl _
    intro c hc
    rw [← h]
    apply key rest a [a] (List.mem_cons_self ..) (fun w hw => List.mem_cons_of_mem a hw)
      (fun z hz => by simp at hz; subst hz; exact List.mem_cons_self ..)
      (fun z hz => by simp at hz; subst hz; exact feeRateLe_refl _)
    simpa using hc

theorem sflOut_extReady_iff (g : DepGraph) (st : SpanningForestState) (em c : Nat) :
    chunkExternalReady g st em c = true ↔
      ∀ tx, maskHas (st.setInfo.getD c SetInfo.empty).transactions tx = true → ∀ a, maskHas (g.ancestors tx) a = true →
        maskHas (st.setInfo.getD c SetInfo.empty).transactions a = false → maskHas em a = true := by
  unfold chunkExternalReady
  simp only [List.all_eq_true, mem_maskToList_iff, maskIsSubset_iff, sflOut_maskHas_maskSub,
    Bool.and_eq_true, Bool.not_eq_true']
  constructor
  · intro h tx htx a ha hna
    exact h tx htx a ⟨ha, hna⟩
  · intro h tx htx a ⟨ha, hna⟩
    exact h tx htx a ha hna

theorem sflOut_pick_some (g : DepGraph) (ord : Nat → Nat → Ordering) (st : SpanningForestState)
    (rem : List Nat) (em c : Nat)
    (h : ∃ tx ∈ rem, isReadyTx g em tx = true ∧ (st.txChunkIdx.getD tx st.numTx) = c) :
    ∃ tx, tx ∈ rem ∧ (st.txChunkIdx.getD tx st.numTx) = c ∧
      pickNextTx g ord st rem em (some c) =
        some (tx, if (rem.erase tx).any (fun y => (st.txChunkIdx.getD y st.numTx) == c) then some c else none) := by
  obtain ⟨t0, ht0, hr0, hs0⟩ := h
  have hne : (rem.filter (fun tx => isReadyTx g em tx)).filter (fun tx => (st.txChunkIdx.getD tx st.numTx) == c) ≠ [] := by
    intro hnil
    have hm : t0 ∈ (rem.filter (fun tx => isReadyTx g em tx)).filter (fun tx => (st.txChunkIdx.getD tx st.numTx) == c) := by
      simp only [List.mem_filter, beq_iff_eq]
      exact ⟨⟨ht0, hr0⟩, hs0⟩
    rw [hnil] at hm; simp at hm
  obtain ⟨t, ht⟩ := pickBestBy_isSome (txBetter g ord) _ hne
  have hm := pickBestBy_mem _ _ _ ht
  simp only [List.mem_filter, beq_iff_eq] at hm
  refine ⟨t, hm.1.1, hm.2, ?_⟩
  unfold pickNextTx
  simp only [ht]

theorem sflOut_pick_none (g : DepGraph) (ord : Nat → Nat → Ordering) (st : SpanningForestState)
    (rem : List Nat) (em cs : Nat)
    (h : pickBestBy (chunkBetter st ord) ((maskToList st.chunkIdxs).filter (fun c => chunkExternalReady g st em c && (rem.filter (fun tx => isReadyTx g em tx)).any (fun tx => st.txChunkIdx.getD tx st.numTx == c))) = some cs) :
    ∃ tx, tx ∈ rem ∧ (st.txChunkIdx.getD tx st.numTx) = cs ∧
      pickNextTx g ord st rem em none =
        some (tx, if (rem.erase tx).any (fun y => (st.txChunkIdx.getD y st.numTx) == cs) then some cs else none) := by
  have hcm := pickBestBy_mem _ _ _ h
  simp only [List.mem_filter, Bool.and_eq_true, List.any_eq_true, beq_iff_eq] at hcm
  obtain ⟨_, _, t0, ht0, hs0⟩ := hcm
  have hne : (rem.filter (fun tx => isReadyTx g em tx)).filter (fun tx => (st.txChunkIdx.getD tx st.numTx) == cs) ≠ [] := by
    intro hnil
    have hm : t0 ∈ (rem.filter (fun tx => isReadyTx g em tx)).filter (fun tx => (st.txChunkIdx.getD tx st.numTx) == cs) := by
      simp only [List.mem_filter, beq_iff_eq] at ht0 ⊢
      exact ⟨ht0, hs0⟩
    rw [hnil] at hm; simp at hm
  obtain ⟨t, ht⟩ := pickBestBy_isSome (txBetter g ord) _ hne
  have hm := pickBestBy_mem _ _ _ ht
  simp only [List.mem_filter, beq_iff_eq] at hm
  refine ⟨t, hm.1.1, hm.2, ?_⟩
  unfold pickNextTx
  simp only [h, ht]

theorem sflOut_dominated (g : DepGraph) (st : SpanningForestState) (hvalid : ValidAcyclic g)
    (rank : Nat → Nat) (rem : List Nat) (em : Nat)
    (hc1 : ∀ x, maskHas g.used x = true →
      maskHas st.chunkIdxs (st.txChunkIdx.getD x st.numTx) = true ∧ maskHas (st.setInfo.getD (st.txChunkIdx.getD x st.numTx) SetInfo.empty).transactions x = true)
    (hc2 : ∀ s, maskHas st.chunkIdxs s = true → ∀ y,
      maskHas (st.setInfo.getD s SetInfo.empty).transactions y = true → maskHas g.used y = true ∧ (st.txChunkIdx.getD y st.numTx) = s)
    (hc4 : ∀ s, maskHas st.chunkIdxs s = true → 0 < (st.setInfo.getD s SetInfo.empty).feerate.size)
    (hA : ∀ y x, maskHas g.used y = true → maskHas (g.ancestors y) x = true → (st.txChunkIdx.getD x st.numTx) ≠ (st.txChunkIdx.getD y st.numTx) →
      rank (st.txChunkIdx.getD x st.numTx) < rank (st.txChunkIdx.getD y st.numTx) ∧ feeRateLe (st.setInfo.getD (st.txChunkIdx.getD y st.numTx) SetInfo.empty).feerate (st.setInfo.getD (st.txChunkIdx.getD x st.numTx) SetInfo.empty).feerate = true)
    (hsub : ∀ x ∈ rem, maskHas g.used x = true)
    (hem : ∀ i, maskHas em i = true ↔ (maskHas g.used i = true ∧ i ∉ rem)) :
    ∀ n d, rank d < n → maskHas st.chunkIdxs d = true → (∃ y ∈ rem, (st.txChunkIdx.getD y st.numTx) = d) →
      ∃ r ∈ ((maskToList st.chunkIdxs).filter (fun c => chunkExternalReady g st em c && (rem.filter (fun tx => isReadyTx g em tx)).any (fun tx => st.txChunkIdx.getD tx st.numTx == c))), feeRateLe (st.setInfo.getD d SetInfo.empty).feerate (st.setInfo.getD r SetInfo.empty).feerate = true := by
  have hcover : ∀ i, maskHas g.used i = true → maskHas em i = true ∨ i ∈ rem := by
    intro i hi
    by_cases h : i ∈ rem
    · exact Or.inr h
    · exact Or.inl ((hem i).mpr ⟨hi, h⟩)
  intro n
  induction n with
  | zero => intro d h; omega
  | succ k ih =>
    intro d hlt hd ⟨y0, hy0, hsy0⟩
    by_cases hbad : ∃ tx a, maskHas (st.setInfo.getD d SetInfo.empty).transactions tx = true ∧ maskHas (g.ancestors tx) a = true ∧
        maskHas (st.setInfo.getD d SetInfo.empty).transactions a = false ∧ maskHas em a = false
    · obtain ⟨tx, a, htx, ha, hna, hea⟩ := hbad
      obtain ⟨htxu, htxs⟩ := hc2 d hd tx htx
      have hau := hvalid.ancClosed tx a htxu ha
      have harem : a ∈ rem := by
        apply Classical.byContradiction
        intro hn
        have := (hem a).mpr ⟨hau, hn⟩
        rw [hea] at this; contradiction
      have hsa : (st.txChunkIdx.getD a st.numTx) ≠ d := by
        intro e
        have := (hc1 a hau).2
        rw [e, hna] at this; contradiction
      have htop := hA tx a htxu ha (by rw [htxs]; exact hsa)
      rw [htxs] at htop
      obtain ⟨r, hr, hfr⟩ := ih (st.txChunkIdx.getD a st.numTx) (by omega) (hc1 a hau).1 ⟨a, harem, rfl⟩
      have hrc : maskHas st.chunkIdxs r = true := by
        simp only [List.mem_filter] at hr
        exact (mem_maskToList_iff _ _).mp hr.1
      exact ⟨r, hr, feeRateLe_trans _ _ _ (hc4 d hd) (hc4 _ (hc1 a hau).1) (hc4 r hrc) htop.2 hfr⟩
    · have hext : chunkExternalReady g st em d = true := by
        rw [sflOut_extReady_iff]
        intro tx htx a ha hna
        cases hea : maskHas em a
        · exact absurd ⟨tx, a, htx, ha, hna, hea⟩ hbad
        · rfl
      have hext' := (sflOut_extReady_iff g st em d).mp hext
      have hready := sflOut_exists_ready_in g hvalid rem em hsub hcover _
        (rem.filter (fun x => (st.txChunkIdx.getD x st.numTx) == d)) (Nat.le_refl _)
        (by
          intro hnil
          have hm : y0 ∈ rem.filter (fun x => (st.txChunkIdx.getD x st.numTx) == d) := by
            simp only [List.mem_filter, beq_iff_eq]
            exact ⟨hy0, hsy0⟩
          rw [hnil] at hm; simp at hm)
        (fun x hx => (List.mem_filter.mp hx).1)
        (by
          intro x hx p hp hpx hanc
          simp only [List.mem_filter, beq_iff_eq] at hx ⊢
          refine ⟨hp, ?_⟩
          apply Classical.byContradiction
          intro hsp
          have hxu := hsub x hx.1
          have hxin : maskHas (st.setInfo.getD d SetInfo.empty).transactions x = true := by
            have := (hc1 x hxu).2; rw [hx.2] at this; exact this
          have hpn : maskHas (st.setInfo.getD d SetInfo.empty).transactions p = false := by
            cases hq : maskHas (st.setInfo.getD d SetInfo.empty).transactions p
            · rfl
            · exact absurd (hc2 d hd p hq).2 hsp
          have := ((hem p).mp (hext' x hxin p hanc hpn)).2
          exact this hp)
      obtain ⟨tx, htx, htxr⟩ := hready
      refine ⟨d, ?_, feeRateLe_refl _⟩
      simp only [List.mem_filter, beq_iff_eq] at htx
      simp only [List.mem_filter, Bool.and_eq_true, List.any_eq_true, beq_iff_eq]
      exact ⟨(mem_maskToList_iff _ _).mpr hd, hext, tx, ⟨htx.1, htxr⟩, htx.2⟩

theorem sflOut_loop (g : DepGraph) (ord : Nat → Nat → Ordering) (st : SpanningForestState)
    (hvalid : ValidAcyclic g) (rank : Nat → Nat)
    (hc1 : ∀ x, maskHas g.used x = true →
      maskHas st.chunkIdxs (st.txChunkIdx.getD x st.numTx) = true ∧ maskHas (st.setInfo.getD (st.txChunkIdx.getD x st.numTx) SetInfo.empty).transactions x = true)
    (hc2 : ∀ s, maskHas st.chunkIdxs s = true → ∀ y,
      maskHas (st.setInfo.getD s SetInfo.empty).transactions y = true → maskHas g.used y = true ∧ (st.txChunkIdx.getD y st.numTx) = s)
    (hc4 : ∀ s, maskHas st.chunkIdxs s = true → 0 < (st.setInfo.getD s SetInfo.empty).feerate.size)
    (hA : ∀ y x, maskHas g.used y = true → maskHas (g.ancestors y) x = true → (st.txChunkIdx.getD x st.numTx) ≠ (st.txChunkIdx.getD y st.numTx) →
      rank (st.txChunkIdx.getD x st.numTx) < rank (st.txChunkIdx.getD y st.numTx) ∧ feeRateLe (st.setInfo.getD (st.txChunkIdx.getD y st.numTx) SetInfo.empty).feerate (st.setInfo.getD (st.txChunkIdx.getD x st.numTx) SetInfo.empty).feerate = true) :
    ∀ (n : Nat) (rem : List Nat) (em : Nat) (cur : Option Nat) (accRev : List Nat),
      rem.length ≤ n → rem.Nodup →
      (∀ x ∈ rem, maskHas g.used x = true) →
      (∀ i, maskHas em i = true ↔ (maskHas g.used i = true ∧ i ∉ rem)) →
      (∀ c, cur = some c → (∃ y ∈ rem, (st.txChunkIdx.getD y st.numTx) = c) ∧
        ∀ y a, maskHas g.used y = true → (st.txChunkIdx.getD y st.numTx) = c → maskHas (g.ancestors y) a = true →
          (st.txChunkIdx.getD a st.numTx) ≠ c → a ∉ rem) →
      (∀ y z, y ∈ rem → maskHas g.used z = true → (st.txChunkIdx.getD z st.numTx) = (st.txChunkIdx.getD y st.numTx) → cur ≠ some (st.txChunkIdx.getD y st.numTx) → z ∈ rem) →
      ∃ (pre : List Nat) (segs : List (List Nat × Nat)),
        getLinearizationLoop g ord st rem em cur accRev = accRev.reverse ++ (pre ++ (segs.map Prod.fst).flatten) ∧
        (∀ y, y ∈ pre ↔ (y ∈ rem ∧ cur = some (st.txChunkIdx.getD y st.numTx))) ∧
        (∀ e ∈ segs, maskHas st.chunkIdxs e.2 = true ∧
          (∀ y, y ∈ e.1 ↔ maskHas (st.setInfo.getD e.2 SetInfo.empty).transactions y = true) ∧ ∃ y ∈ rem, (st.txChunkIdx.getD y st.numTx) = e.2) ∧
        Common.ChunkLinearize.MonotoneChunks (segs.map (fun e => (st.setInfo.getD e.2 SetInfo.empty).feerate)) := by
  intro n
  induction n with
  | zero =>
    intro rem em cur accRev hle _ _ _ _ _
    have : rem = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    refine ⟨[], [], ?_, ?_, ?_, ?_⟩
    · unfold getLinearizationLoop; simp
    · simp
    · simp
    · simp [Common.ChunkLinearize.MonotoneChunks]
  | succ k ih =>
    intro rem em cur accRev hle hnd hsub hem hI4 hI5
    by_cases hnil : rem = []
    · subst hnil
      refine ⟨[], [], ?_, ?_, ?_, ?_⟩
      · unfold getLinearizationLoop; simp
      · simp
      · simp
      · simp [Common.ChunkLinearize.MonotoneChunks]
    have hie : rem.isEmpty = false := by
      cases rem with
      | nil => exact absurd rfl hnil
      | cons _ _ => rfl
    have hcover : ∀ i, maskHas g.used i = true → maskHas em i = true ∨ i ∈ rem := by
      intro i hi
      by_cases h : i ∈ rem
      · exact Or.inr h
      · exact Or.inl ((hem i).mpr ⟨hi, h⟩)
    have step : ∀ (c tx : Nat) (b : Bool) (nc : Option Nat), tx ∈ rem → (st.txChunkIdx.getD tx st.numTx) = c →
        b = (rem.erase tx).any (fun y => (st.txChunkIdx.getD y st.numTx) == c) →
        nc = (if b then some c else none) →
        pickNextTx g ord st rem em cur = some (tx, nc) →
        (∀ y a, maskHas g.used y = true → (st.txChunkIdx.getD y st.numTx) = c → maskHas (g.ancestors y) a = true →
          (st.txChunkIdx.getD a st.numTx) ≠ c → a ∉ rem) →
        (∀ y z, y ∈ rem → maskHas g.used z = true → (st.txChunkIdx.getD z st.numTx) = (st.txChunkIdx.getD y st.numTx) → (st.txChunkIdx.getD y st.numTx) ≠ c → z ∈ rem) →
        ∃ (pre : List Nat) (segs : List (List Nat × Nat)),
          getLinearizationLoop g ord st rem em cur accRev =
            (tx :: accRev).reverse ++ (pre ++ (segs.map Prod.fst).flatten) ∧
          (∀ y, y ∈ pre ↔ (y ∈ rem.erase tx ∧ (st.txChunkIdx.getD y st.numTx) = c)) ∧
          (∀ e ∈ segs, maskHas st.chunkIdxs e.2 = true ∧
            (∀ y, y ∈ e.1 ↔ maskHas (st.setInfo.getD e.2 SetInfo.empty).transactions y = true) ∧ ∃ y ∈ rem, (st.txChunkIdx.getD y st.numTx) = e.2) ∧
          Common.ChunkLinearize.MonotoneChunks (segs.map (fun e => (st.setInfo.getD e.2 SetInfo.empty).feerate)) := by
      intro c tx b nc htx hstx hb hnc hpick hext hI5c
      have hlenLt : (rem.erase tx).length < rem.length := by
        rw [List.length_erase_of_mem htx]
        have := List.length_pos_of_mem htx
        omega
      have hunfold : getLinearizationLoop g ord st rem em cur accRev =
          getLinearizationLoop g ord st (rem.erase tx) (maskSet em tx) nc (tx :: accRev) := by
        conv => lhs; unfold getLinearizationLoop
        simp only [hie, Bool.false_eq_true, ↓reduceIte, hpick, hlenLt, ↓reduceDIte]
      have hmemE : ∀ y, y ∈ rem.erase tx ↔ y ≠ tx ∧ y ∈ rem := fun y => hnd.mem_erase_iff
      have hbT : b = true → ∃ y ∈ rem.erase tx, (st.txChunkIdx.getD y st.numTx) = c := by
        intro h
        rw [h] at hb
        obtain ⟨y, hy, hyc⟩ := List.any_eq_true.mp hb.symm
        exact ⟨y, hy, beq_iff_eq.mp hyc⟩
      have hbF : b = false → ∀ y ∈ rem.erase tx, (st.txChunkIdx.getD y st.numTx) ≠ c := by
        intro h y hy hyc
        rw [h] at hb
        have := List.any_eq_false.mp hb.symm y hy
        simp [hyc] at this
      have hlen' : (rem.erase tx).length ≤ k := by
        rw [List.length_erase_of_mem htx]; omega
      have hem' : ∀ i, maskHas (maskSet em tx) i = true ↔
          (maskHas g.used i = true ∧ i ∉ rem.erase tx) := by
        intro i
        rw [maskHas_maskSet]
        simp only [Bool.or_eq_true, decide_eq_true_eq]
        constructor
        · rintro (h | rfl)
          · have := (hem i).mp h
            exact ⟨this.1, fun hi => this.2 (List.mem_of_mem_erase hi)⟩
          · exact ⟨hsub _ htx, fun hi => ((hmemE _).mp hi).1 rfl⟩
        · rintro ⟨hu, hn⟩
          by_cases hit : tx = i
          · exact Or.inr hit
          · left
            apply (hem i).mpr ⟨hu, ?_⟩
            intro hi
            exact hn ((hmemE i).mpr ⟨fun e => hit e.symm, hi⟩)
      have hI4' : ∀ c', nc = some c' → (∃ y ∈ rem.erase tx, (st.txChunkIdx.getD y st.numTx) = c') ∧
          ∀ y a, maskHas g.used y = true → (st.txChunkIdx.getD y st.numTx) = c' → maskHas (g.ancestors y) a = true →
            (st.txChunkIdx.getD a st.numTx) ≠ c' → a ∉ rem.erase tx := by
        intro c' hc'
        cases hbb : b
        · rw [hbb] at hnc; rw [hnc] at hc'; simp at hc'
        · rw [hbb] at hnc; rw [hnc] at hc'
          simp only [↓reduceIte, Option.some.injEq] at hc'
          subst hc'
          refine ⟨hbT hbb, ?_⟩
          intro y a hy hyc ha hac hae
          exact hext y a hy hyc ha hac (List.mem_of_mem_erase hae)
      have hI5' : ∀ y z, y ∈ rem.erase tx → maskHas g.used z = true → (st.txChunkIdx.getD z st.numTx) = (st.txChunkIdx.getD y st.numTx) →
          nc ≠ some (st.txChunkIdx.getD y st.numTx) → z ∈ rem.erase tx := by
        intro y z hy hz hzy hnc'
        have hyc : (st.txChunkIdx.getD y st.numTx) ≠ c := by
          cases hbb : b
          · exact hbF hbb y hy
          · rw [hbb] at hnc
            intro e
            apply hnc'
            rw [hnc, e]; rfl
        have hzr := hI5c y z (List.mem_of_mem_erase hy) hz hzy hyc
        refine (hmemE z).mpr ⟨?_, hzr⟩
        intro e
        subst e
        exact hyc (hzy ▸ hstx)
      obtain ⟨pre', segs', heq, hpre', hsegs', hmono'⟩ :=
        ih (rem.erase tx) (maskSet em tx) nc (tx :: accRev) hlen' (hnd.erase tx)
          (fun x hx => hsub x (List.mem_of_mem_erase hx)) hem' hI4' hI5'
      refine ⟨pre', segs', by rw [hunfold, heq], ?_, ?_, hmono'⟩
      · intro y
        rw [hpre' y]
        cases hbb : b
        · rw [hbb] at hnc
          rw [hnc]
          simp only [Bool.false_eq_true, ↓reduceIte, reduceCtorEq, and_false, false_iff, not_and]
          exact hbF hbb y
        · rw [hbb] at hnc
          rw [hnc]
          simp only [↓reduceIte, Option.some.injEq]
          constructor
          · rintro ⟨h1, h2⟩; exact ⟨h1, h2.symm⟩
          · rintro ⟨h1, h2⟩; exact ⟨h1, h2.symm⟩
      · intro e he
        obtain ⟨h1, h2, y, hy, hye⟩ := hsegs' e he
        exact ⟨h1, h2, y, List.mem_of_mem_erase hy, hye⟩
    cases cur with
    | some c =>
      obtain ⟨⟨y0, hy0, hsy0⟩, hext⟩ := hI4 c rfl
      have hready := sflOut_exists_ready_in g hvalid rem em hsub hcover _
        (rem.filter (fun x => (st.txChunkIdx.getD x st.numTx) == c)) (Nat.le_refl _)
        (by
          intro hnil
          have hm : y0 ∈ rem.filter (fun x => (st.txChunkIdx.getD x st.numTx) == c) := by
            simp only [List.mem_filter, beq_iff_eq]
            exact ⟨hy0, hsy0⟩
          rw [hnil] at hm; simp at hm)
        (fun x hx => (List.mem_filter.mp hx).1)
        (by
          intro x hx p hp hpx hanc
          simp only [List.mem_filter, beq_iff_eq] at hx ⊢
          refine ⟨hp, ?_⟩
          apply Classical.byContradiction
          intro hsp
          exact hext x p (hsub x hx.1) hx.2 hanc hsp hp)
      obtain ⟨t0, ht0, hr0⟩ := hready
      simp only [List.mem_filter, beq_iff_eq] at ht0
      obtain ⟨tx, htx, hstx, hpick⟩ := sflOut_pick_some g ord st rem em c ⟨t0, ht0.1, hr0, ht0.2⟩
      obtain ⟨pre', segs', heq, hpre', hsegs', hmono'⟩ :=
        step c tx _ _ htx hstx rfl rfl hpick hext
          (fun y z hy hz hzy hyc => hI5 y z hy hz hzy (fun e => hyc (Option.some.inj e).symm))
      refine ⟨tx :: pre', segs', ?_, ?_, hsegs', hmono'⟩
      · rw [heq]; simp
      · intro y
        simp only [List.mem_cons, Option.some.injEq]
        constructor
        · rintro (rfl | h)
          · exact ⟨htx, hstx.symm⟩
          · have := (hpre' y).mp h
            exact ⟨List.mem_of_mem_erase this.1, this.2.symm⟩
        · rintro ⟨h1, h2⟩
          by_cases hyt : y = tx
          · exact Or.inl hyt
          · exact Or.inr ((hpre' y).mpr ⟨(hnd.mem_erase_iff).mpr ⟨hyt, h1⟩, h2.symm⟩)
    | none =>
      obtain ⟨r0, hr0⟩ : ∃ r0, r0 ∈ rem := by
        cases rem with
        | nil => exact absurd rfl hnil
        | cons a _ => exact ⟨a, List.mem_cons_self ..⟩
      have hr0u := hsub r0 hr0
      obtain ⟨r, hr, _⟩ := sflOut_dominated g st hvalid rank rem em hc1 hc2 hc4 hA hsub hem
        _ (st.txChunkIdx.getD r0 st.numTx) (Nat.lt_succ_self _) (hc1 r0 hr0u).1 ⟨r0, hr0, rfl⟩
      have hrcne : ((maskToList st.chunkIdxs).filter (fun c => chunkExternalReady g st em c && (rem.filter (fun tx => isReadyTx g em tx)).any (fun tx => st.txChunkIdx.getD tx st.numTx == c))) ≠ [] := by
        intro h; rw [h] at hr; simp at hr
      obtain ⟨cs, hcs⟩ := pickBestBy_isSome (chunkBetter st ord) _ hrcne
      have hcsm := pickBestBy_mem _ _ _ hcs
      have hcsm' := hcsm
      simp only [List.mem_filter, Bool.and_eq_true] at hcsm'
      have hcsc : maskHas st.chunkIdxs cs = true := (mem_maskToList_iff _ _).mp hcsm'.1
      have hextcs := (sflOut_extReady_iff g st em cs).mp hcsm'.2.1
      have hext : ∀ y a, maskHas g.used y = true → (st.txChunkIdx.getD y st.numTx) = cs → maskHas (g.ancestors y) a = true →
          (st.txChunkIdx.getD a st.numTx) ≠ cs → a ∉ rem := by
        intro y a hy hyc ha hac har
        have hyin : maskHas (st.setInfo.getD cs SetInfo.empty).transactions y = true := by
          have := (hc1 y hy).2; rw [hyc] at this; exact this
        have han : maskHas (st.setInfo.getD cs SetInfo.empty).transactions a = false := by
          cases hq : maskHas (st.setInfo.getD cs SetInfo.empty).transactions a
          · rfl
          · exact absurd (hc2 cs hcsc a hq).2 hac
        exact ((hem a).mp (hextcs y hyin a ha han)).2 har
      obtain ⟨tx, htx, hstx, hpick⟩ := sflOut_pick_none g ord st rem em cs hcs
      obtain ⟨pre', segs', heq, hpre', hsegs', hmono'⟩ :=
        step cs tx _ _ htx hstx rfl rfl hpick hext
          (fun y z hy hz hzy _ => hI5 y z hy hz hzy (by simp))
      have hRCpos : ∀ c ∈ ((maskToList st.chunkIdxs).filter (fun c => chunkExternalReady g st em c && (rem.filter (fun tx => isReadyTx g em tx)).any (fun tx => st.txChunkIdx.getD tx st.numTx == c))), 0 < (st.setInfo.getD c SetInfo.empty).feerate.size := by
        intro c hc
        simp only [List.mem_filter] at hc
        exact hc4 c ((mem_maskToList_iff _ _).mp hc.1)
      refine ⟨[], (tx :: pre', cs) :: segs', ?_, ?_, ?_, ?_⟩
      · rw [heq]; simp
      · intro y; simp
      · intro e he
        simp only [List.mem_cons] at he
        rcases he with rfl | he
        · refine ⟨hcsc, ?_, tx, htx, hstx⟩
          intro y
          simp only [List.mem_cons]
          constructor
          · rintro (rfl | h)
            · have := (hc1 y (hsub y htx)).2; rw [hstx] at this; exact this
            · have := (hpre' y).mp h
              have h2 := (hc1 y (hsub y (List.mem_of_mem_erase this.1))).2
              rw [this.2] at h2; exact h2
          · intro hy
            obtain ⟨hyu, hys⟩ := hc2 cs hcsc y hy
            have hyr : y ∈ rem := hI5 tx y htx hyu (by rw [hys, hstx]) (by simp)
            by_cases hyt : y = tx
            · exact Or.inl hyt
            · exact Or.inr ((hpre' y).mpr ⟨(hnd.mem_erase_iff).mpr ⟨hyt, hyr⟩, hys⟩)
        · exact hsegs' e he
      · cases segs' with
        | nil => simp [Common.ChunkLinearize.MonotoneChunks]
        | cons p ps =>
          simp only [List.map_cons, Common.ChunkLinearize.MonotoneChunks]
          simp only [List.map_cons] at hmono'
          refine ⟨?_, hmono'⟩
          obtain ⟨hpc, _, y, hy, hyp⟩ := hsegs' p (List.mem_cons_self ..)
          obtain ⟨r', hr', hfr'⟩ := sflOut_dominated g st hvalid rank rem em hc1 hc2 hc4 hA hsub hem
            _ p.2 (Nat.lt_succ_self _) hpc ⟨y, hy, hyp⟩
          have hcsmax := sflOut_pickBest_chunk st ord _ hRCpos cs hcs r' hr'
          exact feeRateLe_trans _ _ _ (hc4 _ hpc) (hRCpos r' hr') (hc4 cs hcsc) hfr' hcsmax

theorem getLinearization_chunks (g : DepGraph) (ord : Nat → Nat → Ordering)
    (st : SpanningForestState) (hvalid : ValidAcyclic g)
    (hc1 : ∀ x, maskHas g.used x = true →
      maskHas st.chunkIdxs (st.txChunkIdx.getD x st.numTx) = true ∧
      maskHas (st.setInfo.getD (st.txChunkIdx.getD x st.numTx) SetInfo.empty).transactions x = true)
    (hc2 : ∀ s, maskHas st.chunkIdxs s = true → ∀ y,
      maskHas (st.setInfo.getD s SetInfo.empty).transactions y = true →
      maskHas g.used y = true ∧ st.txChunkIdx.getD y st.numTx = s)
    (_hc3 : ∀ s, maskHas st.chunkIdxs s = true →
      ∃ y, maskHas (st.setInfo.getD s SetInfo.empty).transactions y = true)
    (hc4 : ∀ s, maskHas st.chunkIdxs s = true → 0 < (st.setInfo.getD s SetInfo.empty).feerate.size)
    (htopo : ∃ rank : Nat → Nat, ∀ x y, maskHas g.used x = true → maskHas g.used y = true →
      maskHas (g.getReducedParents y) x = true →
      st.txChunkIdx.getD x st.numTx ≠ st.txChunkIdx.getD y st.numTx →
      rank (st.txChunkIdx.getD x st.numTx) < rank (st.txChunkIdx.getD y st.numTx) ∧
      feeRateLe (st.setInfo.getD (st.txChunkIdx.getD y st.numTx) SetInfo.empty).feerate
        (st.setInfo.getD (st.txChunkIdx.getD x st.numTx) SetInfo.empty).feerate = true) :
    ∃ segs : List (List Nat × Nat),
      st.getLinearization g ord = (segs.map Prod.fst).flatten ∧
      (∀ e ∈ segs, maskHas st.chunkIdxs e.2 = true ∧
        ∀ y, y ∈ e.1 ↔ maskHas (st.setInfo.getD e.2 SetInfo.empty).transactions y = true) ∧
      Common.ChunkLinearize.MonotoneChunks (segs.map (fun e => (st.setInfo.getD e.2 SetInfo.empty).feerate)) := by
  obtain ⟨rank, hrank⟩ := htopo
  have hpos : ∀ x, maskHas g.used x = true →
      0 < (st.setInfo.getD (st.txChunkIdx.getD x st.numTx) SetInfo.empty).feerate.size :=
    fun x hx => hc4 _ (hc1 x hx).1
  have hA := sflOut_anc_topo g hvalid (fun x => st.txChunkIdx.getD x st.numTx) rank
    (fun s => (st.setInfo.getD s SetInfo.empty).feerate) hpos hrank
  obtain ⟨pre, segs, heq, hpre, hsegs, hmono⟩ :=
    sflOut_loop g ord st hvalid rank hc1 hc2 hc4 hA _ (maskToList g.used) 0 none []
      (Nat.le_refl _) (maskToList_nodup _)
      (fun x hx => (mem_maskToList_iff _ _).mp hx)
      (by
        intro i
        rw [maskHas_zero, mem_maskToList_iff]
        simp)
      (by intro c hc; simp at hc)
      (fun y z _ hz _ _ => (mem_maskToList_iff _ _).mpr hz)
  have hpre0 : pre = [] := by
    cases pre with
    | nil => rfl
    | cons a _ =>
      have := ((hpre a).mp (List.mem_cons_self ..)).2
      simp at this
  subst hpre0
  refine ⟨segs, ?_, fun e he => ⟨(hsegs e he).1, (hsegs e he).2.1⟩, hmono⟩
  unfold SpanningForestState.getLinearization DepGraph.positionsList
  rw [heq]
  simp

end ClusterLinearize
