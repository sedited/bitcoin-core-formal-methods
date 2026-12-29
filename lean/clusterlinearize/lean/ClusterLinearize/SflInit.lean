import ClusterLinearize.SflActivate
open Common
namespace ClusterLinearize

abbrev SiSt := Array Nat × Array Nat × Array Nat × Array SetInfo × Nat × Nat

def siInner (g : DepGraph) (a : Nat) (c : Array Nat) (p : Nat) : Array Nat :=
  if p < g.positionRange then c.set! p (maskSet (c.getD p 0) a) else c

def siStep (g : DepGraph) (b : SiSt) (a : Nat) : SiSt :=
  (b.1.set! a (g.getReducedParents a),
   (maskToList (g.getReducedParents a)).foldl (siInner g a) b.2.1,
   b.2.2.1.set! a b.2.2.2.2.2,
   b.2.2.2.1.set! b.2.2.2.2.2 (SetInfo.singleton g a),
   b.2.2.2.2.1 + maskCount (g.getReducedParents a), b.2.2.2.2.2 + 1)

def siInit (g : DepGraph) : SiSt :=
  (Array.replicate g.positionRange 0, Array.replicate g.positionRange 0, Array.replicate g.positionRange 0,
   Array.replicate (maskToList g.positions).length SetInfo.empty, 0, 0)

def siFin (g : DepGraph) : SiSt := (maskToList g.positions).foldl (siStep g) (siInit g)

def siUp (g : DepGraph) (i : Nat) : Nat :=
  (siFin g).1.getD (maskFirst ((siFin g).2.2.2.1.getD i SetInfo.empty).transactions) 0

def siDown (g : DepGraph) (i : Nat) : Nat :=
  (siFin g).2.1.getD (maskFirst ((siFin g).2.2.2.1.getD i SetInfo.empty).transactions) 0

theorem si_fields (g : DepGraph) (seed : UInt64) :
    (SpanningForestState.init g seed).txParents = (siFin g).1 ∧
    (SpanningForestState.init g seed).txChildren = (siFin g).2.1 ∧
    (SpanningForestState.init g seed).txChunkIdx = (siFin g).2.2.1 ∧
    (SpanningForestState.init g seed).setInfo = (siFin g).2.2.2.1 ∧
    (SpanningForestState.init g seed).reachableUp =
      (List.range' 0 [:(maskToList g.positions).length].size).foldl (fun b i => b.set! i (siUp g i))
        (Array.replicate (maskToList g.positions).length 0) ∧
    (SpanningForestState.init g seed).reachableDown =
      (List.range' 0 [:(maskToList g.positions).length].size).foldl (fun b i => b.set! i (siDown g i))
        (Array.replicate (maskToList g.positions).length 0) ∧
    (SpanningForestState.init g seed).activeChildren = Array.replicate g.positionRange 0 ∧
    (SpanningForestState.init g seed).depTopIdx = Array.replicate g.positionRange (Array.replicate g.positionRange 0) ∧
    (SpanningForestState.init g seed).txIdxs = g.positions ∧
    (SpanningForestState.init g seed).posRange = g.positionRange ∧
    (SpanningForestState.init g seed).numTx = (maskToList g.positions).length ∧
    (SpanningForestState.init g seed).chunkIdxs = maskFill (maskToList g.positions).length := by
  simp only [SpanningForestState.init, ite_pure_yield, List.forIn_pure_yield_eq_foldl, Id.run,
    bind_pure_comp, map_pure, Std.Legacy.Range.forIn_eq_forIn_range']
  refine ⟨rfl, rfl, rfl, rfl, ?_, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · show ((List.range' 0 [:(maskToList g.positions).length].size).foldl
        (fun b i => (b.1.set! i (siUp g i), b.2.set! i (siDown g i)))
        (Array.replicate (maskToList g.positions).length 0, Array.replicate (maskToList g.positions).length 0)).1 = _
    rw [foldl_fst_eq _ _ (fun b i => b.set! i (siUp g i)) (fun _ _ => rfl)]
  · show ((List.range' 0 [:(maskToList g.positions).length].size).foldl
        (fun b i => (b.1.set! i (siUp g i), b.2.set! i (siDown g i)))
        (Array.replicate (maskToList g.positions).length 0, Array.replicate (maskToList g.positions).length 0)).2 = _
    rw [foldl_snd_eq _ _ (fun b i => b.set! i (siDown g i)) (fun _ _ => rfl)]

structure SiInv (g : DepGraph) (N : Nat) (done : List Nat) (b : SiSt) : Prop where
  pSz : b.1.size = g.positionRange
  pVal : ∀ x, x ∈ done → b.1.getD x 0 = g.getReducedParents x
  cSz : b.2.1.size = g.positionRange
  cVal : ∀ x c, x < g.positionRange →
    (maskHas (b.2.1.getD x 0) c = true ↔ c ∈ done ∧ maskHas (g.getReducedParents c) x = true)
  tSz : b.2.2.1.size = g.positionRange
  tVal : ∀ i (h : i < done.length), b.2.2.1.getD done[i] 0 = i
  sSz : b.2.2.2.1.size = N
  sVal : ∀ i (h : i < done.length), b.2.2.2.1.getD i SetInfo.empty = SetInfo.singleton g done[i]
  cnt : b.2.2.2.2.2 = done.length

theorem si_getD_rep {α : Type} (n i : Nat) (v d : α) :
    (Array.replicate n v).getD i d = if i < n then v else d := by
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_replicate]
  by_cases h : i < n
  · rw [ite_eq_left h, ite_eq_left h]; rfl
  · rw [ite_eq_right h, ite_eq_right h]; rfl

theorem si_inner (g : DepGraph) (a : Nat) (ps : List Nat) (c : Array Nat) (hc : c.size = g.positionRange) :
    (ps.foldl (siInner g a) c).size = c.size ∧ ∀ x y, x < c.size →
      (maskHas ((ps.foldl (siInner g a) c).getD x 0) y = true ↔
        maskHas (c.getD x 0) y = true ∨ (x ∈ ps ∧ y = a)) := by
  induction ps generalizing c with
  | nil => simp
  | cons p ps ih =>
    simp only [List.foldl_cons]
    have hsz : (siInner g a c p).size = c.size := by
      unfold siInner
      by_cases hp : p < g.positionRange
      · rw [ite_eq_left hp, size_set!]
      · rw [ite_eq_right hp]
    obtain ⟨ih1, ih2⟩ := ih (siInner g a c p) (by rw [hsz, hc])
    refine ⟨by rw [ih1, hsz], ?_⟩
    intro x y hx
    rw [ih2 x y (by rw [hsz]; exact hx)]
    have hstep : maskHas ((siInner g a c p).getD x 0) y = true ↔ maskHas (c.getD x 0) y = true ∨ (x = p ∧ y = a) := by
      unfold siInner
      by_cases hp : p < g.positionRange
      · rw [ite_eq_left hp, getD_set!]
        by_cases hpx : p = x
        · subst hpx
          rw [ite_eq_left ⟨rfl, by omega⟩, maskHas_maskSet_iff]
          constructor
          · rintro (h | h)
            · exact Or.inl h
            · exact Or.inr ⟨rfl, h.symm⟩
          · rintro (h | h)
            · exact Or.inl h
            · exact Or.inr h.2.symm
        · rw [ite_eq_right (fun h => hpx h.1)]
          constructor
          · exact Or.inl
          · rintro (h | h)
            · exact h
            · exact absurd h.1.symm hpx
      · rw [ite_eq_right hp]
        constructor
        · exact Or.inl
        · rintro (h | h)
          · exact h
          · exact absurd (h.1 ▸ hc ▸ hx) hp
    rw [hstep, List.mem_cons]
    constructor
    · rintro ((h | h) | h)
      · exact Or.inl h
      · exact Or.inr ⟨Or.inl h.1, h.2⟩
      · exact Or.inr ⟨Or.inr h.1, h.2⟩
    · rintro (h | ⟨h1 | h1, h2⟩)
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr ⟨h1, h2⟩)
      · exact Or.inr ⟨h1, h2⟩

theorem si_step (g : DepGraph) (N : Nat) (done : List Nat) (b : SiSt) (a : Nat) (hI : SiInv g N done b)
    (ha : a ∉ done) (haR : a < g.positionRange) (hN : done.length < N) :
    SiInv g N (done ++ [a]) (siStep g b a) := by
  obtain ⟨hin1, hin2⟩ := si_inner g a (maskToList (g.getReducedParents a)) b.2.1 hI.cSz
  constructor
  · simp only [siStep]; rw [size_set!, hI.pSz]
  · intro x hx
    simp only [siStep]
    rw [getD_set!]
    by_cases hxa : a = x
    · subst hxa
      rw [ite_eq_left ⟨rfl, by rw [hI.pSz]; exact haR⟩]
    · rw [ite_eq_right (fun h => hxa h.1)]
      rcases List.mem_append.mp hx with h | h
      · exact hI.pVal x h
      · exact absurd (List.mem_singleton.mp h).symm hxa
  · simp only [siStep]; rw [hin1, hI.cSz]
  · intro x c hx
    simp only [siStep]
    rw [hin2 x c (by rw [hI.cSz]; exact hx), hI.cVal x c hx, mem_maskToList_iff, List.mem_append,
      List.mem_singleton]
    constructor
    · rintro (h | h)
      · exact ⟨Or.inl h.1, h.2⟩
      · exact ⟨Or.inr h.2, h.2 ▸ h.1⟩
    · rintro ⟨h1 | h1, h2⟩
      · exact Or.inl ⟨h1, h2⟩
      · exact Or.inr ⟨h1 ▸ h2, h1⟩
  · simp only [siStep]; rw [size_set!, hI.tSz]
  · intro i hi
    simp only [siStep]
    rw [getD_set!]
    by_cases hil : i < done.length
    · rw [List.getElem_append_left hil]
      have hne : a ≠ done[i] := fun h => ha (h ▸ List.getElem_mem hil)
      rw [ite_eq_right (fun h => hne h.1)]
      exact hI.tVal i hil
    · have hieq : i = done.length := by simp at hi; omega
      rw [List.getElem_concat_length hieq]
      rw [ite_eq_left ⟨rfl, by rw [hI.tSz]; exact haR⟩, hI.cnt, hieq]
  · simp only [siStep]; rw [size_set!, hI.sSz]
  · intro i hi
    simp only [siStep]
    rw [getD_set!, hI.cnt]
    by_cases hil : i < done.length
    · rw [List.getElem_append_left hil, ite_eq_right (fun h => by omega)]
      exact hI.sVal i hil
    · have hieq : i = done.length := by simp at hi; omega
      rw [List.getElem_concat_length hieq, ite_eq_left ⟨hieq.symm, by rw [hI.sSz]; exact hN⟩]
  · simp only [siStep]; rw [hI.cnt]; simp

theorem si_fold (g : DepGraph) (N : Nat) : ∀ (rest done : List Nat) (b : SiSt), SiInv g N done b →
    (done ++ rest).Nodup → (done ++ rest).length = N → (∀ x ∈ rest, x < g.positionRange) →
    SiInv g N (done ++ rest) (rest.foldl (siStep g) b) := by
  intro rest
  induction rest with
  | nil => intro done b hI _ _ _; simpa using hI
  | cons a rest ih =>
    intro done b hI hnd hlen hlt
    simp only [List.foldl_cons]
    have heq : done ++ a :: rest = (done ++ [a]) ++ rest := by simp
    rw [heq] at hnd hlen ⊢
    refine ih (done ++ [a]) (siStep g b a) ?_ hnd hlen (fun x hx => hlt x (List.mem_cons_of_mem a hx))
    apply si_step g N done b a hI
    · intro h
      have := (List.nodup_append.mp hnd).1
      rw [List.nodup_append] at this
      exact this.2.2 a h a (List.mem_singleton_self a) rfl
    · exact hlt a (List.mem_cons_self ..)
    · simp at hlen; omega

theorem si_fin (g : DepGraph) (hg : GraphWF g) :
    SiInv g (maskToList g.positions).length (maskToList g.positions) (siFin g) := by
  have h := si_fold g (maskToList g.positions).length (maskToList g.positions) [] (siInit g) ?_
    (by simpa using maskToList_nodup g.positions) (by simp)
    (fun x hx => hg.usedLt x ((mem_maskToList_iff _ _).mp hx))
  · simpa [siFin] using h
  · constructor
    · simp [siInit]
    · intro x hx; simp at hx
    · simp [siInit]
    · intro x c _
      simp only [siInit]
      rw [si_getD_rep]
      by_cases h : x < g.positionRange
      · rw [ite_eq_left h, maskHas_zero]; simp
      · rw [ite_eq_right h, maskHas_zero]; simp
    · simp [siInit]
    · intro i hi; simp at hi
    · simp [siInit]
    · intro i hi; simp at hi
    · rfl

theorem si_set_fun {α : Type} (Lst : List Nat) (f : Nat → α) (arr : Array α) (j : Nat) (d : α) :
    (Lst.foldl (fun b i => b.set! i (f i)) arr).size = arr.size ∧
    (Lst.foldl (fun b i => b.set! i (f i)) arr).getD j d = if j ∈ Lst ∧ j < arr.size then f j else arr.getD j d := by
  induction Lst generalizing arr with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons]
    obtain ⟨ih1, ih2⟩ := ih (arr.set! x (f x))
    rw [size_set!] at ih1 ih2
    refine ⟨ih1, ?_⟩
    rw [ih2, getD_set!]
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
    · rw [ite_eq_right (fun h => hs h.2), ite_eq_right (fun (h : x = j ∧ x < arr.size) => hs (h.1 ▸ h.2)),
        ite_eq_right (fun h => hs h.2)]

theorem si_maskFirst_single (x : Nat) : maskFirst (1 <<< x) = x := by
  have h := maskFirst_mem (1 <<< x) (mask_ne_zero_of_mem ((maskHas_one_shift_iff x x).mpr rfl))
  exact ((maskHas_one_shift_iff _ _).mp h).symm

theorem si_conn_empty {E : Nat → Nat → Prop} (hE : ∀ a b, ¬E a b) {x y : Nat} (h : Conn E x y) : x = y := by
  induction h with
  | refl => rfl
  | fwd _ e _ => exact absurd e (hE _ _)
  | bwd _ e _ => exact absurd e (hE _ _)


theorem si_range_size (n : Nat) : [:n].size = n := by
  simp [Std.Legacy.Range.size]

theorem init_spec {g : DepGraph} (hg : GraphWF g) (seed : UInt64) :
    Inv g (SpanningForestState.init g seed) ∧
    (∀ a b, ¬(SpanningForestState.init g seed).act a b) ∧
    (∀ s, (SpanningForestState.init g seed).isChunk s ↔ s < (maskToList g.used).length) ∧
    (SpanningForestState.init g seed).suboptimalChunks = [] ∧
    (SpanningForestState.init g seed).suboptimalIdxs = 0 ∧
    (SpanningForestState.init g seed).nonminimalChunks = [] := by
  obtain ⟨hP, hC, hT, hS, hU, hD, hA, hDep, hTx, hPR, hN, hCI⟩ := si_fields g seed
  have I := si_fin g hg
  have hL : maskToList g.positions = maskToList g.used := rfl
  have hR : g.positionRange = g.fees.size := rfl
  generalize hst : SpanningForestState.init g seed = st at *
  rw [si_range_size] at hU hD
  rw [hL] at I hU hD hN hCI
  generalize hLd : maskToList g.used = L at *
  have hLmem : ∀ x, x ∈ L ↔ inV g x := fun x => by rw [← hLd, mem_maskToList_iff]; rfl
  have hLR : ∀ i (h : i < L.length), L[i] < g.positionRange :=
    fun i h => hg.usedLt _ ((hLmem _).mp (List.getElem_mem h))
  have hact : ∀ a b, ¬st.act a b := by
    intro a b h
    unfold SpanningForestState.act at h
    rw [hA, si_getD_rep] at h
    by_cases ha : a < g.positionRange
    · rw [ite_eq_left ha, maskHas_zero] at h; contradiction
    · rw [ite_eq_right ha, maskHas_zero] at h; contradiction
  have hconn : ∀ x y, Conn st.act x y → x = y := fun x y h => si_conn_empty hact h
  have hchunk : ∀ s, st.isChunk s ↔ s < L.length := by
    intro s
    unfold SpanningForestState.isChunk
    rw [hCI, maskHas_maskFill]; simp
  have hslot : ∀ i (h : i < L.length), st.slot L[i] = i := by
    intro i h; unfold SpanningForestState.slot; rw [hT]; exact I.tVal i h
  have hinfo : ∀ i (h : i < L.length), st.info i = SetInfo.singleton g L[i] := by
    intro i h; unfold SpanningForestState.info; rw [hS]; exact I.sVal i h
  have hex : ∀ x, inV g x → ∃ i, ∃ h : i < L.length, L[i] = x := by
    intro x hx
    exact List.mem_iff_getElem.mp ((hLmem x).mpr hx)
  have hup : ∀ i (h : i < L.length), st.reachableUp.getD i 0 = g.getReducedParents L[i] := by
    intro i h
    rw [hU, (si_set_fun _ _ _ _ _).2, ite_eq_left ⟨by simp; omega, by simp; omega⟩]
    unfold siUp
    rw [I.sVal i h]
    simp only [SetInfo.singleton]
    rw [si_maskFirst_single]
    exact I.pVal _ (List.getElem_mem h)
  have hdown : ∀ i (h : i < L.length), st.reachableDown.getD i 0 = (siFin g).2.1.getD L[i] 0 := by
    intro i h
    rw [hD, (si_set_fun _ _ _ _ _).2, ite_eq_left ⟨by simp; omega, by simp; omega⟩]
    unfold siDown
    rw [I.sVal i h]
    simp only [SetInfo.singleton]
    rw [si_maskFirst_single]
  have hchild : ∀ x, inV g x → ∀ c, maskHas ((siFin g).2.1.getD x 0) c = true ↔ redpar g x c := by
    intro x hx c
    rw [I.cVal x c (hg.usedLt x hx), hLmem]
    rfl
  refine ⟨?_, hact, hchunk, ?_, ?_, ?_⟩
  · constructor
    · rw [hTx]; rfl
    · rw [hPR]; rfl
    · rw [hN, hLd]
    · intro x hx; rw [hP]; exact I.pVal x ((hLmem x).mpr hx)
    · intro x hx; rw [hC]; exact hchild x hx
    · rw [hT, I.tSz]; rfl
    · rw [hA]; simp [hR]
    · rw [hDep]; simp [hR]
    · intro x hx
      rw [hDep, si_getD_rep, ite_eq_left (by rw [hR]; exact hx)]
      simp [hR]
    · rw [hS, I.sSz, hN]
    · rw [hU, (si_set_fun _ _ _ 0 0).1, hN]; simp
    · rw [hD, (si_set_fun _ _ _ 0 0).1, hN]; simp
    · intro p c h; exact absurd h (hact p c)
    · intro p c h; exact absurd h (hact p c)
    · intro x hx
      obtain ⟨i, hi, rfl⟩ := hex x hx
      rw [hslot i hi, hN, hchunk, hinfo i hi]
      refine ⟨hi, hi, ?_, ?_⟩
      · intro y
        simp only [SetInfo.singleton]
        rw [maskHas_one_shift_iff]
        constructor
        · intro h; subst h; exact ⟨hx, Conn.refl _⟩
        · intro h; exact hconn _ _ h.2
      · simp only [SetInfo.singleton]; rw [maskFee_single]
    · intro x y _ _ h; rw [hconn x y h]
    · intro s hs
      rw [hchunk] at hs
      refine ⟨by rw [hN]; exact hs, L[s], (hLmem _).mp (List.getElem_mem hs), hslot s hs⟩
    · intro p c h; exact absurd h (hact p c)
    · intro p c _ _ h; exact absurd h (hact p c)
    · intro s hs y
      rw [hchunk] at hs
      rw [hup s hs, hinfo s hs]
      simp only [SetInfo.singleton]
      constructor
      · intro h
        have hr : redpar g y L[s] := ⟨(hLmem _).mp (List.getElem_mem hs), h⟩
        refine ⟨⟨L[s], (maskHas_one_shift_iff _ _).mpr rfl, hr⟩, ?_⟩
        rw [maskHas_one_shift]
        simpa [eq_comm] using redpar_ne hg hr
      · rintro ⟨⟨z, hz, hr⟩, _⟩
        rw [maskHas_one_shift_iff] at hz
        subst hz
        exact hr.2
    · intro s hs y
      rw [hchunk] at hs
      have hxV : inV g L[s] := (hLmem _).mp (List.getElem_mem hs)
      rw [hdown s hs, hinfo s hs, hchild _ hxV]
      simp only [SetInfo.singleton]
      constructor
      · intro hr
        refine ⟨⟨L[s], (maskHas_one_shift_iff _ _).mpr rfl, hr⟩, ?_⟩
        rw [maskHas_one_shift]
        simpa using redpar_ne hg hr
      · rintro ⟨⟨z, hz, hr⟩, _⟩
        rw [maskHas_one_shift_iff] at hz
        subst hz
        exact hr
  · rw [← hst]; rfl
  · rw [← hst]; rfl
  · rw [← hst]; rfl

theorem shf_fold {α β : Type} (F : Array α × β → α → Array α × β)
    (hF : ∀ b a, (F b a).1.toList.Perm (b.1.toList ++ [a])) (xs : List α) (init : Array α × β) :
    (xs.foldl F init).1.toList.Perm (init.1.toList ++ xs) := by
  induction xs generalizing init with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons]
    refine (ih _).trans ?_
    have h := (hF init x).append_right xs
    simpa using h

theorem shf_swap {α : Type} [Inhabited α] (arr : Array α) (i j : Nat) (hi : i < arr.size) (hj : j < arr.size) :
    ((arr.set! i arr[j]!).set! j arr[i]!).toList.Perm arr.toList := by
  rw [Array.toList_set!, Array.toList_set!, getElem!_pos arr j hj, getElem!_pos arr i hi]
  have := List.set_set_perm (as := arr.toList) (i := i) (j := j) (by simpa using hi) (by simpa using hj)
  simpa using this

theorem shuffleList_perm {α : Type} [Inhabited α] (xs : List α) (r : RngState) :
    (shuffleList xs r).1.Perm xs := by
  simp only [shuffleList, ite_pure_yield, List.forIn_pure_yield_eq_foldl, Id.run, bind_pure_comp, map_pure]
  refine (shf_fold _ (fun b a => ?_) xs (#[], r)).trans (by simp)
  by_cases h : (randRange b.snd (b.fst.push a).size).fst < (b.fst.push a).size - 1
  · rw [ite_eq_left h]
    refine (shf_swap _ _ _ (by simp) (by simp at h ⊢; omega)).trans ?_
    simp
  · rw [ite_eq_right h]
    simp

theorem rr_loop_le (r : RngState) (m b : Nat) : ∀ fuel, (randRangeLoop r m b fuel).1 ≤ m := by
  intro fuel
  induction fuel generalizing r with
  | zero => simp [randRangeLoop]
  | succ k ih =>
    simp only [randRangeLoop]
    by_cases h : (randBits r b).1.toNat ≤ m
    · rw [ite_eq_left h]; exact h
    · rw [ite_eq_right h]; exact ih _

theorem randRange_lt (r : RngState) (n : Nat) (hn : 0 < n) : (randRange r n).1 < n := by
  unfold randRange
  by_cases h : n ≤ 1
  · rw [ite_eq_left h]; exact hn
  · rw [ite_eq_right h]
    show (randRangeLoop r (n - 1) (natBitWidth (n - 1)) 1024).1 < n
    have := rr_loop_le r (n - 1) (natBitWidth (n - 1)) 1024
    omega

end ClusterLinearize
