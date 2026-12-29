import ClusterLinearize.SflInv

open Common

namespace ClusterLinearize

theorem foldl_fst_eq {α β γ : Type} (L : List γ) (F : α × β → γ → α × β) (f : α → γ → α)
    (hF : ∀ p x, (F p x).1 = f p.1 x) (init : α × β) : (L.foldl F init).1 = L.foldl f init.1 := by
  induction L generalizing init with
  | nil => rfl
  | cons x xs ih => simp only [List.foldl_cons]; rw [ih, hF]

theorem foldl_snd_eq {α β γ : Type} (L : List γ) (F : α × β → γ → α × β) (f : β → γ → β)
    (hF : ∀ p x, (F p x).2 = f p.2 x) (init : α × β) : (L.foldl F init).2 = L.foldl f init.2 := by
  induction L generalizing init with
  | nil => rfl
  | cons x xs ih => simp only [List.foldl_cons]; rw [ih, hF]

def depKeys (st : SpanningForestState) (L : List Nat) : List Nat :=
  L.flatMap (fun a => (maskToList (st.activeChildren.getD a 0)).map (fun d => st.depSlot a d))

def depUpd (st : SpanningForestState) (t : Nat) (addI : SetInfo) (s : Array SetInfo) (a : Nat) :
    Array SetInfo :=
  (maskToList (st.activeChildren.getD a 0)).foldl (fun b d =>
    if maskHas (b.getD ((st.depTopIdx.getD a #[]).getD d 0) SetInfo.empty).transactions t = true then
      b.set! ((st.depTopIdx.getD a #[]).getD d 0)
        ((b.getD ((st.depTopIdx.getD a #[]).getD d 0) SetInfo.empty).add addI)
    else b) s

def addUpd (t : Nat) (addI : SetInfo) : Array SetInfo → Nat → Array SetInfo :=
  updAt SetInfo.empty (fun i => maskHas i.transactions t) (fun i => i.add addI)

theorem depUpd_fold (st : SpanningForestState) (t : Nat) (addI : SetInfo) (L : List Nat) (s : Array SetInfo) :
    L.foldl (depUpd st t addI) s = (depKeys st L).foldl (addUpd t addI) s := by
  induction L generalizing s with
  | nil => rfl
  | cons a as ih =>
    simp only [List.foldl_cons, depKeys, List.flatMap_cons, List.foldl_append]
    rw [ih]
    unfold depKeys
    congr 1
    unfold depUpd addUpd
    rw [List.foldl_map]
    rfl

theorem activate_setInfo (st : SpanningForestState) (p c : Nat) : (st.activate p c).1.setInfo =
    ((depKeys st (maskToList (st.info (st.slot c)).transactions)).foldl
      (addUpd c (st.info (st.slot p)))
      ((depKeys st (maskToList (st.info (st.slot p)).transactions)).foldl
        (addUpd p (st.info (st.slot c))) st.setInfo)).set!
      (st.slot c) ((st.info (st.slot c)).add (st.info (st.slot p))) := by
  rw [← depUpd_fold, ← depUpd_fold]
  simp only [SpanningForestState.activate, ite_pure_yield, List.forIn_pure_yield_eq_foldl, Id.run,
    bind_pure_comp, map_pure]
  rw [foldl_snd_eq _ _ (depUpd st p (st.setInfo.getD (st.txChunkIdx.getD c 0) SetInfo.empty)) (fun _ _ => rfl)]
  rfl

theorem activate_txChunkIdx (st : SpanningForestState) (p c : Nat) : (st.activate p c).1.txChunkIdx =
    (maskToList (st.info (st.slot p)).transactions).foldl (fun t a => t.set! a (st.slot c)) st.txChunkIdx := by
  simp only [SpanningForestState.activate, ite_pure_yield, List.forIn_pure_yield_eq_foldl, Id.run,
    bind_pure_comp, map_pure]
  rw [foldl_fst_eq _ _ (fun t a => t.set! a (st.txChunkIdx.getD c 0)) (fun _ _ => rfl)]
  rfl

theorem activate_eqs (st : SpanningForestState) (p c : Nat) :
    let st' := (st.activate p c).1
    st'.activeChildren = st.activeChildren.set! p (maskSet (st.activeChildren.getD p 0) c) ∧
    st'.depTopIdx = st.depTopIdx.set! p ((st.depTopIdx.getD p #[]).set! c (st.slot p)) ∧
    st'.chunkIdxs = maskReset st.chunkIdxs (st.slot p) ∧
    st'.reachableUp = st.reachableUp.set! (st.slot c)
      (maskSub (st.reachableUp.getD (st.slot c) 0 ||| st.reachableUp.getD (st.slot p) 0)
        ((st.info (st.slot c)).add (st.info (st.slot p))).transactions) ∧
    st'.reachableDown = st.reachableDown.set! (st.slot c)
      (maskSub (st.reachableDown.getD (st.slot c) 0 ||| st.reachableDown.getD (st.slot p) 0)
        ((st.info (st.slot c)).add (st.info (st.slot p))).transactions) ∧
    st'.txParents = st.txParents ∧ st'.txChildren = st.txChildren ∧ st'.txIdxs = st.txIdxs ∧
    st'.posRange = st.posRange ∧ st'.numTx = st.numTx ∧ st'.rngState = st.rngState ∧
    st'.suboptimalChunks = st.suboptimalChunks ∧ st'.suboptimalIdxs = st.suboptimalIdxs ∧
    st'.nonminimalChunks = st.nonminimalChunks ∧ st'.optSteps = st.optSteps ∧ st'.minSteps = st.minSteps ∧
    (st.activate p c).2 = st.slot c := by
  simp only [SpanningForestState.activate, ite_pure_yield, List.forIn_pure_yield_eq_foldl, Id.run,
    bind_pure_comp, map_pure]
  and_intros <;> first | rfl | trivial

end ClusterLinearize

namespace ClusterLinearize

theorem nodup_map_of_inj {α β : Type} (f : α → β) (l : List α) (hl : l.Nodup)
    (hinj : ∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y) : (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons a as ih =>
    rw [List.nodup_cons] at hl
    simp only [List.map_cons, List.nodup_cons, List.mem_map]
    refine ⟨?_, ih hl.2 (fun x hx y hy h => hinj x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy) h)⟩
    rintro ⟨y, hy, hfy⟩
    have := hinj y (List.mem_cons_of_mem a hy) a (List.mem_cons_self ..) hfy
    subst this
    exact hl.1 hy

theorem mem_depKeys (st : SpanningForestState) (L : List Nat) (k : Nat) :
    k ∈ depKeys st L ↔ ∃ a ∈ L, ∃ d, st.act a d ∧ st.depSlot a d = k := by
  unfold depKeys
  simp only [List.mem_flatMap, List.mem_map, mem_maskToList_iff]
  rfl

theorem depKeys_nodup {g : DepGraph} {st : SpanningForestState} (hI : Inv g st) (L : List Nat)
    (hL : L.Nodup) : (depKeys st L).Nodup := by
  induction L with
  | nil => simp [depKeys]
  | cons a as ih =>
    rw [List.nodup_cons] at hL
    have hrest := ih hL.2
    unfold depKeys at hrest ⊢
    rw [List.flatMap_cons, List.nodup_append]
    refine ⟨?_, hrest, ?_⟩
    · apply nodup_map_of_inj _ _ (maskToList_nodup _)
      intro x hx y hy hxy
      rw [mem_maskToList_iff] at hx hy
      exact (hI.depInj a x a y hx hy hxy).2
    · intro k hk k' hk' hkk
      subst hkk
      simp only [List.mem_map, mem_maskToList_iff] at hk
      obtain ⟨d, hd, rfl⟩ := hk
      have := (mem_depKeys st as (st.depSlot a d)).mp hk'
      obtain ⟨a', ha', d', hd', heq⟩ := this
      have := (hI.depInj a' d' a d hd' hd heq).1
      subst this
      exact hL.1 ha'

end ClusterLinearize

namespace ClusterLinearize

theorem SetInfo.add_transactions (a b : SetInfo) : (a.add b).transactions = a.transactions ||| b.transactions := rfl
theorem SetInfo.add_feerate (a b : SetInfo) : (a.add b).feerate = FeeFrac.add a.feerate b.feerate := rfl
theorem SetInfo.sub_transactions (a b : SetInfo) : (a.sub b).transactions = maskSub a.transactions b.transactions := rfl
theorem SetInfo.sub_feerate (a b : SetInfo) : (a.sub b).feerate = FeeFrac.sub a.feerate b.feerate := rfl

theorem edgePlus_minus_comm (E : Nat → Nat → Prop) (p c a b : Nat) (hne : ¬(p = a ∧ c = b)) :
    edgeMinus (edgePlus E p c) a b = edgePlus (edgeMinus E a b) p c := by
  funext x y
  apply propext
  unfold edgeMinus edgePlus
  constructor
  · rintro ⟨h1 | ⟨rfl, rfl⟩, h2⟩
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr ⟨rfl, rfl⟩
  · rintro (⟨h1, h2⟩ | ⟨rfl, rfl⟩)
    · exact ⟨Or.inl h1, h2⟩
    · exact ⟨Or.inr ⟨rfl, rfl⟩, hne⟩

theorem edgeMinus_plus_self (E : Nat → Nat → Prop) (p c : Nat) (hnot : ¬E p c) :
    edgeMinus (edgePlus E p c) p c = E := by
  funext x y
  apply propext
  unfold edgeMinus edgePlus
  constructor
  · rintro ⟨h1 | ⟨rfl, rfl⟩, h2⟩
    · exact h1
    · exact absurd ⟨rfl, rfl⟩ h2
  · intro h
    refine ⟨Or.inl h, ?_⟩
    rintro ⟨rfl, rfl⟩
    exact hnot h

theorem conn_not_of_edge_not_conn {E : Nat → Nat → Prop} {p c : Nat} (hnc : ¬Conn E p c) : ¬E p c :=
  fun h => hnc (Conn.edge h)

open Classical in
theorem activate_spec {g : DepGraph} {st : SpanningForestState} (hg : GraphWF g) (hI : Inv g st)
    {p c : Nat} (hpc : redpar g p c) (hnc : ¬Conn st.act p c) :
    Inv g (st.activate p c).1 ∧ (st.activate p c).1.act = edgePlus st.act p c ∧
    (∀ x, inV g x → (st.activate p c).1.slot x = if Conn st.act p x then st.slot c else st.slot x) ∧
    (st.activate p c).2 = st.slot c ∧
    (∀ s, (st.activate p c).1.isChunk s ↔ st.isChunk s ∧ s ≠ st.slot p) := by
  obtain ⟨E1, E2, E3, E4, E5, E6, E7, E8, E9, E10, -, -, -, -, -, -, E17⟩ := activate_eqs st p c
  have ESI := activate_setInfo st p c
  have ETC := activate_txChunkIdx st p c
  generalize hst' : (st.activate p c).1 = st' at *
  have hpV : inV g p := redpar_parent_inV hg hpc
  have hcV : inV g c := hpc.1
  have hpLt := hg.usedLt p hpV
  have hcLt := hg.usedLt c hcV
  obtain ⟨hspLt, hspC, hspMem, hspFee⟩ := hI.chunk p hpV
  obtain ⟨hscLt, hscC, hscMem, hscFee⟩ := hI.chunk c hcV
  have hne : st.slot p ≠ st.slot c := hI.slot_ne hpV hcV hnc
  have hnotE : ¬st.act p c := conn_not_of_edge_not_conn hnc
  have hact : st'.act = edgePlus st.act p c := by
    funext a b
    apply propext
    unfold SpanningForestState.act edgePlus
    rw [E1, getD_set!]
    by_cases hpa : p = a
    · subst hpa
      rw [ite_eq_left ⟨rfl, by rw [hI.szAct]; exact hpLt⟩, maskHas_maskSet_iff]
      constructor
      · rintro (h | h)
        · exact Or.inl h
        · exact Or.inr ⟨rfl, h.symm⟩
      · rintro (h | ⟨_, h⟩)
        · exact Or.inl h
        · exact Or.inr h.symm
    · rw [ite_eq_right (fun h => hpa h.1)]
      constructor
      · exact Or.inl
      · rintro (h | ⟨h, _⟩)
        · exact h
        · exact absurd h.symm hpa
  have hslot : ∀ x, inV g x → st'.slot x = if Conn st.act p x then st.slot c else st.slot x := by
    intro x hx
    unfold SpanningForestState.slot
    rw [ETC, foldl_set_const_getD]
    have hxLt : x < st.txChunkIdx.size := by rw [hI.szChunk]; exact hg.usedLt x hx
    by_cases hpx : Conn st.act p x
    · rw [ite_eq_left ⟨(mem_maskToList_iff _ _).mpr ((hspMem x).mpr ⟨hx, hpx⟩), hxLt⟩, ite_eq_left hpx]
      rfl
    · rw [ite_eq_right (fun h => hpx ((hspMem x).mp ((mem_maskToList_iff _ _).mp h.1)).2), ite_eq_right hpx]
  have hchunkIff : ∀ s, st'.isChunk s ↔ st.isChunk s ∧ s ≠ st.slot p := by
    intro s
    unfold SpanningForestState.isChunk
    rw [E3, maskHas_maskReset_iff]
    exact ⟨fun h => ⟨h.1, fun h' => h.2 h'.symm⟩, fun h => ⟨h.1, fun h' => h.2 h'.symm⟩⟩
  refine ⟨?_, hact, hslot, by rw [← E17], hchunkIff⟩
  have hF := hI.forest
  have hconnV : ∀ x y, inV g x → Conn st.act x y → inV g y := fun x y hx h => hI.conn_inV hg hx h
  have hsz : st.setInfo.size = st.numTx := hI.szInfo
  have hK1nd := depKeys_nodup hI _ (maskToList_nodup (st.info (st.slot p)).transactions)
  have hK2nd := depKeys_nodup hI _ (maskToList_nodup (st.info (st.slot c)).transactions)
  have hK1 : ∀ k, k ∈ depKeys st (maskToList (st.info (st.slot p)).transactions) ↔
      ∃ a d, Conn st.act p a ∧ st.act a d ∧ st.depSlot a d = k := by
    intro k
    rw [mem_depKeys]
    constructor
    · rintro ⟨a, ha, d, hd, rfl⟩
      rw [mem_maskToList_iff, hspMem] at ha
      exact ⟨a, d, ha.2, hd, rfl⟩
    · rintro ⟨a, d, ha, hd, rfl⟩
      exact ⟨a, (mem_maskToList_iff _ _).mpr ((hspMem a).mpr ⟨hconnV p a hpV ha, ha⟩), d, hd, rfl⟩
  have hK2 : ∀ k, k ∈ depKeys st (maskToList (st.info (st.slot c)).transactions) ↔
      ∃ a d, Conn st.act c a ∧ st.act a d ∧ st.depSlot a d = k := by
    intro k
    rw [mem_depKeys]
    constructor
    · rintro ⟨a, ha, d, hd, rfl⟩
      rw [mem_maskToList_iff, hscMem] at ha
      exact ⟨a, d, ha.2, hd, rfl⟩
    · rintro ⟨a, d, ha, hd, rfl⟩
      exact ⟨a, (mem_maskToList_iff _ _).mpr ((hscMem a).mpr ⟨hconnV c a hcV ha, ha⟩), d, hd, rfl⟩
  have hK12 : ∀ k, k ∈ depKeys st (maskToList (st.info (st.slot p)).transactions) →
      k ∉ depKeys st (maskToList (st.info (st.slot c)).transactions) := by
    intro k h1 h2
    obtain ⟨a, d, ha, hd, rfl⟩ := (hK1 k).mp h1
    obtain ⟨a', d', ha', hd', heq⟩ := (hK2 _).mp h2
    have := (hI.depInj a' d' a d hd' hd heq).1
    subst this
    exact hnc (ha.trans ha'.symm)
  have hinfo : ∀ k, k < st.numTx → st'.info k =
      if k = st.slot c then (st.info (st.slot c)).add (st.info (st.slot p))
      else if k ∈ depKeys st (maskToList (st.info (st.slot p)).transactions) ∧
          maskHas (st.info k).transactions p = true then (st.info k).add (st.info (st.slot c))
      else if k ∈ depKeys st (maskToList (st.info (st.slot c)).transactions) ∧
          maskHas (st.info k).transactions c = true then (st.info k).add (st.info (st.slot p))
      else st.info k := by
    intro k hk
    change st'.setInfo.getD k SetInfo.empty = _
    rw [show st.info k = st.setInfo.getD k SetInfo.empty from rfl, ESI, getD_set!]
    unfold addUpd
    rw [foldl_updAt_size, foldl_updAt_size, foldl_updAt_getD _ _ _ _ hK2nd, foldl_updAt_size,
      foldl_updAt_getD _ _ _ _ hK1nd]
    have hkS : k < st.setInfo.size := by rw [hsz]; exact hk
    have hscS : st.slot c < st.setInfo.size := by rw [hsz]; exact hscLt
    have hK12' := hK12 k
    generalize depKeys st (maskToList (st.info (st.slot p)).transactions) = K1 at *
    generalize depKeys st (maskToList (st.info (st.slot c)).transactions) = K2 at *
    generalize hT : st.info (st.slot p) = T at *
    generalize hB : st.info (st.slot c) = B at *
    generalize hIk : st.setInfo.getD k SetInfo.empty = Ik at *
    by_cases hkc : k = st.slot c
    · subst hkc
      rw [ite_eq_left (show st.slot c = st.slot c ∧ st.slot c < st.setInfo.size from ⟨rfl, hscS⟩),
        ite_eq_left (show st.slot c = st.slot c from rfl)]
    · rw [ite_eq_right (show ¬(st.slot c = k ∧ st.slot c < st.setInfo.size) from fun h => hkc h.1.symm),
        ite_eq_right hkc]
      by_cases hk1 : k ∈ K1
      · have hk2 := hK12' hk1
        by_cases hcd : maskHas Ik.transactions p = true
        · rw [ite_eq_left (show k ∈ K1 ∧ k < st.setInfo.size ∧ maskHas Ik.transactions p = true from ⟨hk1, hkS, hcd⟩),
            ite_eq_left (show k ∈ K1 ∧ maskHas Ik.transactions p = true from ⟨hk1, hcd⟩)]
          rw [ite_eq_right (show ¬(k ∈ K2 ∧ k < st.setInfo.size ∧ maskHas (Ik.add B).transactions c = true) from fun h => hk2 h.1)]
        · rw [ite_eq_right (show ¬(k ∈ K1 ∧ k < st.setInfo.size ∧ maskHas Ik.transactions p = true) from fun h => hcd h.2.2),
            ite_eq_right (show ¬(k ∈ K1 ∧ maskHas Ik.transactions p = true) from fun h => hcd h.2),
            ite_eq_right (show ¬(k ∈ K2 ∧ k < st.setInfo.size ∧ maskHas Ik.transactions c = true) from fun h => hk2 h.1),
            ite_eq_right (show ¬(k ∈ K2 ∧ maskHas Ik.transactions c = true) from fun h => hk2 h.1)]
      · rw [ite_eq_right (show ¬(k ∈ K1 ∧ k < st.setInfo.size ∧ maskHas Ik.transactions p = true) from fun h => hk1 h.1),
          ite_eq_right (show ¬(k ∈ K1 ∧ maskHas Ik.transactions p = true) from fun h => hk1 h.1)]
        by_cases hk2 : k ∈ K2 ∧ maskHas Ik.transactions c = true
        · rw [ite_eq_left (show k ∈ K2 ∧ k < st.setInfo.size ∧ maskHas Ik.transactions c = true from ⟨hk2.1, hkS, hk2.2⟩),
            ite_eq_left hk2]
        · rw [ite_eq_right (show ¬(k ∈ K2 ∧ k < st.setInfo.size ∧ maskHas Ik.transactions c = true) from fun h => hk2 ⟨h.1, h.2.2⟩),
            ite_eq_right hk2]
  have hK1ns : ∀ k, k ∈ depKeys st (maskToList (st.info (st.slot p)).transactions) → ¬st.isChunk k := by
    intro k hk
    obtain ⟨a, d, _, hd, rfl⟩ := (hK1 k).mp hk
    exact (hI.dep a d hd).2.1
  have hK2ns : ∀ k, k ∈ depKeys st (maskToList (st.info (st.slot c)).transactions) → ¬st.isChunk k := by
    intro k hk
    obtain ⟨a, d, _, hd, rfl⟩ := (hK2 k).mp hk
    exact (hI.dep a d hd).2.1
  have hinfoChunk : ∀ s, st.isChunk s → s ≠ st.slot c → st'.info s = st.info s := by
    intro s hs hsc
    rw [hinfo s (hI.chunkSlot s hs).1, ite_eq_right hsc,
      ite_eq_right (fun h => hK1ns s h.1 hs), ite_eq_right (fun h => hK2ns s h.1 hs)]
  have hslotM : ∀ x, inV g x → (Conn st.act p x ∨ Conn st.act c x) → st'.slot x = st.slot c := by
    intro x hx hm
    rw [hslot x hx]
    by_cases hpx : Conn st.act p x
    · rw [ite_eq_left hpx]
    · rw [ite_eq_right hpx]
      rcases hm with h | h
      · exact absurd h hpx
      · exact (hI.slotConn c x hcV hx h).symm
  have hslotO : ∀ x, inV g x → ¬Conn st.act p x → st'.slot x = st.slot x := by
    intro x hx hpx
    rw [hslot x hx, ite_eq_right hpx]
  have hconn' : ∀ x y, Conn st'.act x y ↔
      Conn st.act x y ∨ (Conn st.act x p ∧ Conn st.act c y) ∨ (Conn st.act x c ∧ Conn st.act p y) := by
    intro x y
    rw [hact]
    exact conn_edgePlus_iff _ _ _ _ _
  have hdepSlot : ∀ a b, st'.depSlot a b = if a = p ∧ b = c then st.slot p else st.depSlot a b := by
    intro a b
    unfold SpanningForestState.depSlot
    rw [E2, getD_set!]
    by_cases hpa : p = a
    · subst hpa
      rw [ite_eq_left ⟨rfl, by rw [hI.szDep]; exact hpLt⟩, getD_set!]
      by_cases hcb : c = b
      · subst hcb
        rw [ite_eq_left ⟨rfl, by rw [hI.szDepRow p hpLt]; exact hcLt⟩, ite_eq_left ⟨rfl, rfl⟩]
      · rw [ite_eq_right (fun h => hcb h.1), ite_eq_right (fun h => hcb h.2.symm)]
    · rw [ite_eq_right (fun h => hpa h.1), ite_eq_right (fun h => hpa h.1.symm)]
  have hdisjPC : ∀ y, Conn st.act p y → Conn st.act c y → False := fun y h1 h2 => hnc (h1.trans h2.symm)
  refine {
    txIdxs := by rw [E8]; exact hI.txIdxs
    posRange := by rw [E9]; exact hI.posRange
    numTx := by rw [E10]; exact hI.numTx
    parents := by intro x hx; rw [E6]; exact hI.parents x hx
    children := by intro x hx; rw [E7]; exact hI.children x hx
    szChunk := by rw [ETC, foldl_set_const_size]; exact hI.szChunk
    szAct := by rw [E1, size_set!]; exact hI.szAct
    szDep := by rw [E2, size_set!]; exact hI.szDep
    szDepRow := by
      intro x hx
      rw [E2, getD_set!]
      by_cases hpx : p = x ∧ p < st.depTopIdx.size
      · rw [ite_eq_left hpx, size_set!]; exact hI.szDepRow p hpLt
      · rw [ite_eq_right hpx]; exact hI.szDepRow x hx
    szInfo := by
      rw [ESI, size_set!]
      unfold addUpd
      rw [foldl_updAt_size, foldl_updAt_size, E10]; exact hsz
    szUp := by rw [E4, size_set!, E10]; exact hI.szUp
    szDown := by rw [E5, size_set!, E10]; exact hI.szDown
    actEdge := by
      intro a b h
      rw [hact] at h
      rcases h with h | ⟨rfl, rfl⟩
      · exact hI.actEdge a b h
      · exact hpc
    forest := by rw [hact]; exact forest_edgePlus hF hnc
    chunk := ?_
    slotConn := ?_
    chunkSlot := ?_
    dep := ?_
    depInj := ?_
    up := ?_
    down := ?_ }
  · intro x hx
    rw [E10]
    by_cases hm : Conn st.act p x ∨ Conn st.act c x
    · rw [hslotM x hx hm]
      refine ⟨hscLt, (hchunkIff _).mpr ⟨hscC, hne.symm⟩, ?_, ?_⟩
      · intro y
        rw [hinfo _ hscLt, ite_eq_left rfl, SetInfo.add_transactions, maskHas_or_iff, hscMem, hspMem, hconn']
        constructor
        · rintro (⟨hy, hcy⟩ | ⟨hy, hpy⟩)
          · refine ⟨hy, ?_⟩
            rcases hm with hpx | hcx
            · exact Or.inr (Or.inl ⟨hpx.symm, hcy⟩)
            · exact Or.inl (hcx.symm.trans hcy)
          · refine ⟨hy, ?_⟩
            rcases hm with hpx | hcx
            · exact Or.inl (hpx.symm.trans hpy)
            · exact Or.inr (Or.inr ⟨hcx.symm, hpy⟩)
        · rintro ⟨hy, h | ⟨_, h⟩ | ⟨_, h⟩⟩
          · rcases hm with hpx | hcx
            · exact Or.inr ⟨hy, hpx.trans h⟩
            · exact Or.inl ⟨hy, hcx.trans h⟩
          · exact Or.inl ⟨hy, h⟩
          · exact Or.inr ⟨hy, h⟩
      · rw [hinfo _ hscLt, ite_eq_left rfl, SetInfo.add_feerate, SetInfo.add_transactions, hscFee, hspFee,
          maskFee_or]
        intro y hy1
        cases hy2 : maskHas (st.info (st.slot p)).transactions y
        · rfl
        · exact absurd ((hspMem y).mp hy2).2 (fun h => hdisjPC y h ((hscMem y).mp hy1).2)
    · have hpx : ¬Conn st.act p x := fun h => hm (Or.inl h)
      have hcx : ¬Conn st.act c x := fun h => hm (Or.inr h)
      rw [hslotO x hx hpx]
      obtain ⟨hxLt, hxC, hxMem, hxFee⟩ := hI.chunk x hx
      have hsc : st.slot x ≠ st.slot c := hI.slot_ne hx hcV (fun h => hcx h.symm)
      have hsp : st.slot x ≠ st.slot p := hI.slot_ne hx hpV (fun h => hpx h.symm)
      rw [hinfoChunk _ hxC hsc]
      refine ⟨hxLt, (hchunkIff _).mpr ⟨hxC, hsp⟩, ?_, hxFee⟩
      intro y
      rw [hxMem, hconn']
      constructor
      · rintro ⟨hy, h⟩; exact ⟨hy, Or.inl h⟩
      · rintro ⟨hy, h | ⟨h, _⟩ | ⟨h, _⟩⟩
        · exact ⟨hy, h⟩
        · exact absurd h.symm hpx
        · exact absurd h.symm hcx
  · intro x y hx hy h
    have hMx : (Conn st.act p x ∨ Conn st.act c x) → st'.slot x = st.slot c := hslotM x hx
    have hMy : (Conn st.act p y ∨ Conn st.act c y) → st'.slot y = st.slot c := hslotM y hy
    rcases (hconn' x y).mp h with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · by_cases hm : Conn st.act p x ∨ Conn st.act c x
      · rw [hMx hm, hMy (hm.elim (fun h' => Or.inl (h'.trans h)) (fun h' => Or.inr (h'.trans h)))]
      · have hpx : ¬Conn st.act p x := fun h' => hm (Or.inl h')
        have hpy : ¬Conn st.act p y := fun h' => hpx (h'.trans h.symm)
        rw [hslotO x hx hpx, hslotO y hy hpy]
        exact hI.slotConn x y hx hy h
    · rw [hMx (Or.inl h1.symm), hMy (Or.inr h2)]
    · rw [hMx (Or.inr h1.symm), hMy (Or.inl h2)]
  · intro s hs
    obtain ⟨hs1, hs2⟩ := (hchunkIff s).mp hs
    obtain ⟨hsLt, x, hx, rfl⟩ := hI.chunkSlot s hs1
    refine ⟨by rw [E10]; exact hsLt, x, hx, ?_⟩
    by_cases hpx : Conn st.act p x
    · exact absurd (hI.slotConn p x hpV hx hpx).symm hs2
    · exact hslotO x hx hpx
  · intro a b hab
    rw [hdepSlot, E10]
    have hab' := hab
    rw [hact] at hab'
    rcases hab' with hab' | ⟨hap, hbc⟩
    · have hne2 : ¬(a = p ∧ b = c) := fun h => hnotE (h.1 ▸ h.2 ▸ hab')
      rw [ite_eq_right hne2]
      obtain ⟨hdLt, hdC, hdMem, hdFee⟩ := hI.dep a b hab'
      have hdC' : ¬st'.isChunk (st.depSlot a b) := fun h => hdC ((hchunkIff _).mp h).1
      have hdsc : st.depSlot a b ≠ st.slot c := hI.depSlot_ne_slot hab' hcV
      have haV := (hI.act_inV hg hab').1
      by_cases hpa : Conn st.act p a
      · have hk1 : st.depSlot a b ∈ depKeys st (maskToList (st.info (st.slot p)).transactions) :=
          (hK1 _).mpr ⟨a, b, hpa, hab', rfl⟩
        have hk2 := hK12 _ hk1
        have htop := top_after_activate_left hF hnc hab' hpa
        rw [hinfo _ hdLt, ite_eq_right hdsc]
        by_cases hcd : maskHas (st.info (st.depSlot a b)).transactions p = true
        · rw [ite_eq_left ⟨hk1, hcd⟩]
          have hap : Conn (edgeMinus st.act a b) a p := ((hdMem p).mp hcd).2
          refine ⟨hdLt, hdC', ?_, ?_⟩
          · intro y
            rw [SetInfo.add_transactions, maskHas_or_iff, hdMem, hscMem, hact, htop]
            constructor
            · rintro (⟨hy, h⟩ | ⟨hy, h⟩)
              · exact ⟨hy, Or.inl h⟩
              · exact ⟨hy, Or.inr ⟨hap, h⟩⟩
            · rintro ⟨hy, h | ⟨_, h⟩⟩
              · exact Or.inl ⟨hy, h⟩
              · exact Or.inr ⟨hy, h⟩
          · rw [SetInfo.add_feerate, SetInfo.add_transactions, hdFee, hscFee, maskFee_or]
            intro y hy1
            cases hy2 : maskHas (st.info (st.slot c)).transactions y
            · rfl
            · have h1 := ((hdMem y).mp hy1).2
              have h2 := ((hscMem y).mp hy2).2
              exact absurd (hpa.trans ((Conn.mono (fun _ _ h => h.1) h1))) (fun h => hdisjPC y h h2)
        · rw [ite_eq_right (fun h => hcd h.2), ite_eq_right (fun h => hk2 h.1)]
          refine ⟨hdLt, hdC', ?_, hdFee⟩
          intro y
          rw [hdMem, hact, htop]
          constructor
          · rintro ⟨hy, h⟩; exact ⟨hy, Or.inl h⟩
          · rintro ⟨hy, h | ⟨h, _⟩⟩
            · exact ⟨hy, h⟩
            · exact absurd ((hdMem p).mpr ⟨hpV, h⟩) hcd
      · by_cases hca : Conn st.act c a
        · have hk2 : st.depSlot a b ∈ depKeys st (maskToList (st.info (st.slot c)).transactions) :=
            (hK2 _).mpr ⟨a, b, hca, hab', rfl⟩
          have hk1 : st.depSlot a b ∉ depKeys st (maskToList (st.info (st.slot p)).transactions) :=
            fun h => hK12 _ h hk2
          have htop := top_after_activate_right hF hnc hab' hca
          rw [hinfo _ hdLt, ite_eq_right hdsc, ite_eq_right (fun h => hk1 h.1)]
          by_cases hcd : maskHas (st.info (st.depSlot a b)).transactions c = true
          · rw [ite_eq_left ⟨hk2, hcd⟩]
            have hac : Conn (edgeMinus st.act a b) a c := ((hdMem c).mp hcd).2
            refine ⟨hdLt, hdC', ?_, ?_⟩
            · intro y
              rw [SetInfo.add_transactions, maskHas_or_iff, hdMem, hspMem, hact, htop]
              constructor
              · rintro (⟨hy, h⟩ | ⟨hy, h⟩)
                · exact ⟨hy, Or.inl h⟩
                · exact ⟨hy, Or.inr ⟨hac, h⟩⟩
              · rintro ⟨hy, h | ⟨_, h⟩⟩
                · exact Or.inl ⟨hy, h⟩
                · exact Or.inr ⟨hy, h⟩
            · rw [SetInfo.add_feerate, SetInfo.add_transactions, hdFee, hspFee, maskFee_or]
              intro y hy1
              cases hy2 : maskHas (st.info (st.slot p)).transactions y
              · rfl
              · have h1 := ((hdMem y).mp hy1).2
                have h2 := ((hspMem y).mp hy2).2
                exact absurd (hca.trans ((Conn.mono (fun _ _ h => h.1) h1))) (fun h => hdisjPC y h2 h)
          · rw [ite_eq_right (fun h => hcd h.2)]
            refine ⟨hdLt, hdC', ?_, hdFee⟩
            intro y
            rw [hdMem, hact, htop]
            constructor
            · rintro ⟨hy, h⟩; exact ⟨hy, Or.inl h⟩
            · rintro ⟨hy, h | ⟨h, _⟩⟩
              · exact ⟨hy, h⟩
              · exact absurd ((hdMem c).mpr ⟨hcV, h⟩) hcd
        · have hk1 : st.depSlot a b ∉ depKeys st (maskToList (st.info (st.slot p)).transactions) := by
            intro h
            obtain ⟨a', b', ha', hab'', heq⟩ := (hK1 _).mp h
            have := (hI.depInj a' b' a b hab'' hab' heq).1
            subst this
            exact hpa ha'
          have hk2 : st.depSlot a b ∉ depKeys st (maskToList (st.info (st.slot c)).transactions) := by
            intro h
            obtain ⟨a', b', ha', hab'', heq⟩ := (hK2 _).mp h
            have := (hI.depInj a' b' a b hab'' hab' heq).1
            subst this
            exact hca ha'
          rw [hinfo _ hdLt, ite_eq_right hdsc, ite_eq_right (fun h => hk1 h.1),
            ite_eq_right (fun h => hk2 h.1)]
          refine ⟨hdLt, hdC', ?_, hdFee⟩
          intro y
          rw [hdMem, hact, edgePlus_minus_comm _ _ _ _ _ (fun h => hne2 ⟨h.1.symm, h.2.symm⟩),
            conn_edgePlus_iff]
          have hm : ∀ z, Conn (edgeMinus st.act a b) a z → Conn st.act a z :=
            fun z h => Conn.mono (fun _ _ h => h.1) h
          constructor
          · rintro ⟨hy, h⟩; exact ⟨hy, Or.inl h⟩
          · rintro ⟨hy, h | ⟨h, _⟩ | ⟨h, _⟩⟩
            · exact ⟨hy, h⟩
            · exact absurd (hm p h).symm hpa
            · exact absurd (hm c h).symm hca
    · subst a
      subst b
      rw [ite_eq_left ⟨rfl, rfl⟩]
      have hsp' : st.slot p ∉ depKeys st (maskToList (st.info (st.slot p)).transactions) :=
        fun h => hK1ns _ h hspC
      have hsp'' : st.slot p ∉ depKeys st (maskToList (st.info (st.slot c)).transactions) :=
        fun h => hK2ns _ h hspC
      rw [hinfo _ hspLt, ite_eq_right hne, ite_eq_right (fun h => hsp' h.1), ite_eq_right (fun h => hsp'' h.1)]
      refine ⟨hspLt, fun h => ((hchunkIff _).mp h).2 rfl, ?_, hspFee⟩
      intro y
      rw [hspMem, hact, edgeMinus_plus_self _ _ _ hnotE]
  · intro a b a' b' h1 h2 heq
    rw [hdepSlot, hdepSlot] at heq
    rw [hact] at h1 h2
    by_cases hn1 : a = p ∧ b = c
    · by_cases hn2 : a' = p ∧ b' = c
      · exact ⟨hn1.1.trans hn2.1.symm, hn1.2.trans hn2.2.symm⟩
      · rw [ite_eq_left hn1, ite_eq_right hn2] at heq
        rcases h2 with h2 | h2
        · exact absurd heq.symm (hI.depSlot_ne_slot h2 hpV)
        · exact absurd h2 hn2
    · rw [ite_eq_right hn1] at heq
      rcases h1 with h1 | h1
      · by_cases hn2 : a' = p ∧ b' = c
        · rw [ite_eq_left hn2] at heq
          exact absurd heq (hI.depSlot_ne_slot h1 hpV)
        · rw [ite_eq_right hn2] at heq
          rcases h2 with h2 | h2
          · exact hI.depInj a b a' b' h1 h2 heq
          · exact absurd h2 hn2
      · exact absurd h1 hn1
  · intro s hs y
    obtain ⟨hs1, hs2⟩ := (hchunkIff s).mp hs
    by_cases hsc : s = st.slot c
    · subst hsc
      rw [E4, getD_set!_self _ _ _ _ (by rw [hI.szUp]; exact hscLt), hinfo _ hscLt, ite_eq_left rfl,
        maskHas_maskSub_iff, maskHas_or_iff, hI.up _ hscC, hI.up _ hspC, SetInfo.add_transactions]
      simp only [maskHas_or]
      constructor
      · rintro ⟨h, h2⟩
        refine ⟨?_, h2⟩
        rcases h with ⟨⟨x, hx, hr⟩, _⟩ | ⟨⟨x, hx, hr⟩, _⟩
        · exact ⟨x, by rw [hx]; rfl, hr⟩
        · exact ⟨x, by rw [hx]; simp, hr⟩
      · rintro ⟨⟨x, hx, hr⟩, h2⟩
        refine ⟨?_, h2⟩
        have hb1 : maskHas (st.info (st.slot c)).transactions y = false := by
          cases h : maskHas (st.info (st.slot c)).transactions y <;> simp_all
        have hb2 : maskHas (st.info (st.slot p)).transactions y = false := by
          cases h : maskHas (st.info (st.slot p)).transactions y <;> simp_all
        cases hx1 : maskHas (st.info (st.slot c)).transactions x
        · rw [hx1] at hx
          exact Or.inr ⟨⟨x, by simpa using hx, hr⟩, hb2⟩
        · exact Or.inl ⟨⟨x, hx1, hr⟩, hb1⟩
    · rw [E4, getD_set!_ne _ _ _ _ _ (fun h => hsc h.symm), hinfoChunk s hs1 hsc]
      exact hI.up s hs1 y
  · intro s hs y
    obtain ⟨hs1, hs2⟩ := (hchunkIff s).mp hs
    by_cases hsc : s = st.slot c
    · subst hsc
      rw [E5, getD_set!_self _ _ _ _ (by rw [hI.szDown]; exact hscLt), hinfo _ hscLt, ite_eq_left rfl,
        maskHas_maskSub_iff, maskHas_or_iff, hI.down _ hscC, hI.down _ hspC, SetInfo.add_transactions]
      simp only [maskHas_or]
      constructor
      · rintro ⟨h, h2⟩
        refine ⟨?_, h2⟩
        rcases h with ⟨⟨x, hx, hr⟩, _⟩ | ⟨⟨x, hx, hr⟩, _⟩
        · exact ⟨x, by rw [hx]; rfl, hr⟩
        · exact ⟨x, by rw [hx]; simp, hr⟩
      · rintro ⟨⟨x, hx, hr⟩, h2⟩
        refine ⟨?_, h2⟩
        have hb1 : maskHas (st.info (st.slot c)).transactions y = false := by
          cases h : maskHas (st.info (st.slot c)).transactions y <;> simp_all
        have hb2 : maskHas (st.info (st.slot p)).transactions y = false := by
          cases h : maskHas (st.info (st.slot p)).transactions y <;> simp_all
        cases hx1 : maskHas (st.info (st.slot c)).transactions x
        · rw [hx1] at hx
          exact Or.inr ⟨⟨x, by simpa using hx, hr⟩, hb2⟩
        · exact Or.inl ⟨⟨x, hx1, hr⟩, hb1⟩
    · rw [E5, getD_set!_ne _ _ _ _ _ (fun h => hsc h.symm), hinfoChunk s hs1 hsc]
      exact hI.down s hs1 y

end ClusterLinearize
