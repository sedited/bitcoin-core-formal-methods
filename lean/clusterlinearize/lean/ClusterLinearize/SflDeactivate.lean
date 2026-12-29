import ClusterLinearize.SflActivate

open Common

namespace ClusterLinearize

def dzSt (st : SpanningForestState) (p c : Nat) : SpanningForestState :=
  { st with activeChildren := st.activeChildren.set! p (maskReset (st.activeChildren.getD p 0) c) }

def dzUpd (st : SpanningForestState) (t : Nat) (subI : SetInfo) (s : Array SetInfo) (a : Nat) :
    Array SetInfo :=
  (maskToList (st.activeChildren.getD a 0)).foldl (fun b d =>
    if maskHas (b.getD ((st.depTopIdx.getD a #[]).getD d 0) SetInfo.empty).transactions t = true then
      b.set! ((st.depTopIdx.getD a #[]).getD d 0)
        ((b.getD ((st.depTopIdx.getD a #[]).getD d 0) SetInfo.empty).sub subI)
    else b) s

def dzSubUpd (t : Nat) (subI : SetInfo) : Array SetInfo → Nat → Array SetInfo :=
  updAt SetInfo.empty (fun i => maskHas i.transactions t) (fun i => i.sub subI)

theorem dzUpd_fold (st : SpanningForestState) (t : Nat) (subI : SetInfo) (L : List Nat) (s : Array SetInfo) :
    L.foldl (dzUpd st t subI) s = (depKeys st L).foldl (dzSubUpd t subI) s := by
  induction L generalizing s with
  | nil => rfl
  | cons a as ih =>
    simp only [List.foldl_cons, depKeys, List.flatMap_cons, List.foldl_append]
    rw [ih]
    unfold depKeys
    congr 1
    unfold dzUpd dzSubUpd
    rw [List.foldl_map]
    rfl

theorem dz_setInfo (st : SpanningForestState) (p c : Nat) : (st.deactivate p c).1.setInfo =
    (depKeys (dzSt st p c) (maskToList ((st.info (st.slot p)).sub (st.info (st.depSlot p c))).transactions)).foldl
      (dzSubUpd c (st.info (st.depSlot p c)))
      ((depKeys (dzSt st p c) (maskToList (st.info (st.depSlot p c)).transactions)).foldl
        (dzSubUpd p ((st.info (st.slot p)).sub (st.info (st.depSlot p c))))
        (st.setInfo.set! (st.slot p) ((st.info (st.slot p)).sub (st.info (st.depSlot p c))))) := by
  rw [← dzUpd_fold, ← dzUpd_fold]
  simp only [SpanningForestState.deactivate, ite_pure_yield, List.forIn_pure_yield_eq_foldl, Id.run,
    bind_pure_comp, map_pure]
  rw [foldl_fst_eq _ _ (dzUpd (dzSt st p c) c (st.info (st.depSlot p c))) (fun _ _ => rfl)]
  rw [foldl_fst_eq _ _ (dzUpd (dzSt st p c) p ((st.info (st.slot p)).sub (st.info (st.depSlot p c)))) (fun _ _ => rfl)]
  rfl

theorem dz_txChunkIdx (st : SpanningForestState) (p c : Nat) : (st.deactivate p c).1.txChunkIdx =
    (maskToList (st.info (st.depSlot p c)).transactions).foldl (fun (t : Array Nat) a => t.set! a (st.depSlot p c)) st.txChunkIdx := by
  simp only [SpanningForestState.deactivate, ite_pure_yield, List.forIn_pure_yield_eq_foldl, Id.run,
    bind_pure_comp, map_pure]
  rw [foldl_snd_eq _ _ (fun (q : Array Nat × Nat × Nat) a => (q.1.set! a (st.depSlot p c), q.2.1 ||| st.txParents.getD a 0, q.2.2 ||| st.txChildren.getD a 0)) (fun _ _ => rfl)]
  rw [foldl_fst_eq _ _ (fun (t : Array Nat) a => t.set! a (st.depSlot p c)) (fun _ _ => rfl)]
  rfl


def dzOr (f : Array Nat) (L : List Nat) : Nat := L.foldl (fun acc a => acc ||| f.getD a 0) 0

theorem dz_reach (st : SpanningForestState) (p c : Nat) :
    (st.deactivate p c).1.reachableUp =
      (st.reachableUp.set! (st.depSlot p c) (maskSub (dzOr st.txParents (maskToList (st.info (st.depSlot p c)).transactions)) (st.info (st.depSlot p c)).transactions)).set!
        (st.slot p) (maskSub (dzOr st.txParents (maskToList ((st.info (st.slot p)).sub (st.info (st.depSlot p c))).transactions)) ((st.info (st.slot p)).sub (st.info (st.depSlot p c))).transactions) ∧
    (st.deactivate p c).1.reachableDown =
      (st.reachableDown.set! (st.depSlot p c) (maskSub (dzOr st.txChildren (maskToList (st.info (st.depSlot p c)).transactions)) (st.info (st.depSlot p c)).transactions)).set!
        (st.slot p) (maskSub (dzOr st.txChildren (maskToList ((st.info (st.slot p)).sub (st.info (st.depSlot p c))).transactions)) ((st.info (st.slot p)).sub (st.info (st.depSlot p c))).transactions) := by
  simp only [SpanningForestState.deactivate, ite_pure_yield, List.forIn_pure_yield_eq_foldl, Id.run,
    bind_pure_comp, map_pure]
  constructor
  · rw [foldl_snd_eq _ _ (fun (q : Nat × Nat) a => (q.1 ||| st.txParents.getD a 0, q.2 ||| st.txChildren.getD a 0)) (fun _ _ => rfl)]
    rw [foldl_fst_eq _ _ (fun (q : Nat) a => q ||| st.txParents.getD a 0) (fun _ _ => rfl)]
    rw [foldl_snd_eq _ _ (fun (q : Array Nat × Nat × Nat) a => (q.1.set! a (st.depSlot p c), q.2.1 ||| st.txParents.getD a 0, q.2.2 ||| st.txChildren.getD a 0)) (fun _ _ => rfl)]
    rw [foldl_snd_eq _ _ (fun (q : Nat × Nat) a => (q.1 ||| st.txParents.getD a 0, q.2 ||| st.txChildren.getD a 0)) (fun _ _ => rfl)]
    rw [foldl_fst_eq _ _ (fun (q : Nat) a => q ||| st.txParents.getD a 0) (fun _ _ => rfl)]
    rfl
  · rw [foldl_snd_eq _ _ (fun (q : Nat × Nat) a => (q.1 ||| st.txParents.getD a 0, q.2 ||| st.txChildren.getD a 0)) (fun _ _ => rfl)]
    rw [foldl_snd_eq _ _ (fun (q : Nat) a => q ||| st.txChildren.getD a 0) (fun _ _ => rfl)]
    rw [foldl_snd_eq _ _ (fun (q : Array Nat × Nat × Nat) a => (q.1.set! a (st.depSlot p c), q.2.1 ||| st.txParents.getD a 0, q.2.2 ||| st.txChildren.getD a 0)) (fun _ _ => rfl)]
    rw [foldl_snd_eq _ _ (fun (q : Nat × Nat) a => (q.1 ||| st.txParents.getD a 0, q.2 ||| st.txChildren.getD a 0)) (fun _ _ => rfl)]
    rw [foldl_snd_eq _ _ (fun (q : Nat) a => q ||| st.txChildren.getD a 0) (fun _ _ => rfl)]
    rfl

theorem dz_eqs (st : SpanningForestState) (p c : Nat) :
    let st' := (st.deactivate p c).1
    st'.activeChildren = st.activeChildren.set! p (maskReset (st.activeChildren.getD p 0) c) ∧
    st'.depTopIdx = st.depTopIdx ∧
    st'.chunkIdxs = maskSet st.chunkIdxs (st.depSlot p c) ∧
    st'.txParents = st.txParents ∧ st'.txChildren = st.txChildren ∧ st'.txIdxs = st.txIdxs ∧
    st'.posRange = st.posRange ∧ st'.numTx = st.numTx ∧ st'.rngState = st.rngState ∧
    st'.suboptimalChunks = st.suboptimalChunks ∧ st'.suboptimalIdxs = st.suboptimalIdxs ∧
    st'.nonminimalChunks = st.nonminimalChunks ∧
    (st.deactivate p c).2.1 = st.depSlot p c ∧ (st.deactivate p c).2.2 = st.slot p := by
  simp only [SpanningForestState.deactivate, ite_pure_yield, List.forIn_pure_yield_eq_foldl, Id.run,
    bind_pure_comp, map_pure]
  and_intros <;> first | rfl | trivial

theorem dzOr_iff (f : Array Nat) (L : List Nat) (y : Nat) :
    maskHas (dzOr f L) y = true ↔ ∃ a ∈ L, maskHas (f.getD a 0) y = true := by
  unfold dzOr
  suffices h : ∀ init, maskHas (L.foldl (fun acc a => acc ||| f.getD a 0) init) y = true ↔
      maskHas init y = true ∨ ∃ a ∈ L, maskHas (f.getD a 0) y = true by
    rw [h, maskHas_zero]; simp
  induction L with
  | nil => intro init; simp
  | cons x xs ih =>
    intro init
    rw [List.foldl_cons, ih, maskHas_or_iff]
    constructor
    · rintro ((h | h) | ⟨a, ha, h⟩)
      · exact Or.inl h
      · exact Or.inr ⟨x, List.mem_cons_self .., h⟩
      · exact Or.inr ⟨a, List.mem_cons_of_mem x ha, h⟩
    · rintro (h | ⟨a, ha, h⟩)
      · exact Or.inl (Or.inl h)
      · rcases List.mem_cons.mp ha with rfl | ha
        · exact Or.inl (Or.inr h)
        · exact Or.inr ⟨a, ha, h⟩


theorem dz_keys_nodup (st : SpanningForestState)
    (hinj : ∀ p c p' c', st.act p c → st.act p' c' → st.depSlot p c = st.depSlot p' c' → p = p' ∧ c = c')
    (L : List Nat) (hL : L.Nodup) : (depKeys st L).Nodup := by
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
      exact (hinj a x a y hx hy hxy).2
    · intro k hk k' hk' hkk
      subst hkk
      simp only [List.mem_map, mem_maskToList_iff] at hk
      obtain ⟨d, hd, rfl⟩ := hk
      have := (mem_depKeys st as (st.depSlot a d)).mp hk'
      obtain ⟨a', ha', d', hd', heq⟩ := this
      have := (hinj a' d' a d hd' hd heq).1
      subst this
      exact hL.1 ha'

theorem dz_info_shape (K1 K2 : List Nat) (hK1 : K1.Nodup) (hK2 : K2.Nodup) (hdis : ∀ k ∈ K1, k ∉ K2)
    (s0 : Array SetInfo) (P k : Nat) (hP1 : P ∉ K1) (hP2 : P ∉ K2) (hk : k < s0.size) (hPs : P < s0.size)
    (t1 t2 : Nat) (X1 X2 BB : SetInfo) :
    (K2.foldl (dzSubUpd t2 X2) (K1.foldl (dzSubUpd t1 X1) (s0.set! P BB))).getD k SetInfo.empty =
      if k = P then BB
      else if k ∈ K1 ∧ maskHas (s0.getD k SetInfo.empty).transactions t1 = true then (s0.getD k SetInfo.empty).sub X1
      else if k ∈ K2 ∧ maskHas (s0.getD k SetInfo.empty).transactions t2 = true then (s0.getD k SetInfo.empty).sub X2
      else s0.getD k SetInfo.empty := by
  unfold dzSubUpd
  rw [foldl_updAt_getD _ _ _ _ hK2, foldl_updAt_size, size_set!, foldl_updAt_getD _ _ _ _ hK1, size_set!]
  by_cases hkP : k = P
  · subst hkP
    rw [getD_set!_self _ _ _ _ hPs]
    simp [hP1, hP2]
  · rw [getD_set!_ne _ _ _ _ _ (Ne.symm hkP), ite_eq_right hkP]
    generalize s0.getD k SetInfo.empty = I
    by_cases hk1 : k ∈ K1
    · have hk2 := hdis k hk1
      by_cases hc : maskHas I.transactions t1 = true
      · simp [hk1, hk2, hk, hc]
      · simp [hk1, hk2, hk, hc]
    · by_cases hc : maskHas I.transactions t2 = true
      · simp [hk1, hk, hc]
      · simp [hk1, hk, hc]

theorem dz_reach_iff (M : Nat) (f : Array Nat) (R : Nat → Nat → Prop)
    (hf : ∀ a, maskHas M a = true → ∀ y, maskHas (f.getD a 0) y = true ↔ R a y) (y : Nat) :
    maskHas (maskSub (dzOr f (maskToList M)) M) y = true ↔
      (∃ x, maskHas M x = true ∧ R x y) ∧ maskHas M y = false := by
  rw [maskHas_maskSub_iff, dzOr_iff]
  constructor
  · rintro ⟨⟨a, ha, h⟩, h2⟩
    rw [mem_maskToList_iff] at ha
    exact ⟨⟨a, ha, (hf a ha y).mp h⟩, h2⟩
  · rintro ⟨⟨a, ha, h⟩, h2⟩
    exact ⟨⟨a, (mem_maskToList_iff _ _).mpr ha, (hf a ha y).mpr h⟩, h2⟩

theorem dz_minus_comm (E : Nat → Nat → Prop) (p c a b : Nat) :
    edgeMinus (edgeMinus E p c) a b = edgeMinus (edgeMinus E a b) p c := by
  funext x y
  apply propext
  unfold edgeMinus
  exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨⟨h1, h3⟩, h2⟩, fun ⟨⟨h1, h2⟩, h3⟩ => ⟨⟨h1, h3⟩, h2⟩⟩


open Classical in
theorem deactivate_spec {g : DepGraph} {st : SpanningForestState} (hg : GraphWF g) (hI : Inv g st)
    {p c : Nat} (hpc : st.act p c) :
    Inv g (st.deactivate p c).1 ∧ (st.deactivate p c).1.act = edgeMinus st.act p c ∧
    (st.deactivate p c).2.1 = st.depSlot p c ∧ (st.deactivate p c).2.2 = st.slot p ∧
    (∀ x, inV g x → (st.deactivate p c).1.slot x =
      if Conn (edgeMinus st.act p c) p x then st.depSlot p c else st.slot x) ∧
    (∀ s, (st.deactivate p c).1.isChunk s ↔ st.isChunk s ∨ s = st.depSlot p c) ∧
    (st.deactivate p c).1.rngState = st.rngState ∧
    (st.deactivate p c).1.suboptimalChunks = st.suboptimalChunks ∧
    (st.deactivate p c).1.suboptimalIdxs = st.suboptimalIdxs ∧
    (st.deactivate p c).1.nonminimalChunks = st.nonminimalChunks ∧
    (st.deactivate p c).1.numTx = st.numTx := by
  obtain ⟨E1, E2, E3, E4, E5, E6, E7, E8, E9, E10, E11, E12, E13, E14⟩ := dz_eqs st p c
  have ESI := dz_setInfo st p c
  have ETC := dz_txChunkIdx st p c
  obtain ⟨EUP, EDN⟩ := dz_reach st p c
  generalize hst' : (st.deactivate p c).1 = st' at *
  have hpV : inV g p := (hI.act_inV hg hpc).1
  have hcV : inV g c := (hI.act_inV hg hpc).2
  have hpLt := hg.usedLt p hpV
  obtain ⟨hDLt, hDnC, hDMem, hDFee⟩ := hI.dep p c hpc
  obtain ⟨hPLt, hPC, hPMem, hPFee⟩ := hI.chunk p hpV
  have hF := hI.forest
  have hF' : Forest (edgeMinus st.act p c) := forest_mono hF (fun a b h => h.1)
  have hnpc : ¬Conn (edgeMinus st.act p c) p c := hF p c hpc
  have hdisj : ∀ y, Conn (edgeMinus st.act p c) p y → Conn (edgeMinus st.act p c) c y → False :=
    fun y h1 h2 => forest_split_disjoint hF hpc y h1 h2
  have hmono : ∀ x y, Conn (edgeMinus st.act p c) x y → Conn st.act x y :=
    fun x y h => Conn.mono (fun a b h => h.1) h
  have hsplit : ∀ y, Conn st.act p y ↔ Conn (edgeMinus st.act p c) p y ∨ Conn (edgeMinus st.act p c) c y := by
    intro y
    constructor
    · intro h
      rcases (forest_split hF hpc p y).1 h with h | ⟨_, h⟩ | ⟨h, _⟩
      · exact Or.inl h
      · exact Or.inr h
      · exact absurd h hnpc
    · rintro (h | h)
      · exact hmono p y h
      · exact (Conn.edge hpc).trans (hmono c y h)
  have hDP : st.depSlot p c ≠ st.slot p := hI.depSlot_ne_slot hpc hpV
  have hslotc : st.slot c = st.slot p := (hI.slotConn p c hpV hcV (Conn.edge hpc)).symm
  have hBMem : ∀ y, maskHas ((st.info (st.slot p)).sub (st.info (st.depSlot p c))).transactions y = true ↔
      inV g y ∧ Conn (edgeMinus st.act p c) c y := by
    intro y
    rw [SetInfo.sub_transactions, maskHas_maskSub_iff, hPMem]
    constructor
    · rintro ⟨⟨hy, h⟩, h2⟩
      refine ⟨hy, ?_⟩
      rcases (hsplit y).1 h with h | h
      · rw [(hDMem y).mpr ⟨hy, h⟩] at h2; contradiction
      · exact h
    · rintro ⟨hy, h⟩
      refine ⟨⟨hy, (hsplit y).2 (Or.inr h)⟩, ?_⟩
      cases h2 : maskHas (st.info (st.depSlot p c)).transactions y
      · rfl
      · exact absurd ((hDMem y).mp h2).2 (fun h' => hdisj y h' h)
  have hBFee : ((st.info (st.slot p)).sub (st.info (st.depSlot p c))).feerate =
      maskFee g ((st.info (st.slot p)).sub (st.info (st.depSlot p c))).transactions := by
    rw [SetInfo.sub_feerate, SetInfo.sub_transactions, hPFee, hDFee, maskFee_sub]
    intro y hy
    have ⟨h1, h2⟩ := (hDMem y).mp hy
    exact (hPMem y).mpr ⟨h1, hmono p y h2⟩
  have hact : st'.act = edgeMinus st.act p c := by
    funext a b
    apply propext
    unfold SpanningForestState.act edgeMinus
    rw [E1, getD_set!]
    by_cases hpa : p = a
    · subst hpa
      rw [ite_eq_left ⟨rfl, by rw [hI.szAct]; exact hpLt⟩, maskHas_maskReset_iff]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨h1, fun h => h2 h.2.symm⟩
      · rintro ⟨h1, h2⟩
        exact ⟨h1, fun h => h2 ⟨rfl, h.symm⟩⟩
    · rw [ite_eq_right (fun h => hpa h.1)]
      constructor
      · intro h
        exact ⟨h, fun h' => hpa h'.1.symm⟩
      · exact fun h => h.1
  have hactZ : (dzSt st p c).act = edgeMinus st.act p c := by
    rw [← hact]
    unfold SpanningForestState.act
    rw [E1]
    rfl
  have hdepSlot : ∀ a b, st'.depSlot a b = st.depSlot a b := by
    intro a b
    unfold SpanningForestState.depSlot
    rw [E2]
  have hslot : ∀ x, inV g x → st'.slot x =
      if Conn (edgeMinus st.act p c) p x then st.depSlot p c else st.slot x := by
    intro x hx
    unfold SpanningForestState.slot
    rw [ETC, foldl_set_const_getD]
    have hxLt : x < st.txChunkIdx.size := by rw [hI.szChunk]; exact hg.usedLt x hx
    by_cases hpx : Conn (edgeMinus st.act p c) p x
    · rw [ite_eq_left ⟨(mem_maskToList_iff _ _).mpr ((hDMem x).mpr ⟨hx, hpx⟩), hxLt⟩, ite_eq_left hpx]
    · rw [ite_eq_right (fun h => hpx ((hDMem x).mp ((mem_maskToList_iff _ _).mp h.1)).2), ite_eq_right hpx]
  have hchunkIff : ∀ s, st'.isChunk s ↔ st.isChunk s ∨ s = st.depSlot p c := by
    intro s
    unfold SpanningForestState.isChunk
    rw [E3, maskHas_maskSet_iff]
    exact ⟨fun h => h.imp_right Eq.symm, fun h => h.imp_right Eq.symm⟩
  refine ⟨?_, hact, E13, E14, hslot, hchunkIff, E9, E10, E11, E12, E8⟩
  have hinjZ : ∀ a b a' b', (dzSt st p c).act a b → (dzSt st p c).act a' b' →
      (dzSt st p c).depSlot a b = (dzSt st p c).depSlot a' b' → a = a' ∧ b = b' := by
    intro a b a' b' h1 h2 heq
    rw [hactZ] at h1 h2
    exact hI.depInj a b a' b' h1.1 h2.1 heq
  have hK1nd := dz_keys_nodup _ hinjZ _ (maskToList_nodup (st.info (st.depSlot p c)).transactions)
  have hK2nd := dz_keys_nodup _ hinjZ _
    (maskToList_nodup ((st.info (st.slot p)).sub (st.info (st.depSlot p c))).transactions)
  have hK1 : ∀ k, k ∈ depKeys (dzSt st p c) (maskToList (st.info (st.depSlot p c)).transactions) ↔
      ∃ a d, Conn (edgeMinus st.act p c) p a ∧ edgeMinus st.act p c a d ∧ st.depSlot a d = k := by
    intro k
    rw [mem_depKeys, hactZ]
    constructor
    · rintro ⟨a, ha, d, hd, rfl⟩
      rw [mem_maskToList_iff, hDMem] at ha
      exact ⟨a, d, ha.2, hd, rfl⟩
    · rintro ⟨a, d, ha, hd, rfl⟩
      exact ⟨a, (mem_maskToList_iff _ _).mpr ((hDMem a).mpr ⟨hI.conn_inV hg hpV (hmono p a ha), ha⟩), d, hd, rfl⟩
  have hK2 : ∀ k, k ∈ depKeys (dzSt st p c)
      (maskToList ((st.info (st.slot p)).sub (st.info (st.depSlot p c))).transactions) ↔
      ∃ a d, Conn (edgeMinus st.act p c) c a ∧ edgeMinus st.act p c a d ∧ st.depSlot a d = k := by
    intro k
    rw [mem_depKeys, hactZ]
    constructor
    · rintro ⟨a, ha, d, hd, rfl⟩
      rw [mem_maskToList_iff, hBMem] at ha
      exact ⟨a, d, ha.2, hd, rfl⟩
    · rintro ⟨a, d, ha, hd, rfl⟩
      exact ⟨a, (mem_maskToList_iff _ _).mpr ((hBMem a).mpr ⟨hI.conn_inV hg hcV (hmono c a ha), ha⟩), d, hd, rfl⟩
  generalize hK1d : depKeys (dzSt st p c) (maskToList (st.info (st.depSlot p c)).transactions) = K1 at *
  generalize hK2d : depKeys (dzSt st p c)
    (maskToList ((st.info (st.slot p)).sub (st.info (st.depSlot p c))).transactions) = K2 at *
  have hK12 : ∀ k ∈ K1, k ∉ K2 := by
    intro k h1 h2
    obtain ⟨a, d, ha, hd, rfl⟩ := (hK1 k).mp h1
    obtain ⟨a', d', ha', hd', heq⟩ := (hK2 _).mp h2
    have := (hI.depInj a' d' a d hd'.1 hd.1 heq).1
    subst this
    exact hdisj a' ha ha'
  have hKns : ∀ k, (k ∈ K1 ∨ k ∈ K2) → ¬st.isChunk k ∧ k ≠ st.depSlot p c := by
    intro k hk
    have : ∃ a d, edgeMinus st.act p c a d ∧ st.depSlot a d = k := by
      rcases hk with hk | hk
      · obtain ⟨a, d, _, hd, h⟩ := (hK1 k).mp hk; exact ⟨a, d, hd, h⟩
      · obtain ⟨a, d, _, hd, h⟩ := (hK2 k).mp hk; exact ⟨a, d, hd, h⟩
    obtain ⟨a, d, hd, rfl⟩ := this
    refine ⟨(hI.dep a d hd.1).2.1, fun heq => hd.2 (hI.depInj a d p c hd.1 hpc heq)⟩
  have hsz : st.setInfo.size = st.numTx := hI.szInfo
  have hinfo : ∀ k, k < st.numTx → st'.info k =
      if k = st.slot p then (st.info (st.slot p)).sub (st.info (st.depSlot p c))
      else if k ∈ K1 ∧ maskHas (st.info k).transactions p = true then
        (st.info k).sub ((st.info (st.slot p)).sub (st.info (st.depSlot p c)))
      else if k ∈ K2 ∧ maskHas (st.info k).transactions c = true then
        (st.info k).sub (st.info (st.depSlot p c))
      else st.info k := by
    intro k hk
    change st'.setInfo.getD k SetInfo.empty = _
    rw [ESI]
    exact dz_info_shape K1 K2 hK1nd hK2nd hK12 st.setInfo (st.slot p) k
      (fun h => (hKns _ (Or.inl h)).1 hPC) (fun h => (hKns _ (Or.inr h)).1 hPC)
      (by rw [hsz]; exact hk) (by rw [hsz]; exact hPLt) _ _ _ _ _
  have hinfoD : st'.info (st.depSlot p c) = st.info (st.depSlot p c) := by
    rw [hinfo _ hDLt, ite_eq_right hDP, ite_eq_right (fun h => (hKns _ (Or.inl h.1)).2 rfl),
      ite_eq_right (fun h => (hKns _ (Or.inr h.1)).2 rfl)]
  have hinfoP : st'.info (st.slot p) = (st.info (st.slot p)).sub (st.info (st.depSlot p c)) := by
    rw [hinfo _ hPLt, ite_eq_left rfl]
  have hinfoChunk : ∀ s, st.isChunk s → s ≠ st.slot p → st'.info s = st.info s := by
    intro s hs hsP
    rw [hinfo s (hI.chunkSlot s hs).1, ite_eq_right hsP,
      ite_eq_right (fun h => (hKns s (Or.inl h.1)).1 hs), ite_eq_right (fun h => (hKns s (Or.inr h.1)).1 hs)]
  refine {
    txIdxs := by rw [E6]; exact hI.txIdxs
    posRange := by rw [E7]; exact hI.posRange
    numTx := by rw [E8]; exact hI.numTx
    parents := by intro x hx; rw [E4]; exact hI.parents x hx
    children := by intro x hx; rw [E5]; exact hI.children x hx
    szChunk := by rw [ETC, foldl_set_const_size]; exact hI.szChunk
    szAct := by rw [E1, size_set!]; exact hI.szAct
    szDep := by rw [E2]; exact hI.szDep
    szDepRow := by intro x hx; rw [E2]; exact hI.szDepRow x hx
    szInfo := by
      rw [ESI]
      unfold dzSubUpd
      rw [foldl_updAt_size, foldl_updAt_size, size_set!, E8]; exact hsz
    szUp := by rw [EUP, size_set!, size_set!, E8]; exact hI.szUp
    szDown := by rw [EDN, size_set!, size_set!, E8]; exact hI.szDown
    actEdge := by
      intro a b h
      rw [hact] at h
      exact hI.actEdge a b h.1
    forest := by rw [hact]; exact hF'
    chunk := ?_
    slotConn := ?_
    chunkSlot := ?_
    dep := ?_
    depInj := ?_
    up := ?_
    down := ?_ }
  · intro x hx
    rw [E8]
    by_cases hpx : Conn (edgeMinus st.act p c) p x
    · rw [hslot x hx, ite_eq_left hpx, hinfoD]
      refine ⟨hDLt, (hchunkIff _).mpr (Or.inr rfl), ?_, hDFee⟩
      intro y
      rw [hDMem, hact]
      exact ⟨fun ⟨hy, h⟩ => ⟨hy, hpx.symm.trans h⟩, fun ⟨hy, h⟩ => ⟨hy, hpx.trans h⟩⟩
    · rw [hslot x hx, ite_eq_right hpx]
      by_cases hEx : Conn st.act p x
      · have hcx : Conn (edgeMinus st.act p c) c x := ((hsplit x).1 hEx).resolve_left hpx
        rw [← hI.slotConn p x hpV hx hEx, hinfoP]
        refine ⟨hPLt, (hchunkIff _).mpr (Or.inl hPC), ?_, hBFee⟩
        intro y
        rw [hBMem, hact]
        exact ⟨fun ⟨hy, h⟩ => ⟨hy, hcx.symm.trans h⟩, fun ⟨hy, h⟩ => ⟨hy, hcx.trans h⟩⟩
      · obtain ⟨hxLt, hxC, hxMem, hxFee⟩ := hI.chunk x hx
        have hsx : st.slot x ≠ st.slot p := hI.slot_ne hx hpV (fun h => hEx h.symm)
        rw [hinfoChunk _ hxC hsx]
        refine ⟨hxLt, (hchunkIff _).mpr (Or.inl hxC), ?_, hxFee⟩
        intro y
        rw [hxMem, hact, conn_edgeMinus_of_not_conn _ _ _ _ _ (fun h => hEx h.symm)]
  · intro x y hx hy h
    rw [hact] at h
    by_cases hpx : Conn (edgeMinus st.act p c) p x
    · rw [hslot x hx, hslot y hy, ite_eq_left hpx, ite_eq_left (hpx.trans h)]
    · have hpy : ¬Conn (edgeMinus st.act p c) p y := fun h' => hpx (h'.trans h.symm)
      rw [hslot x hx, hslot y hy, ite_eq_right hpx, ite_eq_right hpy]
      exact hI.slotConn x y hx hy (hmono x y h)
  · intro s hs
    rw [E8]
    rcases (hchunkIff s).mp hs with hs1 | rfl
    · obtain ⟨hsLt, x, hx, rfl⟩ := hI.chunkSlot s hs1
      refine ⟨hsLt, ?_⟩
      by_cases hpx : Conn (edgeMinus st.act p c) p x
      · refine ⟨c, hcV, ?_⟩
        rw [hslot c hcV, ite_eq_right hnpc, hslotc]
        exact hI.slotConn p x hpV hx (hmono p x hpx)
      · exact ⟨x, hx, by rw [hslot x hx, ite_eq_right hpx]⟩
    · exact ⟨hDLt, p, hpV, by rw [hslot p hpV, ite_eq_left (Conn.refl p)]⟩
  · intro a b hab
    rw [hdepSlot, E8, hact]
    rw [hact] at hab
    obtain ⟨hdLt, hdC, hdMem, hdFee⟩ := hI.dep a b hab.1
    have hdC' : ¬st'.isChunk (st.depSlot a b) := by
      intro h
      rcases (hchunkIff _).mp h with h | h
      · exact hdC h
      · exact hab.2 (hI.depInj a b p c hab.1 hpc h)
    have hdP : st.depSlot a b ≠ st.slot p := hI.depSlot_ne_slot hab.1 hpV
    have hne' : ∀ u v, edgeMinus (edgeMinus st.act p c) a b u v → edgeMinus st.act a b u v :=
      fun u v h => ⟨h.1.1, h.2⟩
    have hpcab : edgeMinus st.act a b p c := ⟨hpc, fun h => hab.2 ⟨h.1.symm, h.2.symm⟩⟩
    by_cases hpa : Conn (edgeMinus st.act p c) p a
    · have hk1 : st.depSlot a b ∈ K1 := (hK1 _).mpr ⟨a, b, hpa, hab, rfl⟩
      have hk2 := hK12 _ hk1
      have htop := top_after_deactivate_top hF hpc hab.1 hab.2 hpa
      rw [hinfo _ hdLt, ite_eq_right hdP]
      by_cases hcd : maskHas (st.info (st.depSlot a b)).transactions p = true
      · rw [ite_eq_left ⟨hk1, hcd⟩]
        have hap : Conn (edgeMinus st.act a b) a p := ((hdMem p).mp hcd).2
        refine ⟨hdLt, hdC', ?_, ?_⟩
        · intro y
          rw [SetInfo.sub_transactions, maskHas_maskSub_iff, hdMem, htop]
          have hBf : maskHas ((st.info (st.slot p)).sub (st.info (st.depSlot p c))).transactions y = false ↔
              ¬(inV g y ∧ Conn (edgeMinus st.act p c) c y) := by
            rw [← hBMem]; cases maskHas ((st.info (st.slot p)).sub (st.info (st.depSlot p c))).transactions y <;> simp
          rw [hBf]
          constructor
          · rintro ⟨⟨hy, h⟩, hn⟩
            exact ⟨hy, h, fun ⟨_, h2⟩ => hn ⟨hy, h2⟩⟩
          · rintro ⟨hy, h, hn⟩
            exact ⟨⟨hy, h⟩, fun ⟨_, h2⟩ => hn ⟨hap, h2⟩⟩
        · rw [SetInfo.sub_feerate, SetInfo.sub_transactions, hdFee, hBFee, maskFee_sub]
          intro y hy
          obtain ⟨hyV, hcy⟩ := (hBMem y).mp hy
          have hnca : ¬Conn (edgeMinus st.act p c) c a := fun h => hdisj a hpa h
          have hcy' := (conn_edgeMinus_of_not_conn _ a b c y hnca).2 hcy
          exact (hdMem y).mpr ⟨hyV, (hap.trans (Conn.edge hpcab)).trans (Conn.mono hne' hcy')⟩
      · rw [ite_eq_right (fun h => hcd h.2), ite_eq_right (fun h => hk2 h.1)]
        refine ⟨hdLt, hdC', ?_, hdFee⟩
        intro y
        rw [hdMem, htop]
        constructor
        · rintro ⟨hy, h⟩
          exact ⟨hy, h, fun ⟨h1, _⟩ => hcd ((hdMem p).mpr ⟨hpV, h1⟩)⟩
        · rintro ⟨hy, h, _⟩
          exact ⟨hy, h⟩
    · by_cases hca : Conn (edgeMinus st.act p c) c a
      · have hk2 : st.depSlot a b ∈ K2 := (hK2 _).mpr ⟨a, b, hca, hab, rfl⟩
        have hk1 : st.depSlot a b ∉ K1 := fun h => hK12 _ h hk2
        have htop := top_after_deactivate_bottom hF hpc hab.1 hab.2 hca
        rw [hinfo _ hdLt, ite_eq_right hdP, ite_eq_right (fun h => hk1 h.1)]
        by_cases hcd : maskHas (st.info (st.depSlot a b)).transactions c = true
        · rw [ite_eq_left ⟨hk2, hcd⟩]
          have hac : Conn (edgeMinus st.act a b) a c := ((hdMem c).mp hcd).2
          refine ⟨hdLt, hdC', ?_, ?_⟩
          · intro y
            rw [SetInfo.sub_transactions, maskHas_maskSub_iff, hdMem, htop]
            have hTf : maskHas (st.info (st.depSlot p c)).transactions y = false ↔
                ¬(inV g y ∧ Conn (edgeMinus st.act p c) p y) := by
              rw [← hDMem]; cases maskHas (st.info (st.depSlot p c)).transactions y <;> simp
            rw [hTf]
            constructor
            · rintro ⟨⟨hy, h⟩, hn⟩
              exact ⟨hy, h, fun ⟨_, h2⟩ => hn ⟨hy, h2⟩⟩
            · rintro ⟨hy, h, hn⟩
              exact ⟨⟨hy, h⟩, fun ⟨_, h2⟩ => hn ⟨hac, h2⟩⟩
          · rw [SetInfo.sub_feerate, SetInfo.sub_transactions, hdFee, hDFee, maskFee_sub]
            intro y hy
            obtain ⟨hyV, hpy⟩ := (hDMem y).mp hy
            have hpy' := (conn_edgeMinus_of_not_conn _ a b p y hpa).2 hpy
            exact (hdMem y).mpr ⟨hyV, (Conn.bwd hac hpcab).trans (Conn.mono hne' hpy')⟩
        · rw [ite_eq_right (fun h => hcd h.2)]
          refine ⟨hdLt, hdC', ?_, hdFee⟩
          intro y
          rw [hdMem, htop]
          constructor
          · rintro ⟨hy, h⟩
            exact ⟨hy, h, fun ⟨h1, _⟩ => hcd ((hdMem c).mpr ⟨hcV, h1⟩)⟩
          · rintro ⟨hy, h, _⟩
            exact ⟨hy, h⟩
      · have hk1 : st.depSlot a b ∉ K1 := by
          intro h
          obtain ⟨a', b', ha', hab'', heq⟩ := (hK1 _).mp h
          have := (hI.depInj a' b' a b hab''.1 hab.1 heq).1
          subst this
          exact hpa ha'
        have hk2 : st.depSlot a b ∉ K2 := by
          intro h
          obtain ⟨a', b', ha', hab'', heq⟩ := (hK2 _).mp h
          have := (hI.depInj a' b' a b hab''.1 hab.1 heq).1
          subst this
          exact hca ha'
        rw [hinfo _ hdLt, ite_eq_right hdP, ite_eq_right (fun h => hk1 h.1), ite_eq_right (fun h => hk2 h.1)]
        refine ⟨hdLt, hdC', ?_, hdFee⟩
        intro y
        have hnap : ¬Conn (edgeMinus st.act a b) a p := by
          intro h
          rcases (hsplit a).1 (Conn.mono (fun _ _ h => h.1) h).symm with h' | h'
          · exact hpa h'
          · exact hca h'
        rw [hdMem, dz_minus_comm, conn_edgeMinus_of_not_conn _ _ _ _ _ hnap]
  · intro a b a' b' h1 h2 heq
    rw [hdepSlot, hdepSlot] at heq
    rw [hact] at h1 h2
    exact hI.depInj a b a' b' h1.1 h2.1 heq
  · intro s hs y
    rcases (hchunkIff s).mp hs with hs1 | rfl
    · by_cases hsP : s = st.slot p
      · subst hsP
        rw [EUP, getD_set!_self _ _ _ _ (by rw [size_set!, hI.szUp]; exact hPLt), hinfoP]
        apply dz_reach_iff
        intro a ha z
        have haV := ((hBMem a).mp ha).1
        rw [hI.parents a haV]
        exact ⟨fun h => ⟨haV, h⟩, fun h => h.2⟩
      · have hsD : s ≠ st.depSlot p c := fun h => hDnC (h ▸ hs1)
        rw [EUP, getD_set!_ne _ _ _ _ _ (fun h => hsP h.symm), getD_set!_ne _ _ _ _ _ (fun h => hsD h.symm),
          hinfoChunk s hs1 hsP]
        exact hI.up s hs1 y
    · rw [EUP, getD_set!_ne _ _ _ _ _ (fun h => hDP h.symm),
        getD_set!_self _ _ _ _ (by rw [hI.szUp]; exact hDLt), hinfoD]
      apply dz_reach_iff
      intro a ha z
      have haV := ((hDMem a).mp ha).1
      rw [hI.parents a haV]
      exact ⟨fun h => ⟨haV, h⟩, fun h => h.2⟩
  · intro s hs y
    rcases (hchunkIff s).mp hs with hs1 | rfl
    · by_cases hsP : s = st.slot p
      · subst hsP
        rw [EDN, getD_set!_self _ _ _ _ (by rw [size_set!, hI.szDown]; exact hPLt), hinfoP]
        apply dz_reach_iff
        intro a ha z
        exact hI.children a ((hBMem a).mp ha).1 z
      · have hsD : s ≠ st.depSlot p c := fun h => hDnC (h ▸ hs1)
        rw [EDN, getD_set!_ne _ _ _ _ _ (fun h => hsP h.symm), getD_set!_ne _ _ _ _ _ (fun h => hsD h.symm),
          hinfoChunk s hs1 hsP]
        exact hI.down s hs1 y
    · rw [EDN, getD_set!_ne _ _ _ _ _ (fun h => hDP h.symm),
        getD_set!_self _ _ _ _ (by rw [hI.szDown]; exact hDLt), hinfoD]
      apply dz_reach_iff
      intro a ha z
      exact hI.children a ((hDMem a).mp ha).1 z

end ClusterLinearize
