import ClusterLinearize.SflAlg

open Common

namespace ClusterLinearize

theorem ldInv_congr {g : DepGraph} {st st' : SpanningForestState} (hI : Inv g st)
    (h1 : st'.txParents = st.txParents) (h2 : st'.txChildren = st.txChildren)
    (h3 : st'.activeChildren = st.activeChildren) (h4 : st'.depTopIdx = st.depTopIdx)
    (h5 : st'.txChunkIdx = st.txChunkIdx) (h6 : st'.txIdxs = st.txIdxs) (h7 : st'.chunkIdxs = st.chunkIdxs)
    (h8 : st'.setInfo = st.setInfo) (h9 : st'.reachableUp = st.reachableUp)
    (h10 : st'.reachableDown = st.reachableDown) (h11 : st'.posRange = st.posRange)
    (h12 : st'.numTx = st.numTx) : Inv g st' := by
  cases st
  cases st'
  simp only at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
  subst h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
  cases hI
  constructor <;> assumption

theorem ldInv_rng {g : DepGraph} {st : SpanningForestState} (hI : Inv g st) (r : RngState) (k : Nat) :
    Inv g { st with rngState := r, cost := k } :=
  ldInv_congr hI rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

theorem ldMemIff {g : DepGraph} {st : SpanningForestState} (hg : GraphWF g) (hI : Inv g st) {s : Nat}
    (hs : st.isChunk s) (y : Nat) :
    maskHas (st.info s).transactions y = true ↔ inV g y ∧ st.slot y = s := by
  constructor
  · exact hI.chunk_mem_slot hg hs
  · rintro ⟨hy, rfl⟩
    exact (hI.mem_chunk hy y).mpr ⟨hy, Conn.refl y⟩

theorem ldFee {g : DepGraph} {st : SpanningForestState} (hI : Inv g st) {s : Nat} (hs : st.isChunk s) :
    (st.info s).feerate = maskFee g (st.info s).transactions := by
  obtain ⟨_, x, hx, rfl⟩ := hI.chunkSlot s hs
  exact (hI.chunk x hx).2.2.2

theorem ldFrEq {g : DepGraph} {st st' : SpanningForestState} (hg : GraphWF g) (hI : Inv g st)
    (hI' : Inv g st') {s : Nat} (hs : st.isChunk s) (hs' : st'.isChunk s)
    (h : ∀ y, inV g y → (st'.slot y = s ↔ st.slot y = s)) :
    (st'.info s).feerate = (st.info s).feerate := by
  rw [ldFee hI hs, ldFee hI' hs']
  congr 1
  apply mask_ext_iff
  intro y
  rw [ldMemIff hg hI hs, ldMemIff hg hI' hs']
  constructor
  · rintro ⟨hy, h2⟩; exact ⟨hy, (h y hy).mp h2⟩
  · rintro ⟨hy, h2⟩; exact ⟨hy, (h y hy).mpr h2⟩

theorem ldFrUnion {g : DepGraph} {st st' : SpanningForestState} (hg : GraphWF g) (hI : Inv g st)
    (hI' : Inv g st') {t b : Nat} (ht : st.isChunk t) (hb : st.isChunk b) (htb : t ≠ b)
    (hb' : st'.isChunk b)
    (h : ∀ y, inV g y → (st'.slot y = b ↔ st.slot y = t ∨ st.slot y = b)) :
    (st'.info b).feerate = FeeFrac.add (st.info t).feerate (st.info b).feerate := by
  rw [ldFee hI ht, ldFee hI hb, ldFee hI' hb', ← maskFee_or]
  · congr 1
    apply mask_ext_iff
    intro y
    rw [maskHas_or_iff, ldMemIff hg hI ht, ldMemIff hg hI hb, ldMemIff hg hI' hb']
    constructor
    · rintro ⟨hy, h2⟩
      rcases (h y hy).mp h2 with h3 | h3
      · exact Or.inl ⟨hy, h3⟩
      · exact Or.inr ⟨hy, h3⟩
    · rintro (⟨hy, h3⟩ | ⟨hy, h3⟩)
      · exact ⟨hy, (h y hy).mpr (Or.inl h3)⟩
      · exact ⟨hy, (h y hy).mpr (Or.inr h3)⟩
  · intro y hy
    rw [ldMemIff hg hI ht] at hy
    cases h2 : maskHas (st.info b).transactions y
    · rfl
    · rw [ldMemIff hg hI hb] at h2
      exact absurd (hy.2.symm.trans h2.2) htb

structure LdMerged (g : DepGraph) (st st' : SpanningForestState) (t b : Nat) : Prop where
  inv : Inv g st'
  slot : ∀ x, inV g x → st'.slot x = if st.slot x = t then b else st.slot x
  chunk : ∀ s, st'.isChunk s ↔ st.isChunk s ∧ s ≠ t
  subC : st'.suboptimalChunks = st.suboptimalChunks
  subI : st'.suboptimalIdxs = st.suboptimalIdxs
  numTx : st'.numTx = st.numTx

theorem ldStep {g : DepGraph} {st : SpanningForestState} (hg : GraphWF g) (hI : Inv g st) {c : Nat}
    (hc : st.isChunk c) (d : Bool) :
    ((st.mergeStep d c).2 = none → (∃ r k, (st.mergeStep d c).1 = { st with rngState := r, cost := k }) ∧
      ∀ m', st.reachChunk d c m' → mergeOk d (st.info c).feerate (st.info m').feerate = false) ∧
    (∀ M, (st.mergeStep d c).2 = some M → ∃ m, st.reachChunk d c m ∧ m ≠ c ∧
      mergeOk d (st.info c).feerate (st.info m).feerate = true ∧
      (∀ m', st.reachChunk d c m' → mergeOk d (st.info c).feerate (st.info m').feerate = true →
        candBetter d (st.info m).feerate (st.info m').feerate = true) ∧
      M = (if d then m else c) ∧ st.isChunk m ∧
      LdMerged g st (st.mergeStep d c).1 (if d then c else m) M) := by
  obtain ⟨⟨r, k, h1⟩, hsome, hnone⟩ := pickMergeCandidate_spec hg hI hc d
  unfold SpanningForestState.mergeStep
  generalize hP : st.pickMergeCandidate d c = P at *
  obtain ⟨st1, cand⟩ := P
  simp only at h1 hsome hnone
  subst h1
  cases cand with
  | none =>
    refine ⟨fun _ => ⟨⟨r, k, rfl⟩, hnone rfl⟩, fun M hM => ?_⟩
    simp at hM
  | some m =>
    refine ⟨fun h => by simp at h, fun M hM => ?_⟩
    simp only [Option.some.injEq] at hM
    obtain ⟨⟨hmC, y, hy, hym⟩, hmc, hok, hbest⟩ := hsome m rfl
    have hI1 := ldInv_rng hI r k
    refine ⟨m, ⟨hmC, y, hy, hym⟩, hmc, hok, hbest, ?_⟩
    have hyV : inV g y := by
      cases d
      · simp only [SpanningForestState.reachMask] at hy
        exact redpar_parent_inV hg ((hI.up c hc y).mp hy).1.choose_spec.2
      · simp only [SpanningForestState.reachMask] at hy
        exact ((hI.down c hc y).mp hy).1.choose_spec.2.1
    have hyM : maskHas (st.info m).transactions y = true := (ldMemIff hg hI hmC y).mpr ⟨hyV, hym⟩
    cases d
    · simp only [SpanningForestState.mergeChunksDirected, Bool.false_eq_true, ite_false] at hM ⊢
      obtain ⟨x, hx, hxy⟩ := ((hI.up c hc y).mp hy).1
      obtain ⟨u, v, -, -, -, hI2, -, hslot, hres, hch, hsc, hsi, -, hnt⟩ :=
        mergeChunks_spec (st := { st with rngState := r, cost := k }) hg hI1 hmC hc hmc ⟨y, x, hyM, hx, hxy⟩
      have hMc : M = c := hM.symm.trans hres
      subst hMc
      refine ⟨rfl, hmC, hI2, fun z hz => ?_, hch, hsc, hsi, hnt⟩
      rw [hslot z hz]
      show (if maskHas (st.info m).transactions z = true then M else st.slot z) = _
      have := ldMemIff hg hI hmC z
      by_cases hzm : st.slot z = m
      · rw [ite_eq_left (this.mpr ⟨hz, hzm⟩), ite_eq_left hzm]
      · rw [ite_eq_right (fun h => hzm (this.mp h).2), ite_eq_right hzm]
    · simp only [SpanningForestState.mergeChunksDirected, ite_true] at hM ⊢
      obtain ⟨x, hx, hxy⟩ := ((hI.down c hc y).mp hy).1
      obtain ⟨u, v, -, -, -, hI2, -, hslot, hres, hch, hsc, hsi, -, hnt⟩ :=
        mergeChunks_spec (st := { st with rngState := r, cost := k }) hg hI1 hc hmC (Ne.symm hmc) ⟨x, y, hx, hyM, hxy⟩
      have hMc : M = m := hM.symm.trans hres
      subst hMc
      refine ⟨rfl, hmC, hI2, fun z hz => ?_, hch, hsc, hsi, hnt⟩
      rw [hslot z hz]
      show (if maskHas (st.info c).transactions z = true then M else st.slot z) = _
      have := ldMemIff hg hI hc z
      by_cases hzm : st.slot z = c
      · rw [ite_eq_left (this.mpr ⟨hz, hzm⟩), ite_eq_left hzm]
      · rw [ite_eq_right (fun h => hzm (this.mp h).2), ite_eq_right hzm]

theorem ldSeq_inv {g : DepGraph} (hg : GraphWF g) (d : Bool) : ∀ (fuel : Nat) (st : SpanningForestState) (c : Nat),
    Inv g st → st.isChunk c → Inv g (st.mergeSequenceAux d c fuel).1
  | 0, st, c, hI, _ => hI
  | fuel + 1, st, c, hI, hc => by
    have hS := ldStep hg hI hc d
    unfold SpanningForestState.mergeSequenceAux
    generalize hR : st.mergeStep d c = R at *
    obtain ⟨st1, res⟩ := R
    cases res with
    | none =>
      obtain ⟨⟨r, k, h⟩, -⟩ := hS.1 rfl
      simp only at h ⊢
      subst h
      exact ldInv_rng hI r k
    | some M =>
      obtain ⟨m, -, hmc, -, -, hM, hmC, hL⟩ := hS.2 M rfl
      refine ldSeq_inv hg d fuel st1 M hL.inv ?_
      rw [hL.chunk]
      cases d
      · simp only [Bool.false_eq_true, ite_false] at hM ⊢; subst hM; exact ⟨hc, Ne.symm hmc⟩
      · simp only [ite_true] at hM ⊢; subst hM; exact ⟨hmC, hmc⟩

theorem loadLinearization_inv {g : DepGraph} {st : SpanningForestState} (hg : GraphWF g) (hI : Inv g st)
    (lin : List Nat) : Inv g (st.loadLinearization lin) := by
  unfold SpanningForestState.loadLinearization
  induction lin generalizing st with
  | nil => exact hI
  | cons x xs ih =>
    rw [List.foldl_cons]
    apply ih
    by_cases hx : maskHas st.txIdxs x = true
    · rw [ite_eq_left hx]
      rw [hI.txIdxs] at hx
      exact ldSeq_inv hg false _ st _ hI (hI.chunk x hx).2.1
    · rw [ite_eq_right hx]; exact hI

theorem ldForIn {β : Type} (P : Nat → β → Prop) (f : Nat → β → Id (ForInStep β)) :
    ∀ (n s : Nat) (b : β), P s b →
    (∀ i b, s ≤ i → i < s + n → P i b → ∃ b', f i b = ForInStep.yield b' ∧ P (i + 1) b') →
    P (s + n) (forIn (m := Id) (List.range' s n) b f)
  | 0, s, b, h0, _ => h0
  | n + 1, s, b, h0, hstep => by
    obtain ⟨b', hb', hP⟩ := hstep s b (Nat.le_refl s) (by omega) h0
    rw [List.range'_succ, List.forIn_cons, hb']
    have := ldForIn P f n (s + 1) b' hP (fun i b h1 h2 h3 => hstep i b (by omega) (by omega) h3)
    rw [show s + 1 + n = s + (n + 1) by omega] at this
    exact this

theorem ldForIn_apply {β γ : Type} (n : Nat) (P : Nat → β → Prop) (f : Nat → β → Id (ForInStep β)) (b : β)
    (G : β → γ) (Q : γ → Prop) (h0 : P 0 b)
    (hstep : ∀ i b, i < n → P i b → ∃ b', f i b = ForInStep.yield b' ∧ P (i + 1) b')
    (hfin : ∀ r, P n r → Q (G r)) : Q (G <$> forIn (m := Id) (List.range' 0 n) b f) := by
  have := ldForIn P f n 0 b h0 (fun i b _ h2 h3 => hstep i b (by omega) h3)
  rw [Nat.zero_add] at this
  exact hfin _ this

def ldC (st : SpanningForestState) : Nat := (maskToList st.chunkIdxs).length

theorem ldC_merge {st st' : SpanningForestState} {t : Nat} (ht : st.isChunk t)
    (h : ∀ s, st'.isChunk s ↔ st.isChunk s ∧ s ≠ t) : ldC st' + 1 = ldC st := by
  unfold ldC
  have hp : (maskToList st.chunkIdxs).Perm (t :: maskToList st'.chunkIdxs) := by
    apply maskToList_perm_of_mem_iff
    · refine List.nodup_cons.mpr ⟨fun hm => ?_, maskToList_nodup _⟩
      rw [mem_maskToList_iff] at hm
      exact ((h t).mp hm).2 rfl
    · intro x
      rw [List.mem_cons, mem_maskToList_iff]
      have := h x
      unfold SpanningForestState.isChunk at this ht
      constructor
      · intro hx
        by_cases hxt : x = t
        · exact Or.inl hxt
        · exact Or.inr (this.mpr ⟨hx, hxt⟩)
      · rintro (rfl | hx)
        · exact ht
        · exact (this.mp hx).1
  rw [hp.length_eq, List.length_cons]

theorem ldNodupLen : ∀ (n : Nat) (L : List Nat), L.Nodup → (∀ x ∈ L, x < n) → L.length ≤ n
  | 0, L, _, h => by
    cases L with
    | nil => exact Nat.le_refl 0
    | cons x _ => exact absurd (h x (List.mem_cons_self ..)) (Nat.not_lt_zero x)
  | n + 1, L, hnd, h => by
    by_cases hn : n ∈ L
    · have h1 := List.length_erase_of_mem hn
      have h2 := ldNodupLen n (L.erase n) (hnd.erase n) (fun x hx => by
        have := (hnd.mem_erase_iff).mp hx
        have := h x this.2
        omega)
      have : 0 < L.length := List.length_pos_of_mem hn
      omega
    · have := ldNodupLen n L hnd (fun x hx => by
        have := h x hx
        have : x ≠ n := fun e => hn (e ▸ hx)
        omega)
      omega

theorem ldC_le {g : DepGraph} {st : SpanningForestState} (hI : Inv g st) : ldC st ≤ st.numTx :=
  ldNodupLen _ _ (maskToList_nodup _) (fun x hx => (hI.chunkSlot x ((mem_maskToList_iff _ _).mp hx)).1)

def mtUp (ib : Bool) (mg s : Nat) : Prop := maskHas mg s = true ∨ ib = false

def mtDown (ib : Bool) (mg s : Nat) : Prop := maskHas mg s = true ∨ ib = true

def MtCov (g : DepGraph) (ib : Bool) (slot : Nat → Nat) (rate : Nat → FeeFrac) (Q : List Nat)
    (mg c : Nat) (pu pd : Prop) : Prop :=
  ∀ x y, redpar g x y → slot x ≠ slot y → feeRateLe (rate x) (rate y) = true →
    (slot y ∈ Q ∧ mtUp ib mg (slot y)) ∨ (slot x ∈ Q ∧ mtDown ib mg (slot x)) ∨
    (slot y = c ∧ pu) ∨ (slot x = c ∧ pd)

def MtBits (st : SpanningForestState) : Prop :=
  ∀ s, maskHas st.suboptimalIdxs s = true → s ∈ st.suboptimalChunks

theorem ldEnq (st : SpanningForestState) (M : Nat) :
    ∃ Q I, st.enqueueSuboptimal M = { st with suboptimalChunks := Q, suboptimalIdxs := I } ∧
      (MtBits st → M ∈ Q) ∧ (∀ s ∈ st.suboptimalChunks, s ∈ Q) ∧ Q.length ≤ st.suboptimalChunks.length + 1 ∧
      (MtBits st → ∀ s, maskHas I s = true → s ∈ Q) := by
  unfold SpanningForestState.enqueueSuboptimal
  by_cases h : maskHas st.suboptimalIdxs M = true
  · refine ⟨st.suboptimalChunks, st.suboptimalIdxs, ?_, fun hb => hb M h, fun s hs => hs, by omega,
      fun hb => hb⟩
    simp [h]
  · refine ⟨st.suboptimalChunks ++ [M], maskSet st.suboptimalIdxs M, ?_, fun _ => by simp,
      fun s hs => by simp [hs], by simp, fun hb s hs => ?_⟩
    · simp [h]
    · rcases (maskHas_maskSet_iff _ _ _).mp hs with h1 | h1
      · simp [hb s h1]
      · simp [h1]

theorem mtMergeCov {g : DepGraph} (hg : GraphWF g) {ib : Bool} {cur cur' : SpanningForestState}
    {t M mg c : Nat} {pu pd : Prop} (hI : Inv g cur) (hL : LdMerged g cur cur' t M)
    (hM : cur.isChunk M) (htM : t ≠ M) (hc : c = t ∨ c = M) (hbits : MtBits cur)
    (hcov : MtCov g ib cur.slot cur.rate cur.suboptimalChunks mg c pu pd) (c' : Nat) :
    ∃ Q I, cur'.enqueueSuboptimal M = { cur' with suboptimalChunks := Q, suboptimalIdxs := I } ∧
      Q.length ≤ cur.suboptimalChunks.length + 1 ∧ (∀ s, maskHas I s = true → s ∈ Q) ∧
      MtCov g ib cur'.slot cur'.rate Q (maskSet mg M) c' False False := by
  have hbits' : MtBits cur' := by
    intro s hs; rw [hL.subI] at hs; rw [hL.subC]; exact hbits s hs
  obtain ⟨Q, I, hE, hMQ, hsub, hlen, hb⟩ := ldEnq cur' M
  refine ⟨Q, I, hE, by rw [← hL.subC]; exact hlen, hb hbits', ?_⟩
  have hMQ := hMQ hbits'
  have hmg : ∀ s, maskHas mg s = true → maskHas (maskSet mg M) s = true :=
    fun s h => (maskHas_maskSet_iff _ _ _).mpr (Or.inl h)
  have hmgM : maskHas (maskSet mg M) M = true := maskHas_maskSet_self _ _
  intro x y hxy hne hle
  have hxV := redpar_parent_inV hg hxy
  have hyV : inV g y := hxy.1
  by_cases hyM : cur'.slot y = M
  · rw [hyM]; exact Or.inl ⟨hMQ, Or.inl hmgM⟩
  by_cases hxM : cur'.slot x = M
  · rw [hxM]; exact Or.inr (Or.inl ⟨hMQ, Or.inl hmgM⟩)
  have hkeep : ∀ z, inV g z → cur'.slot z ≠ M → cur.slot z ≠ t ∧ cur.slot z ≠ M ∧ cur'.slot z = cur.slot z := by
    intro z hz hzM
    rw [hL.slot z hz] at hzM ⊢
    by_cases hzt : cur.slot z = t
    · rw [ite_eq_left hzt] at hzM; exact absurd rfl hzM
    · rw [ite_eq_right hzt] at hzM ⊢; exact ⟨hzt, hzM, rfl⟩
  obtain ⟨hyt, hyM', hys⟩ := hkeep y hyV hyM
  obtain ⟨hxt, hxM', hxs⟩ := hkeep x hxV hxM
  have hrate : ∀ z, inV g z → cur.slot z ≠ t → cur.slot z ≠ M → cur'.slot z = cur.slot z →
      cur'.rate z = cur.rate z := by
    intro z hz hzt hzM hzs
    unfold SpanningForestState.rate
    rw [hzs]
    refine ldFrEq hg hI hL.inv (hI.chunk z hz).2.1 ((hL.chunk _).mpr ⟨(hI.chunk z hz).2.1, hzt⟩) ?_
    intro w hw
    rw [hL.slot w hw]
    by_cases hwt : cur.slot w = t
    · rw [ite_eq_left hwt, hwt]
      exact ⟨fun h => absurd h.symm hzM, fun h => absurd h.symm hzt⟩
    · rw [ite_eq_right hwt]
  rw [hys, hxs] at hne ⊢
  rw [hrate x hxV hxt hxM' hxs, hrate y hyV hyt hyM' hys] at hle
  rcases hcov x y hxy hne hle with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
  · exact Or.inl ⟨hsub _ (hL.subC ▸ h1), h2.elim (fun h => Or.inl (hmg _ h)) Or.inr⟩
  · exact Or.inr (Or.inl ⟨hsub _ (hL.subC ▸ h1), h2.elim (fun h => Or.inl (hmg _ h)) Or.inr⟩)
  · rcases hc with rfl | rfl
    · exact absurd h1 hyt
    · exact absurd h1 hyM'
  · rcases hc with rfl | rfl
    · exact absurd h1 hxt
    · exact absurd h1 hxM'

theorem mtNoneUp {g : DepGraph} (hg : GraphWF g) {ib : Bool} {cur : SpanningForestState} {Q : List Nat}
    {mg c : Nat} {pu pd : Prop} (hI : Inv g cur) (hc : cur.isChunk c)
    (hnone : ∀ m', cur.reachChunk false c m' → mergeOk false (cur.info c).feerate (cur.info m').feerate = false)
    (hcov : MtCov g ib cur.slot cur.rate Q mg c pu pd) : MtCov g ib cur.slot cur.rate Q mg c False pd := by
  intro x y hxy hne hle
  rcases hcov x y hxy hne hle with h | h | ⟨h1, _⟩ | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exfalso
    have hxV := redpar_parent_inV hg hxy
    have hyc : maskHas (cur.info c).transactions y = true := (ldMemIff hg hI hc y).mpr ⟨hxy.1, h1⟩
    have hxn : maskHas (cur.info c).transactions x = false := by
      cases h2 : maskHas (cur.info c).transactions x
      · rfl
      · exact absurd (((ldMemIff hg hI hc x).mp h2).2.trans h1.symm) hne
    have hr : cur.reachChunk false c (cur.slot x) :=
      ⟨(hI.chunk x hxV).2.1, x, (hI.up c hc x).mpr ⟨⟨y, hyc, hxy⟩, hxn⟩, rfl⟩
    have := hnone _ hr
    unfold mergeOk at this
    unfold SpanningForestState.rate at hle
    rw [h1] at hle
    simp only [Bool.false_eq_true, ite_false] at this
    rw [this] at hle
    exact Bool.false_ne_true hle
  · exact Or.inr (Or.inr (Or.inr h))

theorem mtNoneDown {g : DepGraph} (hg : GraphWF g) {ib : Bool} {cur : SpanningForestState} {Q : List Nat}
    {mg c : Nat} {pu pd : Prop} (hI : Inv g cur) (hc : cur.isChunk c)
    (hnone : ∀ m', cur.reachChunk true c m' → mergeOk true (cur.info c).feerate (cur.info m').feerate = false)
    (hcov : MtCov g ib cur.slot cur.rate Q mg c pu pd) : MtCov g ib cur.slot cur.rate Q mg c pu False := by
  intro x y hxy hne hle
  rcases hcov x y hxy hne hle with h | h | h | ⟨h1, _⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exfalso
    have hxV := redpar_parent_inV hg hxy
    have hxc : maskHas (cur.info c).transactions x = true := (ldMemIff hg hI hc x).mpr ⟨hxV, h1⟩
    have hyn : maskHas (cur.info c).transactions y = false := by
      cases h2 : maskHas (cur.info c).transactions y
      · rfl
      · exact absurd (h1.trans ((ldMemIff hg hI hc y).mp h2).2.symm) hne
    have hr : cur.reachChunk true c (cur.slot y) :=
      ⟨(hI.chunk y hxy.1).2.1, y, (hI.down c hc y).mpr ⟨⟨x, hxc, hxy⟩, hyn⟩, rfl⟩
    have := hnone _ hr
    unfold mergeOk at this
    unfold SpanningForestState.rate at hle
    rw [h1] at hle
    simp only [ite_true] at this
    rw [this] at hle
    exact Bool.false_ne_true hle

def MtMain (g : DepGraph) (ib : Bool) (C0 : Nat) (i : Nat) (b : SpanningForestState × Nat × Nat) : Prop :=
  Inv g b.1 ∧ MtBits b.1 ∧ MtCov g ib b.1.slot b.1.rate b.1.suboptimalChunks b.2.1 0 False False ∧
    (b.1.suboptimalChunks = [] ∨ i + b.1.suboptimalChunks.length + ldC b.1 ≤ 2 * C0)

theorem ldLe_of_not_lt {a b : FeeFrac} (h : feeRateLt b a = false) : feeRateLe a b = true := by
  unfold feeRateLt at h
  unfold feeRateLe
  simp only [decide_eq_false_iff_not, Int.not_lt] at h
  exact decide_eq_true h

theorem mtCov_mono {g : DepGraph} {ib : Bool} {slot : Nat → Nat} {rate : Nat → FeeFrac} {Q Q' : List Nat}
    {mg mg' c c' : Nat} {pu pd pu' pd' : Prop}
    (h : MtCov g ib slot rate Q mg c pu pd) (hQ : ∀ s ∈ Q, s ∈ Q') (hmg : ∀ s, maskHas mg s = true → maskHas mg' s = true)
    (hu : c = c' ∨ ¬pu) (hpu : pu → pu') (hd : c = c' ∨ ¬pd) (hpd : pd → pd') :
    MtCov g ib slot rate Q' mg' c' pu' pd' := by
  intro x y hxy hne hle
  rcases h x y hxy hne hle with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨hQ _ h1, h2.elim (fun h => Or.inl (hmg _ h)) Or.inr⟩
  · exact Or.inr (Or.inl ⟨hQ _ h1, h2.elim (fun h => Or.inl (hmg _ h)) Or.inr⟩)
  · rcases hu with rfl | h3
    · exact Or.inr (Or.inr (Or.inl ⟨h1, hpu h2⟩))
    · exact absurd h2 h3
  · rcases hd with rfl | h3
    · exact Or.inr (Or.inr (Or.inr ⟨h1, hpd h2⟩))
    · exact absurd h2 h3

def mtUT (flip : Bool) (j : Nat) : Prop := (1 ≤ j ∧ flip = true) ∨ (2 ≤ j ∧ flip = false)

def mtDT (flip : Bool) (j : Nat) : Prop := (1 ≤ j ∧ flip = false) ∨ (2 ≤ j ∧ flip = true)

def MtInner (g : DepGraph) (ib : Bool) (c mg : Nat) (rest : List Nat) (flip : Bool) (C1 : Nat) (j : Nat)
    (b : SpanningForestState × Nat × Bool) : Prop :=
  Inv g b.1 ∧ MtBits b.1 ∧
  (b.2.2 = false → b.2.1 = mg ∧ b.1.isChunk c ∧ b.1.suboptimalChunks = rest ∧ ldC b.1 = C1 ∧
    MtCov g ib b.1.slot b.1.rate rest mg c (mtUp ib mg c ∧ ¬mtUT flip j) (mtDown ib mg c ∧ ¬mtDT flip j)) ∧
  (b.2.2 = true → MtCov g ib b.1.slot b.1.rate b.1.suboptimalChunks b.2.1 0 False False ∧
    b.1.suboptimalChunks.length ≤ rest.length + 1 ∧ ldC b.1 + 1 = C1)

theorem mtBit1 (ib : Bool) (mg c : Nat) :
    ((if maskHas mg c = true then 3 else (if ib = true then 1 else 0) + 1) &&& 1 != 0) = true ↔ mtUp ib mg c := by
  unfold mtUp
  cases maskHas mg c <;> cases ib <;> decide

theorem mtBit2 (ib : Bool) (mg c : Nat) :
    ((if maskHas mg c = true then 3 else (if ib = true then 1 else 0) + 1) &&& 2 != 0) = true ↔ mtDown ib mg c := by
  unfold mtDown
  cases maskHas mg c <;> cases ib <;> decide

theorem mtAttempt {g : DepGraph} (hg : GraphWF g) {ib : Bool} {cur : SpanningForestState} {c mg C1 : Nat}
    {rest : List Nat} {pu pd : Prop} (d : Bool) (hIc : Inv g cur) (hBc : MtBits cur) (hcC : cur.isChunk c)
    (hcq : cur.suboptimalChunks = rest) (hcC1 : ldC cur = C1)
    (hcv : MtCov g ib cur.slot cur.rate rest mg c pu pd) :
    ((cur.mergeStep d c).2 = none → Inv g (cur.mergeStep d c).1 ∧ MtBits (cur.mergeStep d c).1 ∧
      (cur.mergeStep d c).1.isChunk c ∧ (cur.mergeStep d c).1.suboptimalChunks = rest ∧
      ldC (cur.mergeStep d c).1 = C1 ∧
      MtCov g ib (cur.mergeStep d c).1.slot (cur.mergeStep d c).1.rate rest mg c (d = true ∧ pu)
        (d = false ∧ pd)) ∧
    (∀ M, (cur.mergeStep d c).2 = some M →
      Inv g ((cur.mergeStep d c).1.enqueueSuboptimal M) ∧ MtBits ((cur.mergeStep d c).1.enqueueSuboptimal M) ∧
      MtCov g ib ((cur.mergeStep d c).1.enqueueSuboptimal M).slot ((cur.mergeStep d c).1.enqueueSuboptimal M).rate
        ((cur.mergeStep d c).1.enqueueSuboptimal M).suboptimalChunks (maskSet mg M) 0 False False ∧
      ((cur.mergeStep d c).1.enqueueSuboptimal M).suboptimalChunks.length ≤ rest.length + 1 ∧
      ldC ((cur.mergeStep d c).1.enqueueSuboptimal M) + 1 = C1) := by
  have hS := ldStep hg hIc hcC d
  generalize cur.mergeStep d c = R at hS ⊢
  obtain ⟨cur1, res⟩ := R
  refine ⟨fun hn => ?_, fun M hM => ?_⟩
  · obtain ⟨⟨r, k, he⟩, hno⟩ := hS.1 hn
    simp only at he ⊢
    subst he
    refine ⟨ldInv_rng hIc r k, hBc, hcC, hcq, hcC1, ?_⟩
    cases d
    · have := mtNoneUp hg hIc hcC hno hcv
      exact mtCov_mono this (fun s h => h) (fun s h => h) (Or.inr id) (fun h => h.elim) (Or.inl rfl)
        (fun h => ⟨rfl, h⟩)
    · have := mtNoneDown hg hIc hcC hno hcv
      exact mtCov_mono this (fun s h => h) (fun s h => h) (Or.inl rfl) (fun h => ⟨rfl, h⟩) (Or.inr id)
        (fun h => h.elim)
  · obtain ⟨m, -, hmc, -, -, hMe, hmC, hL⟩ := hS.2 M hM
    simp only at hL ⊢
    rw [← hcq] at hcv
    cases d
    · simp only [Bool.false_eq_true, ite_false] at hMe hL
      subst hMe
      obtain ⟨Q, I, hE, hlen, hb, hcov'⟩ := mtMergeCov hg hIc hL hcC hmc (Or.inr rfl) hBc hcv 0
      rw [hE]
      refine ⟨ldInv_congr hL.inv rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl, hb, hcov', ?_, ?_⟩
      · show Q.length ≤ rest.length + 1
        rw [← hcq]; exact hlen
      · show ldC cur1 + 1 = C1
        rw [← hcC1]; exact ldC_merge hmC hL.chunk
    · simp only [ite_true] at hMe hL
      subst hMe
      obtain ⟨Q, I, hE, hlen, hb, hcov'⟩ := mtMergeCov hg hIc hL hmC (Ne.symm hmc) (Or.inl rfl) hBc hcv 0
      rw [hE]
      refine ⟨ldInv_congr hL.inv rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl, hb, hcov', ?_, ?_⟩
      · show Q.length ≤ rest.length + 1
        rw [← hcq]; exact hlen
      · show ldC cur1 + 1 = C1
        rw [← hcC1]; exact ldC_merge hcC hL.chunk

theorem makeTopological_spec {g : DepGraph} {st : SpanningForestState} (hg : GraphWF g) (hI : Inv g st) :
    Inv g st.makeTopological ∧ StrictTopo g st.makeTopological := by
  have hQ0 := shuffleList_perm (maskToList st.chunkIdxs) (randBool st.rngState).2
  have hC0 := ldC_le hI
  simp only [SpanningForestState.makeTopological, Id.run, bind_pure_comp,
    Std.Legacy.Range.forIn_eq_forIn_range', si_range_size]
  generalize (randBool st.rngState).1 = ib
  refine ldForIn_apply _ (MtMain g ib (ldC st)) _ _ _ (fun r => Inv g r ∧ StrictTopo g r) ?_ ?_ ?_
  · refine ⟨ldInv_congr hI rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl, ?_, ?_, Or.inr ?_⟩
    · intro s hs
      exact hQ0.symm.mem_iff.mp ((mem_maskToList_iff _ _).mpr hs)
    · intro x y hxy _ _
      have hx := (hI.chunk x (redpar_parent_inV hg hxy)).2.1
      have hy := (hI.chunk y hxy.1).2.1
      cases ib
      · exact Or.inl ⟨hQ0.symm.mem_iff.mp ((mem_maskToList_iff _ _).mpr hy), Or.inr rfl⟩
      · exact Or.inr (Or.inl ⟨hQ0.symm.mem_iff.mp ((mem_maskToList_iff _ _).mpr hx), Or.inr rfl⟩)
    · show 0 + (shuffleList (maskToList st.chunkIdxs) (randBool st.rngState).2).1.length + ldC st ≤ 2 * ldC st
      rw [hQ0.length_eq]
      unfold ldC
      omega
  · intro i b _ hP
    obtain ⟨b1, mg, steps⟩ := b
    obtain ⟨hI1, hB1, hcov1, hlen1⟩ := hP
    simp only at hI1 hB1 hcov1 hlen1
    generalize hq : b1.suboptimalChunks = q at hcov1 hlen1
    cases q with
    | nil =>
      refine ⟨(b1, mg, steps), ?_, hI1, hB1, ?_, Or.inl hq⟩
      · simp only; rfl
      · rw [hq]; exact hcov1
    | cons c rest =>
      have hlen1 : i + (rest.length + 1) + ldC b1 ≤ 2 * ldC st := by
        rcases hlen1 with h | h
        · exact absurd h (List.cons_ne_nil _ _)
        · simpa using h
      have hB1' : ∀ s, maskHas (maskReset b1.suboptimalIdxs c) s = true → s ∈ rest := by
        intro s hs
        rw [maskHas_maskReset_iff] at hs
        have := hB1 s hs.1
        rw [hq] at this
        rcases List.mem_cons.mp this with h | h
        · exact absurd h.symm hs.2
        · exact h
      simp only
      by_cases hcc : maskHas b1.chunkIdxs c = true
      · rw [ite_eq_left hcc]
        generalize (randBool b1.rngState).fst = flip
        refine ldForIn_apply 2 (MtInner g ib c mg rest flip (ldC b1)) _ _ _
          (fun r => ∃ b', r = ForInStep.yield b' ∧ MtMain g ib (ldC st) (i + 1) b') ?_ ?_ ?_
        · refine ⟨ldInv_congr hI1 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl, hB1', fun _ =>
            ⟨rfl, hcc, rfl, rfl, ?_⟩, fun h => absurd h Bool.false_ne_true⟩
          intro x y hxy hne hle
          rcases hcov1 x y hxy hne hle with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩
          · rcases List.mem_cons.mp h1 with h | h
            · exact Or.inr (Or.inr (Or.inl ⟨h, h ▸ h2, by unfold mtUT; omega⟩))
            · exact Or.inl ⟨h, h2⟩
          · rcases List.mem_cons.mp h1 with h | h
            · exact Or.inr (Or.inr (Or.inr ⟨h, h ▸ h2, by unfold mtDT; omega⟩))
            · exact Or.inr (Or.inl ⟨h, h2⟩)
          · exact h2.elim
          · exact h2.elim
        · intro j b hj hP
          obtain ⟨cur, mg', dm⟩ := b
          obtain ⟨hIc, hBc, hF, hT⟩ := hP
          cases dm
          · obtain ⟨hmg, hcC, hcq, hcC1, hcv⟩ := hF rfl
            simp only at hmg hcC hcq hcC1 hcv hIc hBc
            subst hmg
            have e01 : (0 == 1) = false := rfl
            have e10 : (1 == 0) = false := rfl
            rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl <;> cases flip
            all_goals simp only [Bool.not_false, Bool.not_true, ite_true, Bool.and_true, Bool.and_false,
              Bool.or_false, Bool.or_true,
              Bool.false_eq_true, beq_self_eq_true, e01, e10]
            · have hA := mtAttempt hg true hIc hBc hcC hcq hcC1 hcv
              by_cases hal : mtDown ib mg' c
              · rw [ite_eq_left ((mtBit2 ib mg' c).mpr hal)]
                generalize cur.mergeStep true c = R at hA ⊢
                obtain ⟨cur1, res⟩ := R
                cases res with
                | none =>
                  obtain ⟨hI2, hB2, hC2, hq2, hl2, hcv2⟩ := hA.1 rfl
                  refine ⟨_, rfl, hI2, hB2, fun _ => ⟨rfl, hC2, hq2, hl2, ?_⟩, fun h => Bool.noConfusion h⟩
                  exact mtCov_mono hcv2 (fun s h => h) (fun s h => h) (Or.inl rfl) (fun h => ⟨h.2.1, (by unfold mtUT; decide : ¬mtUT false 0 → ¬mtUT false (0 + 1)) h.2.2⟩) (Or.inl rfl)
                    (fun h => absurd h.1 (by decide))
                | some M =>
                  obtain ⟨hI2, hB2, hcv2, hl2, hc2⟩ := hA.2 M rfl
                  exact ⟨_, rfl, hI2, hB2, fun h => Bool.noConfusion h, fun _ => ⟨hcv2, hl2, hc2⟩⟩
              · rw [ite_eq_right (fun h => hal ((mtBit2 ib mg' c).mp h))]
                refine ⟨_, rfl, hIc, hBc, fun _ => ⟨rfl, hcC, hcq, hcC1, ?_⟩, fun h => Bool.noConfusion h⟩
                exact mtCov_mono hcv (fun s h => h) (fun s h => h) (Or.inl rfl) (fun h => ⟨h.1, (by unfold mtUT; decide : ¬mtUT false 0 → ¬mtUT false (0 + 1)) h.2⟩) (Or.inl rfl)
                  (fun h => absurd h.1 hal)
            · have hA := mtAttempt hg false hIc hBc hcC hcq hcC1 hcv
              by_cases hal : mtUp ib mg' c
              · rw [ite_eq_left ((mtBit1 ib mg' c).mpr hal)]
                generalize cur.mergeStep false c = R at hA ⊢
                obtain ⟨cur1, res⟩ := R
                cases res with
                | none =>
                  obtain ⟨hI2, hB2, hC2, hq2, hl2, hcv2⟩ := hA.1 rfl
                  refine ⟨_, rfl, hI2, hB2, fun _ => ⟨rfl, hC2, hq2, hl2, ?_⟩, fun h => Bool.noConfusion h⟩
                  exact mtCov_mono hcv2 (fun s h => h) (fun s h => h) (Or.inl rfl) (fun h => absurd h.1 (by decide)) (Or.inl rfl)
                    (fun h => ⟨h.2.1, (by unfold mtDT; decide : ¬mtDT true 0 → ¬mtDT true (0 + 1)) h.2.2⟩)
                | some M =>
                  obtain ⟨hI2, hB2, hcv2, hl2, hc2⟩ := hA.2 M rfl
                  exact ⟨_, rfl, hI2, hB2, fun h => Bool.noConfusion h, fun _ => ⟨hcv2, hl2, hc2⟩⟩
              · rw [ite_eq_right (fun h => hal ((mtBit1 ib mg' c).mp h))]
                refine ⟨_, rfl, hIc, hBc, fun _ => ⟨rfl, hcC, hcq, hcC1, ?_⟩, fun h => Bool.noConfusion h⟩
                exact mtCov_mono hcv (fun s h => h) (fun s h => h) (Or.inl rfl) (fun h => absurd h.1 hal) (Or.inl rfl)
                  (fun h => ⟨h.1, (by unfold mtDT; decide : ¬mtDT true 0 → ¬mtDT true (0 + 1)) h.2⟩)
            · have hA := mtAttempt hg false hIc hBc hcC hcq hcC1 hcv
              by_cases hal : mtUp ib mg' c
              · rw [ite_eq_left ((mtBit1 ib mg' c).mpr hal)]
                generalize cur.mergeStep false c = R at hA ⊢
                obtain ⟨cur1, res⟩ := R
                cases res with
                | none =>
                  obtain ⟨hI2, hB2, hC2, hq2, hl2, hcv2⟩ := hA.1 rfl
                  refine ⟨_, rfl, hI2, hB2, fun _ => ⟨rfl, hC2, hq2, hl2, ?_⟩, fun h => Bool.noConfusion h⟩
                  exact mtCov_mono hcv2 (fun s h => h) (fun s h => h) (Or.inl rfl) (fun h => absurd h.1 (by decide)) (Or.inl rfl)
                    (fun h => ⟨h.2.1, (by unfold mtDT; decide : ¬mtDT false 1 → ¬mtDT false (1 + 1)) h.2.2⟩)
                | some M =>
                  obtain ⟨hI2, hB2, hcv2, hl2, hc2⟩ := hA.2 M rfl
                  exact ⟨_, rfl, hI2, hB2, fun h => Bool.noConfusion h, fun _ => ⟨hcv2, hl2, hc2⟩⟩
              · rw [ite_eq_right (fun h => hal ((mtBit1 ib mg' c).mp h))]
                refine ⟨_, rfl, hIc, hBc, fun _ => ⟨rfl, hcC, hcq, hcC1, ?_⟩, fun h => Bool.noConfusion h⟩
                exact mtCov_mono hcv (fun s h => h) (fun s h => h) (Or.inl rfl) (fun h => absurd h.1 hal) (Or.inl rfl)
                  (fun h => ⟨h.1, (by unfold mtDT; decide : ¬mtDT false 1 → ¬mtDT false (1 + 1)) h.2⟩)
            · have hA := mtAttempt hg true hIc hBc hcC hcq hcC1 hcv
              by_cases hal : mtDown ib mg' c
              · rw [ite_eq_left ((mtBit2 ib mg' c).mpr hal)]
                generalize cur.mergeStep true c = R at hA ⊢
                obtain ⟨cur1, res⟩ := R
                cases res with
                | none =>
                  obtain ⟨hI2, hB2, hC2, hq2, hl2, hcv2⟩ := hA.1 rfl
                  refine ⟨_, rfl, hI2, hB2, fun _ => ⟨rfl, hC2, hq2, hl2, ?_⟩, fun h => Bool.noConfusion h⟩
                  exact mtCov_mono hcv2 (fun s h => h) (fun s h => h) (Or.inl rfl) (fun h => ⟨h.2.1, (by unfold mtUT; decide : ¬mtUT true 1 → ¬mtUT true (1 + 1)) h.2.2⟩) (Or.inl rfl)
                    (fun h => absurd h.1 (by decide))
                | some M =>
                  obtain ⟨hI2, hB2, hcv2, hl2, hc2⟩ := hA.2 M rfl
                  exact ⟨_, rfl, hI2, hB2, fun h => Bool.noConfusion h, fun _ => ⟨hcv2, hl2, hc2⟩⟩
              · rw [ite_eq_right (fun h => hal ((mtBit2 ib mg' c).mp h))]
                refine ⟨_, rfl, hIc, hBc, fun _ => ⟨rfl, hcC, hcq, hcC1, ?_⟩, fun h => Bool.noConfusion h⟩
                exact mtCov_mono hcv (fun s h => h) (fun s h => h) (Or.inl rfl) (fun h => ⟨h.1, (by unfold mtUT; decide : ¬mtUT true 1 → ¬mtUT true (1 + 1)) h.2⟩) (Or.inl rfl)
                  (fun h => absurd h.1 hal)
          · refine ⟨_, ?_, hIc, hBc, fun h => Bool.noConfusion h, hT⟩
            simp only [Bool.not_true, Bool.false_eq_true, ite_false]
            rfl
        · intro r ⟨hIr, hBr, hF, hT⟩
          refine ⟨(r.1, r.2.1, steps + 1), rfl, hIr, hBr, ?_⟩
          cases hdm : r.2.2
          · obtain ⟨hmg, -, hrq, hrc, hcv⟩ := hF hdm
            have nu : ¬(mtUp ib mg c ∧ ¬mtUT flip 2) := by
              rintro ⟨_, h⟩; exact h (by unfold mtUT; cases flip <;> simp)
            have nd : ¬(mtDown ib mg c ∧ ¬mtDT flip 2) := by
              rintro ⟨_, h⟩; exact h (by unfold mtDT; cases flip <;> simp)
            refine ⟨mtCov_mono hcv (fun s hs => hrq ▸ hs) (fun s h => hmg ▸ h) (Or.inr nu) nu (Or.inr nd) nd, ?_⟩
            · show r.1.suboptimalChunks = [] ∨ i + 1 + r.1.suboptimalChunks.length + ldC r.1 ≤ 2 * ldC st
              rw [hrq, hrc]; omega
          · obtain ⟨hcv, hl, hc⟩ := hT hdm
            refine ⟨hcv, ?_⟩
            show r.1.suboptimalChunks = [] ∨ i + 1 + r.1.suboptimalChunks.length + ldC r.1 ≤ 2 * ldC st
            omega
      · rw [ite_eq_right hcc]
        refine ⟨_, rfl, ldInv_congr hI1 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl, hB1', ?_, ?_⟩
        · intro x y hxy hne hle
          have hy := (hI1.chunk y hxy.1).2.1
          rcases hcov1 x y hxy hne hle with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩
          · rcases List.mem_cons.mp h1 with h | h
            · exact absurd (h ▸ hy) hcc
            · exact Or.inl ⟨h, h2⟩
          · have hx := (hI1.chunk x (redpar_parent_inV hg hxy)).2.1
            rcases List.mem_cons.mp h1 with h | h
            · exact absurd (h ▸ hx) hcc
            · exact Or.inr (Or.inl ⟨h, h2⟩)
          · exact h2.elim
          · exact h2.elim
        · show rest = [] ∨ i + 1 + rest.length + ldC b1 ≤ 2 * ldC st
          omega
  · intro r ⟨hI', _, hcov, hlen⟩
    refine ⟨ldInv_congr hI' rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl, ?_⟩
    have hQe : r.1.suboptimalChunks = [] := by
      rcases hlen with h | h
      · exact h
      · exfalso
        have := Nat.zero_le (4 * st.numTx * st.numTx)
        generalize 4 * st.numTx * st.numTx = K at h this
        omega
    intro x y hxy hne
    cases hlt : feeRateLt (r.1.rate y) (r.1.rate x)
    · exfalso
      rcases hcov x y hxy hne (ldLe_of_not_lt hlt) with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h1⟩ | ⟨_, h1⟩
      · rw [hQe] at h1; exact List.not_mem_nil h1
      · rw [hQe] at h1; exact List.not_mem_nil h1
      · exact h1
      · exact h1
    · exact hlt

def ldV (p q : Int) (F : FeeFrac) : Int := F.fee * q - p * F.size

theorem ldV_add (p q : Int) (a b : FeeFrac) : ldV p q (FeeFrac.add a b) = ldV p q a + ldV p q b := by
  simp only [ldV, FeeFrac.add, Int.add_mul, Int.mul_add]
  omega

theorem ldV_pos_of_le {a b : FeeFrac} (ha : 0 < a.size) (hb : 0 < b.size) {p q : Int} (hq : 0 < q)
    (hab : feeRateLe a b = true) (hv : 0 < ldV p q a) : 0 < ldV p q b := by
  unfold feeRateLe at hab
  have h1 := of_decide_eq_true hab
  unfold ldV at hv ⊢
  have h2 : a.fee * b.size * q ≤ b.fee * a.size * q := Int.mul_le_mul_of_nonneg_right h1 (Int.le_of_lt hq)
  have h3 : p * a.size * b.size < a.fee * q * b.size := Int.mul_lt_mul_of_pos_right (by omega) hb
  have c1 : a.fee * q * b.size = a.fee * b.size * q := by
    rw [Int.mul_assoc, Int.mul_comm q b.size, ← Int.mul_assoc]
  have c2 : b.fee * a.size * q = b.fee * q * a.size := by
    rw [Int.mul_assoc, Int.mul_comm a.size q, ← Int.mul_assoc]
  have c3 : p * a.size * b.size = p * b.size * a.size := by
    rw [Int.mul_assoc, Int.mul_comm a.size b.size, ← Int.mul_assoc]
  have h4 : p * b.size * a.size < b.fee * q * a.size := by omega
  have := int_mul_lt_of_pos ha h4
  omega

theorem ldV_nonpos_of_le {a b : FeeFrac} (ha : 0 < a.size) (hb : 0 < b.size) {p q : Int} (hq : 0 < q)
    (hab : feeRateLe a b = true) (hv : ldV p q b ≤ 0) : ldV p q a ≤ 0 := by
  by_cases h : 0 < ldV p q a
  · have := ldV_pos_of_le ha hb hq hab h; omega
  · omega

theorem ldAbsorb : ∀ (hs : List (List FeeFrac)) (G : List FeeFrac), ∃ hs' : List (List FeeFrac),
    Common.ChunkLinearize.absorbChunk (sumFeeFrac G) (hs.map sumFeeFrac) = hs'.map sumFeeFrac ∧
    hs'.reverse.flatten = hs.reverse.flatten ++ G
  | [], G => ⟨[G], by simp [Common.ChunkLinearize.absorbChunk]⟩
  | h :: hs0, G => by
    simp only [List.map_cons, Common.ChunkLinearize.absorbChunk]
    by_cases hlt : feeRateLt (sumFeeFrac h) (sumFeeFrac G) = true
    · rw [ite_eq_left hlt, ← sumFeeFrac_append]
      obtain ⟨hs', h1, h2⟩ := ldAbsorb hs0 (h ++ G)
      refine ⟨hs', h1, ?_⟩
      rw [h2]
      simp [List.reverse_cons, List.flatten_append, List.append_assoc]
    · rw [ite_eq_right hlt]
      refine ⟨G :: h :: hs0, rfl, ?_⟩
      simp [List.reverse_cons, List.flatten_append, List.append_assoc]

theorem ldSumSingle (x : FeeFrac) : sumFeeFrac [x] = x := by
  cases x; simp [sumFeeFrac, FeeFrac.add, FeeFrac.empty]

theorem ldCLRev : ∀ (xs : List FeeFrac) (hs : List (List FeeFrac)), ∃ hs' : List (List FeeFrac),
    Common.ChunkLinearize.chunkListRev xs (hs.map sumFeeFrac) = hs'.map sumFeeFrac ∧
    hs'.reverse.flatten = hs.reverse.flatten ++ xs
  | [], hs => ⟨hs, by simp [Common.ChunkLinearize.chunkListRev]⟩
  | x :: rest, hs => by
    simp only [Common.ChunkLinearize.chunkListRev]
    obtain ⟨hs1, h1, h2⟩ := ldAbsorb hs [x]
    rw [ldSumSingle] at h1
    rw [h1]
    obtain ⟨hs2, h3, h4⟩ := ldCLRev rest hs1
    refine ⟨hs2, h3, ?_⟩
    rw [h4, h2]
    simp

theorem ldCL (xs : List FeeFrac) : ∃ gs : List (List FeeFrac),
    Common.ChunkLinearize.chunkList xs = gs.map sumFeeFrac ∧ gs.flatten = xs := by
  obtain ⟨hs, h1, h2⟩ := ldCLRev xs []
  refine ⟨hs.reverse, ?_, by simpa using h2⟩
  unfold Common.ChunkLinearize.chunkList
  rw [show ([] : List FeeFrac) = ([] : List (List FeeFrac)).map sumFeeFrac from rfl, h1, List.map_reverse]

theorem ldPrefixSum : ∀ (gs : List (List FeeFrac)) (i : Nat), ∃ j, j ≤ gs.flatten.length ∧
    sumFeeFrac ((gs.map sumFeeFrac).take i) = sumFeeFrac (gs.flatten.take j)
  | [], _ => ⟨0, by simp⟩
  | _ :: _, 0 => ⟨0, by simp⟩
  | g :: gs0, i + 1 => by
    obtain ⟨j, hj, h⟩ := ldPrefixSum gs0 i
    refine ⟨g.length + j, by rw [List.flatten_cons, List.length_append]; omega, ?_⟩
    rw [List.map_cons, List.take_succ_cons, List.flatten_cons, List.take_length_add_append,
      sumFeeFrac_append]
    simp only [sumFeeFrac, h]

theorem ldLegPrefix (p q : Int) (hq : 0 < q) : ∀ (cs : List FeeFrac), AllPos cs →
    Common.ChunkLinearize.MonotoneChunks cs → ∃ i, legendreExcess cs p q = ldV p q (sumFeeFrac (cs.take i))
  | [], _, _ => ⟨0, by simp [legendreExcess, ldV, sumFeeFrac, FeeFrac.empty]⟩
  | c :: rest, hpos, hm => by
    have hc : 0 < c.size := hpos c (List.mem_cons_self ..)
    have hrp : AllPos rest := fun y hy => hpos y (List.mem_cons_of_mem _ hy)
    by_cases hv : 0 < ldV p q c
    · have hmr : Common.ChunkLinearize.MonotoneChunks rest := by
        cases rest with
        | nil => trivial
        | cons _ _ => exact hm.2
      obtain ⟨i, hi⟩ := ldLegPrefix p q hq rest hrp hmr
      refine ⟨i + 1, ?_⟩
      rw [List.take_succ_cons]
      simp only [legendreExcess, legendreTerm, sumFeeFrac, ldV_add, hi]
      unfold ldV at hv ⊢
      omega
    · refine ⟨0, ?_⟩
      have hall := Common.ChunkLinearize.monotone_head_ge_all c rest hc hrp hm
      have h0 : legendreExcess rest p q = 0 := legendreExcess_eq_zero_of_nonpos rest p q (fun y hy =>
        ldV_nonpos_of_le (hrp y hy) hc hq (hall y hy) (by omega))
      simp only [legendreExcess, legendreTerm, h0, List.take_zero, sumFeeFrac, ldV, FeeFrac.empty]
      unfold ldV at hv
      omega

theorem ldChunkLinBound (g : DepGraph) (lin : List Nat) (hpos : AllPos (lin.map g.feeRate)) (p q : Int)
    (hq : 0 < q) : ∃ j, j ≤ lin.length ∧
      legendreExcess (chunkLinearization g lin) p q ≤ ldV p q (sumFeeFrac ((lin.take j).map g.feeRate)) := by
  have he : chunkLinearization g lin = Common.ChunkLinearize.chunkList (lin.map g.feeRate) := rfl
  rw [he]
  obtain ⟨gs, h1, h2⟩ := ldCL (lin.map g.feeRate)
  obtain ⟨i, hi⟩ := ldLegPrefix p q hq _ (Common.ChunkLinearize.chunkList_allPos _ hpos)
    (Common.ChunkLinearize.chunkList_monotone _)
  obtain ⟨j, hj, hs⟩ := ldPrefixSum gs i
  rw [h1] at hi ⊢
  rw [hi, hs, h2]
  refine ⟨j, ?_, by rw [List.map_take]; exact Int.le_refl _⟩
  rw [h2, List.length_map] at hj
  exact hj

theorem ldLtLe {a b c : FeeFrac} (ha : 0 < a.size) (hb : 0 < b.size) (hc : 0 < c.size)
    (hab : feeRateLt a b = true) (hbc : feeRateLe b c = true) : feeRateLt a c = true := by
  simp only [feeRateLt, feeRateLe, decide_eq_true_eq] at hab hbc ⊢
  have h1 : a.fee * b.size * c.size < b.fee * a.size * c.size :=
    Int.mul_lt_mul_of_pos_right hab hc
  have h2 : b.fee * c.size * a.size ≤ c.fee * b.size * a.size :=
    Int.mul_le_mul_of_nonneg_right hbc (by omega)
  have hmid : b.fee * a.size * c.size = b.fee * c.size * a.size := by
    rw [Int.mul_assoc, Int.mul_comm a.size c.size, ← Int.mul_assoc]
  have hl : a.fee * b.size * c.size = (a.fee * c.size) * b.size := by
    rw [Int.mul_assoc, Int.mul_comm b.size c.size, ← Int.mul_assoc]
  have hr : c.fee * b.size * a.size = (c.fee * a.size) * b.size := by
    rw [Int.mul_assoc, Int.mul_comm b.size a.size, ← Int.mul_assoc]
  exact int_mul_lt_of_pos hb (by omega)

theorem ldLeLt {a b c : FeeFrac} (ha : 0 < a.size) (hb : 0 < b.size) (hc : 0 < c.size)
    (hab : feeRateLe a b = true) (hbc : feeRateLt b c = true) : feeRateLt a c = true := by
  simp only [feeRateLt, feeRateLe, decide_eq_true_eq] at hab hbc ⊢
  have h1 : a.fee * b.size * c.size ≤ b.fee * a.size * c.size :=
    Int.mul_le_mul_of_nonneg_right hab (by omega)
  have h2 : b.fee * c.size * a.size < c.fee * b.size * a.size :=
    Int.mul_lt_mul_of_pos_right hbc ha
  have hmid : b.fee * a.size * c.size = b.fee * c.size * a.size := by
    rw [Int.mul_assoc, Int.mul_comm a.size c.size, ← Int.mul_assoc]
  have hl : a.fee * b.size * c.size = (a.fee * c.size) * b.size := by
    rw [Int.mul_assoc, Int.mul_comm b.size c.size, ← Int.mul_assoc]
  have hr : c.fee * b.size * a.size = (c.fee * a.size) * b.size := by
    rw [Int.mul_assoc, Int.mul_comm b.size a.size, ← Int.mul_assoc]
  exact int_mul_lt_of_pos hb (by omega)

theorem ldLe_of_lt {a b : FeeFrac} (h : feeRateLt a b = true) : feeRateLe a b = true := by
  simp only [feeRateLt, feeRateLe, decide_eq_true_eq] at h ⊢
  omega

theorem ldLt_of_not_le {a b : FeeFrac} (h : feeRateLe a b = false) : feeRateLt b a = true := by
  simp only [feeRateLt, feeRateLe, decide_eq_true_eq, decide_eq_false_iff_not] at h ⊢
  omega

theorem ldLt_add {a b c : FeeFrac} (hab : feeRateLt a b = true) (hac : feeRateLt a c = true) :
    feeRateLt a (FeeFrac.add b c) = true := by
  unfold feeRateLt at hab hac ⊢
  have h1 := of_decide_eq_true hab
  have h2 := of_decide_eq_true hac
  apply decide_eq_true
  show a.fee * (b.size + c.size) < (b.fee + c.fee) * a.size
  rw [Int.mul_add, Int.add_mul]
  omega

theorem ldPos {g : DepGraph} {st : SpanningForestState} (hg : GraphWF g) (hI : Inv g st) {s : Nat}
    (hs : st.isChunk s) : 0 < (st.info s).feerate.size := by
  rw [ldFee hI hs]
  unfold maskFee
  obtain ⟨_, x, hx, rfl⟩ := hI.chunkSlot s hs
  apply Common.ChunkLinearize.allPos_sum_pos
  · intro c hc
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hc
    rw [mem_maskToList_iff] at hy
    exact hg.valid.posSize y (hI.chunk_mem_slot hg hs hy).1
  · intro he
    have hm : x ∈ maskToList (st.info (st.slot x)).transactions :=
      (mem_maskToList_iff _ _).mpr ((ldMemIff hg hI hs x).mpr ⟨hx, rfl⟩)
    rw [List.map_eq_nil_iff] at he
    rw [he] at hm
    exact List.not_mem_nil hm

theorem ldSingleFr {g : DepGraph} {st : SpanningForestState} (hg : GraphWF g) (hI : Inv g st) {u : Nat}
    (hu : inV g u) (hs : ∀ y, inV g y → st.slot y = st.slot u → y = u) :
    (st.info (st.slot u)).feerate = g.feeRate u := by
  have hc := (hI.chunk u hu).2.1
  rw [ldFee hI hc, ← maskFee_single g u]
  congr 1
  apply mask_ext_iff
  intro y
  rw [ldMemIff hg hI hc, maskHas_one_shift_iff]
  constructor
  · rintro ⟨hy, h⟩; exact (hs y hy h).symm
  · rintro rfl; exact ⟨hu, rfl⟩

theorem ldAddComm (a b : FeeFrac) : FeeFrac.add a b = FeeFrac.add b a := by
  simp only [FeeFrac.add, FeeFrac.mk.injEq]; omega

theorem ldAddAssoc (a b c : FeeFrac) : FeeFrac.add (FeeFrac.add a b) c = FeeFrac.add a (FeeFrac.add b c) := by
  simp only [FeeFrac.add, FeeFrac.mk.injEq]; omega

structure LdCtx (g : DepGraph) (oldLin : List Nat) : Prop where
  nd : oldLin.Nodup
  all : ∀ x, inV g x ↔ x ∈ oldLin
  topo : ∀ pre x suf, oldLin = pre ++ x :: suf → ∀ a, maskHas (g.ancestors x) a = true → a = x ∨ a ∈ pre

theorem LdCtx.par {g : DepGraph} {oldLin : List Nat} (hg : GraphWF g) (hc : LdCtx g oldLin) {pre rest : List Nat}
    (hs : oldLin = pre ++ rest) {x y : Nat} (hxy : redpar g x y) (hy : y ∈ pre) : x ∈ pre := by
  obtain ⟨A, B, rfl⟩ := List.append_of_mem hy
  have := hc.topo A y (B ++ rest) (by rw [hs]; simp) x (redpar_anc hg hxy)
  rcases this with h | h
  · exact absurd h (redpar_ne hg hxy)
  · exact List.mem_append_left _ h

theorem LdCtx.par2 {g : DepGraph} {oldLin : List Nat} (hg : GraphWF g) (hc : LdCtx g oldLin) {pre rest : List Nat}
    {t : Nat} (hs : oldLin = pre ++ t :: rest) {x y : Nat} (hxy : redpar g x y) (hy : y ∈ pre ∨ y = t) :
    x ∈ pre := by
  rcases hy with hy | rfl
  · exact hc.par hg hs hxy hy
  · rcases hc.topo pre y rest hs x (redpar_anc hg hxy) with h | h
    · exact absurd h (redpar_ne hg hxy)
    · exact h

theorem LdCtx.disj {g : DepGraph} {oldLin : List Nat} (hc : LdCtx g oldLin) {pre rest : List Nat}
    {t : Nat} (hs : oldLin = pre ++ t :: rest) :
    t ∉ pre ∧ t ∉ rest ∧ ∀ x ∈ pre, x ∉ rest := by
  have hnd := hc.nd
  rw [hs, List.nodup_append, List.nodup_cons] at hnd
  obtain ⟨_, ⟨htr, _⟩, hd⟩ := hnd
  refine ⟨fun h => hd t h t (List.mem_cons_self ..) rfl, htr, fun x hx hr => hd x hx x
    (List.mem_cons_of_mem _ hr) rfl⟩

structure LdO (g : DepGraph) (pre rest : List Nat) (st : SpanningForestState) : Prop where
  inv : Inv g st
  sing : ∀ u ∈ rest, ∀ y, inV g y → st.slot y = st.slot u → y = u
  topo : ∀ x y, redpar g x y → st.slot x ≠ st.slot y → x ∈ pre → y ∈ pre →
    feeRateLt (st.rate y) (st.rate x) = true
  pc : ∃ PC : List Nat, (maskToList st.chunkIdxs).Perm (PC ++ rest.map st.slot) ∧
    (∀ s ∈ PC, ∀ y, inV g y → st.slot y = s → y ∈ pre) ∧
    sumFeeFrac (PC.map (fun s => (st.info s).feerate)) = sumFeeFrac (pre.map g.feeRate) ∧
    ∀ p q : Int, 0 < q → ∀ j, j ≤ pre.length →
      ldV p q (sumFeeFrac ((pre.take j).map g.feeRate)) ≤
        legendreExcess (PC.map (fun s => (st.info s).feerate)) p q

structure LdI (g : DepGraph) (pre : List Nat) (t : Nat) (rest : List Nat) (C : Nat) (LE0 : Int → Int → Int)
    (st : SpanningForestState) (PC : List Nat) (lastD : Option FeeFrac) (fuel : Nat) : Prop where
  inv : Inv g st
  sing : ∀ u ∈ rest, ∀ y, inV g y → st.slot y = st.slot u → y = u
  cC : st.isChunk C
  cMem : ∀ y, inV g y → st.slot y = C → y ∈ pre ∨ y = t
  tC : st.slot t = C
  perm : (maskToList st.chunkIdxs).Perm (C :: PC ++ rest.map st.slot)
  pcMem : ∀ s ∈ PC, ∀ y, inV g y → st.slot y = s → y ∈ pre
  sum : FeeFrac.add (sumFeeFrac (PC.map (fun s => (st.info s).feerate))) (st.info C).feerate =
    sumFeeFrac ((pre ++ [t]).map g.feeRate)
  u0 : ∀ x y, redpar g x y → st.slot x ≠ st.slot y → st.slot x ≠ C → st.slot y ≠ C → x ∈ pre → y ∈ pre →
    feeRateLt (st.rate y) (st.rate x) = true
  u4 : ∀ x y, redpar g x y → st.slot x = C → st.slot y ≠ C → y ∈ pre →
    feeRateLt (st.rate y) (st.info C).feerate = true
  u1 : ∀ x y x' y', redpar g x y → st.slot x = C → st.slot y ≠ C → y ∈ pre → redpar g x' y' →
    st.slot y' = C → st.slot x' ≠ C → feeRateLt (st.rate y) (st.rate x') = true
  u2 : ∀ ld, lastD = some ld → ∀ x' y', redpar g x' y' → st.slot y' = C → st.slot x' ≠ C →
    feeRateLe ld (st.rate x') = true
  ldPos : ∀ ld, lastD = some ld → 0 < ld.size
  le0 : ∀ p q : Int, 0 < q → ∀ j, j ≤ pre.length → ldV p q (sumFeeFrac ((pre.take j).map g.feeRate)) ≤ LE0 p q
  leg : ∀ p q : Int, 0 < q → ∃ S, legendreExcess (PC.map (fun s => (st.info s).feerate)) p q + S = LE0 p q ∧
    S ≤ max 0 (ldV p q (st.info C).feerate) ∧ (0 < S → ∃ ld, lastD = some ld ∧ 0 < ldV p q ld)
  fuel : PC.length < fuel

theorem ldFinish {g : DepGraph} {pre rest : List Nat} {t C : Nat} {LE0 : Int → Int → Int}
    {st : SpanningForestState} {PC : List Nat} {lastD : Option FeeFrac} {fuel : Nat}
    (hg : GraphWF g) (h : LdI g pre t rest C LE0 st PC lastD fuel)
    (hnone : ∀ m', st.reachChunk false C m' → feeRateLe (st.info m').feerate (st.info C).feerate = false) :
    LdO g (pre ++ [t]) rest st := by
  refine ⟨h.inv, h.sing, ?_, C :: PC, h.perm, ?_, ?_, ?_⟩
  · intro x y hxy hne hx hy
    have hxV := redpar_parent_inV hg hxy
    have hyV : inV g y := hxy.1
    by_cases hxC : st.slot x = C
    · have hyC : st.slot y ≠ C := fun e => hne (hxC.trans e.symm)
      have hyp : y ∈ pre := by
        rcases List.mem_append.mp hy with h1 | h1
        · exact h1
        · rw [List.mem_singleton] at h1; subst h1; exact absurd h.tC hyC
      have := h.u4 x y hxy hxC hyC hyp
      unfold SpanningForestState.rate
      rw [hxC]; exact this
    by_cases hyC : st.slot y = C
    · have hyc : maskHas (st.info C).transactions y = true := (ldMemIff hg h.inv h.cC y).mpr ⟨hyV, hyC⟩
      have hxn : maskHas (st.info C).transactions x = false := by
        cases h2 : maskHas (st.info C).transactions x
        · rfl
        · exact absurd ((ldMemIff hg h.inv h.cC x).mp h2).2 hxC
      have hr : st.reachChunk false C (st.slot x) :=
        ⟨(h.inv.chunk x hxV).2.1, x, (h.inv.up C h.cC x).mpr ⟨⟨y, hyc, hxy⟩, hxn⟩, rfl⟩
      have := ldLt_of_not_le (hnone _ hr)
      unfold SpanningForestState.rate
      rw [hyC]; exact this
    have hxp : x ∈ pre := by
      rcases List.mem_append.mp hx with h1 | h1
      · exact h1
      · rw [List.mem_singleton] at h1; subst h1; exact absurd h.tC hxC
    have hyp : y ∈ pre := by
      rcases List.mem_append.mp hy with h1 | h1
      · exact h1
      · rw [List.mem_singleton] at h1; subst h1; exact absurd h.tC hyC
    exact h.u0 x y hxy hne hxC hyC hxp hyp
  · intro s hs y hy hys
    rcases List.mem_cons.mp hs with rfl | hs
    · rcases h.cMem y hy hys with h1 | h1
      · exact List.mem_append_left _ h1
      · exact List.mem_append_right _ (List.mem_singleton.mpr h1)
    · exact List.mem_append_left _ (h.pcMem s hs y hy hys)
  · rw [← h.sum, List.map_cons]
    simp only [sumFeeFrac]
    exact ldAddComm _ _
  · intro p q hq j hj
    obtain ⟨S, h1, h2, -⟩ := h.leg p q hq
    have hE : legendreExcess ((C :: PC).map (fun s => (st.info s).feerate)) p q =
        max 0 (ldV p q (st.info C).feerate) + legendreExcess (PC.map (fun s => (st.info s).feerate)) p q := rfl
    rw [hE]
    by_cases hjl : j ≤ pre.length
    · rw [List.take_append_of_le_length hjl]
      have := h.le0 p q hq j hjl
      omega
    · have hj' : j = pre.length + 1 := by simp at hj; omega
      rw [List.take_of_length_le (by simp; omega), ← h.sum]
      have := legendreExcess_ge_sum ((C :: PC).map (fun s => (st.info s).feerate)) p q
      rw [hE] at this
      simp only [List.map_cons, sumFeeFrac] at this
      rw [ldAddComm] at this
      exact this

theorem ldMergeStep {g : DepGraph} {oldLin pre rest : List Nat} {t C m : Nat} {LE0 : Int → Int → Int}
    {st st1 : SpanningForestState} {PC : List Nat} {lastD : Option FeeFrac} {fuel : Nat}
    (hg : GraphWF g) (hc : LdCtx g oldLin) (hs : oldLin = pre ++ t :: rest)
    (h : LdI g pre t rest C LE0 st PC lastD (fuel + 1))
    (hr : st.reachChunk false C m) (hmC : m ≠ C)
    (hok : feeRateLe (st.info m).feerate (st.info C).feerate = true)
    (hbest : ∀ m', st.reachChunk false C m' → feeRateLe (st.info m').feerate (st.info C).feerate = true →
      feeRateLe (st.info m).feerate (st.info m').feerate = true)
    (hL : LdMerged g st st1 m C) :
    LdI g pre t rest C LE0 st1 (PC.erase m) (some (st.info m).feerate) fuel := by
  have hI := h.inv
  have hI1 := hL.inv
  obtain ⟨hmCh, x0, hx0R, hx0m⟩ := hr
  simp only [SpanningForestState.reachMask, Bool.false_eq_true, ite_false] at hx0R
  obtain ⟨⟨y0, hy0C, hred0⟩, hx0n⟩ := (hI.up C h.cC x0).mp hx0R
  have hx0V := redpar_parent_inV hg hred0
  obtain ⟨hy0V, hy0s⟩ := (ldMemIff hg hI h.cC y0).mp hy0C
  have hx0p : x0 ∈ pre := hc.par2 hg hs hred0 (h.cMem y0 hy0V hy0s)
  obtain ⟨htp, htr, hdj⟩ := hc.disj hs
  have hsplit : oldLin = pre ++ (t :: rest) := hs
  have hnd : (C :: PC ++ rest.map st.slot).Nodup := h.perm.nodup_iff.mp (maskToList_nodup _)
  have hnd' := hnd
  rw [List.cons_append, List.nodup_cons, List.mem_append, List.nodup_append] at hnd'
  obtain ⟨hCn, hPCnd, -, -⟩ := hnd'
  have hmR : m ∉ rest.map st.slot := by
    intro hm
    obtain ⟨u, hu, hum⟩ := List.mem_map.mp hm
    have := h.sing u hu x0 hx0V (hx0m.trans hum.symm)
    exact hdj x0 hx0p (this ▸ hu)
  have hinL : ∀ s, st.isChunk s → s ∈ C :: PC ++ rest.map st.slot := fun s hs' =>
    h.perm.mem_iff.mp ((mem_maskToList_iff _ _).mpr hs')
  have hPCch : ∀ s ∈ PC, st.isChunk s := fun s hs' =>
    (mem_maskToList_iff _ _).mp (h.perm.mem_iff.mpr (List.mem_cons_of_mem _ (List.mem_append_left _ hs')))
  have hmPC : m ∈ PC := by
    rcases List.mem_cons.mp (hinL m hmCh) with h1 | h1
    · exact absurd h1 hmC
    · rcases List.mem_append.mp h1 with h2 | h2
      · exact h2
      · exact absurd h2 hmR
  have hmPre : ∀ y, inV g y → st.slot y = m → y ∈ pre := h.pcMem m hmPC
  have hsl := hL.slot
  have hCC : ∀ z, inV g z → (st1.slot z = C ↔ st.slot z = m ∨ st.slot z = C) := by
    intro z hz; rw [hsl z hz]
    by_cases hzm : st.slot z = m
    · rw [ite_eq_left hzm]; exact ⟨fun _ => Or.inl hzm, fun _ => rfl⟩
    · rw [ite_eq_right hzm]; exact ⟨Or.inr, fun h => h.elim (fun h => absurd h hzm) id⟩
  have hkeep : ∀ z, inV g z → st.slot z ≠ m → st1.slot z = st.slot z := fun z hz hzm => by
    rw [hsl z hz, ite_eq_right hzm]
  have hC1 : st1.isChunk C := (hL.chunk C).mpr ⟨h.cC, Ne.symm hmC⟩
  have hfrC : (st1.info C).feerate = FeeFrac.add (st.info m).feerate (st.info C).feerate :=
    ldFrUnion hg hI hI1 hmCh h.cC hmC hC1 hCC
  have hfr : ∀ s, st.isChunk s → s ≠ m → s ≠ C → (st1.info s).feerate = (st.info s).feerate := by
    intro s hs' hsm hsC
    refine ldFrEq hg hI hI1 hs' ((hL.chunk s).mpr ⟨hs', hsm⟩) (fun z hz => ?_)
    rw [hsl z hz]
    by_cases hzm : st.slot z = m
    · rw [ite_eq_left hzm, hzm]; exact ⟨fun e => absurd e.symm hsC, fun e => absurd e.symm hsm⟩
    · rw [ite_eq_right hzm]
  have hrate : ∀ z, inV g z → st.slot z ≠ m → st.slot z ≠ C →
      st1.slot z = st.slot z ∧ st1.rate z = st.rate z := by
    intro z hz hzm hzC
    have e := hkeep z hz hzm
    refine ⟨e, ?_⟩
    unfold SpanningForestState.rate; rw [e]
    exact hfr _ (hI.chunk z hz).2.1 hzm hzC
  have hnot : ∀ z, inV g z → st1.slot z ≠ C → st.slot z ≠ m ∧ st.slot z ≠ C := fun z hz hz1 =>
    ⟨fun e => hz1 ((hCC z hz).mpr (Or.inl e)), fun e => hz1 ((hCC z hz).mpr (Or.inr e))⟩
  have hpm := ldPos hg hI hmCh
  have hpC := ldPos hg hI h.cC
  have hpr : ∀ z, inV g z → 0 < (st.rate z).size := fun z hz => ldPos hg hI (hI.chunk z hz).2.1
  have hrm : st.rate x0 = (st.info m).feerate := by unfold SpanningForestState.rate; rw [hx0m]
  have hA : ∀ x y, redpar g x y → st1.slot x = C → st1.slot y ≠ C → y ∈ pre →
      feeRateLt (st.rate y) (st.info m).feerate = true := by
    intro x y hxy hx1 hy1 hyp
    have hxV := redpar_parent_inV hg hxy
    obtain ⟨hym, hyC⟩ := hnot y hxy.1 hy1
    rcases (hCC x hxV).mp hx1 with hxm | hxC
    · have := h.u0 x y hxy (by rw [hxm]; exact Ne.symm hym) (by rw [hxm]; exact hmC) hyC
        (hmPre x hxV hxm) hyp
      unfold SpanningForestState.rate at this; rw [hxm] at this; exact this
    · have := h.u1 x y x0 y0 hxy hxC hyC hyp hred0 hy0s (by rw [hx0m]; exact hmC)
      rw [hrm] at this; exact this
  have hB : ∀ x' y', redpar g x' y' → st1.slot y' = C → st1.slot x' ≠ C →
      feeRateLe (st.info m).feerate (st.rate x') = true := by
    intro x' y' hxy hy1 hx1
    have hxV := redpar_parent_inV hg hxy
    have hyV : inV g y' := hxy.1
    obtain ⟨hxm, hxC⟩ := hnot x' hxV hx1
    rcases (hCC y' hyV).mp hy1 with hym | hyC
    · have hyp := hmPre y' hyV hym
      have hxp := hc.par hg hsplit hxy hyp
      have := h.u0 x' y' hxy (by rw [hym]; exact hxm) hxC (by rw [hym]; exact hmC) hxp hyp
      unfold SpanningForestState.rate at this; rw [hym] at this
      exact ldLe_of_lt this
    · have hyc : maskHas (st.info C).transactions y' = true := (ldMemIff hg hI h.cC y').mpr ⟨hyV, hyC⟩
      have hxn : maskHas (st.info C).transactions x' = false := by
        cases h2 : maskHas (st.info C).transactions x'
        · rfl
        · exact absurd ((ldMemIff hg hI h.cC x').mp h2).2 hxC
      have hrX : st.reachChunk false C (st.slot x') :=
        ⟨(hI.chunk x' hxV).2.1, x', (hI.up C h.cC x').mpr ⟨⟨y', hyc, hxy⟩, hxn⟩, rfl⟩
      cases hX : feeRateLe (st.info (st.slot x')).feerate (st.info C).feerate
      · exact ldLe_of_lt (ldLeLt hpm hpC (hpr x' hxV) hok (ldLt_of_not_le hX))
      · exact hbest _ hrX hX
  have htV : inV g t := (hc.all t).mpr (by rw [hs]; simp)
  have hrestV : ∀ u ∈ rest, inV g u := fun u hu => (hc.all u).mpr (by rw [hs]; simp [hu])
  have hrestS : ∀ u ∈ rest, st.slot u ≠ m ∧ st.slot u ≠ C := by
    intro u hu
    refine ⟨fun e => hdj u (hmPre u (hrestV u hu) e) hu, fun e => ?_⟩
    rcases h.cMem u (hrestV u hu) e with h1 | h1
    · exact hdj u h1 hu
    · exact htr (h1 ▸ hu)
  have hp : PC.Perm (m :: PC.erase m) := List.perm_cons_erase hmPC
  have e1 : (PC.erase m).map (fun s => (st1.info s).feerate) = (PC.erase m).map (fun s => (st.info s).feerate) := by
    apply List.map_congr_left
    intro s hs'
    have ⟨hsm, hsPC⟩ := hPCnd.mem_erase_iff.mp hs'
    exact hfr s (hPCch s hsPC) hsm (fun e => hCn (Or.inl (e ▸ hsPC)))
  refine { inv := hI1, sing := ?_, cC := hC1, cMem := ?_, tC := ?_, perm := ?_, pcMem := ?_, sum := ?_,
            u0 := ?_, u4 := ?_, u1 := ?_, u2 := ?_, ldPos := ?_, le0 := h.le0, leg := ?_, fuel := ?_ }
  · intro u hu y hy hys
    obtain ⟨hum, huC⟩ := hrestS u hu
    rw [hkeep u (hrestV u hu) hum] at hys
    by_cases hym : st.slot y = m
    · exact absurd (((hCC y hy).mpr (Or.inl hym)).symm.trans hys) (Ne.symm huC)
    · rw [hkeep y hy hym] at hys
      exact h.sing u hu y hy hys
  · intro y hy hy1
    rcases (hCC y hy).mp hy1 with e | e
    · exact Or.inl (hmPre y hy e)
    · exact h.cMem y hy e
  · rw [hkeep t htV (by rw [h.tC]; exact Ne.symm hmC), h.tC]
  · have hRe : rest.map st1.slot = rest.map st.slot :=
      List.map_congr_left (fun u hu => hkeep u (hrestV u hu) (hrestS u hu).1)
    rw [hRe]
    apply perm_of_nodup_of_mem_iff (maskToList_nodup _)
    · exact hnd.sublist (((List.erase_sublist ..).append_right _).cons_cons C)
    · intro x
      rw [mem_maskToList_iff]
      show st1.isChunk x ↔ _
      rw [hL.chunk x]
      constructor
      · rintro ⟨hx, hxm⟩
        rcases List.mem_cons.mp (hinL x hx) with h1 | h1
        · exact List.mem_cons.mpr (Or.inl h1)
        · rcases List.mem_append.mp h1 with h2 | h2
          · exact List.mem_cons_of_mem _ (List.mem_append_left _ (hPCnd.mem_erase_iff.mpr ⟨hxm, h2⟩))
          · exact List.mem_cons_of_mem _ (List.mem_append_right _ h2)
      · intro hx
        rcases List.mem_cons.mp hx with h1 | h1
        · subst h1; exact ⟨h.cC, Ne.symm hmC⟩
        · rcases List.mem_append.mp h1 with h2 | h2
          · have ⟨hxm, hxPC⟩ := hPCnd.mem_erase_iff.mp h2
            exact ⟨hPCch x hxPC, hxm⟩
          · refine ⟨(mem_maskToList_iff _ _).mp (h.perm.mem_iff.mpr
              (List.mem_cons_of_mem _ (List.mem_append_right _ h2))), fun e => hmR (e ▸ h2)⟩
  · intro s hs' y hy hy1
    have ⟨hsm, hsPC⟩ := hPCnd.mem_erase_iff.mp hs'
    by_cases hym : st.slot y = m
    · have : st1.slot y = C := (hCC y hy).mpr (Or.inl hym)
      rw [this] at hy1
      exact absurd (Or.inl (hy1 ▸ hsPC)) hCn
    · rw [hkeep y hy hym] at hy1
      exact h.pcMem s hsPC y hy hy1
  · rw [e1, hfrC, ← h.sum, sumFeeFrac_perm' (hp.map _)]
    simp only [List.map_cons, sumFeeFrac, FeeFrac.add, FeeFrac.mk.injEq]
    omega
  · intro x y hxy hne hx1 hy1 hxp hyp
    have hxV := redpar_parent_inV hg hxy
    obtain ⟨hxm, hxC⟩ := hnot x hxV hx1
    obtain ⟨hym, hyC⟩ := hnot y hxy.1 hy1
    obtain ⟨ex, rx⟩ := hrate x hxV hxm hxC
    obtain ⟨ey, ry⟩ := hrate y hxy.1 hym hyC
    rw [ex, ey] at hne
    rw [rx, ry]
    exact h.u0 x y hxy hne hxC hyC hxp hyp
  · intro x y hxy hx1 hy1 hyp
    obtain ⟨hym, hyC⟩ := hnot y hxy.1 hy1
    rw [hfrC, (hrate y hxy.1 hym hyC).2]
    have h1 := hA x y hxy hx1 hy1 hyp
    exact ldLt_add h1 (ldLtLe (hpr y hxy.1) hpm hpC h1 hok)
  · intro x y x' y' hxy hx1 hy1 hyp hxy' hy1' hx1'
    have hx'V := redpar_parent_inV hg hxy'
    obtain ⟨hym, hyC⟩ := hnot y hxy.1 hy1
    obtain ⟨hxm', hxC'⟩ := hnot x' hx'V hx1'
    rw [(hrate y hxy.1 hym hyC).2, (hrate x' hx'V hxm' hxC').2]
    exact ldLtLe (hpr y hxy.1) hpm (hpr x' hx'V) (hA x y hxy hx1 hy1 hyp) (hB x' y' hxy' hy1' hx1')
  · intro ld hld x' y' hxy hy1 hx1
    cases hld
    have hx'V := redpar_parent_inV hg hxy
    obtain ⟨hxm', hxC'⟩ := hnot x' hx'V hx1
    rw [(hrate x' hx'V hxm' hxC').2]
    exact hB x' y' hxy hy1 hx1
  · intro ld hld; cases hld; exact hpm
  · intro p q hq
    obtain ⟨S, h1, h2, h3⟩ := h.leg p q hq
    have hLE : legendreExcess (PC.map (fun s => (st.info s).feerate)) p q =
        max 0 (ldV p q (st.info m).feerate) + legendreExcess ((PC.erase m).map (fun s => (st.info s).feerate)) p q := by
      rw [legendreExcess_perm (hp.map _) p q]; rfl
    have hS0 : ¬ 0 < ldV p q (st.info m).feerate → S ≤ 0 := by
      intro hv
      by_cases hSp : 0 < S
      · obtain ⟨ld, hld, hvld⟩ := h3 hSp
        have hle := h.u2 ld hld x0 y0 hred0 hy0s (by rw [hx0m]; exact hmC)
        rw [hrm] at hle
        exact absurd (ldV_pos_of_le (h.ldPos ld hld) hpm hq hle hvld) hv
      · omega
    refine ⟨S + max 0 (ldV p q (st.info m).feerate), ?_, ?_, ?_⟩
    · rw [e1]; omega
    · rw [hfrC, ldV_add]
      by_cases hv : 0 < ldV p q (st.info m).feerate
      · have hvC := ldV_pos_of_le hpm hpC hq hok hv
        omega
      · have := hS0 hv
        omega
    · intro hS'
      refine ⟨_, rfl, ?_⟩
      by_cases hv : 0 < ldV p q (st.info m).feerate
      · exact hv
      · have := hS0 hv
        omega
  · rw [List.length_erase_of_mem hmPC]
    have := h.fuel
    have := List.length_pos_of_mem hmPC
    omega

theorem ldStart {g : DepGraph} {oldLin pre rest : List Nat} {t : Nat} {st : SpanningForestState}
    (hg : GraphWF g) (hc : LdCtx g oldLin) (hs : oldLin = pre ++ t :: rest) (h : LdO g pre (t :: rest) st) :
    ∃ PC LE0, LdI g pre t rest (st.slot t) LE0 st PC none st.numTx := by
  obtain ⟨PC, hperm, hmem, hsum, hleg⟩ := h.pc
  have htV : inV g t := (hc.all t).mpr (by rw [hs]; simp)
  have hst := h.sing t (List.mem_cons_self ..)
  obtain ⟨htp, -, -⟩ := hc.disj hs
  refine ⟨PC, fun p q => legendreExcess (PC.map (fun s => (st.info s).feerate)) p q,
    { inv := h.inv, sing := fun u hu => h.sing u (List.mem_cons_of_mem _ hu),
      cC := (h.inv.chunk t htV).2.1, cMem := fun y hy hys => Or.inr (hst y hy hys), tC := rfl,
      perm := hperm.trans List.perm_middle, pcMem := hmem, sum := ?_,
      u0 := fun x y hxy hne _ _ hx hy => h.topo x y hxy hne hx hy, u4 := ?_, u1 := ?_,
      u2 := fun _ h => absurd h (by simp), ldPos := fun _ h => absurd h (by simp), le0 := hleg,
      leg := fun p q _ => ⟨0, by simp, by omega, fun h => absurd h (Int.lt_irrefl 0)⟩, fuel := ?_ }⟩
  · rw [ldSingleFr hg h.inv htV hst, hsum, List.map_append, sumFeeFrac_append]
    simp only [List.map_cons, List.map_nil, ldSumSingle]
  · intro x y hxy hx _ hyp
    have := hst x (redpar_parent_inV hg hxy) hx
    subst this
    exact absurd (hc.par hg hs hxy hyp) htp
  · intro x y _ _ hxy hx _ hyp _ _ _
    have := hst x (redpar_parent_inV hg hxy) hx
    subst this
    exact absurd (hc.par hg hs hxy hyp) htp
  · have h1 := hperm.length_eq
    have h2 := ldC_le h.inv
    unfold ldC at h2
    simp only [List.length_append, List.length_map, List.length_cons] at h1
    omega

theorem ldInner {g : DepGraph} {oldLin pre rest : List Nat} {t C : Nat} {LE0 : Int → Int → Int}
    (hg : GraphWF g) (hc : LdCtx g oldLin) (hs : oldLin = pre ++ t :: rest) :
    ∀ (fuel : Nat) (st : SpanningForestState) (PC : List Nat) (lastD : Option FeeFrac),
    LdI g pre t rest C LE0 st PC lastD fuel → LdO g (pre ++ [t]) rest (st.mergeSequenceAux false C fuel).1
  | 0, _, _, _, h => absurd h.fuel (Nat.not_lt_zero _)
  | fuel + 1, st, PC, lastD, h => by
    have hS := ldStep hg h.inv h.cC false
    unfold SpanningForestState.mergeSequenceAux
    generalize st.mergeStep false C = R at hS ⊢
    obtain ⟨st1, res⟩ := R
    cases res with
    | none =>
      obtain ⟨⟨r, k, he⟩, hno⟩ := hS.1 rfl
      simp only at he ⊢
      subst he
      have := ldFinish hg h (fun m' hm' => by simpa [mergeOk] using hno m' hm')
      exact ⟨ldInv_rng this.inv r k, this.sing, this.topo, this.pc⟩
    | some M =>
      obtain ⟨m, hr, hmc, hok, hbest, hM, -, hL⟩ := hS.2 M rfl
      simp only [Bool.false_eq_true, ite_false] at hM hL ⊢
      subst hM
      refine ldInner hg hc hs fuel st1 (PC.erase m) _ (ldMergeStep hg hc hs h hr hmc ?_ ?_ hL)
      · simpa [mergeOk] using hok
      · intro m' h1 h2
        simpa [candBetter] using hbest m' h1 (by simpa [mergeOk] using h2)

theorem ldOuter {g : DepGraph} {oldLin : List Nat} (hg : GraphWF g) (hc : LdCtx g oldLin) :
    ∀ (rest pre : List Nat) (st : SpanningForestState), oldLin = pre ++ rest → LdO g pre rest st →
    LdO g oldLin [] (st.loadLinearization rest)
  | [], pre, st, hs, h => by
    rw [List.append_nil] at hs
    subst hs
    exact h
  | t :: rest, pre, st, hs, h => by
    have e : st.loadLinearization (t :: rest) = (if maskHas st.txIdxs t then
        (st.mergeSequenceAux false (st.txChunkIdx.getD t 0) st.numTx).1 else st).loadLinearization rest := rfl
    rw [e]
    have htV : inV g t := (hc.all t).mpr (by rw [hs]; simp)
    rw [ite_eq_left (by rw [h.inv.txIdxs]; exact htV)]
    obtain ⟨PC, LE0, hI⟩ := ldStart hg hc hs h
    exact ldOuter hg hc rest (pre ++ [t]) _ (by rw [hs]; simp) (ldInner hg hc hs _ _ _ _ hI)

theorem load_spec {g : DepGraph} (hg : GraphWF g) (seed : UInt64) (oldLin : List Nat)
    (hperm : oldLin.Perm g.positionsList)
    (htopo : ∀ pre x suf, oldLin = pre ++ x :: suf → ∀ a, maskHas (g.ancestors x) a = true → a = x ∨ a ∈ pre) :
    Inv g ((SpanningForestState.init g seed).loadLinearization oldLin) ∧
    StrictTopo g ((SpanningForestState.init g seed).loadLinearization oldLin) ∧
    ∀ p q : Int, 0 < q → legendreExcess (chunkLinearization g oldLin) p q ≤
      legendreExcess ((SpanningForestState.init g seed).loadLinearization oldLin).chunkFrs p q := by
  have hall : ∀ x, inV g x ↔ x ∈ oldLin := by
    intro x
    rw [hperm.mem_iff]
    unfold DepGraph.positionsList
    rw [mem_maskToList_iff]
    rfl
  have hc : LdCtx g oldLin := ⟨hperm.nodup_iff.mpr (maskToList_nodup _), hall, htopo⟩
  obtain ⟨hI0, hact, -, -, -, -⟩ := init_spec hg seed
  generalize SpanningForestState.init g seed = st0 at hI0 hact ⊢
  have hsing : ∀ u, inV g u → ∀ y, inV g y → st0.slot y = st0.slot u → y = u := by
    intro u hu y hy hyu
    have h1 : maskHas (st0.info (st0.slot y)).transactions y = true := (hI0.mem_chunk hy y).mpr ⟨hy, Conn.refl y⟩
    rw [hyu] at h1
    exact (si_conn_empty hact ((hI0.mem_chunk hu y).mp h1).2).symm
  have h0 : LdO g [] oldLin st0 := by
    refine ⟨hI0, fun u hu => hsing u ((hall u).mpr hu), fun _ _ _ _ h => absurd h (List.not_mem_nil), [],
      ?_, fun _ h => absurd h (List.not_mem_nil), rfl, ?_⟩
    · rw [List.nil_append]
      apply perm_of_nodup_of_mem_iff (maskToList_nodup _)
      · exact nodup_map_of_inj _ _ hc.nd (fun x hx y hy hxy => (hsing x ((hall x).mpr hx) y ((hall y).mpr hy) hxy.symm).symm)
      · intro s
        rw [mem_maskToList_iff, List.mem_map]
        constructor
        · intro hs
          obtain ⟨_, x, hx, rfl⟩ := hI0.chunkSlot s hs
          exact ⟨x, (hall x).mp hx, rfl⟩
        · rintro ⟨x, hx, rfl⟩
          exact (hI0.chunk x ((hall x).mpr hx)).2.1
    · intro p q _ j hj
      simp at hj
      subst hj
      simp [ldV, legendreExcess, sumFeeFrac, FeeFrac.empty]
  have hF := ldOuter hg hc oldLin [] st0 (by simp) h0
  refine ⟨hF.inv, fun x y hxy hne => hF.topo x y hxy hne ((hall x).mp (redpar_parent_inV hg hxy))
    ((hall y).mp hxy.1), fun p q hq => ?_⟩
  obtain ⟨PC, hP, -, -, hleg⟩ := hF.pc
  have hpos : AllPos (oldLin.map g.feeRate) := by
    intro c hcm
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hcm
    exact hg.valid.posSize x ((hall x).mpr hx)
  obtain ⟨j, hj, hb⟩ := ldChunkLinBound g oldLin hpos p q hq
  have he : legendreExcess (st0.loadLinearization oldLin).chunkFrs p q =
      legendreExcess (PC.map (fun s => ((st0.loadLinearization oldLin).info s).feerate)) p q := by
    unfold SpanningForestState.chunkFrs
    rw [List.map_nil, List.append_nil] at hP
    exact legendreExcess_perm (hP.map _) p q
  rw [he]
  exact Int.le_trans hb (hleg p q hq j hj)

end ClusterLinearize
