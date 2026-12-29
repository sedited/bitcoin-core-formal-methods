import ClusterLinearize.SflAlg

open Common

namespace ClusterLinearize

theorem imw_conn_transfer {E E' : Nat → Nat → Prop} {P : Nat → Prop} {a : Nat}
    (hP : ∀ y, Conn E a y → P y) (hE : ∀ u v, P u → P v → E u v → E' u v) :
    ∀ y, Conn E a y → Conn E' a y := by
  intro y h
  induction h with
  | refl => exact Conn.refl _
  | @fwd y z h1 e ih => exact Conn.fwd ih (hE _ _ (hP y h1) (hP z (Conn.fwd h1 e)) e)
  | @bwd y z h1 e ih => exact Conn.bwd ih (hE _ _ (hP z (Conn.bwd h1 e)) (hP y h1) e)

theorem imw_mem_slot_iff {g : DepGraph} {st : SpanningForestState} (hI : Inv g st) {x : Nat}
    (hx : inV g x) (y : Nat) :
    maskHas (st.info (st.slot x)).transactions y = true ↔ inV g y ∧ st.slot y = st.slot x := by
  rw [hI.mem_chunk hx y]
  constructor
  · rintro ⟨hy, h⟩
    exact ⟨hy, (hI.slotConn x y hx hy h).symm⟩
  · rintro ⟨hy, h⟩
    have h1 := (hI.mem_chunk hy y).mpr ⟨hy, Conn.refl y⟩
    rw [h] at h1
    exact (hI.mem_chunk hx y).mp h1

theorem imw_isChunk_mem_iff {g : DepGraph} {st : SpanningForestState} (hI : Inv g st) {j : Nat}
    (hj : st.isChunk j) (y : Nat) :
    maskHas (st.info j).transactions y = true ↔ inV g y ∧ st.slot y = j := by
  obtain ⟨_, x, hx, rfl⟩ := hI.chunkSlot j hj
  exact imw_mem_slot_iff hI hx y

theorem imw_info_fee {g : DepGraph} {st : SpanningForestState} (hI : Inv g st) {j : Nat}
    (hj : st.isChunk j) : (st.info j).feerate = maskFee g (st.info j).transactions := by
  obtain ⟨_, x, hx, rfl⟩ := hI.chunkSlot j hj
  exact (hI.chunk x hx).2.2.2

theorem imw_rate_fee {g : DepGraph} {st : SpanningForestState} (hI : Inv g st) {x : Nat}
    (hx : inV g x) : st.rate x = maskFee g (st.info (st.slot x)).transactions :=
  (hI.chunk x hx).2.2.2

theorem imw_maskFee_pos {g : DepGraph} (hg : GraphWF g) {m x : Nat} (hx : maskHas m x = true)
    (hall : ∀ y, maskHas m y = true → inV g y) : 0 < (maskFee g m).size := by
  unfold maskFee
  apply Common.ChunkLinearize.allPos_sum_pos
  · intro f hf
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hf
    exact hg.valid.posSize i (hall i ((mem_maskToList_iff _ _).mp hi))
  · intro h
    have : g.feeRate x ∈ (maskToList m).map g.feeRate :=
      List.mem_map.mpr ⟨x, (mem_maskToList_iff _ _).mpr hx, rfl⟩
    rw [h] at this
    simp at this

theorem imw_rate_pos {g : DepGraph} {st : SpanningForestState} (hg : GraphWF g) (hI : Inv g st)
    {x : Nat} (hx : inV g x) : 0 < (st.rate x).size := by
  rw [imw_rate_fee hI hx]
  apply imw_maskFee_pos hg ((imw_mem_slot_iff hI hx x).mpr ⟨hx, rfl⟩)
  intro y hy
  exact ((imw_mem_slot_iff hI hx y).mp hy).1

theorem imw_info_pos {g : DepGraph} {st : SpanningForestState} (hg : GraphWF g) (hI : Inv g st)
    {j : Nat} (hj : st.isChunk j) : 0 < (st.info j).feerate.size := by
  obtain ⟨_, x, hx, rfl⟩ := hI.chunkSlot j hj
  exact imw_rate_pos hg hI hx

theorem imw_chunkFrs_perm {st : SpanningForestState} {l : List Nat} (hl : l.Nodup)
    (h : ∀ j, st.isChunk j ↔ j ∈ l) :
    st.chunkFrs.Perm (l.map (fun j => (st.info j).feerate)) := by
  unfold SpanningForestState.chunkFrs
  exact (maskToList_perm_of_mem_iff hl (fun j => h j)).map _

theorem imw_mem_chunkFrs {st : SpanningForestState} {j : Nat} (hj : st.isChunk j) :
    (st.info j).feerate ∈ st.chunkFrs :=
  List.mem_map.mpr ⟨j, (mem_maskToList_iff _ _).mpr hj, rfl⟩

theorem imw_chunkFrs_allPos {g : DepGraph} {st : SpanningForestState} (hg : GraphWF g) (hI : Inv g st) :
    AllPos st.chunkFrs := by
  intro f hf
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hf
  exact imw_info_pos hg hI ((mem_maskToList_iff _ _).mp hj)

theorem imw_chunkFrs_length {g : DepGraph} {st : SpanningForestState} (hI : Inv g st) :
    st.chunkFrs.length ≤ st.numTx := by
  unfold SpanningForestState.chunkFrs
  rw [List.length_map]
  have h := List.Nodup.length_le_of_subset (maskToList_nodup st.chunkIdxs)
    (l₂ := List.range st.numTx) (by
      intro j hj
      exact List.mem_range.mpr (hI.chunkSlot j ((mem_maskToList_iff _ _).mp hj)).1)
  simpa using h

def imwFrz (g : DepGraph) (s s' : SpanningForestState) (x : Nat) : Prop :=
  s'.slot x = s.slot x ∧ ∀ y, inV g y → (s.slot y = s.slot x ∨ s'.slot y = s'.slot x) →
    s.slot y = s.slot x ∧ s'.slot y = s'.slot x ∧ ∀ b, (s.act y b ↔ s'.act y b) ∧ (s.act b y ↔ s'.act b y)

theorem imwFrz_refl (g : DepGraph) (s : SpanningForestState) (x : Nat) : imwFrz g s s x := by
  refine ⟨rfl, fun y _ h => ?_⟩
  have h' : s.slot y = s.slot x := by rcases h with h | h <;> exact h
  exact ⟨h', h', fun b => ⟨Iff.rfl, Iff.rfl⟩⟩

theorem imwFrz_trans {g : DepGraph} {s s' s'' : SpanningForestState} {x : Nat}
    (h1 : imwFrz g s s' x) (h2 : imwFrz g s' s'' x) : imwFrz g s s'' x := by
  refine ⟨h2.1.trans h1.1, fun y hy h => ?_⟩
  rcases h with h | h
  · obtain ⟨a1, a2, a3⟩ := h1.2 y hy (Or.inl h)
    obtain ⟨b1, b2, b3⟩ := h2.2 y hy (Or.inl a2)
    exact ⟨a1, b2, fun b => ⟨(a3 b).1.trans (b3 b).1, (a3 b).2.trans (b3 b).2⟩⟩
  · obtain ⟨b1, b2, b3⟩ := h2.2 y hy (Or.inr h)
    obtain ⟨a1, a2, a3⟩ := h1.2 y hy (Or.inr b1)
    exact ⟨a1, b2, fun b => ⟨(a3 b).1.trans (b3 b).1, (a3 b).2.trans (b3 b).2⟩⟩

theorem imwFrz_rate {g : DepGraph} {s s' : SpanningForestState} (hI : Inv g s) (hI' : Inv g s')
    {x : Nat} (hx : inV g x) (hF : imwFrz g s s' x) : s'.rate x = s.rate x := by
  rw [imw_rate_fee hI' hx, imw_rate_fee hI hx]
  congr 1
  apply mask_ext_iff
  intro y
  rw [imw_mem_slot_iff hI' hx, imw_mem_slot_iff hI hx]
  constructor
  · rintro ⟨hy, h⟩
    exact ⟨hy, (hF.2 y hy (Or.inr h)).1⟩
  · rintro ⟨hy, h⟩
    exact ⟨hy, (hF.2 y hy (Or.inl h)).2.1⟩

theorem imwFrz_dep {g : DepGraph} {s s' : SpanningForestState} (hg : GraphWF g) (hI : Inv g s)
    (hI' : Inv g s') {x b : Nat} (hx : inV g x) (hF : imwFrz g s s' x) (hab : s'.act x b) :
    s.act x b ∧ (s'.info (s'.depSlot x b)).feerate = (s.info (s.depSlot x b)).feerate := by
  have hab' : s.act x b := ((hF.2 x hx (Or.inl rfl)).2.2 b).1.mpr hab
  refine ⟨hab', ?_⟩
  rw [(hI'.dep x b hab).2.2.2, (hI.dep x b hab').2.2.2]
  congr 1
  apply mask_ext_iff
  intro y
  rw [(hI'.dep x b hab).2.2.1, (hI.dep x b hab').2.2.1]
  constructor
  · rintro ⟨hy, h⟩
    refine ⟨hy, imw_conn_transfer (P := fun z => inV g z ∧ s'.slot z = s'.slot x) ?_ ?_ y h⟩
    · intro z hz
      have hz' := Conn.mono (fun a b h => h.1) hz
      have hzV := hI'.conn_inV hg hx hz'
      exact ⟨hzV, (hI'.slotConn x z hx hzV hz').symm⟩
    · intro u v hu _ e
      exact ⟨((hF.2 u hu.1 (Or.inr hu.2)).2.2 v).1.mpr e.1, e.2⟩
  · rintro ⟨hy, h⟩
    refine ⟨hy, imw_conn_transfer (P := fun z => inV g z ∧ s.slot z = s.slot x) ?_ ?_ y h⟩
    · intro z hz
      have hz' := Conn.mono (fun a b h => h.1) hz
      have hzV := hI.conn_inV hg hx hz'
      exact ⟨hzV, (hI.slotConn x z hx hzV hz').symm⟩
    · intro u v hu _ e
      exact ⟨((hF.2 u hu.1 (Or.inl hu.2)).2.2 v).1.mp e.1, e.2⟩

def imwRel (g : DepGraph) (d : Bool) (u v : Nat) : Prop := if d then redpar g v u else redpar g u v

def imwLt (d : Bool) (a b : FeeFrac) : Prop := (if d then feeRateLt b a else feeRateLt a b) = true

def imwLe (d : Bool) (a b : FeeFrac) : Prop := (if d then feeRateLe b a else feeRateLe a b) = true

theorem imwRel_inV {g : DepGraph} (hg : GraphWF g) {d : Bool} {u v : Nat} (h : imwRel g d u v) :
    inV g u ∧ inV g v := by
  cases d
  · exact ⟨redpar_parent_inV hg h, h.1⟩
  · exact ⟨h.1, redpar_parent_inV hg h⟩

theorem imwLt_trans {d : Bool} {a b c : FeeFrac} (ha : 0 < a.size) (hb : 0 < b.size) (hc : 0 < c.size)
    (h1 : imwLt d a b) (h2 : imwLt d b c) : imwLt d a c := by
  cases d
  · exact feeRateLt_trans a b c ha hb hc h1 h2
  · exact feeRateLt_trans c b a hc hb ha h2 h1

theorem imwLe_trans {d : Bool} {a b c : FeeFrac} (ha : 0 < a.size) (hb : 0 < b.size) (hc : 0 < c.size)
    (h1 : imwLe d a b) (h2 : imwLe d b c) : imwLe d a c := by
  cases d
  · exact feeRateLe_trans a b c ha hb hc h1 h2
  · exact feeRateLe_trans c b a hc hb ha h2 h1

theorem imw_frLt_le_trans {a b c : FeeFrac} (ha : 0 < a.size) (hb : 0 < b.size) (hc : 0 < c.size)
    (h1 : feeRateLt a b = true) (h2 : feeRateLe b c = true) : feeRateLt a c = true := by
  simp only [feeRateLt, feeRateLe, decide_eq_true_eq] at h1 h2 ⊢
  have e1 : a.fee * b.size * c.size < b.fee * a.size * c.size := Int.mul_lt_mul_of_pos_right h1 hc
  have e2 : b.fee * c.size * a.size ≤ c.fee * b.size * a.size := Int.mul_le_mul_of_nonneg_right h2 (by omega)
  have hmid : b.fee * a.size * c.size = b.fee * c.size * a.size := by
    rw [Int.mul_assoc, Int.mul_comm a.size c.size, ← Int.mul_assoc]
  have hl : a.fee * b.size * c.size = (a.fee * c.size) * b.size := by
    rw [Int.mul_assoc, Int.mul_comm b.size c.size, ← Int.mul_assoc]
  have hr : c.fee * b.size * a.size = (c.fee * a.size) * b.size := by
    rw [Int.mul_assoc, Int.mul_comm b.size a.size, ← Int.mul_assoc]
  exact int_mul_lt_of_pos hb (by omega)

theorem imw_frLe_lt_trans {a b c : FeeFrac} (ha : 0 < a.size) (hb : 0 < b.size) (hc : 0 < c.size)
    (h1 : feeRateLe a b = true) (h2 : feeRateLt b c = true) : feeRateLt a c = true := by
  simp only [feeRateLt, feeRateLe, decide_eq_true_eq] at h1 h2 ⊢
  have e1 : a.fee * b.size * c.size ≤ b.fee * a.size * c.size := Int.mul_le_mul_of_nonneg_right h1 (by omega)
  have e2 : b.fee * c.size * a.size < c.fee * b.size * a.size := Int.mul_lt_mul_of_pos_right h2 ha
  have hmid : b.fee * a.size * c.size = b.fee * c.size * a.size := by
    rw [Int.mul_assoc, Int.mul_comm a.size c.size, ← Int.mul_assoc]
  have hl : a.fee * b.size * c.size = (a.fee * c.size) * b.size := by
    rw [Int.mul_assoc, Int.mul_comm b.size c.size, ← Int.mul_assoc]
  have hr : c.fee * b.size * a.size = (c.fee * a.size) * b.size := by
    rw [Int.mul_assoc, Int.mul_comm b.size a.size, ← Int.mul_assoc]
  exact int_mul_lt_of_pos hb (by omega)

theorem imwLt_le_trans {d : Bool} {a b c : FeeFrac} (ha : 0 < a.size) (hb : 0 < b.size) (hc : 0 < c.size)
    (h1 : imwLt d a b) (h2 : imwLe d b c) : imwLt d a c := by
  cases d
  · exact imw_frLt_le_trans ha hb hc h1 h2
  · exact imw_frLe_lt_trans hc hb ha h2 h1

theorem imwLe_lt_trans {d : Bool} {a b c : FeeFrac} (ha : 0 < a.size) (hb : 0 < b.size) (hc : 0 < c.size)
    (h1 : imwLe d a b) (h2 : imwLt d b c) : imwLt d a c := by
  cases d
  · exact imw_frLe_lt_trans ha hb hc h1 h2
  · exact imw_frLt_le_trans hc hb ha h2 h1

theorem imwLe_of_lt {d : Bool} {a b : FeeFrac} (h : imwLt d a b) : imwLe d a b := by
  cases d <;> simp only [imwLt, imwLe, feeRateLt, feeRateLe, decide_eq_true_eq, Bool.false_eq_true,
    ite_false, ite_true] at h ⊢ <;> omega

theorem imwLt_asymm {d : Bool} {a b : FeeFrac} (h1 : imwLt d a b) (h2 : imwLt d b a) : False := by
  cases d <;> simp only [imwLt, feeRateLt, decide_eq_true_eq, Bool.false_eq_true,
    ite_false, ite_true] at h1 h2 <;> omega

theorem imwLt_le_false {d : Bool} {a b : FeeFrac} (h1 : imwLt d a b) (h2 : imwLe d b a) : False := by
  cases d <;> simp only [imwLt, imwLe, feeRateLt, feeRateLe, decide_eq_true_eq, Bool.false_eq_true,
    ite_false, ite_true] at h1 h2 <;> omega

theorem imwLt_of_not_le {d : Bool} {a b : FeeFrac} (h : ¬imwLe d a b) : imwLt d b a := by
  cases d <;> simp only [imwLt, imwLe, feeRateLt, feeRateLe, decide_eq_true_eq, Bool.false_eq_true,
    ite_false, ite_true] at h ⊢ <;> omega

theorem imwLe_mediant {d : Bool} {m k : FeeFrac} (h : imwLe d m k) :
    imwLe d m (FeeFrac.add k m) ∧ imwLe d (FeeFrac.add k m) k := by
  cases d <;> simp only [imwLe, feeRateLe, decide_eq_true_eq, Bool.false_eq_true,
    ite_false, ite_true, FeeFrac.add, Int.add_mul, Int.mul_add] at h ⊢ <;> constructor <;> omega

def imwChain (d : Bool) : FeeFrac → List FeeFrac → Prop
  | _, [] => True
  | cur, m :: ms => imwLe d m cur ∧ (∀ m' ∈ ms, imwLe d m m') ∧ imwChain d (FeeFrac.add cur m) ms

theorem imwChain_up {cur : FeeFrac} {ms : List FeeFrac} (h : imwChain false cur ms) :
    UpwardMergeChain cur ms := by
  induction ms generalizing cur with
  | nil => trivial
  | cons m ms ih => exact ⟨h.1, h.2.1, ih h.2.2⟩

theorem imwChain_down {cur : FeeFrac} {ms : List FeeFrac} (h : imwChain true cur ms) :
    DownwardMergeChain cur ms := by
  induction ms generalizing cur with
  | nil => trivial
  | cons m ms ih => exact ⟨h.1, h.2.1, ih h.2.2⟩

theorem imw_add_assoc (a b c : FeeFrac) :
    FeeFrac.add (FeeFrac.add a b) c = FeeFrac.add a (FeeFrac.add b c) := by
  simp only [FeeFrac.add, Int.add_assoc]

theorem imw_add_comm (a b : FeeFrac) : FeeFrac.add a b = FeeFrac.add b a := by
  simp only [FeeFrac.add, Int.add_comm]

def imwDpar (g : DepGraph) (d : Bool) (s : SpanningForestState) (k u : Nat) : Prop :=
  inV g u ∧ s.slot u ≠ k ∧ ∃ v, s.slot v = k ∧ imwRel g d u v

def imwDchild (g : DepGraph) (d : Bool) (s : SpanningForestState) (k w : Nat) : Prop :=
  inV g w ∧ s.slot w ≠ k ∧ ∃ v, s.slot v = k ∧ imwRel g d v w

theorem imw_reach_iff {g : DepGraph} {s : SpanningForestState} (hg : GraphWF g) (hI : Inv g s)
    {k : Nat} (hk : s.isChunk k) (d : Bool) (y : Nat) :
    maskHas (s.reachMask d k) y = true ↔ imwDpar g d s k y := by
  have hmem := imw_isChunk_mem_iff hI hk
  cases d
  · show maskHas (s.reachableUp.getD k 0) y = true ↔ _
    rw [hI.up k hk y]
    constructor
    · rintro ⟨⟨x, hx, hr⟩, hy⟩
      refine ⟨redpar_parent_inV hg hr, fun h => ?_, x, ((hmem x).mp hx).2, hr⟩
      rw [(hmem y).mpr ⟨redpar_parent_inV hg hr, h⟩] at hy
      exact Bool.noConfusion hy
    · rintro ⟨hyV, hyk, v, hv, hr⟩
      refine ⟨⟨v, (hmem v).mpr ⟨hr.1, hv⟩, hr⟩, ?_⟩
      cases h : maskHas (s.info k).transactions y
      · rfl
      · exact absurd ((hmem y).mp h).2 hyk
  · show maskHas (s.reachableDown.getD k 0) y = true ↔ _
    rw [hI.down k hk y]
    constructor
    · rintro ⟨⟨x, hx, hr⟩, hy⟩
      refine ⟨hr.1, fun h => ?_, x, ((hmem x).mp hx).2, hr⟩
      rw [(hmem y).mpr ⟨hr.1, h⟩] at hy
      exact Bool.noConfusion hy
    · rintro ⟨hyV, hyk, v, hv, hr⟩
      refine ⟨⟨v, (hmem v).mpr ⟨redpar_parent_inV hg hr, hv⟩, hr⟩, ?_⟩
      cases h : maskHas (s.info k).transactions y
      · rfl
      · exact absurd ((hmem y).mp h).2 hyk

theorem imw_reachChunk_of_dpar {g : DepGraph} {s : SpanningForestState} (hg : GraphWF g) (hI : Inv g s)
    {k : Nat} (hk : s.isChunk k) {d : Bool} {u : Nat} (h : imwDpar g d s k u) :
    s.reachChunk d k (s.slot u) :=
  ⟨(hI.chunk u h.1).2.1, u, (imw_reach_iff hg hI hk d u).mpr h, rfl⟩

theorem imw_dpar_of_reachChunk {g : DepGraph} {s : SpanningForestState} (hg : GraphWF g) (hI : Inv g s)
    {k : Nat} (hk : s.isChunk k) {d : Bool} {m : Nat} (h : s.reachChunk d k m) :
    ∃ y, imwDpar g d s k y ∧ s.slot y = m := by
  obtain ⟨_, y, hy, rfl⟩ := h
  exact ⟨y, (imw_reach_iff hg hI hk d y).mp hy, rfl⟩

theorem imw_mc {g : DepGraph} {s : SpanningForestState} (hg : GraphWF g) (hI : Inv g s)
    {t b : Nat} (ht : s.isChunk t) (hb : s.isChunk b) (htb : t ≠ b) {x0 y0 : Nat}
    (hx0 : s.slot x0 = t) (hy0 : s.slot y0 = b) (hr : redpar g x0 y0) :
    Inv g (s.mergeChunks t b).1 ∧ (s.mergeChunks t b).2 = b ∧
    (∀ j, (s.mergeChunks t b).1.isChunk j ↔ s.isChunk j ∧ j ≠ t) ∧
    (∀ x, inV g x → ((s.mergeChunks t b).1.slot x = b ↔ s.slot x = t ∨ s.slot x = b)) ∧
    (∀ x, inV g x → s.slot x ≠ t → (s.mergeChunks t b).1.slot x = s.slot x) ∧
    (∃ u v, inV g u ∧ inV g v ∧ s.slot u = t ∧ s.slot v = b ∧ (s.mergeChunks t b).1.act = edgePlus s.act u v) ∧
    ((s.mergeChunks t b).1.info b).feerate = FeeFrac.add (s.info t).feerate (s.info b).feerate ∧
    (s.mergeChunks t b).1.suboptimalChunks = s.suboptimalChunks ∧
    (s.mergeChunks t b).1.suboptimalIdxs = s.suboptimalIdxs ∧
    (s.mergeChunks t b).1.numTx = s.numTx := by
  have hmt := imw_isChunk_mem_iff hI ht
  have hmb := imw_isChunk_mem_iff hI hb
  obtain ⟨u, v, hu, hv, huv, hI', hact, hslot, hres, hchunk, hq1, hq2, -, hnt⟩ :=
    mergeChunks_spec hg hI ht hb htb
      ⟨x0, y0, (hmt x0).mpr ⟨redpar_parent_inV hg hr, hx0⟩, (hmb y0).mpr ⟨hr.1, hy0⟩, hr⟩
  have hslot2 : ∀ x, inV g x → ((s.mergeChunks t b).1.slot x = b ↔ s.slot x = t ∨ s.slot x = b) := by
    intro x hx
    rw [hslot x hx]
    by_cases hm : maskHas (s.info t).transactions x = true
    · rw [ite_eq_left hm]
      exact ⟨fun _ => Or.inl ((hmt x).mp hm).2, fun _ => rfl⟩
    · rw [ite_eq_right hm]
      have : s.slot x ≠ t := fun h => hm ((hmt x).mpr ⟨hx, h⟩)
      exact ⟨Or.inr, fun h => h.resolve_left this⟩
  have hbC : (s.mergeChunks t b).1.isChunk b := (hchunk b).mpr ⟨hb, fun h => htb h.symm⟩
  refine ⟨hI', hres, hchunk, hslot2, ?_, ⟨u, v, ((hmt u).mp hu).1, ((hmb v).mp hv).1,
    ((hmt u).mp hu).2, ((hmb v).mp hv).2, hact⟩, ?_, hq1, hq2, hnt⟩
  · intro x hx hxt
    rw [hslot x hx, ite_eq_right (fun h => hxt ((hmt x).mp h).2)]
  · rw [imw_info_fee hI' hbC, imw_info_fee hI ht, imw_info_fee hI hb, ← maskFee_or]
    · congr 1
      apply mask_ext_iff
      intro y
      rw [imw_isChunk_mem_iff hI' hbC, maskHas_or_iff, hmt, hmb]
      constructor
      · rintro ⟨hy, h⟩
        rcases (hslot2 y hy).mp h with h | h
        · exact Or.inl ⟨hy, h⟩
        · exact Or.inr ⟨hy, h⟩
      · rintro (⟨hy, h⟩ | ⟨hy, h⟩)
        · exact ⟨hy, (hslot2 y hy).mpr (Or.inl h)⟩
        · exact ⟨hy, (hslot2 y hy).mpr (Or.inr h)⟩
    · intro y h1
      cases h2 : maskHas (s.info b).transactions y
      · rfl
      · exact absurd (((hmt y).mp h1).2.symm.trans ((hmb y).mp h2).2) htb

theorem imw_mcd_false (s : SpanningForestState) (k m : Nat) :
    s.mergeChunksDirected false k m = s.mergeChunks m k := rfl

theorem imw_mcd_true (s : SpanningForestState) (k m : Nat) :
    s.mergeChunksDirected true k m = s.mergeChunks k m := rfl

theorem imw_md {g : DepGraph} {s : SpanningForestState} (hg : GraphWF g) (hI : Inv g s)
    {k m : Nat} (hk : s.isChunk k) (hm : s.isChunk m) (hmk : m ≠ k) {d : Bool} {y0 v0 : Nat}
    (hy0 : s.slot y0 = m) (hv0 : s.slot v0 = k) (hr : imwRel g d y0 v0) :
    Inv g (s.mergeChunksDirected d k m).1 ∧
    ((s.mergeChunksDirected d k m).2 = k ∨ (s.mergeChunksDirected d k m).2 = m) ∧
    (∀ j, (s.mergeChunksDirected d k m).1.isChunk j ↔
      (s.isChunk j ∧ j ≠ k ∧ j ≠ m) ∨ j = (s.mergeChunksDirected d k m).2) ∧
    (∀ x, inV g x → ((s.mergeChunksDirected d k m).1.slot x = (s.mergeChunksDirected d k m).2 ↔
      s.slot x = k ∨ s.slot x = m)) ∧
    (∀ x, inV g x → s.slot x ≠ k → s.slot x ≠ m → (s.mergeChunksDirected d k m).1.slot x = s.slot x) ∧
    (∃ u v, inV g u ∧ inV g v ∧ (s.slot u = k ∨ s.slot u = m) ∧ (s.slot v = k ∨ s.slot v = m) ∧
      (s.mergeChunksDirected d k m).1.act = edgePlus s.act u v) ∧
    ((s.mergeChunksDirected d k m).1.info (s.mergeChunksDirected d k m).2).feerate =
      FeeFrac.add (s.info k).feerate (s.info m).feerate ∧
    (s.mergeChunksDirected d k m).1.suboptimalChunks = s.suboptimalChunks ∧
    (s.mergeChunksDirected d k m).1.suboptimalIdxs = s.suboptimalIdxs ∧
    (s.mergeChunksDirected d k m).1.numTx = s.numTx := by
  cases d
  · rw [imw_mcd_false]
    obtain ⟨hI', hres, hch, hsl, hsl2, ⟨u, v, hu, hv, hsu, hsv, hact⟩, hfee, hq1, hq2, hnt⟩ :=
      imw_mc hg hI hm hk hmk hy0 hv0 hr
    rw [hres]
    refine ⟨hI', Or.inl rfl, ?_, ?_, fun x hx h1 h2 => hsl2 x hx h2,
      ⟨u, v, hu, hv, Or.inr hsu, Or.inl hsv, hact⟩, ?_, hq1, hq2, hnt⟩
    · intro j
      rw [hch j]
      constructor
      · rintro ⟨h1, h2⟩
        by_cases hjk : j = k
        · exact Or.inr hjk
        · exact Or.inl ⟨h1, hjk, h2⟩
      · rintro (⟨h1, _, h2⟩ | rfl)
        · exact ⟨h1, h2⟩
        · exact ⟨hk, fun h => hmk h.symm⟩
    · intro x hx
      rw [hsl x hx]
      exact Or.comm
    · rw [hfee, imw_add_comm]
  · rw [imw_mcd_true]
    obtain ⟨hI', hres, hch, hsl, hsl2, ⟨u, v, hu, hv, hsu, hsv, hact⟩, hfee, hq1, hq2, hnt⟩ :=
      imw_mc hg hI hk hm (fun h => hmk h.symm) hv0 hy0 hr
    rw [hres]
    refine ⟨hI', Or.inr rfl, ?_, hsl, fun x hx h1 _ => hsl2 x hx h1,
      ⟨u, v, hu, hv, Or.inl hsu, Or.inr hsv, hact⟩, hfee, hq1, hq2, hnt⟩
    intro j
    rw [hch j]
    constructor
    · rintro ⟨h1, h2⟩
      by_cases hjm : j = m
      · exact Or.inr hjm
      · exact Or.inl ⟨h1, h2, hjm⟩
    · rintro (⟨h1, h2, _⟩ | rfl)
      · exact ⟨h1, h2⟩
      · exact ⟨hm, hmk⟩

theorem imw_frs_two {s s2 : SpanningForestState} {k m k' : Nat} (hk : s.isChunk k) (hm : s.isChunk m)
    (hmk : m ≠ k) (hk' : k' = k ∨ k' = m)
    (hch : ∀ j, s2.isChunk j ↔ (s.isChunk j ∧ j ≠ k ∧ j ≠ m) ∨ j = k')
    (hinfo : ∀ j, s.isChunk j → j ≠ k → j ≠ m → (s2.info j).feerate = (s.info j).feerate) :
    ∃ R1, s.chunkFrs.Perm ((s.info k).feerate :: (s.info m).feerate :: R1) ∧
      s2.chunkFrs.Perm ((s2.info k').feerate :: R1) := by
  let L' := (maskToList s.chunkIdxs).filter (fun j => decide (j ≠ k ∧ j ≠ m))
  have hL'nd : L'.Nodup := List.filter_sublist.nodup (maskToList_nodup _)
  have hmemL' : ∀ j, j ∈ L' ↔ s.isChunk j ∧ j ≠ k ∧ j ≠ m := by
    intro j
    simp only [L', List.mem_filter, mem_maskToList_iff, decide_eq_true_eq]
    rfl
  refine ⟨L'.map (fun j => (s.info j).feerate), ?_, ?_⟩
  · have h := imw_chunkFrs_perm (st := s) (l := k :: m :: L') ?_ ?_
    · exact h
    · refine List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_, hL'nd⟩⟩
      · intro h
        rcases List.mem_cons.mp h with h | h
        · exact hmk h.symm
        · exact ((hmemL' k).mp h).2.1 rfl
      · intro h
        exact ((hmemL' m).mp h).2.2 rfl
    · intro j
      simp only [List.mem_cons]
      constructor
      · intro hj
        by_cases h1 : j = k
        · exact Or.inl h1
        · by_cases h2 : j = m
          · exact Or.inr (Or.inl h2)
          · exact Or.inr (Or.inr ((hmemL' j).mpr ⟨hj, h1, h2⟩))
      · rintro (rfl | rfl | h)
        · exact hk
        · exact hm
        · exact ((hmemL' j).mp h).1
  · have h := imw_chunkFrs_perm (st := s2) (l := k' :: L') ?_ ?_
    · refine h.trans ?_
      simp only [List.map_cons]
      refine List.Perm.cons _ ?_
      rw [List.map_congr_left (fun j hj => hinfo j ((hmemL' j).mp hj).1 ((hmemL' j).mp hj).2.1
        ((hmemL' j).mp hj).2.2)]
    · refine List.nodup_cons.mpr ⟨?_, hL'nd⟩
      intro h
      have := (hmemL' k').mp h
      rcases hk' with rfl | rfl
      · exact this.2.1 rfl
      · exact this.2.2 rfl
    · intro j
      rw [hch j, List.mem_cons, hmemL']
      exact Or.comm

theorem imw_mergeOk_iff (d : Bool) (a b : FeeFrac) : mergeOk d a b = true ↔ imwLe d b a := by
  cases d <;> exact Iff.rfl

theorem imw_candBetter_iff (d : Bool) (a b : FeeFrac) : candBetter d a b = true ↔ imwLe d a b := by
  cases d <;> exact Iff.rfl

structure imwPI (g : DepGraph) (d : Bool) (c0 : FeeFrac) (Ex : Nat → Prop) (s : SpanningForestState)
    (k : Nat) : Prop where
  inv : Inv g s
  chunk : s.isChunk k
  c0pos : 0 < c0.size
  u0 : ∀ x y, imwRel g d x y → s.slot x ≠ s.slot y → s.slot x ≠ k → s.slot y ≠ k → ¬Ex x → ¬Ex y →
    imwLt d (s.rate y) (s.rate x)
  u1 : ∀ u w, imwDpar g d s k u → imwDchild g d s k w → imwLt d (s.rate w) (s.rate u)
  u4 : ∀ w, imwDchild g d s k w → imwLt d (s.rate w) (s.info k).feerate
  u7 : ∀ u, imwDpar g d s k u → imwLt d c0 (s.rate u)
  u9 : imwLt d c0 (s.info k).feerate
  e0 : ∀ x, Ex x → inV g x ∧ imwLt d (s.rate x) c0
  e1 : ∀ x y, Ex x → imwRel g d x y → s.slot y ≠ s.slot x → imwLt d (s.rate y) c0
  e2 : ∀ x y, Ex x → imwRel g d y x → s.slot y ≠ s.slot x → imwLt d c0 (s.rate y)

structure imwPO (g : DepGraph) (d : Bool) (c0 : FeeFrac) (Ex : Nat → Prop) (s : SpanningForestState)
    (k : Nat) (sf : SpanningForestState) (kf : Nat) : Prop where
  inv : Inv g sf
  chunk : sf.isChunk kf
  strict : ∀ x y, imwRel g d x y → sf.slot x ≠ sf.slot y → ¬Ex x → ¬Ex y → imwLt d (sf.rate y) (sf.rate x)
  u9 : imwLt d c0 (sf.info kf).feerate
  e0 : ∀ x, Ex x → inV g x ∧ imwLt d (sf.rate x) c0
  e1 : ∀ x y, Ex x → imwRel g d x y → sf.slot y ≠ sf.slot x → imwLt d (sf.rate y) c0
  e2 : ∀ x y, Ex x → imwRel g d y x → sf.slot y ≠ sf.slot x → imwLt d c0 (sf.rate y)
  frame : ∀ x, inV g x → sf.slot x ≠ kf → imwFrz g s sf x ∧ s.slot x ≠ k
  q1 : sf.suboptimalChunks = s.suboptimalChunks
  q2 : sf.suboptimalIdxs = s.suboptimalIdxs
  ntx : sf.numTx = s.numTx
  frs : ∃ ms R, s.chunkFrs.Perm ((s.info k).feerate :: ms ++ R) ∧ sf.chunkFrs.Perm ((sf.info kf).feerate :: R) ∧
    imwChain d (s.info k).feerate ms ∧ (∀ m ∈ ms, imwLt d c0 m) ∧ AllPos ms ∧
    (sf.info kf).feerate = FeeFrac.add (s.info k).feerate (sumFeeFrac ms) ∧
    ∀ lb, 0 < lb.size → (∀ u, imwDpar g d s k u → imwLe d lb (s.rate u)) → ∀ m ∈ ms, imwLe d lb m

theorem imw_rate_of_slot {s : SpanningForestState} {x k : Nat} (h : s.slot x = k) :
    s.rate x = (s.info k).feerate := by
  unfold SpanningForestState.rate; rw [h]

theorem imw_step {g : DepGraph} {d : Bool} {c0 : FeeFrac} {Ex : Nat → Prop} {s : SpanningForestState}
    {k : Nat} (hg : GraphWF g) (hP : imwPI g d c0 Ex s k) {s1 : SpanningForestState}
    (hI1 : Inv g s1) (hsl : s1.slot = s.slot) (hac : s1.act = s.act) (hin : s1.info = s.info)
    (hch : s1.isChunk = s.isChunk) (hq1 : s1.suboptimalChunks = s.suboptimalChunks)
    (hq2 : s1.suboptimalIdxs = s.suboptimalIdxs) (hnt : s1.numTx = s.numTx)
    {m : Nat} (hreach : s.reachChunk d k m) (hmk : m ≠ k)
    (hok : imwLe d (s.info m).feerate (s.info k).feerate)
    (hbest : ∀ m', s.reachChunk d k m' → imwLe d (s.info m').feerate (s.info k).feerate →
      imwLe d (s.info m).feerate (s.info m').feerate)
    {s2 : SpanningForestState} {k' : Nat} (hR : s1.mergeChunksDirected d k m = (s2, k')) :
    imwPI g d c0 Ex s2 k' ∧
    (∀ x, inV g x → s2.slot x ≠ k' → imwFrz g s s2 x ∧ s.slot x ≠ k) ∧
    (∃ R1, s.chunkFrs.Perm ((s.info k).feerate :: (s.info m).feerate :: R1) ∧
      s2.chunkFrs.Perm ((s2.info k').feerate :: R1)) ∧
    (s2.info k').feerate = FeeFrac.add (s.info k).feerate (s.info m).feerate ∧
    imwLt d c0 (s.info m).feerate ∧ 0 < (s.info m).feerate.size ∧
    (∀ u, imwDpar g d s2 k' u → imwLe d (s.info m).feerate (s2.rate u)) ∧
    (∀ lb, 0 < lb.size → (∀ u, imwDpar g d s k u → imwLe d lb (s.rate u)) →
      imwLe d lb (s.info m).feerate ∧ ∀ u, imwDpar g d s2 k' u → imwLe d lb (s2.rate u)) ∧
    s2.suboptimalChunks = s.suboptimalChunks ∧ s2.suboptimalIdxs = s.suboptimalIdxs ∧ s2.numTx = s.numTx := by
  have hI := hP.inv
  have hc0 := hP.c0pos
  obtain ⟨y0, hdy0, hy0m⟩ := imw_dpar_of_reachChunk hg hI hP.chunk hreach
  have hdy0' := hdy0
  obtain ⟨hy0V, hy0k, v0, hv0k, hr0⟩ := hdy0
  have hm : s.isChunk m := hreach.1
  have H := imw_md hg hI1 (by rw [hch]; exact hP.chunk) (by rw [hch]; exact hm) hmk (d := d)
    (by rw [hsl]; exact hy0m) (by rw [hsl]; exact hv0k) hr0
  rw [hR] at H
  dsimp only at H
  obtain ⟨hI2, hk', hch2, hcur, hkeep, ⟨u1, v1, _, _, hu1, hv1, hact2⟩, hfee, hq1', hq2', hnt'⟩ := H
  rw [hsl] at hcur hkeep hu1 hv1
  rw [hch] at hch2
  rw [hin] at hfee
  rw [hac] at hact2
  rw [hq1] at hq1'
  rw [hq2] at hq2'
  rw [hnt] at hnt'
  have hrkP : 0 < (s.info k).feerate.size := imw_info_pos hg hI hP.chunk
  have hrmP : 0 < (s.info m).feerate.size := imw_info_pos hg hI hm
  have hrateP : ∀ x, inV g x → 0 < (s.rate x).size := fun x hx => imw_rate_pos hg hI hx
  have hrm : s.rate y0 = (s.info m).feerate := imw_rate_of_slot hy0m
  have hrk : ∀ v, s.slot v = k → s.rate v = (s.info k).feerate := fun v h => imw_rate_of_slot h
  have hc0m : imwLt d c0 (s.info m).feerate := by
    have := hP.u7 y0 hdy0'
    rw [hrm] at this
    exact this
  have hmed := imwLe_mediant hok
  have hk'P : 0 < (FeeFrac.add (s.info k).feerate (s.info m).feerate).size := by
    simp only [FeeFrac.add]; omega
  have hc0k' : imwLt d c0 (FeeFrac.add (s.info k).feerate (s.info m).feerate) :=
    imwLt_le_trans hc0 hrmP hk'P hc0m hmed.1
  have hBest : ∀ u, imwDpar g d s k u → imwLe d (s.info m).feerate (s.rate u) := by
    intro u hu
    by_cases h : imwLe d (s.rate u) (s.info k).feerate
    · exact hbest _ (imw_reachChunk_of_dpar hg hI hP.chunk hu) h
    · exact imwLe_of_lt (imwLe_lt_trans hrmP hrkP (hrateP u hu.1) hok (imwLt_of_not_le h))
  have hExk : ∀ x, Ex x → s.slot x ≠ k := by
    intro x hx h
    have := (hP.e0 x hx).2
    rw [hrk x h] at this
    exact imwLt_asymm this hP.u9
  have hExm : ∀ x, Ex x → s.slot x ≠ m := by
    intro x hx h
    have := (hP.e0 x hx).2
    rw [imw_rate_of_slot h] at this
    exact imwLt_asymm this hc0m
  have hFrz : ∀ x, inV g x → s2.slot x ≠ k' → s.slot x ≠ k ∧ s.slot x ≠ m ∧ s2.slot x = s.slot x ∧
      imwFrz g s s2 x ∧ s2.rate x = s.rate x := by
    intro x hx h2
    have hnot : ¬(s.slot x = k ∨ s.slot x = m) := fun h => h2 ((hcur x hx).mpr h)
    have hxk : s.slot x ≠ k := fun h => hnot (Or.inl h)
    have hxm : s.slot x ≠ m := fun h => hnot (Or.inr h)
    have hs2 := hkeep x hx hxk hxm
    have hF : imwFrz g s s2 x := by
      refine ⟨hs2, fun y hy hyx => ?_⟩
      have hyn : s.slot y ≠ k ∧ s.slot y ≠ m := by
        rcases hyx with h | h
        · rw [h]; exact ⟨hxk, hxm⟩
        · have : ¬(s.slot y = k ∨ s.slot y = m) := fun h' => h2 (h.symm.trans ((hcur y hy).mpr h'))
          exact ⟨fun h' => this (Or.inl h'), fun h' => this (Or.inr h')⟩
      have hy2 := hkeep y hy hyn.1 hyn.2
      have hyx' : s.slot y = s.slot x := by
        rcases hyx with h | h
        · exact h
        · rw [← hy2, ← hs2]; exact h
      refine ⟨hyx', by rw [hy2, hs2]; exact hyx', fun b => ?_⟩
      rw [hact2]
      have hyu : y ≠ u1 := by
        intro h; subst h
        rcases hu1 with h | h
        · exact hyn.1 h
        · exact hyn.2 h
      have hyv : y ≠ v1 := by
        intro h; subst h
        rcases hv1 with h | h
        · exact hyn.1 h
        · exact hyn.2 h
      unfold edgePlus
      exact ⟨⟨Or.inl, fun h => h.resolve_right (fun h' => hyu h'.1)⟩,
        ⟨Or.inl, fun h => h.resolve_right (fun h' => hyv h'.2)⟩⟩
    exact ⟨hxk, hxm, hs2, hF, imwFrz_rate hI hI2 hx hF⟩
  have hExn : ∀ x, Ex x → s2.slot x ≠ k' := by
    intro x hx h
    rcases (hcur x (hP.e0 x hx).1).mp h with h | h
    · exact hExk x hx h
    · exact hExm x hx h
  have hdpar2 : ∀ u, imwDpar g d s2 k' u → (imwDpar g d s k u ∨ imwLt d (s.info m).feerate (s.rate u)) ∧
      s2.rate u = s.rate u := by
    rintro u ⟨hu, hu2, v, hv2, hrel⟩
    obtain ⟨huk, hum, _, _, hur⟩ := hFrz u hu hu2
    refine ⟨?_, hur⟩
    have hvV := (imwRel_inV hg hrel).2
    rcases (hcur v hvV).mp hv2 with hv | hv
    · exact Or.inl ⟨hu, huk, v, hv, hrel⟩
    · right
      have hnEv : ¬Ex v := fun h => hExm v h hv
      have hnEu : ¬Ex u := by
        intro h
        have := hP.e1 u v h hrel (by rw [hv]; exact fun e => hum e.symm)
        rw [imw_rate_of_slot hv] at this
        exact imwLt_asymm this hc0m
      have := hP.u0 u v hrel (by rw [hv]; exact hum) huk (by rw [hv]; exact hmk) hnEu hnEv
      rw [imw_rate_of_slot hv] at this
      exact this
  have hdch2 : ∀ w, imwDchild g d s2 k' w → imwLt d (s.rate w) (s.info m).feerate ∧ s2.rate w = s.rate w := by
    rintro w ⟨hw, hw2, v, hv2, hrel⟩
    obtain ⟨hwk, hwm, _, _, hwr⟩ := hFrz w hw hw2
    refine ⟨?_, hwr⟩
    have hvV := (imwRel_inV hg hrel).1
    rcases (hcur v hvV).mp hv2 with hv | hv
    · have := hP.u1 y0 w hdy0' ⟨hw, hwk, v, hv, hrel⟩
      rw [hrm] at this
      exact this
    · by_cases hEw : Ex w
      · exact imwLt_trans (hrateP w hw) hc0 hrmP (hP.e0 w hEw).2 hc0m
      · have hnEv : ¬Ex v := fun h => hExm v h hv
        have := hP.u0 v w hrel (by rw [hv]; exact fun e => hwm e.symm) (by rw [hv]; exact hmk) hwk hnEv hEw
        rw [imw_rate_of_slot hv] at this
        exact this
  have hdparLe : ∀ u, imwDpar g d s2 k' u → imwLe d (s.info m).feerate (s2.rate u) := by
    intro u hu
    obtain ⟨h, hr⟩ := hdpar2 u hu
    rw [hr]
    rcases h with h | h
    · exact hBest u h
    · exact imwLe_of_lt h
  have hk'chunk : s2.isChunk k' := (hch2 k').mpr (Or.inr rfl)
  have hrk'eq : ∀ v, s2.slot v = k' → s2.rate v = FeeFrac.add (s.info k).feerate (s.info m).feerate := by
    intro v h
    rw [imw_rate_of_slot h, hfee]
  refine ⟨⟨hI2, hk'chunk, hc0, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    fun x hx h => ⟨(hFrz x hx h).2.2.2.1, (hFrz x hx h).1⟩, ?_, hfee, hc0m, hrmP, hdparLe, ?_,
    hq1', hq2', hnt'⟩
  · intro x y hrel hxy hx2 hy2 hnx hny
    have ⟨hxV, hyV⟩ := imwRel_inV hg hrel
    obtain ⟨hxk, _, hxs, _, hxr⟩ := hFrz x hxV hx2
    obtain ⟨hyk, _, hys, _, hyr⟩ := hFrz y hyV hy2
    rw [hxr, hyr]
    exact hP.u0 x y hrel (by rw [← hxs, ← hys]; exact hxy) hxk hyk hnx hny
  · intro u w hu hw
    obtain ⟨hu1', hur⟩ := hdpar2 u hu
    obtain ⟨hw1, hwr⟩ := hdch2 w hw
    rw [hur, hwr]
    refine imwLt_le_trans (hrateP w hw.1) hrmP (hrateP u hu.1) hw1 ?_
    rcases hu1' with h | h
    · exact hBest u h
    · exact imwLe_of_lt h
  · intro w hw
    obtain ⟨hw1, hwr⟩ := hdch2 w hw
    rw [hwr, hfee]
    exact imwLt_le_trans (hrateP w hw.1) hrmP hk'P hw1 hmed.1
  · intro u hu
    obtain ⟨h, hur⟩ := hdpar2 u hu
    rw [hur]
    rcases h with h | h
    · exact hP.u7 u h
    · exact imwLt_trans hc0 hrmP (hrateP u hu.1) hc0m h
  · rw [hfee]; exact hc0k'
  · intro x hx
    obtain ⟨hxV, hlt⟩ := hP.e0 x hx
    obtain ⟨-, -, -, -, hxr⟩ := hFrz x hxV (hExn x hx)
    exact ⟨hxV, by rw [hxr]; exact hlt⟩
  · intro x y hx hrel hyx
    have hxV := (hP.e0 x hx).1
    have hyV := (imwRel_inV hg hrel).2
    obtain ⟨hxk, hxm, hxs, _, _⟩ := hFrz x hxV (hExn x hx)
    by_cases hy2 : s2.slot y = k'
    · exfalso
      rcases (hcur y hyV).mp hy2 with h | h
      · have := hP.e1 x y hx hrel (by rw [h]; exact fun e => hxk e.symm)
        rw [hrk y h] at this
        exact imwLt_asymm this hP.u9
      · have := hP.e1 x y hx hrel (by rw [h]; exact fun e => hxm e.symm)
        rw [imw_rate_of_slot h] at this
        exact imwLt_asymm this hc0m
    · obtain ⟨-, -, hys, _, hyr⟩ := hFrz y hyV hy2
      rw [hyr]
      exact hP.e1 x y hx hrel (by rw [← hxs, ← hys]; exact hyx)
  · intro x y hx hrel hyx
    have hxV := (hP.e0 x hx).1
    have hyV := (imwRel_inV hg hrel).1
    obtain ⟨_, _, hxs, _, _⟩ := hFrz x hxV (hExn x hx)
    by_cases hy2 : s2.slot y = k'
    · rw [hrk'eq y hy2]; exact hc0k'
    · obtain ⟨-, -, hys, _, hyr⟩ := hFrz y hyV hy2
      rw [hyr]
      exact hP.e2 x y hx hrel (by rw [← hxs, ← hys]; exact hyx)
  · refine imw_frs_two hP.chunk hm hmk hk' hch2 (fun j hj hjk hjm => ?_)
    obtain ⟨_, x, hx, rfl⟩ := hI.chunkSlot j hj
    have h2 : s2.slot x ≠ k' := by
      intro h
      rcases (hcur x hx).mp h with h | h
      · exact hjk h
      · exact hjm h
    obtain ⟨-, -, hxs, _, hxr⟩ := hFrz x hx h2
    unfold SpanningForestState.rate at hxr
    rw [hxs] at hxr
    exact hxr
  · intro lb hlb hlbP
    have h1 : imwLe d lb (s.info m).feerate := by
      have := hlbP y0 hdy0'
      rw [hrm] at this
      exact this
    refine ⟨h1, fun u hu => ?_⟩
    obtain ⟨h, hur⟩ := hdpar2 u hu
    rw [hur]
    rcases h with h | h
    · exact hlbP u h
    · exact imwLe_of_lt (imwLe_lt_trans hlb hrmP (hrateP u hu.1) h1 h)

theorem imw_inv_rc {g : DepGraph} {s : SpanningForestState} (hI : Inv g s) (r : RngState) (c : Nat) :
    Inv g { s with rngState := r, cost := c } :=
  { txIdxs := hI.txIdxs, posRange := hI.posRange, numTx := hI.numTx, parents := hI.parents,
    children := hI.children, szChunk := hI.szChunk, szAct := hI.szAct, szDep := hI.szDep,
    szDepRow := hI.szDepRow, szInfo := hI.szInfo, szUp := hI.szUp, szDown := hI.szDown,
    actEdge := hI.actEdge, forest := hI.forest, chunk := hI.chunk, slotConn := hI.slotConn,
    chunkSlot := hI.chunkSlot, dep := hI.dep, depInj := hI.depInj, up := hI.up, down := hI.down }

theorem imw_stopPO {g : DepGraph} {d : Bool} {c0 : FeeFrac} {Ex : Nat → Prop} {s : SpanningForestState}
    {k : Nat} (hg : GraphWF g) (hP : imwPI g d c0 Ex s k) {s1 : SpanningForestState}
    (hI1 : Inv g s1) (hsl : s1.slot = s.slot) (hac : s1.act = s.act) (hin : s1.info = s.info)
    (hch : s1.isChunk = s.isChunk) (hfrs : s1.chunkFrs = s.chunkFrs)
    (hq1 : s1.suboptimalChunks = s.suboptimalChunks)
    (hq2 : s1.suboptimalIdxs = s.suboptimalIdxs) (hnt : s1.numTx = s.numTx)
    (hstop : ∀ m', s.reachChunk d k m' → ¬imwLe d (s.info m').feerate (s.info k).feerate) :
    imwPO g d c0 Ex s k s1 k := by
  have hI := hP.inv
  have hrate : s1.rate = s.rate := by
    funext x; unfold SpanningForestState.rate; rw [hsl, hin]
  have hstr : ∀ x y, imwRel g d x y → s.slot x ≠ s.slot y → ¬Ex x → ¬Ex y →
      imwLt d (s.rate y) (s.rate x) := by
    intro x y hrel hxy hnx hny
    have ⟨hxV, hyV⟩ := imwRel_inV hg hrel
    by_cases hx : s.slot x = k
    · rw [imw_rate_of_slot hx]
      exact hP.u4 y ⟨hyV, fun h => hxy (hx.trans h.symm), x, hx, hrel⟩
    · by_cases hy : s.slot y = k
      · rw [imw_rate_of_slot hy]
        have hd : imwDpar g d s k x := ⟨hxV, hx, y, hy, hrel⟩
        exact imwLt_of_not_le (hstop _ (imw_reachChunk_of_dpar hg hI hP.chunk hd))
      · exact hP.u0 x y hrel hxy hx hy hnx hny
  have hmem := imw_mem_chunkFrs hP.chunk
  obtain ⟨l1, l2, hl⟩ := List.append_of_mem hmem
  refine ⟨hI1, by rw [hch]; exact hP.chunk, ?_, by rw [hin]; exact hP.u9, ?_, ?_, ?_, ?_,
    hq1, hq2, hnt, ⟨[], l1 ++ l2, ?_, ?_, trivial, by simp, by simp [AllPos], ?_, by simp⟩⟩
  · rw [hrate, hsl]; exact hstr
  · rw [hrate]; exact hP.e0
  · rw [hrate, hsl]; exact hP.e1
  · rw [hrate, hsl]; exact hP.e2
  · intro x hx h
    refine ⟨⟨by rw [hsl], fun y _ hyx => ?_⟩, by rw [hsl] at h; exact h⟩
    rw [hsl] at hyx ⊢
    have h' : s.slot y = s.slot x := by rcases hyx with h | h <;> exact h
    refine ⟨h', h', fun b => ?_⟩
    rw [hac]
    exact ⟨Iff.rfl, Iff.rfl⟩
  · rw [hl]; exact List.perm_middle
  · rw [hfrs, hin, hl]; exact List.perm_middle
  · rw [hin]
    simp only [sumFeeFrac, FeeFrac.add, FeeFrac.empty, Int.add_zero]

theorem imw_seq {g : DepGraph} {d : Bool} {c0 : FeeFrac} {Ex : Nat → Prop} (hg : GraphWF g) :
    ∀ (fuel : Nat) (s : SpanningForestState) (k : Nat), imwPI g d c0 Ex s k → s.chunkFrs.length ≤ fuel →
      imwPO g d c0 Ex s k (s.mergeSequenceAux d k fuel).1 (s.mergeSequenceAux d k fuel).2 := by
  intro fuel
  induction fuel with
  | zero =>
    intro s k hP hlen
    exfalso
    have := List.length_pos_of_mem (imw_mem_chunkFrs hP.chunk)
    omega
  | succ fuel ih =>
    intro s k hP hlen
    obtain ⟨⟨r, c, hpe⟩, hsome, hnone⟩ := pickMergeCandidate_spec hg hP.inv hP.chunk d
    rcases hpk : s.pickMergeCandidate d k with ⟨s1, _ | m⟩
    · rw [hpk] at hpe hnone
      dsimp only at hpe hnone
      have hstop := hnone rfl
      have hunf : s.mergeSequenceAux d k (fuel + 1) = (s1, k) := by
        simp only [SpanningForestState.mergeSequenceAux, SpanningForestState.mergeStep, hpk]
      rw [hunf]
      subst hpe
      exact imw_stopPO hg hP (imw_inv_rc hP.inv r c) rfl rfl rfl rfl rfl rfl rfl rfl
        (fun m' hm' h => by have h2 := (imw_mergeOk_iff d _ _).mpr h; rw [hstop m' hm'] at h2; exact Bool.noConfusion h2)
    · rw [hpk] at hpe hsome
      dsimp only at hpe hsome
      obtain ⟨hreach, hmk, hok, hbest⟩ := hsome m rfl
      have hunf : s.mergeSequenceAux d k (fuel + 1) =
          (s1.mergeChunksDirected d k m).1.mergeSequenceAux d (s1.mergeChunksDirected d k m).2 fuel := by
        simp only [SpanningForestState.mergeSequenceAux, SpanningForestState.mergeStep, hpk]
      rw [hunf]
      rcases hR : s1.mergeChunksDirected d k m with ⟨s2, k'⟩
      dsimp only
      subst hpe
      obtain ⟨hP2, hfr2, ⟨R1, hp1, hp2⟩, hfee, hc0m, hrmP, hdparLe, hlb, hq1, hq2, hnt⟩ :=
        imw_step hg hP (imw_inv_rc hP.inv r c) rfl rfl rfl rfl rfl rfl rfl hreach hmk
          ((imw_mergeOk_iff d _ _).mp hok)
          (fun m' h1 h2 => (imw_candBetter_iff d _ _).mp (hbest m' h1 ((imw_mergeOk_iff d _ _).mpr h2))) hR
      have hlen2 : s2.chunkFrs.length ≤ fuel := by
        have e1 := hp1.length_eq
        have e2 := hp2.length_eq
        simp only [List.length_cons] at e1 e2
        omega
      have hO := ih s2 k' hP2 hlen2
      obtain ⟨ms, R, hpa, hpb, hchn, hgt, hpos, hsum, hlb'⟩ := hO.frs
      refine ⟨hO.inv, hO.chunk, hO.strict, hO.u9, hO.e0, hO.e1, hO.e2, ?_, hO.q1.trans hq1,
        hO.q2.trans hq2, hO.ntx.trans hnt, ⟨(s.info m).feerate :: ms, R, ?_, hpb, ?_, ?_, ?_, ?_, ?_⟩⟩
      · intro x hx h
        obtain ⟨hF, h2⟩ := hO.frame x hx h
        obtain ⟨hF1, h1⟩ := hfr2 x hx h2
        exact ⟨imwFrz_trans hF1 hF, h1⟩
      · have h3 : R1.Perm (ms ++ R) := (hp2.symm.trans hpa).cons_inv
        exact hp1.trans (List.Perm.cons _ (List.Perm.cons _ h3))
      · refine ⟨(imw_mergeOk_iff d _ _).mp hok, hlb' _ hrmP hdparLe, ?_⟩
        rw [← hfee]; exact hchn
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hc0m
        · exact hgt x hx
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hrmP
        · exact hpos x hx
      · rw [hsum, hfee, imw_add_assoc]; rfl
      · intro lb hlbpos hlbP x hx
        obtain ⟨h1, h2⟩ := hlb lb hlbpos hlbP
        rcases List.mem_cons.mp hx with rfl | hx
        · exact h1
        · exact hlb' lb hlbpos h2 x hx

theorem imw_legendre (C T B : FeeFrac) (ds es rest : List FeeFrac) (hTpos : 0 < T.size)
    (hBpos : 0 < B.size) (hdsPos : AllPos ds) (hesPos : AllPos es) (hsplit : C = FeeFrac.add T B)
    (hTgtC : feeRateLt C T = true) (hdsGtC : ∀ d ∈ ds, feeRateLt C d = true)
    (hesLtC : ∀ e ∈ es, feeRateLt e C = true) (hup : UpwardMergeChain T ds)
    (hdown : DownwardMergeChain B es) (p q : Int) (hq : 0 < q) :
    legendreExcess (C :: ds ++ es ++ rest) p q ≤
      legendreExcess (FeeFrac.add T (sumFeeFrac ds) :: FeeFrac.add B (sumFeeFrac es) :: rest) p q := by
  have hCpos : 0 < C.size := by
    have hT := hTpos; have hB := hBpos
    rw [hsplit]; simp [FeeFrac.add]; omega
  let T' := FeeFrac.add T (sumFeeFrac ds)
  let B' := FeeFrac.add B (sumFeeFrac es)
  have hT'pos : 0 < T'.size := by
    have hT := hTpos
    have := Common.ChunkLinearize.allPos_sum_nonneg ds hdsPos
    simp only [T', FeeFrac.add]; omega
  have hB'pos : 0 < B'.size := by
    have hB := hBpos
    have := Common.ChunkLinearize.allPos_sum_nonneg es hesPos
    simp only [B', FeeFrac.add]; omega
  have hBltC : feeRateLt B C = true := by
    have h1 := hTgtC
    rw [hsplit] at h1 ⊢
    unfold feeRateLt at h1 ⊢
    have hi := of_decide_eq_true h1
    apply decide_eq_true
    simp only [FeeFrac.add] at hi ⊢
    rw [Int.add_mul T.fee B.fee T.size, Int.mul_add T.fee T.size B.size] at hi
    rw [Int.mul_add B.fee T.size B.size, Int.add_mul T.fee B.fee B.size]
    omega
  have hC_lt_T' : feeRateLt C T' = true :=
    upwardMergeChain_final_gt C T ds hTpos hdsPos hTgtC hdsGtC
  have hB'_lt_C : feeRateLt B' C = true :=
    downwardMergeChain_final_lt C B es hBpos hesPos hBltC hesLtC
  rw [List.cons_append, List.cons_append]
  simp only [legendreExcess, legendreExcess_append]
  suffices hcore :
      legendreTerm C p q + legendreExcess ds p q + legendreExcess es p q ≤
      legendreTerm T' p q + legendreTerm B' p q by
    change legendreTerm C p q + (legendreExcess ds p q + legendreExcess es p q + legendreExcess rest p q) ≤
      legendreTerm T' p q + (legendreTerm B' p q + legendreExcess rest p q)
    omega
  by_cases hB'ge : p * B'.size ≤ B'.fee * q
  · have hCge : p * C.size ≤ C.fee * q := by
      unfold feeRateLt at hB'_lt_C
      have hlt := of_decide_eq_true hB'_lt_C
      have h1 : p * B'.size * C.size ≤ B'.fee * q * C.size :=
        Int.mul_le_mul_of_nonneg_right hB'ge (Int.le_of_lt hCpos)
      have h2 : B'.fee * C.size * q ≤ C.fee * B'.size * q :=
        Int.mul_le_mul_of_nonneg_right (by omega) (Int.le_of_lt hq)
      have h3 : p * C.size * B'.size ≤ C.fee * q * B'.size := by
        have c1 : p * C.size * B'.size = p * B'.size * C.size := by
          rw [Int.mul_assoc, Int.mul_comm C.size B'.size, ← Int.mul_assoc]
        have c2 : B'.fee * q * C.size = B'.fee * C.size * q := by
          rw [Int.mul_assoc, Int.mul_comm q C.size, ← Int.mul_assoc]
        have c3 : C.fee * B'.size * q = C.fee * q * B'.size := by
          rw [Int.mul_assoc, Int.mul_comm B'.size q, ← Int.mul_assoc]
        omega
      exact int_mul_le_of_pos hB'pos h3
    have hT'ge : p * T'.size ≤ T'.fee * q := by
      unfold feeRateLt at hC_lt_T'
      have hlt := of_decide_eq_true hC_lt_T'
      have h1 : p * C.size * T'.size ≤ C.fee * q * T'.size :=
        Int.mul_le_mul_of_nonneg_right hCge (Int.le_of_lt hT'pos)
      have h2 : C.fee * T'.size * q ≤ T'.fee * C.size * q :=
        Int.mul_le_mul_of_nonneg_right (by omega) (Int.le_of_lt hq)
      have h3 : p * T'.size * C.size ≤ T'.fee * q * C.size := by
        have c1 : p * T'.size * C.size = p * C.size * T'.size := by
          rw [Int.mul_assoc, Int.mul_comm T'.size C.size, ← Int.mul_assoc]
        have c2 : C.fee * q * T'.size = C.fee * T'.size * q := by
          rw [Int.mul_assoc, Int.mul_comm q T'.size, ← Int.mul_assoc]
        have c3 : T'.fee * C.size * q = T'.fee * q * C.size := by
          rw [Int.mul_assoc, Int.mul_comm C.size q, ← Int.mul_assoc]
        omega
      exact int_mul_le_of_pos hCpos h3
    have hup := upwardMergeChain_legendre_le T ds hTpos hdsPos hup p q hq hT'ge
    have hlegDs : legendreExcess ds p q = (sumFeeFrac ds).fee * q - p * (sumFeeFrac ds).size := by
      have hall : ∀ d ∈ ds, p * d.size ≤ d.fee * q := by
        intro d hd
        have hdPos := hdsPos d hd
        have hdGt := hdsGtC d hd
        unfold feeRateLt at hdGt
        have hlt := of_decide_eq_true hdGt
        have h1 : p * C.size * d.size ≤ C.fee * q * d.size :=
          Int.mul_le_mul_of_nonneg_right hCge (Int.le_of_lt hdPos)
        have h2 : C.fee * d.size * q ≤ d.fee * C.size * q :=
          Int.mul_le_mul_of_nonneg_right (by omega) (Int.le_of_lt hq)
        have h3 : p * d.size * C.size ≤ d.fee * q * C.size := by
          have c1 : p * d.size * C.size = p * C.size * d.size := by
            rw [Int.mul_assoc, Int.mul_comm d.size C.size, ← Int.mul_assoc]
          have c2 : C.fee * q * d.size = C.fee * d.size * q := by
            rw [Int.mul_assoc, Int.mul_comm q d.size, ← Int.mul_assoc]
          have c3 : d.fee * C.size * q = d.fee * q * C.size := by
            rw [Int.mul_assoc, Int.mul_comm C.size q, ← Int.mul_assoc]
          omega
        exact int_mul_le_of_pos hCpos h3
      exact legendreExcess_eq_sum_of_nonneg ds p q (fun d hd => by have := hall d hd; omega)
    have hdownB' : legendreExcess es p q ≤ (sumFeeFrac es).fee * q - p * (sumFeeFrac es).size +
        (B'.fee * q - p * B'.size) - (B'.fee * q - p * B'.size) := by
      have hallE : ∀ e ∈ es, p * e.size ≤ e.fee * q := by
        have hminE : ∀ (cur : FeeFrac) (es : List FeeFrac), 0 < cur.size → AllPos es →
            DownwardMergeChain cur es →
            p * (FeeFrac.add cur (sumFeeFrac es)).size ≤ (FeeFrac.add cur (sumFeeFrac es)).fee * q →
            ∀ e ∈ es, p * e.size ≤ e.fee * q := by
          intro cur es
          induction es generalizing cur with
          | nil => intro _ _ _ _ e he; simp at he
          | cons e rest ih =>
            intro hcur hes hch hge y hy
            rcases hch with ⟨hcurLeE, heMax, hrec⟩
            have hePos := hes e (List.mem_cons_self ..)
            have hrestPos : AllPos rest := fun z hz => hes z (List.mem_cons_of_mem e hz)
            have hsumEq : FeeFrac.add cur (sumFeeFrac (e :: rest)) = FeeFrac.add (FeeFrac.add cur e) (sumFeeFrac rest) := by
              simp only [sumFeeFrac, FeeFrac.add]; congr 1 <;> omega
            rw [hsumEq] at hge
            simp only [List.mem_cons] at hy
            rcases hy with hyeq | hmem
            · subst hyeq
              have hAllLeE : feeRateLe (FeeFrac.add (FeeFrac.add cur y) (sumFeeFrac rest)) y = true := by
                have hce : feeRateLe (FeeFrac.add cur y) y = true := feeRateLe_add_right cur y hcurLeE
                have hrestLe : ∀ (rs : List FeeFrac) (acc : FeeFrac), feeRateLe acc y = true →
                    (∀ r ∈ rs, feeRateLe r y = true) → feeRateLe (FeeFrac.add acc (sumFeeFrac rs)) y = true := by
                  intro rs
                  induction rs with
                  | nil => intro acc ha _; simpa [sumFeeFrac, FeeFrac.empty, FeeFrac.add] using ha
                  | cons r rs ihr =>
                    intro acc ha hrl
                    have h1 : feeRateLe (FeeFrac.add acc r) y = true := by
                      have hr1 := hrl r (List.mem_cons_self ..)
                      unfold feeRateLe at ha hr1 ⊢
                      have hai := of_decide_eq_true ha
                      have hri := of_decide_eq_true hr1
                      apply decide_eq_true
                      simp only [FeeFrac.add]
                      rw [Int.add_mul acc.fee r.fee y.size, Int.mul_add y.fee acc.size r.size]
                      omega
                    have hsumR : FeeFrac.add acc (sumFeeFrac (r :: rs)) = FeeFrac.add (FeeFrac.add acc r) (sumFeeFrac rs) := by
                      simp only [sumFeeFrac, FeeFrac.add]; congr 1 <;> omega
                    rw [hsumR]
                    exact ihr (FeeFrac.add acc r) h1 (fun z hz => hrl z (List.mem_cons_of_mem r hz))
                exact hrestLe rest (FeeFrac.add cur y) hce heMax
              unfold feeRateLe at hAllLeE
              have hleI := of_decide_eq_true hAllLeE
              let S := FeeFrac.add (FeeFrac.add cur y) (sumFeeFrac rest)
              have hSpos : 0 < S.size := by
                have := Common.ChunkLinearize.allPos_sum_nonneg rest hrestPos
                simp only [S, FeeFrac.add]; omega
              have h1 : p * S.size * y.size ≤ S.fee * q * y.size :=
                Int.mul_le_mul_of_nonneg_right hge (Int.le_of_lt hePos)
              have h2 : S.fee * y.size * q ≤ y.fee * S.size * q :=
                Int.mul_le_mul_of_nonneg_right hleI (Int.le_of_lt hq)
              have h3 : p * y.size * S.size ≤ y.fee * q * S.size := by
                have c1 : p * y.size * S.size = p * S.size * y.size := by
                  rw [Int.mul_assoc, Int.mul_comm y.size S.size, ← Int.mul_assoc]
                have c2 : S.fee * q * y.size = S.fee * y.size * q := by
                  rw [Int.mul_assoc, Int.mul_comm q y.size, ← Int.mul_assoc]
                have c3 : y.fee * S.size * q = y.fee * q * S.size := by
                  rw [Int.mul_assoc, Int.mul_comm S.size q, ← Int.mul_assoc]
                omega
              exact int_mul_le_of_pos hSpos h3
            · exact ih (FeeFrac.add cur e) (by simp [FeeFrac.add]; omega) hrestPos hrec hge y hmem
        exact hminE B es hBpos hesPos hdown hB'ge
      have hlegEs : legendreExcess es p q = (sumFeeFrac es).fee * q - p * (sumFeeFrac es).size :=
        legendreExcess_eq_sum_of_nonneg es p q (fun e he => by have := hallE e he; omega)
      omega
    rw [hlegDs]
    unfold legendreTerm
    have hmaxC : max 0 (C.fee * q - p * C.size) = C.fee * q - p * C.size := by omega
    have hmaxT' : max 0 (T'.fee * q - p * T'.size) = T'.fee * q - p * T'.size := by omega
    have hmaxB' : max 0 (B'.fee * q - p * B'.size) = B'.fee * q - p * B'.size := by omega
    rw [hmaxC, hmaxT', hmaxB']
    have hsplitFee : C.fee = T.fee + B.fee := by rw [hsplit]; rfl
    have hsplitSize : C.size = T.size + B.size := by rw [hsplit]; rfl
    have hT'fee : T'.fee = T.fee + (sumFeeFrac ds).fee := rfl
    have hT'size : T'.size = T.size + (sumFeeFrac ds).size := rfl
    have hB'fee : B'.fee = B.fee + (sumFeeFrac es).fee := rfl
    have hB'size : B'.size = B.size + (sumFeeFrac es).size := rfl
    rw [hsplitFee, hsplitSize, hT'fee, hT'size, hB'fee, hB'size]
    rw [Int.add_mul, Int.add_mul, Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_add]
    omega
  · have hB'lt : B'.fee * q ≤ p * B'.size := by omega
    have hdown := downwardMergeChain_legendre_le B es hBpos hesPos hdown p q hq hB'lt
    by_cases hCge : p * C.size ≤ C.fee * q
    · have hT'ge : p * T'.size ≤ T'.fee * q := by
        unfold feeRateLt at hC_lt_T'
        have hlt := of_decide_eq_true hC_lt_T'
        have h1 : p * C.size * T'.size ≤ C.fee * q * T'.size :=
          Int.mul_le_mul_of_nonneg_right hCge (Int.le_of_lt hT'pos)
        have h2 : C.fee * T'.size * q ≤ T'.fee * C.size * q :=
          Int.mul_le_mul_of_nonneg_right (by omega) (Int.le_of_lt hq)
        have h3 : p * T'.size * C.size ≤ T'.fee * q * C.size := by
          have c1 : p * T'.size * C.size = p * C.size * T'.size := by
            rw [Int.mul_assoc, Int.mul_comm T'.size C.size, ← Int.mul_assoc]
          have c2 : C.fee * q * T'.size = C.fee * T'.size * q := by
            rw [Int.mul_assoc, Int.mul_comm q T'.size, ← Int.mul_assoc]
          have c3 : T'.fee * C.size * q = T'.fee * q * C.size := by
            rw [Int.mul_assoc, Int.mul_comm C.size q, ← Int.mul_assoc]
          omega
        exact int_mul_le_of_pos hCpos h3
      have hlegDs : legendreExcess ds p q = (sumFeeFrac ds).fee * q - p * (sumFeeFrac ds).size := by
        have hall : ∀ d ∈ ds, p * d.size ≤ d.fee * q := by
          intro d hd
          have hdPos := hdsPos d hd
          have hdGt := hdsGtC d hd
          unfold feeRateLt at hdGt
          have hlt := of_decide_eq_true hdGt
          have h1 : p * C.size * d.size ≤ C.fee * q * d.size :=
            Int.mul_le_mul_of_nonneg_right hCge (Int.le_of_lt hdPos)
          have h2 : C.fee * d.size * q ≤ d.fee * C.size * q :=
            Int.mul_le_mul_of_nonneg_right (by omega) (Int.le_of_lt hq)
          have h3 : p * d.size * C.size ≤ d.fee * q * C.size := by
            have c1 : p * d.size * C.size = p * C.size * d.size := by
              rw [Int.mul_assoc, Int.mul_comm d.size C.size, ← Int.mul_assoc]
            have c2 : C.fee * q * d.size = C.fee * d.size * q := by
              rw [Int.mul_assoc, Int.mul_comm q d.size, ← Int.mul_assoc]
            have c3 : d.fee * C.size * q = d.fee * q * C.size := by
              rw [Int.mul_assoc, Int.mul_comm C.size q, ← Int.mul_assoc]
            omega
          exact int_mul_le_of_pos hCpos h3
        exact legendreExcess_eq_sum_of_nonneg ds p q (fun d hd => by have := hall d hd; omega)
      rw [hlegDs]
      unfold legendreTerm
      have hmaxC : max 0 (C.fee * q - p * C.size) = C.fee * q - p * C.size := by omega
      have hmaxT' : max 0 (T'.fee * q - p * T'.size) = T'.fee * q - p * T'.size := by omega
      have hmaxB' : (0 : Int) ≤ max 0 (B'.fee * q - p * B'.size) := by omega
      rw [hmaxC, hmaxT']
      simp only [hsplit, T', FeeFrac.add]
      rw [Int.add_mul, Int.add_mul, Int.mul_add, Int.mul_add]
      omega
    · have hClt : C.fee * q ≤ p * C.size := by omega
      have hEsZero : legendreExcess es p q = 0 := by
        have hall : ∀ e ∈ es, e.fee * q ≤ p * e.size := by
          intro e he
          have hePos := hesPos e he
          have heLt := hesLtC e he
          unfold feeRateLt at heLt
          have hlt := of_decide_eq_true heLt
          have h1 : C.fee * q * e.size ≤ p * C.size * e.size :=
            Int.mul_le_mul_of_nonneg_right hClt (Int.le_of_lt hePos)
          have h2 : e.fee * C.size * q ≤ C.fee * e.size * q :=
            Int.mul_le_mul_of_nonneg_right (by omega) (Int.le_of_lt hq)
          have h3 : e.fee * q * C.size ≤ p * e.size * C.size := by
            have c1 : e.fee * C.size * q = e.fee * q * C.size := by
              rw [Int.mul_assoc, Int.mul_comm C.size q, ← Int.mul_assoc]
            have c2 : C.fee * e.size * q = C.fee * q * e.size := by
              rw [Int.mul_assoc, Int.mul_comm e.size q, ← Int.mul_assoc]
            have c3 : p * C.size * e.size = p * e.size * C.size := by
              rw [Int.mul_assoc, Int.mul_comm C.size e.size, ← Int.mul_assoc]
            omega
          exact int_mul_le_of_pos hCpos h3
        exact legendreExcess_eq_zero_of_nonpos es p q (fun e he => by have := hall e he; omega)
      have hCzero : legendreTerm C p q = 0 := by
        unfold legendreTerm; omega
      rw [hCzero, hEsZero]
      by_cases hT'ge : p * T'.size ≤ T'.fee * q
      · have hup := upwardMergeChain_legendre_le T ds hTpos hdsPos hup p q hq hT'ge
        unfold legendreTerm
        have hmaxT' : max 0 (T'.fee * q - p * T'.size) = T'.fee * q - p * T'.size := by omega
        have hmaxB' : (0 : Int) ≤ max 0 (B'.fee * q - p * B'.size) := by omega
        rw [hmaxT']
        change 0 + legendreExcess ds p q + 0 ≤ (FeeFrac.add T (sumFeeFrac ds)).fee * q - p * (FeeFrac.add T (sumFeeFrac ds)).size + max 0 (B'.fee * q - p * B'.size)
        omega
      · have hT'lt : T'.fee * q ≤ p * T'.size := by omega
        have hDsZero : legendreExcess ds p q = 0 := by
          have hall : ∀ (cur : FeeFrac) (ds : List FeeFrac), 0 < cur.size → AllPos ds →
              UpwardMergeChain cur ds →
              (FeeFrac.add cur (sumFeeFrac ds)).fee * q ≤ p * (FeeFrac.add cur (sumFeeFrac ds)).size →
              ∀ d ∈ ds, d.fee * q ≤ p * d.size := by
            intro cur ds
            induction ds generalizing cur with
            | nil => intro _ _ _ _ d hd; simp at hd
            | cons d rest ih =>
              intro hcur hds hch hle y hy
              rcases hch with ⟨hdLeCur, hdMin, hrec⟩
              have hdPos := hds d (List.mem_cons_self ..)
              have hrestPos : AllPos rest := fun z hz => hds z (List.mem_cons_of_mem d hz)
              have hsumEq : FeeFrac.add cur (sumFeeFrac (d :: rest)) = FeeFrac.add (FeeFrac.add cur d) (sumFeeFrac rest) := by
                simp only [sumFeeFrac, FeeFrac.add]; congr 1 <;> omega
              rw [hsumEq] at hle
              simp only [List.mem_cons] at hy
              rcases hy with hyeq | hmem
              · subst hyeq
                have hdLeAll : feeRateLe y (FeeFrac.add (FeeFrac.add cur y) (sumFeeFrac rest)) = true := by
                  have hdc' : feeRateLe y (FeeFrac.add cur y) = true := by
                    have : FeeFrac.add cur y = FeeFrac.add y cur := by simp [FeeFrac.add]; constructor <;> omega
                    rw [this]; exact feeRateLe_add_left y cur hdLeCur
                  have hrestGe : ∀ (rs : List FeeFrac) (acc : FeeFrac), feeRateLe y acc = true →
                      (∀ r ∈ rs, feeRateLe y r = true) → feeRateLe y (FeeFrac.add acc (sumFeeFrac rs)) = true := by
                    intro rs
                    induction rs with
                    | nil => intro acc ha _; simpa [sumFeeFrac, FeeFrac.empty, FeeFrac.add] using ha
                    | cons r rs ihr =>
                      intro acc ha hrl
                      have h1 : feeRateLe y (FeeFrac.add acc r) = true := by
                        have hr1 := hrl r (List.mem_cons_self ..)
                        unfold feeRateLe at ha hr1 ⊢
                        have hai := of_decide_eq_true ha
                        have hri := of_decide_eq_true hr1
                        apply decide_eq_true
                        simp only [FeeFrac.add]
                        rw [Int.mul_add y.fee acc.size r.size, Int.add_mul acc.fee r.fee y.size]
                        omega
                      have hsumR : FeeFrac.add acc (sumFeeFrac (r :: rs)) = FeeFrac.add (FeeFrac.add acc r) (sumFeeFrac rs) := by
                        simp only [sumFeeFrac, FeeFrac.add]; congr 1 <;> omega
                      rw [hsumR]
                      exact ihr (FeeFrac.add acc r) h1 (fun z hz => hrl z (List.mem_cons_of_mem r hz))
                  exact hrestGe rest (FeeFrac.add cur y) hdc' hdMin
                unfold feeRateLe at hdLeAll
                have hleI := of_decide_eq_true hdLeAll
                let S := FeeFrac.add (FeeFrac.add cur y) (sumFeeFrac rest)
                have hSpos : 0 < S.size := by
                  have := Common.ChunkLinearize.allPos_sum_nonneg rest hrestPos
                  simp only [S, FeeFrac.add]; omega
                have h1 : S.fee * q * y.size ≤ p * S.size * y.size :=
                  Int.mul_le_mul_of_nonneg_right hle (Int.le_of_lt hdPos)
                have h2 : y.fee * S.size * q ≤ S.fee * y.size * q :=
                  Int.mul_le_mul_of_nonneg_right hleI (Int.le_of_lt hq)
                have h3 : y.fee * q * S.size ≤ p * y.size * S.size := by
                  have c1 : y.fee * S.size * q = y.fee * q * S.size := by
                    rw [Int.mul_assoc, Int.mul_comm S.size q, ← Int.mul_assoc]
                  have c2 : S.fee * y.size * q = S.fee * q * y.size := by
                    rw [Int.mul_assoc, Int.mul_comm y.size q, ← Int.mul_assoc]
                  have c3 : p * S.size * y.size = p * y.size * S.size := by
                    rw [Int.mul_assoc, Int.mul_comm S.size y.size, ← Int.mul_assoc]
                  omega
                exact int_mul_le_of_pos hSpos h3
              · exact ih (FeeFrac.add cur d) (by simp [FeeFrac.add]; omega) hrestPos hrec hle y hmem
          have hallD := hall T ds hTpos hdsPos hup hT'lt
          exact legendreExcess_eq_zero_of_nonpos ds p q (fun d hd => by have := hallD d hd; omega)
        rw [hDsZero]
        unfold legendreTerm
        omega

theorem imw_frs_gen {s s' : SpanningForestState} {b : Nat} (E : List Nat) (hb : s.isChunk b)
    (hE : E.Nodup) (hEn : ∀ j ∈ E, j = b ∨ ¬s.isChunk j)
    (hch : ∀ j, s'.isChunk j ↔ (s.isChunk j ∧ j ≠ b) ∨ j ∈ E)
    (hinfo : ∀ j, s.isChunk j → j ≠ b → (s'.info j).feerate = (s.info j).feerate) :
    ∃ R0, s.chunkFrs.Perm ((s.info b).feerate :: R0) ∧
      s'.chunkFrs.Perm (E.map (fun j => (s'.info j).feerate) ++ R0) := by
  let L' := (maskToList s.chunkIdxs).filter (fun j => decide (j ≠ b))
  have hL'nd : L'.Nodup := List.filter_sublist.nodup (maskToList_nodup _)
  have hmemL' : ∀ j, j ∈ L' ↔ s.isChunk j ∧ j ≠ b := by
    intro j
    simp only [L', List.mem_filter, mem_maskToList_iff, decide_eq_true_eq]
    rfl
  refine ⟨L'.map (fun j => (s.info j).feerate), ?_, ?_⟩
  · have h := imw_chunkFrs_perm (st := s) (l := b :: L') ?_ ?_
    · exact h
    · exact List.nodup_cons.mpr ⟨fun h => ((hmemL' b).mp h).2 rfl, hL'nd⟩
    · intro j
      simp only [List.mem_cons]
      constructor
      · intro hj
        by_cases h1 : j = b
        · exact Or.inl h1
        · exact Or.inr ((hmemL' j).mpr ⟨hj, h1⟩)
      · rintro (rfl | h)
        · exact hb
        · exact ((hmemL' j).mp h).1
  · have h := imw_chunkFrs_perm (st := s') (l := E ++ L') ?_ ?_
    · refine h.trans ?_
      rw [List.map_append]
      refine List.Perm.append_left _ ?_
      rw [List.map_congr_left (fun j hj => hinfo j ((hmemL' j).mp hj).1 ((hmemL' j).mp hj).2)]
    · rw [List.nodup_append]
      refine ⟨hE, hL'nd, ?_⟩
      intro x hx y hy hxy
      subst hxy
      have := (hmemL' x).mp hy
      rcases hEn x hx with h | h
      · exact this.2 h
      · exact h this.1
    · intro j
      rw [hch j, List.mem_append, hmemL']
      exact Or.comm

theorem imw_inv_q {g : DepGraph} {s : SpanningForestState} (hI : Inv g s) (X : Nat) (Y : List Nat) :
    Inv g { s with suboptimalIdxs := X, suboptimalChunks := Y } :=
  { txIdxs := hI.txIdxs, posRange := hI.posRange, numTx := hI.numTx, parents := hI.parents,
    children := hI.children, szChunk := hI.szChunk, szAct := hI.szAct, szDep := hI.szDep,
    szDepRow := hI.szDepRow, szInfo := hI.szInfo, szUp := hI.szUp, szDown := hI.szDown,
    actEdge := hI.actEdge, forest := hI.forest, chunk := hI.chunk, slotConn := hI.slotConn,
    chunkSlot := hI.chunkSlot, dep := hI.dep, depInj := hI.depInj, up := hI.up, down := hI.down }

theorem imw_enq_same {g : DepGraph} {s : SpanningForestState} (hI : Inv g s) (j : Nat) :
    Inv g (s.enqueueSuboptimal j) ∧ (s.enqueueSuboptimal j).slot = s.slot ∧
    (s.enqueueSuboptimal j).act = s.act ∧ (s.enqueueSuboptimal j).info = s.info ∧
    (s.enqueueSuboptimal j).isChunk = s.isChunk ∧ (s.enqueueSuboptimal j).chunkFrs = s.chunkFrs ∧
    (s.enqueueSuboptimal j).rate = s.rate ∧ (s.enqueueSuboptimal j).numTx = s.numTx ∧
    (∀ x, imwFrz g s (s.enqueueSuboptimal j) x) := by
  have hE : ∃ X Y, s.enqueueSuboptimal j = { s with suboptimalIdxs := X, suboptimalChunks := Y } := by
    unfold SpanningForestState.enqueueSuboptimal
    split
    · exact ⟨_, _, rfl⟩
    · exact ⟨s.suboptimalIdxs, s.suboptimalChunks, rfl⟩
  obtain ⟨X, Y, hE⟩ := hE
  rw [hE]
  refine ⟨?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun x => imwFrz_refl g s x⟩
  exact imw_inv_q hI X Y

theorem imw_enq_queue {s : SpanningForestState} (hQ : QueueOk s) (j : Nat) :
    QueueOk (s.enqueueSuboptimal j) ∧ j ∈ (s.enqueueSuboptimal j).suboptimalChunks ∧
    ∃ e, (s.enqueueSuboptimal j).suboptimalChunks = s.suboptimalChunks ++ e := by
  unfold SpanningForestState.enqueueSuboptimal
  by_cases h : maskHas s.suboptimalIdxs j = true
  · rw [h]
    exact ⟨hQ, (hQ.2 j).mp h, [], by simp⟩
  · have h' : maskHas s.suboptimalIdxs j = false := by
      cases hh : maskHas s.suboptimalIdxs j
      · rfl
      · exact absurd hh h
    rw [h']
    simp only [Bool.not_false, ↓reduceIte]
    have hnm : j ∉ s.suboptimalChunks := fun hm => h ((hQ.2 j).mpr hm)
    refine ⟨⟨?_, ?_⟩, List.mem_append_right _ (List.mem_singleton_self j), [j], rfl⟩
    · rw [List.nodup_append]
      refine ⟨hQ.1, by simp, ?_⟩
      intro x hx y hy hxy
      rw [List.mem_singleton] at hy
      subst hy; subst hxy
      exact hnm hx
    · intro x
      rw [maskHas_maskSet_iff, List.mem_append, List.mem_singleton, hQ.2 x]
      constructor
      · rintro (h | h)
        · exact Or.inl h
        · exact Or.inr h.symm
      · rintro (h | h)
        · exact Or.inl h
        · exact Or.inr h.symm

theorem imw_frz_merge {g : DepGraph} {s s2 : SpanningForestState} {k m k' u v : Nat}
    (hcur : ∀ x, inV g x → (s2.slot x = k' ↔ s.slot x = k ∨ s.slot x = m))
    (hkeep : ∀ x, inV g x → s.slot x ≠ k → s.slot x ≠ m → s2.slot x = s.slot x)
    (hu : s.slot u = k ∨ s.slot u = m) (hv : s.slot v = k ∨ s.slot v = m)
    (hact : s2.act = edgePlus s.act u v) {x : Nat} (hx : inV g x) (h2 : s2.slot x ≠ k') :
    imwFrz g s s2 x := by
  have hnot : ¬(s.slot x = k ∨ s.slot x = m) := fun h => h2 ((hcur x hx).mpr h)
  have hxk : s.slot x ≠ k := fun h => hnot (Or.inl h)
  have hxm : s.slot x ≠ m := fun h => hnot (Or.inr h)
  have hs2 := hkeep x hx hxk hxm
  refine ⟨hs2, fun y hy hyx => ?_⟩
  have hyn : s.slot y ≠ k ∧ s.slot y ≠ m := by
    rcases hyx with h | h
    · rw [h]; exact ⟨hxk, hxm⟩
    · have : ¬(s.slot y = k ∨ s.slot y = m) := fun h' => h2 (h.symm.trans ((hcur y hy).mpr h'))
      exact ⟨fun h' => this (Or.inl h'), fun h' => this (Or.inr h')⟩
  have hy2 := hkeep y hy hyn.1 hyn.2
  have hyx' : s.slot y = s.slot x := by
    rcases hyx with h | h
    · exact h
    · rw [← hy2, ← hs2]; exact h
  refine ⟨hyx', by rw [hy2, hs2]; exact hyx', fun b => ?_⟩
  rw [hact]
  have hyu : y ≠ u := by
    intro h; subst h
    rcases hu with h | h
    · exact hyn.1 h
    · exact hyn.2 h
  have hyv : y ≠ v := by
    intro h; subst h
    rcases hv with h | h
    · exact hyn.1 h
    · exact hyn.2 h
  unfold edgePlus
  exact ⟨⟨Or.inl, fun h => h.resolve_right (fun h' => hyu h'.1)⟩,
    ⟨Or.inl, fun h => h.resolve_right (fun h' => hyv h'.2)⟩⟩

structure imwDZ (g : DepGraph) (st : SpanningForestState) (p c : Nat) (s1 : SpanningForestState) : Prop where
  inv : Inv g s1
  chT : s1.isChunk (st.depSlot p c)
  chB : s1.isChunk (st.slot p)
  neTB : st.depSlot p c ≠ st.slot p
  slT : ∀ x, inV g x → (s1.slot x = st.depSlot p c ↔ Conn (edgeMinus st.act p c) p x)
  slB : ∀ x, inV g x → (s1.slot x = st.slot p ↔ st.slot x = st.slot p ∧ ¬Conn (edgeMinus st.act p c) p x)
  inC : ∀ x, inV g x → Conn (edgeMinus st.act p c) p x → st.slot x = st.slot p
  frz : ∀ x, inV g x → st.slot x ≠ st.slot p → imwFrz g st s1 x
  feeT : (s1.info (st.depSlot p c)).feerate = (st.info (st.depSlot p c)).feerate
  feeC : (st.info (st.slot p)).feerate =
    FeeFrac.add (s1.info (st.depSlot p c)).feerate (s1.info (st.slot p)).feerate
  frs : ∃ R0, st.chunkFrs.Perm ((st.info (st.slot p)).feerate :: R0) ∧
    s1.chunkFrs.Perm ((s1.info (st.depSlot p c)).feerate :: (s1.info (st.slot p)).feerate :: R0)
  cV : inV g c
  cB : s1.slot c = st.slot p
  q1 : s1.suboptimalChunks = st.suboptimalChunks
  q2 : s1.suboptimalIdxs = st.suboptimalIdxs
  ntx : s1.numTx = st.numTx
  act : s1.act = edgeMinus st.act p c
  ch : ∀ j, s1.isChunk j ↔ st.isChunk j ∨ j = st.depSlot p c
  nchT : ¬st.isChunk (st.depSlot p c)

theorem imw_dz {g : DepGraph} {st : SpanningForestState} (hg : GraphWF g) (hI : Inv g st)
    {p c : Nat} (hpc : st.act p c) : imwDZ g st p c (st.deactivate p c).1 := by
  obtain ⟨hI1, hact1, -, -, hslot1, hch1, -, hq1, hq2, -, hnt⟩ := deactivate_spec hg hI hpc
  generalize (st.deactivate p c).1 = s1 at *
  have hpV : inV g p := (hI.act_inV hg hpc).1
  have hcV : inV g c := (hI.act_inV hg hpc).2
  have hnpc : ¬Conn (edgeMinus st.act p c) p c := hI.forest p c hpc
  obtain ⟨_, hDnC, hDMem, hDFee⟩ := hI.dep p c hpc
  have hDne : ∀ x, inV g x → st.depSlot p c ≠ st.slot x := fun x hx => hI.depSlot_ne_slot hpc hx
  have hinC : ∀ x, inV g x → Conn (edgeMinus st.act p c) p x → st.slot x = st.slot p := by
    intro x hx h
    exact (hI.slotConn p x hpV hx (Conn.mono (fun a b h => h.1) h)).symm
  have hslT : ∀ x, inV g x → (s1.slot x = st.depSlot p c ↔ Conn (edgeMinus st.act p c) p x) := by
    intro x hx
    rw [hslot1 x hx]
    by_cases h : Conn (edgeMinus st.act p c) p x
    · rw [ite_eq_left h]; exact ⟨fun _ => h, fun _ => rfl⟩
    · rw [ite_eq_right h]; exact ⟨fun e => absurd e.symm (hDne x hx), fun e => absurd e h⟩
  have hslB : ∀ x, inV g x → (s1.slot x = st.slot p ↔
      st.slot x = st.slot p ∧ ¬Conn (edgeMinus st.act p c) p x) := by
    intro x hx
    rw [hslot1 x hx]
    by_cases h : Conn (edgeMinus st.act p c) p x
    · rw [ite_eq_left h]; exact ⟨fun e => absurd e (hDne p hpV), fun e => absurd h e.2⟩
    · rw [ite_eq_right h]; exact ⟨fun e => ⟨e, h⟩, fun e => e.1⟩
  have hchT : s1.isChunk (st.depSlot p c) := (hch1 _).mpr (Or.inr rfl)
  have hchB0 : st.isChunk (st.slot p) := (hI.chunk p hpV).2.1
  have hchB : s1.isChunk (st.slot p) := (hch1 _).mpr (Or.inl hchB0)
  have hneTB : st.depSlot p c ≠ st.slot p := hDne p hpV
  have hfrz : ∀ x, inV g x → st.slot x ≠ st.slot p → imwFrz g st s1 x := by
    intro x hx hxp
    have hxT : ¬Conn (edgeMinus st.act p c) p x := fun h => hxp (hinC x hx h)
    have hs1 : s1.slot x = st.slot x := by rw [hslot1 x hx, ite_eq_right hxT]
    refine ⟨hs1, fun y hy hyx => ?_⟩
    have hyx' : st.slot y = st.slot x := by
      rcases hyx with h | h
      · exact h
      · rw [hslot1 y hy] at h
        by_cases hyT : Conn (edgeMinus st.act p c) p y
        · rw [ite_eq_left hyT, hs1] at h; exact absurd h (hDne x hx)
        · rw [ite_eq_right hyT, hs1] at h; exact h
    have hyp : st.slot y ≠ st.slot p := by rw [hyx']; exact hxp
    have hyT : ¬Conn (edgeMinus st.act p c) p y := fun h => hyp (hinC y hy h)
    have hs1y : s1.slot y = st.slot y := by rw [hslot1 y hy, ite_eq_right hyT]
    refine ⟨hyx', by rw [hs1y, hs1]; exact hyx', fun b => ?_⟩
    rw [hact1]
    have hyne : y ≠ p := fun h => by subst h; exact hyp rfl
    have hcp : st.slot c = st.slot p := (hI.slotConn p c hpV hcV (Conn.edge hpc)).symm
    have hync : y ≠ c := fun h => by subst h; exact hyp hcp
    unfold edgeMinus
    exact ⟨⟨fun h => ⟨h, fun e => hyne e.1⟩, fun h => h.1⟩, ⟨fun h => ⟨h, fun e => hync e.2⟩, fun h => h.1⟩⟩
  have hcp : st.slot c = st.slot p := (hI.slotConn p c hpV hcV (Conn.edge hpc)).symm
  refine ⟨hI1, hchT, hchB, hneTB, hslT, hslB, hinC, hfrz, ?_, ?_, ?_, hcV, (hslB c hcV).mpr ⟨hcp, hnpc⟩,
    hq1, hq2, hnt, hact1, hch1, hDnC⟩
  · rw [imw_info_fee hI1 hchT, hDFee]
    congr 1
    apply mask_ext_iff
    intro y
    rw [imw_isChunk_mem_iff hI1 hchT, hDMem]
    exact ⟨fun ⟨hy, h⟩ => ⟨hy, (hslT y hy).mp h⟩, fun ⟨hy, h⟩ => ⟨hy, (hslT y hy).mpr h⟩⟩
  · rw [imw_info_fee hI hchB0, imw_info_fee hI1 hchT, imw_info_fee hI1 hchB, ← maskFee_or]
    · congr 1
      apply mask_ext_iff
      intro y
      rw [imw_isChunk_mem_iff hI hchB0, maskHas_or_iff, imw_isChunk_mem_iff hI1 hchT,
        imw_isChunk_mem_iff hI1 hchB]
      constructor
      · rintro ⟨hy, h⟩
        by_cases hT : Conn (edgeMinus st.act p c) p y
        · exact Or.inl ⟨hy, (hslT y hy).mpr hT⟩
        · exact Or.inr ⟨hy, (hslB y hy).mpr ⟨h, hT⟩⟩
      · rintro (⟨hy, h⟩ | ⟨hy, h⟩)
        · exact ⟨hy, hinC y hy ((hslT y hy).mp h)⟩
        · exact ⟨hy, ((hslB y hy).mp h).1⟩
    · intro y h1
      cases h2 : maskHas (s1.info (st.slot p)).transactions y
      · rfl
      · exact absurd ((((imw_isChunk_mem_iff hI1 hchT) y).mp h1).2.symm.trans
          (((imw_isChunk_mem_iff hI1 hchB) y).mp h2).2) hneTB
  · have h := imw_frs_gen (s := st) (s' := s1) (b := st.slot p) [st.depSlot p c, st.slot p] hchB0
      (List.nodup_cons.mpr ⟨by simp [hneTB], by simp⟩)
      (by
        intro j hj
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
        rcases hj with rfl | rfl
        · exact Or.inr hDnC
        · exact Or.inl rfl)
      (by
        intro j
        rw [hch1 j]
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        constructor
        · rintro (h | h)
          · by_cases hj : j = st.slot p
            · exact Or.inr (Or.inr hj)
            · exact Or.inl ⟨h, hj⟩
          · exact Or.inr (Or.inl h)
        · rintro (⟨h, _⟩ | h | h)
          · exact Or.inl h
          · exact Or.inr h
          · subst h; exact Or.inl hchB0)
      (by
        intro j hj hjb
        obtain ⟨_, x, hx, rfl⟩ := hI.chunkSlot j hj
        have hF := hfrz x hx hjb
        have hr := imwFrz_rate hI hI1 hx hF
        unfold SpanningForestState.rate at hr
        rw [hF.1] at hr
        exact hr)
    obtain ⟨R0, h1, h2⟩ := h
    exact ⟨R0, h1, h2⟩

def imwGoal (g : DepGraph) (st : SpanningForestState) (p : Nat) (sf : SpanningForestState) : Prop :=
  Inv g sf ∧ StrictTopo g sf ∧ LegGe st sf ∧ QueueOk sf ∧
    (∃ extra, sf.suboptimalChunks = st.suboptimalChunks ++ extra) ∧
    (∀ a b, sf.act a b → sf.slot a ∉ sf.suboptimalChunks →
      st.act a b ∧ st.slot a ≠ st.slot p ∧ sf.slot a = st.slot a ∧ sf.rate a = st.rate a ∧
      (sf.info (sf.depSlot a b)).feerate = (st.info (st.depSlot a b)).feerate)

theorem imw_overlap {g : DepGraph} {st : SpanningForestState} (hg : GraphWF g) (hI : Inv g st)
    (hT : StrictTopo g st) (hQ : QueueOk st) {p c : Nat} (hpc : st.act p c)
    {s1 : SpanningForestState} (hD : imwDZ g st p c s1)
    (hov : maskOverlaps (s1.reachableUp.getD (st.depSlot p c) 0) (s1.info (st.slot p)).transactions = true) :
    imwGoal g st p ((s1.mergeChunks (st.slot p) (st.depSlot p c)).1.enqueueSuboptimal
      (s1.mergeChunks (st.slot p) (st.depSlot p c)).2) := by
  have hpV : inV g p := (hI.act_inV hg hpc).1
  have hchB0 : st.isChunk (st.slot p) := (hI.chunk p hpV).2.1
  obtain ⟨y, hy1, hy2⟩ := (maskOverlaps_iff _ _).mp hov
  obtain ⟨⟨x, hxT, hr⟩, _⟩ := (hD.inv.up _ hD.chT y).mp hy1
  have hy := ((imw_isChunk_mem_iff hD.inv hD.chB) y).mp hy2
  have hx := ((imw_isChunk_mem_iff hD.inv hD.chT) x).mp hxT
  obtain ⟨hI5, hres, hch5, hsl5, hkeep5, ⟨u, v, -, -, hu, hv, hact5⟩, hfee5, hq15, hq25, -⟩ :=
    imw_mc hg hD.inv hD.chB hD.chT (fun h => hD.neTB h.symm) hy.2 hx.2 hr
  rw [hres]
  generalize (s1.mergeChunks (st.slot p) (st.depSlot p c)).1 = s5 at *
  have hQ5 : QueueOk s5 := by
    unfold QueueOk; rw [hq15, hq25, hD.q1, hD.q2]; exact hQ
  obtain ⟨hI6, hsl6, hact6, hin6, hch6, hfrs6, hrate6, _, hfrz6⟩ := imw_enq_same hI5 (st.depSlot p c)
  obtain ⟨hQ6, hmem6, e, he⟩ := imw_enq_queue hQ5 (st.depSlot p c)
  generalize s5.enqueueSuboptimal (st.depSlot p c) = s6 at *
  have hc0 : (s5.info (st.depSlot p c)).feerate = (st.info (st.slot p)).feerate := by
    rw [hfee5, hD.feeC, imw_add_comm]
  have hallB : ∀ z, inV g z → st.slot z = st.slot p → s5.slot z = st.depSlot p c ∧ s5.rate z = st.rate z := by
    intro z hz hzp
    have h5 : s5.slot z = st.depSlot p c := by
      rw [hsl5 z hz]
      by_cases hTz : Conn (edgeMinus st.act p c) p z
      · exact Or.inr ((hD.slT z hz).mpr hTz)
      · exact Or.inl ((hD.slB z hz).mpr ⟨hzp, hTz⟩)
    refine ⟨h5, ?_⟩
    rw [imw_rate_of_slot h5, hc0, imw_rate_of_slot hzp]
  have hallN : ∀ z, inV g z → st.slot z ≠ st.slot p → imwFrz g st s5 z := by
    intro z hz hzp
    have hF1 := hD.frz z hz hzp
    have hzt : s1.slot z ≠ st.depSlot p c := by
      rw [hF1.1]; exact fun h => hI.depSlot_ne_slot hpc hz h.symm
    have hzb : s1.slot z ≠ st.slot p := by rw [hF1.1]; exact hzp
    have hF2 : imwFrz g s1 s5 z := imw_frz_merge (k := st.slot p) (m := st.depSlot p c) hsl5
      (fun x hx h1 _ => hkeep5 x hx h1) (Or.inl hu) (Or.inr hv) hact5 hz
      (by rw [hkeep5 z hz hzb]; exact hzt)
    exact imwFrz_trans hF1 hF2
  have hslotEq : ∀ x y, inV g x → inV g y → (s5.slot x = s5.slot y ↔ st.slot x = st.slot y) := by
    intro x y hx hy
    by_cases hxp : st.slot x = st.slot p
    · by_cases hyp : st.slot y = st.slot p
      · rw [(hallB x hx hxp).1, (hallB y hy hyp).1, hxp, hyp]; exact ⟨fun _ => rfl, fun _ => rfl⟩
      · rw [(hallB x hx hxp).1, (hallN y hy hyp).1]
        constructor
        · intro h; exact absurd h (hI.depSlot_ne_slot hpc hy)
        · intro h; exact absurd (hxp ▸ h).symm hyp
    · by_cases hyp : st.slot y = st.slot p
      · rw [(hallN x hx hxp).1, (hallB y hy hyp).1]
        constructor
        · intro h; exact absurd h (hI.depSlot_ne_slot hpc hx).symm
        · intro h; exact absurd (hyp ▸ h) hxp
      · rw [(hallN x hx hxp).1, (hallN y hy hyp).1]
  have hrateEq : ∀ z, inV g z → s5.rate z = st.rate z := by
    intro z hz
    by_cases hzp : st.slot z = st.slot p
    · exact (hallB z hz hzp).2
    · exact imwFrz_rate hI hI5 hz (hallN z hz hzp)
  refine ⟨hI6, ?_, ?_, hQ6, ⟨e, by rw [he, hq15, hD.q1]⟩, ?_⟩
  · intro x y hxy hne
    have hxV := redpar_parent_inV hg hxy
    have hyV := hxy.1
    rw [hrate6, hrateEq x hxV, hrateEq y hyV]
    rw [hsl6] at hne
    exact hT x y hxy (fun h => hne ((hslotEq x y hxV hyV).mpr h))
  · obtain ⟨R0, h1, h2⟩ := imw_frs_gen (s := st) (s' := s5) (b := st.slot p) [st.depSlot p c] hchB0
      (by simp) (by
        intro j hj
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
        subst hj; exact Or.inr hD.nchT)
      (by
        intro j
        rw [hch5 j, hD.ch j]
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        constructor
        · rintro ⟨h | h, hj⟩
          · exact Or.inl ⟨h, hj⟩
          · exact Or.inr h
        · rintro (⟨h, hj⟩ | h)
          · exact ⟨Or.inl h, hj⟩
          · subst h; exact ⟨Or.inr rfl, hD.neTB⟩)
      (by
        intro j hj hjb
        obtain ⟨_, x, hx, rfl⟩ := hI.chunkSlot j hj
        have hF := hallN x hx hjb
        have hr := imwFrz_rate hI hI5 hx hF
        unfold SpanningForestState.rate at hr
        rw [hF.1] at hr
        exact hr)
    have hperm : st.chunkFrs.Perm s6.chunkFrs := by
      rw [hfrs6]
      refine h1.trans (List.Perm.trans ?_ h2.symm)
      simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append, hc0]
      exact List.Perm.refl _
    intro p' q hq
    rw [legendreExcess_perm hperm]
    exact Int.le_refl _
  · intro a b hab hqa
    have haV := (hI6.act_inV hg hab).1
    have hap : st.slot a ≠ st.slot p := by
      intro h
      apply hqa
      rw [hsl6, (hallB a haV h).1]
      exact hmem6
    have hF : imwFrz g st s6 a := imwFrz_trans (hallN a haV hap) (hfrz6 a)
    obtain ⟨h1, h2⟩ := imwFrz_dep hg hI hI6 haV hF hab
    exact ⟨h1, hap, hF.1, imwFrz_rate hI hI6 haV hF, h2⟩

theorem imwPI_congr {g : DepGraph} {d : Bool} {c0 : FeeFrac} {Ex : Nat → Prop} {s s' : SpanningForestState}
    {k : Nat} (hI' : Inv g s') (hsl : s'.slot = s.slot) (hrate : s'.rate = s.rate) (hin : s'.info = s.info)
    (hch : s'.isChunk = s.isChunk) (h : imwPI g d c0 Ex s k) : imwPI g d c0 Ex s' k := by
  have hdp : imwDpar g d s' k = imwDpar g d s k := by
    funext u; simp only [imwDpar, hsl]
  have hdc : imwDchild g d s' k = imwDchild g d s k := by
    funext u; simp only [imwDchild, hsl]
  obtain ⟨_, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := h
  refine ⟨hI', ?_, h3, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [hdp, hdc, hsl, hrate, hin, hch] <;> assumption

theorem imw_split_lt {a b : FeeFrac} (h : feeRateLt (FeeFrac.add a b) a = true) :
    feeRateLt b (FeeFrac.add a b) = true := by
  simp only [feeRateLt, decide_eq_true_eq, FeeFrac.add, Int.add_mul, Int.mul_add] at h ⊢
  omega

theorem imw_seqBranch {g : DepGraph} {st : SpanningForestState} (hg : GraphWF g) (hI : Inv g st)
    (hT : StrictTopo g st) (hQ : QueueOk st) {p c : Nat} (hpc : st.act p c)
    (hgt : feeRateLt (st.rate p) (st.info (st.depSlot p c)).feerate = true)
    {s1 : SpanningForestState} (hD : imwDZ g st p c s1)
    (hnov : ¬maskOverlaps (s1.reachableUp.getD (st.depSlot p c) 0) (s1.info (st.slot p)).transactions = true) :
    imwGoal g st p ((s1.mergeSequence false (st.depSlot p c)).mergeSequence true (st.slot p)) := by
  have hpV : inV g p := (hI.act_inV hg hpc).1
  have hchB0 : st.isChunk (st.slot p) := (hI.chunk p hpV).2.1
  have hI1 := hD.inv
  have hc0P : 0 < (st.info (st.slot p)).feerate.size := imw_info_pos hg hI hchB0
  have hrTP : 0 < (s1.info (st.depSlot p c)).feerate.size := imw_info_pos hg hI1 hD.chT
  have hrBP : 0 < (s1.info (st.slot p)).feerate.size := imw_info_pos hg hI1 hD.chB
  have hgt' : feeRateLt (st.info (st.slot p)).feerate (s1.info (st.depSlot p c)).feerate = true := by
    rw [hD.feeT]; exact hgt
  have hBlt : feeRateLt (s1.info (st.slot p)).feerate (st.info (st.slot p)).feerate = true := by
    rw [hD.feeC]; apply imw_split_lt; rw [← hD.feeC]; exact hgt'
  have hnoBT : ∀ y x, s1.slot y = st.slot p → s1.slot x = st.depSlot p c → ¬redpar g y x := by
    intro y x hy hx hr
    apply hnov
    apply (maskOverlaps_iff _ _).mpr
    refine ⟨y, (hI1.up _ hD.chT y).mpr ⟨⟨x, (imw_isChunk_mem_iff hI1 hD.chT x).mpr ⟨hr.1, hx⟩, hr⟩, ?_⟩,
      (imw_isChunk_mem_iff hI1 hD.chB y).mpr ⟨redpar_parent_inV hg hr, hy⟩⟩
    cases h : maskHas (s1.info (st.depSlot p c)).transactions y
    · rfl
    · exact absurd ((((imw_isChunk_mem_iff hI1 hD.chT) y).mp h).2.symm.trans hy) hD.neTB
  have hcls : ∀ z, inV g z → (s1.slot z = st.depSlot p c ∧ st.slot z = st.slot p) ∨
      (s1.slot z = st.slot p ∧ st.slot z = st.slot p) ∨
      (st.slot z ≠ st.slot p ∧ s1.slot z = st.slot z ∧ s1.rate z = st.rate z) := by
    intro z hz
    by_cases hzp : st.slot z = st.slot p
    · by_cases hTz : Conn (edgeMinus st.act p c) p z
      · exact Or.inl ⟨(hD.slT z hz).mpr hTz, hzp⟩
      · exact Or.inr (Or.inl ⟨(hD.slB z hz).mpr ⟨hzp, hTz⟩, hzp⟩)
    · have hF := hD.frz z hz hzp
      exact Or.inr (Or.inr ⟨hzp, hF.1, imwFrz_rate hI hI1 hz hF⟩)
  have hrC : ∀ z, st.slot z = st.slot p → st.rate z = (st.info (st.slot p)).feerate :=
    fun z h => imw_rate_of_slot h
  have hparT : ∀ u, imwDpar g false s1 (st.depSlot p c) u →
      feeRateLt (st.info (st.slot p)).feerate (s1.rate u) = true := by
    rintro u ⟨hu, hu1, v, hv, hr⟩
    have hr' : redpar g u v := hr
    have hvV : inV g v := hr'.1
    rcases hcls u hu with ⟨h, _⟩ | ⟨h, _⟩ | ⟨hup, _, hur⟩
    · exact absurd h hu1
    · exact absurd hr' (hnoBT u v h hv)
    · have hvC : st.slot v = st.slot p := hD.inC v hvV ((hD.slT v hvV).mp hv)
      have := hT u v hr' (by rw [hvC]; exact hup)
      rw [hur, ← hrC v hvC]; exact this
  have hchldT : ∀ w, imwDchild g false s1 (st.depSlot p c) w →
      feeRateLt (s1.rate w) (st.info (st.slot p)).feerate = true := by
    rintro w ⟨hw, hw1, v, hv, hr⟩
    have hr' : redpar g v w := hr
    have hvV : inV g v := redpar_parent_inV hg hr'
    rcases hcls w hw with ⟨h, _⟩ | ⟨h, _⟩ | ⟨hwp, _, hwr⟩
    · exact absurd h hw1
    · rw [imw_rate_of_slot h]; exact hBlt
    · have hvC : st.slot v = st.slot p := hD.inC v hvV ((hD.slT v hvV).mp hv)
      have := hT v w hr' (by rw [hvC]; exact fun e => hwp e.symm)
      rw [hwr, ← hrC v hvC]; exact this
  have hPI1 : imwPI g false (st.info (st.slot p)).feerate (fun z => inV g z ∧ s1.slot z = st.slot p) s1
      (st.depSlot p c) := by
    refine ⟨hI1, hD.chT, hc0P, ?_, ?_, ?_, hparT, hgt', ?_, ?_, ?_⟩
    · intro x y hr hxy hx1 hy1 hnx hny
      have hr' : redpar g x y := hr
      have hxV := redpar_parent_inV hg hr'
      have hyV := hr'.1
      rcases hcls x hxV with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, hxs, hxr⟩
      · exact absurd h hx1
      · exact absurd ⟨hxV, h⟩ hnx
      rcases hcls y hyV with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, hys, hyr⟩
      · exact absurd h hy1
      · exact absurd ⟨hyV, h⟩ hny
      show feeRateLt (s1.rate y) (s1.rate x) = true
      rw [hxr, hyr]
      exact hT x y hr' (by rw [← hxs, ← hys]; exact hxy)
    · intro u w hu hw
      exact feeRateLt_trans _ _ _ (imw_rate_pos hg hI1 hw.1) hc0P (imw_rate_pos hg hI1 hu.1)
        (hchldT w hw) (hparT u hu)
    · intro w hw
      exact feeRateLt_trans _ _ _ (imw_rate_pos hg hI1 hw.1) hc0P hrTP (hchldT w hw) hgt'
    · rintro x ⟨hx, h⟩
      refine ⟨hx, ?_⟩
      show feeRateLt _ _ = true
      rw [imw_rate_of_slot h]; exact hBlt
    · rintro x y ⟨hx, h⟩ hr hyx
      have hr' : redpar g x y := hr
      have hyV := hr'.1
      show feeRateLt (s1.rate y) _ = true
      rcases hcls y hyV with ⟨h2, _⟩ | ⟨h2, _⟩ | ⟨hyp, _, hyr⟩
      · exact absurd hr' (hnoBT x y h h2)
      · exact absurd (h2.trans h.symm) hyx
      · rw [hyr]
        have hxC : st.slot x = st.slot p := ((hD.slB x hx).mp h).1
        have := hT x y hr' (by rw [hxC]; exact fun e => hyp e.symm)
        rw [hrC x hxC] at this; exact this
    · rintro x y ⟨hx, h⟩ hr hyx
      have hr' : redpar g y x := hr
      have hyV := redpar_parent_inV hg hr'
      show feeRateLt _ (s1.rate y) = true
      rcases hcls y hyV with ⟨h2, _⟩ | ⟨h2, _⟩ | ⟨hyp, _, hyr⟩
      · rw [imw_rate_of_slot h2]; exact hgt'
      · exact absurd (h2.trans h.symm) hyx
      · rw [hyr]
        have hxC : st.slot x = st.slot p := ((hD.slB x hx).mp h).1
        have := hT y x hr' (by rw [hxC]; exact hyp)
        rw [hrC x hxC] at this; exact this
  have hO1 := imw_seq hg s1.numTx s1 (st.depSlot p c) hPI1 (imw_chunkFrs_length hI1)
  rcases hA : s1.mergeSequenceAux false (st.depSlot p c) s1.numTx with ⟨s2, kT⟩
  rw [hA] at hO1
  dsimp only at hO1
  have hunf1 : s1.mergeSequence false (st.depSlot p c) = s2.enqueueSuboptimal kT := by
    simp only [SpanningForestState.mergeSequence, hA]
  rw [hunf1]
  have hQ2 : QueueOk s2 := by
    unfold QueueOk; rw [hO1.q1, hO1.q2, hD.q1, hD.q2]; exact hQ
  have hI2 := hO1.inv
  obtain ⟨hI2e, hsl2e, _, hin2e, hch2e, hfrs2e, hrate2e, _, hfrz2e⟩ := imw_enq_same hI2 kT
  obtain ⟨hQ2e, hmem2e, e1, he1⟩ := imw_enq_queue hQ2 kT
  generalize s2.enqueueSuboptimal kT = s2e at *
  have hExkT : ∀ z, inV g z → s1.slot z = st.slot p → s2.slot z ≠ kT := by
    intro z hz h h2
    have h0 := (hO1.e0 z ⟨hz, h⟩).2
    have h9 := hO1.u9
    rw [imw_rate_of_slot h2] at h0
    exact imwLt_asymm h0 h9
  have hEx2 : ∀ z, inV g z → s1.slot z = st.slot p → s2.slot z = st.slot p := by
    intro z hz h
    rw [(hO1.frame z hz (hExkT z hz h)).1.1]; exact h
  have hbk : st.slot p ≠ kT := fun h => hExkT c hD.cV hD.cB (by rw [hEx2 c hD.cV hD.cB]; exact h)
  have hEx2' : ∀ z, inV g z → s2.slot z = st.slot p → s1.slot z = st.slot p := by
    intro z hz h
    have := (hO1.frame z hz (by rw [h]; exact hbk)).1.1
    rw [← this]; exact h
  have hchB2 : s2.isChunk (st.slot p) := by
    have := (hI2.chunk c hD.cV).2.1
    rw [hEx2 c hD.cV hD.cB] at this; exact this
  have hrB2 : (s2.info (st.slot p)).feerate = (s1.info (st.slot p)).feerate := by
    have hF := (hO1.frame c hD.cV (hExkT c hD.cV hD.cB)).1
    have := imwFrz_rate hI1 hI2 hD.cV hF
    unfold SpanningForestState.rate at this
    rw [hEx2 c hD.cV hD.cB, hD.cB] at this; exact this
  have hPI2 : imwPI g true (st.info (st.slot p)).feerate (fun _ => False) s2 (st.slot p) := by
    have hpar : ∀ u, imwDpar g true s2 (st.slot p) u →
        feeRateLt (s2.rate u) (st.info (st.slot p)).feerate = true := by
      rintro u ⟨_, hu2, v, hv, hr⟩
      have hvV := (imwRel_inV hg hr).2
      exact hO1.e1 v u ⟨hvV, hEx2' v hvV hv⟩ hr (by rw [hv]; exact hu2)
    have hchl : ∀ w, imwDchild g true s2 (st.slot p) w →
        feeRateLt (st.info (st.slot p)).feerate (s2.rate w) = true := by
      rintro w ⟨_, hw2, v, hv, hr⟩
      have hvV := (imwRel_inV hg hr).1
      exact hO1.e2 v w ⟨hvV, hEx2' v hvV hv⟩ hr (by rw [hv]; exact hw2)
    refine ⟨hI2, hchB2, hc0P, ?_, ?_, ?_, ?_, ?_, fun _ h => h.elim, fun _ _ h => h.elim,
      fun _ _ h => h.elim⟩
    · intro x y hr hxy hx2 hy2 _ _
      exact hO1.strict y x hr (fun h => hxy h.symm) (fun h => hy2 (hEx2 y h.1 h.2))
        (fun h => hx2 (hEx2 x h.1 h.2))
    · intro u w hu hw
      exact feeRateLt_trans _ _ _ (imw_rate_pos hg hI2 hu.1) hc0P (imw_rate_pos hg hI2 hw.1)
        (hpar u hu) (hchl w hw)
    · intro w hw
      show feeRateLt _ _ = true
      rw [hrB2]
      exact feeRateLt_trans _ _ _ hrBP hc0P (imw_rate_pos hg hI2 hw.1) hBlt (hchl w hw)
    · exact hpar
    · show feeRateLt _ _ = true
      rw [hrB2]; exact hBlt
  have hPI2e := imwPI_congr hI2e hsl2e hrate2e hin2e hch2e hPI2
  have hO2 := imw_seq hg s2e.numTx s2e (st.slot p) hPI2e (imw_chunkFrs_length hI2e)
  rcases hA2 : s2e.mergeSequenceAux true (st.slot p) s2e.numTx with ⟨s3, kB⟩
  rw [hA2] at hO2
  dsimp only at hO2
  have hunf2 : s2e.mergeSequence true (st.slot p) = s3.enqueueSuboptimal kB := by
    simp only [SpanningForestState.mergeSequence, hA2]
  rw [hunf2]
  have hQ3 : QueueOk s3 := by
    unfold QueueOk; rw [hO2.q1, hO2.q2]; exact hQ2e
  obtain ⟨hI4, hsl4, _, _, _, hfrs4, hrate4, _, hfrz4⟩ := imw_enq_same hO2.inv kB
  obtain ⟨hQ4, hmem4, e2, he2⟩ := imw_enq_queue hQ3 kB
  generalize s3.enqueueSuboptimal kB = s4 at *
  refine ⟨hI4, ?_, ?_, hQ4, ⟨e1 ++ e2, ?_⟩, ?_⟩
  · intro x y hr hne
    show feeRateLt (s4.rate y) (s4.rate x) = true
    rw [hrate4]
    rw [hsl4] at hne
    exact hO2.strict y x hr (fun h => hne h.symm) id id
  · obtain ⟨R0, P0, P1⟩ := hD.frs
    obtain ⟨ds, R1, Q1, Q2, chD, gtD, posD, sumD, -⟩ := hO1.frs
    obtain ⟨es, R3, W1, W2, chE, ltE, posE, sumE, -⟩ := hO2.frs
    rw [hin2e, hrB2] at W1 chE sumE
    have hc0T' : feeRateLt (st.info (st.slot p)).feerate (s2.info kT).feerate = true := hO1.u9
    have hrBmem : (s1.info (st.slot p)).feerate ∈ R1 := by
      have h1 := Q2.subset (show (s1.info (st.slot p)).feerate ∈ s2.chunkFrs by
        rw [← hrB2]; exact imw_mem_chunkFrs hchB2)
      rcases List.mem_cons.mp h1 with h | h
      · exfalso; rw [h] at hBlt; exact imwLt_asymm (d := false) hBlt hc0T'
      · exact h
    obtain ⟨a1, b1, hR1⟩ := List.append_of_mem hrBmem
    have hR1p : R1.Perm ((s1.info (st.slot p)).feerate :: (a1 ++ b1)) := by
      rw [hR1]; exact List.perm_middle
    have hR0 : R0.Perm (ds ++ (a1 ++ b1)) := by
      have h1 : ((s1.info (st.slot p)).feerate :: R0).Perm (ds ++ R1) := (P1.symm.trans Q1).cons_inv
      have h2 : (ds ++ R1).Perm ((s1.info (st.slot p)).feerate :: (ds ++ (a1 ++ b1))) :=
        (List.Perm.append_left ds hR1p).trans List.perm_middle
      exact (h1.trans h2).cons_inv
    have hS2 : s2e.chunkFrs.Perm ((s1.info (st.slot p)).feerate :: (s2.info kT).feerate :: (a1 ++ b1)) := by
      rw [hfrs2e]
      exact (Q2.trans (List.Perm.cons _ hR1p)).trans (List.Perm.swap _ _ _)
    have h3 : ((s2.info kT).feerate :: (a1 ++ b1)).Perm (es ++ R3) := (hS2.symm.trans W1).cons_inv
    have hT'mem : (s2.info kT).feerate ∈ R3 := by
      have := h3.subset (List.mem_cons_self ..)
      rcases List.mem_append.mp this with h | h
      · exfalso
        exact imwLt_asymm (d := false) (ltE _ h) hc0T'
      · exact h
    obtain ⟨a3, b3, hR3⟩ := List.append_of_mem hT'mem
    have hR3p : R3.Perm ((s2.info kT).feerate :: (a3 ++ b3)) := by
      rw [hR3]; exact List.perm_middle
    have hR1' : (a1 ++ b1).Perm (es ++ (a3 ++ b3)) := by
      have h4 : (es ++ R3).Perm ((s2.info kT).feerate :: (es ++ (a3 ++ b3))) :=
        (List.Perm.append_left es hR3p).trans List.perm_middle
      exact (h3.trans h4).cons_inv
    have hpSt : st.chunkFrs.Perm ((st.info (st.slot p)).feerate :: ds ++ es ++ (a3 ++ b3)) := by
      refine P0.trans (List.Perm.cons _ ?_)
      show R0.Perm (ds ++ es ++ (a3 ++ b3))
      rw [List.append_assoc]
      exact hR0.trans (List.Perm.append_left ds hR1')
    have hpS4 : s4.chunkFrs.Perm ((s2.info kT).feerate :: (s3.info kB).feerate :: (a3 ++ b3)) := by
      rw [hfrs4]
      exact (W2.trans (List.Perm.cons _ hR3p)).trans (List.Perm.swap _ _ _)
    intro p' q hq
    rw [legendreExcess_perm hpSt, legendreExcess_perm hpS4, sumD, sumE]
    exact imw_legendre _ _ _ ds es _ hrTP hrBP posD posE hD.feeC hgt' gtD ltE (imwChain_up chD)
      (imwChain_down chE) p' q hq
  · rw [he2, hO2.q1, he1, hO1.q1, hD.q1, List.append_assoc]
  · intro a b hab hqa
    have haV := (hI4.act_inV hg hab).1
    have hq3 : s3.suboptimalChunks ⊆ s4.suboptimalChunks := by
      rw [he2]; exact List.subset_append_left _ _
    have hkT4 : kT ∈ s4.suboptimalChunks := hq3 (by rw [hO2.q1]; exact hmem2e)
    have ha3 : s3.slot a ≠ kB := by
      intro h; apply hqa; rw [hsl4, h]; exact hmem4
    obtain ⟨hF3, ha2e⟩ := hO2.frame a haV ha3
    have ha2 : s2.slot a ≠ kT := by
      intro h; apply hqa; rw [hsl4, hF3.1, hsl2e, h]; exact hkT4
    obtain ⟨hF2, ha1T⟩ := hO1.frame a haV ha2
    have ha1B : s1.slot a ≠ st.slot p := by
      rw [← hF2.1, ← hsl2e]; exact ha2e
    have hap : st.slot a ≠ st.slot p := by
      intro h
      rcases hcls a haV with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
      · exact ha1T h1
      · exact ha1B h1
      · exact h1 h
    have hF : imwFrz g st s4 a :=
      imwFrz_trans (imwFrz_trans (imwFrz_trans (imwFrz_trans (hD.frz a haV hap) hF2) (hfrz2e a)) hF3)
        (hfrz4 a)
    obtain ⟨h1, h2⟩ := imwFrz_dep hg hI hI4 haV hF hab
    exact ⟨h1, hap, hF.1, imwFrz_rate hI hI4 haV hF, h2⟩

theorem improve_spec {g : DepGraph} {st : SpanningForestState} (hg : GraphWF g) (hI : Inv g st)
    (hT : StrictTopo g st) (hQ : QueueOk st) {p c : Nat} (hpc : st.act p c)
    (hgt : feeRateLt (st.rate p) (st.info (st.depSlot p c)).feerate = true) :
    Inv g (st.improve p c) ∧ StrictTopo g (st.improve p c) ∧ LegGe st (st.improve p c) ∧
    QueueOk (st.improve p c) ∧
    (∃ extra, (st.improve p c).suboptimalChunks = st.suboptimalChunks ++ extra) ∧
    (∀ a b, (st.improve p c).act a b → (st.improve p c).slot a ∉ (st.improve p c).suboptimalChunks →
      st.act a b ∧ st.slot a ≠ st.slot p ∧ (st.improve p c).slot a = st.slot a ∧
      (st.improve p c).rate a = st.rate a ∧
      ((st.improve p c).info ((st.improve p c).depSlot a b)).feerate = (st.info (st.depSlot a b)).feerate) := by
  show imwGoal g st p (st.improve p c)
  have hD := imw_dz hg hI hpc
  obtain ⟨-, -, h21, h22, -⟩ := deactivate_spec hg hI hpc
  rcases hd : st.deactivate p c with ⟨s1, tS', bS'⟩
  rw [hd] at h21 h22 hD
  dsimp only at h21 h22 hD
  subst h21 h22
  have hunf : st.improve p c =
      if maskOverlaps (s1.reachableUp.getD (st.depSlot p c) 0) (s1.info (st.slot p)).transactions = true then
        (s1.mergeChunks (st.slot p) (st.depSlot p c)).1.enqueueSuboptimal
          (s1.mergeChunks (st.slot p) (st.depSlot p c)).2
      else (s1.mergeSequence false (st.depSlot p c)).mergeSequence true (st.slot p) := by
    simp only [SpanningForestState.improve, hd]
    rfl
  rw [hunf]
  by_cases hov : maskOverlaps (s1.reachableUp.getD (st.depSlot p c) 0) (s1.info (st.slot p)).transactions = true
  · rw [ite_eq_left hov]
    exact imw_overlap hg hI hT hQ hpc hD hov
  · rw [ite_eq_right hov]
    exact imw_seqBranch hg hI hT hQ hpc hgt hD hov

end ClusterLinearize
