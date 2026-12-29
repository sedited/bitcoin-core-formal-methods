import ClusterLinearize.SflAlg

open Common

namespace ClusterLinearize

theorem mzSum_pos {g : DepGraph} (hg : GraphWF g) (L : List Nat) (hL : ∀ y ∈ L, inV g y) (hne : L ≠ []) :
    0 < (sumFeeFrac (L.map g.feeRate)).size := by
  induction L with
  | nil => exact absurd rfl hne
  | cons a rest ih =>
    have ha : 0 < (g.feeRate a).size := hg.valid.posSize a (hL a (by simp))
    simp only [List.map_cons, sumFeeFrac, FeeFrac.add]
    by_cases hr : rest = []
    · subst hr; simp [sumFeeFrac, FeeFrac.empty]; exact ha
    · have := ih (fun y hy => hL y (by simp [hy])) hr
      omega

theorem mzMaskFee_pos {g : DepGraph} (hg : GraphWF g) {m : Nat} (hm : ∀ y, maskHas m y = true → inV g y)
    {x : Nat} (hx : maskHas m x = true) : 0 < (maskFee g m).size := by
  unfold maskFee
  apply mzSum_pos hg
  · intro y hy; exact hm y ((mem_maskToList_iff m y).mp hy)
  · intro h
    have : x ∈ maskToList m := (mem_maskToList_iff m x).mpr hx
    rw [h] at this; simp at this

theorem mzChunk_pos {g : DepGraph} {st : SpanningForestState} (hg : GraphWF g) (hI : Inv g st)
    {s : Nat} (hs : st.isChunk s) : 0 < (st.info s).feerate.size := by
  obtain ⟨_, x, hx, rfl⟩ := hI.chunkSlot s hs
  rw [(hI.chunk x hx).2.2.2]
  exact mzMaskFee_pos hg (fun y hy => ((hI.mem_chunk hx y).mp hy).1) ((hI.mem_chunk hx x).mpr ⟨hx, Conn.refl x⟩)

theorem mzRate_pos {g : DepGraph} {st : SpanningForestState} (hg : GraphWF g) (hI : Inv g st)
    {x : Nat} (hx : inV g x) : 0 < (st.rate x).size :=
  mzChunk_pos hg hI (hI.chunk x hx).2.1

theorem mzCountP_lt (L : List Nat) (P Q : Nat → Bool) (h : ∀ a ∈ L, P a = true → Q a = true)
    (a : Nat) (ha : a ∈ L) (hQ : Q a = true) (hP : P a = false) : L.countP P < L.countP Q := by
  induction L with
  | nil => simp at ha
  | cons b rest ih =>
    have hle : rest.countP P ≤ rest.countP Q :=
      List.countP_mono_left (fun x hx hp => h x (by simp [hx]) hp)
    rw [List.countP_cons, List.countP_cons]
    rcases List.mem_cons.mp ha with rfl | hr
    · simp [hQ, hP]; omega
    · have := ih (fun x hx hp => h x (by simp [hx]) hp) hr
      have hb := h b (by simp)
      cases hPb : P b <;> cases hQb : Q b <;> simp [hPb, hQb] at hb ⊢ <;> omega


def mzFO (g : DepGraph) (P : Nat → Prop) (fr : FeeFrac) : Prop :=
  ∃ M, (∀ y, maskHas M y = true ↔ inV g y ∧ P y) ∧ fr = maskFee g M

theorem mzFO_congr {g : DepGraph} {P Q : Nat → Prop} {a b : FeeFrac} (ha : mzFO g P a) (hb : mzFO g Q b)
    (h : ∀ y, inV g y → (P y ↔ Q y)) : a = b := by
  obtain ⟨M, hM, rfl⟩ := ha
  obtain ⟨N, hN, rfl⟩ := hb
  have : M = N := mask_ext_iff (fun y => by
    rw [hM, hN]; exact ⟨fun ⟨h1, h2⟩ => ⟨h1, (h y h1).1 h2⟩, fun ⟨h1, h2⟩ => ⟨h1, (h y h1).2 h2⟩⟩)
  rw [this]

theorem mzFO_add {g : DepGraph} {P Q R : Nat → Prop} {a b c : FeeFrac} (ha : mzFO g P a) (hb : mzFO g Q b)
    (hc : mzFO g R c) (h : ∀ y, inV g y → (R y ↔ P y ∨ Q y)) (hd : ∀ y, inV g y → P y → Q y → False) :
    c = FeeFrac.add a b := by
  obtain ⟨M, hM, rfl⟩ := ha
  obtain ⟨N, hN, rfl⟩ := hb
  obtain ⟨K, hK, rfl⟩ := hc
  have hdisj : ∀ x, maskHas M x = true → maskHas N x = false := by
    intro x hx
    cases hx2 : maskHas N x
    · rfl
    · have h1 := (hM x).1 hx
      have h2 := (hN x).1 hx2
      exact absurd (hd x h1.1 h1.2 h2.2) id
  have : K = M ||| N := mask_ext_iff (fun y => by
    rw [hK, maskHas_or_iff, hM, hN]
    constructor
    · rintro ⟨h1, h2⟩
      rcases (h y h1).1 h2 with h3 | h3
      · exact Or.inl ⟨h1, h3⟩
      · exact Or.inr ⟨h1, h3⟩
    · rintro (⟨h1, h3⟩ | ⟨h1, h3⟩)
      · exact ⟨h1, (h y h1).2 (Or.inl h3)⟩
      · exact ⟨h1, (h y h1).2 (Or.inr h3)⟩)
  rw [this, maskFee_or g hdisj]

theorem mzFO_pos {g : DepGraph} (hg : GraphWF g) {P : Nat → Prop} {a : FeeFrac} (ha : mzFO g P a)
    {x : Nat} (hx : inV g x) (hPx : P x) : 0 < a.size := by
  obtain ⟨M, hM, rfl⟩ := ha
  exact mzMaskFee_pos hg (fun y hy => ((hM y).1 hy).1) ((hM x).2 ⟨hx, hPx⟩)

theorem mzFO_chunk {g : DepGraph} {st : SpanningForestState} (hI : Inv g st) {x : Nat} (hx : inV g x) :
    mzFO g (Conn st.act x) (st.rate x) :=
  ⟨_, hI.mem_chunk hx, (hI.chunk x hx).2.2.2⟩

theorem mzFO_top {g : DepGraph} {st : SpanningForestState} (hI : Inv g st) {a b : Nat} (hab : st.act a b) :
    mzFO g (Conn (edgeMinus st.act a b) a) (st.info (st.depSlot a b)).feerate :=
  ⟨_, (hI.dep a b hab).2.2.1, (hI.dep a b hab).2.2.2⟩

def mzLf (f x : FeeFrac) : Int := x.fee * f.size - f.fee * x.size

theorem mzLf_add (f a b : FeeFrac) : mzLf f (FeeFrac.add a b) = mzLf f a + mzLf f b := by
  simp only [mzLf, FeeFrac.add, Int.add_mul, Int.mul_add]; omega

theorem mzLf_self (f : FeeFrac) : mzLf f f = 0 := by
  simp only [mzLf]; rw [Int.mul_comm]; omega

theorem mzLe_iff (x f : FeeFrac) : feeRateLe x f = true ↔ mzLf f x ≤ 0 := by
  simp only [feeRateLe, mzLf, decide_eq_true_eq]; omega

theorem mzLt_false_iff (x f : FeeFrac) : feeRateLt x f = false ↔ 0 ≤ mzLf f x := by
  simp only [feeRateLt, mzLf, decide_eq_false_iff_not]; omega

theorem mzLe_of_lf {f x y : FeeFrac} (hf : 0 < f.size) (hy : 0 ≤ y.size) (hx : mzLf f x ≤ 0)
    (hy0 : mzLf f y = 0) : feeRateLe x y = true := by
  simp only [feeRateLe, mzLf, decide_eq_true_eq] at hx hy0 ⊢
  have h1 : x.fee * f.size * y.size ≤ f.fee * x.size * y.size :=
    Int.mul_le_mul_of_nonneg_right (by omega) hy
  have h2 : y.fee * f.size * x.size = f.fee * y.size * x.size := by
    rw [show y.fee * f.size = f.fee * y.size by omega]
  have e1 : x.fee * f.size * y.size = (x.fee * y.size) * f.size := by
    rw [Int.mul_assoc, Int.mul_comm f.size y.size, ← Int.mul_assoc]
  have e2 : f.fee * x.size * y.size = f.fee * y.size * x.size := by
    rw [Int.mul_assoc, Int.mul_comm x.size y.size, ← Int.mul_assoc]
  have e3 : y.fee * f.size * x.size = (y.fee * x.size) * f.size := by
    rw [Int.mul_assoc, Int.mul_comm f.size x.size, ← Int.mul_assoc]
  exact int_mul_le_of_pos hf (by omega)

theorem mzLe_of_lf' {f x y : FeeFrac} (hf : 0 < f.size) (hx : 0 ≤ x.size) (hx0 : mzLf f x = 0)
    (hy : 0 ≤ mzLf f y) : feeRateLe x y = true := by
  simp only [feeRateLe, mzLf, decide_eq_true_eq] at hx0 hy ⊢
  have h1 : f.fee * y.size * x.size ≤ y.fee * f.size * x.size :=
    Int.mul_le_mul_of_nonneg_right (by omega) hx
  have h2 : x.fee * f.size * y.size = f.fee * x.size * y.size := by
    rw [show x.fee * f.size = f.fee * x.size by omega]
  have e1 : x.fee * f.size * y.size = (x.fee * y.size) * f.size := by
    rw [Int.mul_assoc, Int.mul_comm f.size y.size, ← Int.mul_assoc]
  have e2 : f.fee * x.size * y.size = f.fee * y.size * x.size := by
    rw [Int.mul_assoc, Int.mul_comm x.size y.size, ← Int.mul_assoc]
  have e3 : y.fee * f.size * x.size = (y.fee * x.size) * f.size := by
    rw [Int.mul_assoc, Int.mul_comm f.size x.size, ← Int.mul_assoc]
  exact int_mul_le_of_pos hf (by omega)


theorem mzRate_eq_of_conn {g : DepGraph} {st : SpanningForestState} (hI : Inv g st) {x y : Nat}
    (hx : inV g x) (hy : inV g y) (h : Conn st.act x y) : st.rate y = st.rate x := by
  unfold SpanningForestState.rate; rw [hI.slotConn x y hx hy h]

theorem mzSplit {g : DepGraph} {st st1 : SpanningForestState} (hg : GraphWF g) (hI : Inv g st)
    (hO : TopsLe st) {p c : Nat} (hpc : st.act p c)
    (hge : feeRateLt (st.info (st.depSlot p c)).feerate (st.rate p) = false)
    (hI1 : Inv g st1) (hact : st1.act = edgeMinus st.act p c) :
    mzLf (st.rate p) (st1.rate p) = 0 ∧ mzLf (st.rate p) (st1.rate c) = 0 ∧
    st.rate p = FeeFrac.add (st1.rate p) (st1.rate c) ∧
    (∀ z, inV g z → ¬Conn st.act p z → st1.rate z = st.rate z) ∧
    (∀ a b, st1.act a b → Conn st.act p a → mzLf (st.rate p) (st1.info (st1.depSlot a b)).feerate ≤ 0) ∧
    (∀ a b, st1.act a b → ¬Conn st.act p a →
      (st1.info (st1.depSlot a b)).feerate = (st.info (st.depSlot a b)).feerate) := by
  have hF := hI.forest
  have hpV : inV g p := (hI.act_inV hg hpc).1
  have hcV : inV g c := (hI.act_inV hg hpc).2
  have hsplit : ∀ y, Conn st.act p y ↔ Conn (edgeMinus st.act p c) p y ∨ Conn (edgeMinus st.act p c) c y := by
    intro y
    rw [forest_split hF hpc p y]
    constructor
    · rintro (h | ⟨_, h⟩ | ⟨_, h⟩)
      · exact Or.inl h
      · exact Or.inr h
      · exact Or.inl h
    · rintro (h | h)
      · exact Or.inl h
      · exact Or.inr (Or.inl ⟨Conn.refl p, h⟩)
  have hdisj := fun y h1 h2 => forest_split_disjoint hF hpc y h1 h2
  have hch1 : ∀ z, inV g z → mzFO g (Conn (edgeMinus st.act p c) z) (st1.rate z) := by
    intro z hz; have := mzFO_chunk hI1 hz; rw [hact] at this; exact this
  have htop1 : ∀ a b, st1.act a b →
      mzFO g (Conn (edgeMinus (edgeMinus st.act p c) a b) a) (st1.info (st1.depSlot a b)).feerate := by
    intro a b h; have := mzFO_top hI1 h; rw [hact] at this; exact this
  have hT1 : st1.rate p = (st.info (st.depSlot p c)).feerate :=
    mzFO_congr (hch1 p hpV) (mzFO_top hI hpc) (fun y _ => Iff.rfl)
  have hLT : mzLf (st.rate p) (st1.rate p) = 0 := by
    rw [hT1]
    have h1 := (mzLe_iff _ _).1 (hO p c hpc)
    have h2 := (mzLt_false_iff _ _).1 hge
    omega
  have hadd : st.rate p = FeeFrac.add (st1.rate p) (st1.rate c) :=
    mzFO_add (hch1 p hpV) (hch1 c hcV) (mzFO_chunk hI hpV) (fun y _ => hsplit y)
      (fun y _ h1 h2 => hdisj y h1 h2)
  have hLB : mzLf (st.rate p) (st1.rate c) = 0 := by
    have h := mzLf_self (st.rate p)
    conv at h => lhs; arg 2; rw [hadd]
    rw [mzLf_add] at h
    omega
  refine ⟨hLT, hLB, hadd, ?_, ?_, ?_⟩
  · intro z hz hnz
    exact mzFO_congr (hch1 z hz) (mzFO_chunk hI hz)
      (fun y _ => conn_edgeMinus_of_not_conn st.act p c z y (fun h => hnz h.symm))
  · intro a b h1 hpa
    have hab : st.act a b := by rw [hact] at h1; exact h1.1
    have hne : ¬(a = p ∧ b = c) := by rw [hact] at h1; exact h1.2
    have haV : inV g a := (hI.act_inV hg hab).1
    have hra : st.rate a = st.rate p := mzRate_eq_of_conn hI hpV haV hpa
    have hOl : mzLf (st.rate p) (st.info (st.depSlot a b)).feerate ≤ 0 := by
      have := hO a b hab; rw [hra, mzLe_iff] at this; exact this
    have hOF := mzFO_top hI hab
    have h1F := htop1 a b h1
    rcases (hsplit a).1 hpa with hT | hB
    · have key := top_after_deactivate_top hF hpc hab hne hT
      by_cases hap : Conn (edgeMinus st.act a b) a p
      · have hsum := mzFO_add h1F (hch1 c hcV) hOF (by
          intro y _
          constructor
          · intro hO'
            by_cases hBy : Conn (edgeMinus st.act p c) c y
            · exact Or.inr hBy
            · exact Or.inl ((key y).2 ⟨hO', fun h => hBy h.2⟩)
          · rintro (h | hBy)
            · exact ((key y).1 h).1
            · refine Conn.trans (Conn.fwd hap ⟨hpc, fun h => hne ⟨h.1.symm, h.2.symm⟩⟩) ?_
              have hna : ¬Conn (edgeMinus st.act p c) c a := fun h => hdisj a hT h
              exact Conn.mono (fun x y h => ⟨h.1.1, h.2⟩)
                ((conn_edgeMinus_of_not_conn _ a b c y hna).2 hBy))
          (fun y _ h hBy => ((key y).1 h).2 ⟨hap, hBy⟩)
        rw [hsum, mzLf_add] at hOl
        omega
      · have : (st1.info (st1.depSlot a b)).feerate = (st.info (st.depSlot a b)).feerate :=
          mzFO_congr h1F hOF (fun y _ => ⟨fun h => ((key y).1 h).1, fun h => (key y).2 ⟨h, fun h' => hap h'.1⟩⟩)
        rw [this]; exact hOl
    · have key := top_after_deactivate_bottom hF hpc hab hne hB
      by_cases hac : Conn (edgeMinus st.act a b) a c
      · have hsum := mzFO_add h1F (hch1 p hpV) hOF (by
          intro y _
          constructor
          · intro hO'
            by_cases hTy : Conn (edgeMinus st.act p c) p y
            · exact Or.inr hTy
            · exact Or.inl ((key y).2 ⟨hO', fun h => hTy h.2⟩)
          · rintro (h | hTy)
            · exact ((key y).1 h).1
            · refine Conn.trans (Conn.bwd hac ⟨hpc, fun h => hne ⟨h.1.symm, h.2.symm⟩⟩) ?_
              have hna : ¬Conn (edgeMinus st.act p c) p a := fun h => hdisj a h hB
              exact Conn.mono (fun x y h => ⟨h.1.1, h.2⟩)
                ((conn_edgeMinus_of_not_conn _ a b p y hna).2 hTy))
          (fun y _ h hTy => ((key y).1 h).2 ⟨hac, hTy⟩)
        rw [hsum, mzLf_add] at hOl
        omega
      · have : (st1.info (st1.depSlot a b)).feerate = (st.info (st.depSlot a b)).feerate :=
          mzFO_congr h1F hOF (fun y _ => ⟨fun h => ((key y).1 h).1, fun h => (key y).2 ⟨h, fun h' => hac h'.1⟩⟩)
        rw [this]; exact hOl
  · intro a b h1 hpa
    have hab : st.act a b := by rw [hact] at h1; exact h1.1
    refine mzFO_congr (htop1 a b h1) (mzFO_top hI hab) (fun y _ => ?_)
    rw [dz_minus_comm]
    exact conn_edgeMinus_of_not_conn _ p c a y
      (fun h => hpa (Conn.mono (fun x y h => h.1) h).symm)


theorem mzMerge {g : DepGraph} {st st1 st2 : SpanningForestState} (hg : GraphWF g) (hI : Inv g st)
    (hO : TopsLe st) {p c : Nat} (hpc : st.act p c)
    (hge : feeRateLt (st.info (st.depSlot p c)).feerate (st.rate p) = false)
    (hI1 : Inv g st1) (hact1 : st1.act = edgeMinus st.act p c)
    (hI2 : Inv g st2) {u v : Nat} (hu : Conn (edgeMinus st.act p c) c u) (hv : Conn (edgeMinus st.act p c) p v)
    (hact2 : st2.act = edgePlus st1.act u v) :
    (∀ x y, Conn st2.act x y ↔ Conn st.act x y) ∧ (∀ z, inV g z → st2.rate z = st.rate z) ∧ TopsLe st2 := by
  obtain ⟨hLT, hLB, -, -, hSe, hSf⟩ := mzSplit hg hI hO hpc hge hI1 hact1
  have hF := hI.forest
  have hpV : inV g p := (hI.act_inV hg hpc).1
  have hcV : inV g c := (hI.act_inV hg hpc).2
  have hF1 : Forest (edgeMinus st.act p c) := forest_mono hF (fun a b h => h.1)
  have hdisj := fun y h1 h2 => forest_split_disjoint hF hpc y h1 h2
  have hsplit : ∀ y, Conn st.act p y ↔ Conn (edgeMinus st.act p c) p y ∨ Conn (edgeMinus st.act p c) c y := by
    intro y
    rw [forest_split hF hpc p y]
    constructor
    · rintro (h | ⟨_, h⟩ | ⟨_, h⟩)
      · exact Or.inl h
      · exact Or.inr h
      · exact Or.inl h
    · rintro (h | h)
      · exact Or.inl h
      · exact Or.inr (Or.inl ⟨Conn.refl p, h⟩)
  have hnuv : ¬Conn (edgeMinus st.act p c) u v := fun h => hdisj v hv (hu.trans h)
  have hconn : ∀ x y, Conn st2.act x y ↔ Conn st.act x y := by
    intro x y
    rw [hact2, hact1, conn_edgePlus_iff, forest_split hF hpc x y]
    constructor
    · rintro (h | ⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact Or.inl h
      · exact Or.inr (Or.inr ⟨h1.trans hu.symm, hv.trans h2⟩)
      · exact Or.inr (Or.inl ⟨h1.trans hv.symm, hu.trans h2⟩)
    · rintro (h | ⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact Or.inl h
      · exact Or.inr (Or.inr ⟨h1.trans hv, hu.symm.trans h2⟩)
      · exact Or.inr (Or.inl ⟨h1.trans hu, hv.symm.trans h2⟩)
  have hrate : ∀ z, inV g z → st2.rate z = st.rate z := fun z hz =>
    mzFO_congr (mzFO_chunk hI2 hz) (mzFO_chunk hI hz) (fun y _ => hconn z y)
  refine ⟨hconn, hrate, ?_⟩
  have hch1 : ∀ z, inV g z → mzFO g (Conn (edgeMinus st.act p c) z) (st1.rate z) := by
    intro z hz; have := mzFO_chunk hI1 hz; rw [hact1] at this; exact this
  intro a b h2
  have h2F := mzFO_top hI2 h2
  rw [hact2] at h2F h2
  have haV : inV g a := (hI2.act_inV hg (by rw [hact2]; exact h2)).1
  rw [hrate a haV]
  rcases h2 with h1 | ⟨rfl, rfl⟩
  · have hE1 : edgeMinus st.act p c a b := by rw [hact1] at h1; exact h1
    have hne : ¬(u = a ∧ v = b) := by
      rintro ⟨rfl, rfl⟩; exact hnuv (Conn.edge hE1)
    have h1F := mzFO_top hI1 h1
    rw [hact1] at h1F h2F
    by_cases hpa : Conn st.act p a
    · rw [mzRate_eq_of_conn hI hpV haV hpa, mzLe_iff]
      have hl1 := hSe a b h1 hpa
      rcases (hsplit a).1 hpa with hT | hB
      · have key := top_after_activate_right hF1 hnuv hE1 (hv.symm.trans hT)
        by_cases hav : Conn (edgeMinus (edgeMinus st.act p c) a b) a v
        · have hsum := mzFO_add h1F (hch1 c hcV) h2F (by
            intro y _
            rw [key y]
            constructor
            · rintro (h | ⟨_, h⟩)
              · exact Or.inl h
              · exact Or.inr (hu.trans h)
            · rintro (h | h)
              · exact Or.inl h
              · exact Or.inr ⟨hav, hu.symm.trans h⟩)
            (fun y _ h hB => hdisj y (hT.trans (Conn.mono (fun _ _ h => h.1) h)) hB)
          rw [hsum, mzLf_add]; omega
        · have : (st2.info (st2.depSlot a b)).feerate = (st1.info (st1.depSlot a b)).feerate :=
            mzFO_congr h2F h1F (fun y _ => by
              rw [key y]
              exact ⟨fun h => h.elim id (fun h' => absurd h'.1 hav), Or.inl⟩)
          rw [this]; exact hl1
      · have key := top_after_activate_left hF1 hnuv hE1 (hu.symm.trans hB)
        by_cases hau : Conn (edgeMinus (edgeMinus st.act p c) a b) a u
        · have hsum := mzFO_add h1F (hch1 p hpV) h2F (by
            intro y _
            rw [key y]
            constructor
            · rintro (h | ⟨_, h⟩)
              · exact Or.inl h
              · exact Or.inr (hv.trans h)
            · rintro (h | h)
              · exact Or.inl h
              · exact Or.inr ⟨hau, hv.symm.trans h⟩)
            (fun y _ h hT => hdisj y hT (hB.trans (Conn.mono (fun _ _ h => h.1) h)))
          rw [hsum, mzLf_add]; omega
        · have : (st2.info (st2.depSlot a b)).feerate = (st1.info (st1.depSlot a b)).feerate :=
            mzFO_congr h2F h1F (fun y _ => by
              rw [key y]
              exact ⟨fun h => h.elim id (fun h' => absurd h'.1 hau), Or.inl⟩)
          rw [this]; exact hl1
    · have hpu : Conn st.act p u := (hsplit u).2 (Or.inr hu)
      have hpv : Conn st.act p v := (hsplit v).2 (Or.inl hv)
      have hmono : ∀ y, Conn (edgeMinus (edgeMinus st.act p c) a b) a y → Conn st.act a y :=
        fun y h => Conn.mono (fun _ _ h => h.1.1) h
      have : (st2.info (st2.depSlot a b)).feerate = (st1.info (st1.depSlot a b)).feerate :=
        mzFO_congr h2F h1F (fun y _ => by
          rw [edgePlus_minus_comm _ u v a b hne, conn_edgePlus_iff]
          constructor
          · rintro (h | ⟨h, _⟩ | ⟨h, _⟩)
            · exact h
            · exact absurd (hpu.trans (hmono u h).symm) hpa
            · exact absurd (hpv.trans (hmono v h).symm) hpa
          · exact Or.inl)
      rw [this, hSf a b h1 hpa]
      exact hO a b hE1.1
  · have hE : ¬edgeMinus st.act p c a b := fun h => hnuv (Conn.edge h)
    have hpu : Conn st.act p a := (hsplit a).2 (Or.inr hu)
    rw [mzRate_eq_of_conn hI hpV haV hpu, mzLe_iff]
    rw [hact1, edgeMinus_plus_self _ _ _ hE] at h2F
    have : (st2.info (st2.depSlot a b)).feerate = st1.rate c :=
      mzFO_congr h2F (hch1 c hcV) (fun y _ => ⟨fun h => hu.trans h, fun h => hu.symm.trans h⟩)
    rw [this, hLB]
    exact Int.le_refl 0


theorem mzFrs {st st' : SpanningForestState} {s : Nat} (hs : st.isChunk s) (A : List Nat) (hA : A.Nodup)
    (hAK : ∀ k ∈ A, st.isChunk k → k = s)
    (hK' : ∀ k, st'.isChunk k ↔ (st.isChunk k ∧ k ≠ s) ∨ k ∈ A)
    (hF : ∀ k, st.isChunk k → k ≠ s → (st'.info k).feerate = (st.info k).feerate) (p q : Int) :
    legendreExcess st'.chunkFrs p q + legendreTerm (st.info s).feerate p q =
      legendreExcess (A.map (fun k => (st'.info k).feerate)) p q + legendreExcess st.chunkFrs p q := by
  have hKn := maskToList_nodup st.chunkIdxs
  have hsK : s ∈ maskToList st.chunkIdxs := (mem_maskToList_iff _ _).mpr hs
  have hp1 : (maskToList st'.chunkIdxs).Perm (A ++ (maskToList st.chunkIdxs).erase s) := by
    apply perm_of_nodup_of_mem_iff (maskToList_nodup _)
    · rw [List.nodup_append]
      refine ⟨hA, hKn.erase s, ?_⟩
      intro a ha b hb hab
      subst hab
      rw [hKn.mem_erase_iff, mem_maskToList_iff] at hb
      exact hb.1 (hAK a ha hb.2)
    · intro k
      rw [mem_maskToList_iff, List.mem_append, hKn.mem_erase_iff, mem_maskToList_iff]
      have := hK' k
      unfold SpanningForestState.isChunk at this
      rw [this]
      constructor
      · rintro (⟨h1, h2⟩ | h)
        · exact Or.inr ⟨h2, h1⟩
        · exact Or.inl h
      · rintro (h | ⟨h1, h2⟩)
        · exact Or.inr h
        · exact Or.inl ⟨h2, h1⟩
  have hp2 := List.perm_cons_erase hsK
  have e1 : legendreExcess st'.chunkFrs p q =
      legendreExcess ((A ++ (maskToList st.chunkIdxs).erase s).map (fun k => (st'.info k).feerate)) p q :=
    legendreExcess_perm (hp1.map _) p q
  have e2 : legendreExcess st.chunkFrs p q =
      legendreExcess ((s :: (maskToList st.chunkIdxs).erase s).map (fun k => (st.info k).feerate)) p q :=
    legendreExcess_perm (hp2.map _) p q
  have e3 : ((maskToList st.chunkIdxs).erase s).map (fun k => (st'.info k).feerate) =
      ((maskToList st.chunkIdxs).erase s).map (fun k => (st.info k).feerate) := by
    apply List.map_congr_left
    intro k hk
    rw [hKn.mem_erase_iff, mem_maskToList_iff] at hk
    exact hF k hk.2 hk.1
  rw [e1, e2, List.map_append, legendreExcess_append, e3, List.map_cons, legendreExcess]
  omega

theorem mzTerm_sub (a b : FeeFrac) (p q : Int) :
    legendreTerm (FeeFrac.add a b) p q ≤ legendreTerm a p q + legendreTerm b p q := by
  simp only [legendreTerm, FeeFrac.add, Int.add_mul, Int.mul_add]
  omega


theorem mzSlot_eq_iff {g : DepGraph} {st : SpanningForestState} (hI : Inv g st) {x y : Nat}
    (hx : inV g x) (hy : inV g y) : st.slot x = st.slot y ↔ Conn st.act x y := by
  constructor
  · intro h
    have h1 : maskHas (st.info (st.slot y)).transactions y = true := (hI.mem_chunk hy y).mpr ⟨hy, Conn.refl y⟩
    rw [← h] at h1
    exact ((hI.mem_chunk hx y).mp h1).2
  · exact hI.slotConn x y hx hy

open Classical in
theorem mzRank_transfer {g : DepGraph} {st st' : SpanningForestState} (hR : RankTopo g st)
    (hg : GraphWF g)
    (hslot : ∀ x y, inV g x → inV g y → (st'.slot x = st'.slot y ↔ st.slot x = st.slot y))
    (hrate : ∀ z, inV g z → st'.rate z = st.rate z) : RankTopo g st' := by
  obtain ⟨rank, hrank⟩ := hR
  refine ⟨fun t => if h : ∃ x, inV g x ∧ st'.slot x = t then rank (st.slot (Classical.choose h)) else 0, ?_⟩
  have key : ∀ x, inV g x → (if h : ∃ z, inV g z ∧ st'.slot z = st'.slot x then
      rank (st.slot (Classical.choose h)) else 0) = rank (st.slot x) := by
    intro x hx
    have h : ∃ z, inV g z ∧ st'.slot z = st'.slot x := ⟨x, hx, rfl⟩
    rw [dite_eq_left h]
    have hc := Classical.choose_spec h
    rw [(hslot _ _ hc.1 hx).1 hc.2]
  intro x y hxy hne
  have hyV : inV g y := hxy.1
  have hxV : inV g x := redpar_parent_inV hg hxy
  have hne' : st.slot x ≠ st.slot y := fun h => hne ((hslot x y hxV hyV).2 h)
  dsimp only
  rw [key x hxV, key y hyV, hrate x hxV, hrate y hyV]
  exact hrank x y hxy hne'

open Classical in
theorem mzSplitState {g : DepGraph} {st st1 : SpanningForestState} (hg : GraphWF g) (hI : Inv g st)
    (hR : RankTopo g st) (hO : TopsLe st) {p c : Nat} (hpc : st.act p c)
    (hge : feeRateLt (st.info (st.depSlot p c)).feerate (st.rate p) = false)
    (hI1 : Inv g st1) (hact1 : st1.act = edgeMinus st.act p c)
    (hslot1 : ∀ x, inV g x → st1.slot x =
      if Conn (edgeMinus st.act p c) p x then st.depSlot p c else st.slot x)
    (hK1 : ∀ s, st1.isChunk s ↔ st.isChunk s ∨ s = st.depSlot p c)
    (hnov : ∀ x y, redpar g x y → Conn (edgeMinus st.act p c) c x → Conn (edgeMinus st.act p c) p y → False) :
    RankTopo g st1 ∧ TopsLe st1 ∧ LegGe st st1 := by
  obtain ⟨hLT, hLB, hadd, hSd, hSe, hSf⟩ := mzSplit hg hI hO hpc hge hI1 hact1
  have hF := hI.forest
  have hpV : inV g p := (hI.act_inV hg hpc).1
  have hcV : inV g c := (hI.act_inV hg hpc).2
  have hdisj := fun y h1 h2 => forest_split_disjoint hF hpc y h1 h2
  have hsplit : ∀ y, Conn st.act p y ↔ Conn (edgeMinus st.act p c) p y ∨ Conn (edgeMinus st.act p c) c y := by
    intro y
    rw [forest_split hF hpc p y]
    constructor
    · rintro (h | ⟨_, h⟩ | ⟨_, h⟩)
      · exact Or.inl h
      · exact Or.inr h
      · exact Or.inl h
    · rintro (h | h)
      · exact Or.inl h
      · exact Or.inr (Or.inl ⟨Conn.refl p, h⟩)
  have hfpos : 0 < (st.rate p).size := mzRate_pos hg hI hpV
  have hc1 : ∀ x y, Conn st1.act x y ↔ Conn (edgeMinus st.act p c) x y := by
    intro x y; rw [hact1]
  have hLz : ∀ z, inV g z → Conn st.act p z → mzLf (st.rate p) (st1.rate z) = 0 := by
    intro z hz hpz
    rcases (hsplit z).1 hpz with h | h
    · rw [mzRate_eq_of_conn hI1 hpV hz ((hc1 _ _).2 h)]; exact hLT
    · rw [mzRate_eq_of_conn hI1 hcV hz ((hc1 _ _).2 h)]; exact hLB
  have hsT : ¬st.isChunk (st.depSlot p c) := (hI.dep p c hpc).2.1
  have hsp : st.isChunk (st.slot p) := (hI.chunk p hpV).2.1
  have hTne : st.depSlot p c ≠ st.slot p := fun h => hsT (h ▸ hsp)
  have hnpc : ¬Conn (edgeMinus st.act p c) p c := hF p c hpc
  have hsl1p : st1.slot p = st.depSlot p c := by rw [hslot1 p hpV, ite_eq_left (Conn.refl p)]
  have hsl1c : st1.slot c = st.slot p := by
    rw [hslot1 c hcV, ite_eq_right hnpc]
    exact (hI.slotConn p c hpV hcV (Conn.edge hpc)).symm
  have hout : ∀ x, inV g x → ¬Conn st.act p x → st1.slot x = st.slot x ∧ st.slot x ≠ st.slot p ∧
      st.slot x ≠ st.depSlot p c := by
    intro x hx hpx
    refine ⟨?_, ?_, ?_⟩
    · rw [hslot1 x hx, ite_eq_right (fun h => hpx (Conn.mono (fun _ _ h => h.1) h))]
    · intro h; exact hpx ((mzSlot_eq_iff hI hpV hx).1 h.symm)
    · intro h; exact hsT (h ▸ (hI.chunk x hx).2.1)
  have hrr : ∀ z, inV g z → feeRateLe (st1.rate z) (st.rate z) = true ∧ feeRateLe (st.rate z) (st1.rate z) = true := by
    intro z hz
    by_cases hpz : Conn st.act p z
    · rw [mzRate_eq_of_conn hI hpV hz hpz]
      have h0 := hLz z hz hpz
      refine ⟨(mzLe_iff _ _).2 (by omega), ?_⟩
      exact mzLe_of_lf' hfpos (by omega) (mzLf_self _) (by omega)
    · rw [hSd z hz hpz]; exact ⟨feeRateLe_refl _, feeRateLe_refl _⟩
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨rank, hrank⟩ := hR
    refine ⟨fun t => if t = st.depSlot p c then 2 * rank (st.slot p) else
      2 * rank t + (if t = st.slot p then 1 else 0), ?_⟩
    intro x y hxy hne
    have hyV : inV g y := hxy.1
    have hxV : inV g x := redpar_parent_inV hg hxy
    constructor
    · by_cases hpx : Conn st.act p x <;> by_cases hpy : Conn st.act p y
      · rcases (hsplit x).1 hpx with hx1 | hx1 <;> rcases (hsplit y).1 hpy with hy1 | hy1
        · exact absurd (by rw [hslot1 x hxV, hslot1 y hyV, ite_eq_left hx1, ite_eq_left hy1]) hne
        · rw [hslot1 x hxV, hslot1 y hyV, ite_eq_left hx1, ite_eq_right (fun h => hdisj y h hy1),
            ← (hI.slotConn p y hpV hyV hpy)]
          simp only [↓reduceIte, ite_eq_right (Ne.symm hTne)]; omega
        · exact absurd hy1 (fun h => hnov x y hxy hx1 h)
        · exact absurd (by rw [hslot1 x hxV, hslot1 y hyV, ite_eq_right (fun h => hdisj x h hx1),
            ite_eq_right (fun h => hdisj y h hy1), ← hI.slotConn p y hpV hyV hpy, ← hI.slotConn p x hpV hxV hpx]) hne
      · obtain ⟨e1, e2, e3⟩ := hout y hyV hpy
        have hold := (hrank x y hxy (by rw [← hI.slotConn p x hpV hxV hpx]; exact e2.symm)).1
        rw [← hI.slotConn p x hpV hxV hpx] at hold
        dsimp only
        rw [e1, ite_eq_right e3, ite_eq_right e2, hslot1 x hxV]
        split
        · simp only [↓reduceIte]; omega
        · rw [← hI.slotConn p x hpV hxV hpx]; simp only [↓reduceIte, ite_eq_right (Ne.symm hTne)]; omega
      · obtain ⟨e1, e2, e3⟩ := hout x hxV hpx
        have hold := (hrank x y hxy (by rw [← hI.slotConn p y hpV hyV hpy]; exact e2)).1
        rw [← hI.slotConn p y hpV hyV hpy] at hold
        dsimp only
        rw [e1, ite_eq_right e3, ite_eq_right e2, hslot1 y hyV]
        split
        · simp only [↓reduceIte]; omega
        · rw [← hI.slotConn p y hpV hyV hpy]; simp only [↓reduceIte, ite_eq_right (Ne.symm hTne)]; omega
      · obtain ⟨e1, e2, e3⟩ := hout x hxV hpx
        obtain ⟨f1, f2, f3⟩ := hout y hyV hpy
        dsimp only
        rw [e1, f1] at hne ⊢
        have hold := (hrank x y hxy hne).1
        rw [ite_eq_right e3, ite_eq_right e2, ite_eq_right f3, ite_eq_right f2]; omega
    · have hmid : feeRateLe (st.rate y) (st.rate x) = true := by
        by_cases hs : st.slot x = st.slot y
        · unfold SpanningForestState.rate; rw [hs]; exact feeRateLe_refl _
        · exact (hrank x y hxy hs).2
      have p1 := mzRate_pos hg hI1 hxV
      have p2 := mzRate_pos hg hI1 hyV
      have p3 := mzRate_pos hg hI hxV
      have p4 := mzRate_pos hg hI hyV
      exact feeRateLe_trans _ _ _ p2 p3 p1
        (feeRateLe_trans _ _ _ p2 p4 p3 (hrr y hyV).1 hmid) (hrr x hxV).2
  · intro a b h1
    have haV : inV g a := (hI1.act_inV hg h1).1
    by_cases hpa : Conn st.act p a
    · exact mzLe_of_lf hfpos (by have := mzRate_pos hg hI1 haV; omega) (hSe a b h1 hpa) (hLz a haV hpa)
    · show feeRateLe (st1.info (st1.depSlot a b)).feerate (st1.rate a) = true
      rw [hSf a b h1 hpa, hSd a haV hpa]
      exact hO a b (by rw [hact1] at h1; exact h1.1)
  · intro P Q hQ
    have key := mzFrs (st := st) (st' := st1) hsp [st.depSlot p c, st.slot p]
      (by simp [hTne]) (by
        intro k hk hkc
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
        rcases hk with rfl | rfl
        · exact absurd hkc hsT
        · rfl)
      (by
        intro k
        rw [hK1 k]
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        constructor
        · rintro (h | h)
          · by_cases hk : k = st.slot p
            · exact Or.inr (Or.inr hk)
            · exact Or.inl ⟨h, hk⟩
          · exact Or.inr (Or.inl h)
        · rintro (⟨h, _⟩ | h | h)
          · exact Or.inl h
          · exact Or.inr h
          · exact Or.inl (h ▸ hsp))
      (by
        intro k hk hks
        obtain ⟨_, x, hx, rfl⟩ := hI.chunkSlot k hk
        have hpx : ¬Conn st.act p x := fun h => hks (hI.slotConn p x hpV hx h).symm
        have := hSd x hx hpx
        unfold SpanningForestState.rate at this
        rw [(hout x hx hpx).1] at this
        exact this) P Q
    simp only [List.map_cons, List.map_nil, legendreExcess] at key
    have e1 : (st1.info (st.depSlot p c)).feerate = st1.rate p := by
      unfold SpanningForestState.rate; rw [hsl1p]
    have e2 : (st1.info (st.slot p)).feerate = st1.rate c := by
      unfold SpanningForestState.rate; rw [hsl1c]
    have e3 : (st.info (st.slot p)).feerate = st.rate p := rfl
    rw [e1, e2, e3, hadd] at key
    have := mzTerm_sub (st1.rate p) (st1.rate c) P Q
    omega


open Classical in
theorem mzMergeState {g : DepGraph} {st st1 st2 : SpanningForestState} (hg : GraphWF g) (hI : Inv g st)
    (hR : RankTopo g st) (hO : TopsLe st) {p c : Nat} (hpc : st.act p c)
    (hge : feeRateLt (st.info (st.depSlot p c)).feerate (st.rate p) = false)
    (hI1 : Inv g st1) (hact1 : st1.act = edgeMinus st.act p c)
    (hslot1 : ∀ x, inV g x → st1.slot x =
      if Conn (edgeMinus st.act p c) p x then st.depSlot p c else st.slot x)
    (hK1 : ∀ s, st1.isChunk s ↔ st.isChunk s ∨ s = st.depSlot p c)
    (hI2 : Inv g st2) {u v : Nat} (hu : Conn (edgeMinus st.act p c) c u) (hv : Conn (edgeMinus st.act p c) p v)
    (hact2 : st2.act = edgePlus st1.act u v)
    (hslot2 : ∀ x, inV g x → st2.slot x =
      if maskHas (st1.info (st.slot p)).transactions x = true then st.depSlot p c else st1.slot x)
    (hK2 : ∀ s, st2.isChunk s ↔ st1.isChunk s ∧ s ≠ st.slot p) :
    RankTopo g st2 ∧ TopsLe st2 ∧ LegGe st st2 := by
  obtain ⟨hconn, hrate, hTops⟩ := mzMerge hg hI hO hpc hge hI1 hact1 hI2 hu hv hact2
  have hF := hI.forest
  have hpV : inV g p := (hI.act_inV hg hpc).1
  have hcV : inV g c := (hI.act_inV hg hpc).2
  have hsT : ¬st.isChunk (st.depSlot p c) := (hI.dep p c hpc).2.1
  have hsp : st.isChunk (st.slot p) := (hI.chunk p hpV).2.1
  have hTne : st.depSlot p c ≠ st.slot p := fun h => hsT (h ▸ hsp)
  have hnpc : ¬Conn (edgeMinus st.act p c) p c := hF p c hpc
  have hsl1c : st1.slot c = st.slot p := by
    rw [hslot1 c hcV, ite_eq_right hnpc]
    exact (hI.slotConn p c hpV hcV (Conn.edge hpc)).symm
  have hB : ∀ x, inV g x → (maskHas (st1.info (st.slot p)).transactions x = true ↔
      Conn (edgeMinus st.act p c) c x) := by
    intro x hx
    rw [← hsl1c, hI1.mem_chunk hcV x, hact1]
    exact ⟨fun h => h.2, fun h => ⟨hx, h⟩⟩
  refine ⟨?_, hTops, ?_⟩
  · refine mzRank_transfer hR hg (fun x y hx hy => ?_) hrate
    rw [mzSlot_eq_iff hI2 hx hy, mzSlot_eq_iff hI hx hy, hconn]
  · intro P Q hQ
    have hout : ∀ x, inV g x → ¬Conn st.act p x → st2.slot x = st.slot x := by
      intro x hx hpx
      rw [hslot2 x hx, ite_eq_right (fun h => hpx ?_), hslot1 x hx,
        ite_eq_right (fun h => hpx (Conn.mono (fun _ _ h => h.1) h))]
      exact Conn.trans (Conn.edge hpc) (Conn.mono (fun _ _ h => h.1) ((hB x hx).1 h))
    have hsl2p : st2.slot p = st.depSlot p c := by
      rw [hslot2 p hpV, ite_eq_right (fun h => hnpc ((hB p hpV).1 h).symm), hslot1 p hpV,
        ite_eq_left (Conn.refl p)]
    have key := mzFrs (st := st) (st' := st2) hsp [st.depSlot p c] (by simp) (by
        intro k hk hkc
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
        subst hk; exact absurd hkc hsT)
      (by
        intro k
        rw [hK2 k, hK1 k]
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        constructor
        · rintro ⟨h | h, hne⟩
          · exact Or.inl ⟨h, hne⟩
          · exact Or.inr h
        · rintro (⟨h, hne⟩ | h)
          · exact ⟨Or.inl h, hne⟩
          · exact ⟨Or.inr h, h ▸ hTne⟩)
      (by
        intro k hk hks
        obtain ⟨_, x, hx, rfl⟩ := hI.chunkSlot k hk
        have hpx : ¬Conn st.act p x := fun h => hks (hI.slotConn p x hpV hx h).symm
        have := hrate x hx
        unfold SpanningForestState.rate at this
        rw [hout x hx hpx] at this
        exact this) P Q
    simp only [List.map_cons, List.map_nil, legendreExcess] at key
    have e1 : (st2.info (st.depSlot p c)).feerate = (st.info (st.slot p)).feerate := by
      have := hrate p hpV
      unfold SpanningForestState.rate at this
      rw [hsl2p] at this
      exact this
    rw [e1] at key
    omega


def mzSame (a b : SpanningForestState) : Prop :=
  a.txParents = b.txParents ∧ a.txChildren = b.txChildren ∧ a.activeChildren = b.activeChildren ∧
  a.depTopIdx = b.depTopIdx ∧ a.txChunkIdx = b.txChunkIdx ∧ a.txIdxs = b.txIdxs ∧
  a.chunkIdxs = b.chunkIdxs ∧ a.setInfo = b.setInfo ∧ a.reachableUp = b.reachableUp ∧
  a.reachableDown = b.reachableDown ∧ a.posRange = b.posRange ∧ a.numTx = b.numTx

theorem mzSame_all {g : DepGraph} {a b : SpanningForestState} (h : mzSame a b) :
    (Inv g a → Inv g b) ∧ (RankTopo g a → RankTopo g b) ∧ (TopsLe a → TopsLe b) ∧
    b.chunkFrs = a.chunkFrs ∧ (∀ s, b.isChunk s ↔ a.isChunk s) := by
  cases a; cases b
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := h
  dsimp only at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
  subst h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
  exact ⟨fun h => { h with }, id, id, rfl, fun _ => Iff.rfl⟩

def MzQ (st : SpanningForestState) : Prop :=
  (∀ e ∈ st.nonminimalChunks, st.isChunk e.1) ∧ (st.nonminimalChunks.map Prod.fst).Nodup

def mzG (st : SpanningForestState) (s piv : Nat) (d : Bool) (a : Nat)
    (b : Option (Nat × Nat) × UInt64 × Bool × RngState) (a1 : Nat) :
    Option (Nat × Nat) × UInt64 × Bool × RngState :=
  if (!feeRateLt (st.setInfo.getD ((st.depTopIdx.getD a #[]).getD a1 0) SetInfo.empty).feerate
      (st.setInfo.getD s SetInfo.empty).feerate) = true then
    if (d != maskHas (st.setInfo.getD ((st.depTopIdx.getD a #[]).getD a1 0) SetInfo.empty).transactions
        piv) = true then
      if (nextRand64 b.2.2.2).1 ||| 1 > b.2.1 then
        (some (a, a1), (nextRand64 b.2.2.2).1 ||| 1, true, (nextRand64 b.2.2.2).2)
      else (b.1, b.2.1, true, (nextRand64 b.2.2.2).2)
    else (b.1, b.2.1, true, b.2.2.2)
  else (b.1, b.2.1, b.2.2.1, b.2.2.2)

def mzF (st : SpanningForestState) (s piv : Nat) (d : Bool)
    (b : Option (Nat × Nat) × UInt64 × Bool × RngState) (a : Nat) :
    Option (Nat × Nat) × UInt64 × Bool × RngState :=
  (maskToList (st.activeChildren.getD a 0)).foldl (mzG st s piv d a) b

theorem mzScan_eq (st : SpanningForestState) (s piv : Nat) (d : Bool) :
    (st.minimizeScan s piv d).2.2.2.2 =
      ((maskToList (st.info s).transactions).foldl (mzF st s piv d) (none, 0, false, st.rngState)).1 := by
  simp only [SpanningForestState.minimizeScan, ite_pure_yield, List.forIn_pure_yield_eq_foldl, Id.run,
    bind_pure_comp, map_pure]
  rfl


theorem mzFoldl_inv {α β : Type} (L : List α) (F : β → α → β) (P : β → Prop) (init : β) (h0 : P init)
    (hF : ∀ b a, a ∈ L → P b → P (F b a)) : P (L.foldl F init) := by
  induction L generalizing init with
  | nil => exact h0
  | cons x xs ih =>
    simp only [List.foldl_cons]
    exact ih (F init x) (hF init x (by simp) h0) (fun b a ha hb => hF b a (by simp [ha]) hb)

theorem mzScan_spec {st : SpanningForestState} {s piv : Nat} {d : Bool} {p c : Nat}
    (h : (st.minimizeScan s piv d).2.2.2.2 = some (p, c)) :
    maskHas (st.info s).transactions p = true ∧ st.act p c ∧
    feeRateLt (st.info (st.depSlot p c)).feerate (st.info s).feerate = false := by
  rw [mzScan_eq] at h
  revert h
  refine mzFoldl_inv _ _ (fun (b : Option (Nat × Nat) × UInt64 × Bool × RngState) => b.1 = some (p, c) → maskHas (st.info s).transactions p = true ∧ st.act p c ∧
    feeRateLt (st.info (st.depSlot p c)).feerate (st.info s).feerate = false) _ (by intro h; cases h) ?_
  intro b a ha hb
  have haM : maskHas (st.info s).transactions a = true := (mem_maskToList_iff _ _).mp ha
  unfold mzF
  refine mzFoldl_inv _ _ (fun (b : Option (Nat × Nat) × UInt64 × Bool × RngState) => b.1 = some (p, c) → maskHas (st.info s).transactions p = true ∧ st.act p c ∧
    feeRateLt (st.info (st.depSlot p c)).feerate (st.info s).feerate = false) _ hb ?_
  intro b1 a1 ha1 hb1
  have hact : st.act a a1 := (mem_maskToList_iff _ _).mp ha1
  unfold mzG
  by_cases c1 : (!feeRateLt (st.setInfo.getD ((st.depTopIdx.getD a #[]).getD a1 0) SetInfo.empty).feerate
      (st.setInfo.getD s SetInfo.empty).feerate) = true
  · rw [ite_eq_left c1]
    have hlt : feeRateLt (st.info (st.depSlot a a1)).feerate (st.info s).feerate = false := by
      simp only [Bool.not_eq_eq_eq_not, Bool.not_true] at c1
      exact c1
    by_cases c2 : (d != maskHas (st.setInfo.getD ((st.depTopIdx.getD a #[]).getD a1 0) SetInfo.empty).transactions
        piv) = true
    · rw [ite_eq_left c2]
      by_cases c3 : (nextRand64 b1.2.2.2).1 ||| 1 > b1.2.1
      · rw [ite_eq_left c3]
        intro he
        simp only [Option.some.injEq, Prod.mk.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        exact ⟨haM, hact, hlt⟩
      · rw [ite_eq_right c3]; exact hb1
    · rw [ite_eq_right c2]; exact hb1
  · rw [ite_eq_right c1]; exact hb1


theorem mzSwapPush_perm {α β : Type} [Inhabited α] (arr : Array α) (e : α) (j : Nat) (r : β) :
    ((if j < (arr.push e).size - 1 then
        ((((arr.push e).set! ((arr.push e).size - 1) (arr.push e)[j]!).set! j
          (arr.push e)[(arr.push e).size - 1]!), r)
      else (arr.push e, r)).1.toList).Perm (arr.toList ++ [e]) := by
  by_cases h : j < (arr.push e).size - 1
  · rw [ite_eq_left h]
    refine (shf_swap _ _ _ (by simp) (by simp at h ⊢; omega)).trans ?_
    simp
  · rw [ite_eq_right h]
    simp

theorem mzShf_fold {β : Type} (F : Array (Nat × Nat × Nat) × β → Nat → Array (Nat × Nat × Nat) × β)
    (hF : ∀ b a, ((F b a).1.toList.map Prod.fst).Perm (b.1.toList.map Prod.fst ++ [a])) (xs : List Nat)
    (init : Array (Nat × Nat × Nat) × β) :
    ((xs.foldl F init).1.toList.map Prod.fst).Perm (init.1.toList.map Prod.fst ++ xs) := by
  induction xs generalizing init with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons]
    refine (ih _).trans ?_
    have h := (hF init x).append_right xs
    simpa using h

theorem mzStart_spec (st : SpanningForestState) :
    mzSame st st.startMinimizing ∧
    (st.startMinimizing.nonminimalChunks.map Prod.fst).Perm (maskToList st.chunkIdxs) := by
  refine ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_⟩
  simp only [SpanningForestState.startMinimizing, ite_pure_yield, List.forIn_pure_yield_eq_foldl, Id.run,
    bind_pure_comp, map_pure]
  refine (mzShf_fold _ (fun b a => ?_) _ _).trans (by simp)
  exact ((mzSwapPush_perm (α := Nat × Nat × Nat) (β := RngState) _ _ _ _).map Prod.fst).trans (by simp)



theorem mzFin {g : DepGraph} {st0 st r : SpanningForestState} (hs : mzSame st r) (hI : Inv g st)
    (hR : RankTopo g st) (hO : TopsLe st) (hQ : MzQ r) (hL : LegGe st0 st) :
    Inv g r ∧ RankTopo g r ∧ TopsLe r ∧ MzQ r ∧ LegGe st0 r := by
  obtain ⟨a1, a2, a3, a4, -⟩ := mzSame_all (g := g) hs
  exact ⟨a1 hI, a2 hR, a3 hO, hQ, legGe_of_frs_eq hL a4.symm⟩

theorem mzQ_app {st : SpanningForestState} {rest extra : List (Nat × Nat × Nat)}
    (h1 : ∀ e ∈ rest, st.isChunk e.1) (h2 : (rest.map Prod.fst).Nodup)
    (h3 : ∀ e ∈ extra, st.isChunk e.1) (h4 : (extra.map Prod.fst).Nodup)
    (h5 : ∀ e ∈ extra, e.1 ∉ rest.map Prod.fst) (hq : st.nonminimalChunks = rest ++ extra) : MzQ st := by
  rw [MzQ, hq]
  refine ⟨fun e he => ?_, ?_⟩
  · rcases List.mem_append.mp he with h | h
    · exact h1 e h
    · exact h3 e h
  · rw [List.map_append, List.nodup_append]
    refine ⟨h2, h4, fun a ha b hb hab => ?_⟩
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hb
    exact h5 e he (hab ▸ ha)


theorem mzPairShape (P : Prop) [Decidable P] (X : (Nat × Nat × Nat) × (Nat × Nat × Nat) × RngState) (a b : Nat)
    (ha : X.1.1 = a) (hb : X.2.1.1 = b) :
    (if P then [X.2.1, X.1] else [X.1, X.2.1]).map Prod.fst = [b, a] ∨
    (if P then [X.2.1, X.1] else [X.1, X.2.1]).map Prod.fst = [a, b] := by
  by_cases h : P
  · rw [ite_eq_left h]; left; simp [ha, hb]
  · rw [ite_eq_right h]; right; simp [ha, hb]

theorem mzQ_pair {r : SpanningForestState} {rest L : List (Nat × Nat × Nat)}
    (h1 : ∀ e ∈ rest, r.isChunk e.1) (h2 : (rest.map Prod.fst).Nodup) {a b : Nat}
    (ha : r.isChunk a) (hb : r.isChunk b) (hab : a ≠ b) (har : a ∉ rest.map Prod.fst)
    (hbr : b ∉ rest.map Prod.fst) (hL : L.map Prod.fst = [b, a] ∨ L.map Prod.fst = [a, b])
    (hq : r.nonminimalChunks = rest ++ L) : MzQ r := by
  have hmem : ∀ e ∈ L, e.1 = a ∨ e.1 = b := by
    intro e he
    have : e.1 ∈ L.map Prod.fst := List.mem_map.mpr ⟨e, he, rfl⟩
    rcases hL with h | h <;> rw [h] at this <;> simp at this <;> omega
  refine mzQ_app h1 h2 (fun e he => ?_) ?_ (fun e he => ?_) hq
  · rcases hmem e he with h | h <;> rw [h] <;> assumption
  · rcases hL with h | h <;> rw [h] <;> simp [hab, Ne.symm hab]
  · rcases hmem e he with h | h <;> rw [h] <;> assumption

theorem mzApply_spec {g : DepGraph} {st : SpanningForestState} (hg : GraphWF g) (hI : Inv g st)
    (hR : RankTopo g st) (hO : TopsLe st) {s piv flags : Nat} {rest : List (Nat × Nat × Nat)}
    (hs : st.isChunk s) (hrest : ∀ e ∈ rest, st.isChunk e.1) (hnd : (s :: rest.map Prod.fst).Nodup)
    (hqm : st.nonminimalChunks = rest) {haveAny : Bool} {candTie : UInt64} {cand : Option (Nat × Nat)}
    (hcand : ∀ p c, cand = some (p, c) → maskHas (st.info s).transactions p = true ∧ st.act p c ∧
      feeRateLt (st.info (st.depSlot p c)).feerate (st.info s).feerate = false) :
    Inv g (st.minimizeApply s piv flags rest haveAny candTie cand).1 ∧
    RankTopo g (st.minimizeApply s piv flags rest haveAny candTie cand).1 ∧
    TopsLe (st.minimizeApply s piv flags rest haveAny candTie cand).1 ∧
    MzQ (st.minimizeApply s piv flags rest haveAny candTie cand).1 ∧
    LegGe st (st.minimizeApply s piv flags rest haveAny candTie cand).1 := by
  have hnd' : (rest.map Prod.fst).Nodup := (List.nodup_cons.mp hnd).2
  have hsr : s ∉ rest.map Prod.fst := (List.nodup_cons.mp hnd).1
  have hQ0 : MzQ st := ⟨by rw [hqm]; exact hrest, by rw [hqm]; exact hnd'⟩
  unfold SpanningForestState.minimizeApply
  cases haveAny
  · exact ⟨hI, hR, hO, hQ0, legGe_refl st⟩
  by_cases hct : (candTie == 0) = true
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hct]
    refine mzFin (st := st) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ hI hR hO ?_ (legGe_refl st)
    by_cases hsec : ((flags &&& 2) != 0) = true
    · rw [ite_eq_left hsec]
      exact mzQ_app (extra := []) hrest hnd' (by simp) (by simp) (by simp) (by simp)
    · rw [ite_eq_right hsec]
      refine mzQ_app hrest hnd' ?_ (by simp) ?_ rfl
      · intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; subst he; exact hs
      · intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; subst he; exact hsr
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hct]
  rcases cand with _ | ⟨p, c⟩
  · exact ⟨hI, hR, hO, hQ0, legGe_refl st⟩
  obtain ⟨hpM, hpc, hge⟩ := hcand p c rfl
  obtain ⟨hpV, rfl⟩ := hI.chunk_mem_slot hg hs hpM
  obtain ⟨hI1, hact1, hd1, hd2, hslot1, hK1, hrng1, -, -, hq1, hn1⟩ := deactivate_spec hg hI hpc
  rcases hD : st.deactivate p c with ⟨st1, a1, b1⟩
  rw [hD] at hI1 hact1 hd1 hd2 hslot1 hK1 hrng1 hq1 hn1
  dsimp only at hI1 hact1 hd1 hd2 hslot1 hK1 hrng1 hq1 hn1
  subst hd1 hd2
  dsimp only
  rw [hD]
  dsimp only
  have hF := hI.forest
  have hcV : inV g c := (hI.act_inV hg hpc).2
  have hnpc : ¬Conn (edgeMinus st.act p c) p c := hF p c hpc
  have hsT : ¬st.isChunk (st.depSlot p c) := (hI.dep p c hpc).2.1
  have hTne : st.depSlot p c ≠ st.slot p := fun h => hsT (h ▸ hs)
  have hsl1p : st1.slot p = st.depSlot p c := by rw [hslot1 p hpV, ite_eq_left (Conn.refl p)]
  have hsl1c : st1.slot c = st.slot p := by
    rw [hslot1 c hcV, ite_eq_right hnpc]
    exact (hI.slotConn p c hpV hcV (Conn.edge hpc)).symm
  have hBm : ∀ x, maskHas (st1.info (st.slot p)).transactions x = true ↔
      inV g x ∧ Conn (edgeMinus st.act p c) c x := by
    intro x; rw [← hsl1c, hI1.mem_chunk hcV x, hact1]
  have hTm : ∀ x, maskHas (st1.info (st.depSlot p c)).transactions x = true ↔
      inV g x ∧ Conn (edgeMinus st.act p c) p x := by
    intro x; rw [← hsl1p, hI1.mem_chunk hpV x, hact1]
  have hK1T : st1.isChunk (st.depSlot p c) := (hK1 _).2 (Or.inr rfl)
  have hK1s : st1.isChunk (st.slot p) := (hK1 _).2 (Or.inl hs)
  have hdisj := fun y h1 h2 => forest_split_disjoint hF hpc y h1 h2
  have hUp := hI1.up (st.depSlot p c) hK1T
  by_cases hov : maskOverlaps (st1.reachableUp.getD (st.depSlot p c) 0)
      (st1.setInfo.getD (st.slot p) SetInfo.empty).transactions = true
  · rw [ite_eq_left hov]
    obtain ⟨y, hy1, hy2⟩ := (maskOverlaps_iff _ _).1 hov
    obtain ⟨⟨x, hx, hyx⟩, _⟩ := (hUp y).1 hy1
    obtain ⟨u, v, hu, hv, huv, hI2, hact2, hslot2, hm2, hK2, -, -, hq2, hn2⟩ :=
      mergeChunks_spec hg hI1 hK1s hK1T (Ne.symm hTne) ⟨y, x, hy2, hx, hyx⟩
    rcases hM : st1.mergeChunks (st.slot p) (st.depSlot p c) with ⟨st2, m⟩
    rw [hM] at hI2 hact2 hslot2 hm2 hK2 hq2 hn2
    dsimp only at hI2 hact2 hslot2 hm2 hK2 hq2 hn2
    subst hm2
    dsimp only
    obtain ⟨hR2, hO2, hL2⟩ := mzMergeState hg hI hR hO hpc hge hI1 hact1 hslot1 hK1 hI2
      ((hBm u).1 hu).2 ((hTm v).1 hv).2 hact2 hslot2 hK2
    refine mzFin (st := st2) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ hI2 hR2 hO2 ?_ hL2
    refine mzQ_app (rest := rest) (extra := [(st.depSlot p c, piv, flags)]) ?_ hnd' ?_ (by simp) ?_ (by show st2.nonminimalChunks ++ _ = _; rw [hq2, hq1, hqm])
    · intro e he
      have := hrest e he
      show st2.isChunk e.1
      rw [hK2, hK1]
      refine ⟨Or.inl this, fun h => hsr ?_⟩
      exact List.mem_map.mpr ⟨e, he, h⟩
    · intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; subst he
      show st2.isChunk (st.depSlot p c)
      rw [hK2]; exact ⟨hK1T, hTne⟩
    · intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; subst he
      intro h
      obtain ⟨e, he, h'⟩ := List.mem_map.mp h
      exact hsT (by have := hrest e he; rw [h'] at this; exact this)
  · rw [ite_eq_right hov]
    have hnov : ∀ x y, redpar g x y → Conn (edgeMinus st.act p c) c x →
        Conn (edgeMinus st.act p c) p y → False := by
      intro x y hxy hx hy
      have hxV : inV g x := redpar_parent_inV hg hxy
      apply hov
      refine (maskOverlaps_iff _ _).2 ⟨x, (hUp x).2 ⟨⟨y, (hTm y).2 ⟨hxy.1, hy⟩, hxy⟩, ?_⟩, (hBm x).2 ⟨hxV, hx⟩⟩
      cases h : maskHas (st1.info (st.depSlot p c)).transactions x
      · rfl
      · exact absurd ((hTm x).1 h).2 (fun h' => hdisj x h' hx)
    obtain ⟨hR1, hO1, hL1⟩ := mzSplitState hg hI hR hO hpc hge hI1 hact1 hslot1 hK1 hnov
    refine mzFin (st := st1) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ hI1 hR1 hO1 ?_ hL1
    refine mzQ_pair (rest := rest) ?_ hnd' hK1T hK1s hTne ?_ hsr
      (mzPairShape _ _ _ _ ?_ ?_)
      (by show st1.nonminimalChunks ++ _ = _; rw [hq1, hqm])
    · intro e he
      show st1.isChunk e.1
      rw [hK1]; exact Or.inl (hrest e he)
    · intro h
      obtain ⟨e, he, h'⟩ := List.mem_map.mp h
      exact hsT (by have := hrest e he; rw [h'] at this; exact this)
    · split <;> rfl
    · split <;> rfl


theorem mzStep_spec {g : DepGraph} {st : SpanningForestState} (hg : GraphWF g) (hI : Inv g st)
    (hR : RankTopo g st) (hO : TopsLe st) (hQ : MzQ st) :
    Inv g st.minimizeStep.1 ∧ RankTopo g st.minimizeStep.1 ∧ TopsLe st.minimizeStep.1 ∧
    MzQ st.minimizeStep.1 ∧ LegGe st st.minimizeStep.1 := by
  unfold SpanningForestState.minimizeStep
  obtain ⟨hQ1, hQ2⟩ := hQ
  rcases hq : st.nonminimalChunks with _ | ⟨⟨s, piv, flags⟩, rest⟩
  · exact ⟨hI, hR, hO, ⟨hQ1, hQ2⟩, legGe_refl st⟩
  rw [hq] at hQ1 hQ2
  dsimp only
  rcases hS : st.minimizeScan s piv ((flags &&& 1) != 0) with ⟨rng, txLen, haveAny, candTie, cand⟩
  dsimp only
  have hcand : ∀ p c, cand = some (p, c) → maskHas (st.info s).transactions p = true ∧ st.act p c ∧
      feeRateLt (st.info (st.depSlot p c)).feerate (st.info s).feerate = false := by
    intro p c h
    apply mzScan_spec (piv := piv) (d := (flags &&& 1) != 0)
    rw [hS]; exact h
  have hs : st.isChunk s := hQ1 (s, piv, flags) (by simp)
  have hrest : ∀ e ∈ rest, st.isChunk e.1 := fun e he => hQ1 e (by simp [he])
  have key := mzApply_spec
    (st := { st with nonminimalChunks := rest, rngState := rng, minSteps := st.minSteps + 1, cost := st.cost + 11 * txLen + 11 })
    (piv := piv) (flags := flags)
    (haveAny := haveAny) (candTie := candTie) hg { hI with } hR hO hs hrest hQ2 rfl hcand
  exact key


theorem mzLoop_spec {g : DepGraph} (hg : GraphWF g) (maxCost : Nat) : ∀ (n : Nat) (st : SpanningForestState),
    maxCost - st.cost = n → Inv g st → RankTopo g st → TopsLe st → MzQ st →
    Inv g (st.minimizeLoop maxCost).1 ∧ RankTopo g (st.minimizeLoop maxCost).1 ∧
    TopsLe (st.minimizeLoop maxCost).1 ∧ LegGe st (st.minimizeLoop maxCost).1 := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro st hn hI hR hO hQ
    rw [SpanningForestState.minimizeLoop]
    by_cases hc : st.cost < maxCost
    · rw [dite_eq_left hc]
      obtain ⟨hI1, hR1, hO1, hQ1, hL1⟩ := mzStep_spec hg hI hR hO hQ
      by_cases h2 : st.minimizeStep.2 = true
      · rw [dite_eq_left h2]
        have hcost := minimizeStep_cost_gt st h2
        obtain ⟨a, b, c, d⟩ := ih (maxCost - st.minimizeStep.1.cost) (by omega) _ rfl hI1 hR1 hO1 hQ1
        exact ⟨a, b, c, legGe_trans hL1 d⟩
      · rw [dite_eq_right h2]
        exact ⟨hI1, hR1, hO1, hL1⟩
    · rw [dite_eq_right hc]
      exact ⟨hI, hR, hO, legGe_refl st⟩

theorem rankTopo_of_strictTopo {g : DepGraph} {st : SpanningForestState} (hg : GraphWF g) (hI : Inv g st)
    (hT : StrictTopo g st) : RankTopo g st := by
  refine ⟨fun s => (maskToList st.chunkIdxs).countP
    (fun t => feeRateLt (st.info s).feerate (st.info t).feerate), ?_⟩
  intro x y hxy hne
  have hyV : inV g y := hxy.1
  have hxV : inV g x := redpar_parent_inV hg hxy
  have hlt := hT x y hxy hne
  refine ⟨?_, ?_⟩
  · refine mzCountP_lt _ _ _ ?_ (st.slot x) ?_ ?_ ?_
    · intro t ht h1
      have hts : st.isChunk t := (mem_maskToList_iff _ _).mp ht
      exact feeRateLt_trans _ _ _ (mzRate_pos hg hI hyV) (mzRate_pos hg hI hxV) (mzChunk_pos hg hI hts) hlt h1
    · exact (mem_maskToList_iff _ _).mpr (hI.chunk x hxV).2.1
    · exact hlt
    · simp [feeRateLt]
  · simp only [feeRateLt, feeRateLe, decide_eq_true_eq] at hlt ⊢
    omega

theorem minimize_spec {g : DepGraph} {st : SpanningForestState} (hg : GraphWF g) (hI : Inv g st)
    (hR : RankTopo g st) (hO : TopsLe st) (maxCost : Nat) :
    Inv g (st.minimize maxCost).1 ∧ RankTopo g (st.minimize maxCost).1 ∧
    TopsLe (st.minimize maxCost).1 ∧ LegGe st (st.minimize maxCost).1 := by
  unfold SpanningForestState.minimize
  by_cases hc : st.cost < maxCost
  · rw [ite_eq_left hc]
    obtain ⟨hsm, hperm⟩ := mzStart_spec st
    obtain ⟨a1, a2, a3, a4, a5⟩ := mzSame_all (g := g) hsm
    have hI0 := a1 hI
    have hR0 := a2 hR
    have hO0 := a3 hO
    have hL0 : LegGe st st.startMinimizing := legGe_of_frs_eq (legGe_refl st) a4.symm
    have hQ0 : MzQ st.startMinimizing := by
      refine ⟨fun e he => ?_, hperm.nodup_iff.2 (maskToList_nodup _)⟩
      have : e.1 ∈ maskToList st.chunkIdxs := hperm.subset (List.mem_map.mpr ⟨e, he, rfl⟩)
      exact (a5 _).2 ((mem_maskToList_iff _ _).1 this)
    obtain ⟨hI1, hR1, hO1, hQ1, hL1⟩ := mzStep_spec hg hI0 hR0 hO0 hQ0
    by_cases h2 : (!st.startMinimizing.minimizeStep.2) = true
    · rw [ite_eq_left h2]
      exact ⟨hI1, hR1, hO1, legGe_trans hL0 hL1⟩
    · rw [ite_eq_right h2]
      obtain ⟨b1, b2, b3, b4⟩ := mzLoop_spec hg maxCost _ _ rfl hI1 hR1 hO1 hQ1
      exact ⟨b1, b2, b3, legGe_trans hL0 (legGe_trans hL1 b4)⟩
  · rw [ite_eq_right hc]
    exact ⟨hI, hR, hO, legGe_refl st⟩

end ClusterLinearize
