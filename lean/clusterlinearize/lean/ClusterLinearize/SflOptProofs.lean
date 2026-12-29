import ClusterLinearize.ChunkProofs
import ClusterLinearize.Sfl

open Common
open Common.ChunkLinearize hiding chunkLinearization postLinearizePass postLinearize TopoValid chunkLinearization_sum chunkLinearization_allPos chunkLinearization_monotone postLinearizePass_preserves_topo_fwd postLinearizePass_preserves_topo_bwd postLinearize_preserves_topo postLinearizePass_fwd_never_worsens postLinearizePass_bwd_never_worsens postLinearize_never_worsens

namespace ClusterLinearize

def legendreTerm (c : FeeFrac) (p q : Int) : Int :=
  max 0 (c.fee * q - p * c.size)

def legendreExcess : List FeeFrac → Int → Int → Int
  | [], _, _ => 0
  | c :: cs, p, q => legendreTerm c p q + legendreExcess cs p q

theorem legendreExcess_append (a b : List FeeFrac) (p q : Int) :
    legendreExcess (a ++ b) p q = legendreExcess a p q + legendreExcess b p q := by
  induction a with
  | nil => simp [legendreExcess]
  | cons x xs ih =>
    simp only [List.cons_append, legendreExcess, ih]
    omega

theorem legendreExcess_nonneg (cs : List FeeFrac) (p q : Int) :
    0 ≤ legendreExcess cs p q := by
  induction cs with
  | nil => simp [legendreExcess]
  | cons c rest ih =>
    simp only [legendreExcess, legendreTerm]
    have h1 : (0 : Int) ≤ max 0 (c.fee * q - p * c.size) := by omega
    omega

theorem legendreExcess_ge_sum (cs : List FeeFrac) (p q : Int) :
    (sumFeeFrac cs).fee * q - p * (sumFeeFrac cs).size ≤ legendreExcess cs p q := by
  induction cs with
  | nil => simp [sumFeeFrac, FeeFrac.empty, legendreExcess]
  | cons c rest ih =>
    simp only [sumFeeFrac, FeeFrac.add, legendreExcess, legendreTerm]
    rw [Int.add_mul, Int.mul_add]
    have h1 : c.fee * q - p * c.size ≤ max 0 (c.fee * q - p * c.size) := by omega
    omega

theorem legendreExcess_perm {a b : List FeeFrac} (hp : a.Perm b) (p q : Int) :
    legendreExcess a p q = legendreExcess b p q := by
  induction hp with
  | nil => rfl
  | cons x _ ih => simp only [legendreExcess, ih]
  | swap x y l => simp only [legendreExcess]; omega
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem evalDiagramFrom_legendre_upper (cs : List FeeFrac) (hcs : AllPos cs)
    (acc : FeeFrac) (x d : Int) (hd : 0 < d) (p q : Int) (_hq : 0 < q)
    (hxLo : acc.size * d ≤ x) (hxHi : x ≤ (acc.size + (sumFeeFrac cs).size) * d) :
    let v := evalDiagramFrom cs hcs acc x d hd
    v.num * q * d - p * x * v.den ≤
      ((acc.fee * q - p * acc.size) + legendreExcess cs p q) * d * v.den := by
  induction cs generalizing acc with
  | nil =>
    simp only [evalDiagramFrom, legendreExcess, sumFeeFrac, FeeFrac.empty, Int.add_zero, Int.mul_one] at hxHi ⊢
    have hxeq : x = acc.size * d := by omega
    rw [hxeq, Int.sub_mul, ← Int.mul_assoc p acc.size d]
    omega
  | cons c rest ih =>
    have hc : 0 < c.size := hcs c (List.mem_cons_self ..)
    have hrest : AllPos rest := fun y hy => hcs y (List.mem_cons_of_mem c hy)
    simp only [evalDiagramFrom, legendreExcess]
    by_cases hle : x ≤ (acc.size + c.size) * d
    · simp only [hle, ↓reduceIte]
      have hnonneg : 0 ≤ legendreExcess rest p q := legendreExcess_nonneg rest p q
      have hdx0 : 0 ≤ x - acc.size * d := by omega
      have hdx1 : x - acc.size * d ≤ c.size * d := by rw [Int.add_mul] at hle; omega
      have hterm1 : (x - acc.size * d) * (c.fee * q - p * c.size) ≤
          c.size * d * legendreTerm c p q := by
        unfold legendreTerm
        by_cases hsign : 0 ≤ c.fee * q - p * c.size
        · have hmax : max 0 (c.fee * q - p * c.size) = c.fee * q - p * c.size := by omega
          rw [hmax]
          have hdiff : 0 ≤ (c.size * d - (x - acc.size * d)) * (c.fee * q - p * c.size) :=
            Int.mul_nonneg (by omega) hsign
          rw [Int.sub_mul] at hdiff
          omega
        · have hmax : max 0 (c.fee * q - p * c.size) = 0 := by omega
          rw [hmax, Int.mul_zero]
          have hneg : 0 ≤ (x - acc.size * d) * (-(c.fee * q - p * c.size)) :=
            Int.mul_nonneg hdx0 (by omega)
          rw [Int.mul_neg] at hneg
          omega
      have hr : 0 ≤ legendreExcess rest p q * (c.size * d) :=
        Int.mul_nonneg hnonneg (Int.le_of_lt (Int.mul_pos hc hd))
      have hnumEq : (acc.fee * c.size - c.fee * acc.size) * d + c.fee * x =
          acc.fee * (c.size * d) + c.fee * (x - acc.size * d) := by
        rw [Int.sub_mul, Int.mul_sub, Int.mul_assoc acc.fee c.size d, Int.mul_assoc c.fee acc.size d]
        omega
      have hidentL :
          ((acc.fee * c.size - c.fee * acc.size) * d + c.fee * x) * q * d - p * x * (c.size * d) =
          d * ((acc.fee * q - p * acc.size) * (c.size * d) + (x - acc.size * d) * (c.fee * q - p * c.size)) := by
        rw [hnumEq]
        have e1 : (acc.fee * (c.size * d) + c.fee * (x - acc.size * d)) * q * d =
            d * (acc.fee * q * (c.size * d) + (x - acc.size * d) * (c.fee * q)) := by
          rw [Int.add_mul, Int.add_mul, Int.mul_add]
          congr 1
          · rw [Int.mul_assoc acc.fee (c.size * d) q, Int.mul_comm (c.size * d) q, ← Int.mul_assoc acc.fee q (c.size * d)]
            rw [Int.mul_comm _ d]
          · rw [Int.mul_assoc c.fee (x - acc.size * d) q, Int.mul_comm (x - acc.size * d) q, ← Int.mul_assoc c.fee q (x - acc.size * d)]
            rw [Int.mul_comm (c.fee * q) (x - acc.size * d), Int.mul_comm _ d]
        have e2 : p * x * (c.size * d) =
            d * (p * acc.size * (c.size * d) + (x - acc.size * d) * (p * c.size)) := by
          have hxsplit : x = acc.size * d + (x - acc.size * d) := by omega
          conv => lhs; rw [hxsplit]
          rw [Int.mul_add, Int.add_mul, Int.mul_add]
          congr 1
          · rw [← Int.mul_assoc p acc.size d, Int.mul_assoc (p * acc.size) d (c.size * d)]
            rw [Int.mul_comm d (c.size * d), ← Int.mul_assoc (p * acc.size) (c.size * d) d, Int.mul_comm _ d]
          · rw [Int.mul_assoc p (x - acc.size * d) (c.size * d)]
            rw [Int.mul_comm (x - acc.size * d) (c.size * d), ← Int.mul_assoc p (c.size * d) (x - acc.size * d)]
            rw [← Int.mul_assoc p c.size d, Int.mul_assoc (p * c.size) d (x - acc.size * d)]
            rw [Int.mul_comm d (x - acc.size * d), ← Int.mul_assoc (p * c.size) (x - acc.size * d) d]
            rw [Int.mul_comm (p * c.size) (x - acc.size * d), Int.mul_comm _ d]
        rw [e1, e2, ← Int.mul_sub]
        congr 1
        rw [Int.sub_mul (acc.fee * q) (p * acc.size) (c.size * d)]
        rw [Int.mul_sub (x - acc.size * d) (c.fee * q) (p * c.size)]
        omega
      have hidentR :
          (acc.fee * q - p * acc.size + (legendreTerm c p q + legendreExcess rest p q)) * d * (c.size * d) =
          d * ((acc.fee * q - p * acc.size) * (c.size * d) + c.size * d * legendreTerm c p q + legendreExcess rest p q * (c.size * d)) := by
        rw [Int.mul_assoc _ d (c.size * d), Int.mul_comm d (c.size * d), ← Int.mul_assoc _ (c.size * d) d, Int.mul_comm _ d]
        congr 1
        rw [Int.add_mul, Int.add_mul, Int.mul_comm (legendreTerm c p q) (c.size * d)]
        omega
      rw [hidentL, hidentR]
      apply Int.mul_le_mul_of_nonneg_left _ (Int.le_of_lt hd)
      omega
    · simp only [hle, ↓reduceIte]
      have hxLo' : (FeeFrac.add acc c).size * d ≤ x := by
        simp only [FeeFrac.add]; omega
      have hxHi' : x ≤ ((FeeFrac.add acc c).size + (sumFeeFrac rest).size) * d := by
        simp only [sumFeeFrac, FeeFrac.add] at hxHi ⊢
        have : acc.size + c.size + (sumFeeFrac rest).size = acc.size + (c.size + (sumFeeFrac rest).size) := by omega
        rw [this]; exact hxHi
      have hrec := ih (fun y hy => hcs y (by simp [hy])) (FeeFrac.add acc c) hxLo' hxHi'
      dsimp only at hrec ⊢
      have hlt : c.fee * q - p * c.size ≤ legendreTerm c p q := by
        unfold legendreTerm; omega
      let vr := evalDiagramFrom rest (fun y hy => hcs y (by simp [hy])) (FeeFrac.add acc c) x d hd
      have hdenPos : 0 < d * vr.den := Int.mul_pos hd vr.hden
      have hdiff : ((acc.fee + c.fee) * q - p * (acc.size + c.size) + legendreExcess rest p q) ≤
          (acc.fee * q - p * acc.size + (legendreTerm c p q + legendreExcess rest p q)) := by
        rw [Int.add_mul, Int.mul_add]
        omega
      have hmul := Int.mul_le_mul_of_nonneg_right hdiff (Int.le_of_lt hdenPos)
      change vr.num * q * d - p * x * vr.den ≤ _
      change vr.num * q * d - p * x * vr.den ≤ ((acc.fee + c.fee) * q - p * (acc.size + c.size) + legendreExcess rest p q) * d * vr.den at hrec
      rw [Int.mul_assoc _ d vr.den] at hrec ⊢
      exact Int.le_trans hrec hmul

theorem evalDiagram_legendre_upper (cs : List FeeFrac) (hcs : AllPos cs)
    (x d : Int) (hd : 0 < d) (hx : 0 ≤ x) (hxHi : x ≤ (sumFeeFrac cs).size * d) (p q : Int) (hq : 0 < q) :
    let v := evalDiagram cs hcs x d hd
    v.num * q * d - p * x * v.den ≤ legendreExcess cs p q * d * v.den := by
  have h := evalDiagramFrom_legendre_upper cs hcs FeeFrac.empty x d hd p q hq
    (by simp [FeeFrac.empty]; exact hx) (by simp [FeeFrac.empty]; exact hxHi)
  simpa [evalDiagram, FeeFrac.empty] using h

theorem legendreExcess_eq_sum_of_nonneg (xs : List FeeFrac) (p q : Int)
    (h : ∀ y ∈ xs, 0 ≤ y.fee * q - p * y.size) :
    legendreExcess xs p q = (sumFeeFrac xs).fee * q - p * (sumFeeFrac xs).size := by
  induction xs with
  | nil => simp [legendreExcess, sumFeeFrac, FeeFrac.empty]
  | cons y ys ih =>
    have hy0 := h y (List.mem_cons_self ..)
    have hys := ih (fun z hz => h z (List.mem_cons_of_mem y hz))
    simp only [legendreExcess, legendreTerm, sumFeeFrac, FeeFrac.add, hys]
    have hmax : max 0 (y.fee * q - p * y.size) = y.fee * q - p * y.size := by omega
    rw [hmax, Int.add_mul, Int.mul_add]
    omega

theorem legendreExcess_eq_zero_of_nonpos (xs : List FeeFrac) (p q : Int)
    (h : ∀ y ∈ xs, y.fee * q - p * y.size ≤ 0) :
    legendreExcess xs p q = 0 := by
  induction xs with
  | nil => simp [legendreExcess]
  | cons y ys ih =>
    have hy0 := h y (List.mem_cons_self ..)
    have hys := ih (fun z hz => h z (List.mem_cons_of_mem y hz))
    simp only [legendreExcess, legendreTerm, hys]
    have hmax : max 0 (y.fee * q - p * y.size) = 0 := by omega
    omega

theorem legendreExcess_monotone_split (L : List FeeFrac) (c : FeeFrac) (R : List FeeFrac)
    (hL : AllPos L) (hc : 0 < c.size) (hR : AllPos R)
    (hm : MonotoneChunks (L ++ c :: R)) :
    legendreExcess (L ++ c :: R) c.fee c.size =
      (sumFeeFrac L).fee * c.size - c.fee * (sumFeeFrac L).size := by
  rw [legendreExcess_append]
  have hLge : ∀ a ∈ L, 0 ≤ a.fee * c.size - c.fee * a.size := by
    induction L with
    | nil => intro a ha; simp at ha
    | cons x xs ih =>
      intro a ha
      have hx : 0 < x.size := hL x (List.mem_cons_self ..)
      have hxs : AllPos xs := fun y hy => hL y (List.mem_cons_of_mem x hy)
      have hmTail : MonotoneChunks (xs ++ c :: R) := by
        cases hxsC : xs ++ c :: R with
        | nil => simp [MonotoneChunks]
        | cons y ys =>
          simp only [List.cons_append, hxsC, MonotoneChunks] at hm
          exact hm.2
      simp only [List.mem_cons] at ha
      rcases ha with rfl | hmem
      · have hxc : feeRateLe c a = true := by
          have := monotone_head_ge_all a (xs ++ c :: R) hx (allPos_append hxs (fun y hy => by
            simp only [List.mem_cons] at hy; rcases hy with rfl | hr; exact hc; exact hR y hr))
            (by simpa [List.cons_append] using hm) c (by simp)
          exact this
        unfold feeRateLe at hxc
        have hle := of_decide_eq_true hxc
        omega
      · exact ih hxs hmTail a hmem
  have hRle : ∀ b ∈ R, b.fee * c.size - c.fee * b.size ≤ 0 := by
    have hmCR : MonotoneChunks (c :: R) := by
      clear hLge
      induction L with
      | nil => simpa using hm
      | cons x xs ih =>
        apply ih (fun y hy => hL y (List.mem_cons_of_mem x hy))
        cases hxsC : xs ++ c :: R with
        | nil => simp at hxsC
        | cons y ys =>
          simp only [List.cons_append, hxsC, MonotoneChunks] at hm
          exact hm.2
    intro b hb
    have hbc := monotone_head_ge_all c R hc hR hmCR b hb
    unfold feeRateLe at hbc
    have hle := of_decide_eq_true hbc
    omega
  have hLsum : legendreExcess L c.fee c.size = (sumFeeFrac L).fee * c.size - c.fee * (sumFeeFrac L).size := by
    induction L with
    | nil => simp [legendreExcess, sumFeeFrac, FeeFrac.empty]
    | cons x xs ih =>
      have hx0 := hLge x (List.mem_cons_self ..)
      have hxsPos : AllPos xs := fun y hy => hL y (List.mem_cons_of_mem x hy)
      have hmTail : MonotoneChunks (xs ++ c :: R) := by
        cases hxsC : xs ++ c :: R with
        | nil => simp at hxsC
        | cons y ys =>
          simp only [List.cons_append, hxsC, MonotoneChunks] at hm
          exact hm.2
      have hrec := ih hxsPos hmTail (fun a ha => hLge a (List.mem_cons_of_mem x ha))
      simp only [legendreExcess, legendreTerm, sumFeeFrac, FeeFrac.add, hrec]
      have hmax : max 0 (x.fee * c.size - c.fee * x.size) = x.fee * c.size - c.fee * x.size := by omega
      rw [hmax, Int.add_mul, Int.mul_add]
      omega
  have hRzero : legendreExcess R c.fee c.size = 0 := by
    clear hLsum hLge hm hL
    induction R with
    | nil => simp [legendreExcess]
    | cons b bs ih =>
      have hb0 := hRle b (List.mem_cons_self ..)
      have hbsPos : AllPos bs := fun y hy => hR y (List.mem_cons_of_mem b hy)
      have hrec := ih hbsPos (fun y hy => hRle y (List.mem_cons_of_mem b hy))
      simp only [legendreExcess, legendreTerm, hrec]
      have hmax : max 0 (b.fee * c.size - c.fee * b.size) = 0 := by omega
      omega
  have hCzero : legendreTerm c c.fee c.size = 0 := by
    unfold legendreTerm
    have : c.fee * c.size - c.fee * c.size = 0 := by omega
    rw [this]; decide
  rw [hLsum]
  simp only [legendreExcess, hCzero, hRzero]
  omega

theorem evalDiagram_monotone_legendre_exact (cs : List FeeFrac) (hcs : AllPos cs)
    (hm : MonotoneChunks cs) (x d : Int) (hd : 0 < d)
    (hx0 : 0 ≤ x) (hxS : x ≤ (sumFeeFrac cs).size * d) :
    ∃ p q : Int, 0 < q ∧
      let v := evalDiagram cs hcs x d hd
      v.num * q * d - p * x * v.den = legendreExcess cs p q * d * v.den := by
  suffices h : ∀ (L R : List FeeFrac) (hL : AllPos L) (hR : AllPos R),
      MonotoneChunks (L ++ R) →
      (sumFeeFrac L).size * d ≤ x → x ≤ (sumFeeFrac (L ++ R)).size * d →
      ∃ p q : Int, 0 < q ∧
        let v := evalDiagram (L ++ R) (allPos_append hL hR) x d hd
        v.num * q * d - p * x * v.den = legendreExcess (L ++ R) p q * d * v.den by
    have h0 := h [] cs (fun _ hx => by simp at hx) hcs hm (by simp [sumFeeFrac, FeeFrac.empty]; exact hx0) hxS
    simpa using h0
  intro L R
  induction R generalizing L with
  | nil =>
    intro hL hR hmLR hgeL hleLR
    simp only [List.append_nil] at hmLR hleLR ⊢
    have hxeq : x = (sumFeeFrac L).size * d := by omega
    subst hxeq
    cases L with
    | nil =>
      refine ⟨0, 1, by omega, ?_⟩
      simp [evalDiagram, evalDiagramFrom, legendreExcess, sumFeeFrac, FeeFrac.empty]
    | cons a as =>
      have hrec : ∃ L' c, a :: as = L' ++ [c] := by
        cases hrev : (a :: as).reverse with
        | nil => simp at hrev
        | cons c revL =>
          refine ⟨revL.reverse, c, ?_⟩
          have := congrArg List.reverse hrev
          simpa using this
      rcases hrec with ⟨L', c, heq⟩
      have hL' : AllPos L' := fun y hy => hL y (by rw [heq]; exact List.mem_append_left _ hy)
      have hc : 0 < c.size := hL c (by rw [heq]; simp)
      have hR0 : AllPos [] := fun _ hx => by simp at hx
      have hleg := legendreExcess_monotone_split L' c [] hL' hc hR0 (by rw [← heq]; exact hmLR)
      rw [← heq] at hleg
      refine ⟨c.fee, c.size, hc, ?_⟩
      have heval := evalDiagramFrom_after_end (a :: as) hL FeeFrac.empty ((sumFeeFrac (a :: as)).size * d) d hd
        (by simp [FeeFrac.empty])
      unfold evalDiagram
      have hnum : (evalDiagramFrom (a :: as) hL FeeFrac.empty ((sumFeeFrac (a :: as)).size * d) d hd).num =
          (sumFeeFrac (a :: as)).fee * (evalDiagramFrom (a :: as) hL FeeFrac.empty ((sumFeeFrac (a :: as)).size * d) d hd).den := by
        unfold QVal.eqv at heval
        simpa [FeeFrac.empty] using heval
      rw [hnum, hleg]
      have hsumSplit : sumFeeFrac (a :: as) = FeeFrac.add (sumFeeFrac L') c := by
        rw [heq, sumFeeFrac_append]; simp [sumFeeFrac, FeeFrac.empty, FeeFrac.add]
      rw [hsumSplit]
      simp only [FeeFrac.add]
      let den := (evalDiagramFrom (a :: as) hL FeeFrac.empty (((sumFeeFrac L').size + c.size) * d) d hd).den
      change ((sumFeeFrac L').fee + c.fee) * den * c.size * d - c.fee * (((sumFeeFrac L').size + c.size) * d) * den =
          ((sumFeeFrac L').fee * c.size - c.fee * (sumFeeFrac L').size) * d * den
      rw [Int.add_mul, Int.add_mul, Int.add_mul, Int.add_mul]
      rw [Int.mul_add, Int.add_mul]
      have t1 : (sumFeeFrac L').fee * den * c.size * d = (sumFeeFrac L').fee * c.size * d * den := by
        rw [Int.mul_assoc (sumFeeFrac L').fee den c.size, Int.mul_comm den c.size, ← Int.mul_assoc (sumFeeFrac L').fee c.size den]
        rw [Int.mul_assoc ((sumFeeFrac L').fee * c.size) den d, Int.mul_comm den d, ← Int.mul_assoc]
      have t2 : c.fee * den * c.size * d = c.fee * (c.size * d) * den := by
        rw [Int.mul_assoc c.fee den c.size, Int.mul_comm den c.size, ← Int.mul_assoc c.fee c.size den]
        rw [Int.mul_assoc (c.fee * c.size) den d, Int.mul_comm den d, ← Int.mul_assoc, Int.mul_assoc c.fee c.size d]
      have t3 : c.fee * ((sumFeeFrac L').size * d) * den = c.fee * (sumFeeFrac L').size * d * den := by
        rw [← Int.mul_assoc c.fee (sumFeeFrac L').size d]
      rw [Int.sub_mul, Int.sub_mul, t1, t2, t3]
      omega
  | cons c rest ih =>
    intro hL hR hmLR hgeL hleLR
    have hc : 0 < c.size := hR c (List.mem_cons_self ..)
    have hrest : AllPos rest := fun y hy => hR y (List.mem_cons_of_mem c hy)
    by_cases hle : x ≤ ((sumFeeFrac L).size + c.size) * d
    · refine ⟨c.fee, c.size, hc, ?_⟩
      have hleg := legendreExcess_monotone_split L c rest hL hc hrest hmLR
      have hsplitEval : QVal.eqv
          (evalDiagram (L ++ c :: rest) (allPos_append hL hR) x d hd)
          (evalDiagramFrom (c :: rest) hR (sumFeeFrac L) x d hd) := by
        unfold evalDiagram
        have h1 := evalDiagramFrom_append_ge L (c :: rest) hL hR FeeFrac.empty x d hd
          (by simp [FeeFrac.empty]; exact hgeL)
        have hadd : FeeFrac.add FeeFrac.empty (sumFeeFrac L) = sumFeeFrac L := by
          cases sumFeeFrac L; simp [FeeFrac.empty, FeeFrac.add]
        rw [hadd] at h1
        exact h1
      have hseg : evalDiagramFrom (c :: rest) hR (sumFeeFrac L) x d hd =
          ⟨((sumFeeFrac L).fee * c.size - c.fee * (sumFeeFrac L).size) * d + c.fee * x,
           c.size * d, Int.mul_pos hc hd⟩ := by
        simp only [evalDiagramFrom, hle, ↓reduceIte]
      rw [hseg] at hsplitEval
      unfold QVal.eqv at hsplitEval
      dsimp only at hsplitEval
      let v := evalDiagram (L ++ c :: rest) (allPos_append hL hR) x d hd
      change v.num * c.size * d - c.fee * x * v.den = legendreExcess (L ++ c :: rest) c.fee c.size * d * v.den
      change v.num * (c.size * d) = (((sumFeeFrac L).fee * c.size - c.fee * (sumFeeFrac L).size) * d + c.fee * x) * v.den at hsplitEval
      rw [hleg]
      rw [Int.mul_assoc v.num c.size d, hsplitEval, Int.add_mul]
      omega
    · have hge' : (sumFeeFrac (L ++ [c])).size * d ≤ x := by
        rw [sumFeeFrac_append]; simp only [sumFeeFrac, FeeFrac.empty, FeeFrac.add, Int.add_zero]; omega
      have hL' : AllPos (L ++ [c]) := allPos_append hL (fun y hy => by simp at hy; subst hy; exact hc)
      have heqList : (L ++ [c]) ++ rest = L ++ c :: rest := by simp [List.append_assoc]
      have hrec := ih (L ++ [c]) hL' hrest (by rw [heqList]; exact hmLR) hge' (by rw [heqList]; exact hleLR)
      rcases hrec with ⟨p, q, hq, heqVal⟩
      refine ⟨p, q, hq, ?_⟩
      have hcongr := evalDiagram_congr heqList (allPos_append hL' hrest) (allPos_append hL hR) x d hd
      let v1 := evalDiagram ((L ++ [c]) ++ rest) (allPos_append hL' hrest) x d hd
      let v2 := evalDiagram (L ++ c :: rest) (allPos_append hL hR) x d hd
      change v2.num * q * d - p * x * v2.den = legendreExcess (L ++ c :: rest) p q * d * v2.den
      change v1.num * q * d - p * x * v1.den = legendreExcess ((L ++ [c]) ++ rest) p q * d * v1.den at heqVal
      rw [heqList] at heqVal
      change v1.num * v2.den = v2.num * v1.den at hcongr
      have hposD1 : 0 < v1.den := v1.hden
      have hmul : (v2.num * q * d - p * x * v2.den) * v1.den =
          (legendreExcess (L ++ c :: rest) p q * d * v2.den) * v1.den := by
        rw [Int.sub_mul]
        have e1 : v2.num * q * d * v1.den = (v2.num * v1.den) * (q * d) := by
          rw [Int.mul_assoc v2.num q d, Int.mul_assoc v2.num (q * d) v1.den, Int.mul_comm (q * d) v1.den, ← Int.mul_assoc]
        have e2 : v1.num * v2.den * (q * d) = (v1.num * q * d) * v2.den := by
          rw [Int.mul_assoc v1.num v2.den (q * d), Int.mul_comm v2.den (q * d), ← Int.mul_assoc v1.num (q * d) v2.den]
          rw [← Int.mul_assoc v1.num q d]
        rw [e1, ← hcongr, e2]
        have e3 : p * x * v2.den * v1.den = p * x * v1.den * v2.den := by
          rw [Int.mul_assoc (p * x) v2.den v1.den, Int.mul_comm v2.den v1.den, ← Int.mul_assoc]
        rw [e3, ← Int.sub_mul, heqVal]
        rw [Int.mul_assoc _ v1.den v2.den, Int.mul_comm v1.den v2.den, ← Int.mul_assoc]
      have hsub0 : (v2.num * q * d - p * x * v2.den - legendreExcess (L ++ c :: rest) p q * d * v2.den) * v1.den = 0 := by
        rw [Int.sub_mul]; omega
      rcases Int.mul_eq_zero.mp hsub0 with h0 | hd0
      · omega
      · omega

theorem diagram_le_of_legendre_le (c1 c2 : List FeeFrac)
    (h1 : AllPos c1) (h2 : AllPos c2) (hm2 : MonotoneChunks c2)
    (hsum : sumFeeFrac c1 = sumFeeFrac c2)
    (hleg : ∀ p q : Int, 0 < q → legendreExcess c1 p q ≤ legendreExcess c2 p q) :
    ∀ x d (hd : 0 < d), 0 ≤ x →
      QVal.le (evalDiagram c1 h1 x d hd) (evalDiagram c2 h2 x d hd) := by
  intro x d hd hx
  by_cases hxS : x ≤ (sumFeeFrac c2).size * d
  · obtain ⟨p, q, hq, hexact⟩ := evalDiagram_monotone_legendre_exact c2 h2 hm2 x d hd hx hxS
    have hup := evalDiagram_legendre_upper c1 h1 x d hd hx (by rw [hsum]; exact hxS) p q hq
    have hle := hleg p q hq
    let v1 := evalDiagram c1 h1 x d hd
    let v2 := evalDiagram c2 h2 x d hd
    change v1.num * v2.den ≤ v2.num * v1.den
    change v1.num * q * d - p * x * v1.den ≤ legendreExcess c1 p q * d * v1.den at hup
    change v2.num * q * d - p * x * v2.den = legendreExcess c2 p q * d * v2.den at hexact
    have hmul1 : (v1.num * q * d - p * x * v1.den) * v2.den ≤
        (legendreExcess c1 p q * d * v1.den) * v2.den :=
      Int.mul_le_mul_of_nonneg_right hup (Int.le_of_lt v2.hden)
    have hmul2 : (legendreExcess c1 p q * d * v1.den) * v2.den ≤
        (legendreExcess c2 p q * d * v2.den) * v1.den := by
      have hm := Int.mul_le_mul_of_nonneg_right hle (Int.le_of_lt (Int.mul_pos hd (Int.mul_pos v1.hden v2.hden)))
      have e1 : legendreExcess c1 p q * (d * (v1.den * v2.den)) = legendreExcess c1 p q * d * v1.den * v2.den := by
        rw [← Int.mul_assoc, ← Int.mul_assoc]
      have e2 : legendreExcess c2 p q * (d * (v1.den * v2.den)) = legendreExcess c2 p q * d * v2.den * v1.den := by
        rw [Int.mul_comm v1.den v2.den, ← Int.mul_assoc, ← Int.mul_assoc]
      rw [e1, e2] at hm
      exact hm
    have hcomb : (v1.num * q * d - p * x * v1.den) * v2.den ≤ (v2.num * q * d - p * x * v2.den) * v1.den := by
      rw [← hexact] at hmul2
      exact Int.le_trans hmul1 hmul2
    rw [Int.sub_mul, Int.sub_mul] at hcomb
    have hcancelP : p * x * v1.den * v2.den = p * x * v2.den * v1.den := by
      rw [Int.mul_assoc (p * x) v1.den v2.den, Int.mul_comm v1.den v2.den, ← Int.mul_assoc]
    have hqd : v1.num * v2.den * (q * d) ≤ v2.num * v1.den * (q * d) := by
      have e1 : v1.num * q * d * v2.den = v1.num * v2.den * (q * d) := by
        rw [Int.mul_assoc v1.num q d, Int.mul_assoc v1.num (q * d) v2.den, Int.mul_comm (q * d) v2.den, ← Int.mul_assoc]
      have e2 : v2.num * q * d * v1.den = v2.num * v1.den * (q * d) := by
        rw [Int.mul_assoc v2.num q d, Int.mul_assoc v2.num (q * d) v1.den, Int.mul_comm (q * d) v1.den, ← Int.mul_assoc]
      rw [e1, e2] at hcomb
      omega
    exact int_mul_le_of_pos (Int.mul_pos hq hd) hqd
  · have hge2 : (FeeFrac.empty.size + (sumFeeFrac c2).size) * d ≤ x := by simp [FeeFrac.empty]; omega
    have hge1 : (FeeFrac.empty.size + (sumFeeFrac c1).size) * d ≤ x := by rw [hsum]; exact hge2
    have e1 := evalDiagramFrom_after_end c1 h1 FeeFrac.empty x d hd hge1
    have e2 := evalDiagramFrom_after_end c2 h2 FeeFrac.empty x d hd hge2
    unfold evalDiagram
    apply QVal.le_of_eqv_left e1
    apply QVal.le_of_eqv_right e2
    rw [hsum]; unfold QVal.le; omega

theorem compareChunks_isGe_of_legendre (c1 c2 : List FeeFrac)
    (h1 : AllPos c1) (h2 : AllPos c2) (hm2 : MonotoneChunks c2)
    (hsum : sumFeeFrac c1 = sumFeeFrac c2)
    (hleg : ∀ p q : Int, 0 < q → legendreExcess c1 p q ≤ legendreExcess c2 p q) :
    (compareChunks c2 c1).isGe = true := by
  rw [compareChunks_isGe_iff c2 c1 h2 h1]
  exact diagram_le_of_legendre_le c1 c2 h1 h2 hm2 hsum hleg

def UpwardMergeChain (cur : FeeFrac) : List FeeFrac → Prop
  | [] => True
  | d :: ds =>
    feeRateLe d cur = true ∧
    (∀ d' ∈ ds, feeRateLe d d' = true) ∧
    UpwardMergeChain (FeeFrac.add cur d) ds

def DownwardMergeChain (cur : FeeFrac) : List FeeFrac → Prop
  | [] => True
  | e :: es =>
    feeRateLe cur e = true ∧
    (∀ e' ∈ es, feeRateLe e' e = true) ∧
    DownwardMergeChain (FeeFrac.add cur e) es

theorem upwardMergeChain_legendre_le (T : FeeFrac) (ds : List FeeFrac)
    (hT : 0 < T.size) (hds : AllPos ds) (hchain : UpwardMergeChain T ds)
    (p q : Int) (hq : 0 < q) (hp : p * (FeeFrac.add T (sumFeeFrac ds)).size ≤ (FeeFrac.add T (sumFeeFrac ds)).fee * q) :
    legendreExcess ds p q ≤ (FeeFrac.add T (sumFeeFrac ds)).fee * q - p * (FeeFrac.add T (sumFeeFrac ds)).size := by
  induction ds generalizing T with
  | nil =>
    simp only [legendreExcess, sumFeeFrac, FeeFrac.empty, FeeFrac.add, Int.add_zero] at hp ⊢
    omega
  | cons d rest ih =>
    rcases hchain with ⟨hdLeT, hdMin, hrec⟩
    have hdPos : 0 < d.size := hds d (List.mem_cons_self ..)
    have hrestPos : AllPos rest := fun y hy => hds y (List.mem_cons_of_mem d hy)
    have hsumEq : FeeFrac.add T (sumFeeFrac (d :: rest)) = FeeFrac.add (FeeFrac.add T d) (sumFeeFrac rest) := by
      simp only [sumFeeFrac, FeeFrac.add]; congr 1 <;> omega
    rw [hsumEq] at hp ⊢
    have hTDpos : 0 < (FeeFrac.add T d).size := by simp [FeeFrac.add]; omega
    have ihVal := ih (FeeFrac.add T d) hTDpos hrestPos hrec hp
    simp only [legendreExcess]
    by_cases hdsign : 0 ≤ d.fee * q - p * d.size
    · have hallPos : ∀ y ∈ rest, 0 ≤ y.fee * q - p * y.size := by
        intro y hy
        have hyPos := hrestPos y hy
        have hdy := hdMin y hy
        unfold feeRateLe at hdy
        have hdyI := of_decide_eq_true hdy
        have h1 : p * d.size * y.size ≤ d.fee * q * y.size :=
          Int.mul_le_mul_of_nonneg_right (by omega) (Int.le_of_lt hyPos)
        have h2 : d.fee * y.size * q ≤ y.fee * d.size * q :=
          Int.mul_le_mul_of_nonneg_right hdyI (Int.le_of_lt hq)
        have h3 : p * y.size * d.size ≤ y.fee * q * d.size := by
          have c1 : p * y.size * d.size = p * d.size * y.size := by
            rw [Int.mul_assoc, Int.mul_comm y.size d.size, ← Int.mul_assoc]
          have c2 : d.fee * q * y.size = d.fee * y.size * q := by
            rw [Int.mul_assoc, Int.mul_comm q y.size, ← Int.mul_assoc]
          have c3 : y.fee * d.size * q = y.fee * q * d.size := by
            rw [Int.mul_assoc, Int.mul_comm d.size q, ← Int.mul_assoc]
          omega
        have h4 := int_mul_le_of_pos hdPos h3
        omega
      have hlegRest : legendreExcess rest p q = (sumFeeFrac rest).fee * q - p * (sumFeeFrac rest).size :=
        legendreExcess_eq_sum_of_nonneg rest p q hallPos
      have hTge : 0 ≤ T.fee * q - p * T.size := by
        unfold feeRateLe at hdLeT
        have hdt := of_decide_eq_true hdLeT
        have h1 : p * d.size * T.size ≤ d.fee * q * T.size :=
          Int.mul_le_mul_of_nonneg_right (by omega) (Int.le_of_lt hT)
        have h2 : d.fee * T.size * q ≤ T.fee * d.size * q :=
          Int.mul_le_mul_of_nonneg_right hdt (Int.le_of_lt hq)
        have h3 : p * T.size * d.size ≤ T.fee * q * d.size := by
          have c1 : p * T.size * d.size = p * d.size * T.size := by
            rw [Int.mul_assoc, Int.mul_comm T.size d.size, ← Int.mul_assoc]
          have c2 : d.fee * q * T.size = d.fee * T.size * q := by
            rw [Int.mul_assoc, Int.mul_comm q T.size, ← Int.mul_assoc]
          have c3 : T.fee * d.size * q = T.fee * q * d.size := by
            rw [Int.mul_assoc, Int.mul_comm d.size q, ← Int.mul_assoc]
          omega
        have h4 := int_mul_le_of_pos hdPos h3
        omega
      rw [hlegRest]
      unfold legendreTerm
      have hmax : max 0 (d.fee * q - p * d.size) = d.fee * q - p * d.size := by omega
      rw [hmax]
      simp only [FeeFrac.add]
      rw [Int.add_mul, Int.add_mul, Int.mul_add, Int.mul_add]
      omega
    · unfold legendreTerm
      have hmax : max 0 (d.fee * q - p * d.size) = 0 := by omega
      rw [hmax, Int.zero_add]
      exact ihVal

theorem downwardMergeChain_legendre_le (B : FeeFrac) (es : List FeeFrac)
    (hB : 0 < B.size) (hes : AllPos es) (hchain : DownwardMergeChain B es)
    (p q : Int) (hq : 0 < q) (hp : (FeeFrac.add B (sumFeeFrac es)).fee * q ≤ p * (FeeFrac.add B (sumFeeFrac es)).size) :
    (B.fee * q - p * B.size) + legendreExcess es p q ≤ 0 := by
  induction es generalizing B with
  | nil =>
    simp only [legendreExcess, sumFeeFrac, FeeFrac.empty, FeeFrac.add, Int.add_zero] at hp ⊢
    omega
  | cons e rest ih =>
    rcases hchain with ⟨hBLeE, heMax, hrec⟩
    have hePos : 0 < e.size := hes e (List.mem_cons_self ..)
    have hrestPos : AllPos rest := fun y hy => hes y (List.mem_cons_of_mem e hy)
    have hsumEq : FeeFrac.add B (sumFeeFrac (e :: rest)) = FeeFrac.add (FeeFrac.add B e) (sumFeeFrac rest) := by
      simp only [sumFeeFrac, FeeFrac.add]; congr 1 <;> omega
    rw [hsumEq] at hp
    have hBEpos : 0 < (FeeFrac.add B e).size := by simp [FeeFrac.add]; omega
    have ihVal := ih (FeeFrac.add B e) hBEpos hrestPos hrec hp
    simp only [legendreExcess]
    by_cases hesign : 0 ≤ e.fee * q - p * e.size
    · unfold legendreTerm
      have hmax : max 0 (e.fee * q - p * e.size) = e.fee * q - p * e.size := by omega
      rw [hmax]
      simp only [FeeFrac.add] at ihVal
      rw [Int.add_mul, Int.mul_add] at ihVal
      omega
    · have hallNeg : ∀ y ∈ rest, y.fee * q - p * y.size ≤ 0 := by
        intro y hy
        have hyPos := hrestPos y hy
        have hye := heMax y hy
        unfold feeRateLe at hye
        have hyeI := of_decide_eq_true hye
        have h1 : e.fee * q * y.size ≤ p * e.size * y.size :=
          Int.mul_le_mul_of_nonneg_right (by omega) (Int.le_of_lt hyPos)
        have h2 : y.fee * e.size * q ≤ e.fee * y.size * q :=
          Int.mul_le_mul_of_nonneg_right hyeI (Int.le_of_lt hq)
        have h3 : y.fee * q * e.size ≤ p * y.size * e.size := by
          have c1 : y.fee * e.size * q = y.fee * q * e.size := by
            rw [Int.mul_assoc, Int.mul_comm e.size q, ← Int.mul_assoc]
          have c2 : e.fee * y.size * q = e.fee * q * y.size := by
            rw [Int.mul_assoc, Int.mul_comm y.size q, ← Int.mul_assoc]
          have c3 : p * e.size * y.size = p * y.size * e.size := by
            rw [Int.mul_assoc, Int.mul_comm e.size y.size, ← Int.mul_assoc]
          omega
        have h4 := int_mul_le_of_pos hePos h3
        omega
      have hlegRest0 : legendreExcess rest p q = 0 :=
        legendreExcess_eq_zero_of_nonpos rest p q hallNeg
      have hBle0 : B.fee * q - p * B.size ≤ 0 := by
        unfold feeRateLe at hBLeE
        have hbe := of_decide_eq_true hBLeE
        have h1 : e.fee * q * B.size ≤ p * e.size * B.size :=
          Int.mul_le_mul_of_nonneg_right (by omega) (Int.le_of_lt hB)
        have h2 : B.fee * e.size * q ≤ e.fee * B.size * q :=
          Int.mul_le_mul_of_nonneg_right hbe (Int.le_of_lt hq)
        have h3 : B.fee * q * e.size ≤ p * B.size * e.size := by
          have c1 : B.fee * e.size * q = B.fee * q * e.size := by
            rw [Int.mul_assoc, Int.mul_comm e.size q, ← Int.mul_assoc]
          have c2 : e.fee * B.size * q = e.fee * q * B.size := by
            rw [Int.mul_assoc, Int.mul_comm B.size q, ← Int.mul_assoc]
          have c3 : p * e.size * B.size = p * B.size * e.size := by
            rw [Int.mul_assoc, Int.mul_comm e.size B.size, ← Int.mul_assoc]
          omega
        have h4 := int_mul_le_of_pos hePos h3
        omega
      unfold legendreTerm
      have hmax : max 0 (e.fee * q - p * e.size) = 0 := by omega
      rw [hmax, hlegRest0]
      omega

structure SflImproveStep where
  C : FeeFrac
  T : FeeFrac
  B : FeeFrac
  ds : List FeeFrac
  es : List FeeFrac
  rest : List FeeFrac
  beforeDiag : List FeeFrac
  afterDiag : List FeeFrac
  hTpos : 0 < T.size
  hBpos : 0 < B.size
  hdsPos : AllPos ds
  hesPos : AllPos es
  hrestPos : AllPos rest
  hsplit : C = FeeFrac.add T B
  hTgtC : feeRateLt C T = true
  hdsGtC : ∀ d ∈ ds, feeRateLt C d = true
  hesLtC : ∀ e ∈ es, feeRateLt e C = true
  hup : UpwardMergeChain T ds
  hdown : DownwardMergeChain B es
  hbeforePerm : beforeDiag.Perm (C :: ds ++ es ++ rest)
  hafterPerm : afterDiag.Perm (FeeFrac.add T (sumFeeFrac ds) :: FeeFrac.add B (sumFeeFrac es) :: rest)
  hafterMono : MonotoneChunks afterDiag

theorem upwardMergeChain_final_gt (C T : FeeFrac) (ds : List FeeFrac)
    (hT : 0 < T.size) (hds : AllPos ds)
    (hTgt : feeRateLt C T = true) (hdsGt : ∀ d ∈ ds, feeRateLt C d = true) :
    feeRateLt C (FeeFrac.add T (sumFeeFrac ds)) = true := by
  induction ds generalizing T with
  | nil =>
    simp only [sumFeeFrac, FeeFrac.empty, FeeFrac.add]
    simpa [Int.add_zero] using hTgt
  | cons d rest ih =>
    have hdPos := hds d (List.mem_cons_self ..)
    have hdGt := hdsGt d (List.mem_cons_self ..)
    have hTDgt : feeRateLt C (FeeFrac.add T d) = true := by
      unfold feeRateLt at hTgt hdGt ⊢
      have h1 := of_decide_eq_true hTgt
      have h2 := of_decide_eq_true hdGt
      apply decide_eq_true
      simp only [FeeFrac.add]
      rw [Int.mul_add C.fee T.size d.size, Int.add_mul T.fee d.fee C.size]
      omega
    have hsumEq : FeeFrac.add T (sumFeeFrac (d :: rest)) = FeeFrac.add (FeeFrac.add T d) (sumFeeFrac rest) := by
      simp only [sumFeeFrac, FeeFrac.add]; congr 1 <;> omega
    rw [hsumEq]
    exact ih (FeeFrac.add T d) (by simp [FeeFrac.add]; omega)
      (fun y hy => hds y (List.mem_cons_of_mem d hy))
      hTDgt (fun y hy => hdsGt y (List.mem_cons_of_mem d hy))

theorem downwardMergeChain_final_lt (C B : FeeFrac) (es : List FeeFrac)
    (hB : 0 < B.size) (hes : AllPos es)
    (hBlt : feeRateLt B C = true) (hesLt : ∀ e ∈ es, feeRateLt e C = true) :
    feeRateLt (FeeFrac.add B (sumFeeFrac es)) C = true := by
  induction es generalizing B with
  | nil =>
    simp only [sumFeeFrac, FeeFrac.empty, FeeFrac.add]
    simpa [Int.add_zero] using hBlt
  | cons e rest ih =>
    have hePos := hes e (List.mem_cons_self ..)
    have heLt := hesLt e (List.mem_cons_self ..)
    have hBElt : feeRateLt (FeeFrac.add B e) C = true := by
      unfold feeRateLt at hBlt heLt ⊢
      have h1 := of_decide_eq_true hBlt
      have h2 := of_decide_eq_true heLt
      apply decide_eq_true
      simp only [FeeFrac.add]
      rw [Int.add_mul B.fee e.fee C.size, Int.mul_add C.fee B.size e.size]
      omega
    have hsumEq : FeeFrac.add B (sumFeeFrac (e :: rest)) = FeeFrac.add (FeeFrac.add B e) (sumFeeFrac rest) := by
      simp only [sumFeeFrac, FeeFrac.add]; congr 1 <;> omega
    rw [hsumEq]
    exact ih (FeeFrac.add B e) (by simp [FeeFrac.add]; omega)
      (fun y hy => hes y (List.mem_cons_of_mem e hy))
      hBElt (fun y hy => hesLt y (List.mem_cons_of_mem e hy))

theorem sflImprove_never_worsens (step : SflImproveStep) :
    (compareChunks step.afterDiag step.beforeDiag).isGe = true := by
  have hCpos : 0 < step.C.size := by
    have hT := step.hTpos; have hB := step.hBpos
    rw [step.hsplit]; simp [FeeFrac.add]; omega
  let T' := FeeFrac.add step.T (sumFeeFrac step.ds)
  let B' := FeeFrac.add step.B (sumFeeFrac step.es)
  have hT'pos : 0 < T'.size := by
    have hT := step.hTpos
    have := allPos_sum_nonneg step.ds step.hdsPos
    simp only [T', FeeFrac.add]; omega
  have hB'pos : 0 < B'.size := by
    have hB := step.hBpos
    have := allPos_sum_nonneg step.es step.hesPos
    simp only [B', FeeFrac.add]; omega
  have hBeforePos : AllPos step.beforeDiag := by
    intro x hx
    have hm := step.hbeforePerm.subset hx
    simp only [List.mem_append, List.mem_cons] at hm
    rcases hm with ((hEq | h) | h) | h
    · rw [hEq]; exact hCpos
    · exact step.hdsPos x h
    · exact step.hesPos x h
    · exact step.hrestPos x h
  have hAfterPos : AllPos step.afterDiag := by
    intro x hx
    have hm := step.hafterPerm.subset hx
    simp only [List.mem_cons] at hm
    rcases hm with hEq | hEq | h
    · rw [hEq]; exact hT'pos
    · rw [hEq]; exact hB'pos
    · exact step.hrestPos x h
  have hSumPerm : ∀ {a b : List FeeFrac}, a.Perm b → sumFeeFrac a = sumFeeFrac b := by
    intro a b hp
    induction hp with
    | nil => rfl
    | cons x _ ih => simp only [sumFeeFrac, ih]
    | swap x y l => simp only [sumFeeFrac, FeeFrac.add]; congr 1 <;> omega
    | trans _ _ ih1 ih2 => exact ih1.trans ih2
  have hSumEq : sumFeeFrac step.beforeDiag = sumFeeFrac step.afterDiag := by
    rw [hSumPerm step.hbeforePerm, hSumPerm step.hafterPerm]
    simp only [sumFeeFrac, sumFeeFrac_append, step.hsplit, FeeFrac.add]
    congr 1 <;> omega
  have hBltC : feeRateLt step.B step.C = true := by
    have h1 := step.hTgtC
    rw [step.hsplit] at h1 ⊢
    unfold feeRateLt at h1 ⊢
    have hi := of_decide_eq_true h1
    apply decide_eq_true
    simp only [FeeFrac.add] at hi ⊢
    rw [Int.add_mul step.T.fee step.B.fee step.T.size, Int.mul_add step.T.fee step.T.size step.B.size] at hi
    rw [Int.mul_add step.B.fee step.T.size step.B.size, Int.add_mul step.T.fee step.B.fee step.B.size]
    omega
  have hC_lt_T' : feeRateLt step.C T' = true :=
    upwardMergeChain_final_gt step.C step.T step.ds step.hTpos step.hdsPos step.hTgtC step.hdsGtC
  have hB'_lt_C : feeRateLt B' step.C = true :=
    downwardMergeChain_final_lt step.C step.B step.es step.hBpos step.hesPos hBltC step.hesLtC
  apply compareChunks_isGe_of_legendre step.beforeDiag step.afterDiag hBeforePos hAfterPos step.hafterMono hSumEq
  intro p q hq
  rw [legendreExcess_perm step.hbeforePerm, legendreExcess_perm step.hafterPerm]
  rw [List.cons_append, List.cons_append]
  simp only [legendreExcess, legendreExcess_append]
  suffices hcore :
      legendreTerm step.C p q + legendreExcess step.ds p q + legendreExcess step.es p q ≤
      legendreTerm T' p q + legendreTerm B' p q by
    change legendreTerm step.C p q + (legendreExcess step.ds p q + legendreExcess step.es p q + legendreExcess step.rest p q) ≤
      legendreTerm T' p q + (legendreTerm B' p q + legendreExcess step.rest p q)
    omega
  by_cases hB'ge : p * B'.size ≤ B'.fee * q
  · have hCge : p * step.C.size ≤ step.C.fee * q := by
      unfold feeRateLt at hB'_lt_C
      have hlt := of_decide_eq_true hB'_lt_C
      have h1 : p * B'.size * step.C.size ≤ B'.fee * q * step.C.size :=
        Int.mul_le_mul_of_nonneg_right hB'ge (Int.le_of_lt hCpos)
      have h2 : B'.fee * step.C.size * q ≤ step.C.fee * B'.size * q :=
        Int.mul_le_mul_of_nonneg_right (by omega) (Int.le_of_lt hq)
      have h3 : p * step.C.size * B'.size ≤ step.C.fee * q * B'.size := by
        have c1 : p * step.C.size * B'.size = p * B'.size * step.C.size := by
          rw [Int.mul_assoc, Int.mul_comm step.C.size B'.size, ← Int.mul_assoc]
        have c2 : B'.fee * q * step.C.size = B'.fee * step.C.size * q := by
          rw [Int.mul_assoc, Int.mul_comm q step.C.size, ← Int.mul_assoc]
        have c3 : step.C.fee * B'.size * q = step.C.fee * q * B'.size := by
          rw [Int.mul_assoc, Int.mul_comm B'.size q, ← Int.mul_assoc]
        omega
      exact int_mul_le_of_pos hB'pos h3
    have hT'ge : p * T'.size ≤ T'.fee * q := by
      unfold feeRateLt at hC_lt_T'
      have hlt := of_decide_eq_true hC_lt_T'
      have h1 : p * step.C.size * T'.size ≤ step.C.fee * q * T'.size :=
        Int.mul_le_mul_of_nonneg_right hCge (Int.le_of_lt hT'pos)
      have h2 : step.C.fee * T'.size * q ≤ T'.fee * step.C.size * q :=
        Int.mul_le_mul_of_nonneg_right (by omega) (Int.le_of_lt hq)
      have h3 : p * T'.size * step.C.size ≤ T'.fee * q * step.C.size := by
        have c1 : p * T'.size * step.C.size = p * step.C.size * T'.size := by
          rw [Int.mul_assoc, Int.mul_comm T'.size step.C.size, ← Int.mul_assoc]
        have c2 : step.C.fee * q * T'.size = step.C.fee * T'.size * q := by
          rw [Int.mul_assoc, Int.mul_comm q T'.size, ← Int.mul_assoc]
        have c3 : T'.fee * step.C.size * q = T'.fee * q * step.C.size := by
          rw [Int.mul_assoc, Int.mul_comm step.C.size q, ← Int.mul_assoc]
        omega
      exact int_mul_le_of_pos hCpos h3
    have hup := upwardMergeChain_legendre_le step.T step.ds step.hTpos step.hdsPos step.hup p q hq hT'ge
    have hlegDs : legendreExcess step.ds p q = (sumFeeFrac step.ds).fee * q - p * (sumFeeFrac step.ds).size := by
      have hall : ∀ d ∈ step.ds, p * d.size ≤ d.fee * q := by
        intro d hd
        have hdPos := step.hdsPos d hd
        have hdGt := step.hdsGtC d hd
        unfold feeRateLt at hdGt
        have hlt := of_decide_eq_true hdGt
        have h1 : p * step.C.size * d.size ≤ step.C.fee * q * d.size :=
          Int.mul_le_mul_of_nonneg_right hCge (Int.le_of_lt hdPos)
        have h2 : step.C.fee * d.size * q ≤ d.fee * step.C.size * q :=
          Int.mul_le_mul_of_nonneg_right (by omega) (Int.le_of_lt hq)
        have h3 : p * d.size * step.C.size ≤ d.fee * q * step.C.size := by
          have c1 : p * d.size * step.C.size = p * step.C.size * d.size := by
            rw [Int.mul_assoc, Int.mul_comm d.size step.C.size, ← Int.mul_assoc]
          have c2 : step.C.fee * q * d.size = step.C.fee * d.size * q := by
            rw [Int.mul_assoc, Int.mul_comm q d.size, ← Int.mul_assoc]
          have c3 : d.fee * step.C.size * q = d.fee * q * step.C.size := by
            rw [Int.mul_assoc, Int.mul_comm step.C.size q, ← Int.mul_assoc]
          omega
        exact int_mul_le_of_pos hCpos h3
      exact legendreExcess_eq_sum_of_nonneg step.ds p q (fun d hd => by have := hall d hd; omega)
    have hdownB' : legendreExcess step.es p q ≤ (sumFeeFrac step.es).fee * q - p * (sumFeeFrac step.es).size +
        (B'.fee * q - p * B'.size) - (B'.fee * q - p * B'.size) := by
      have hallE : ∀ e ∈ step.es, p * e.size ≤ e.fee * q := by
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
                have := allPos_sum_nonneg rest hrestPos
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
        exact hminE step.B step.es step.hBpos step.hesPos step.hdown hB'ge
      have hlegEs : legendreExcess step.es p q = (sumFeeFrac step.es).fee * q - p * (sumFeeFrac step.es).size :=
        legendreExcess_eq_sum_of_nonneg step.es p q (fun e he => by have := hallE e he; omega)
      omega
    rw [hlegDs]
    unfold legendreTerm
    have hmaxC : max 0 (step.C.fee * q - p * step.C.size) = step.C.fee * q - p * step.C.size := by omega
    have hmaxT' : max 0 (T'.fee * q - p * T'.size) = T'.fee * q - p * T'.size := by omega
    have hmaxB' : max 0 (B'.fee * q - p * B'.size) = B'.fee * q - p * B'.size := by omega
    rw [hmaxC, hmaxT', hmaxB']
    have hsplitFee : step.C.fee = step.T.fee + step.B.fee := by rw [step.hsplit]; rfl
    have hsplitSize : step.C.size = step.T.size + step.B.size := by rw [step.hsplit]; rfl
    have hT'fee : T'.fee = step.T.fee + (sumFeeFrac step.ds).fee := rfl
    have hT'size : T'.size = step.T.size + (sumFeeFrac step.ds).size := rfl
    have hB'fee : B'.fee = step.B.fee + (sumFeeFrac step.es).fee := rfl
    have hB'size : B'.size = step.B.size + (sumFeeFrac step.es).size := rfl
    rw [hsplitFee, hsplitSize, hT'fee, hT'size, hB'fee, hB'size]
    rw [Int.add_mul, Int.add_mul, Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_add]
    omega
  · have hB'lt : B'.fee * q ≤ p * B'.size := by omega
    have hdown := downwardMergeChain_legendre_le step.B step.es step.hBpos step.hesPos step.hdown p q hq hB'lt
    by_cases hCge : p * step.C.size ≤ step.C.fee * q
    · have hT'ge : p * T'.size ≤ T'.fee * q := by
        unfold feeRateLt at hC_lt_T'
        have hlt := of_decide_eq_true hC_lt_T'
        have h1 : p * step.C.size * T'.size ≤ step.C.fee * q * T'.size :=
          Int.mul_le_mul_of_nonneg_right hCge (Int.le_of_lt hT'pos)
        have h2 : step.C.fee * T'.size * q ≤ T'.fee * step.C.size * q :=
          Int.mul_le_mul_of_nonneg_right (by omega) (Int.le_of_lt hq)
        have h3 : p * T'.size * step.C.size ≤ T'.fee * q * step.C.size := by
          have c1 : p * T'.size * step.C.size = p * step.C.size * T'.size := by
            rw [Int.mul_assoc, Int.mul_comm T'.size step.C.size, ← Int.mul_assoc]
          have c2 : step.C.fee * q * T'.size = step.C.fee * T'.size * q := by
            rw [Int.mul_assoc, Int.mul_comm q T'.size, ← Int.mul_assoc]
          have c3 : T'.fee * step.C.size * q = T'.fee * q * step.C.size := by
            rw [Int.mul_assoc, Int.mul_comm step.C.size q, ← Int.mul_assoc]
          omega
        exact int_mul_le_of_pos hCpos h3
      have hlegDs : legendreExcess step.ds p q = (sumFeeFrac step.ds).fee * q - p * (sumFeeFrac step.ds).size := by
        have hall : ∀ d ∈ step.ds, p * d.size ≤ d.fee * q := by
          intro d hd
          have hdPos := step.hdsPos d hd
          have hdGt := step.hdsGtC d hd
          unfold feeRateLt at hdGt
          have hlt := of_decide_eq_true hdGt
          have h1 : p * step.C.size * d.size ≤ step.C.fee * q * d.size :=
            Int.mul_le_mul_of_nonneg_right hCge (Int.le_of_lt hdPos)
          have h2 : step.C.fee * d.size * q ≤ d.fee * step.C.size * q :=
            Int.mul_le_mul_of_nonneg_right (by omega) (Int.le_of_lt hq)
          have h3 : p * d.size * step.C.size ≤ d.fee * q * step.C.size := by
            have c1 : p * d.size * step.C.size = p * step.C.size * d.size := by
              rw [Int.mul_assoc, Int.mul_comm d.size step.C.size, ← Int.mul_assoc]
            have c2 : step.C.fee * q * d.size = step.C.fee * d.size * q := by
              rw [Int.mul_assoc, Int.mul_comm q d.size, ← Int.mul_assoc]
            have c3 : d.fee * step.C.size * q = d.fee * q * step.C.size := by
              rw [Int.mul_assoc, Int.mul_comm step.C.size q, ← Int.mul_assoc]
            omega
          exact int_mul_le_of_pos hCpos h3
        exact legendreExcess_eq_sum_of_nonneg step.ds p q (fun d hd => by have := hall d hd; omega)
      rw [hlegDs]
      unfold legendreTerm
      have hmaxC : max 0 (step.C.fee * q - p * step.C.size) = step.C.fee * q - p * step.C.size := by omega
      have hmaxT' : max 0 (T'.fee * q - p * T'.size) = T'.fee * q - p * T'.size := by omega
      have hmaxB' : (0 : Int) ≤ max 0 (B'.fee * q - p * B'.size) := by omega
      rw [hmaxC, hmaxT']
      simp only [step.hsplit, T', FeeFrac.add]
      rw [Int.add_mul, Int.add_mul, Int.mul_add, Int.mul_add]
      omega
    · have hClt : step.C.fee * q ≤ p * step.C.size := by omega
      have hEsZero : legendreExcess step.es p q = 0 := by
        have hall : ∀ e ∈ step.es, e.fee * q ≤ p * e.size := by
          intro e he
          have hePos := step.hesPos e he
          have heLt := step.hesLtC e he
          unfold feeRateLt at heLt
          have hlt := of_decide_eq_true heLt
          have h1 : step.C.fee * q * e.size ≤ p * step.C.size * e.size :=
            Int.mul_le_mul_of_nonneg_right hClt (Int.le_of_lt hePos)
          have h2 : e.fee * step.C.size * q ≤ step.C.fee * e.size * q :=
            Int.mul_le_mul_of_nonneg_right (by omega) (Int.le_of_lt hq)
          have h3 : e.fee * q * step.C.size ≤ p * e.size * step.C.size := by
            have c1 : e.fee * step.C.size * q = e.fee * q * step.C.size := by
              rw [Int.mul_assoc, Int.mul_comm step.C.size q, ← Int.mul_assoc]
            have c2 : step.C.fee * e.size * q = step.C.fee * q * e.size := by
              rw [Int.mul_assoc, Int.mul_comm e.size q, ← Int.mul_assoc]
            have c3 : p * step.C.size * e.size = p * e.size * step.C.size := by
              rw [Int.mul_assoc, Int.mul_comm step.C.size e.size, ← Int.mul_assoc]
            omega
          exact int_mul_le_of_pos hCpos h3
        exact legendreExcess_eq_zero_of_nonpos step.es p q (fun e he => by have := hall e he; omega)
      have hCzero : legendreTerm step.C p q = 0 := by
        unfold legendreTerm; omega
      rw [hCzero, hEsZero]
      by_cases hT'ge : p * T'.size ≤ T'.fee * q
      · have hup := upwardMergeChain_legendre_le step.T step.ds step.hTpos step.hdsPos step.hup p q hq hT'ge
        unfold legendreTerm
        have hmaxT' : max 0 (T'.fee * q - p * T'.size) = T'.fee * q - p * T'.size := by omega
        have hmaxB' : (0 : Int) ≤ max 0 (B'.fee * q - p * B'.size) := by omega
        rw [hmaxT']
        change 0 + legendreExcess step.ds p q + 0 ≤ (FeeFrac.add step.T (sumFeeFrac step.ds)).fee * q - p * (FeeFrac.add step.T (sumFeeFrac step.ds)).size + max 0 (B'.fee * q - p * B'.size)
        omega
      · have hT'lt : T'.fee * q ≤ p * T'.size := by omega
        have hDsZero : legendreExcess step.ds p q = 0 := by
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
                  have := allPos_sum_nonneg rest hrestPos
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
          have hallD := hall step.T step.ds step.hTpos step.hdsPos step.hup hT'lt
          exact legendreExcess_eq_zero_of_nonpos step.ds p q (fun d hd => by have := hallD d hd; omega)
        rw [hDsZero]
        unfold legendreTerm
        omega

theorem sflMultiStep_never_worsens :
    ∀ (diags : List (List FeeFrac)),
      (∀ d ∈ diags, AllPos d) →
      (∀ i (hi : i + 1 < diags.length),
        (compareChunks diags[i + 1] (diags[i]'(by omega))).isGe = true) →
      ∀ (h0 : 0 < diags.length),
        (compareChunks (diags[diags.length - 1]'(by omega)) (diags[0]'h0)).isGe = true
  | [], _, _, h0 => by simp at h0
  | [d], hpos, _, _ => by
    have hp := hpos d (List.mem_cons_self ..)
    simp [compareChunks_refl d hp, PartOrd.isGe]
  | d0 :: d1 :: rest, hpos, hstep, _ => by
    have h01 := hstep 0 (by simp)
    have htail := sflMultiStep_never_worsens (d1 :: rest)
      (fun d hd => hpos d (List.mem_cons_of_mem d0 hd))
      (fun i hi => hstep (i + 1) (by simp at hi ⊢; omega))
      (by simp)
    have hp0 := hpos d0 (List.mem_cons_self ..)
    have hp1 := hpos d1 (List.mem_cons_of_mem d0 (List.mem_cons_self ..))
    have hpLast := hpos ((d1 :: rest)[(d1 :: rest).length - 1]'(by simp)) (by
      exact List.mem_cons_of_mem d0 (List.getElem_mem _))
    exact compareChunks_trans_ge _ d1 d0 hpLast hp1 hp0 htail h01

def IsClosedInChunk (g : DepGraph) (chunk sub : List Nat) : Prop :=
  ∀ x ∈ sub, ∀ p, maskHas (g.ancestors x) p = true → p ∈ chunk → p ∈ sub

def ChunkOptimal (g : DepGraph) (chunk : List Nat) : Prop :=
  ∀ sub : List Nat, sub.Nodup → (∀ x ∈ sub, x ∈ chunk) → IsClosedInChunk g chunk sub →
    feeRateLe (sumFeeFrac (sub.map g.feeRate)) (sumFeeFrac (chunk.map g.feeRate)) = true

structure LinearizationOptimalChunks (g : DepGraph) (chunks : List (List Nat)) : Prop where
  perm : chunks.flatten.Perm g.positionsList
  nonempty : ∀ c ∈ chunks, c ≠ []
  monotone : MonotoneChunks (chunks.map (fun c => sumFeeFrac (c.map g.feeRate)))
  chunkOpt : ∀ c ∈ chunks, ChunkOptimal g c

theorem sumFeeFrac_perm {a b : List FeeFrac} (hp : a.Perm b) :
    sumFeeFrac a = sumFeeFrac b := by
  induction hp with
  | nil => rfl
  | cons x _ ih => simp only [sumFeeFrac, ih]
  | swap x y l => simp only [sumFeeFrac, FeeFrac.add]; congr 1 <;> omega
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem nodup_subset_size_le (g : DepGraph) (chunk sub : List Nat)
    (hndS : sub.Nodup) (hsub : ∀ x ∈ sub, x ∈ chunk)
    (hpos : AllPos (chunk.map g.feeRate)) :
    (sumFeeFrac (sub.map g.feeRate)).size ≤ (sumFeeFrac (chunk.map g.feeRate)).size := by
  induction sub generalizing chunk with
  | nil =>
    simp only [List.map_nil, sumFeeFrac, FeeFrac.empty]
    exact allPos_sum_nonneg _ hpos
  | cons x xs ih =>
    rw [List.nodup_cons] at hndS
    rcases hndS with ⟨hxnot, hndxs⟩
    have hxC : x ∈ chunk := hsub x (List.mem_cons_self ..)
    have hperm : chunk.Perm (x :: chunk.erase x) := List.perm_cons_erase hxC
    have hsumC : sumFeeFrac (chunk.map g.feeRate) = FeeFrac.add (g.feeRate x) (sumFeeFrac ((chunk.erase x).map g.feeRate)) := by
      rw [sumFeeFrac_perm (hperm.map g.feeRate)]
      rfl
    have hxsSub : ∀ y ∈ xs, y ∈ chunk.erase x := by
      intro y hy
      have hne : y ≠ x := fun heq => hxnot (heq ▸ hy)
      exact (List.mem_erase_of_ne hne).mpr (hsub y (List.mem_cons_of_mem x hy))
    have hposE : AllPos ((chunk.erase x).map g.feeRate) := by
      intro f hf
      simp only [List.mem_map] at hf
      rcases hf with ⟨y, hy, rfl⟩
      exact hpos (g.feeRate y) (List.mem_map.mpr ⟨y, List.mem_of_mem_erase hy, rfl⟩)
    have hrec := ih (chunk.erase x) hndxs hxsSub hposE
    rw [hsumC]
    simp only [List.map_cons, sumFeeFrac, FeeFrac.add]
    omega

theorem optimal_prefix_legendre_le (g : DepGraph) (chunks : List (List Nat))
    (hndF : chunks.flatten.Nodup)
    (hposF : AllPos (chunks.flatten.map g.feeRate))
    (hne : ∀ c ∈ chunks, c ≠ [])
    (hopt : ∀ c ∈ chunks, ChunkOptimal g c)
    (S : List Nat) (hndS : S.Nodup)
    (hsubS : ∀ x ∈ S, x ∈ chunks.flatten)
    (hclosedS : ∀ x ∈ S, ∀ p, maskHas (g.ancestors x) p = true → p ∈ S)
    (p q : Int) (hq : 0 < q) :
    (sumFeeFrac (S.map g.feeRate)).fee * q - p * (sumFeeFrac (S.map g.feeRate)).size ≤
      legendreExcess (chunks.map (fun c => sumFeeFrac (c.map g.feeRate))) p q := by
  induction chunks generalizing S with
  | nil =>
    cases S with
    | nil => simp [sumFeeFrac, FeeFrac.empty, legendreExcess]
    | cons x _ =>
      have := hsubS x (List.mem_cons_self ..)
      simp at this
  | cons c rest ih =>
    simp only [List.flatten_cons] at hndF hposF hsubS
    have hndC : c.Nodup := (List.nodup_append.mp hndF).1
    have hndRest : rest.flatten.Nodup := (List.nodup_append.mp hndF).2.1
    have hdisj : ∀ x ∈ c, x ∉ rest.flatten := fun x hx hxr => (List.nodup_append.mp hndF).2.2 x hx x hxr rfl
    have hposC : AllPos (c.map g.feeRate) := by
      intro f hf; apply hposF f
      rw [List.map_append]; exact List.mem_append_left _ hf
    have hposRest : AllPos (rest.flatten.map g.feeRate) := by
      intro f hf; apply hposF f
      rw [List.map_append]; exact List.mem_append_right _ hf
    let Sc := S.filter (fun x => decide (x ∈ c))
    let Sr := S.filter (fun x => !decide (x ∈ c))
    have hpermS : S.Perm (Sc ++ Sr) := by
      have hpart : ∀ (xs : List Nat), xs.Perm (xs.filter (fun x => decide (x ∈ c)) ++ xs.filter (fun x => !decide (x ∈ c))) := by
        intro xs
        induction xs with
        | nil => simp
        | cons y ys ihy =>
          by_cases hy : y ∈ c
          · simp only [List.filter_cons, hy, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.cons_append]
            exact ihy.cons y
          · simp only [List.filter_cons, hy, decide_false, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
            exact (ihy.cons y).trans List.perm_middle.symm
      exact hpart S
    have hsumS : sumFeeFrac (S.map g.feeRate) =
        FeeFrac.add (sumFeeFrac (Sc.map g.feeRate)) (sumFeeFrac (Sr.map g.feeRate)) := by
      rw [sumFeeFrac_perm (hpermS.map g.feeRate), List.map_append, sumFeeFrac_append]
    have hndSc : Sc.Nodup := hndS.filter _
    have hndSr : Sr.Nodup := hndS.filter _
    have hScSub : ∀ x ∈ Sc, x ∈ c := by
      intro x hx; exact of_decide_eq_true (List.mem_filter.mp hx).2
    have hSrSub : ∀ x ∈ Sr, x ∈ rest.flatten := by
      intro x hx
      have ⟨hxS, hnotC⟩ := List.mem_filter.mp hx
      have hnot : x ∉ c := by simpa using hnotC
      rcases List.mem_append.mp (hsubS x hxS) with hc' | hr'
      · exact absurd hc' hnot
      · exact hr'
    have hScClosed : IsClosedInChunk g c Sc := by
      intro x hx a ha haC
      have hxS := (List.mem_filter.mp hx).1
      exact List.mem_filter.mpr ⟨hclosedS x hxS a ha, decide_eq_true haC⟩
    have hScLeC : feeRateLe (sumFeeFrac (Sc.map g.feeRate)) (sumFeeFrac (c.map g.feeRate)) = true :=
      hopt c (List.mem_cons_self ..) Sc hndSc hScSub hScClosed
    have hCsize : 0 < (sumFeeFrac (c.map g.feeRate)).size :=
      allPos_sum_pos _ hposC (by simp [hne c (List.mem_cons_self ..)])
    have hScSizeLe : (sumFeeFrac (Sc.map g.feeRate)).size ≤ (sumFeeFrac (c.map g.feeRate)).size :=
      nodup_subset_size_le g c Sc hndSc hScSub hposC
    have hScSizeNonneg : 0 ≤ (sumFeeFrac (Sc.map g.feeRate)).size :=
      allPos_sum_nonneg _ (fun f hf => by
        simp only [List.mem_map] at hf
        rcases hf with ⟨y, hy, rfl⟩
        exact hposC (g.feeRate y) (List.mem_map.mpr ⟨y, hScSub y hy, rfl⟩))
    have hScBound :
        (sumFeeFrac (Sc.map g.feeRate)).fee * q - p * (sumFeeFrac (Sc.map g.feeRate)).size ≤
          legendreTerm (sumFeeFrac (c.map g.feeRate)) p q := by
      let A := sumFeeFrac (Sc.map g.feeRate)
      let C := sumFeeFrac (c.map g.feeRate)
      unfold feeRateLe at hScLeC
      have hrate : A.fee * C.size ≤ C.fee * A.size := of_decide_eq_true hScLeC
      have hmul1 : (A.fee * q - p * A.size) * C.size ≤ A.size * (C.fee * q - p * C.size) := by
        rw [Int.sub_mul, Int.mul_sub]
        have h1 : A.fee * C.size * q ≤ C.fee * A.size * q :=
          Int.mul_le_mul_of_nonneg_right hrate (Int.le_of_lt hq)
        have e1 : A.fee * q * C.size = A.fee * C.size * q := by
          rw [Int.mul_assoc, Int.mul_comm q C.size, ← Int.mul_assoc]
        have e2 : C.fee * A.size * q = A.size * (C.fee * q) := by
          rw [Int.mul_assoc, Int.mul_comm A.size q, ← Int.mul_assoc, Int.mul_comm (C.fee * q) A.size]
        have e3 : p * A.size * C.size = A.size * (p * C.size) := by
          rw [Int.mul_assoc p A.size C.size, Int.mul_comm p (A.size * C.size)]
          rw [Int.mul_assoc A.size C.size p, Int.mul_comm C.size p]
        omega
      unfold legendreTerm
      by_cases hCsign : 0 ≤ C.fee * q - p * C.size
      · have hmax : max 0 (C.fee * q - p * C.size) = C.fee * q - p * C.size := by omega
        rw [hmax]
        have h2 : A.size * (C.fee * q - p * C.size) ≤ C.size * (C.fee * q - p * C.size) :=
          Int.mul_le_mul_of_nonneg_right hScSizeLe hCsign
        have h3 : (A.fee * q - p * A.size) * C.size ≤ (C.fee * q - p * C.size) * C.size := by
          rw [Int.mul_comm (C.fee * q - p * C.size) C.size]; exact Int.le_trans hmul1 h2
        exact int_mul_le_of_pos hCsize h3
      · have hmax : max 0 (C.fee * q - p * C.size) = 0 := by omega
        rw [hmax]
        have h2 : A.size * (C.fee * q - p * C.size) ≤ 0 := by
          have hneg : 0 ≤ A.size * (-(C.fee * q - p * C.size)) := Int.mul_nonneg hScSizeNonneg (by omega)
          rw [Int.mul_neg] at hneg; omega
        have h3 : (A.fee * q - p * A.size) * C.size ≤ 0 * C.size := by
          simp only [Int.zero_mul]; exact Int.le_trans hmul1 h2
        exact int_mul_le_of_pos hCsize h3
    have hSrBound :
        (sumFeeFrac (Sr.map g.feeRate)).fee * q - p * (sumFeeFrac (Sr.map g.feeRate)).size ≤
          legendreExcess (rest.map (fun c => sumFeeFrac (c.map g.feeRate))) p q := by
      have hSrClosed : ∀ x ∈ Sr, ∀ a, maskHas (g.ancestors x) a = true → a ∈ rest.flatten → a ∈ Sr := by
        intro x hx a ha haR
        have hxS := (List.mem_filter.mp hx).1
        have haS := hclosedS x hxS a ha
        have haNotC : a ∉ c := fun haC => hdisj a haC haR
        exact List.mem_filter.mpr ⟨haS, by simp [haNotC]⟩
      suffices hgen : ∀ (cs : List (List Nat)),
          cs.flatten.Nodup → AllPos (cs.flatten.map g.feeRate) →
          (∀ c' ∈ cs, c' ≠ []) → (∀ c' ∈ cs, ChunkOptimal g c') →
          ∀ (T : List Nat), T.Nodup → (∀ x ∈ T, x ∈ cs.flatten) →
            (∀ x ∈ T, ∀ a, maskHas (g.ancestors x) a = true → a ∈ cs.flatten → a ∈ T) →
            (sumFeeFrac (T.map g.feeRate)).fee * q - p * (sumFeeFrac (T.map g.feeRate)).size ≤
              legendreExcess (cs.map (fun c' => sumFeeFrac (c'.map g.feeRate))) p q by
        exact hgen rest hndRest hposRest (fun c' hc' => hne c' (List.mem_cons_of_mem c hc'))
          (fun c' hc' => hopt c' (List.mem_cons_of_mem c hc')) Sr hndSr hSrSub hSrClosed
      intro cs
      induction cs with
      | nil =>
        intro _ _ _ _ T _ hTsub _
        cases T with
        | nil => simp [sumFeeFrac, FeeFrac.empty, legendreExcess]
        | cons y _ => have := hTsub y (List.mem_cons_self ..); simp at this
      | cons c1 cs1 ihcs =>
        intro hnd1 hpos1 hne1 hopt1 T hndT hTsub hTclosed
        simp only [List.flatten_cons] at hnd1 hpos1 hTsub hTclosed
        have hndC1 := (List.nodup_append.mp hnd1).1
        have hndCs1 := (List.nodup_append.mp hnd1).2.1
        have hdisj1 := (List.nodup_append.mp hnd1).2.2
        have hposC1 : AllPos (c1.map g.feeRate) := fun f hf => hpos1 f (by rw [List.map_append]; exact List.mem_append_left _ hf)
        have hposCs1 : AllPos (cs1.flatten.map g.feeRate) := fun f hf => hpos1 f (by rw [List.map_append]; exact List.mem_append_right _ hf)
        let Tc := T.filter (fun x => decide (x ∈ c1))
        let Tr := T.filter (fun x => !decide (x ∈ c1))
        have hpermT : T.Perm (Tc ++ Tr) := by
          have hpart : ∀ (xs : List Nat), xs.Perm (xs.filter (fun x => decide (x ∈ c1)) ++ xs.filter (fun x => !decide (x ∈ c1))) := by
            intro xs
            induction xs with
            | nil => simp
            | cons y ys ihy =>
              by_cases hy : y ∈ c1
              · simp only [List.filter_cons, hy, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.cons_append]
                exact ihy.cons y
              · simp only [List.filter_cons, hy, decide_false, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
                exact (ihy.cons y).trans List.perm_middle.symm
          exact hpart T
        have hsumT : sumFeeFrac (T.map g.feeRate) =
            FeeFrac.add (sumFeeFrac (Tc.map g.feeRate)) (sumFeeFrac (Tr.map g.feeRate)) := by
          rw [sumFeeFrac_perm (hpermT.map g.feeRate), List.map_append, sumFeeFrac_append]
        have hTcSub : ∀ x ∈ Tc, x ∈ c1 := fun x hx => of_decide_eq_true (List.mem_filter.mp hx).2
        have hTrSub : ∀ x ∈ Tr, x ∈ cs1.flatten := by
          intro x hx
          have ⟨hxT, hnot⟩ := List.mem_filter.mp hx
          have hnc : x ∉ c1 := by simpa using hnot
          rcases List.mem_append.mp (hTsub x hxT) with hc' | hr'
          · exact absurd hc' hnc
          · exact hr'
        have hTcCl : IsClosedInChunk g c1 Tc := by
          intro x hx a ha haC1
          exact List.mem_filter.mpr ⟨hTclosed x (List.mem_filter.mp hx).1 a ha (List.mem_append_left _ haC1), decide_eq_true haC1⟩
        have hTrCl : ∀ x ∈ Tr, ∀ a, maskHas (g.ancestors x) a = true → a ∈ cs1.flatten → a ∈ Tr := by
          intro x hx a ha haR
          have haT := hTclosed x (List.mem_filter.mp hx).1 a ha (List.mem_append_right _ haR)
          have haNotC1 : a ∉ c1 := fun haC1 => hdisj1 a haC1 a haR rfl
          exact List.mem_filter.mpr ⟨haT, by simp [haNotC1]⟩
        have hTcLe := hopt1 c1 (List.mem_cons_self ..) Tc (hndT.filter _) hTcSub hTcCl
        have hC1pos : 0 < (sumFeeFrac (c1.map g.feeRate)).size := allPos_sum_pos _ hposC1 (by simp [hne1 c1 (List.mem_cons_self ..)])
        have hTcSizeLe := nodup_subset_size_le g c1 Tc (hndT.filter _) hTcSub hposC1
        have hTcSizeNN : 0 ≤ (sumFeeFrac (Tc.map g.feeRate)).size :=
          allPos_sum_nonneg _ (fun f hf => by
            simp only [List.mem_map] at hf; rcases hf with ⟨y, hy, rfl⟩
            exact hposC1 (g.feeRate y) (List.mem_map.mpr ⟨y, hTcSub y hy, rfl⟩))
        have hTcB : (sumFeeFrac (Tc.map g.feeRate)).fee * q - p * (sumFeeFrac (Tc.map g.feeRate)).size ≤
            legendreTerm (sumFeeFrac (c1.map g.feeRate)) p q := by
          let A := sumFeeFrac (Tc.map g.feeRate)
          let C := sumFeeFrac (c1.map g.feeRate)
          unfold feeRateLe at hTcLe
          have hrate : A.fee * C.size ≤ C.fee * A.size := of_decide_eq_true hTcLe
          have hmul1 : (A.fee * q - p * A.size) * C.size ≤ A.size * (C.fee * q - p * C.size) := by
            rw [Int.sub_mul, Int.mul_sub]
            have h1 : A.fee * C.size * q ≤ C.fee * A.size * q :=
              Int.mul_le_mul_of_nonneg_right hrate (Int.le_of_lt hq)
            have e1 : A.fee * q * C.size = A.fee * C.size * q := by
              rw [Int.mul_assoc, Int.mul_comm q C.size, ← Int.mul_assoc]
            have e2 : C.fee * A.size * q = A.size * (C.fee * q) := by
              rw [Int.mul_assoc, Int.mul_comm A.size q, ← Int.mul_assoc, Int.mul_comm (C.fee * q) A.size]
            have e3 : p * A.size * C.size = A.size * (p * C.size) := by
              rw [Int.mul_assoc p A.size C.size, Int.mul_comm p (A.size * C.size)]
              rw [Int.mul_assoc A.size C.size p, Int.mul_comm C.size p]
            omega
          unfold legendreTerm
          by_cases hCsign : 0 ≤ C.fee * q - p * C.size
          · have hmax : max 0 (C.fee * q - p * C.size) = C.fee * q - p * C.size := by omega
            rw [hmax]
            have h2 := Int.mul_le_mul_of_nonneg_right hTcSizeLe hCsign
            have h3 : (A.fee * q - p * A.size) * C.size ≤ (C.fee * q - p * C.size) * C.size := by
              rw [Int.mul_comm (C.fee * q - p * C.size) C.size]; exact Int.le_trans hmul1 h2
            exact int_mul_le_of_pos hC1pos h3
          · have hmax : max 0 (C.fee * q - p * C.size) = 0 := by omega
            rw [hmax]
            have h2 : A.size * (C.fee * q - p * C.size) ≤ 0 := by
              have hneg : 0 ≤ A.size * (-(C.fee * q - p * C.size)) := Int.mul_nonneg hTcSizeNN (by omega)
              rw [Int.mul_neg] at hneg; omega
            have h3 : (A.fee * q - p * A.size) * C.size ≤ 0 * C.size := by
              simp only [Int.zero_mul]; exact Int.le_trans hmul1 h2
            exact int_mul_le_of_pos hC1pos h3
        have hTrB := ihcs hndCs1 hposCs1
          (fun c' hc' => hne1 c' (List.mem_cons_of_mem c1 hc'))
          (fun c' hc' => hopt1 c' (List.mem_cons_of_mem c1 hc'))
          Tr (hndT.filter _) hTrSub hTrCl
        rw [hsumT]
        simp only [FeeFrac.add, List.map_cons, legendreExcess]
        rw [Int.add_mul, Int.mul_add]
        omega
    rw [hsumS]
    simp only [FeeFrac.add, List.map_cons, legendreExcess]
    rw [Int.add_mul, Int.mul_add]
    omega

theorem optimal_chunks_dominate_all_topo (g : DepGraph) (chunks : List (List Nat))
    (hposG : ∀ i, maskHas g.used i = true → 0 < (g.feeRate i).size)
    (hndUsed : g.positionsList.Nodup)
    (hmemUsed : ∀ i, i ∈ g.positionsList ↔ maskHas g.used i = true)
    (hopt : LinearizationOptimalChunks g chunks)
    (other : List Nat) (hpermO : other.Perm g.positionsList)
    (htopoO : ∀ pre x suf, other = pre ++ x :: suf → ∀ a, maskHas (g.ancestors x) a = true → a = x ∨ a ∈ pre) :
    (compareChunks (chunks.map (fun c => sumFeeFrac (c.map g.feeRate))) (chunkLinearization g other)).isGe = true := by
  let optFrs := chunks.map (fun c => sumFeeFrac (c.map g.feeRate))
  have hndF : chunks.flatten.Nodup := (hopt.perm.nodup_iff).mpr hndUsed
  have hndO : other.Nodup := (hpermO.nodup_iff).mpr hndUsed
  have hposF : AllPos (chunks.flatten.map g.feeRate) := by
    intro f hf
    simp only [List.mem_map] at hf
    rcases hf with ⟨x, hx, rfl⟩
    exact hposG x ((hmemUsed x).mp (hopt.perm.subset hx))
  have hposO : AllPos (other.map g.feeRate) := by
    intro f hf
    simp only [List.mem_map] at hf
    rcases hf with ⟨x, hx, rfl⟩
    exact hposG x ((hmemUsed x).mp (hpermO.subset hx))
  have hposOpt : AllPos optFrs := by
    intro f hf
    simp only [optFrs, List.mem_map] at hf
    rcases hf with ⟨c, hc, rfl⟩
    have hcPos : AllPos (c.map g.feeRate) := fun y hy => by
      simp only [List.mem_map] at hy; rcases hy with ⟨x, hx, rfl⟩
      exact hposF (g.feeRate x) (List.mem_map.mpr ⟨x, List.mem_flatten.mpr ⟨c, hc, hx⟩, rfl⟩)
    exact allPos_sum_pos _ hcPos (by simp [hopt.nonempty c hc])
  have hsumOpt : sumFeeFrac optFrs = sumFeeFrac (other.map g.feeRate) := by
    have hflatSum : ∀ cs : List (List Nat), sumFeeFrac (cs.map (fun c => sumFeeFrac (c.map g.feeRate))) =
        sumFeeFrac (cs.flatten.map g.feeRate) := by
      intro cs
      induction cs with
      | nil => simp [sumFeeFrac]
      | cons c rest ih =>
        simp only [List.map_cons, sumFeeFrac, List.flatten_cons, List.map_append, sumFeeFrac_append, ih]
    rw [hflatSum chunks]
    exact sumFeeFrac_perm ((hopt.perm.trans hpermO.symm).map g.feeRate)
  have hrawLe : ∀ x d (hd : 0 < d), 0 ≤ x →
      QVal.le (evalDiagram (other.map g.feeRate) hposO x d hd) (evalDiagram optFrs hposOpt x d hd) := by
    intro x d hd hx
    by_cases hxS : x ≤ (sumFeeFrac optFrs).size * d
    · obtain ⟨p, q, hq, hexact⟩ := evalDiagram_monotone_legendre_exact optFrs hposOpt hopt.monotone x d hd hx hxS
      have hpreLe : ∀ (pre suf : List Nat), other = pre ++ suf →
          (sumFeeFrac (pre.map g.feeRate)).fee * q - p * (sumFeeFrac (pre.map g.feeRate)).size ≤
            legendreExcess optFrs p q := by
        intro pre suf hsplit
        have hndPre : pre.Nodup := by rw [hsplit] at hndO; exact (List.nodup_append.mp hndO).1
        have hsubPre : ∀ y ∈ pre, y ∈ chunks.flatten := fun y hy =>
          hopt.perm.symm.subset (hpermO.subset (by rw [hsplit]; exact List.mem_append_left _ hy))
        have hclPre : ∀ y ∈ pre, ∀ a, maskHas (g.ancestors y) a = true → a ∈ pre := by
          intro y hy a ha
          obtain ⟨p1, p2, rfl⟩ := List.append_of_mem hy
          have hsp : other = p1 ++ y :: (p2 ++ suf) := by rw [hsplit]; simp [List.append_assoc]
          rcases htopoO p1 y (p2 ++ suf) hsp a ha with rfl | hap1
          · exact List.mem_append_right _ (List.mem_cons_self ..)
          · exact List.mem_append_left _ hap1
        exact optimal_prefix_legendre_le g chunks hndF hposF hopt.nonempty hopt.chunkOpt
          pre hndPre hsubPre hclPre p q hq
      have hsegLe : ∀ (pre suf : List Nat) (hSuf : AllPos (suf.map g.feeRate)),
          other = pre ++ suf →
          (sumFeeFrac (pre.map g.feeRate)).size * d ≤ x →
          let v := evalDiagramFrom (suf.map g.feeRate) hSuf (sumFeeFrac (pre.map g.feeRate)) x d hd
          v.num * q * d - p * x * v.den ≤ legendreExcess optFrs p q * d * v.den := by
        intro pre suf
        induction suf generalizing pre with
        | nil =>
          intro _ hsplit hge
          have hszEq : (sumFeeFrac optFrs).size = (sumFeeFrac (pre.map g.feeRate)).size := by
            rw [hsumOpt, hsplit, List.append_nil]
          have hxeq : x = (sumFeeFrac (pre.map g.feeRate)).size * d := by
            rw [hszEq] at hxS; omega
          simp only [List.map_nil, evalDiagramFrom]
          have hp := hpreLe pre [] hsplit
          rw [hxeq]
          have e1 : (sumFeeFrac (pre.map g.feeRate)).fee * q * d - p * ((sumFeeFrac (pre.map g.feeRate)).size * d) * 1 =
              ((sumFeeFrac (pre.map g.feeRate)).fee * q - p * (sumFeeFrac (pre.map g.feeRate)).size) * d := by
            rw [Int.mul_one, Int.sub_mul, ← Int.mul_assoc p]
          rw [e1, Int.mul_one]
          exact Int.mul_le_mul_of_nonneg_right hp (Int.le_of_lt hd)
        | cons y ys ih =>
          intro hSuf hsplit hge
          have hyPos : 0 < (g.feeRate y).size := hSuf (g.feeRate y) (by simp)
          have hysPos : AllPos (ys.map g.feeRate) := fun f hf => hSuf f (by simp [hf])
          simp only [List.map_cons, evalDiagramFrom]
          by_cases hle : x ≤ ((sumFeeFrac (pre.map g.feeRate)).size + (g.feeRate y).size) * d
          · simp only [hle, ↓reduceIte]
            have hp0 := hpreLe pre (y :: ys) hsplit
            have hp1 := hpreLe (pre ++ [y]) ys (by rw [hsplit]; simp [List.append_assoc])
            rw [List.map_append, sumFeeFrac_append] at hp1
            simp only [List.map_cons, List.map_nil, sumFeeFrac, FeeFrac.empty, FeeFrac.add, Int.add_zero] at hp1
            let P := sumFeeFrac (pre.map g.feeRate)
            let c := g.feeRate y
            let M := legendreExcess optFrs p q
            have h0 : P.fee * q - p * P.size ≤ M := hp0
            have h1 : (P.fee + c.fee) * q - p * (P.size + c.size) ≤ M := hp1
            have hdx0 : 0 ≤ x - P.size * d := by
              change 0 ≤ x - (sumFeeFrac (pre.map g.feeRate)).size * d; omega
            have hdx1 : 0 ≤ c.size * d - (x - P.size * d) := by
              change 0 ≤ (g.feeRate y).size * d - (x - (sumFeeFrac (pre.map g.feeRate)).size * d)
              rw [Int.add_mul] at hle; omega
            have hconv : (c.size * d - (x - P.size * d)) * (P.fee * q - p * P.size) +
                (x - P.size * d) * ((P.fee + c.fee) * q - p * (P.size + c.size)) ≤
                c.size * d * M := by
              have ha := Int.mul_le_mul_of_nonneg_left h0 hdx1
              have hb := Int.mul_le_mul_of_nonneg_left h1 hdx0
              have hsumW : (c.size * d - (x - P.size * d)) * M + (x - P.size * d) * M = c.size * d * M := by
                rw [← Int.add_mul]; congr 1; omega
              omega
            have hnumEq : (P.fee * c.size - c.fee * P.size) * d + c.fee * x =
                P.fee * (c.size * d) + c.fee * (x - P.size * d) := by
              rw [Int.sub_mul, Int.mul_sub, Int.mul_assoc P.fee c.size d, Int.mul_assoc c.fee P.size d]
              omega
            have hidentL : ((P.fee * c.size - c.fee * P.size) * d + c.fee * x) * q * d - p * x * (c.size * d) =
                d * ((c.size * d - (x - P.size * d)) * (P.fee * q - p * P.size) +
                  (x - P.size * d) * ((P.fee + c.fee) * q - p * (P.size + c.size))) := by
              rw [hnumEq]
              have e0 : (c.size * d - (x - P.size * d)) * (P.fee * q - p * P.size) +
                  (x - P.size * d) * ((P.fee + c.fee) * q - p * (P.size + c.size)) =
                  c.size * d * (P.fee * q - p * P.size) + (x - P.size * d) * (c.fee * q - p * c.size) := by
                rw [Int.sub_mul (c.size * d) (x - P.size * d) (P.fee * q - p * P.size)]
                rw [Int.add_mul P.fee c.fee q, Int.mul_add p P.size c.size]
                rw [Int.mul_sub (x - P.size * d) (P.fee * q) (p * P.size)]
                rw [Int.mul_sub (x - P.size * d) (P.fee * q + c.fee * q) (p * P.size + p * c.size)]
                rw [Int.mul_add (x - P.size * d) (P.fee * q) (c.fee * q)]
                rw [Int.mul_add (x - P.size * d) (p * P.size) (p * c.size)]
                rw [Int.mul_sub (x - P.size * d) (c.fee * q) (p * c.size)]
                omega
              rw [e0]
              have e1 : (P.fee * (c.size * d) + c.fee * (x - P.size * d)) * q * d =
                  d * (c.size * d * (P.fee * q) + (x - P.size * d) * (c.fee * q)) := by
                rw [Int.add_mul, Int.add_mul, Int.mul_add]
                congr 1
                · rw [Int.mul_assoc P.fee (c.size * d) q, Int.mul_comm (c.size * d) q]
                  rw [← Int.mul_assoc P.fee q (c.size * d), Int.mul_comm (P.fee * q) (c.size * d), Int.mul_comm _ d]
                · rw [Int.mul_assoc c.fee (x - P.size * d) q, Int.mul_comm (x - P.size * d) q]
                  rw [← Int.mul_assoc c.fee q (x - P.size * d), Int.mul_comm (c.fee * q) (x - P.size * d), Int.mul_comm _ d]
              have e2 : p * x * (c.size * d) =
                  d * (c.size * d * (p * P.size) + (x - P.size * d) * (p * c.size)) := by
                have hxsp : x = P.size * d + (x - P.size * d) := by omega
                conv => lhs; rw [hxsp]
                rw [Int.mul_add, Int.add_mul, Int.mul_add]
                congr 1
                · rw [← Int.mul_assoc p P.size d, Int.mul_assoc (p * P.size) d (c.size * d)]
                  rw [Int.mul_comm d (c.size * d), ← Int.mul_assoc (p * P.size) (c.size * d) d]
                  rw [Int.mul_comm (p * P.size) (c.size * d), Int.mul_comm _ d]
                · rw [Int.mul_assoc p (x - P.size * d) (c.size * d)]
                  rw [Int.mul_comm (x - P.size * d) (c.size * d), ← Int.mul_assoc p (c.size * d) (x - P.size * d)]
                  rw [← Int.mul_assoc p c.size d, Int.mul_assoc (p * c.size) d (x - P.size * d)]
                  rw [Int.mul_comm d (x - P.size * d), ← Int.mul_assoc (p * c.size) (x - P.size * d) d]
                  rw [Int.mul_comm (p * c.size) (x - P.size * d), Int.mul_comm _ d]
              rw [e1, e2, ← Int.mul_sub]
              congr 1
              rw [Int.mul_sub, Int.mul_sub]; omega
            have hidentR : M * d * (c.size * d) = d * (c.size * d * M) := by
              rw [Int.mul_assoc M d (c.size * d), Int.mul_comm d (c.size * d)]
              rw [← Int.mul_assoc M (c.size * d) d, Int.mul_comm M (c.size * d), Int.mul_comm _ d]
            change ((P.fee * c.size - c.fee * P.size) * d + c.fee * x) * q * d - p * x * (c.size * d) ≤ M * d * (c.size * d)
            rw [hidentL, hidentR]
            exact Int.mul_le_mul_of_nonneg_left hconv (Int.le_of_lt hd)
          · simp only [hle, ↓reduceIte]
            have haddEq : FeeFrac.add (sumFeeFrac (pre.map g.feeRate)) (g.feeRate y) =
                sumFeeFrac ((pre ++ [y]).map g.feeRate) := by
              rw [List.map_append, sumFeeFrac_append]
              simp only [List.map_cons, List.map_nil, sumFeeFrac, FeeFrac.empty, FeeFrac.add, Int.add_zero]
            have hge' : (sumFeeFrac ((pre ++ [y]).map g.feeRate)).size * d ≤ x := by
              rw [← haddEq]; simp only [FeeFrac.add]; omega
            have hrec := ih (pre ++ [y]) (fun f hf => hSuf f (by simp [hf])) (by rw [hsplit]; simp [List.append_assoc]) hge'
            simpa only [haddEq] using hrec
      have hup := hsegLe [] other hposO rfl (by simp [sumFeeFrac, FeeFrac.empty]; exact hx)
      unfold evalDiagram
      simp only [List.map_nil, sumFeeFrac, FeeFrac.empty] at hup
      let v1 := evalDiagramFrom (other.map g.feeRate) hposO FeeFrac.empty x d hd
      let v2 := evalDiagram optFrs hposOpt x d hd
      change v1.num * v2.den ≤ v2.num * v1.den
      change v1.num * q * d - p * x * v1.den ≤ legendreExcess optFrs p q * d * v1.den at hup
      change v2.num * q * d - p * x * v2.den = legendreExcess optFrs p q * d * v2.den at hexact
      have hmul1 : (v1.num * q * d - p * x * v1.den) * v2.den ≤
          (legendreExcess optFrs p q * d * v1.den) * v2.den :=
        Int.mul_le_mul_of_nonneg_right hup (Int.le_of_lt v2.hden)
      have hmul2 : (legendreExcess optFrs p q * d * v1.den) * v2.den =
          (v2.num * q * d - p * x * v2.den) * v1.den := by
        rw [hexact]
        rw [Int.mul_assoc _ v1.den v2.den, Int.mul_comm v1.den v2.den, ← Int.mul_assoc]
      have hcomb : (v1.num * q * d - p * x * v1.den) * v2.den ≤ (v2.num * q * d - p * x * v2.den) * v1.den := by
        rw [← hmul2]; exact hmul1
      rw [Int.sub_mul, Int.sub_mul] at hcomb
      have hcancelP : p * x * v1.den * v2.den = p * x * v2.den * v1.den := by
        rw [Int.mul_assoc (p * x) v1.den v2.den, Int.mul_comm v1.den v2.den, ← Int.mul_assoc]
      have hqd : v1.num * v2.den * (q * d) ≤ v2.num * v1.den * (q * d) := by
        have e1 : v1.num * q * d * v2.den = v1.num * v2.den * (q * d) := by
          rw [Int.mul_assoc v1.num q d, Int.mul_assoc v1.num (q * d) v2.den, Int.mul_comm (q * d) v2.den, ← Int.mul_assoc]
        have e2 : v2.num * q * d * v1.den = v2.num * v1.den * (q * d) := by
          rw [Int.mul_assoc v2.num q d, Int.mul_assoc v2.num (q * d) v1.den, Int.mul_comm (q * d) v1.den, ← Int.mul_assoc]
        rw [e1, e2] at hcomb; omega
      exact int_mul_le_of_pos (Int.mul_pos hq hd) hqd
    · have hge2 : (FeeFrac.empty.size + (sumFeeFrac optFrs).size) * d ≤ x := by simp [FeeFrac.empty]; omega
      have hge1 : (FeeFrac.empty.size + (sumFeeFrac (other.map g.feeRate)).size) * d ≤ x := by rw [← hsumOpt]; exact hge2
      have e1 := evalDiagramFrom_after_end (other.map g.feeRate) hposO FeeFrac.empty x d hd hge1
      have e2 := evalDiagramFrom_after_end optFrs hposOpt FeeFrac.empty x d hd hge2
      unfold evalDiagram
      apply QVal.le_of_eqv_left e1
      apply QVal.le_of_eqv_right e2
      rw [hsumOpt]; unfold QVal.le; omega
  have hchO := chunkLinearization_allPos g other hposO
  rw [compareChunks_isGe_iff optFrs (chunkLinearization g other) hposOpt hchO]
  exact evalDiagram_chunkList_le_of_concave (other.map g.feeRate) optFrs hposO hposOpt hopt.monotone hsumOpt.symm hrawLe

theorem optimal_chunks_no_strict_dominator (g : DepGraph) (chunks : List (List Nat))
    (hposG : ∀ i, maskHas g.used i = true → 0 < (g.feeRate i).size)
    (hndUsed : g.positionsList.Nodup)
    (hmemUsed : ∀ i, i ∈ g.positionsList ↔ maskHas g.used i = true)
    (hopt : LinearizationOptimalChunks g chunks)
    (other : List Nat) (hpermO : other.Perm g.positionsList)
    (htopoO : ∀ pre x suf, other = pre ++ x :: suf → ∀ a, maskHas (g.ancestors x) a = true → a = x ∨ a ∈ pre) :
    compareChunks (chunkLinearization g other) (chunks.map (fun c => sumFeeFrac (c.map g.feeRate))) ≠ .gt := by
  have hdom := optimal_chunks_dominate_all_topo g chunks hposG hndUsed hmemUsed hopt other hpermO htopoO
  have hposOpt : AllPos (chunks.map (fun c => sumFeeFrac (c.map g.feeRate))) := by
    intro f hf
    simp only [List.mem_map] at hf
    rcases hf with ⟨c, hc, rfl⟩
    exact allPos_sum_pos _ (fun y hy => by
      simp only [List.mem_map] at hy; rcases hy with ⟨x, hx, rfl⟩
      exact hposG x ((hmemUsed x).mp (hopt.perm.subset (List.mem_flatten.mpr ⟨c, hc, hx⟩))))
      (by simp [hopt.nonempty c hc])
  have hposO : AllPos (other.map g.feeRate) := by
    intro f hf; simp only [List.mem_map] at hf; rcases hf with ⟨x, hx, rfl⟩
    exact hposG x ((hmemUsed x).mp (hpermO.subset hx))
  have hflip := compareChunks_flip (chunkLinearization g other) (chunks.map (fun c => sumFeeFrac (c.map g.feeRate)))
    (chunkLinearization_allPos g other hposO) hposOpt
  intro hgt
  rw [hgt] at hflip
  cases hc : compareChunks (chunks.map (fun c => sumFeeFrac (c.map g.feeRate))) (chunkLinearization g other) <;>
    rw [hc] at hflip hdom <;> simp [PartOrd.flip, PartOrd.isGe] at hflip hdom

inductive BipartiteTree where
  | node : Bool → List BipartiteTree → BipartiteTree

def BipartiteTree.isValid : BipartiteTree → Prop
  | .node side children =>
    ∀ c ∈ children, (match c with | .node s' _ => s' ≠ side) ∧ c.isValid

def BipartiteTree.countQ : BipartiteTree → Nat
  | .node side children =>
    (if side then 0 else 1) + (children.map BipartiteTree.countQ).sum

def BipartiteTree.outEdgesFromRoot : BipartiteTree → Nat
  | .node side children =>
    (children.map (fun c => (if side then 1 else 0) + c.outEdgesFromRoot)).sum

theorem list_sum_map_add {α : Type} (xs : List α) (f g : α → Nat) :
    (xs.map (fun x => f x + g x)).sum = (xs.map f).sum + (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons x rest ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    omega

def BipartiteTree.rootSide : BipartiteTree → Bool
  | .node side _ => side

theorem bipartiteTree_outEdges_eq (t : BipartiteTree) (hv : t.isValid) :
    t.outEdgesFromRoot + (if t.rootSide then 0 else 1) = t.countQ := by
  match t with
  | .node side children =>
    unfold BipartiteTree.isValid at hv
    have ihAll : ∀ c ∈ children, c.outEdgesFromRoot + (if c.rootSide then 0 else 1) = c.countQ :=
      fun c hc => bipartiteTree_outEdges_eq c (hv c hc).2
    cases side
    · simp only [BipartiteTree.outEdgesFromRoot, BipartiteTree.countQ, BipartiteTree.rootSide,
        Bool.false_eq_true, ↓reduceIte]
      have hchildEq : children.map (fun c => 0 + c.outEdgesFromRoot) = children.map BipartiteTree.countQ := by
        apply List.map_congr_left
        intro c hc
        have hvc := (hv c hc).1
        have hih := ihAll c hc
        cases c with
        | node s' cs' =>
          cases s'
          · simp at hvc
          · simp only [BipartiteTree.rootSide, ↓reduceIte, Nat.add_zero] at hih
            simp only [Nat.zero_add]; exact hih
      rw [hchildEq]
      omega
    · simp only [BipartiteTree.outEdgesFromRoot, BipartiteTree.countQ, BipartiteTree.rootSide,
        ↓reduceIte, Nat.zero_add, Nat.add_zero]
      have hchildEq : children.map (fun c => 1 + c.outEdgesFromRoot) = children.map BipartiteTree.countQ := by
        apply List.map_congr_left
        intro c hc
        have hvc := (hv c hc).1
        have hih := ihAll c hc
        cases c with
        | node s' cs' =>
          cases s'
          · simp only [BipartiteTree.rootSide, Bool.false_eq_true, ↓reduceIte] at hih
            omega
          · simp at hvc
      rw [hchildEq]

def feeFracScale (n : Nat) (f : FeeFrac) : FeeFrac :=
  ⟨Int.ofNat n * f.fee, Int.ofNat n * f.size⟩

theorem sumFeeFrac_map_count_identity (g : DepGraph) (C P : List Nat)
    (edges : List (Nat × Nat)) (topOf : Nat × Nat → List Nat) (b : Nat)
    (hndC : C.Nodup) (hndP : P.Nodup) (hPsub : ∀ x ∈ P, x ∈ C)
    (hTopNodup : ∀ e ∈ edges, (topOf e).Nodup)
    (hTopSub : ∀ e ∈ edges, ∀ x ∈ topOf e, x ∈ C)
    (hcount : ∀ x ∈ C,
      (edges.filter (fun e => decide (x ∈ topOf e))).length = (b - 1) + (if x ∈ P then 1 else 0)) :
    sumFeeFrac (edges.map (fun e => sumFeeFrac ((topOf e).map g.feeRate))) =
      FeeFrac.add (feeFracScale (b - 1) (sumFeeFrac (C.map g.feeRate))) (sumFeeFrac (P.map g.feeRate)) := by
  have hsumExpand : ∀ (xs : List Nat), xs.Nodup → (∀ x ∈ xs, x ∈ C) →
      sumFeeFrac (xs.map g.feeRate) =
        sumFeeFrac (C.map (fun x => if x ∈ xs then g.feeRate x else FeeFrac.empty)) := by
    intro xs hndX hsubX
    suffices hf : ∀ (ys : List Nat), ys.Nodup →
        sumFeeFrac ((xs.filter (fun x => decide (x ∈ ys))).map g.feeRate) =
          sumFeeFrac (ys.map (fun x => if x ∈ xs then g.feeRate x else FeeFrac.empty)) by
      have hEq : xs.filter (fun x => decide (x ∈ C)) = xs :=
        List.filter_eq_self.mpr (fun x hx => decide_eq_true (hsubX x hx))
      have h1 := hf C hndC
      rwa [hEq] at h1
    intro ys
    induction ys with
    | nil =>
      intro _
      have hnil : xs.filter (fun x => decide (x ∈ ([] : List Nat))) = [] := by
        simp
      rw [hnil]; simp [sumFeeFrac]
    | cons y rest ihy =>
      intro hndY
      rw [List.nodup_cons] at hndY
      rcases hndY with ⟨hynot, hndR⟩
      simp only [List.map_cons, sumFeeFrac]
      rw [← ihy hndR]
      by_cases hyx : y ∈ xs
      · simp only [hyx, ↓reduceIte]
        have hperm : (xs.filter (fun x => decide (x ∈ y :: rest))).Perm
            (y :: xs.filter (fun x => decide (x ∈ rest))) := by
          have hmemF : y ∈ xs.filter (fun x => decide (x ∈ y :: rest)) :=
            List.mem_filter.mpr ⟨hyx, decide_eq_true (List.mem_cons_self ..)⟩
          have herase : ∀ (l : List Nat), l.Nodup → y ∈ l →
              (l.filter (fun x => decide (x ∈ y :: rest))).erase y =
                l.filter (fun x => decide (x ∈ rest)) := by
            intro l
            induction l with
            | nil => intro _ hm; simp at hm
            | cons z zs ihz =>
              intro hndL hm
              rw [List.nodup_cons] at hndL
              by_cases hzy : z = y
              · subst hzy
                simp only [List.filter_cons, List.mem_cons_self, decide_true, ↓reduceIte,
                  List.erase_cons_head, hynot, decide_false, Bool.false_eq_true]
                apply List.filter_congr
                intro w hw
                have hne : w ≠ z := fun heq => hndL.1 (heq ▸ hw)
                simp [List.mem_cons, hne]
              · have hyzs : y ∈ zs := by
                  simp only [List.mem_cons] at hm
                  rcases hm with rfl | hz'
                  · exact absurd rfl hzy
                  · exact hz'
                have hmemEq : (z ∈ y :: rest) ↔ (z ∈ rest) := by simp [List.mem_cons, hzy]
                by_cases hzr : z ∈ rest
                · have hzyr : z ∈ y :: rest := hmemEq.mpr hzr
                  simp only [List.filter_cons, hzyr, hzr, decide_true, ↓reduceIte]
                  have hneB : (z == y) = false := beq_false_of_ne hzy
                  rw [List.erase_cons_tail (by simp [hneB])]
                  congr 1
                  exact ihz hndL.2 hyzs
                · have hzyr : z ∉ y :: rest := fun h => hzr (hmemEq.mp h)
                  simp only [List.filter_cons, hzyr, hzr, decide_false, Bool.false_eq_true, ↓reduceIte]
                  exact ihz hndL.2 hyzs
          rw [← herase xs hndX hyx]
          exact List.perm_cons_erase hmemF
        rw [sumFeeFrac_perm (hperm.map g.feeRate)]
        rfl
      · simp only [hyx, ↓reduceIte, FeeFrac.empty, FeeFrac.add, Int.zero_add]
        have hEqF : xs.filter (fun x => decide (x ∈ y :: rest)) = xs.filter (fun x => decide (x ∈ rest)) := by
          apply List.filter_congr
          intro w hw
          have hne : w ≠ y := fun heq => hyx (heq ▸ hw)
          simp [List.mem_cons, hne]
        rw [hEqF]
  have hsumAdd : ∀ (ys : List Nat) (f1 f2 : Nat → FeeFrac),
      sumFeeFrac (ys.map (fun x => FeeFrac.add (f1 x) (f2 x))) =
        FeeFrac.add (sumFeeFrac (ys.map f1)) (sumFeeFrac (ys.map f2)) := by
    intro ys f1 f2
    induction ys with
    | nil => simp [sumFeeFrac, FeeFrac.empty, FeeFrac.add]
    | cons y rest ih =>
      simp only [List.map_cons, sumFeeFrac]
      rw [ih]
      simp only [FeeFrac.add]
      congr 1 <;> omega
  have hlhs : sumFeeFrac (edges.map (fun e => sumFeeFrac ((topOf e).map g.feeRate))) =
      sumFeeFrac (C.map (fun x => feeFracScale (edges.filter (fun e => decide (x ∈ topOf e))).length (g.feeRate x))) := by
    suffices hf : ∀ (es : List (Nat × Nat)),
        (∀ e ∈ es, (topOf e).Nodup) → (∀ e ∈ es, ∀ x ∈ topOf e, x ∈ C) →
        sumFeeFrac (es.map (fun e => sumFeeFrac ((topOf e).map g.feeRate))) =
          sumFeeFrac (C.map (fun x => feeFracScale (es.filter (fun e => decide (x ∈ topOf e))).length (g.feeRate x))) by
      exact hf edges hTopNodup hTopSub
    intro es
    induction es with
    | nil =>
      intro _ _
      simp only [List.map_nil, sumFeeFrac, List.filter_nil, List.length_nil]
      have hzero : ∀ ys : List Nat, FeeFrac.empty = sumFeeFrac (ys.map (fun x => feeFracScale 0 (g.feeRate x))) := by
        intro ys
        induction ys with
        | nil => rfl
        | cons y rest ih =>
          simp only [List.map_cons, sumFeeFrac]
          rw [← ih]
          simp [feeFracScale, FeeFrac.add, FeeFrac.empty]
      exact hzero C
    | cons e rest ihe =>
      intro hndE hsubE
      simp only [List.map_cons, sumFeeFrac]
      rw [hsumExpand (topOf e) (hndE e (List.mem_cons_self ..)) (hsubE e (List.mem_cons_self ..))]
      rw [ihe (fun e' he' => hndE e' (List.mem_cons_of_mem e he')) (fun e' he' => hsubE e' (List.mem_cons_of_mem e he'))]
      rw [← hsumAdd]
      congr 1
      apply List.map_congr_left
      intro x _
      by_cases hx : x ∈ topOf e
      · simp only [hx, ↓reduceIte, List.filter_cons, decide_true, List.length_cons, feeFracScale, FeeFrac.add]
        have hnat : ∀ (n : Nat) (v : Int), v + Int.ofNat n * v = Int.ofNat (n + 1) * v := by
          intro n v
          have h1 : Int.ofNat (n + 1) = Int.ofNat n + 1 := rfl
          rw [h1, Int.add_mul, Int.one_mul]; omega
        congr 1 <;> exact hnat _ _
      · simp only [hx, ↓reduceIte, List.filter_cons, decide_false, Bool.false_eq_true, feeFracScale, FeeFrac.empty, FeeFrac.add]
        congr 1 <;> omega
  have hrhsScale : ∀ (ys : List Nat) (k : Nat),
      sumFeeFrac (ys.map (fun x => feeFracScale k (g.feeRate x))) =
        feeFracScale k (sumFeeFrac (ys.map g.feeRate)) := by
    intro ys k
    induction ys with
    | nil => simp [sumFeeFrac, feeFracScale, FeeFrac.empty]
    | cons y rest ih =>
      simp only [List.map_cons, sumFeeFrac]
      rw [ih]
      simp only [feeFracScale, FeeFrac.add]
      rw [Int.mul_add, Int.mul_add]
  rw [hlhs, hsumExpand P hndP hPsub, ← hrhsScale C (b - 1), ← hsumAdd]
  congr 1
  apply List.map_congr_left
  intro x hx
  rw [hcount x hx]
  by_cases hxP : x ∈ P
  · simp only [hxP, ↓reduceIte, feeFracScale, FeeFrac.add]
    have hnat : ∀ (n : Nat) (v : Int), Int.ofNat (n + 1) * v = Int.ofNat n * v + v := by
      intro n v
      have h1 : Int.ofNat (n + 1) = Int.ofNat n + 1 := rfl
      rw [h1, Int.add_mul, Int.one_mul]
    congr 1 <;> exact hnat _ _
  · simp only [hxP, ↓reduceIte, Nat.add_zero, feeFracScale, FeeFrac.empty, FeeFrac.add]
    congr 1 <;> omega

theorem sflTreeOptimal_implies_chunkOptimal (g : DepGraph) (C P : List Nat)
    (edges : List (Nat × Nat)) (topOf : Nat × Nat → List Nat) (b : Nat)
    (hndC : C.Nodup) (hndP : P.Nodup) (hPsub : ∀ x ∈ P, x ∈ C)
    (hTopNodup : ∀ e ∈ edges, (topOf e).Nodup)
    (hTopSub : ∀ e ∈ edges, ∀ x ∈ topOf e, x ∈ C)
    (hcount : ∀ x ∈ C,
      (edges.filter (fun e => decide (x ∈ topOf e))).length = (b - 1) + (if x ∈ P then 1 else 0))
    (hEdgeOpt : ∀ e ∈ edges,
      feeRateLe (sumFeeFrac ((topOf e).map g.feeRate)) (sumFeeFrac (C.map g.feeRate)) = true) :
    feeRateLe (sumFeeFrac (P.map g.feeRate)) (sumFeeFrac (C.map g.feeRate)) = true := by
  have hid := sumFeeFrac_map_count_identity g C P edges topOf b hndC hndP hPsub hTopNodup hTopSub hcount
  have hsumLe : (sumFeeFrac (edges.map (fun e => sumFeeFrac ((topOf e).map g.feeRate)))).fee * (sumFeeFrac (C.map g.feeRate)).size ≤
      (sumFeeFrac (C.map g.feeRate)).fee * (sumFeeFrac (edges.map (fun e => sumFeeFrac ((topOf e).map g.feeRate)))).size := by
    clear hid hcount hTopNodup hTopSub
    induction edges with
    | nil => simp [sumFeeFrac, FeeFrac.empty]
    | cons e rest ih =>
      have he := hEdgeOpt e (List.mem_cons_self ..)
      unfold feeRateLe at he
      have hei := of_decide_eq_true he
      have hr := ih (fun e' he' => hEdgeOpt e' (List.mem_cons_of_mem e he'))
      simp only [List.map_cons, sumFeeFrac, FeeFrac.add]
      rw [Int.add_mul, Int.mul_add]
      omega
  rw [hid] at hsumLe
  simp only [FeeFrac.add, feeFracScale] at hsumLe
  rw [Int.add_mul, Int.mul_add] at hsumLe
  have hcancel : (Int.ofNat (b - 1) * (sumFeeFrac (C.map g.feeRate)).fee) * (sumFeeFrac (C.map g.feeRate)).size =
      (sumFeeFrac (C.map g.feeRate)).fee * (Int.ofNat (b - 1) * (sumFeeFrac (C.map g.feeRate)).size) := by
    rw [Int.mul_assoc, Int.mul_comm (sumFeeFrac (C.map g.feeRate)).fee (Int.ofNat (b - 1) * (sumFeeFrac (C.map g.feeRate)).size)]
    rw [Int.mul_assoc, Int.mul_comm (sumFeeFrac (C.map g.feeRate)).size (sumFeeFrac (C.map g.feeRate)).fee]
  unfold feeRateLe
  simp only [decide_eq_true_eq]
  omega

theorem optimal_chunks_unique_diagram (g : DepGraph) (c1 c2 : List (List Nat))
    (hposG : ∀ i, maskHas g.used i = true → 0 < (g.feeRate i).size)
    (hndUsed : g.positionsList.Nodup)
    (hmemUsed : ∀ i, i ∈ g.positionsList ↔ maskHas g.used i = true)
    (hopt1 : LinearizationOptimalChunks g c1)
    (hopt2 : LinearizationOptimalChunks g c2)
    (htopo1 : ∀ pre x suf, c1.flatten = pre ++ x :: suf → ∀ a, maskHas (g.ancestors x) a = true → a = x ∨ a ∈ pre)
    (htopo2 : ∀ pre x suf, c2.flatten = pre ++ x :: suf → ∀ a, maskHas (g.ancestors x) a = true → a = x ∨ a ∈ pre)
    (hch1 : chunkLinearization g c1.flatten = c1.map (fun c => sumFeeFrac (c.map g.feeRate)))
    (hch2 : chunkLinearization g c2.flatten = c2.map (fun c => sumFeeFrac (c.map g.feeRate))) :
    compareChunks (c1.map (fun c => sumFeeFrac (c.map g.feeRate)))
      (c2.map (fun c => sumFeeFrac (c.map g.feeRate))) = .eq := by
  have h12 := optimal_chunks_dominate_all_topo g c1 hposG hndUsed hmemUsed hopt1 c2.flatten hopt2.perm htopo2
  have h21 := optimal_chunks_dominate_all_topo g c2 hposG hndUsed hmemUsed hopt2 c1.flatten hopt1.perm htopo1
  rw [hch2] at h12
  rw [hch1] at h21
  have hp1 : AllPos (c1.map (fun c => sumFeeFrac (c.map g.feeRate))) := fun f hf => by
    simp only [List.mem_map] at hf; rcases hf with ⟨c, hc, rfl⟩
    exact allPos_sum_pos _ (fun y hy => by
      simp only [List.mem_map] at hy; rcases hy with ⟨x, hx, rfl⟩
      exact hposG x ((hmemUsed x).mp (hopt1.perm.subset (List.mem_flatten.mpr ⟨c, hc, hx⟩))))
      (by simp [hopt1.nonempty c hc])
  have hp2 : AllPos (c2.map (fun c => sumFeeFrac (c.map g.feeRate))) := fun f hf => by
    simp only [List.mem_map] at hf; rcases hf with ⟨c, hc, rfl⟩
    exact allPos_sum_pos _ (fun y hy => by
      simp only [List.mem_map] at hy; rcases hy with ⟨x, hx, rfl⟩
      exact hposG x ((hmemUsed x).mp (hopt2.perm.subset (List.mem_flatten.mpr ⟨c, hc, hx⟩))))
      (by simp [hopt2.nonempty c hc])
  exact compareChunks_antisym _ _ hp1 hp2 h12 h21

end ClusterLinearize
