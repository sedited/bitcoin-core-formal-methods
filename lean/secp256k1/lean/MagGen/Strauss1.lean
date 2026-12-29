import MagGen.StraussImpl
import MagGen.OddT
import MagGen.AllGej
import Ecmult.Correct

namespace MagGen

open Field Spec Modinv Group Scalar Ecmult Wnaf

theorem zpAux_prod (l : List Fe) : ∀ k i, zpAux l k i = ∏ m ∈ Finset.Ico (i + 1) (i + 1 + k), toF (l.getD m default)
  | 0, i => by simp [zpAux]
  | k + 1, i => by
    rw [zpAux, zpAux_prod l k (i + 1), show i + 1 + (k + 1) = i + 1 + 1 + k by ring]
    conv_rhs => rw [Finset.prod_eq_prod_Ico_succ_bot (show i + 1 < i + 1 + 1 + k by omega)]

theorem zp_prod (l : List Fe) (len i : ℕ) (h : i < len) :
    zp l len i = ∏ m ∈ Finset.Ico (i + 1) len, toF (l.getD m default) := by
  unfold zp
  rw [zpAux_prod, show i + 1 + (len - 1 - i) = len by omega]

theorem getD_append_lt {α : Type} [Inhabited α] (l1 l2 : List α) (m : ℕ) (h : m < l1.length) :
    (l1 ++ l2).getD m default = l1.getD m default := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem getD_append_ge {α : Type} [Inhabited α] (l1 l2 : List α) (m : ℕ) (h : l1.length ≤ m) :
    (l1 ++ l2).getD m default = l2.getD (m - l1.length) default := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_right h]

noncomputable def prodAll (l : List Fe) (n : ℕ) : F := ∏ m ∈ Finset.range n, toF (l.getD m default)

theorem zp_append_lo (l1 l2 : List Fe) (n2 : ℕ) (k : ℕ) (hk : k < l1.length) :
    zp (l1 ++ l2) (l1.length + n2) k = zp l1 l1.length k * prodAll l2 n2 := by
  rw [zp_prod _ _ _ (by omega), zp_prod _ _ _ hk, ← Finset.prod_Ico_consecutive _ (show k + 1 ≤ l1.length by omega)
    (show l1.length ≤ l1.length + n2 by omega)]
  congr 1
  · apply Finset.prod_congr rfl
    intro m hm
    rw [Finset.mem_Ico] at hm
    rw [getD_append_lt _ _ _ hm.2]
  · unfold prodAll
    rw [Finset.prod_Ico_eq_prod_range]
    apply Finset.prod_congr (by simp)
    intro m _
    rw [getD_append_ge _ _ _ (by omega), show l1.length + m - l1.length = m by omega]

theorem zp_append_hi (l1 l2 : List Fe) (n2 j : ℕ) (hj : j < n2) :
    zp (l1 ++ l2) (l1.length + n2) (l1.length + j) = zp l2 n2 j := by
  rw [zp_prod _ _ _ (by omega), zp_prod _ _ _ hj]
  rw [show l1.length + j + 1 = l1.length + (j + 1) by ring, ← Finset.map_add_left_Ico, Finset.prod_map]
  apply Finset.prod_congr rfl
  intro m _
  simp only [addLeftEmbedding_apply]
  rw [getD_append_ge _ _ _ (by omega), show l1.length + m - l1.length = m by omega]

theorem prodAll_eq (l : List Fe) (n : ℕ) (hn : 0 < n) : prodAll l n = toF (l.getD 0 default) * zp l n 0 := by
  unfold prodAll
  rw [zp_prod _ _ _ hn, Finset.range_eq_Ico, Finset.prod_eq_prod_Ico_succ_bot hn]

theorem zp_set0 (l : List Fe) (n i : ℕ) (v : Fe) (hi : i < n) : zp (l.set 0 v) n i = zp l n i := by
  rw [zp_prod _ _ _ hi, zp_prod _ _ _ hi]
  apply Finset.prod_congr rfl
  intro m hm
  rw [Finset.mem_Ico] at hm
  rw [getD_set_other _ _ _ _ (by omega)]

def ps0 : PointState := ⟨fun _ => 0, fun _ => 0, 0, 0⟩

structure PrepInv (a : List Gej) (na : List Sc) (np : ℕ) (st : PrepSt) (As : List (Pt 7)) : Prop where
  lp : st.pre.length = 8 * st.no
  la : st.aux.length = 8 * st.no
  lps : st.ps.length = st.no
  lA : As.length = st.no
  zv : Valid st.Z
  zm : st.Z.magnitude ≤ 1
  z0 : toF st.Z ≠ 0
  ok : ∀ k, k < 8 * st.no → GeOK (st.pre.getD k default) ∧ (st.pre.getD k default).infinity = 0
  zok : ∀ k, k < 8 * st.no → Valid (st.aux.getD k default) ∧ (st.aux.getD k default).magnitude ≤ 8
  pt : ∀ t j, t < st.no → j < 8 →
    ptJ 7 (toF (st.pre.getD (8 * t + j) default).x * zp st.aux (8 * st.no) (8 * t + j) ^ 2)
      (toF (st.pre.getD (8 * t + j) default).y * zp st.aux (8 * st.no) (8 * t + j) ^ 3) (toF st.Z) =
      (2 * j + 1) • As.getD t 0
  dig : ∀ t, t < st.no → DigOK 5 (st.ps.getD t ps0).wnaf_na_1 (st.ps.getD t ps0).bits_na_1 ∧
    DigOK 5 (st.ps.getD t ps0).wnaf_na_lam (st.ps.getD t ps0).bits_na_lam ∧
    (st.ps.getD t ps0).bits_na_1 ≤ st.bits ∧ (st.ps.getD t ps0).bits_na_lam ≤ st.bits
  ane : ∀ t, t < st.no → As.getD t 0 ≠ 0
  b0 : 0 ≤ st.bits
  b1 : st.bits ≤ 129
  sum : ((List.range np).map (fun i => sval (na.getD i scalar_zero) • toPtJ 7 (a[i]?.getD gejDefault))).sum =
    ((List.range st.no).map (fun t => wsum (st.ps.getD t ps0).wnaf_na_1 129 • As.getD t 0 +
      wsum (st.ps.getD t ps0).wnaf_na_lam 129 • (lambda • As.getD t 0))).sum

end MagGen
