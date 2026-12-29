import MagGen.Strauss2
import Ecmult.Beta

namespace MagGen

open Field Spec Modinv Group Scalar Ecmult Wnaf

theorem prep_loop_spec (chk : Bool) (a : List Gej) (na : List Sc) (hl : na.length = a.length)
    (hok : ∀ t (h : t < a.length), GejOK a[t]) (hon : ∀ t (h : t < a.length), JOn 7 a[t])
    (hn : ∀ t, t < a.length → sval (na.getD t scalar_zero) < N) :
    ∀ k np st As, np + k = a.length → PrepInv a na np st As →
      ∃ st' As', prep_loop chk a na k np st = some st' ∧ PrepInv a na a.length st' As' := by
  intro k
  induction k with
  | zero =>
    intro np st As h hI
    obtain rfl : np = a.length := by omega
    exact ⟨st, As, rfl, hI⟩
  | succ k ih =>
    intro np st As h hI
    have hnp : np < a.length := by omega
    simp only [prep_loop, hnp, ite_true]
    rw [lget_get a np hnp, obind, lget_get na np (by omega), obind]
    have hna : na[np] = na.getD np scalar_zero := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show np < na.length by omega)]
    rw [hna]
    obtain ⟨st', As', e, hI'⟩ := prep_point_spec chk a na np st As hI hnp (hok np hnp) (hon np hnp) (hn np hnp)
    rw [e, obind]
    exact ih (np + 1) st' As' (by omega) hI'

theorem prep_init (a : List Gej) (na : List Sc) (Z : Fe) (vz : Valid Z) (mz : Z.magnitude ≤ 1) (hz : toF Z ≠ 0) :
    PrepInv a na 0 ⟨0, Z, 0, [], [], []⟩ [] :=
  ⟨rfl, rfl, rfl, rfl, vz, mz, hz, fun k hk => absurd hk (by simp), fun k hk => absurd hk (by simp),
    fun t j ht => absurd ht (by simp), fun t ht => absurd ht (by simp), fun t ht => absurd ht (by simp), le_rfl,
    by show (0 : ℤ) ≤ 129; decide, by simp⟩

theorem beta_loop_n_spec (chk : Bool) (pre : List Ge) (len : ℕ) (hl : pre.length = len)
    (hp : ∀ k, k < len → GeOK (pre.getD k default)) :
    ∀ fuel j aux, j + fuel = len → aux.length = len → (∀ k, k < j → BetaOK pre aux k) →
      ∃ aux', beta_loop_n chk pre len fuel j aux = some aux' ∧ aux'.length = len ∧ ∀ k, k < len → BetaOK pre aux' k := by
  intro fuel
  induction fuel with
  | zero =>
    intro j aux hj hl' hk
    exact ⟨aux, rfl, hl', fun k hk' => hk k (by omega)⟩
  | succ f ih =>
    intro j aux hj hl' hk
    have hjl : j < len := by omega
    have hok := hp j hjl
    obtain ⟨x, ex, vx, mx, -, fx⟩ := fe_mul_F chk _ const_beta hok.x const_beta_valid (by have := hok.mx; omega)
      (by rw [show const_beta.magnitude = 1 from rfl]; decide)
    obtain ⟨aux', e', l', h'⟩ := ih (j + 1) (aux.set j x) (by omega) (by rw [List.length_set, hl']) (by
      intro k hk'
      by_cases e : k = j
      · subst e
        refine ⟨?_, ?_, ?_⟩ <;> rw [getD_set_eq' (by rw [hl']; exact hjl)]
        · exact vx
        · rw [mx]; decide
        · rw [fx, const_beta_F, mul_comm]
      · unfold BetaOK
        rw [getD_set_ne' e]
        exact hk k (by omega))
    refine ⟨aux', ?_, l', h'⟩
    rw [beta_loop_n, ite_eq_left hjl, lget_of pre j (by rw [hl]; exact hjl), obind, ex,
      obind, lset_of aux j x (by rw [hl']; exact hjl), obind, e']

theorem slice_getD {α : Type} [Inhabited α] (l : List α) (t j : ℕ) (hj : j < 8) :
    (slice8 l t).getD j default = l.getD (8 * t + j) default := by
  simp only [slice8, show TABLE_SIZE WINDOW_A = 8 from rfl, List.getD_eq_getElem?_getD, List.getElem?_take,
    List.getElem?_drop, hj, ite_true]

theorem slice_len {α : Type} (l : List α) (t n : ℕ) (hl : l.length = 8 * n) (ht : t < n) : (slice8 l t).length = 8 := by
  simp only [slice8, show TABLE_SIZE WINDOW_A = 8 from rfl, List.length_take, List.length_drop, hl]
  omega

theorem tabs_spec (chk : Bool) (a : List Gej) (na : List Sc) (st : PrepSt) (As : List (Pt 7))
    (hI : PrepInv a na a.length st As) :
    ∃ pre aux, (if st.no != 0 then ge_table_set_globalz chk st.pre st.aux else pure st.pre) = some pre ∧
      beta_loop_n chk pre (TABLE_SIZE WINDOW_A * st.no) (TABLE_SIZE WINDOW_A * st.no) 0 st.aux = some aux ∧
      pre.length = 8 * st.no ∧ aux.length = 8 * st.no ∧
      ∀ t, t < st.no → ATab (toF st.Z) hI.z0 (As.getD t 0) (slice8 pre t) (slice8 aux t) := by
  have T8 : TABLE_SIZE WINDOW_A = 8 := rfl
  by_cases hno : st.no = 0
  · refine ⟨st.pre, st.aux, by simp [hno], ?_, by rw [hI.lp], by rw [hI.la], fun t ht => absurd ht (by omega)⟩
    rw [T8, hno]; rfl
  have hlen : 0 < st.pre.length := by rw [hI.lp]; omega
  obtain ⟨out, eo, lo, ho⟩ := ge_table_set_globalz_spec chk (7 * toF st.Z ^ 6) st.pre st.aux hlen
    (by rw [hI.lp, hI.la]) (fun g hg => by
      obtain ⟨j, hj, rfl⟩ := mem_getD st.pre g hg
      exact (hI.ok j (by rw [← hI.lp]; exact hj)).1)
    (fun j hj => (hI.ok j (by rw [← hI.lp]; omega)).2) (fun j hj => hI.zok j (by rw [← hI.lp]; exact hj))
  rw [hI.lp] at ho lo
  have hm := globalz_mag eo
  have hook : ∀ k, k < 8 * st.no → GeOK (out.getD k default) := fun k hk => (ho k hk).1
  obtain ⟨aux', ea, la, hb⟩ := beta_loop_n_spec chk out (8 * st.no) lo hook (8 * st.no) 0 st.aux (by omega) hI.la
    (fun k hk => by omega)
  refine ⟨out, aux', by simp [hno, eo], by rw [T8]; exact ea, lo, la, fun t ht => ?_⟩
  have key : ∀ j, j < 8 → ptJ 7 (toF (out.getD (8 * t + j) default).x) (toF (out.getD (8 * t + j) default).y)
      (toF st.Z) = (2 * j + 1) • As.getD t 0 := by
    intro j hj
    obtain ⟨-, fx, fy, -⟩ := ho (8 * t + j) (by omega)
    rw [fx, fy]
    exact hI.pt t j ht hj
  have hne : ∀ j, j < 8 → (2 * j + 1) • As.getD t 0 ≠ 0 :=
    fun j hj => nsmul_ne_zero _ (hI.ane t ht) _ (by omega) (by unfold n; omega)
  have hinf : ∀ j, j < 8 → (out.getD (8 * t + j) default).infinity = 0 := fun j hj => by
    rw [(ho (8 * t + j) (by omega)).2.2.2]; exact (hI.ok _ (by omega)).2
  refine ⟨slice_len _ _ _ lo ht, slice_len _ _ _ la ht, fun j hj => ?_, fun j hj => ?_, fun j hj => ?_, fun j hj => ?_,
    fun j hj => ?_, fun j hj => ?_, fun j hj => ?_⟩ <;> rw [slice_getD _ _ _ hj]
  · exact hook _ (by omega)
  · exact hinf j hj
  · exact hm _ (by rw [lo]; omega)
  · intro _
    have o := (onJ_of_ptJ_ne (by rw [key j hj]; exact hne j hj)).2
    unfold OnJ at o ⊢
    rw [one_pow, mul_one]
    linear_combination o
  · rw [toPt_fin (hinf j hj), ← key j hj, psi_ptJ, div_self hI.z0]
  · exact ⟨(hb _ (by omega)).1, (hb _ (by omega)).2.1⟩
  · rw [slice_getD _ _ _ hj]; exact (hb _ (by omega)).2.2

end MagGen
