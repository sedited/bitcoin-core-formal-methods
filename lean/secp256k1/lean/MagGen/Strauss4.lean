import MagGen.Strauss3
import Ecmult.Final
import Ecmult.Correct

namespace MagGen

open Field Spec Modinv Group Scalar Ecmult Wnaf

noncomputable def tsum (st : PrepSt) (As : List (Pt 7)) (f : PointState → Pt 7 → Pt 7) (lo : ℕ) : Pt 7 :=
  ∑ t ∈ Finset.Ico lo st.no, f (st.ps.getD t ps0) (As.getD t 0)

def aterm (i : ℕ) (ps : PointState) (A : Pt 7) : Pt 7 := ps.wnaf_na_1 i • A + ps.wnaf_na_lam i • (lambda • A)

def asum (k : ℕ) (ps : PointState) (A : Pt 7) : Pt 7 := wsum ps.wnaf_na_1 k • A + wsum ps.wnaf_na_lam k • (lambda • A)

structure Tabs (st : PrepSt) (As : List (Pt 7)) (wg1 wg128 : ℕ → ℤ) (bg1 bg128 : ℤ) (hZ : toF st.Z ≠ 0) : Prop where
  zv : Valid st.Z
  zm : st.Z.magnitude ≤ 8
  tab : ∀ t, t < st.no → ATab (toF st.Z) hZ (As.getD t 0) (slice8 st.pre t) (slice8 st.aux t)
  dig : ∀ t, t < st.no → DigOK 5 (st.ps.getD t ps0).wnaf_na_1 (st.ps.getD t ps0).bits_na_1 ∧
    DigOK 5 (st.ps.getD t ps0).wnaf_na_lam (st.ps.getD t ps0).bits_na_lam
  g1 : DigOK 15 wg1 bg1
  g128 : DigOK 15 wg128 bg128

theorem tab_hyp (st : PrepSt) (As : List (Pt 7)) (wg1 wg128 : ℕ → ℤ) (bg1 bg128 : ℤ) (hZ : toF st.Z ≠ 0)
    (H : Tabs st As wg1 wg128 bg1 bg128 hZ) (t : ℕ) (ht : t < st.no) :
    LoopHyp (tab_ctx st t wg1 wg128 bg1 bg128) (As.getD t 0) hZ :=
  ⟨H.zv, H.zm, fun h => absurd h (Nat.one_ne_zero), fun _ => H.tab t ht, fun _ => (H.dig t ht).1,
    fun _ => (H.dig t ht).2, H.g1, H.g128⟩

theorem tab_ps (st : PrepSt) (np : ℕ) (wg1 wg128 : ℕ → ℤ) (bg1 bg128 : ℤ) :
    (tab_ctx st np wg1 wg128 bg1 bg128).ps = st.ps.getD np ps0 := rfl

theorem tab_no (st : PrepSt) (np : ℕ) (wg1 wg128 : ℕ → ℤ) (bg1 bg128 : ℤ) :
    0 < (tab_ctx st np wg1 wg128 bg1 bg128).no := Nat.one_pos

theorem pts_loop_spec (chk : Bool) (st : PrepSt) (As : List (Pt 7)) (wg1 wg128 : ℕ → ℤ) (bg1 bg128 : ℤ)
    (hZ : toF st.Z ≠ 0) (H : Tabs st As wg1 wg128 bg1 bg128 hZ) (i : ℕ) (hi : i < 129) :
    ∀ k np (r : Gej), np + k = st.no → GejOK r → JOn (7 * toF st.Z ^ 6) r →
      ∃ r', pts_loop chk st wg1 wg128 bg1 bg128 i k np r = some r' ∧ GejOK r' ∧ JOn (7 * toF st.Z ^ 6) r' ∧
        toPtJ (7 * toF st.Z ^ 6) r' = toPtJ (7 * toF st.Z ^ 6) r + psi 7 (toF st.Z) seven_ne hZ (tsum st As (aterm i) np) := by
  intro k
  induction k with
  | zero =>
    intro np r h hr hon
    refine ⟨r, rfl, hr, hon, ?_⟩
    rw [tsum, show st.no = np by omega, Finset.Ico_self, Finset.sum_empty, map_zero, add_zero]
  | succ k ih =>
    intro np r h hr hon
    have hnp : np < st.no := by omega
    simp only [pts_loop, hnp, ite_true]
    have L := tab_hyp st As wg1 wg128 bg1 bg128 hZ H np hnp
    obtain ⟨ra, ea, hra, hona, hpta⟩ := add_a1_spec chk (tab_ctx st np wg1 wg128 bg1 bg128) (As.getD np 0) hZ L (tab_no _ _ _ _ _ _) i hi r hr hon
    obtain ⟨rb, eb, hrb, honb, hptb⟩ := add_al_spec chk (tab_ctx st np wg1 wg128 bg1 bg128) (As.getD np 0) hZ L (tab_no _ _ _ _ _ _) i hi ra hra hona
    rw [ea, obind, eb, obind]
    obtain ⟨r', e', h1, h2, h3⟩ := ih (np + 1) rb (by omega) hrb honb
    refine ⟨r', e', h1, h2, ?_⟩
    have hpta' : toPtJ (7 * toF st.Z ^ 6) ra = toPtJ (7 * toF st.Z ^ 6) r +
        psi 7 (toF st.Z) seven_ne hZ ((st.ps.getD np ps0).wnaf_na_1 i • As.getD np 0) := hpta
    have hptb' : toPtJ (7 * toF st.Z ^ 6) rb = toPtJ (7 * toF st.Z ^ 6) ra +
        psi 7 (toF st.Z) seven_ne hZ ((st.ps.getD np ps0).wnaf_na_lam i • (lambda • As.getD np 0)) := hptb
    have hts : tsum st As (aterm i) np = aterm i (st.ps.getD np ps0) (As.getD np 0) + tsum st As (aterm i) (np + 1) := by
      unfold tsum; rw [Finset.sum_eq_sum_Ico_succ_bot hnp]
    rw [h3, hptb', hpta', hts, map_add]
    simp only [aterm, map_add]
    abel

noncomputable def termN (st : PrepSt) (As : List (Pt 7)) (wg1 wg128 : ℕ → ℤ) (i : ℕ) : Pt 7 :=
  tsum st As (aterm i) 0 + wg1 i • G + wg128 i • ((2 ^ 128 : ℕ) • G)

noncomputable def wsumsN (st : PrepSt) (As : List (Pt 7)) (wg1 wg128 : ℕ → ℤ) (k : ℕ) : Pt 7 :=
  tsum st As (asum k) 0 + wsum wg1 k • G + wsum wg128 k • ((2 ^ 128 : ℕ) • G)

theorem step_n_spec (chk : Bool) (st : PrepSt) (As : List (Pt 7)) (wg1 wg128 : ℕ → ℤ) (bg1 bg128 : ℤ)
    (hZ : toF st.Z ≠ 0) (H : Tabs st As wg1 wg128 bg1 bg128 hZ) (i : ℕ) (hi : i < 129) (r : Gej) (hr : GejOK r)
    (hon : JOn (7 * toF st.Z ^ 6) r) :
    ∃ r', step_n chk st wg1 wg128 bg1 bg128 i r = some r' ∧ GejOK r' ∧ JOn (7 * toF st.Z ^ 6) r' ∧
      toPtJ (7 * toF st.Z ^ 6) r' = toPtJ (7 * toF st.Z ^ 6) r + toPtJ (7 * toF st.Z ^ 6) r +
        psi 7 (toF st.Z) seven_ne hZ (termN st As wg1 wg128 i) := by
  have hb : (7 : F) * toF st.Z ^ 6 ≠ 0 := mul_ne_zero seven_ne (pow_ne_zero 6 hZ)
  obtain ⟨r1, rz, e1, hr1, -, hon1, hpt1, -⟩ := gej_double_var_spec chk _ hb (noY_7 _ hZ) r hr hon none
  obtain ⟨r2, e2, hr2, hon2, hpt2⟩ := pts_loop_spec chk st As wg1 wg128 bg1 bg128 hZ H i hi st.no 0 r1 (by omega)
    hr1 hon1
  let gc : LoopCtx := ⟨0, [], [], ⟨fun _ => 0, fun _ => 0, 0, 0⟩, wg1, wg128, bg1, bg128, st.Z⟩
  have Hg : LoopHyp gc 0 hZ := ⟨H.zv, H.zm, fun _ => rfl, fun h => absurd h (by simp [gc]),
    fun h => absurd h (by simp [gc]), fun h => absurd h (by simp [gc]), H.g1, H.g128⟩
  obtain ⟨r3, e3, hr3, hon3, hpt3⟩ := add_g1_spec chk gc 0 hZ Hg i hi r2 hr2 hon2
  obtain ⟨r4, e4, hr4, hon4, hpt4⟩ := add_g128_spec chk gc 0 hZ Hg i hi r3 hr3 hon3
  refine ⟨r4, ?_, hr4, hon4, ?_⟩
  · unfold step_n
    rw [e1, obind]
    dsimp only
    rw [e2, obind, e3, obind]
    exact e4
  · rw [hpt4, hpt3, hpt2, hpt1, termN]
    simp only [map_add, gc]
    abel

theorem tsum_succ (st : PrepSt) (As : List (Pt 7)) (k : ℕ) :
    tsum st As (asum (k + 1)) 0 = tsum st As (asum k) 0 + (2 ^ k : ℕ) • tsum st As (aterm k) 0 := by
  simp only [tsum, Finset.smul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro t _
  simp only [asum, aterm, wsum]
  rw [← natCast_zsmul, ← natCast_zsmul]
  push_cast
  module

theorem wsumsN_succ (st : PrepSt) (As : List (Pt 7)) (wg1 wg128 : ℕ → ℤ) (P : Pt 7) (k : ℕ) :
    (2 ^ k : ℕ) • (P + P + termN st As wg1 wg128 k) + wsumsN st As wg1 wg128 k =
      (2 ^ (k + 1) : ℕ) • P + wsumsN st As wg1 wg128 (k + 1) := by
  simp only [wsumsN, termN, tsum_succ, wsum]
  rw [← natCast_zsmul, ← natCast_zsmul, ← natCast_zsmul]
  push_cast
  module

theorem loop_n_spec (chk : Bool) (st : PrepSt) (As : List (Pt 7)) (wg1 wg128 : ℕ → ℤ) (bg1 bg128 : ℤ)
    (hZ : toF st.Z ≠ 0) (H : Tabs st As wg1 wg128 bg1 bg128 hZ) :
    ∀ k, k ≤ 129 → ∀ (r : Gej) (P : Pt 7), GejOK r → JOn (7 * toF st.Z ^ 6) r →
      toPtJ (7 * toF st.Z ^ 6) r = psi 7 (toF st.Z) seven_ne hZ P →
      ∃ r', loop_n chk st wg1 wg128 bg1 bg128 k r = some r' ∧ GejOK r' ∧ JOn (7 * toF st.Z ^ 6) r' ∧
        toPtJ (7 * toF st.Z ^ 6) r' = psi 7 (toF st.Z) seven_ne hZ ((2 ^ k : ℕ) • P + wsumsN st As wg1 wg128 k) := by
  intro k
  induction k with
  | zero =>
    intro _ r P hr hon hpt
    refine ⟨r, rfl, hr, hon, ?_⟩
    rw [hpt]
    simp [wsumsN, wsum, tsum, asum]
  | succ k ih =>
    intro hk r P hr hon hpt
    obtain ⟨r1, e1, hr1, hon1, hpt1⟩ := step_n_spec chk st As wg1 wg128 bg1 bg128 hZ H k (by omega) r hr hon
    obtain ⟨r2, e2, hr2, hon2, hpt2⟩ := ih (by omega) r1 (P + P + termN st As wg1 wg128 k) hr1 hon1
      (by rw [hpt1, hpt, map_add, map_add])
    refine ⟨r2, ?_, hr2, hon2, ?_⟩
    · show (step_n chk st wg1 wg128 bg1 bg128 (k : ℤ) r >>= fun r => loop_n chk st wg1 wg128 bg1 bg128 k r) = some r2
      rw [e1, obind, e2]
    · rw [hpt2, wsumsN_succ]

end MagGen
