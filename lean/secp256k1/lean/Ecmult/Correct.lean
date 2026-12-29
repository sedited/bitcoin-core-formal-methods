import Ecmult.Final
import Ecmult.Beta
import Ecmult.Contract

namespace Ecmult

open Field Spec Modinv Group Scalar Wnaf

theorem n_eq_N : Spec.n = Scalar.N := by decide

theorem LAM_eq : Scalar.LAM = Spec.lambda := by decide

theorem a_part (A : Pt 7) (w1 wl : ℕ → ℤ) (na : Sc) (h : (wsum w1 129 + wsum wl 129 * LAM) % N = sval na) :
    wsum w1 129 • A + wsum wl 129 • (lambda • A) = sval na • A := by
  rw [← natCast_zsmul A lambda, smul_smul, ← add_zsmul, ← natCast_zsmul A (sval na)]
  apply zsmul_congr
  rw [n_eq_N, ← LAM_eq, ← h, Int.emod_emod_of_dvd _ (dvd_refl _)]

theorem skip_cont (chk : Bool) (a : Gej) (na : Sc) (k : Bool → Option Gej) (res : Gej)
    (ha : GejOK a) (b : Bool) (hb : b = (decide (sval na = 0) || (a.infinity != 0)))
    (hk : k b = some res) :
    (if decide (sval na = 0) = true then (pure true >>= k) else
      (gej_is_infinity chk a >>= fun inf => pure (inf != 0) >>= k)) = some res := by
  by_cases h0 : sval na = 0
  · rw [ite_eq_left (by simpa using h0), pure_bind]
    simp only [h0, decide_true, Bool.true_or] at hb
    rw [← hb]; exact hk
  · rw [ite_eq_right (by simpa using h0), gej_is_infinity_spec chk a ha, obind, pure_bind]
    simp only [h0, decide_false, Bool.false_or] at hb
    rw [← hb]; exact hk

theorem ecmult_contract : EcmultContract ecmult := by
  intro chk a na ng ha hon hna hng
  rw [n_eq_N] at hna hng
  obtain ⟨z1, ez1, vz1, -, mz1, fz1, -⟩ := fe_set_int_F chk 1 (by decide) (by decide)
  have fz1' : toF z1 = 1 := by rw [fz1]; simp
  have mz1' : z1.magnitude ≤ 8 := by rw [mz1]; decide
  have hz1 : toF z1 ≠ 0 := by rw [fz1']; exact one_ne_zero
  by_cases hskip : sval na = 0 ∨ a.infinity ≠ 0
  · have hb : (decide (sval na = 0) || (a.infinity != 0)) = true := by
      rcases hskip with h | h <;> simp [h]
    obtain ⟨res, eres, hres, honres, hpt⟩ := strauss_g_spec chk 0 ⟨fun _ => 0, fun _ => 0, 0, 0⟩
      (List.replicate (TABLE_SIZE WINDOW_A) default) (List.replicate (TABLE_SIZE WINDOW_A) default) z1 0 ng 0 hng
      vz1 mz1' hz1 (fun _ => rfl) (fun h => absurd h (by omega)) (fun h => absurd h (by omega))
      (fun h => absurd h (by omega)) le_rfl (by decide) (fun h => absurd h (by omega)) (fun h => absurd h (by omega))
    refine ⟨res, ?_, hres, honres, ?_⟩
    · unfold ecmult strauss_wnaf
      rw [ez1, obind, is_zero_ok chk na hna, obind]
      apply skip_cont chk a na _ res ha _ rfl
      dsimp only
      rw [hb, ite_eq_left rfl, pure_bind]
      dsimp only
      have ht : strauss_tables chk 0 (List.replicate (TABLE_SIZE WINDOW_A) default)
          (List.replicate (TABLE_SIZE WINDOW_A) default) =
          some (List.replicate (TABLE_SIZE WINDOW_A) default, List.replicate (TABLE_SIZE WINDOW_A) default) := rfl
      rw [ht, obind]
      exact eres
    · rw [hpt]
      simp only [nsmul_zero, zsmul_zero, zero_add]
      rcases hskip with h | h
      · rw [h, zero_nsmul, zero_add]
      · rw [toPtJ_inf h, nsmul_zero, zero_add]
  · have h0 : sval na ≠ 0 := fun e => hskip (Or.inl e)
    have hi : a.infinity = 0 := by by_contra e; exact hskip (Or.inr e)
    have hb : (decide (sval na = 0) || (a.infinity != 0)) = false := by simp [h0, hi]
    obtain ⟨r1, r2, w1, b1, wl, bl, eS, e1, e2, D1, Dl, hsum⟩ := a_wnafs chk (fun _ => 0) (fun _ => 0) na hna
    obtain ⟨pre, aux, Z, pre', aux', eo, eg, eb, vZ, mZ, hZ, T⟩ := atab_of chk a ha hon hi
    obtain ⟨p1, q1, dd1, zz1⟩ := D1
    obtain ⟨pl, ql, ddl, zzl⟩ := Dl
    obtain ⟨m1, m2, m3⟩ := max_bits_ge 0 b1
    obtain ⟨n1, n2, n3⟩ := max_bits_ge (max_bits 0 b1) bl
    obtain ⟨res, eres, hres, honres, hpt⟩ := strauss_g_spec chk 1 ⟨w1, wl, b1, bl⟩ pre' aux' Z
      (max_bits (max_bits 0 b1) bl) ng (toPtJ 7 a) hng vZ (by rw [mZ]; decide) hZ (fun h => absurd h (by omega))
      (fun _ => T) (fun _ => ⟨p1, q1, dd1, zz1⟩) (fun _ => ⟨pl, ql, ddl, zzl⟩) (by omega) (by omega)
      (fun _ => by show b1 ≤ _; omega) (fun _ => by show bl ≤ _; omega)
    refine ⟨res, ?_, hres, honres, ?_⟩
    · have hp : prep_a chk (List.replicate (TABLE_SIZE WINDOW_A) default) (List.replicate (TABLE_SIZE WINDOW_A) default)
          ⟨fun _ => 0, fun _ => 0, 0, 0⟩ a na = some (1, ⟨w1, wl, b1, bl⟩, pre, aux, Z, max_bits (max_bits 0 b1) bl) := by
        unfold prep_a
        rw [eS, obind]
        dsimp only
        rw [show ((WINDOW_A : ℕ) : ℤ) = 5 from rfl, e1, obind]
        dsimp only
        rw [e2, obind, vbind _ (by simpa using q1), vbind _ (by simpa using ql), show TABLE_SIZE WINDOW_A = 8 from rfl,
          eo, obind]
        rfl
      have ht : strauss_tables chk 1 pre aux = some (pre', aux') := by
        unfold strauss_tables
        dsimp only
        rw [ite_eq_left (show ((1 : ℕ) != 0) = true from rfl), eg, obind,
          ite_eq_left (show (0 : ℕ) < 1 from Nat.one_pos), show TABLE_SIZE WINDOW_A = 8 from rfl, eb, obind]
        rfl
      unfold ecmult strauss_wnaf
      rw [ez1, obind, is_zero_ok chk na hna, obind]
      apply skip_cont chk a na _ res ha _ rfl
      dsimp only
      rw [hb, ite_eq_right Bool.false_ne_true, hp, obind]
      dsimp only
      rw [ht, obind]
      exact eres
    · rw [hpt, a_part _ w1 wl na hsum]

end Ecmult
