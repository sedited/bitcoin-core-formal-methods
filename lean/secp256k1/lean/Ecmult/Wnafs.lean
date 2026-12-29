import Ecmult.Loop
import Wnaf.Use

namespace Ecmult

open Field Spec Modinv Group Scalar Wnaf

theorem a_wnafs (chk : Bool) (wnaf0 wnaf1 : ℕ → ℤ) (na : Sc) (hna : sval na < N) :
    ∃ r1 r2 w1 b1 wl bl, split_lambda chk na = some (r1, r2) ∧
      ecmult_wnaf_small chk wnaf0 129 r1 5 = some (w1, b1) ∧ ecmult_wnaf_small chk wnaf1 129 r2 5 = some (wl, bl) ∧
      DigOK 5 w1 b1 ∧ DigOK 5 wl bl ∧ (wsum w1 129 + wsum wl 129 * LAM) % N = sval na := by
  obtain ⟨r1, r2, h, h1, h2, h3, f1, f2⟩ := split_lambda_fits chk na hna
  obtain ⟨d1, d1', ret1, e1, e1', hd1⟩ := ecmult_wnaf_small_spec chk wnaf0 129 5 r1 h1 (by decide) (by decide)
    (by decide) (by decide) f1
  obtain ⟨d1x, ret1x, e1x, s1, dg1, -, p1, q1, z1, -⟩ := ecmult_wnaf_spec chk wnaf0 129 5 r1 h1 (by decide) (by decide)
    (by decide) (by decide) f1
  rw [e1] at e1x
  cases e1x
  obtain ⟨d2, d2', ret2, e2, e2', hd2⟩ := ecmult_wnaf_small_spec chk wnaf1 129 5 r2 h2 (by decide) (by decide)
    (by decide) (by decide) f2
  obtain ⟨d2x, ret2x, e2x, s2, dg2, -, p2, q2, z2, -⟩ := ecmult_wnaf_spec chk wnaf1 129 5 r2 h2 (by decide) (by decide)
    (by decide) (by decide) f2
  rw [e2] at e2x
  cases e2x
  refine ⟨r1, r2, d1', ret1, d2', ret2, h, e1', e2', ⟨p1, by exact_mod_cast q1, fun i hi hn => ?_, fun i hi hb => ?_⟩,
    ⟨p2, by exact_mod_cast q2, fun i hi hn => ?_, fun i hi hb => ?_⟩, ?_⟩
  · rw [hd1 i hi] at hn ⊢; exact dg1 i hi hn
  · rw [hd1 i hi]; exact z1 i hb hi
  · rw [hd2 i hi] at hn ⊢; exact dg2 i hi hn
  · rw [hd2 i hi]; exact z2 i hb hi
  · rw [wsum_congr _ _ 129 hd1, wsum_congr _ _ 129 hd2, s1, s2]
    have ht : ∀ r : Sc, ∃ t : Int, sgnval r = sval r - N * t := by
      intro r
      unfold sgnval
      split
      · exact ⟨1, by omega⟩
      · exact ⟨0, by omega⟩
    obtain ⟨t1, ht1⟩ := ht r1
    obtain ⟨t2, ht2⟩ := ht r2
    rw [ht1, ht2]
    have e : ((sval r1 : Int) - N * t1 + ((sval r2 : Int) - N * t2) * LAM) =
        ((sval r1 + sval r2 * LAM : Nat) : Int) + N * (-t1 - t2 * LAM) := by
      rw [Int.natCast_add, Int.natCast_mul]; ring
    rw [e, Int.add_mul_emod_self_left]
    exact_mod_cast h3

theorem g_wnafs (chk : Bool) (wnaf0 wnaf1 : ℕ → ℤ) (ng : Sc) (hng : sval ng < N) :
    ∃ r1 r2 w1 b1 w2 b2, split_128 chk ng = some (r1, r2) ∧
      ecmult_wnaf chk wnaf0 129 r1 15 = some (w1, b1) ∧ ecmult_wnaf chk wnaf1 129 r2 15 = some (w2, b2) ∧
      DigOK 15 w1 b1 ∧ DigOK 15 w2 b2 ∧ wsum w1 129 + 2 ^ 128 * wsum w2 129 = sval ng := by
  obtain ⟨r1, r2, h, hs, b1, b2⟩ := split_128_fits chk ng hng
  have hN : (2 : Nat) ^ 128 < N := by decide
  obtain ⟨d1, ret1, e1, s1, dg1, -, p1, q1, z1, -⟩ := ecmult_wnaf_spec chk wnaf0 129 15 r1 (by omega) (by decide)
    (by decide) (by decide) (by decide) (half_fits r1 b1)
  obtain ⟨d2, ret2, e2, s2, dg2, -, p2, q2, z2, -⟩ := ecmult_wnaf_spec chk wnaf1 129 15 r2 (by omega) (by decide)
    (by decide) (by decide) (by decide) (half_fits r2 b2)
  refine ⟨r1, r2, d1, ret1, d2, ret2, h, e1, e2, ⟨p1, by exact_mod_cast q1, dg1, fun i hi hb => z1 i hb hi⟩,
    ⟨p2, by exact_mod_cast q2, dg2, fun i hi hb => z2 i hb hi⟩, ?_⟩
  rw [s1, s2, small_sgnval r1 b1, small_sgnval r2 b2]
  omega

end Ecmult
