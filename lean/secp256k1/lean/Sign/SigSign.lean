import Sign.Impl
import Sign.Sound
import MagGen.GenBlind
import Scalar.Ops2

namespace Sign

open Field Spec Group Scalar MagGen Top Modinv Ecmult WeierstrassCurve.Affine

def H0nc : Prop := ∀ x : ℕ, x < Scalar.N → (hstate (Scalar.N : Int) (x : Int) 590).g = 0

theorem prec_eq : Sign.prec = prec_gen := rfl

theorem pt_coords (g : Ge) (hon : GeOn 7 g) (x y : F) (h : (Eb 7).toAffine.Nonsingular x y)
    (e : toPt 7 g = .some x y h) : g.infinity = 0 ∧ toF g.x = x ∧ toF g.y = y := by
  have hi : g.infinity = 0 := by
    by_contra hne
    rw [toPt_inf hne] at e
    exact absurd e.symm (Point.some_ne_zero h)
  obtain ⟨h', e'⟩ := toPt_some g hi hon
  rw [e'] at e
  injection e with ex ey
  exact ⟨hi, ex, ey⟩

theorem gen_nonzero (k : ℕ) (h1 : 1 ≤ k) (hk : k < n) : ∃ x y h, (k • G : Pt 7) = .some x y h := by
  rcases e : (k • G : Pt 7) with _ | ⟨x, y, h⟩
  · exact absurd e (nsmul_ne_zero G SecpOrder.G_ne_zero k (by omega) hk)
  · exact ⟨x, y, h, rfl⟩

theorem b32_bget (l : List UInt8) (hl : l.length = 32) : b32 (bget l) = bval l := by
  have e : bget l = at32 l 0 := by
    funext i
    simp [bget, at32]
  rw [e, at32_b32 _ _ (by omega), List.drop_zero, List.take_of_length_le (by omega)]

theorem i32_one : (1 : Int32).toInt.toNat = 1 := by decide

theorem i32_zero : (0 : Int32).toInt.toNat = 0 := by decide

theorem ecdsa_sig_sign_spec (chk : Bool) (h0 : H0c) (h0n : H0nc) (ctx : GenCtx) (hc : GenInv ctx)
    (sec msg non : Sc) (hd : sval sec < N) (hm : sval msg < N) (hk1 : 1 ≤ sval non) (hkn : sval non < N) :
    ∃ ok r s recid, ecdsa_sig_sign chk ctx sec msg non = some (ok, r, s, recid) ∧ sval r < N ∧ sval s < N ∧
      0 ≤ recid ∧
      match ecdsaSignK (sval sec) (sval msg) (sval non) with
      | some (r', s', rec') => ok = true ∧ sval r = r' ∧ sval s = s' ∧ recid = rec'
      | none => ok = false := by
  obtain ⟨R, eR, hRok, hRon, hRpt⟩ := ecmult_gen_ge_spec chk h0 ctx hc non hkn
  obtain ⟨x, y, hxy, hK⟩ := gen_nonzero (sval non) hk1 hkn
  rw [hK] at hRpt
  obtain ⟨hRi, hRx, hRy⟩ := pt_coords R hRon x y hxy hRpt
  obtain ⟨rx, e1, vrx, -, nrx, frx, -⟩ := fe_normalize_F chk R.x hRok.x
  obtain ⟨ry, e2, vry, -, nry, fry, -⟩ := fe_normalize_F chk R.y hRok.y
  obtain ⟨b, e3, bl, bv⟩ := fe_get_b32_F chk rx vrx nrx
  obtain ⟨sigr, e4, vr⟩ := set_b32_spec chk (bget b)
  rw [b32_bget b bl, bv, frx, hRx] at e4 vr
  obtain ⟨odd, e5, vodd⟩ := fe_is_odd_F chk ry vry nry
  rw [fry, hRy] at vodd
  have hrl : sval sigr < N := by rw [vr]; exact Nat.mod_lt _ (by decide)
  obtain ⟨n1, e6, v1⟩ := mul_spec chk sigr sec hrl hd
  have h1l : sval n1 < N := by rw [v1]; exact Nat.mod_lt _ (by decide)
  obtain ⟨n2, e7, v2⟩ := add_spec chk n1 msg h1l hm
  have h2l : sval n2 < N := by rw [v2]; exact Nat.mod_lt _ (by decide)
  obtain ⟨inv, e8, invl, invv⟩ := inverse_spec chk non hkn (h0n _ hkn)
  rw [ite_eq_right (by omega)] at invv
  obtain ⟨s0, e9, v0⟩ := mul_spec chk inv n2 invl h2l
  have h0l : sval s0 < N := by rw [v0]; exact Nat.mod_lt _ (by decide)
  have hhigh := is_high_spec chk s0 h0l
  have hf : ((if NH < sval s0 then (1 : Int32) else 0).toInt = 0 ∨ (if NH < sval s0 then (1 : Int32) else 0).toInt = 1) := by
    split <;> decide
  obtain ⟨o, e10, vo⟩ := cond_negate_spec chk s0 _ hf h0l
  have hol : sval o < N := by
    rw [vo]
    split
    · exact Nat.mod_lt _ (by decide)
    · exact h0l
  have hs0eq : sval s0 = ((sval non : ZMod n)⁻¹ * ((sval msg + x.val % n * sval sec : ℕ) : ZMod n)).val := by
    rw [v0, v2, v1, vr, ← inv_cast _ _ invv, ← Nat.cast_mul, ZMod.val_natCast, N_eq]
    simp only [Nat.add_mod, Nat.mul_mod, Nat.mod_mod]
    ring_nf
  refine ⟨!decide (sval sigr = 0) && !decide (sval o = 0), sigr, o, (((((if N ≤ x.val then (1 : Int) else 0).toNat * 2 + odd.toNat) ^^^
    (if NH < sval s0 then (1 : Int32) else 0).toInt.toNat : Nat)) : Int), ?_, hrl, hol, Int.natCast_nonneg _, ?_⟩
  · unfold ecdsa_sig_sign
    rw [prec_eq, eR, obind, e1, obind, e2, obind, e3, obind, e4, obind]
    dsimp only
    rw [e5, obind, e6, obind, e7, obind]
    dsimp only
    rw [e8, obind, e9, obind, hhigh, obind, e10, obind]
    dsimp only
    rw [is_zero_ok chk sigr hrl, obind, is_zero_ok chk o hol, obind]
    rfl
  · have hvr : sval sigr = x.val % n := by rw [vr, N_eq]
    have hs0n : sval s0 < n := by rw [← N_eq]; exact h0l
    have hnpos : 0 < n := by decide
    have hNH : NH = n / 2 := rfl
    have hvo : sval o = if n / 2 < sval s0 then n - sval s0 else sval s0 := by
      rw [vo, hNH, N_eq]
      by_cases hh : n / 2 < sval s0
      · simp only [hh, ite_true, show (1 : Int32).toInt = 1 from rfl]
        exact Nat.mod_eq_of_lt (by omega)
      · simp only [hh, ite_false, show ¬ ((0 : Int32).toInt = 1) by decide]
    have hov : (if N ≤ x.val then (1 : Int) else 0).toNat = (if n ≤ x.val then 1 else 0) := by
      rw [N_eq]; split <;> rfl
    unfold ecdsaSignK
    rw [hK]
    simp only
    rw [← hs0eq]
    by_cases hz : x.val % n = 0 ∨ sval s0 = 0
    · rw [ite_eq_left hz]
      simp only [Bool.and_eq_false_iff, Bool.not_eq_false', decide_eq_true_eq]
      rcases hz with hz | hz
      · left
        rw [hvr]
        exact hz
      · right
        rw [hvo, hz]
        simp
    · rw [ite_eq_right hz]
      simp only [not_or] at hz
      obtain ⟨hr0, hs00⟩ := hz
      refine ⟨?_, hvr, hvo, ?_⟩
      · simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
        refine ⟨by rw [hvr]; exact hr0, ?_⟩
        rw [hvo]
        split <;> omega
      · rw [vodd, hov, hNH]
        by_cases hh : n / 2 < sval s0
        · simp only [hh, ite_true, i32_one]
          rw [Nat.mul_comm]
        · simp only [hh, ite_false, i32_zero]
          rw [Nat.mul_comm]

end Sign
