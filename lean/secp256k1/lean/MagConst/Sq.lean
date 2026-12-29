import MagConst.JacTop6
import MagConst.Frac
import Field.Inv

namespace MagConst

open Field Spec Modinv Divsteps

theorem to_signed62_low (a : L5) (b0 : a.n0.toNat < 2 ^ 52) (b1 : a.n1.toNat < 2 ^ 52) (b2 : a.n2.toNat < 2 ^ 52)
    (b3 : a.n3.toNat < 2 ^ 52) (b4 : a.n4.toNat < 2 ^ 48) :
    Low (to_signed62 a) ∧ N62 (to_signed62 a).v4 := by
  have e0 : ((a.n0 ||| a.n1 <<< 52) &&& (0xFFFFFFFFFFFFFFFF : UInt64) >>> 2).toNat =
      a.n0.toNat + (a.n1.toNat % 2 ^ 10) * 2 ^ 52 := by
    msimp
    rw [or_low 52 (by omega) (by omega)]
    simp only [land_m62]
    omega
  have e1 : ((a.n1 >>> 10 ||| a.n2 <<< 42) &&& (0xFFFFFFFFFFFFFFFF : UInt64) >>> 2).toNat =
      a.n1.toNat / 2 ^ 10 + (a.n2.toNat % 2 ^ 20) * 2 ^ 42 := by
    msimp
    rw [or_low 42 (by omega) (by omega)]
    simp only [land_m62]
    omega
  have e2 : ((a.n2 >>> 20 ||| a.n3 <<< 32) &&& (0xFFFFFFFFFFFFFFFF : UInt64) >>> 2).toNat =
      a.n2.toNat / 2 ^ 20 + (a.n3.toNat % 2 ^ 30) * 2 ^ 32 := by
    msimp
    rw [or_low 32 (by omega) (by omega)]
    simp only [land_m62]
    omega
  have e3 : ((a.n3 >>> 30 ||| a.n4 <<< 22) &&& (0xFFFFFFFFFFFFFFFF : UInt64) >>> 2).toNat =
      a.n3.toNat / 2 ^ 30 + (a.n4.toNat % 2 ^ 40) * 2 ^ 22 := by
    msimp
    rw [or_low 22 (by omega) (by omega)]
    simp only [land_m62]
    omega
  have e4 : (a.n4 >>> 40).toNat = a.n4.toNat / 2 ^ 40 := by msimp
  simp only [to_signed62, Low, N62]
  rw [u64_toInt _ (by rw [e0]; omega), u64_toInt _ (by rw [e1]; omega), u64_toInt _ (by rw [e2]; omega),
    u64_toInt _ (by rw [e3]; omega), u64_toInt _ (by rw [e4]; omega), e0, e1, e2, e3, e4]
  omega

theorem sq_of_jac (v : ℕ) (hv0 : v % Field.P ≠ 0) :
    jacobiSym (v : ℤ) Field.P = 1 ↔ IsSquare ((v : ℕ) : F) := by
  have hP : Field.P = p := P_eq_p
  rw [hP, ← jacobiSym.legendreSym.to_jacobiSym]
  have h0 : ((v : ℤ) : ZMod p) ≠ 0 := by
    rw [Int.cast_natCast]; intro h; exact hv0 (natF_zero.mp h)
  rw [legendreSym.eq_one_iff p h0, Int.cast_natCast]

theorem jac_pm (v : ℕ) (hv0 : v % Field.P ≠ 0) : jacobiSym (v : ℤ) Field.P = 1 ∨ jacobiSym (v : ℤ) Field.P = -1 := by
  have hP : Field.P = p := P_eq_p
  rw [hP, ← jacobiSym.legendreSym.to_jacobiSym]
  have h0 : ((v : ℤ) : ZMod p) ≠ 0 := by
    rw [Int.cast_natCast]; intro h; exact hv0 (natF_zero.mp h)
  exact legendreSym.eq_one_or_neg_one p h0

theorem impl_sq_ok (chk : Bool) (x : Fe) (hx : Valid x) :
    ∃ b, impl_is_square_var chk x = some b ∧ (b = true ↔ IsSquare (toF x)) := by
  obtain ⟨t, sq, vt, nt, vtv, hsq, himpl⟩ := impl_is_square_var_spec chk x hx
  rw [himpl]
  have hsq' : sq = true ↔ IsSquare (toF x) := by rw [hsq, isSq_iff]; rfl
  by_cases hz : Field.val x.n % P = 0
  · rw [ite_eq_left hz]
    refine ⟨true, rfl, by simp only [true_iff]; rw [show toF x = 0 from natF_zero.mpr hz]; exact sq_zero⟩
  · rw [ite_eq_right hz]
    obtain ⟨b0, b1, b2, b3, hvP⟩ := vt.norm nt
    have b4 : t.n.n4.toNat < 2 ^ 48 := by simp only [Field.val, P] at hvP; omega
    obtain ⟨hl, hsv⟩ := to_signed62_spec t.n b0 b1 b2 b3 b4
    obtain ⟨hlow, h4⟩ := to_signed62_low t.n b0 b1 b2 b3 b4
    obtain ⟨hmi, hM⟩ := modinfo_fe_ok
    have hm0 : N62 const_modinfo_fe.modulus.v0 ∨ const_modinfo_fe.modulus.v1 = 0 := Or.inr rfl
    have hpos : 0 < Modinv.val (to_signed62 t.n) := by rw [hsv, vtv]; omega
    have hlt : Modinv.val (to_signed62 t.n) < Modinv.val const_modinfo_fe.modulus := by
      rw [hsv, hM, vtv]; have := Nat.mod_lt (Field.val x.n) P_pos; omega
    obtain ⟨r, hr, hrv⟩ := jacobi64_spec chk const_modinfo_fe hmi hm0 _ hlow h4 hpos hlt
    rw [hr, Option.bind_some]
    have hvt : (toF x) = ((Field.val t.n : ℕ) : F) := by
      unfold toF; rw [natF_eq, vtv, Nat.mod_mod]
    have hvz : Field.val t.n % Field.P ≠ 0 := by rw [vtv, Nat.mod_mod]; exact hz
    rw [hsv, hM, show ((P : Int)).toNat = P by omega] at hrv
    rcases hrv with h0 | hj
    · rw [ite_eq_left h0]; exact ⟨sq, rfl, hsq'⟩
    · have hne : r ≠ 0 := by
        rcases jac_pm _ hvz with e | e <;> rw [hj, e] <;> decide
      rw [ite_eq_right hne]
      refine ⟨_, rfl, ?_⟩
      rw [hvt, ← sq_of_jac _ hvz, ← hj]
      rcases jac_pm _ hvz with e | e <;> rw [← hj] at e <;> rw [e] <;> decide

theorem sqOK : SqOK := by
  intro chk x hx
  obtain ⟨ret, er, hret⟩ := impl_sq_ok chk x hx
  cases chk
  · exact ⟨ret, by simp only [fe_is_square_var, Bool.false_eq_true, ite_false]; exact er, hret⟩
  · obtain ⟨t, et, vt, mt, -, ft⟩ := fe_normalize_weak_F true x hx
    obtain ⟨r, r2, esq, -, -, -, hr2, -⟩ := fe_sqrt_F true t vt (by omega)
    have hb : (ret == r2) = true := by
      rw [ft] at hr2
      cases ret <;> cases r2 <;> simp_all
    refine ⟨ret, ?_, hret⟩
    simp only [fe_is_square_var, ite_true]
    rw [fe_verify_ok true x hx, obind, er, obind, et, obind, esq, obind]
    simp only []
    rw [vbind _ hb]
    rfl

end MagConst
