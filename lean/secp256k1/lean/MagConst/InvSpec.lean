import MagConst.Sq
import MagConst.Frac
import Group.Xo

namespace MagConst

open Field Spec Modinv Group

theorem c3_valid : Valid ellswift_c3 := by
  refine ⟨⟨by decide, by decide⟩, Or.inr rfl, fun _ => by decide, by simp only [MagOK]; decide,
    fun _ => by simp only [NormOK, Field.val]; decide⟩

theorem c4_valid : Valid ellswift_c4 := by
  refine ⟨⟨by decide, by decide⟩, Or.inr rfl, fun _ => by decide, by simp only [MagOK]; decide,
    fun _ => by simp only [NormOK, Field.val]; decide⟩

theorem ge_x_on_curve_var_spec (chk : Bool) (x : Fe) (hx : Valid x) (mx : x.magnitude ≤ 8) :
    ∃ b, ge_x_on_curve_var chk x = some b ∧ (b = true ↔ IsSquare (toF x ^ 3 + 7)) := by
  have x0 := hx.mag.1
  obtain ⟨c1, e1, v1, m1, -, f1⟩ := fe_sqr_F chk x hx mx
  obtain ⟨c2, e2, v2, m2, -, f2⟩ := fe_mul_F chk c1 x v1 hx (by omega) mx
  obtain ⟨c3, e3, v3, m3, -, f3⟩ := fe_add_int_F chk c2 B v2 (by omega) (by decide) (by decide)
  obtain ⟨b, eb, hb⟩ := sqOK chk c3 v3
  refine ⟨b, ?_, ?_⟩
  · simp only [ge_x_on_curve_var]
    rw [fe_verify_ok chk _ hx, obind, e1, obind, e2, obind, e3, obind]
    exact eb
  · rw [hb, f3, f2, f1]; simp only [B]; push_cast
    constructor <;> intro h <;> convert h using 1 <;> ring

theorem inv_tail_rest (chk : Bool) (m v u : Fe) (hm : Valid m) (mm : m.magnitude ≤ 2) (hv : Valid v)
    (mv : v.magnitude ≤ 2) (hu : Valid u) (mu : u.magnitude ≤ 1) (c : Int) :
    ∃ t, (do
      let u ← fe_mul chk u (if (c % 2 == 1) = true then ellswift_c4 else ellswift_c3)
      let u ← fe_add chk u v
      let t ← fe_mul chk m u
      pure (some t) : Option (Option Fe)) = some (some t) ∧ Valid t ∧ t.magnitude = 1 := by
  have v0 := hv.mag.1
  have u0 := hu.mag.1
  have m0 := hm.mag.1
  have hcv : Valid (if (c % 2 == 1) = true then ellswift_c4 else ellswift_c3) := by
    split; exact c4_valid; exact c3_valid
  have hcm : (if (c % 2 == 1) = true then ellswift_c4 else ellswift_c3).magnitude ≤ 8 := by split <;> decide
  obtain ⟨u2, e2, v2, m2, -, -⟩ := fe_mul_F chk u _ hu hcv (by omega) hcm
  obtain ⟨u3, e3, v3, m3, -, -⟩ := fe_add_F chk u2 v v2 hv (by omega)
  obtain ⟨t, e4, v4, m4, -, -⟩ := fe_mul_F chk m u3 hm v3 (by omega) (by omega)
  refine ⟨t, ?_, v4, m4⟩
  rw [e2, obind, e3, obind, e4, obind]
  rfl

theorem inv_tail_spec (chk : Bool) (s v u : Fe) (hs : Valid s) (ms : s.magnitude ≤ 8) (hv : Valid v)
    (mv : v.magnitude ≤ 2) (hu : Valid u) (mu : u.magnitude ≤ 1) (hsq : IsSquare (toF s)) (c : Int) :
    ∃ t, inv_tail chk s v u c = some (some t) ∧ Valid t ∧ t.magnitude = 1 := by
  obtain ⟨m, ret, e1, vm, mm, -, hret, -⟩ := fe_sqrt_F chk s hs ms
  have hr : ret = true := hret.mpr hsq
  obtain ⟨mn, en, vn, mgn, -, -⟩ := fe_negate_F chk m 1 vm (by decide) (by decide) (by omega)
  simp only [inv_tail]
  rw [e1, obind]
  dsimp only
  have go : ∀ chk' : Bool, chk' = chk → ∃ t, (if c % 8 % 2 = c % 8 / 4 % 2 then (do
      let m ← fe_negate_unchecked chk m 1
      let u ← fe_mul chk u (if (c % 2 == 1) = true then ellswift_c4 else ellswift_c3)
      let u ← fe_add chk u v
      let t ← fe_mul chk m u
      pure (some t)) else (do
      let u ← fe_mul chk u (if (c % 2 == 1) = true then ellswift_c4 else ellswift_c3)
      let u ← fe_add chk u v
      let t ← fe_mul chk m u
      pure (some t)) : Option (Option Fe)) = some (some t) ∧ Valid t ∧ t.magnitude = 1 := by
    intro _ _
    split
    · rw [en, obind]; exact inv_tail_rest chk mn v u vn (by omega) hv mv hu mu c
    · exact inv_tail_rest chk m v u vm (by omega) hv mv hu mu c
  cases chk
  · simp only [Bool.false_eq_true, ite_false, pure_bind]
    obtain ⟨t, et, ht⟩ := go false rfl
    exact ⟨t, by exact et, ht⟩
  · simp only [ite_true]
    rw [hr, vbind _ rfl]
    obtain ⟨t, et, ht⟩ := go true rfl
    exact ⟨t, by exact et, ht⟩

theorem s_ne (u x : F) (hx : IsSquare (x ^ 3 + 7)) (hm : ¬ IsSquare ((-(x + u)) ^ 3 + 7)) :
    -(x + u) ^ 2 + u * x ≠ 0 := by
  intro h
  apply hm
  have e : (-(x + u)) ^ 3 + 7 = x ^ 3 + 7 := by linear_combination (u + 2 * x) * h
  rw [e]; exact hx

end MagConst
