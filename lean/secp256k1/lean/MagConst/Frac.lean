import MagConst.Swift
import Group.AddGe
import MagConst.Impl
import Group.Basic

namespace MagConst

open Field Spec Modinv Group

def SqOK : Prop := ∀ (chk : Bool) (x : Fe), Valid x → ∃ b, fe_is_square_var chk x = some b ∧ (b = true ↔ IsSquare (toF x))

def C1 : ℕ := 0x851695d49a83f8ef919bb86153cbcb16630fb68aed0a766a3ec693d68e6afa40

def C2 : ℕ := 0x7ae96a2b657c07106e64479eac3434e99cf0497512f58995c1396c28719501ee

theorem c1_valid : Valid ellswift_c1 := by
  refine ⟨⟨by decide, by decide⟩, Or.inr rfl, fun _ => by decide, by simp only [MagOK]; decide,
    fun _ => by simp only [NormOK, Field.val]; decide⟩

theorem c2_valid : Valid ellswift_c2 := by
  refine ⟨⟨by decide, by decide⟩, Or.inr rfl, fun _ => by decide, by simp only [MagOK]; decide,
    fun _ => by simp only [NormOK, Field.val]; decide⟩

theorem c1_F : toF ellswift_c1 = (C1 : F) := by unfold toF; congr 1

theorem c2_F : toF ellswift_c2 = (C2 : F) := by unfold toF; congr 1

theorem C2_eq : (C2 : F) = -((C1 : F) + 1) := by
  rw [eq_neg_iff_add_eq_zero, show (C2 : F) + ((C1 : F) + 1) = ((C2 + C1 + 1 : ℕ) : F) by push_cast; ring, natF_zero]
  decide

theorem C1_rel : (C1 : F) ^ 2 + (C1 : F) + 1 = 0 := by
  rw [show (C1 : F) ^ 2 + (C1 : F) + 1 = ((C1 ^ 2 + C1 + 1 : ℕ) : F) by push_cast; ring, natF_zero]
  decide

theorem sqA (xn xd : F) (hd : xd ≠ 0) : IsSquare (xd * xn ^ 3 + 7 * xd ^ 4) ↔ IsSquare ((xn / xd) ^ 3 + 7) := by
  have e : xd * xn ^ 3 + 7 * xd ^ 4 = (xd ^ 2) ^ 2 * ((xn / xd) ^ 3 + 7) := by field_simp
  have h4 : (xd ^ 2) ^ 2 ≠ 0 := pow_ne_zero 2 (pow_ne_zero 2 hd)
  constructor
  · intro h
    have := sq_div _ _ h ⟨xd ^ 2, sq _⟩
    rwa [e, mul_div_cancel_left₀ _ h4] at this
  · intro h
    rw [e]; exact sq_mul _ _ ⟨xd ^ 2, sq _⟩ h

theorem ge_x_frac_on_curve_var_spec (hsq : SqOK) (chk : Bool) (xn xd : Fe) (hn : Valid xn) (mn : xn.magnitude ≤ 8)
    (hd : Valid xd) (md : xd.magnitude ≤ 8) (hd0 : toF xd ≠ 0) :
    ∃ b, ge_x_frac_on_curve_var chk xn xd = some b ∧ (b = true ↔ IsSquare ((toF xn / toF xd) ^ 3 + 7)) := by
  have n0 := hn.mag.1
  have d0 := hd.mag.1
  obtain ⟨r1, e1, v1, m1, -, f1⟩ := fe_mul_F chk xd xn hd hn md mn
  obtain ⟨t1, e2, v2, m2, -, f2⟩ := fe_sqr_F chk xn hn mn
  obtain ⟨r2, e3, v3, m3, -, f3⟩ := fe_mul_F chk r1 t1 v1 v2 (by omega) (by omega)
  obtain ⟨t2, e4, v4, m4, -, f4⟩ := fe_sqr_F chk xd hd md
  obtain ⟨t3, e5, v5, m5, -, f5⟩ := fe_sqr_F chk t2 v4 (by omega)
  obtain ⟨t4, e6, v6, m6, -, f6⟩ := fe_mul_int_F chk t3 B v5 (by decide) (by decide) (by rw [m5]; decide)
  have mt4 : t4.magnitude = 7 := by rw [m6, m5]; rfl
  obtain ⟨r3, e7, v7, m7, -, f7⟩ := fe_add_F chk r2 t4 v3 v6 (by omega)
  obtain ⟨b, eb, hb⟩ := hsq chk r3 v7
  refine ⟨b, ?_, ?_⟩
  · simp only [ge_x_frac_on_curve_var]
    rw [fe_verify_ok chk _ hn, obind, fe_verify_ok chk _ hd, obind]
    cases chk
    · simp only [Bool.false_eq_true, ite_false]
      rw [e1, obind, e2, obind, e3, obind, e4, obind, e5, obind, vbind _ (by decide), e6, obind, e7, obind]
      exact eb
    · simp only [ite_true]
      rw [fe_normalizes_to_zero_var_F true xd hd, obind, vcheck_ok (by simp; exact hd0), obind, e1, obind, e2, obind,
        e3, obind, e4, obind, e5, obind, vbind _ (by decide), e6, obind, e7, obind]
      exact eb
  · rw [hb, ← sqA _ _ hd0, f7, f3, f1, f2, f6, f5, f4]
    simp only [B]
    constructor <;> intro h <;> convert h using 1 <;> push_cast <;> ring

open Classical in
noncomputable def swiftX (u t : F) : F :=
  let u1 := if u = 0 then 1 else u
  let s0 := if t = 0 then 1 else t ^ 2
  let g := u1 ^ 3 + 7
  let s := if g + s0 = 0 then 4 * s0 else s0
  let p := g + s
  let x3 := (3 * s * u1 ^ 3 - p ^ 2) / (3 * s * u1 ^ 2)
  let x2 := u1 * ((C1 : F) * s + (C2 : F) * g) / p
  if IsSquare (x3 ^ 3 + 7) then x3 else if IsSquare (x2 ^ 3 + 7) then x2 else -(x2 + u1)

end MagConst
