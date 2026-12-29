import Group.Basic
import Rep.Iso
import Spec.ExecStd
import SecpOrder.Main

namespace Group

open Field Spec Modinv WeierstrassCurve.Affine

def H1 : Prop := Nat.card (Pt 7) = n

theorem beta_cube : (beta : F) ^ 3 = 1 := by
  have : ((beta ^ 3 : ℕ) : F) = ((1 : ℕ) : F) := by
    rw [ZMod.natCast_eq_natCast_iff']; decide +kernel
  simpa using this

theorem beta_ne : (beta : F) ≠ 0 := by
  intro h
  have := beta_cube
  rw [h] at this
  simp at this

theorem phi_ns {b x y : F} (hb : b ≠ 0) (h : (Eb b).toAffine.Nonsingular x y) :
    (Eb b).toAffine.Nonsingular ((beta : F) * x) y := by
  rw [nonsingular_iff _ _ _ hb] at h ⊢
  rw [mul_pow, beta_cube, one_mul]
  exact h

def phiF (b : F) (hb : b ≠ 0) : Pt b → Pt b
  | .zero => .zero
  | .some x y h => .some ((beta : F) * x) y (phi_ns hb h)

theorem C6 : ((beta : F) ^ 2) ^ 6 = 1 := by
  rw [← pow_mul, show 2 * 6 = 3 * 4 by rfl, pow_mul, beta_cube, one_pow]

theorem cast_pt_add {b b' : F} (h : b' = b) (P Q : Pt b') : (h ▸ (P + Q) : Pt b) = (h ▸ P) + (h ▸ Q) := by
  subst h; rfl

theorem cast_pt_some {b b' : F} (h : b' = b) (x y : F) (hp : (Eb b').toAffine.Nonsingular x y)
    (hq : (Eb b).toAffine.Nonsingular x y) : (h ▸ (Point.some x y hp : Pt b') : Pt b) = Point.some x y hq := by
  subst h; rfl

theorem cast_pt_zero {b b' : F} (h : b' = b) : (h ▸ (0 : Pt b') : Pt b) = 0 := by
  subst h; rfl

theorem hb4 : (beta : F) ^ (2 * 2) = beta := by rw [show 2 * 2 = 3 + 1 by rfl, pow_succ, beta_cube, one_mul]

theorem hb6 : (beta : F) ^ (2 * 3) = 1 := by rw [show 2 * 3 = 3 * 2 by rfl, pow_mul, beta_cube, one_pow]

theorem phi_eq (b : F) (hb : b ≠ 0) (P : Pt b) :
    phiF b hb P = (show b * ((beta : F) ^ 2) ^ 6 = b by rw [C6, mul_one]) ▸
      psi b ((beta : F) ^ 2) hb (pow_ne_zero 2 beta_ne) P := by
  rcases P with _ | ⟨x, y, h⟩
  · rw [psi_apply]
    exact (cast_pt_zero _).symm
  · rw [psi_apply]
    simp only [psiF, phiF]
    rw [cast_pt_some]
    · simp only [← pow_mul, hb4, hb6, one_mul]
    · simp only [← pow_mul, hb4, hb6, one_mul]
      exact phi_ns hb h

theorem phi_add (b : F) (hb : b ≠ 0) (P Q : Pt b) : phiF b hb (P + Q) = phiF b hb P + phiF b hb Q := by
  rw [phi_eq, phi_eq, phi_eq, map_add, cast_pt_add]

def phi (b : F) (hb : b ≠ 0) : Pt b →+ Pt b := AddMonoidHom.mk' (phiF b hb) (phi_add b hb)

theorem phi_apply (b : F) (hb : b ≠ 0) (P : Pt b) : phi b hb P = phiF b hb P := rfl

theorem phi_ptJ (b X Y Z : F) (hb : b ≠ 0) : phi b hb (ptJ b X Y Z) = ptJ b ((beta : F) * X) Y Z := by
  by_cases h : Z ≠ 0 ∧ OnJ b X Y Z
  · have o' : OnJ b ((beta : F) * X) Y Z := by
      unfold OnJ at h ⊢; rw [mul_pow, beta_cube, one_mul]; exact h.2
    rw [ptJ_some hb h.1 h.2, ptJ_some hb h.1 o', phi_apply]
    simp only [phiF]
    congr 1
    ring
  · have h' : ¬ (Z ≠ 0 ∧ OnJ b ((beta : F) * X) Y Z) := by
      rintro ⟨h1, h2⟩
      refine h ⟨h1, ?_⟩
      unfold OnJ at h2 ⊢; rw [mul_pow, beta_cube, one_mul] at h2; exact h2
    have e1 : ptJ b X Y Z = 0 := by unfold ptJ; rw [dite_eq_right (fun q => h ⟨q.2.1, q.2.2⟩)]
    have e2 : ptJ b ((beta : F) * X) Y Z = 0 := by unfold ptJ; rw [dite_eq_right (fun q => h' ⟨q.2.1, q.2.2⟩)]
    rw [e1, e2, map_zero]

theorem G_ne : (G : Pt 7) ≠ 0 := by
  unfold G Spec.mk
  exact Point.some_ne_zero _

theorem zmult_top (h1 : H1) : AddSubgroup.zmultiples (G : Pt 7) = ⊤ := by
  have hfin : Finite (Pt 7) := by
    apply Nat.finite_of_card_ne_zero
    rw [h1]
    decide
  have hd : addOrderOf (G : Pt 7) ∣ n := addOrderOf_dvd_of_nsmul_eq_zero nG_eq
  have ho : addOrderOf (G : Pt 7) = n := by
    rcases (Nat.dvd_prime n_prime).mp hd with h | h
    · exact absurd (AddMonoid.addOrderOf_eq_one_iff.mp h) G_ne
    · exact h
  apply AddSubgroup.eq_top_of_card_eq
  rw [Nat.card_zmultiples, ho, h1]

theorem lambda_E7 (h1 : H1) (P : Pt 7) : lambda • P = phi 7 seven_ne P := by
  have hm : P ∈ AddSubgroup.zmultiples (G : Pt 7) := by rw [zmult_top h1]; trivial
  obtain ⟨k, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hm
  have hl : (lambda • G : Pt 7) = phi 7 seven_ne G := by
    rw [lambdaG_eq, phi_apply]
    simp only [G, Spec.mk, phiF]
  rw [map_zsmul, ← hl, smul_comm]

theorem psi_phi (b C : F) (hb : b ≠ 0) (hC : C ≠ 0) (P : Pt b) :
    psi b C hb hC (phi b hb P) = phi (b * C ^ 6) (mul_ne_zero hb (pow_ne_zero 6 hC)) (psi b C hb hC P) := by
  rcases P with _ | ⟨x, y, h⟩
  · rfl
  · rw [phi_apply, psi_apply, psi_apply, phi_apply]
    simp only [psiF, phiF]
    congr 1
    ring

theorem lambda_E (h1 : H1) (C : F) (hC : C ≠ 0) (P : Pt (7 * C ^ 6)) :
    lambda • P = phi (7 * C ^ 6) (mul_ne_zero seven_ne (pow_ne_zero 6 hC)) P := by
  obtain ⟨P0, rfl⟩ := (psi 7 C seven_ne hC).surjective P
  rw [← map_nsmul, lambda_E7 h1, psi_phi]

theorem const_beta_valid : Valid const_beta := by
  refine ⟨⟨by decide, by decide⟩, Or.inr rfl, fun _ => by decide, by simp only [MagOK]; decide,
    fun _ => by simp only [NormOK, Field.val]; decide⟩

theorem const_beta_F : toF const_beta = (beta : F) := by
  unfold toF
  congr 1

theorem ge_mul_lambda_spec (chk : Bool) (b : F) (hb : b ≠ 0) (a : Ge) (ha : GeOK a) :
    ∃ r, ge_mul_lambda chk a = some r ∧ GeOK r ∧ r.infinity = a.infinity ∧ r.y = a.y ∧
      toF r.x = (beta : F) * toF a.x ∧ (∀ Z, GeOnZ b a Z → GeOnZ b r Z) ∧
      (∀ Z, toPtZ b r Z = phi b hb (toPtZ b a Z)) ∧ (GeOn b a → GeOn b r) ∧ toPt b r = phi b hb (toPt b a) := by
  have mx := ha.mx
  have x0 := ha.x.mag.1
  have bm : const_beta.magnitude = 1 := rfl
  obtain ⟨rx, e1, v1, m1, -, f1⟩ := fe_mul_F chk a.x const_beta ha.x const_beta_valid (by omega) (by omega)
  have hr : GeOK ⟨rx, a.y, a.infinity⟩ := geOK_mk v1 ha.y (by omega) ha.my ha.inf
  simp only [ge_mul_lambda]
  rw [ge_verify_ok chk _ ha, obind, e1, obind, ge_verify_ok chk _ hr, obind]
  have fx : toF rx = (beta : F) * toF a.x := by rw [f1, const_beta_F, mul_comm]
  have onb : ∀ Z, OnJ b (toF a.x) (toF a.y) Z → OnJ b (toF rx) (toF a.y) Z := by
    intro Z o; unfold OnJ at o ⊢; rw [fx, mul_pow, beta_cube, one_mul]; exact o
  refine ⟨_, rfl, hr, rfl, rfl, fx, fun Z hz hi => ⟨(hz hi).1, onb Z (hz hi).2⟩, fun Z => ?_,
    fun hz hi => onb 1 (hz hi), ?_⟩
  · unfold toPtZ
    simp only
    split
    · rw [phi_ptJ, fx]
    · rw [map_zero]
  · unfold toPt
    simp only
    split
    · rw [phi_ptJ, fx]
    · rw [map_zero]

theorem ge_mul_lambda_point (chk : Bool) (h1 : H1) (C : F) (hC : C ≠ 0) (a : Ge) (ha : GeOK a) :
    ∃ r, ge_mul_lambda chk a = some r ∧ GeOK r ∧ (∀ Z, GeOnZ (7 * C ^ 6) a Z → GeOnZ (7 * C ^ 6) r Z) ∧
      (∀ Z, toPtZ (7 * C ^ 6) r Z = lambda • toPtZ (7 * C ^ 6) a Z) ∧ toPt (7 * C ^ 6) r = lambda • toPt (7 * C ^ 6) a := by
  obtain ⟨r, e, hr, -, -, -, hon, hz, -, hp⟩ :=
    ge_mul_lambda_spec chk (7 * C ^ 6) (mul_ne_zero seven_ne (pow_ne_zero 6 hC)) a ha
  exact ⟨r, e, hr, hon, fun Z => by rw [hz, lambda_E h1 C hC], by rw [hp, lambda_E h1 C hC]⟩

theorem h1_holds : H1 := SecpOrder.card_points_eq_n

theorem ge_mul_lambda_point' (chk : Bool) (C : F) (hC : C ≠ 0) (a : Ge) (ha : GeOK a) :
    ∃ r, ge_mul_lambda chk a = some r ∧ GeOK r ∧ (∀ Z, GeOnZ (7 * C ^ 6) a Z → GeOnZ (7 * C ^ 6) r Z) ∧
      (∀ Z, toPtZ (7 * C ^ 6) r Z = lambda • toPtZ (7 * C ^ 6) a Z) ∧ toPt (7 * C ^ 6) r = lambda • toPt (7 * C ^ 6) a :=
  ge_mul_lambda_point chk h1_holds C hC a ha

end Group
