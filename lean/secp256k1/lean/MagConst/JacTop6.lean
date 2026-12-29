import MagConst.JacTop5

namespace MagConst

open Divsteps Modinv

theorem jloop_spec (chk : Bool) (mi : ModInfo) (hmi : MI mi) (x : S62) (hx0 : 0 < val x)
    (hx1 : val x < val mi.modulus) :
    ∀ fuel j s, JInv (val mi.modulus) (val x) j s → j + fuel ≤ 25 →
      ∃ r, jloop chk mi fuel s = some r ∧ (r = 0 ∨ r = jacobiSym (val x) (val mi.modulus).toNat) := by
  intro fuel
  induction fuel with
  | zero => intro j s _ _; exact ⟨0, rfl, Or.inl rfl⟩
  | succ fuel ih =>
    intro j s hs hf
    obtain ⟨r, hr, hP⟩ := jstep_spec chk mi hmi x hx0 hx1 j (by omega) s hs
    unfold jloop
    rw [hr, obind_some']
    cases r with
    | inl res =>
      obtain ⟨hres, h1⟩ := hP
      refine ⟨res, rfl, Or.inr ?_⟩
      have hv := jv_all (val mi.modulus) (val x) (M_odd hmi) hx0 hx1 (62 * (j + 1))
      unfold JV at hv
      have e : (TS (val mi.modulus) (val x) (j + 1)) = pstate (-1) (val mi.modulus) (val x) false (62 * (j + 1)) := rfl
      rw [← e, h1] at hv
      simp only [Int.toNat_one, jacobiSym.one_right, one_mul] at hv
      rw [hres, hv]
    | inr s' => exact ih (j + 1) s' hP (by omega)

theorem jinv_init (mi : ModInfo) (hmi : MI mi) (hm0 : N62 mi.modulus.v0 ∨ mi.modulus.v1 = 0) (x : S62)
    (hlow : Low x) (h4 : N62 x.v4) (hxM : val x < val mi.modulus) :
    JInv (val mi.modulus) (val x) 0 ⟨-1, mi.modulus, x, 5, 0⟩ := by
  obtain ⟨cM, vM⟩ := limbsC_of_limbs mi.modulus hmi.lim
  have hxl : Limbs x := by
    obtain ⟨⟨a0, b0⟩, ⟨a1, b1⟩, ⟨a2, b2⟩, ⟨a3, b3⟩⟩ := hlow
    obtain ⟨a4, b4⟩ := h4
    exact ⟨⟨by omega, b0⟩, ⟨by omega, b1⟩, ⟨by omega, b2⟩, ⟨by omega, b3⟩, ⟨by omega, b4⟩⟩
  obtain ⟨cx, vx⟩ := limbsC_of_limbs x hxl
  have hMlt := hmi.lt
  have hxv : val x < 2 ^ 256 := by omega
  have hbl : BL 5 = 2 ^ 310 := rfl
  refine ⟨?_, ?_, ?_, ⟨by show (1 : Int) ≤ 5; decide, by show (5 : Int) ≤ 5; decide⟩, cM, cx,
    fun h => absurd (show (5 : Int) = 1 from h) (by decide), fun h => absurd (show (5 : Int) = 1 from h) (by decide),
    hm0, Or.inl hlow.1, ?_, ?_, ?_⟩
  · show -2 * (-1 : Int) = -2 * (-1 : Int64).toInt; rfl
  · show valL 5 mi.modulus = val mi.modulus; exact vM
  · show valL 5 x = val x; exact vx
  · show valL 5 mi.modulus ≤ BL 5; rw [vM, hbl]; omega
  · show valL 5 x ≤ BL 5; rw [vx, hbl]; omega
  · rfl

theorem jacobi64_spec (chk : Bool) (mi : ModInfo) (hmi : MI mi) (hm0 : N62 mi.modulus.v0 ∨ mi.modulus.v1 = 0)
    (x : S62) (hlow : Low x) (h4 : N62 x.v4) (hx0 : 0 < val x) (hx1 : val x < val mi.modulus) :
    ∃ r, jacobi64_maybe_var chk x mi = some r ∧ (r = 0 ∨ r = jacobiSym (val x) (val mi.modulus).toNat) := by
  obtain ⟨⟨a0, b0⟩, ⟨a1, b1⟩, ⟨a2, b2⟩, ⟨a3, b3⟩⟩ := hlow
  obtain ⟨a4, b4⟩ := h4
  have hnz : (x.v0 ||| x.v1 ||| x.v2 ||| x.v3 ||| x.v4) != 0 := by
    rw [bne_iff_ne]
    intro h
    simp only [Int64.or_eq_zero_iff] at h
    obtain ⟨⟨⟨⟨e0, e1⟩, e2⟩, e3⟩, e4⟩ := h
    simp only [val, e0, e1, e2, e3, e4, Int64.toInt_zero] at hx0
    omega
  unfold jacobi64_maybe_var
  rw [vcheck_bind _ (by simp only [Bool.and_eq_true, decide_eq_true_eq]; omega), vcheck_bind _ hnz]
  apply jloop_spec chk mi hmi x hx0 hx1 _ 0 _ (jinv_init mi hmi hm0 x ⟨⟨a0, b0⟩, ⟨a1, b1⟩, ⟨a2, b2⟩, ⟨a3, b3⟩⟩ ⟨a4, b4⟩ hx1)
  split <;> omega

end MagConst
