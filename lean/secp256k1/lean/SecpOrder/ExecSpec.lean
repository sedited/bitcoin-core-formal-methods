import SecpOrder.Exec

namespace SecpOrder

open Spec (p n Gx Gy G Eb Pt p_prime n_prime seven_ne two_ne)

open WeierstrassCurve WeierstrassCurve.Affine

theorem lt_p_of_mod (a : ℕ) : a % p < p := Nat.mod_lt _ p_prime.pos

theorem cast_fm (a b : ℕ) : ((fm a b : ℕ) : ZMod p) = a * b := by
  rw [fm, ZMod.natCast_mod, Nat.cast_mul]

theorem cast_fa (a b : ℕ) : ((fa a b : ℕ) : ZMod p) = a + b := by
  rw [fa, ZMod.natCast_mod, Nat.cast_add]

theorem cast_fs (a b : ℕ) (hb : b ≤ p) : ((fs a b : ℕ) : ZMod p) = a - b := by
  rw [fs, ZMod.natCast_mod, Nat.cast_add, Nat.cast_sub hb, ZMod.natCast_self]
  ring

theorem cast_fneg (a : ℕ) (ha : a ≤ p) : ((fneg a : ℕ) : ZMod p) = -a := by
  rw [fneg, ZMod.natCast_mod, Nat.cast_sub ha, ZMod.natCast_self, zero_sub]

theorem inv_eq_pow (x : ZMod p) : x⁻¹ = x ^ (p - 2) := by
  by_cases hx : x = 0
  · subst hx
    rw [inv_zero, zero_pow (by decide +kernel)]
  · have h := ZMod.pow_card_sub_one_eq_one hx
    have hp : p - 1 = (p - 2) + 1 := by decide +kernel
    rw [hp, pow_succ] at h
    exact (eq_inv_of_mul_eq_one_left h).symm

theorem cast_fi (a : ℕ) : ((fi a : ℕ) : ZMod p) = (a : ZMod p)⁻¹ := by
  rw [fi, Prime.powMod_spec _ _ _ (by decide +kernel), ZMod.natCast_mod, Nat.cast_pow, inv_eq_pow]

theorem fm_lt (a b : ℕ) : fm a b < p := lt_p_of_mod _
theorem fa_lt (a b : ℕ) : fa a b < p := lt_p_of_mod _
theorem fs_lt (a b : ℕ) : fs a b < p := lt_p_of_mod _
theorem fneg_lt (a : ℕ) : fneg a < p := lt_p_of_mod _

def liftN : Option (ℕ × ℕ) → Option (ZMod p × ZMod p) :=
  Option.map fun q => ((q.1 : ZMod p), (q.2 : ZMod p))

def Red (q : Option (ℕ × ℕ)) : Prop := ∀ a b, q = some (a, b) → a < p ∧ b < p

def toOpt : Pt 7 → Option (ZMod p × ZMod p)
  | .zero => none
  | .some x y _ => some (x, y)

theorem toOpt_eq_none {P : Pt 7} : toOpt P = none ↔ P = 0 := by
  rcases P with _ | ⟨x, y, h⟩
  · exact ⟨fun _ => rfl, fun _ => rfl⟩
  · exact ⟨fun h' => by simp [toOpt] at h', fun h' => absurd h' (Point.some_ne_zero h)⟩

def addZ : Option (ZMod p × ZMod p) → Option (ZMod p × ZMod p) → Option (ZMod p × ZMod p)
  | none, q => q
  | some a, none => some a
  | some (x1, y1), some (x2, y2) =>
    if x1 = x2 ∧ y1 = (Eb 7).toAffine.negY x2 y2 then none
    else some ((Eb 7).toAffine.addX x1 x2 ((Eb 7).toAffine.slope x1 x2 y1 y2),
      (Eb 7).toAffine.addY x1 x2 y1 ((Eb 7).toAffine.slope x1 x2 y1 y2))

theorem toOpt_add (P Q : Pt 7) : toOpt (P + Q) = addZ (toOpt P) (toOpt Q) := by
  rcases P with _ | ⟨x1, y1, h1⟩ <;> rcases Q with _ | ⟨x2, y2, h2⟩
  · rfl
  · rfl
  · rfl
  · by_cases hxy : x1 = x2 ∧ y1 = (Eb 7).toAffine.negY x2 y2
    · rw [Point.add_of_Y_eq hxy.1 hxy.2]
      simp only [toOpt, addZ, ite_eq_left hxy]
    · rw [Point.add_some hxy]
      simp only [toOpt, addZ, ite_eq_right hxy]

def slN (x1 y1 x2 y2 : ℕ) : ℕ :=
  if x1 = x2 then fm (fm 3 (fm x1 x1)) (fi (fs y1 (fneg y1))) else fm (fs y1 y2) (fi (fs x1 x2))

theorem addN_some {x1 y1 x2 y2 : ℕ} (h : ¬(x1 = x2 ∧ y1 = fneg y2)) :
    addN (some (x1, y1)) (some (x2, y2)) =
      some (fs (fs (fm (slN x1 y1 x2 y2) (slN x1 y1 x2 y2)) x1) x2,
        fneg (fa (fm (slN x1 y1 x2 y2) (fs (fs (fs (fm (slN x1 y1 x2 y2) (slN x1 y1 x2 y2)) x1) x2) x1)) y1)) := by
  rw [addN, ite_eq_right h]
  rfl

theorem cast_slN {x1 y1 x2 y2 : ℕ} (h1 : x1 < p) (h1' : y1 < p) (h2 : x2 < p) (h2' : y2 < p)
    (hxy : ¬((x1 : ZMod p) = x2 ∧ (y1 : ZMod p) = (Eb 7).toAffine.negY x2 y2)) :
    ((slN x1 y1 x2 y2 : ℕ) : ZMod p) = (Eb 7).toAffine.slope x1 x2 y1 y2 := by
  unfold slN slope
  by_cases hx : x1 = x2
  · have hx' : (x1 : ZMod p) = x2 := by rw [hx]
    have hy : ¬((y1 : ZMod p) = (Eb 7).toAffine.negY x2 y2) := fun e => hxy ⟨hx', e⟩
    rw [ite_eq_left hx, ite_eq_left hx', ite_eq_right hy, cast_fm, cast_fm, cast_fm, cast_fi,
      cast_fs _ _ (fneg_lt _).le, cast_fneg _ h1'.le]
    simp only [negY, Eb7_a₁, Eb7_a₂, Eb7_a₃, Eb7_a₄]
    push_cast
    ring
  · have hx' : ¬((x1 : ZMod p) = x2) := by rwa [natCast_eq_iff h1 h2]
    rw [ite_eq_right hx, ite_eq_right hx', cast_fm, cast_fi, cast_fs _ _ h2'.le, cast_fs _ _ h2.le]
    ring

theorem addN_spec {q1 q2 : Option (ℕ × ℕ)} (h1 : Red q1) (h2 : Red q2) :
    Red (addN q1 q2) ∧ liftN (addN q1 q2) = addZ (liftN q1) (liftN q2) := by
  rcases q1 with _ | ⟨x1, y1⟩ <;> rcases q2 with _ | ⟨x2, y2⟩
  · exact ⟨h2, rfl⟩
  · exact ⟨h2, rfl⟩
  · exact ⟨h1, rfl⟩
  · obtain ⟨hx1, hy1⟩ := h1 x1 y1 rfl
    obtain ⟨hx2, hy2⟩ := h2 x2 y2 rfl
    have hc : (x1 = x2 ∧ y1 = fneg y2) ↔ ((x1 : ZMod p) = x2 ∧ (y1 : ZMod p) = (Eb 7).toAffine.negY x2 y2) := by
      have e : (Eb 7).toAffine.negY (x2 : ZMod p) y2 = ((fneg y2 : ℕ) : ZMod p) := by
        rw [cast_fneg _ hy2.le]
        simp only [negY, Eb7_a₁, Eb7_a₃]
        ring
      rw [e, natCast_eq_iff hx1 hx2, natCast_eq_iff hy1 (fneg_lt _)]
    by_cases hxy : x1 = x2 ∧ y1 = fneg y2
    · refine ⟨?_, ?_⟩
      · intro a b e
        simp [addN, ite_eq_left hxy] at e
      · simp only [addN, ite_eq_left hxy, liftN, Option.map_some, addZ, ite_eq_left (hc.mp hxy)]
        rfl
    · have hxy' := mt hc.mpr hxy
      rw [addN_some hxy]
      refine ⟨?_, ?_⟩
      · intro a b e
        simp only [Option.some.injEq, Prod.mk.injEq] at e
        rw [← e.1, ← e.2]
        exact ⟨fs_lt _ _, fneg_lt _⟩
      · simp only [liftN, Option.map_some, addZ, ite_eq_right hxy']
        rw [cast_fneg _ (fa_lt _ _).le, cast_fa, cast_fm, cast_fs _ _ hx1.le, cast_fs _ _ hx2.le,
          cast_fs _ _ hx1.le, cast_fm, cast_slN hx1 hy1 hx2 hy2 hxy']
        simp only [addX, addY, negAddY, negY, Eb7_a₁, Eb7_a₂, Eb7_a₃]
        simp only [Option.some.injEq, Prod.mk.injEq]
        constructor <;> ring

theorem mulN_spec : ∀ (f k : ℕ) (q : Option (ℕ × ℕ)) (P : Pt 7), Red q → liftN q = toOpt P →
    k < 2 ^ f → Red (mulN f k q) ∧ liftN (mulN f k q) = toOpt (k • P) := by
  intro f
  induction f with
  | zero =>
    intro k q P _ _ hk
    have hk0 : k = 0 := by omega
    subst hk0
    refine ⟨fun a b e => by simp [mulN] at e, ?_⟩
    rw [zero_nsmul]
    rfl
  | succ f ih =>
    intro k q P hq hP hk
    by_cases hk0 : k = 0
    · subst hk0
      refine ⟨fun a b e => by simp [mulN] at e, ?_⟩
      rw [zero_nsmul]
      rfl
    obtain ⟨hR2, hL2⟩ := addN_spec hq hq
    rw [hP, ← toOpt_add] at hL2
    have hk2 : k / 2 < 2 ^ f := by rw [pow_succ] at hk; omega
    obtain ⟨hR3, hL3⟩ := ih (k / 2) (addN q q) (P + P) hR2 hL2 hk2
    have hkP : k • P = (k / 2) • (P + P) + (k % 2) • P := by
      rw [nsmul_add, ← add_nsmul, ← add_nsmul]
      congr 1
      omega
    simp only [mulN, ite_eq_right hk0]
    by_cases hodd : k % 2 = 1
    · rw [ite_eq_left hodd]
      obtain ⟨hR4, hL4⟩ := addN_spec hR3 hq
      refine ⟨hR4, ?_⟩
      rw [hL4, hL3, hP, ← toOpt_add, hkP, hodd, one_nsmul]
    · rw [ite_eq_right hodd]
      refine ⟨hR3, ?_⟩
      rw [hL3, hkP, show k % 2 = 0 by omega, zero_nsmul, add_zero]

end SecpOrder
