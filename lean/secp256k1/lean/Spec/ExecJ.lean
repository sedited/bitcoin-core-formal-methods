import Spec.Exec
import Rep.Jac
import Rep.NoY

namespace Spec

def mm (a b : ℕ) : ℕ := a * b % p

def ad (a b : ℕ) : ℕ := (a + b) % p

def sb (a b : ℕ) : ℕ := (a + (p - b % p)) % p

def inv2 : ℕ := (p + 1) / 2

abbrev JP := ℕ × ℕ × ℕ

def dblJf (X Y Z : ℕ) : JP :=
  let L := mm (mm 3 (mm X X)) inv2
  let S := mm Y Y
  let T := sb 0 (mm X S)
  let X3 := ad (mm L L) (ad T T)
  (X3, sb 0 (ad (mm L (ad X3 T)) (mm S S)), mm Y Z)

def dblJ : JP → JP
  | (X, Y, Z) => if Z = 0 ∨ Y = 0 then (0, 0, 0) else dblJf X Y Z

def hJ (X1 Z1 X2 Z2 : ℕ) : ℕ := sb (mm X2 (mm Z1 Z1)) (mm X1 (mm Z2 Z2))

def iJ (Y1 Z1 Y2 Z2 : ℕ) : ℕ := sb (mm Y1 (mm Z2 (mm Z2 Z2))) (mm Y2 (mm Z1 (mm Z1 Z1)))

def addJf (X1 Y1 Z1 X2 Y2 Z2 : ℕ) : JP :=
  let u1 := mm X1 (mm Z2 Z2)
  let s1 := mm Y1 (mm Z2 (mm Z2 Z2))
  let h := hJ X1 Z1 X2 Z2
  let i := iJ Y1 Z1 Y2 Z2
  let h2 := mm h h
  let h3 := mm h2 h
  let uh := mm u1 h2
  let X3 := sb (sb (mm i i) h3) (ad uh uh)
  (X3, sb (mm (sb X3 uh) i) (mm h3 s1), mm (mm Z1 Z2) h)

def addJ : JP → JP → JP
  | (X1, Y1, Z1), (X2, Y2, Z2) =>
    if Z1 = 0 then (X2, Y2, Z2)
    else if Z2 = 0 then (X1, Y1, Z1)
    else if hJ X1 Z1 X2 Z2 = 0 then (if iJ Y1 Z1 Y2 Z2 = 0 then dblJ (X1, Y1, Z1) else (0, 0, 0))
    else addJf X1 Y1 Z1 X2 Y2 Z2

def smulJAux : ℕ → ℕ → JP → JP → JP
  | 0, _, _, acc => acc
  | f + 1, k, b, acc => if k = 0 then acc else smulJAux f (k / 2) (dblJ b) (if k % 2 = 1 then addJ acc b else acc)

def smulJ (k : ℕ) (P : JP) : JP := smulJAux 300 k P (0, 0, 0)

def toAff : JP → EP
  | (X, Y, Z) =>
    if Z = 0 then none
    else
      let zi := invMod p Z
      let zi2 := mm zi zi
      some (mm X zi2, mm Y (mm zi2 zi))

def ofAff : EP → JP
  | none => (0, 0, 0)
  | some (x, y) => (x, y, 1)

def RepJ (P : JP) (Q : Pt 7) : Prop :=
  P.1 < p ∧ P.2.1 < p ∧ P.2.2 < p ∧ (P.2.2 ≠ 0 → OnJ 7 P.1 P.2.1 P.2.2) ∧ Q = ptJ 7 P.1 P.2.1 P.2.2

theorem mm_cast (a b : ℕ) : ((mm a b : ℕ) : F) = a * b := by simp [mm]

theorem ad_cast (a b : ℕ) : ((ad a b : ℕ) : F) = a + b := by simp [ad]

theorem sb_cast (a b : ℕ) : ((sb a b : ℕ) : F) = a - b := by
  have h : b % p ≤ p := (Nat.mod_lt _ (by decide)).le
  simp [sb, Nat.cast_sub h]
  ring

theorem inv2_cast : ((inv2 : ℕ) : F) = 1 / 2 := by
  rw [eq_div_iff two_ne]
  have : ((inv2 * 2 : ℕ) : F) = ((1 : ℕ) : F) := by
    rw [ZMod.natCast_eq_natCast_iff']
    decide
  simpa using this

theorem mm_lt (a b : ℕ) : mm a b < p := Nat.mod_lt _ (by decide)

theorem ad_lt (a b : ℕ) : ad a b < p := Nat.mod_lt _ (by decide)

theorem sb_lt (a b : ℕ) : sb a b < p := Nat.mod_lt _ (by decide)

theorem cast_eq_zero {a : ℕ} (h : a < p) : (a : F) = 0 ↔ a = 0 := by
  rw [show (0 : F) = ((0 : ℕ) : F) by simp, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt h]
  simp

theorem repJ_zero : RepJ (0, 0, 0) 0 := by
  refine ⟨by decide, by decide, by decide, fun h => absurd rfl h, ?_⟩
  simp [ptJ_zero]

theorem seven_ne' : (7 : F) ≠ 0 := seven_ne

theorem dblJ_rep (P : JP) (Q : Pt 7) (h : RepJ P Q) : RepJ (dblJ P) (Q + Q) := by
  obtain ⟨X, Y, Z⟩ := P
  obtain ⟨hX, hY, hZ, hon, rfl⟩ := h
  simp only at hX hY hZ hon
  by_cases hc : Z = 0 ∨ Y = 0
  · simp only [dblJ]
    rw [ite_eq_left hc]
    rcases hc with hc | hc
    · subst hc
      simp only [Nat.cast_zero, ptJ_zero, add_zero]
      exact repJ_zero
    · subst hc
      by_cases hz : Z = 0
      · subst hz
        simp only [Nat.cast_zero, ptJ_zero, add_zero]
        exact repJ_zero
      · exfalso
        have hz' : (Z : F) ≠ 0 := fun e => hz ((cast_eq_zero hZ).mp e)
        have := y_ne_zero 1 X 0 Z one_ne_zero hz' (by simpa using hon hz)
        simp at this
  · simp only [dblJ]
    rw [ite_eq_right hc]
    simp only [not_or] at hc
    obtain ⟨hz, hy⟩ := hc
    have hz' : (Z : F) ≠ 0 := fun e => hz ((cast_eq_zero hZ).mp e)
    have hy' : (Y : F) ≠ 0 := fun e => hy ((cast_eq_zero hY).mp e)
    have hon' := hon hz
    have key := ptJ_dbl_eq 7 X Y Z (dblJf X Y Z).1 (dblJf X Y Z).2.1 (dblJf X Y Z).2.2 seven_ne hz' hy' hon'
      (by simp only [dblJf, mm_cast, ad_cast, sb_cast, inv2_cast]; ring)
      (by simp only [dblJf, mm_cast, ad_cast, sb_cast, inv2_cast]; ring) (by simp only [dblJf, mm_cast])
    exact ⟨ad_lt _ _, sb_lt _ _, mm_lt _ _, fun _ => key.1, key.2.symm⟩

theorem addJ_rep (P1 P2 : JP) (Q1 Q2 : Pt 7) (h1 : RepJ P1 Q1) (h2 : RepJ P2 Q2) : RepJ (addJ P1 P2) (Q1 + Q2) := by
  obtain ⟨X1, Y1, Z1⟩ := P1
  obtain ⟨X2, Y2, Z2⟩ := P2
  have h1' := h1
  have h2' := h2
  obtain ⟨hX1, hY1, hZ1, hon1, rfl⟩ := h1
  obtain ⟨hX2, hY2, hZ2, hon2, rfl⟩ := h2
  simp only at hX1 hY1 hZ1 hon1 hX2 hY2 hZ2 hon2
  by_cases z1 : Z1 = 0
  · subst z1
    simp only [addJ, ite_true, Nat.cast_zero, ptJ_zero, zero_add]
    exact h2'
  by_cases z2 : Z2 = 0
  · subst z2
    simp only [addJ, z1, ite_false, ite_true, Nat.cast_zero, ptJ_zero, add_zero]
    exact h1'
  have z1' : (Z1 : F) ≠ 0 := fun e => z1 ((cast_eq_zero hZ1).mp e)
  have z2' : (Z2 : F) ≠ 0 := fun e => z2 ((cast_eq_zero hZ2).mp e)
  have hc : ((hJ X1 Z1 X2 Z2 : ℕ) : F) = X2 * Z1 ^ 2 - X1 * Z2 ^ 2 := by
    simp only [hJ, mm_cast, sb_cast]; ring
  have ic : ((iJ Y1 Z1 Y2 Z2 : ℕ) : F) = Y1 * Z2 ^ 3 - Y2 * Z1 ^ 3 := by
    simp only [iJ, mm_cast, sb_cast]; ring
  by_cases hh : hJ X1 Z1 X2 Z2 = 0
  · have hh' : (X2 : F) * Z1 ^ 2 - X1 * Z2 ^ 2 = 0 := by rw [← hc, hh, Nat.cast_zero]
    by_cases ii : iJ Y1 Z1 Y2 Z2 = 0
    · have ii' : (Y1 : F) * Z2 ^ 3 - Y2 * Z1 ^ 3 = 0 := by rw [← ic, ii, Nat.cast_zero]
      simp only [addJ, z1, z2, hh, ii, ite_false, ite_true]
      rw [← ptJ_eq_of 7 _ _ _ _ _ _ z1' z2' hh' ii']
      exact dblJ_rep _ _ h1'
    · have ii' : (Y1 : F) * Z2 ^ 3 - Y2 * Z1 ^ 3 ≠ 0 := by
        rw [← ic]; exact fun e => ii ((cast_eq_zero (sb_lt _ _)).mp e)
      simp only [addJ, z1, z2, hh, ii, ite_false, ite_true]
      rw [ptJ_add_opp 7 _ _ _ _ _ _ seven_ne z1' z2' (hon1 z1) (hon2 z2) hh' ii']
      exact repJ_zero
  · have hh' : (X2 : F) * Z1 ^ 2 - X1 * Z2 ^ 2 ≠ 0 := by
      rw [← hc]; exact fun e => hh ((cast_eq_zero (sb_lt _ _)).mp e)
    simp only [addJ, z1, z2, hh, ite_false]
    have key := ptJ_add_eq 7 X1 Y1 Z1 X2 Y2 Z2 (X1 * Z2 ^ 2) (Y1 * Z2 ^ 3) (X2 * Z1 ^ 2 - X1 * Z2 ^ 2)
      (Y1 * Z2 ^ 3 - Y2 * Z1 ^ 3) (addJf X1 Y1 Z1 X2 Y2 Z2).1 (addJf X1 Y1 Z1 X2 Y2 Z2).2.1
      (addJf X1 Y1 Z1 X2 Y2 Z2).2.2 seven_ne z1' z2' (hon1 z1) (hon2 z2) rfl rfl rfl rfl hh'
      (by simp only [addJf, mm_cast, ad_cast, sb_cast, hc, ic]; ring)
      (by simp only [addJf, mm_cast, ad_cast, sb_cast, hc, ic]; ring)
      (by simp only [addJf, mm_cast, hc])
    exact ⟨sb_lt _ _, sb_lt _ _, mm_lt _ _, fun _ => key.1, key.2.symm⟩

theorem smulJAux_rep (f : ℕ) : ∀ (k : ℕ) (b acc : JP) (B A : Pt 7), RepJ b B → RepJ acc A → k < 2 ^ f →
    RepJ (smulJAux f k b acc) (A + k • B) := by
  induction f with
  | zero =>
    intro k b acc B A _ ha hk
    have : k = 0 := by simpa using hk
    subst this
    simpa [smulJAux] using ha
  | succ f ih =>
    intro k b acc B A hb ha hk
    by_cases k0 : k = 0
    · subst k0
      simpa [smulJAux] using ha
    · simp only [smulJAux, k0, ite_false]
      have hb2 := dblJ_rep b B hb
      have hk2 : k / 2 < 2 ^ f := by rw [Nat.pow_succ] at hk; omega
      have e : A + k • B = (A + (k % 2) • B) + (k / 2) • (B + B) := by
        rw [← two_nsmul, smul_smul, add_assoc, ← add_nsmul]
        congr 2
        omega
      rw [e]
      apply ih _ _ _ _ _ hb2 _ hk2
      by_cases hk1 : k % 2 = 1
      · rw [ite_eq_left hk1, hk1, one_nsmul]
        exact addJ_rep _ _ _ _ ha hb
      · rw [ite_eq_right hk1, show k % 2 = 0 by omega, zero_nsmul, add_zero]
        exact ha

theorem smulJ_rep (k : ℕ) (P : JP) (Q : Pt 7) (h : RepJ P Q) (hk : k < 2 ^ 300) : RepJ (smulJ k P) (k • Q) := by
  have := smulJAux_rep 300 k P (0, 0, 0) Q 0 h repJ_zero hk
  rwa [zero_add] at this

theorem ofAff_rep (e : EP) (Q : Pt 7) (h : Rep e Q) : RepJ (ofAff e) Q := by
  rcases e with _ | ⟨x, y⟩
  · simp only [Rep] at h
    subst h
    exact repJ_zero
  · obtain ⟨hx, hy, hns, rfl⟩ := h
    have hq := (nonsingular_iff 7 x y seven_ne).mp hns
    show RepJ (x, y, 1) _
    refine ⟨hx, hy, show 1 < p by decide, fun _ => ?_, ?_⟩
    · simp only [Nat.cast_one]
      unfold OnJ
      rw [hq]; ring
    · simp only [Nat.cast_one]
      have := ptJ_some' (b := 7) (x := (x : F)) (y := (y : F)) (Z := 1) seven_ne one_ne_zero hq
      simp only [one_pow, mul_one] at this
      exact this.symm

theorem toAff_rep (P : JP) (Q : Pt 7) (h : RepJ P Q) : Rep (toAff P) Q := by
  obtain ⟨X, Y, Z⟩ := P
  obtain ⟨hX, hY, hZ, hon, rfl⟩ := h
  simp only at hX hY hZ hon
  by_cases z : Z = 0
  · subst z
    simp only [toAff, ite_true, Rep, Nat.cast_zero, ptJ_zero]
  · have z' : (Z : F) ≠ 0 := fun e => z ((cast_eq_zero hZ).mp e)
    simp only [toAff, z, ite_false]
    refine ⟨mm_lt _ _, mm_lt _ _, ?_⟩
    have hi : ((invMod p Z : ℕ) : F) = (Z : F)⁻¹ := invMod_eq p Z (by decide) (by decide)
    rw [ptJ_some seven_ne z' (hon z)]
    refine ⟨?_, ?_⟩
    · rw [nonsingular_iff _ _ _ seven_ne]
      simp only [mm_cast, hi]
      have e1 : (Y : F) * ((Z : F)⁻¹ * (Z : F)⁻¹ * (Z : F)⁻¹) = Y / Z ^ 3 := by field_simp
      have e2 : (X : F) * ((Z : F)⁻¹ * (Z : F)⁻¹) = X / Z ^ 2 := by field_simp
      rw [e1, e2]
      exact jac_on 7 X Y Z z' (hon z)
    · congr 1
      · simp only [mm_cast, hi]; field_simp
      · simp only [mm_cast, hi]; field_simp

end Spec
