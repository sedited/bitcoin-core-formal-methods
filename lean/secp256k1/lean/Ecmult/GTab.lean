import Rep.Jac
import GTable.Glue

namespace Ecmult

open Spec WeierstrassCurve.Affine

theorem P_eq : GTable.P = p := by decide

theorem P_cast : ((GTable.P : ℕ) : F) = 0 := by rw [P_eq]; exact ZMod.natCast_self p

theorem c_mod (a : ℕ) : ((a % GTable.P : ℕ) : F) = (a : F) := by rw [P_eq]; exact ZMod.natCast_mod a p

theorem c_fmul (a b : ℕ) : ((GTable.fmul a b : ℕ) : F) = (a : F) * (b : F) := by
  unfold GTable.fmul; rw [c_mod]; push_cast; rfl

theorem c_fadd (a b : ℕ) : ((GTable.fadd a b : ℕ) : F) = (a : F) + (b : F) := by
  unfold GTable.fadd; rw [c_mod]; push_cast; rfl

theorem c_fsub (a b : ℕ) : ((GTable.fsub a b : ℕ) : F) = (a : F) - (b : F) := by
  unfold GTable.fsub
  have hl : b % GTable.P ≤ a + GTable.P := le_trans (Nat.mod_lt _ (by decide)).le (Nat.le_add_left _ _)
  rw [c_mod, Nat.cast_sub hl, Nat.cast_add, P_cast, c_mod]
  ring

theorem fsub_lt (a b : ℕ) : GTable.fsub a b < GTable.P := Nat.mod_lt _ (by decide)

theorem fmul_lt (a b : ℕ) : GTable.fmul a b < GTable.P := Nat.mod_lt _ (by decide)

theorem c_ne0 (a : ℕ) (ha : a < GTable.P) (h : a ≠ 0) : (a : F) ≠ 0 := by
  intro e
  rw [show (0 : F) = ((0 : ℕ) : F) by simp, ZMod.natCast_eq_natCast_iff', Nat.zero_mod, ← P_eq,
    Nat.mod_eq_of_lt ha] at e
  exact h e

theorem addx_eq (x1 y1 xd yd x3 s : F) (u : x1 - xd ≠ 0) (hs : s * (x1 - xd) = y1 - yd)
    (e : (x3 + x1 + xd) * ((xd - x1) * (xd - x1)) = (yd - y1) * (yd - y1)) : s ^ 2 - x1 - xd = x3 := by
  apply mul_right_cancel₀ (pow_ne_zero 2 u)
  linear_combination (s * (x1 - xd) + (y1 - yd)) * hs - e

theorem addy_eq (x1 y1 xd yd x3 y3 s : F) (u : x1 - xd ≠ 0) (hs : s * (x1 - xd) = y1 - yd)
    (e : (y3 + y1) * (xd - x1) = (yd - y1) * (x1 - x3)) : -(s * (x3 - x1) + y1) = y3 := by
  apply mul_right_cancel₀ u
  linear_combination (x1 - x3) * hs + e

theorem dblx_eq (x1 y1 x3 s : F) (u : 2 * y1 ≠ 0) (hs : s * (2 * y1) = 3 * x1 ^ 2)
    (e : (x3 + 2 * x1) * (2 * y1 * (2 * y1)) = 3 * (x1 * x1) * (3 * (x1 * x1))) : s ^ 2 - x1 - x1 = x3 := by
  apply mul_right_cancel₀ (pow_ne_zero 2 u)
  linear_combination (s * (2 * y1) + 3 * x1 ^ 2) * hs - e

theorem dbly_eq (x1 y1 x3 y3 s : F) (u : 2 * y1 ≠ 0) (hs : s * (2 * y1) = 3 * x1 ^ 2)
    (e : (y3 + y1) * (2 * y1) = 3 * (x1 * x1) * (x1 - x3)) : -(s * (x3 - x1) + y1) = y3 := by
  apply mul_right_cancel₀ u
  linear_combination (x1 - x3) * hs - e

def Rep (q : ℕ × ℕ) (Q : Pt 7) : Prop := q.1 < p ∧ q.2 < p ∧ ∃ h, Q = Point.some (q.1 : F) (q.2 : F) h

theorem some_eq {x y x' y' : F} (h : (Eb 7).toAffine.Nonsingular x y) (hx : x = x') (hy : y = y') :
    ∃ h', (Point.some x y h : Pt 7) = Point.some x' y' h' := by
  subst hx hy; exact ⟨h, rfl⟩

theorem add_step (p1 d q : ℕ × ℕ) (P D : Pt 7) (hp : Rep p1 P) (hd : Rep d D)
    (hok : GTable.addOk p1.1 p1.2 d.1 d.2 q.1 q.2 = true) : Rep q (P + D) := by
  obtain ⟨-, -, hP1, rfl⟩ := hp
  obtain ⟨-, -, hD1, rfl⟩ := hd
  simp only [GTable.addOk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne, ne_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨_, _⟩, hx3⟩, hy3⟩, hu⟩, e1⟩, e2⟩ := hok
  have e1' := congrArg (fun m : ℕ => (m : F)) e1
  have e2' := congrArg (fun m : ℕ => (m : F)) e2
  simp only [c_fmul, c_fadd, c_fsub] at e1' e2'
  have hu' : (d.1 : F) - (p1.1 : F) ≠ 0 := by
    have := c_ne0 _ (fsub_lt _ _) hu
    rwa [c_fsub] at this
  have hx : (p1.1 : F) ≠ (d.1 : F) := fun e => hu' (by rw [e, sub_self])
  have hx' : (p1.1 : F) - (d.1 : F) ≠ 0 := sub_ne_zero.mpr hx
  refine ⟨by rw [← P_eq]; exact hx3, by rw [← P_eq]; exact hy3, ?_⟩
  rw [Point.add_of_X_ne hx]
  have hs : (Eb 7).toAffine.slope (p1.1 : F) (d.1 : F) (p1.2 : F) (d.2 : F) * ((p1.1 : F) - (d.1 : F)) =
      (p1.2 : F) - (d.2 : F) := by
    rw [slope_of_X_ne hx]; exact div_mul_cancel₀ _ hx'
  have hX : (Eb 7).toAffine.addX (p1.1 : F) (d.1 : F) ((Eb 7).toAffine.slope (p1.1 : F) (d.1 : F) (p1.2 : F) (d.2 : F)) =
      (q.1 : F) := by
    simp only [addX, Eb, zero_mul, add_zero, sub_zero]
    exact addx_eq _ _ _ _ _ _ hx' hs e1'
  apply some_eq _ hX
  simp only [addY, negY, negAddY]
  rw [hX]
  simp only [Eb, zero_mul, sub_zero]
  exact addy_eq _ _ _ _ _ _ _ hx' hs e2'

theorem dbl_step (p1 q : ℕ × ℕ) (P : Pt 7) (hp : Rep p1 P)
    (hok : GTable.dblOk p1.1 p1.2 q.1 q.2 = true) : Rep q (P + P) := by
  obtain ⟨-, -, hP1, rfl⟩ := hp
  simp only [GTable.dblOk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne, ne_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨_, _⟩, hx3⟩, hy3⟩, hm⟩, e1⟩, e2⟩ := hok
  have e1' := congrArg (fun m : ℕ => (m : F)) e1
  have e2' := congrArg (fun m : ℕ => (m : F)) e2
  simp only [c_fmul, c_fadd, c_fsub, Nat.cast_ofNat] at e1' e2'
  have hm' : (2 : F) * (p1.2 : F) ≠ 0 := by
    have := c_ne0 _ (fmul_lt _ _) hm
    rwa [c_fmul, Nat.cast_ofNat] at this
  have hy : (p1.2 : F) ≠ (Eb 7).toAffine.negY (p1.1 : F) (p1.2 : F) := by
    simp only [negY, Eb]
    intro e
    apply hm'
    linear_combination e
  refine ⟨by rw [← P_eq]; exact hx3, by rw [← P_eq]; exact hy3, ?_⟩
  rw [Point.add_self_of_Y_ne hy]
  have hs : (Eb 7).toAffine.slope (p1.1 : F) (p1.1 : F) (p1.2 : F) (p1.2 : F) =
      3 * (p1.1 : F) ^ 2 / (2 * (p1.2 : F)) := by
    rw [slope_of_Y_ne rfl hy]
    simp only [negY, Eb]
    congr 1 <;> ring
  have hs2 : 3 * (p1.1 : F) ^ 2 / (2 * (p1.2 : F)) * (2 * (p1.2 : F)) = 3 * (p1.1 : F) ^ 2 :=
    div_mul_cancel₀ _ hm'
  rw [← hs] at hs2
  have hX : (Eb 7).toAffine.addX (p1.1 : F) (p1.1 : F) ((Eb 7).toAffine.slope (p1.1 : F) (p1.1 : F) (p1.2 : F) (p1.2 : F)) =
      (q.1 : F) := by
    simp only [addX, Eb, zero_mul, add_zero, sub_zero]
    exact dblx_eq _ _ _ _ hm' hs2 e1'
  apply some_eq _ hX
  simp only [addY, negY, negAddY]
  rw [hX]
  simp only [Eb, zero_mul, sub_zero]
  exact dbly_eq _ _ _ _ _ hm' hs2 e2'

theorem chain_rep (d : ℕ × ℕ) (D : Pt 7) (hd : Rep d D) :
    ∀ (l : List (ℕ × ℕ)) (p0 : ℕ × ℕ) (P : Pt 7), GTable.chainOk d p0 l = true → Rep p0 P →
      ∀ j (hj : j < l.length), Rep l[j] (P + (j + 1) • D) := by
  intro l
  induction l with
  | nil => intro _ _ _ _ j hj; simp at hj
  | cons q rest ih =>
    intro p0 P hc hp j hj
    simp only [GTable.chainOk, Bool.and_eq_true] at hc
    have hq := add_step p0 d q P D hp hd hc.1
    cases j with
    | zero => simpa using hq
    | succ k =>
      have := ih q (P + D) hc.2 hq k (by simpa using hj)
      simp only [List.getElem_cons_succ]
      convert this using 1
      simp only [add_nsmul, one_nsmul]
      abel

theorem table_rep (t : List (ℕ × ℕ)) (g d : ℕ × ℕ) (Gp : Pt 7) (hne : t ≠ []) (hh : t.head! = g)
    (hc : GTable.chainOk d g t.tail = true) (hg : Rep g Gp) (hd : Rep d (Gp + Gp)) :
    ∀ j (hj : j < t.length), Rep t[j] ((2 * j + 1) • Gp) := by
  intro j hj
  obtain ⟨a, rest, rfl⟩ := List.exists_cons_of_ne_nil hne
  simp only [List.head!_cons] at hh
  subst hh
  cases j with
  | zero => simpa using hg
  | succ k =>
    have := chain_rep _ _ hd rest a Gp hc hg k (by simpa using hj)
    simp only [List.getElem_cons_succ]
    convert this using 1
    rw [show 2 * (k + 1) + 1 = 1 + ((k + 1) + (k + 1)) by ring, add_nsmul, add_nsmul, one_nsmul, nsmul_add]

theorem G_rep : Rep GTable.G G := by
  refine ⟨by decide, by decide, ?_⟩
  exact ⟨_, rfl⟩

theorem D1_rep : Rep GTable.D1 (G + G) := dbl_step _ _ G G_rep GTable.D1_dbl

theorem table1_ne : GTable.table1 ≠ [] := by
  intro e
  have := GTable.t1_len
  rw [e] at this
  simp at this

theorem table1_head : GTable.table1.head! = GTable.G := by
  rw [← GTable.t1_head]
  unfold GTable.table1
  simp only [List.append_assoc]
  obtain ⟨a, rest, e⟩ := List.exists_cons_of_ne_nil (GTable.ne_of_len GTable.T1_0 (by rw [GTable.t1_len0]; decide))
  rw [e]
  rfl

theorem table1_rep (j : ℕ) (hj : j < 8192) :
    Rep (GTable.table1[j]'(by rw [GTable.t1_len]; exact hj)) ((2 * j + 1) • G) :=
  table_rep _ _ _ G table1_ne table1_head GTable.table1_chain G_rep D1_rep j _

end Ecmult
