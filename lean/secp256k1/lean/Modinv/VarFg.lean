import Modinv.VarImpl
import Modinv.Fg

namespace Modinv

open Divsteps

def LC (a : Int64) : Prop := -2 ^ 62 ≤ a.toInt ∧ a.toInt ≤ 2 ^ 62

def LimbsC (len : Int) (x : S62) : Prop :=
  (0 < len → LC x.v0) ∧ (1 < len → LC x.v1) ∧ (2 < len → LC x.v2) ∧ (3 < len → LC x.v3) ∧ (4 < len → LC x.v4)

def NormL (len : Int) (x : S62) : Prop :=
  (1 < len → N62 x.v0) ∧ (2 < len → N62 x.v1) ∧ (3 < len → N62 x.v2) ∧ (4 < len → N62 x.v3)

theorem lin1c {a x : Int} (ha : a.natAbs ≤ 2 ^ 62) (hx : -2 ^ 62 ≤ x ∧ x ≤ 2 ^ 62) :
    -2 ^ 124 ≤ a * x ∧ a * x ≤ 2 ^ 124 := by
  have := abs_mul_le ha (show x.natAbs ≤ 2 ^ 62 by omega)
  omega

theorem lin2c {a b x y : Int} (hab : a.natAbs + b.natAbs ≤ 2 ^ 62) (hx : -2 ^ 62 ≤ x ∧ x ≤ 2 ^ 62)
    (hy : -2 ^ 62 ≤ y ∧ y ≤ 2 ^ 62) : -2 ^ 124 ≤ a * x + b * y ∧ a * x + b * y ≤ 2 ^ 124 := by
  have h1 := abs_mul_le (Nat.le_refl a.natAbs) (show x.natAbs ≤ 2 ^ 62 by omega)
  have h2 := abs_mul_le (Nat.le_refl b.natAbs) (show y.natAbs ≤ 2 ^ 62 by omega)
  have h3 : a.natAbs * 2 ^ 62 + b.natAbs * 2 ^ 62 ≤ 2 ^ 62 * 2 ^ 62 := by
    rw [← Nat.add_mul]; exact Nat.mul_le_mul_right _ hab
  omega

theorem getv0 (x : S62) : getv x 0 = some x.v0 := rfl
theorem getv1 (x : S62) : getv x 1 = some x.v1 := rfl
theorem getv2 (x : S62) : getv x 2 = some x.v2 := rfl
theorem getv3 (x : S62) : getv x 3 = some x.v3 := rfl
theorem getv4 (x : S62) : getv x 4 = some x.v4 := rfl

theorem getvc1 (x : S62) : getv x ((1 : Nat) : Int) = some x.v1 := rfl
theorem setvc1 (x : S62) (a : Int64) : setv x (((1 : Nat) : Int) - 1) a = some { x with v0 := a } := rfl
theorem getvc2 (x : S62) : getv x ((2 : Nat) : Int) = some x.v2 := rfl
theorem setvc2 (x : S62) (a : Int64) : setv x (((2 : Nat) : Int) - 1) a = some { x with v1 := a } := rfl
theorem getvc3 (x : S62) : getv x ((3 : Nat) : Int) = some x.v3 := rfl
theorem setvc3 (x : S62) (a : Int64) : setv x (((3 : Nat) : Int) - 1) a = some { x with v2 := a } := rfl
theorem getvc4 (x : S62) : getv x ((4 : Nat) : Int) = some x.v4 := rfl
theorem setvc4 (x : S62) (a : Int64) : setv x (((4 : Nat) : Int) - 1) a = some { x with v3 := a } := rfl
theorem setvl1 (x : S62) (a : Int64) : setv x ((1 : Int) - 1) a = some { x with v0 := a } := rfl
theorem setvl2 (x : S62) (a : Int64) : setv x ((2 : Int) - 1) a = some { x with v1 := a } := rfl
theorem setvl3 (x : S62) (a : Int64) : setv x ((3 : Int) - 1) a = some { x with v2 := a } := rfl
theorem setvl4 (x : S62) (a : Int64) : setv x ((4 : Int) - 1) a = some { x with v3 := a } := rfl
theorem setvl5 (x : S62) (a : Int64) : setv x ((5 : Int) - 1) a = some { x with v4 := a } := rfl

theorem fg_loop_stop (chk : Bool) (len : Int) (u v q r : Int64) (i : Nat) (cf cg : Int) (f g : S62)
    (h : ¬ (i : Int) < len) : fg_loop chk len u v q r i cf cg f g = some (cf, cg, f, g) := by
  rw [fg_loop]; simp only [h, ite_false]; rfl

theorem fg_loop_go (chk : Bool) (len : Int) (u v q r : Int64) (i : Nat) (cf cg : Int) (f g : S62)
    (h : (i : Int) < len) : fg_loop chk len u v q r i cf cg f g = (do
      let M62 : UInt64 := (0xFFFFFFFFFFFFFFFF : UInt64) >>> 2
      let fi ← getv f i
      let gi ← getv g i
      let cf ← i128_accum_mul chk cf u fi
      let cf ← i128_accum_mul chk cf v gi
      let cg ← i128_accum_mul chk cg q fi
      let cg ← i128_accum_mul chk cg r gi
      let f ← setv f (i - 1) (i128_to_u64 cf &&& M62).toInt64
      let cf ← i128_rshift chk cf 62
      let g ← setv g (i - 1) (i128_to_u64 cg &&& M62).toInt64
      let cg ← i128_rshift chk cg 62
      fg_loop chk len u v q r (i + 1) cf cg f g) := by
  rw [fg_loop]; simp only [h, ite_true]

theorem obind_some {α β : Type} (a : α) (f : α → Option β) : (some a >>= f) = f a := rfl

macro "fstep" : tactic => `(tactic| first
  | (simp only [Nat.reduceAdd, bind_assoc])
  | (rw [fg_loop_go _ _ _ _ _ _ _ _ _ _ _ (by decide)]; (try dsimp only))
  | (rw [fg_loop_stop _ _ _ _ _ _ _ _ _ _ _ (by decide)])
  | (rw [getv0, obind_some]) | (rw [getvc1, obind_some]) | (rw [getvc2, obind_some]) | (rw [getvc3, obind_some]) | (rw [getvc4, obind_some]) | (rw [setvc1, obind_some]) | (rw [setvc2, obind_some]) | (rw [setvc3, obind_some]) | (rw [setvc4, obind_some]) | (rw [setvl1, obind_some]) | (rw [setvl2, obind_some]) | (rw [setvl3, obind_some]) | (rw [setvl4, obind_some]) | (rw [setvl5, obind_some])
  | (rw [obind_some]) | mstep)

set_option maxHeartbeats 8000000 in
theorem update_fg_62_var_spec (chk : Bool) (len : Int) (hl : 1 ≤ len ∧ len ≤ 5) (f g : S62) (t : Trans)
    (hf : LimbsC len f) (hg : LimbsC len g)
    (huv : t.u.toInt.natAbs + t.v.toInt.natAbs ≤ 2 ^ 62) (hqr : t.q.toInt.natAbs + t.r.toInt.natAbs ≤ 2 ^ 62)
    (h0f : (t.u.toInt * f.v0.toInt + t.v.toInt * g.v0.toInt) % 2 ^ 62 = 0)
    (h0g : (t.q.toInt * f.v0.toInt + t.r.toInt * g.v0.toInt) % 2 ^ 62 = 0) :
    ∃ f' g', update_fg_62_var chk len f g t = some (f', g') ∧
      2 ^ 62 * valL len f' = t.u.toInt * valL len f + t.v.toInt * valL len g ∧
      2 ^ 62 * valL len g' = t.q.toInt * valL len f + t.r.toInt * valL len g ∧
      NormL len f' ∧ NormL len g' := by
  obtain ⟨hf0, hf1, hf2, hf3, hf4⟩ := hf
  obtain ⟨hg0, hg1, hg2, hg3, hg4⟩ := hg
  simp only [LC] at *
  have hu : t.u.toInt.natAbs ≤ 2 ^ 62 := by omega
  have hv : t.v.toInt.natAbs ≤ 2 ^ 62 := by omega
  have hq : t.q.toInt.natAbs ≤ 2 ^ 62 := by omega
  have hr : t.r.toInt.natAbs ≤ 2 ^ 62 := by omega
  have pu0 := fun h => lin1c hu (hf0 h)
  have pv0 := fun h => lin1c hv (hg0 h)
  have pq0 := fun h => lin1c hq (hf0 h)
  have pr0 := fun h => lin1c hr (hg0 h)
  have sf0 := fun h => lin2c huv (hf0 h) (hg0 h)
  have sg0 := fun h => lin2c hqr (hf0 h) (hg0 h)
  have pu1 := fun h => lin1c hu (hf1 h)
  have pv1 := fun h => lin1c hv (hg1 h)
  have pq1 := fun h => lin1c hq (hf1 h)
  have pr1 := fun h => lin1c hr (hg1 h)
  have sf1 := fun h => lin2c huv (hf1 h) (hg1 h)
  have sg1 := fun h => lin2c hqr (hf1 h) (hg1 h)
  have pu2 := fun h => lin1c hu (hf2 h)
  have pv2 := fun h => lin1c hv (hg2 h)
  have pq2 := fun h => lin1c hq (hf2 h)
  have pr2 := fun h => lin1c hr (hg2 h)
  have sf2 := fun h => lin2c huv (hf2 h) (hg2 h)
  have sg2 := fun h => lin2c hqr (hf2 h) (hg2 h)
  have pu3 := fun h => lin1c hu (hf3 h)
  have pv3 := fun h => lin1c hv (hg3 h)
  have pq3 := fun h => lin1c hq (hf3 h)
  have pr3 := fun h => lin1c hr (hg3 h)
  have sf3 := fun h => lin2c huv (hf3 h) (hg3 h)
  have sg3 := fun h => lin2c hqr (hf3 h) (hg3 h)
  have pu4 := fun h => lin1c hu (hf4 h)
  have pv4 := fun h => lin1c hv (hg4 h)
  have pq4 := fun h => lin1c hq (hf4 h)
  have pr4 := fun h => lin1c hr (hg4 h)
  have sf4 := fun h => lin2c huv (hf4 h) (hg4 h)
  have sg4 := fun h => lin2c hqr (hf4 h) (hg4 h)
  clear hf0 hf1 hf2 hf3 hf4 hg0 hg1 hg2 hg3 hg4
  rcases (by omega : len = 1 ∨ len = 2 ∨ len = 3 ∨ len = 4 ∨ len = 5) with rfl | rfl | rfl | rfl | rfl <;>
  simp only [Int.reduceLT, true_implies, false_implies] at * <;>
  simp only [update_fg_62_var] <;>
  rw [vcheck_bind _ (by decide)] <;>
  (repeat fstep) <;>
  refine ⟨_, _, rfl, ?_⟩ <;>
  simp only [valL, NormL, N62, low62, Int.reduceLT, ite_true, ite_false, true_implies, false_implies, Int.add_zero,
    and_true] <;>
  rw [toInt_ofInt_of (by omega), toInt_ofInt_of (by omega)] <;>
  (try simp only [Int.mul_add, Int.mul_left_comm t.u.toInt, Int.mul_left_comm t.v.toInt, Int.mul_left_comm t.q.toInt,
    Int.mul_left_comm t.r.toInt]) <;>
  omega

end Modinv
