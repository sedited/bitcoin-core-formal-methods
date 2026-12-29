import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination

namespace Converge

abbrev Edge := Int × Int × Int

def Holds (E : List Edge) (x y s : Int) : Prop := ∀ t ∈ E, t.1 * x + t.2.1 * y ≤ s * t.2.2

def nn : Int → Bool
  | .ofNat _ => true
  | .negSucc _ => false

theorem nn_iff (z : Int) : nn z = true ↔ 0 ≤ z := by
  cases z with
  | ofNat n => simp [nn]
  | negSucc n => simp only [nn, Bool.false_eq_true, false_iff]; omega

def cr (ax ay bx by_ : Int) : Int := Int.sub (Int.mul ax by_) (Int.mul ay bx)

theorem cr_eq (ax ay bx by_ : Int) : cr ax ay bx by_ = ax * by_ - ay * bx := rfl

def fk (ux uy : Int) (e1 e2 : Edge) (ke : Int) : Bool :=
  nn (cr ux uy e2.1 e2.2.1) && nn (cr e1.1 e1.2.1 ux uy) && nn (Int.sub (cr e1.1 e1.2.1 e2.1 e2.2.1) 1) &&
    nn (Int.sub (Int.mul (cr e1.1 e1.2.1 e2.1 e2.2.1) ke)
      (Int.add (Int.mul (cr ux uy e2.1 e2.2.1) e1.2.2) (Int.mul (cr e1.1 e1.2.1 ux uy) e2.2.2)))

theorem fk_sound {ux uy ke x y s : Int} {e1 e2 : Edge} (h : fk ux uy e1 e2 ke = true)
    (h1 : e1.1 * x + e1.2.1 * y ≤ s * e1.2.2) (h2 : e2.1 * x + e2.2.1 * y ≤ s * e2.2.2) (hs : 0 ≤ s) :
    ux * x + uy * y ≤ s * ke := by
  simp only [fk, Bool.and_eq_true, nn_iff, cr_eq] at h
  obtain ⟨⟨⟨hl1, hl2⟩, hmu⟩, hk⟩ := h
  change 0 ≤ (e1.1 * e2.2.1 - e1.2.1 * e2.1) - 1 at hmu
  change 0 ≤ (e1.1 * e2.2.1 - e1.2.1 * e2.1) * ke -
    ((ux * e2.2.1 - uy * e2.1) * e1.2.2 + (e1.1 * uy - e1.2.1 * ux) * e2.2.2) at hk
  set l1 := ux * e2.2.1 - uy * e2.1
  set l2 := e1.1 * uy - e1.2.1 * ux
  set mu := e1.1 * e2.2.1 - e1.2.1 * e2.1
  have hid : mu * (ux * x + uy * y) = l1 * (e1.1 * x + e1.2.1 * y) + l2 * (e2.1 * x + e2.2.1 * y) := by
    simp only [mu, l1, l2]; ring
  have a1 : l1 * (e1.1 * x + e1.2.1 * y) ≤ l1 * (s * e1.2.2) := Int.mul_le_mul_of_nonneg_left h1 hl1
  have a2 : l2 * (e2.1 * x + e2.2.1 * y) ≤ l2 * (s * e2.2.2) := Int.mul_le_mul_of_nonneg_left h2 hl2
  have a3 : s * (l1 * e1.2.2 + l2 * e2.2.2) ≤ s * (mu * ke) := Int.mul_le_mul_of_nonneg_left (by omega) hs
  have a4 : mu * (ux * x + uy * y) ≤ mu * (s * ke) := by
    rw [hid]; linear_combination a1 + a2 + a3
  exact Int.le_of_mul_le_mul_left a4 (by omega)

def adv (ux uy : Int) : List Edge → List Edge
  | e1 :: rest =>
    match rest with
    | e2 :: _ => if nn (cr ux uy e2.1 e2.2.1) then e1 :: rest else adv ux uy rest
    | [] => [e1]
  | [] => []

def seek (ux uy : Int) : List Edge → List Edge
  | e1 :: rest =>
    match rest with
    | e2 :: _ => if nn (cr e1.1 e1.2.1 ux uy) && nn (cr ux uy e2.1 e2.2.1) then e1 :: rest else seek ux uy rest
    | [] => [e1]
  | [] => []

theorem adv_sub (ux uy : Int) : ∀ (l : List Edge), ∀ e ∈ adv ux uy l, e ∈ l := by
  intro l
  induction l with
  | nil => intro e he; simp [adv] at he
  | cons e1 rest ih =>
    intro e he
    cases rest with
    | nil => simpa [adv] using he
    | cons e2 r =>
      simp only [adv] at he
      split at he
      · exact he
      · exact List.mem_cons_of_mem _ (ih e he)

theorem seek_sub (ux uy : Int) : ∀ (l : List Edge), ∀ e ∈ seek ux uy l, e ∈ l := by
  intro l
  induction l with
  | nil => intro e he; simp [seek] at he
  | cons e1 rest ih =>
    intro e he
    cases rest with
    | nil => simpa [seek] using he
    | cons e2 r =>
      simp only [seek] at he
      split at he
      · exact he
      · exact List.mem_cons_of_mem _ (ih e he)

def walk (a00 a01 a10 a11 bl k : Int) : Bool → List Edge → List Edge → Bool
  | _, [], _ => true
  | first, t :: ts, cur =>
    match (if first then seek (Int.mul bl (Int.add (Int.mul a00 t.1) (Int.mul a10 t.2.1)))
        (Int.mul bl (Int.add (Int.mul a01 t.1) (Int.mul a11 t.2.1))) cur
      else adv (Int.mul bl (Int.add (Int.mul a00 t.1) (Int.mul a10 t.2.1)))
        (Int.mul bl (Int.add (Int.mul a01 t.1) (Int.mul a11 t.2.1))) cur) with
    | e1 :: e2 :: rest =>
      fk (Int.mul bl (Int.add (Int.mul a00 t.1) (Int.mul a10 t.2.1)))
        (Int.mul bl (Int.add (Int.mul a01 t.1) (Int.mul a11 t.2.1))) e1 e2 (Int.mul k t.2.2) &&
      walk a00 a01 a10 a11 bl k false ts (e1 :: e2 :: rest)
    | _ => false

def Incl (S T : List Edge) (a00 a01 a10 a11 bl k : Int) : Prop :=
  ∀ x y s, 0 ≤ s → Holds S x y s → Holds T (bl * (a00 * x + a01 * y)) (bl * (a10 * x + a11 * y)) (s * k)

theorem walk_sound (a00 a01 a10 a11 bl k : Int) (S : List Edge) (x y s : Int) (hs : 0 ≤ s) (hS : Holds S x y s) :
    ∀ (T cur : List Edge) (first : Bool), walk a00 a01 a10 a11 bl k first T cur = true → (∀ e ∈ cur, e ∈ S) →
      Holds T (bl * (a00 * x + a01 * y)) (bl * (a10 * x + a11 * y)) (s * k) := by
  intro T
  induction T with
  | nil => intro _ _ _ _ t ht; simp at ht
  | cons t ts ih =>
    intro cur first hw hcur
    simp only [walk] at hw
    split at hw
    · rename_i e1 e2 rest heq
      rw [Bool.and_eq_true] at hw
      have hsub : ∀ e ∈ e1 :: e2 :: rest, e ∈ cur := by
        intro e he
        rw [← heq] at he
        split at he
        · exact seek_sub _ _ _ e he
        · exact adv_sub _ _ _ e he
      have m1 := hS e1 (hcur e1 (hsub e1 (by simp)))
      have m2 := hS e2 (hcur e2 (hsub e2 (by simp)))
      have hf := fk_sound hw.1 m1 m2 hs
      have hrest := ih _ false hw.2 (fun e he => hcur e (hsub e he))
      intro t' ht'
      rcases List.mem_cons.mp ht' with rfl | ht'
      · simp only [Int.mul, Int.add] at hf
        change _ ≤ s * (k * t'.2.2) at hf
        have : t'.1 * (bl * (a00 * x + a01 * y)) + t'.2.1 * (bl * (a10 * x + a11 * y)) =
            bl * (a00 * t'.1 + a10 * t'.2.1) * x + bl * (a01 * t'.1 + a11 * t'.2.1) * y := by ring
        rw [this, Int.mul_assoc s]
        exact hf
      · exact hrest t' ht'
    · exact absurd hw (by simp)

theorem incl_of_walk {S T : List Edge} {a00 a01 a10 a11 bl k : Int}
    (h : walk a00 a01 a10 a11 bl k true T (S ++ S ++ S) = true) : Incl S T a00 a01 a10 a11 bl k := by
  intro x y s hs hS
  exact walk_sound a00 a01 a10 a11 bl k S x y s hs hS T _ true h (fun e he => by simp at he; tauto)

theorem incl_id {S T : List Edge} (h : Incl S T 1 0 0 1 1 1) {x y s : Int} (hs : 0 ≤ s) (hS : Holds S x y s) :
    Holds T x y s := by
  have := h x y s hs hS
  simpa using this

end Converge
