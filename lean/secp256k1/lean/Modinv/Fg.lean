import Modinv.Prim

namespace Modinv

open Divsteps

def L62 (a : Int64) : Prop := -2 ^ 62 < a.toInt ∧ a.toInt < 2 ^ 62

def Limbs (x : S62) : Prop := L62 x.v0 ∧ L62 x.v1 ∧ L62 x.v2 ∧ L62 x.v3 ∧ L62 x.v4

def N62 (a : Int64) : Prop := 0 ≤ a.toInt ∧ a.toInt < 2 ^ 62

def Low (x : S62) : Prop := N62 x.v0 ∧ N62 x.v1 ∧ N62 x.v2 ∧ N62 x.v3

theorem lin1 {a x : Int} (ha : a.natAbs ≤ 2 ^ 62) (hx : -2 ^ 62 < x ∧ x < 2 ^ 62) :
    -2 ^ 124 ≤ a * x ∧ a * x ≤ 2 ^ 124 := by
  have := abs_mul_le ha (show x.natAbs ≤ 2 ^ 62 by omega)
  omega

theorem lin2 {a b x y : Int} (hab : a.natAbs + b.natAbs ≤ 2 ^ 62) (hx : -2 ^ 62 < x ∧ x < 2 ^ 62)
    (hy : -2 ^ 62 < y ∧ y < 2 ^ 62) : -2 ^ 124 ≤ a * x + b * y ∧ a * x + b * y ≤ 2 ^ 124 := by
  have h1 := abs_mul_le (Nat.le_refl a.natAbs) (show x.natAbs ≤ 2 ^ 62 by omega)
  have h2 := abs_mul_le (Nat.le_refl b.natAbs) (show y.natAbs ≤ 2 ^ 62 by omega)
  have h3 : a.natAbs * 2 ^ 62 + b.natAbs * 2 ^ 62 ≤ 2 ^ 62 * 2 ^ 62 := by
    rw [← Nat.add_mul]; exact Nat.mul_le_mul_right _ hab
  omega

theorem update_fg_62_spec (chk : Bool) (f g : S62) (t : Trans) (hf : Limbs f) (hg : Limbs g)
    (huv : t.u.toInt.natAbs + t.v.toInt.natAbs ≤ 2 ^ 62) (hqr : t.q.toInt.natAbs + t.r.toInt.natAbs ≤ 2 ^ 62)
    (h0f : (t.u.toInt * f.v0.toInt + t.v.toInt * g.v0.toInt) % 2 ^ 62 = 0)
    (h0g : (t.q.toInt * f.v0.toInt + t.r.toInt * g.v0.toInt) % 2 ^ 62 = 0) :
    ∃ f' g', update_fg_62 chk f g t = some (f', g') ∧
      2 ^ 62 * val f' = t.u.toInt * val f + t.v.toInt * val g ∧
      2 ^ 62 * val g' = t.q.toInt * val f + t.r.toInt * val g ∧
      Low f' ∧ Low g' := by
  obtain ⟨hf0, hf1, hf2, hf3, hf4⟩ := hf
  obtain ⟨hg0, hg1, hg2, hg3, hg4⟩ := hg
  simp only [L62] at *
  have hu : t.u.toInt.natAbs ≤ 2 ^ 62 := by omega
  have hv : t.v.toInt.natAbs ≤ 2 ^ 62 := by omega
  have hq : t.q.toInt.natAbs ≤ 2 ^ 62 := by omega
  have hr : t.r.toInt.natAbs ≤ 2 ^ 62 := by omega
  have pu0 := lin1 hu hf0
  have pv0 := lin1 hv hg0
  have pq0 := lin1 hq hf0
  have pr0 := lin1 hr hg0
  have sf0 := lin2 huv hf0 hg0
  have sg0 := lin2 hqr hf0 hg0
  have pu1 := lin1 hu hf1
  have pv1 := lin1 hv hg1
  have pq1 := lin1 hq hf1
  have pr1 := lin1 hr hg1
  have sf1 := lin2 huv hf1 hg1
  have sg1 := lin2 hqr hf1 hg1
  have pu2 := lin1 hu hf2
  have pv2 := lin1 hv hg2
  have pq2 := lin1 hq hf2
  have pr2 := lin1 hr hg2
  have sf2 := lin2 huv hf2 hg2
  have sg2 := lin2 hqr hf2 hg2
  have pu3 := lin1 hu hf3
  have pv3 := lin1 hv hg3
  have pq3 := lin1 hq hf3
  have pr3 := lin1 hr hg3
  have sf3 := lin2 huv hf3 hg3
  have sg3 := lin2 hqr hf3 hg3
  have pu4 := lin1 hu hf4
  have pv4 := lin1 hv hg4
  have pq4 := lin1 hq hf4
  have pr4 := lin1 hr hg4
  have sf4 := lin2 huv hf4 hg4
  have sg4 := lin2 hqr hf4 hg4
  simp only [update_fg_62]
  repeat mstep
  refine ⟨_, _, rfl, ?_⟩
  simp only [val, Low, N62, low62]
  rw [toInt_ofInt_of (by omega), toInt_ofInt_of (by omega), expand5, expand5]
  refine ⟨?_, ?_, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩ <;> omega

end Modinv
