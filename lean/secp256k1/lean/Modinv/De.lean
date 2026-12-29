import Modinv.Fg
import Modinv.Range

namespace Modinv

open Divsteps

structure MI (mi : ModInfo) : Prop where
  lim : Limbs mi.modulus
  pos : 3 ≤ val mi.modulus
  lt : val mi.modulus < 2 ^ 256
  inv : (val mi.modulus * (mi.modulus_inv62.toNat : Int)) % 2 ^ 62 = 1

theorem de_tail {chk : Bool} {M D E : S62} {P : S62 → S62 → Prop}
    (h : (-2 * val M < val D ∧ val D < val M ∧ -2 * val M < val E ∧ val E < val M) ∧ P D E) :
    ∃ d' e', (do
      vcheck chk (decide (val D > -2 * val M))
      vcheck chk (decide (val D < val M))
      vcheck chk (decide (val E > -2 * val M))
      vcheck chk (decide (val E < val M))
      pure (D, E) : Option (S62 × S62)) = some (d', e') ∧ P d' e' := by
  obtain ⟨⟨h1, h2, h3, h4⟩, hp⟩ := h
  refine ⟨D, E, ?_, hp⟩
  rw [vcheck_bind _ (by simp only [decide_eq_true_eq]; omega), vcheck_bind _ (by simp only [decide_eq_true_eq]; omega),
    vcheck_bind _ (by simp only [decide_eq_true_eq]; omega), vcheck_bind _ (by simp only [decide_eq_true_eq]; omega)]
  rfl

set_option maxHeartbeats 4000000 in
theorem update_de_62_spec (chk : Bool) (d e : S62) (t : Trans) (mi : ModInfo) (hmi : MI mi)
    (hd : Limbs d) (hdl : Low d) (he : Limbs e) (hel : Low e)
    (hd1 : -2 * val mi.modulus < val d) (hd2 : val d < val mi.modulus)
    (he1 : -2 * val mi.modulus < val e) (he2 : val e < val mi.modulus)
    (huv : t.u.toInt.natAbs + t.v.toInt.natAbs ≤ 2 ^ 62) (hqr : t.q.toInt.natAbs + t.r.toInt.natAbs ≤ 2 ^ 62) :
    ∃ d' e', update_de_62 chk d e t mi = some (d', e') ∧
      (∃ md : Int, 2 ^ 62 * val d' = t.u.toInt * val d + t.v.toInt * val e + val mi.modulus * md ∧
        (if val d < 0 then t.u.toInt else 0) + (if val e < 0 then t.v.toInt else 0) - 2 ^ 62 < md ∧
        md ≤ (if val d < 0 then t.u.toInt else 0) + (if val e < 0 then t.v.toInt else 0)) ∧
      (∃ me : Int, 2 ^ 62 * val e' = t.q.toInt * val d + t.r.toInt * val e + val mi.modulus * me ∧
        (if val d < 0 then t.q.toInt else 0) + (if val e < 0 then t.r.toInt else 0) - 2 ^ 62 < me ∧
        me ≤ (if val d < 0 then t.q.toInt else 0) + (if val e < 0 then t.r.toInt else 0)) ∧
      -2 * val mi.modulus < val d' ∧ val d' < val mi.modulus ∧
      -2 * val mi.modulus < val e' ∧ val e' < val mi.modulus ∧ Low d' ∧ Low e' := by
  obtain ⟨hd0, hd1', hd2', hd3, hd4⟩ := hd
  obtain ⟨he0, he1', he2', he3, he4⟩ := he
  obtain ⟨⟨hm0, hm1, hm2, hm3, hm4⟩, hMpos, hMlt, hinv⟩ := hmi
  simp only [L62] at *
  have hu : t.u.toInt.natAbs ≤ 2 ^ 62 := by omega
  have hv : t.v.toInt.natAbs ≤ 2 ^ 62 := by omega
  have hq : t.q.toInt.natAbs ≤ 2 ^ 62 := by omega
  have hr : t.r.toInt.natAbs ≤ 2 ^ 62 := by omega
  have pu0 := lin1 hu hd0
  have pv0 := lin1 hv he0
  have pq0 := lin1 hq hd0
  have pr0 := lin1 hr he0
  have pu1 := lin1 hu hd1'
  have pv1 := lin1 hv he1'
  have pq1 := lin1 hq hd1'
  have pr1 := lin1 hr he1'
  have pu2 := lin1 hu hd2'
  have pv2 := lin1 hv he2'
  have pq2 := lin1 hq hd2'
  have pr2 := lin1 hr he2'
  have pu3 := lin1 hu hd3
  have pv3 := lin1 hv he3
  have pq3 := lin1 hq hd3
  have pr3 := lin1 hr he3
  have pu4 := lin1 hu hd4
  have pv4 := lin1 hv he4
  have pq4 := lin1 hq hd4
  have pr4 := lin1 hr he4
  simp only [update_de_62]
  repeat mstep
  have hsd : d.v4.toInt < 0 ↔ val d < 0 := by simp only [val, Low, N62] at hdl ⊢; omega
  have hse : e.v4.toInt < 0 ↔ val e < 0 := by simp only [val, Low, N62] at hel ⊢; omega
  generalize hmd0 : Int64.ofInt ((t.u &&& d.v4 >>> 63).toInt + (t.v &&& e.v4 >>> 63).toInt) = md0
  generalize hme0 : Int64.ofInt ((t.q &&& d.v4 >>> 63).toInt + (t.r &&& e.v4 >>> 63).toInt) = me0
  have vmd0 : md0.toInt = (if val d < 0 then t.u.toInt else 0) + (if val e < 0 then t.v.toInt else 0) := by
    rw [← hmd0, toInt_ofInt_of (by simp only [and_mask]; split <;> split <;> omega), and_mask, and_mask]
    simp only [hsd, hse]
  have vme0 : me0.toInt = (if val d < 0 then t.q.toInt else 0) + (if val e < 0 then t.r.toInt else 0) := by
    rw [← hme0, toInt_ofInt_of (by simp only [and_mask]; split <;> split <;> omega), and_mask, and_mask]
    simp only [hsd, hse]
  have bmd0 : -2 ^ 62 ≤ md0.toInt ∧ md0.toInt ≤ 2 ^ 62 := by rw [vmd0]; split <;> split <;> omega
  have bme0 : -2 ^ 62 ≤ me0.toInt ∧ me0.toInt ≤ 2 ^ 62 := by rw [vme0]; split <;> split <;> omega
  generalize hmd1 : (md0.toUInt64 - ((mi.modulus_inv62 * i128_to_u64 (t.u.toInt * d.v0.toInt + t.v.toInt * e.v0.toInt) +
    md0.toUInt64) &&& (0xFFFFFFFFFFFFFFFF : UInt64) >>> 2)).toInt64 = md1
  generalize hme1 : (me0.toUInt64 - ((mi.modulus_inv62 * i128_to_u64 (t.q.toInt * d.v0.toInt + t.r.toInt * e.v0.toInt) +
    me0.toUInt64) &&& (0xFFFFFFFFFFFFFFFF : UInt64) >>> 2)).toInt64 = me1
  have vmd1 := corr md0 (t.u.toInt * d.v0.toInt + t.v.toInt * e.v0.toInt) mi.modulus_inv62 bmd0
  have vme1 := corr me0 (t.q.toInt * d.v0.toInt + t.r.toInt * e.v0.toInt) mi.modulus_inv62 bme0
  rw [hmd1] at vmd1
  rw [hme1] at vme1
  have hinv0 : (mi.modulus.v0.toInt * (mi.modulus_inv62.toNat : Int)) % 2 ^ 62 = 1 := by
    apply inv_limb _ (mi.modulus.v1.toInt + 2 ^ 62 * mi.modulus.v2.toInt + 2 ^ 124 * mi.modulus.v3.toInt +
      2 ^ 186 * mi.modulus.v4.toInt)
    rw [← hinv]
    congr 2
    simp only [val]
    omega
  have kd := cancel (t.u.toInt * d.v0.toInt + t.v.toInt * e.v0.toInt) mi.modulus.v0.toInt _ md0.toInt hinv0
  have ke := cancel (t.q.toInt * d.v0.toInt + t.r.toInt * e.v0.toInt) mi.modulus.v0.toInt _ me0.toInt hinv0
  rw [← vmd1] at kd
  rw [← vme1] at ke
  have bmd1 : -2 ^ 63 < md1.toInt ∧ md1.toInt ≤ 2 ^ 62 := by omega
  have bme1 : -2 ^ 63 < me1.toInt ∧ me1.toInt ≤ 2 ^ 62 := by omega
  have pmmd10 : -2 ^ 125 ≤ mi.modulus.v0.toInt * md1.toInt ∧ mi.modulus.v0.toInt * md1.toInt ≤ 2 ^ 125 := by
    have := abs_mul_le (show mi.modulus.v0.toInt.natAbs ≤ 2 ^ 62 by omega) (show md1.toInt.natAbs ≤ 2 ^ 63 by omega)
    omega
  have pmme10 : -2 ^ 125 ≤ mi.modulus.v0.toInt * me1.toInt ∧ mi.modulus.v0.toInt * me1.toInt ≤ 2 ^ 125 := by
    have := abs_mul_le (show mi.modulus.v0.toInt.natAbs ≤ 2 ^ 62 by omega) (show me1.toInt.natAbs ≤ 2 ^ 63 by omega)
    omega
  have pmmd11 : -2 ^ 125 ≤ mi.modulus.v1.toInt * md1.toInt ∧ mi.modulus.v1.toInt * md1.toInt ≤ 2 ^ 125 := by
    have := abs_mul_le (show mi.modulus.v1.toInt.natAbs ≤ 2 ^ 62 by omega) (show md1.toInt.natAbs ≤ 2 ^ 63 by omega)
    omega
  have pmme11 : -2 ^ 125 ≤ mi.modulus.v1.toInt * me1.toInt ∧ mi.modulus.v1.toInt * me1.toInt ≤ 2 ^ 125 := by
    have := abs_mul_le (show mi.modulus.v1.toInt.natAbs ≤ 2 ^ 62 by omega) (show me1.toInt.natAbs ≤ 2 ^ 63 by omega)
    omega
  have pmmd12 : -2 ^ 125 ≤ mi.modulus.v2.toInt * md1.toInt ∧ mi.modulus.v2.toInt * md1.toInt ≤ 2 ^ 125 := by
    have := abs_mul_le (show mi.modulus.v2.toInt.natAbs ≤ 2 ^ 62 by omega) (show md1.toInt.natAbs ≤ 2 ^ 63 by omega)
    omega
  have pmme12 : -2 ^ 125 ≤ mi.modulus.v2.toInt * me1.toInt ∧ mi.modulus.v2.toInt * me1.toInt ≤ 2 ^ 125 := by
    have := abs_mul_le (show mi.modulus.v2.toInt.natAbs ≤ 2 ^ 62 by omega) (show me1.toInt.natAbs ≤ 2 ^ 63 by omega)
    omega
  have pmmd13 : -2 ^ 125 ≤ mi.modulus.v3.toInt * md1.toInt ∧ mi.modulus.v3.toInt * md1.toInt ≤ 2 ^ 125 := by
    have := abs_mul_le (show mi.modulus.v3.toInt.natAbs ≤ 2 ^ 62 by omega) (show md1.toInt.natAbs ≤ 2 ^ 63 by omega)
    omega
  have pmme13 : -2 ^ 125 ≤ mi.modulus.v3.toInt * me1.toInt ∧ mi.modulus.v3.toInt * me1.toInt ≤ 2 ^ 125 := by
    have := abs_mul_le (show mi.modulus.v3.toInt.natAbs ≤ 2 ^ 62 by omega) (show me1.toInt.natAbs ≤ 2 ^ 63 by omega)
    omega
  have pmmd14 : -2 ^ 125 ≤ mi.modulus.v4.toInt * md1.toInt ∧ mi.modulus.v4.toInt * md1.toInt ≤ 2 ^ 125 := by
    have := abs_mul_le (show mi.modulus.v4.toInt.natAbs ≤ 2 ^ 62 by omega) (show md1.toInt.natAbs ≤ 2 ^ 63 by omega)
    omega
  have pmme14 : -2 ^ 125 ≤ mi.modulus.v4.toInt * me1.toInt ∧ mi.modulus.v4.toInt * me1.toInt ≤ 2 ^ 125 := by
    have := abs_mul_le (show mi.modulus.v4.toInt.natAbs ≤ 2 ^ 62 by omega) (show me1.toInt.natAbs ≤ 2 ^ 63 by omega)
    omega
  have E1 := expand5_val t.u.toInt t.v.toInt d e
  have E2 := expand5_val t.q.toInt t.r.toInt d e
  have E3 := expand1_val mi.modulus md1.toInt
  have E4 := expand1_val mi.modulus me1.toInt
  have Rd := de_range t.u.toInt t.v.toInt (val d) (val e) (val mi.modulus) md0.toInt
    (((mi.modulus_inv62.toNat : Int) * (t.u.toInt * d.v0.toInt + t.v.toInt * e.v0.toInt) + md0.toInt) % 2 ^ 62)
    huv (by omega) ⟨hd1, hd2⟩ ⟨he1, he2⟩ vmd0 (by omega)
  have Re := de_range t.q.toInt t.r.toInt (val d) (val e) (val mi.modulus) me0.toInt
    (((mi.modulus_inv62.toNat : Int) * (t.q.toInt * d.v0.toInt + t.r.toInt * e.v0.toInt) + me0.toInt) % 2 ^ 62)
    hqr (by omega) ⟨hd1, hd2⟩ ⟨he1, he2⟩ vme0 (by omega)
  rw [← vmd1] at Rd
  rw [← vme1] at Re
  repeat mstep
  apply de_tail
  simp only [val_mk, Low, N62, low62]
  simp (disch := omega) only [toInt_ofInt_of]
  rw [← vmd0, ← vme0]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨md1.toInt, ?_, ?_, ?_⟩, ⟨me1.toInt, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_,
    ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩ <;> omega

end Modinv
