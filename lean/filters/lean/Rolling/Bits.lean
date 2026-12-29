import Rolling.Core

namespace RollingBits

open RollingCore

def bitAt (x : UInt64) (b : Nat) : Bool := x.toBitVec.getLsbD b

theorem bitAt_or (x y : UInt64) (b : Nat) : bitAt (x ||| y) b = (bitAt x b || bitAt y b) := by
  simp [bitAt]

theorem bitAt_and (x y : UInt64) (b : Nat) : bitAt (x &&& y) b = (bitAt x b && bitAt y b) := by
  simp [bitAt]

theorem bitAt_xor (x y : UInt64) (b : Nat) : bitAt (x ^^^ y) b = (bitAt x b ^^ bitAt y b) := by
  simp [bitAt]

theorem bitAt_shl (x : UInt64) (k b : Nat) (hk : k < 64) (hb : b < 64) :
    bitAt (x <<< k.toUInt64) b = (decide (k ≤ b) && bitAt x (b - k)) := by
  simp only [bitAt, UInt64.toBitVec_shiftLeft, BitVec.shiftLeft_eq', BitVec.getLsbD_shiftLeft]
  have e : (k.toUInt64.toBitVec % 64).toNat = k := by
    rw [BitVec.toNat_umod]
    simp only [Nat.toUInt64, UInt64.toBitVec_ofNat', BitVec.toNat_ofNat]
    simp only [show (64 : BitVec 64).toNat = 64 from rfl]
    omega
  rw [e]
  by_cases h : k ≤ b
  · simp [h, hb]
  · simp [h, hb]

theorem bitAt_one (b : Nat) (hb : b < 64) : bitAt 1 b = decide (b = 0) := by
  simp only [bitAt, show (1 : UInt64).toBitVec = BitVec.ofNat 64 1 from rfl, BitVec.getLsbD_ofNat]
  rcases b with _ | b
  · simp
  · simp [Nat.testBit_succ, hb]

theorem bitAt_ofNat_small (v b : Nat) (hv : v < 2) : bitAt (UInt64.ofNat v) b = (decide (b = 0) && decide (v = 1)) := by
  simp only [bitAt, UInt64.toBitVec_ofNat', BitVec.getLsbD_ofNat]
  rcases v with _ | _ | v
  · simp
  · rcases b with _ | b
    · simp
    · simp [Nat.testBit_succ]
  · omega

theorem bitAt_not (x : UInt64) (b : Nat) (hb : b < 64) : bitAt (~~~x) b = !bitAt x b := by
  simp [bitAt, hb]

theorem bitAt_mask (v b : Nat) (hv : v < 2) (hb : b < 64) : bitAt (0 - UInt64.ofNat v) b = decide (v = 1) := by
  rcases v with _ | _ | v
  · simp [bitAt]
  · have e : (0 - UInt64.ofNat 1 : UInt64).toBitVec = BitVec.allOnes 64 := by decide
    rw [bitAt, e, BitVec.getLsbD_allOnes]
    simp [hb]
  · omega

theorem bitAt_update (x : UInt64) (bit b v : Nat) (hbit : bit < 64) (hb : b < 64) (hv : v < 2) :
    bitAt ((x &&& ~~~((1 : UInt64) <<< bit.toUInt64)) ||| (UInt64.ofNat v <<< bit.toUInt64)) b =
      if b = bit then decide (v = 1) else bitAt x b := by
  rw [bitAt_or, bitAt_and, bitAt_not _ _ hb, bitAt_shl _ _ _ hbit hb, bitAt_shl _ _ _ hbit hb,
    bitAt_one _ (by omega), bitAt_ofNat_small _ _ hv]
  by_cases h : b = bit
  · subst h
    simp
  · rw [ite_eq_right h]
    by_cases h2 : bit ≤ b
    · have : b - bit ≠ 0 := by omega
      simp [h2, this]
    · simp [h2]

theorem bitAt_lt (x : UInt64) (b : Nat) (hb : 64 ≤ b) : bitAt x b = false := by
  simp only [bitAt]
  exact BitVec.getLsbD_of_ge _ _ hb

theorem toNat_ne_zero_iff (x : UInt64) : x ≠ 0 ↔ ∃ b, b < 64 ∧ bitAt x b = true := by
  constructor
  · intro h
    have hx : x.toBitVec ≠ 0 := by
      intro e
      exact h (UInt64.toBitVec_inj.mp (by rw [e]; rfl))
    obtain ⟨b, hb⟩ : ∃ b, x.toBitVec.getLsbD b = true := by
      refine Classical.byContradiction fun hc => hx ?_
      apply BitVec.eq_of_getLsbD_eq
      intro i _
      cases e : x.toBitVec.getLsbD i
      · simp
      · exact absurd ⟨i, e⟩ hc
    refine ⟨b, ?_, hb⟩
    refine Classical.byContradiction fun hge => ?_
    rw [BitVec.getLsbD_of_ge _ _ (by omega)] at hb
    cases hb
  · rintro ⟨b, _, hb⟩ e
    rw [e] at hb
    simp [bitAt] at hb

end RollingBits
