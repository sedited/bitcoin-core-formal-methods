import Field.Spec
import Modinv.Proof
import Modinv.VarProof

namespace Field

open Modinv

theorem u64_toInt (w : UInt64) (h : w.toNat < 2 ^ 63) : w.toInt64.toInt = w.toNat := by
  simp only [Int64.toInt, UInt64.toBitVec_toInt64, BitVec.toInt]
  simp only [UInt64.toNat_toBitVec]
  split <;> omega

theorem i64_toNat (x : Int64) (h : 0 ≤ x.toInt) : x.toUInt64.toNat = x.toInt.toNat := by
  have h2 : x.toUInt64.toNat = x.toBitVec.toNat := by
    rw [← UInt64.toNat_toBitVec, Int64.toBitVec_toUInt64]
  rw [h2]
  simp only [Int64.toInt, BitVec.toInt] at *
  split at h <;> omega

theorem low_zero : Low ⟨0, 0, 0, 0, 0⟩ ∧ N62 (0 : Int64) := by
  simp only [Low, N62, Int64.toInt_zero]; decide

theorem to_signed62_spec (a : L5) (b0 : a.n0.toNat < 2 ^ 52) (b1 : a.n1.toNat < 2 ^ 52) (b2 : a.n2.toNat < 2 ^ 52)
    (b3 : a.n3.toNat < 2 ^ 52) (b4 : a.n4.toNat < 2 ^ 48) :
    Limbs (to_signed62 a) ∧ Modinv.val (to_signed62 a) = (Field.val a : Int) := by
  have e0 : ((a.n0 ||| a.n1 <<< 52) &&& (0xFFFFFFFFFFFFFFFF : UInt64) >>> 2).toNat =
      a.n0.toNat + (a.n1.toNat % 2 ^ 10) * 2 ^ 52 := by
    msimp
    rw [or_low 52 (by omega) (by omega)]
    simp only [land_m62]
    omega
  have e1 : ((a.n1 >>> 10 ||| a.n2 <<< 42) &&& (0xFFFFFFFFFFFFFFFF : UInt64) >>> 2).toNat =
      a.n1.toNat / 2 ^ 10 + (a.n2.toNat % 2 ^ 20) * 2 ^ 42 := by
    msimp
    rw [or_low 42 (by omega) (by omega)]
    simp only [land_m62]
    omega
  have e2 : ((a.n2 >>> 20 ||| a.n3 <<< 32) &&& (0xFFFFFFFFFFFFFFFF : UInt64) >>> 2).toNat =
      a.n2.toNat / 2 ^ 20 + (a.n3.toNat % 2 ^ 30) * 2 ^ 32 := by
    msimp
    rw [or_low 32 (by omega) (by omega)]
    simp only [land_m62]
    omega
  have e3 : ((a.n3 >>> 30 ||| a.n4 <<< 22) &&& (0xFFFFFFFFFFFFFFFF : UInt64) >>> 2).toNat =
      a.n3.toNat / 2 ^ 30 + (a.n4.toNat % 2 ^ 40) * 2 ^ 22 := by
    msimp
    rw [or_low 22 (by omega) (by omega)]
    simp only [land_m62]
    omega
  have e4 : (a.n4 >>> 40).toNat = a.n4.toNat / 2 ^ 40 := by msimp
  simp only [to_signed62, Limbs, L62, Modinv.val, Field.val]
  rw [u64_toInt _ (by rw [e0]; omega), u64_toInt _ (by rw [e1]; omega), u64_toInt _ (by rw [e2]; omega),
    u64_toInt _ (by rw [e3]; omega), u64_toInt _ (by rw [e4]; omega), e0, e1, e2, e3, e4]
  omega

theorem from_signed62_spec (chk : Bool) (s : S62) (hl : Low s) (h4 : N62 s.v4) (_h0 : 0 ≤ Modinv.val s)
    (h1 : Modinv.val s < 2 ^ 256) :
    ∃ o, from_signed62 chk s = some o ∧ (Field.val o : Int) = Modinv.val s ∧ o.n0.toNat < 2 ^ 52 ∧
      o.n1.toNat < 2 ^ 52 ∧ o.n2.toNat < 2 ^ 52 ∧ o.n3.toNat < 2 ^ 52 ∧ o.n4.toNat < 2 ^ 48 := by
  obtain ⟨⟨c0, d0⟩, ⟨c1, d1⟩, ⟨c2, d2⟩, ⟨c3, d3⟩⟩ := hl
  obtain ⟨c4, d4⟩ := h4
  have v4 : s.v4.toInt < 2 ^ 8 := by simp only [Modinv.val] at h1; omega
  have e0 := i64_toNat s.v0 c0
  have e1 := i64_toNat s.v1 c1
  have e2 := i64_toNat s.v2 c2
  have e3 := i64_toNat s.v3 c3
  have e4 := i64_toNat s.v4 c4
  simp only [from_signed62]
  rw [vbind _ (by rw [u64_beq]; msimp; rw [e0]; simp only [decide_eq_true_eq]; omega),
    vbind _ (by rw [u64_beq]; msimp; rw [e1]; simp only [decide_eq_true_eq]; omega),
    vbind _ (by rw [u64_beq]; msimp; rw [e2]; simp only [decide_eq_true_eq]; omega),
    vbind _ (by rw [u64_beq]; msimp; rw [e3]; simp only [decide_eq_true_eq]; omega),
    vbind _ (by rw [u64_beq]; msimp; rw [e4]; simp only [decide_eq_true_eq]; omega)]
  refine ⟨_, rfl, ?_⟩
  simp only [Field.val, Modinv.val]
  msimp
  rw [e0, e1, e2, e3, e4]
  simp (disch := omega) only [or_low 10, or_low 20, or_low 30, or_low 40]
  omega

end Field
