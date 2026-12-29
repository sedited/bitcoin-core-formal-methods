import GF2

namespace Minisketch

def ValidField (bits : Nat) (mod : UInt64) : Prop :=
  1 ≤ bits ∧ bits ≤ 64 ∧ mod &&& fieldMask bits = mod

def lfsrIter (bits : Nat) (mod : UInt64) : Nat → UInt64 → UInt64
  | 0, x => x
  | n + 1, x => lfsrStep bits mod (lfsrIter bits mod n x)

theorem validField_32 : ValidField 32 141 := by
  refine ⟨by omega, by omega, by decide⟩

theorem fieldMod_valid (bits : Nat) (mod : UInt64) (h : fieldMod bits = some mod) :
    ValidField bits mod := by
  unfold fieldMod at h
  split at h <;> cases h <;> refine ⟨by omega, by omega, by decide⟩

theorem gfAdd_comm (a b : UInt64) : a ^^^ b = b ^^^ a :=
  UInt64.xor_comm a b

theorem gfAdd_assoc (a b c : UInt64) : (a ^^^ b) ^^^ c = a ^^^ (b ^^^ c) :=
  UInt64.xor_assoc a b c

theorem gfAdd_self (a : UInt64) : a ^^^ a = 0 :=
  UInt64.xor_self

theorem gfAdd_zero (a : UInt64) : a ^^^ 0 = a :=
  UInt64.xor_zero

theorem zero_gfAdd (a : UInt64) : 0 ^^^ a = a :=
  UInt64.zero_xor

private theorem bool_xor_and_right (a b c : Bool) : ((a ^^ b) && c) = ((a && c) ^^ (b && c)) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem u64_ext_bits (a b : UInt64)
    (h : ∀ i : Nat, i < 64 → a.toBitVec.getLsbD i = b.toBitVec.getLsbD i) : a = b := by
  apply UInt64.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  exact h i hi

theorem u64_getLsbD_shl (x : UInt64) (j i : Nat) (hj : j < 64) (hi : i < 64) :
    (x <<< j.toUInt64).toBitVec.getLsbD i = (decide (j ≤ i) && x.toBitVec.getLsbD (i - j)) := by
  have hj64 : j % 64 = j := Nat.mod_eq_of_lt hj
  have h1 : (x <<< j.toUInt64).toBitVec.getLsbD i =
      (decide (i < 64) && !decide (i < j) && x.toBitVec.getLsbD (i - j)) := by
    simp [UInt64.toBitVec_shiftLeft, BitVec.getLsbD_shiftLeft, hj64]
  rw [h1]
  by_cases hle : j ≤ i
  · have hnlt : ¬(i < j) := by omega
    simp [hi, hle, hnlt]
  · have hlt : i < j := by omega
    simp [hi, hle, hlt]

theorem u64_getLsbD_shl1 (x : UInt64) (i : Nat) (hi : i < 64) :
    (x <<< 1).toBitVec.getLsbD i = (decide (1 ≤ i) && x.toBitVec.getLsbD (i - 1)) := by
  have h1 : (1 : UInt64) = (1 : Nat).toUInt64 := rfl
  rw [h1]
  exact u64_getLsbD_shl x 1 i (by omega) hi

theorem u64_getLsbD_one_shl (j i : Nat) (hj : j < 64) (hi : i < 64) :
    ((1 : UInt64) <<< j.toUInt64).toBitVec.getLsbD i = decide (i = j) := by
  rw [u64_getLsbD_shl 1 j i hj hi]
  by_cases heq : i = j
  · subst heq; simp
  · by_cases hle : j ≤ i
    · have hne : i - j ≠ 0 := by omega
      simp [heq, hle, BitVec.getLsbD_one, hne]
    · simp [heq, hle]

theorem u64_getLsbD_shr1 (x : UInt64) (i : Nat) (_hi : i < 64) :
    (x >>> 1).toBitVec.getLsbD i = x.toBitVec.getLsbD (i + 1) := by
  simp [UInt64.toBitVec_shiftRight, Nat.add_comm]

theorem fieldMask_getLsbD (bits i : Nat) (hi : i < 64) :
    (fieldMask bits).toBitVec.getLsbD i = decide (i < bits) := by
  unfold fieldMask
  by_cases h64 : bits ≥ 64
  · simp only [ge_iff_le, h64, ↓reduceIte]
    have hlt : i < bits := by omega
    simp only [hlt, decide_true]
    have hff : (0xffffffffffffffff : UInt64).toBitVec = BitVec.allOnes 64 := by decide
    rw [hff, BitVec.getLsbD_allOnes]
    simp [hi]
  · simp only [ge_iff_le, h64, ↓reduceIte]
    have hb : bits < 64 := by omega
    have hmod : bits % 64 = bits := Nat.mod_eq_of_lt hb
    have hpow : (1 : UInt64) <<< bits.toUInt64 = UInt64.ofNat (2 ^ bits) := by
      apply UInt64.toNat_inj.mp
      simp [UInt64.toNat_shiftLeft, hmod, Nat.shiftLeft_eq]
    have hsub : ((1 : UInt64) <<< bits.toUInt64) - 1 = UInt64.ofNat (2 ^ bits - 1) := by
      rw [hpow]
      apply UInt64.toNat_inj.mp
      have hp1 : 1 ≤ 2 ^ bits := Nat.one_le_two_pow
      have hlt64 : 2 ^ bits < 2 ^ 64 := Nat.pow_lt_pow_right (by omega) hb
      rw [UInt64.toNat_sub_of_le]
      · simp [Nat.mod_eq_of_lt hlt64, Nat.mod_eq_of_lt (by omega : 2 ^ bits - 1 < 2 ^ 64)]
      · show (1 : Nat) ≤ (UInt64.ofNat (2 ^ bits)).toNat
        simp [Nat.mod_eq_of_lt hlt64]
        omega
    rw [hsub]
    have htb : (UInt64.ofNat (2 ^ bits - 1)).toBitVec = BitVec.ofNat 64 (2 ^ bits - 1) := rfl
    rw [htb, BitVec.getLsbD_ofNat, Nat.testBit_two_pow_sub_one]
    simp [hi]

theorem fromUint64_idem (bits : Nat) (a : UInt64) :
    fromUint64 bits (fromUint64 bits a) = fromUint64 bits a := by
  unfold fromUint64
  rw [UInt64.and_assoc, UInt64.and_self]

theorem fromUint64_zero (bits : Nat) : fromUint64 bits 0 = 0 := by
  simp [fromUint64]

theorem fromUint64_xor (bits : Nat) (a b : UInt64) :
    fromUint64 bits (a ^^^ b) = fromUint64 bits a ^^^ fromUint64 bits b := by
  unfold fromUint64
  apply u64_ext_bits
  intro i hi
  simp only [UInt64.toBitVec_and, UInt64.toBitVec_xor, BitVec.getLsbD_and, BitVec.getLsbD_xor,
    bool_xor_and_right]

theorem fromUint64_one (bits : Nat) (hb : 1 ≤ bits) : fromUint64 bits 1 = 1 := by
  unfold fromUint64
  apply u64_ext_bits
  intro i hi
  rw [UInt64.toBitVec_and, BitVec.getLsbD_and, fieldMask_getLsbD bits i hi]
  cases i with
  | zero =>
    have h0 : 0 < bits := by omega
    simp [h0]
  | succ k => simp [BitVec.getLsbD_one]

theorem lfsrStep_zero (bits : Nat) (mod : UInt64) : lfsrStep bits mod 0 = 0 := by
  unfold lfsrStep
  by_cases h0 : bits = 0 <;> simp [h0]

theorem lfsrStep_masked (bits : Nat) (mod a : UInt64) (hmod : mod &&& fieldMask bits = mod) :
    lfsrStep bits mod a &&& fieldMask bits = lfsrStep bits mod a := by
  unfold lfsrStep
  dsimp only
  by_cases hcond : ((if bits == 0 then 0 else a >>> (bits - 1).toUInt64 &&& 1) != 0) = true
  · simp only [hcond, ↓reduceIte]
    have hx := fromUint64_xor bits ((a <<< 1) &&& fieldMask bits) mod
    unfold fromUint64 at hx
    rw [hx, UInt64.and_assoc, UInt64.and_self, hmod]
  · rw [ite_eq_right (fun h => absurd h hcond), UInt64.and_assoc, UInt64.and_self]

private theorem topBit_eq (bits : Nat) (hb1 : 1 ≤ bits) (hb64 : bits ≤ 64) (a : UInt64) :
    (((a >>> (bits - 1).toUInt64) &&& 1) != 0) = a.toBitVec.getLsbD (bits - 1) := by
  have hlt : bits - 1 < 64 := by omega
  have hmod : (bits - 1) % 64 = bits - 1 := Nat.mod_eq_of_lt hlt
  have hbit : (((a >>> (bits - 1).toUInt64) &&& 1).toBitVec.getLsbD 0) = a.toBitVec.getLsbD (bits - 1) := by
    simp [UInt64.toBitVec_and, UInt64.toBitVec_shiftRight, hmod]
  cases ha : a.toBitVec.getLsbD (bits - 1)
  · rw [bne_eq_false_iff_eq]
    apply u64_ext_bits
    intro i hi
    cases i with
    | zero => simpa [ha] using hbit
    | succ k => simp [UInt64.toBitVec_and, BitVec.getLsbD_and, BitVec.getLsbD_one]
  · rw [bne_iff_ne]
    intro heq
    rw [heq] at hbit
    simp [ha] at hbit

theorem lfsrStep_xor (bits : Nat) (mod a b : UInt64) (hb1 : 1 ≤ bits) (hb64 : bits ≤ 64) :
    lfsrStep bits mod (a ^^^ b) = lfsrStep bits mod a ^^^ lfsrStep bits mod b := by
  unfold lfsrStep
  dsimp only
  have hne : (bits == 0) = false := by simp; omega
  simp only [hne, Bool.false_eq_true, ↓reduceIte]
  rw [topBit_eq bits hb1 hb64 (a ^^^ b), topBit_eq bits hb1 hb64 a, topBit_eq bits hb1 hb64 b]
  have hsh : (((a ^^^ b) <<< 1) &&& fieldMask bits) =
      ((a <<< 1) &&& fieldMask bits) ^^^ ((b <<< 1) &&& fieldMask bits) := by
    apply u64_ext_bits
    intro i hi
    simp only [UInt64.toBitVec_and, UInt64.toBitVec_xor, BitVec.getLsbD_and, BitVec.getLsbD_xor,
      u64_getLsbD_shl1 _ i hi]
    cases i with
    | zero => simp
    | succ k =>
      simp only [Nat.succ_le_succ_iff, Nat.zero_le, decide_true, Bool.true_and, Nat.succ_sub_one]
      exact bool_xor_and_right _ _ _
  rw [hsh]
  have htx : (a ^^^ b).toBitVec.getLsbD (bits - 1) =
      (a.toBitVec.getLsbD (bits - 1) ^^ b.toBitVec.getLsbD (bits - 1)) := by
    simp [UInt64.toBitVec_xor, BitVec.getLsbD_xor]
  rw [htx]
  cases a.toBitVec.getLsbD (bits - 1) <;> cases b.toBitVec.getLsbD (bits - 1)
  · simp
  · simp [UInt64.xor_assoc]
  · simp only [Bool.xor_false, Bool.false_eq_true, ↓reduceIte]
    rw [UInt64.xor_assoc, UInt64.xor_comm _ mod, ← UInt64.xor_assoc]
  · simp only [Bool.xor_self, Bool.false_eq_true, ↓reduceIte]
    rw [UInt64.xor_assoc, ← UInt64.xor_assoc mod, UInt64.xor_comm mod, UInt64.xor_assoc,
      UInt64.xor_self, UInt64.xor_zero]

theorem lfsrStep_mask_arg (bits : Nat) (mod a : UInt64) (hb1 : 1 ≤ bits) (hb64 : bits ≤ 64) :
    lfsrStep bits mod (a &&& fieldMask bits) = lfsrStep bits mod a := by
  unfold lfsrStep
  dsimp only
  have hne : (bits == 0) = false := by simp; omega
  simp only [hne, Bool.false_eq_true, ↓reduceIte]
  rw [topBit_eq bits hb1 hb64 (a &&& fieldMask bits), topBit_eq bits hb1 hb64 a]
  have htb : (a &&& fieldMask bits).toBitVec.getLsbD (bits - 1) = a.toBitVec.getLsbD (bits - 1) := by
    rw [UInt64.toBitVec_and, BitVec.getLsbD_and, fieldMask_getLsbD bits (bits - 1) (by omega)]
    have : bits - 1 < bits := by omega
    simp [this]
  have hsh : (((a &&& fieldMask bits) <<< 1) &&& fieldMask bits) = ((a <<< 1) &&& fieldMask bits) := by
    apply u64_ext_bits
    intro i hi
    simp only [UInt64.toBitVec_and, BitVec.getLsbD_and, u64_getLsbD_shl1 _ i hi,
      fieldMask_getLsbD bits i hi]
    cases i with
    | zero => simp
    | succ k =>
      simp only [Nat.succ_le_succ_iff, Nat.zero_le, decide_true, Bool.true_and, Nat.succ_sub_one,
        fieldMask_getLsbD bits k (by omega)]
      by_cases hk : k + 1 < bits
      · have hk' : k < bits := by omega
        simp [hk, hk']
      · simp [hk]
  rw [htb, hsh]

private theorem gfMulLoop_acc_xor (bits : Nat) (mod : UInt64) :
    ∀ k a b acc1 acc2,
      gfMulLoop bits mod k a b (acc1 ^^^ acc2) = acc1 ^^^ gfMulLoop bits mod k a b acc2
  | 0, _, _, _, _ => rfl
  | k + 1, a, b, acc1, acc2 => by
    simp only [gfMulLoop]
    split
    · rw [UInt64.xor_assoc, gfMulLoop_acc_xor bits mod k]
    · rw [gfMulLoop_acc_xor bits mod k]

private theorem gfMulLoop_zero_b (bits : Nat) (mod : UInt64) :
    ∀ k a acc, gfMulLoop bits mod k a 0 acc = acc
  | 0, _, _ => rfl
  | k + 1, a, acc => by
    simp [gfMulLoop, gfMulLoop_zero_b bits mod k]

private theorem gfMulLoop_zero_a (bits : Nat) (mod : UInt64) :
    ∀ k b acc, gfMulLoop bits mod k 0 b acc = acc
  | 0, _, _ => rfl
  | k + 1, b, acc => by
    simp only [gfMulLoop, lfsrStep_zero, UInt64.xor_zero, ite_self]
    exact gfMulLoop_zero_a bits mod k (b >>> 1) acc

theorem gfMul_zero_right (bits : Nat) (mod a : UInt64) : gfMul bits mod a 0 = 0 := by
  unfold gfMul
  simp [gfMulLoop_zero_b]

theorem gfMul_zero_left (bits : Nat) (mod b : UInt64) : gfMul bits mod 0 b = 0 := by
  unfold gfMul
  simp [gfMulLoop_zero_a]

private theorem gfMulLoop_masked (bits : Nat) (mod : UInt64) (hmod : mod &&& fieldMask bits = mod) :
    ∀ k a b acc,
      a &&& fieldMask bits = a → acc &&& fieldMask bits = acc →
      gfMulLoop bits mod k a b acc &&& fieldMask bits = gfMulLoop bits mod k a b acc
  | 0, _, _, _, _, hacc => hacc
  | k + 1, a, b, acc, ha, hacc => by
    simp only [gfMulLoop]
    apply gfMulLoop_masked bits mod hmod k _ _ _ (lfsrStep_masked bits mod a hmod)
    split
    · have hx := fromUint64_xor bits acc a
      unfold fromUint64 at hx
      rw [hx, hacc, ha]
    · exact hacc

theorem gfMul_masked (bits : Nat) (mod a b : UInt64) (h : ValidField bits mod) :
    gfMul bits mod a b &&& fieldMask bits = gfMul bits mod a b := by
  unfold gfMul
  exact gfMulLoop_masked bits mod h.2.2 bits (a &&& fieldMask bits) (b &&& fieldMask bits) 0
    (by rw [UInt64.and_assoc, UInt64.and_self]) (by simp)

theorem gfMul_one_right (bits : Nat) (mod a : UInt64) (h : ValidField bits mod) :
    gfMul bits mod a 1 = fromUint64 bits a := by
  unfold gfMul
  have h1 : (1 : UInt64) &&& fieldMask bits = 1 := fromUint64_one bits h.1
  rw [h1]
  cases hb : bits with
  | zero => exact absurd hb (by have := h.1; omega)
  | succ k =>
    simp only [gfMulLoop]
    have h11 : ((1 : UInt64) &&& 1 != 0) = true := by decide
    have h1sr : ((1 : UInt64) >>> 1) = 0 := by decide
    simp only [h11, ↓reduceIte, UInt64.zero_xor, h1sr, gfMulLoop_zero_b]
    rfl

private theorem u64_shr1_xor (b c : UInt64) : (b ^^^ c) >>> 1 = (b >>> 1) ^^^ (c >>> 1) := by
  apply u64_ext_bits
  intro i hi
  rw [u64_getLsbD_shr1 (b ^^^ c) i hi, UInt64.toBitVec_xor, BitVec.getLsbD_xor,
    UInt64.toBitVec_xor, BitVec.getLsbD_xor, u64_getLsbD_shr1 b i hi, u64_getLsbD_shr1 c i hi]

private theorem xor_four (a b c d : UInt64) : (a ^^^ b) ^^^ (c ^^^ d) = (a ^^^ c) ^^^ (b ^^^ d) := by
  calc (a ^^^ b) ^^^ (c ^^^ d)
      = a ^^^ (b ^^^ (c ^^^ d)) := UInt64.xor_assoc _ _ _
    _ = a ^^^ ((b ^^^ c) ^^^ d) := by rw [UInt64.xor_assoc]
    _ = a ^^^ ((c ^^^ b) ^^^ d) := by rw [UInt64.xor_comm b c]
    _ = a ^^^ (c ^^^ (b ^^^ d)) := by rw [UInt64.xor_assoc]
    _ = (a ^^^ c) ^^^ (b ^^^ d) := by rw [← UInt64.xor_assoc]

private theorem gfMulLoop_split_acc (bits : Nat) (mod : UInt64) (k : Nat) (a b x : UInt64) :
    gfMulLoop bits mod k a b x = x ^^^ gfMulLoop bits mod k a b 0 := by
  conv => lhs; rw [← @UInt64.xor_zero x]
  exact gfMulLoop_acc_xor bits mod k a b x 0

private theorem gfMulLoop_xor_b (bits : Nat) (mod : UInt64) :
    ∀ k a b c,
      gfMulLoop bits mod k a (b ^^^ c) 0 =
        gfMulLoop bits mod k a b 0 ^^^ gfMulLoop bits mod k a c 0
  | 0, _, _, _ => by simp [gfMulLoop]
  | k + 1, a, b, c => by
    simp only [gfMulLoop]
    have hstep : ∀ x : UInt64, gfMulLoop bits mod k (lfsrStep bits mod a) (x >>> 1)
        (if (x &&& 1) != 0 then 0 ^^^ a else 0) =
        (if (x &&& 1) != 0 then a else 0) ^^^ gfMulLoop bits mod k (lfsrStep bits mod a) (x >>> 1) 0 := by
      intro x
      split
      · rw [UInt64.zero_xor, gfMulLoop_split_acc]
      · rw [UInt64.zero_xor]
    rw [hstep (b ^^^ c), hstep b, hstep c, u64_shr1_xor, gfMulLoop_xor_b bits mod k]
    have hl : (if ((b ^^^ c) &&& 1) != 0 then a else 0) =
        (if (b &&& 1) != 0 then a else 0) ^^^ (if (c &&& 1) != 0 then a else 0) := by
      have hb0 : (((b ^^^ c) &&& 1) != 0) = (((b &&& 1) != 0) ^^ ((c &&& 1) != 0)) := by
        have h1 : ∀ x : UInt64, ((x &&& 1) != 0) = x.toBitVec.getLsbD 0 := by
          intro x
          simpa using topBit_eq 1 (by omega) (by omega) x
        rw [h1 (b ^^^ c), h1 b, h1 c]
        simp [UInt64.toBitVec_xor]
      rw [hb0]
      cases (b &&& 1 != 0) <;> cases (c &&& 1 != 0) <;> simp [UInt64.xor_self]
    rw [hl]
    exact xor_four _ _ _ _

theorem gfMul_xor_right (bits : Nat) (mod a b c : UInt64) :
    gfMul bits mod a (b ^^^ c) = gfMul bits mod a b ^^^ gfMul bits mod a c := by
  unfold gfMul
  have hbc : (b ^^^ c) &&& fieldMask bits = (b &&& fieldMask bits) ^^^ (c &&& fieldMask bits) :=
    fromUint64_xor bits b c
  rw [hbc]
  exact gfMulLoop_xor_b bits mod bits _ _ _

private theorem gfMulLoop_xor_a (bits : Nat) (mod : UInt64) (hb1 : 1 ≤ bits) (hb64 : bits ≤ 64) :
    ∀ k a1 a2 b,
      gfMulLoop bits mod k (a1 ^^^ a2) b 0 =
        gfMulLoop bits mod k a1 b 0 ^^^ gfMulLoop bits mod k a2 b 0
  | 0, _, _, _ => by simp [gfMulLoop]
  | k + 1, a1, a2, b => by
    simp only [gfMulLoop, lfsrStep_xor bits mod a1 a2 hb1 hb64]
    by_cases hb0 : (b &&& 1) != 0
    · simp only [hb0, ↓reduceIte, UInt64.zero_xor]
      rw [gfMulLoop_split_acc bits mod k _ _ (a1 ^^^ a2),
        gfMulLoop_split_acc bits mod k _ _ a1,
        gfMulLoop_split_acc bits mod k _ _ a2,
        gfMulLoop_xor_a bits mod hb1 hb64 k]
      exact xor_four _ _ _ _
    · simp only [hb0, Bool.false_eq_true, ↓reduceIte]
      exact gfMulLoop_xor_a bits mod hb1 hb64 k _ _ _

theorem gfMul_xor_left (bits : Nat) (mod a b c : UInt64) (h : ValidField bits mod) :
    gfMul bits mod (a ^^^ b) c = gfMul bits mod a c ^^^ gfMul bits mod b c := by
  unfold gfMul
  have hab : (a ^^^ b) &&& fieldMask bits = (a &&& fieldMask bits) ^^^ (b &&& fieldMask bits) :=
    fromUint64_xor bits a b
  rw [hab]
  exact gfMulLoop_xor_a bits mod h.1 h.2.1 bits _ _ _

private theorem gfMulLoop_lfsrStep (bits : Nat) (mod : UInt64) (hb1 : 1 ≤ bits) (hb64 : bits ≤ 64) :
    ∀ k a b acc,
      lfsrStep bits mod (gfMulLoop bits mod k a b acc) =
        gfMulLoop bits mod k (lfsrStep bits mod a) b (lfsrStep bits mod acc)
  | 0, _, _, _ => rfl
  | k + 1, a, b, acc => by
    simp only [gfMulLoop]
    split
    · rw [gfMulLoop_lfsrStep bits mod hb1 hb64 k, lfsrStep_xor bits mod acc a hb1 hb64]
    · rw [gfMulLoop_lfsrStep bits mod hb1 hb64 k]

theorem gfMul_lfsrStep_left (bits : Nat) (mod a b : UInt64) (h : ValidField bits mod) :
    gfMul bits mod (lfsrStep bits mod a) b = lfsrStep bits mod (gfMul bits mod a b) := by
  unfold gfMul
  rw [lfsrStep_masked bits mod a h.2.2, ← lfsrStep_mask_arg bits mod a h.1 h.2.1]
  rw [gfMulLoop_lfsrStep bits mod h.1 h.2.1 bits, lfsrStep_zero]

private theorem lfsrStep_shl1 (bits : Nat) (mod : UInt64) (hb1 : 1 ≤ bits) (hb64 : bits ≤ 64)
    (j : Nat) (hj : j + 1 < bits) :
    lfsrStep bits mod (1 <<< j.toUInt64) = 1 <<< (j + 1).toUInt64 := by
  unfold lfsrStep
  dsimp only
  have hne : (bits == 0) = false := by simp; omega
  simp only [hne, Bool.false_eq_true, ↓reduceIte]
  rw [topBit_eq bits hb1 hb64, u64_getLsbD_one_shl j (bits - 1) (by omega) (by omega)]
  have hneq : ¬(bits - 1 = j) := by omega
  simp only [hneq, decide_false, Bool.false_eq_true, ↓reduceIte]
  apply u64_ext_bits
  intro i hi
  rw [UInt64.toBitVec_and, BitVec.getLsbD_and, u64_getLsbD_shl1 _ i hi,
    fieldMask_getLsbD bits i hi, u64_getLsbD_one_shl (j + 1) i (by omega) hi]
  by_cases hi1 : 1 ≤ i
  · rw [u64_getLsbD_one_shl j (i - 1) (by omega) (by omega)]
    by_cases hij : i = j + 1
    · subst hij; simp [hj]
    · have hne1 : ¬(i - 1 = j) := by omega
      simp [hij, hne1]
  · have hne1 : ¬(i = j + 1) := by omega
    simp [hi1, hne1]

private theorem lfsrIter_one (bits : Nat) (mod : UInt64) (hb1 : 1 ≤ bits) (hb64 : bits ≤ 64) :
    ∀ j, j < bits → lfsrIter bits mod j 1 = 1 <<< j.toUInt64
  | 0, _ => by
    show (1 : UInt64) = (1 : UInt64) <<< (0 : Nat).toUInt64
    decide
  | j + 1, hj => by
    rw [lfsrIter, lfsrIter_one bits mod hb1 hb64 j (by omega)]
    exact lfsrStep_shl1 bits mod hb1 hb64 j hj

private theorem lfsrIter_add (bits : Nat) (mod : UInt64) :
    ∀ m n x, lfsrIter bits mod (m + n) x = lfsrIter bits mod m (lfsrIter bits mod n x)
  | 0, _, _ => by simp [lfsrIter]
  | m + 1, n, x => by
    rw [Nat.succ_add, lfsrIter, lfsrIter, lfsrIter_add bits mod m n x]

private theorem lfsrIter_bits_one (bits : Nat) (mod : UInt64) (h : ValidField bits mod) :
    lfsrIter bits mod bits 1 = mod := by
  have hb : bits = (bits - 1) + 1 := by have := h.1; omega
  have hstep : lfsrIter bits mod bits 1 = lfsrStep bits mod (lfsrIter bits mod (bits - 1) 1) := by
    conv => lhs; arg 3; rw [hb]
    rfl
  rw [hstep, lfsrIter_one bits mod h.1 h.2.1 (bits - 1) (by have := h.1; omega)]
  unfold lfsrStep
  dsimp only
  have hne : (bits == 0) = false := by have := h.1; simp; omega
  simp only [hne, Bool.false_eq_true, ↓reduceIte]
  rw [topBit_eq bits h.1 h.2.1, u64_getLsbD_one_shl (bits - 1) (bits - 1) (by have := h.2.1; omega) (by have := h.2.1; omega)]
  simp only [decide_true, ↓reduceIte]
  have hsh0 : (((1 : UInt64) <<< (bits - 1).toUInt64) <<< 1) &&& fieldMask bits = 0 := by
    apply u64_ext_bits
    intro i hi
    rw [UInt64.toBitVec_and, BitVec.getLsbD_and, u64_getLsbD_shl1 _ i hi, fieldMask_getLsbD bits i hi]
    by_cases hi1 : 1 ≤ i
    · rw [u64_getLsbD_one_shl (bits - 1) (i - 1) (by have := h.2.1; omega) (by omega)]
      by_cases hib : i < bits
      · have hne1 : ¬(i - 1 = bits - 1) := by omega
        simp [hne1]
      · simp [hib]
    · simp [hi1]
  rw [hsh0, UInt64.zero_xor]

private theorem gfMulLoop_basis (bits : Nat) (mod : UInt64) (hb1 : 1 ≤ bits) (hb64 : bits ≤ 64) :
    ∀ k j b, j + k ≤ bits →
      gfMulLoop bits mod k (1 <<< j.toUInt64) b 0 =
        (b &&& fieldMask k) <<< j.toUInt64
  | 0, _, _, _ => by
    simp only [gfMulLoop]
    have hm0 : fieldMask 0 = 0 := by decide
    rw [hm0]
    simp
  | 1, j, b, hjk => by
    simp only [gfMulLoop, UInt64.zero_xor]
    apply u64_ext_bits
    intro i hi
    have hb0 : ((b &&& 1) != 0) = b.toBitVec.getLsbD 0 := by
      simpa using topBit_eq 1 (by omega) (by omega) b
    rw [hb0, u64_getLsbD_shl _ j i (by omega) hi]
    by_cases hle : j ≤ i
    · rw [UInt64.toBitVec_and, BitVec.getLsbD_and, fieldMask_getLsbD 1 (i - j) (by omega)]
      by_cases hij : i = j
      · subst hij
        simp only [Nat.le_refl, decide_true, Bool.true_and, Nat.sub_self,
          show (0 : Nat) < 1 by omega, Bool.and_true]
        cases b.toBitVec.getLsbD 0
        · simp
        · simp only [↓reduceIte]; rw [u64_getLsbD_one_shl i i (by omega) hi]; simp
      · have hn1 : ¬(i - j < 1) := by omega
        simp only [hn1, decide_false, Bool.and_false]
        cases b.toBitVec.getLsbD 0
        · simp
        · simp only [↓reduceIte]; rw [u64_getLsbD_one_shl j i (by omega) hi]; simp [hij]
    · simp only [hle, decide_false, Bool.false_and]
      cases b.toBitVec.getLsbD 0
      · simp
      · have hij : i ≠ j := by omega
        simp only [↓reduceIte]; rw [u64_getLsbD_one_shl j i (by omega) hi]; simp [hij]
  | k + 2, j, b, hjk => by
    rw [gfMulLoop]
    rw [lfsrStep_shl1 bits mod hb1 hb64 j (by omega)]
    have hstep : gfMulLoop bits mod (k + 1) (1 <<< (j + 1).toUInt64) (b >>> 1)
        (if (b &&& 1) != 0 then (0 : UInt64) ^^^ (1 <<< j.toUInt64) else 0) =
        (if (b &&& 1) != 0 then (1 <<< j.toUInt64) else 0) ^^^
          gfMulLoop bits mod (k + 1) (1 <<< (j + 1).toUInt64) (b >>> 1) 0 := by
      split
      · rw [UInt64.zero_xor, gfMulLoop_split_acc]
      · rw [UInt64.zero_xor]
    rw [hstep, gfMulLoop_basis bits mod hb1 hb64 (k + 1) (j + 1) (b >>> 1) (by omega)]
    apply u64_ext_bits
    intro i hi
    have hb0 : ((b &&& 1) != 0) = b.toBitVec.getLsbD 0 := by
      simpa using topBit_eq 1 (by omega) (by omega) b
    rw [UInt64.toBitVec_xor, BitVec.getLsbD_xor,
      u64_getLsbD_shl _ (j + 1) i (by omega) hi,
      u64_getLsbD_shl _ j i (by omega) hi]
    by_cases hij : i < j
    · have hn1 : ¬(j ≤ i) := by omega
      have hn2 : ¬(j + 1 ≤ i) := by omega
      have hne : i ≠ j := by omega
      simp only [hn1, hn2, decide_false, Bool.false_and, Bool.xor_false]
      cases ((b &&& 1) != 0)
      · simp
      · simp only [↓reduceIte]; rw [u64_getLsbD_one_shl j i (by omega) hi]; simp [hne]
    · by_cases hieq : i = j
      · subst hieq
        have hn2 : ¬(i + 1 ≤ i) := by omega
        simp only [Nat.le_refl, decide_true, Bool.true_and, hn2, decide_false, Bool.false_and,
          Bool.xor_false, UInt64.toBitVec_and, BitVec.getLsbD_and, Nat.sub_self,
          fieldMask_getLsbD (k + 2) 0 (by omega), show (0 : Nat) < k + 2 by omega, Bool.and_true]
        rw [hb0]
        cases b.toBitVec.getLsbD 0
        · simp
        · simp only [↓reduceIte]; rw [u64_getLsbD_one_shl i i (by omega) hi]; simp
      · have hle1 : j ≤ i := by omega
        have hle2 : j + 1 ≤ i := by omega
        have hne : i ≠ j := by omega
        have hl0 : (if (b &&& 1) != 0 then (1 : UInt64) <<< j.toUInt64 else 0).toBitVec.getLsbD i = false := by
          cases ((b &&& 1) != 0)
          · simp
          · simp only [↓reduceIte]; rw [u64_getLsbD_one_shl j i (by omega) hi]; simp [hne]
        rw [hl0, Bool.false_xor]
        simp only [hle1, hle2, decide_true, Bool.true_and, UInt64.toBitVec_and, BitVec.getLsbD_and,
          u64_getLsbD_shr1 b (i - (j + 1)) (by omega),
          fieldMask_getLsbD (k + 1) (i - (j + 1)) (by omega),
          fieldMask_getLsbD (k + 2) (i - j) (by omega),
          show i - (j + 1) + 1 = i - j by omega]
        have hlt_eq : decide (i - (j + 1) < k + 1) = decide (i - j < k + 2) := by
          by_cases h : i - (j + 1) < k + 1 <;> simp [h, show (i - j < k + 2) ↔ (i - (j + 1) < k + 1) by omega]
        rw [hlt_eq]

theorem gfMul_one_left (bits : Nat) (mod b : UInt64) (h : ValidField bits mod) :
    gfMul bits mod 1 b = fromUint64 bits b := by
  unfold gfMul
  have h1m : (1 : UInt64) &&& fieldMask bits = 1 := fromUint64_one bits h.1
  rw [h1m]
  have hsh0 : ∀ x : UInt64, x <<< (0 : Nat).toUInt64 = x := by
    intro x
    apply u64_ext_bits
    intro i hi
    rw [u64_getLsbD_shl x 0 i (by omega) hi]
    simp
  have h0 := gfMulLoop_basis bits mod h.1 h.2.1 bits 0 (b &&& fieldMask bits) (by omega)
  rw [hsh0, hsh0] at h0
  rw [h0, UInt64.and_assoc, UInt64.and_self]
  rfl

private theorem gfMul_iter_lfsr (bits : Nat) (mod : UInt64) (h : ValidField bits mod) :
    ∀ n a b, gfMul bits mod (lfsrIter bits mod n a) b = lfsrIter bits mod n (gfMul bits mod a b)
  | 0, _, _ => rfl
  | n + 1, a, b => by
    rw [lfsrIter, lfsrIter, gfMul_lfsrStep_left bits mod _ b h, gfMul_iter_lfsr bits mod h n a b]

private theorem gfMul_mask_left (bits : Nat) (mod a b : UInt64) :
    gfMul bits mod (a &&& fieldMask bits) b = gfMul bits mod a b := by
  unfold gfMul
  rw [UInt64.and_assoc, UInt64.and_self]

private theorem gfMul_mask_right (bits : Nat) (mod a b : UInt64) :
    gfMul bits mod a (b &&& fieldMask bits) = gfMul bits mod a b := by
  unfold gfMul
  rw [UInt64.and_assoc, UInt64.and_self]

private theorem linear_eq_of_basis (bits : Nat) (hb64 : bits ≤ 64)
    (f g : UInt64 → UInt64)
    (hf0 : f 0 = 0) (hg0 : g 0 = 0)
    (hfx : ∀ x y, f (x ^^^ y) = f x ^^^ f y)
    (hgx : ∀ x y, g (x ^^^ y) = g x ^^^ g y)
    (hbasis : ∀ j, j < bits → f (1 <<< j.toUInt64) = g (1 <<< j.toUInt64)) :
    ∀ a, a &&& fieldMask bits = a → f a = g a := by
  suffices aux : ∀ k a, k ≤ bits → a &&& fieldMask k = a → f a = g a by
    intro a ha
    exact aux bits a (Nat.le_refl _) ha
  intro k
  induction k with
  | zero =>
    intro a _ ha
    have hm0 : fieldMask 0 = 0 := by decide
    rw [hm0] at ha
    simp at ha
    rw [← ha, hf0, hg0]
  | succ k ih =>
    intro a hk ha
    let lo := a &&& fieldMask k
    let hiBit := a.toBitVec.getLsbD k
    let hi := if hiBit then (1 : UInt64) <<< k.toUInt64 else 0
    have hdecomp : a = lo ^^^ hi := by
      apply u64_ext_bits
      intro i hi64
      have ha_i : a.toBitVec.getLsbD i = (a.toBitVec.getLsbD i && decide (i < k + 1)) := by
        have h1 : (a &&& fieldMask (k + 1)).toBitVec.getLsbD i = a.toBitVec.getLsbD i :=
          congrArg (fun x => x.toBitVec.getLsbD i) ha
        rw [UInt64.toBitVec_and, BitVec.getLsbD_and, fieldMask_getLsbD (k + 1) i hi64] at h1
        exact h1.symm
      rw [UInt64.toBitVec_xor, BitVec.getLsbD_xor]
      simp only [lo, UInt64.toBitVec_and, BitVec.getLsbD_and, fieldMask_getLsbD k i hi64]
      by_cases hik : i < k
      · have hne : i ≠ k := by omega
        have hhi : hi.toBitVec.getLsbD i = false := by
          simp only [hi]
          cases hiBit
          · simp
          · simp only [↓reduceIte]
            rw [u64_getLsbD_one_shl k i (by omega) hi64]
            simp [hne]
        simp [hik, hhi]
      · by_cases hieq : i = k
        · subst hieq
          simp only [Nat.lt_irrefl, decide_false, Bool.and_false, Bool.false_xor]
          simp only [hi, hiBit]
          by_cases hbk : a.toBitVec.getLsbD i = true
          · simp only [hbk, ↓reduceIte]
            rw [u64_getLsbD_one_shl i i (by omega) hi64]
            simp
          · have hbf : a.toBitVec.getLsbD i = false := by cases h : a.toBitVec.getLsbD i <;> simp_all
            simp [hbf]
        · have hge : ¬(i < k + 1) := by omega
          have hne : i ≠ k := hieq
          have hlo0 : decide (i < k) = false := by simp [hik]
          have hhi0 : hi.toBitVec.getLsbD i = false := by
            simp only [hi]
            cases hiBit
            · simp
            · simp only [↓reduceIte]
              rw [u64_getLsbD_one_shl k i (by omega) hi64]
              simp [hne]
          rw [ha_i, hlo0, hhi0]
          simp [hge]
    rw [hdecomp, hfx, hgx]
    have hlo_eq : f lo = g lo := ih lo (by omega) (by simp [lo, UInt64.and_assoc, UInt64.and_self])
    have hhi_eq : f hi = g hi := by
      simp only [hi]
      cases hiBit
      · exact hf0.trans hg0.symm
      · exact hbasis k (by omega)
    rw [hlo_eq, hhi_eq]

private theorem lfsrIter_zero (bits : Nat) (mod : UInt64) :
    ∀ n, lfsrIter bits mod n 0 = 0
  | 0 => rfl
  | n + 1 => by rw [lfsrIter, lfsrIter_zero bits mod n, lfsrStep_zero]

private theorem lfsrIter_xor (bits : Nat) (mod : UInt64) (hb1 : 1 ≤ bits) (hb64 : bits ≤ 64) :
    ∀ n x y, lfsrIter bits mod n (x ^^^ y) = lfsrIter bits mod n x ^^^ lfsrIter bits mod n y
  | 0, _, _ => rfl
  | n + 1, x, y => by
    rw [lfsrIter, lfsrIter, lfsrIter, lfsrIter_xor bits mod hb1 hb64 n x y,
      lfsrStep_xor bits mod _ _ hb1 hb64]

theorem lfsrIter_bits (bits : Nat) (mod a : UInt64) (h : ValidField bits mod)
    (ha : a &&& fieldMask bits = a) :
    lfsrIter bits mod bits a = gfMul bits mod a mod := by
  apply linear_eq_of_basis bits h.2.1
    (fun x => lfsrIter bits mod bits x)
    (fun x => gfMul bits mod x mod)
    (lfsrIter_zero bits mod bits)
    (gfMul_zero_left bits mod mod)
    (lfsrIter_xor bits mod h.1 h.2.1 bits)
    (fun x y => gfMul_xor_left bits mod x y mod h)
    _ a ha
  intro j hj
  rw [← lfsrIter_one bits mod h.1 h.2.1 j hj]
  rw [← lfsrIter_add, Nat.add_comm bits j, lfsrIter_add, lfsrIter_bits_one bits mod h]
  rw [gfMul_iter_lfsr bits mod h j 1 mod, gfMul_one_left bits mod mod h]
  unfold fromUint64
  rw [h.2.2]

private theorem gfMulLoop_basis_right_step (bits : Nat) (mod a : UInt64) (h : ValidField bits mod)
    (ha : a &&& fieldMask bits = a) (j : Nat) (hj : j < bits) :
    gfMul bits mod a (1 <<< j.toUInt64) = lfsrIter bits mod j a := by
  have h1 : ∀ k n x, n < k → k ≤ bits →
      gfMulLoop bits mod k x (1 <<< n.toUInt64) 0 = lfsrIter bits mod n x := by
    intro k
    induction k with
    | zero => intro n _ hn; omega
    | succ m ih =>
      intro n x hn hmb
      cases n with
      | zero =>
        simp only [gfMulLoop, lfsrIter]
        have hs0 : (1 : UInt64) <<< (0 : Nat).toUInt64 = 1 := by decide
        have h11 : ((1 : UInt64) &&& 1 != 0) = true := by decide
        have h1r : ((1 : UInt64) >>> 1) = 0 := by decide
        simp only [hs0, h11, ↓reduceIte, UInt64.zero_xor, h1r, gfMulLoop_zero_b]
      | succ p =>
        simp only [gfMulLoop]
        have hp0 : (((1 : UInt64) <<< (p + 1).toUInt64) &&& 1 != 0) = false := by
          have hb0 := topBit_eq 1 (by omega) (by omega) ((1 : UInt64) <<< (p + 1).toUInt64)
          have hbit0 := u64_getLsbD_one_shl (p + 1) 0 (by have := h.2.1; omega) (by omega)
          have hshr0 : ((1 : UInt64) <<< (p + 1).toUInt64) >>> (1 - 1).toUInt64 = (1 : UInt64) <<< (p + 1).toUInt64 := by
            apply u64_ext_bits
            intro i _
            simp
          rw [hshr0, hbit0] at hb0
          simpa using hb0
        have hpr : ((1 : UInt64) <<< (p + 1).toUInt64) >>> 1 = 1 <<< p.toUInt64 := by
          apply u64_ext_bits
          intro i hi
          rw [u64_getLsbD_shr1 _ i hi, u64_getLsbD_one_shl p i (by have := h.2.1; omega) hi]
          by_cases hi63 : i + 1 < 64
          · rw [u64_getLsbD_one_shl (p + 1) (i + 1) (by have := h.2.1; omega) hi63]
            by_cases hip : i = p <;> simp [hip]
          · have hi63eq : i = 63 := by omega
            subst hi63eq
            have hne : ¬(63 = p) := by have := h.2.1; omega
            simp [hne]
        simp only [hp0, Bool.false_eq_true, ↓reduceIte, hpr]
        rw [ih p (lfsrStep bits mod x) (by omega) (by omega)]
        have hstep : ∀ q y, lfsrIter bits mod q (lfsrStep bits mod y) = lfsrIter bits mod (q + 1) y := by
          intro q y
          have := lfsrIter_add bits mod q 1 y
          simpa [lfsrIter] using this.symm
        exact hstep p x
  unfold gfMul
  have hmask1 : ((1 : UInt64) <<< j.toUInt64) &&& fieldMask bits = 1 <<< j.toUInt64 := by
    apply u64_ext_bits
    intro i hi
    rw [UInt64.toBitVec_and, BitVec.getLsbD_and, fieldMask_getLsbD bits i hi,
      u64_getLsbD_one_shl j i (by have := h.2.1; omega) hi]
    by_cases hij : i = j
    · subst hij; simp [hj]
    · simp [hij]
  rw [ha, hmask1]
  exact h1 bits j a hj (Nat.le_refl _)

theorem gfMul_comm (bits : Nat) (mod a b : UInt64) (h : ValidField bits mod) :
    gfMul bits mod a b = gfMul bits mod b a := by
  rw [← gfMul_mask_left bits mod a b, ← gfMul_mask_right bits mod (a &&& fieldMask bits) b]
  rw [← gfMul_mask_left bits mod b a, ← gfMul_mask_right bits mod (b &&& fieldMask bits) a]
  let am := a &&& fieldMask bits
  let bm := b &&& fieldMask bits
  have ham : am &&& fieldMask bits = am := by simp [am, UInt64.and_assoc, UInt64.and_self]
  have hbm : bm &&& fieldMask bits = bm := by simp [bm, UInt64.and_assoc, UInt64.and_self]
  change gfMul bits mod am bm = gfMul bits mod bm am
  apply linear_eq_of_basis bits h.2.1
    (fun x => gfMul bits mod x bm)
    (fun x => gfMul bits mod bm x)
    (gfMul_zero_left bits mod bm)
    (gfMul_zero_right bits mod bm)
    (fun x y => gfMul_xor_left bits mod x y bm h)
    (fun x y => gfMul_xor_right bits mod bm x y)
    _ am ham
  intro j hj
  rw [gfMulLoop_basis_right_step bits mod bm h hbm j hj]
  rw [← lfsrIter_one bits mod h.1 h.2.1 j hj]
  rw [gfMul_iter_lfsr bits mod h j 1 bm, gfMul_one_left bits mod bm h]
  unfold fromUint64
  rw [hbm]

theorem gfMul_lfsrStep_right (bits : Nat) (mod a b : UInt64) (h : ValidField bits mod) :
    gfMul bits mod a (lfsrStep bits mod b) = lfsrStep bits mod (gfMul bits mod a b) := by
  rw [gfMul_comm bits mod a (lfsrStep bits mod b) h,
    gfMul_lfsrStep_left bits mod b a h,
    gfMul_comm bits mod b a h]

theorem gfMul_assoc (bits : Nat) (mod a b c : UInt64) (h : ValidField bits mod) :
    gfMul bits mod (gfMul bits mod a b) c = gfMul bits mod a (gfMul bits mod b c) := by
  rw [← gfMul_mask_left bits mod a b, ← gfMul_mask_left bits mod a (gfMul bits mod b c)]
  let am := a &&& fieldMask bits
  have ham : am &&& fieldMask bits = am := by simp [am, UInt64.and_assoc, UInt64.and_self]
  change gfMul bits mod (gfMul bits mod am b) c = gfMul bits mod am (gfMul bits mod b c)
  apply linear_eq_of_basis bits h.2.1
    (fun x => gfMul bits mod (gfMul bits mod x b) c)
    (fun x => gfMul bits mod x (gfMul bits mod b c))
    (by rw [gfMul_zero_left, gfMul_zero_left])
    (gfMul_zero_left bits mod _)
    (fun x y => by rw [gfMul_xor_left bits mod x y b h, gfMul_xor_left bits mod _ _ c h])
    (fun x y => gfMul_xor_left bits mod x y _ h)
    _ am ham
  intro j hj
  rw [← lfsrIter_one bits mod h.1 h.2.1 j hj]
  rw [gfMul_iter_lfsr bits mod h j 1 b, gfMul_iter_lfsr bits mod h j _ c,
    gfMul_iter_lfsr bits mod h j 1 (gfMul bits mod b c),
    gfMul_one_left bits mod b h, gfMul_one_left bits mod (gfMul bits mod b c) h]
  unfold fromUint64
  rw [gfMul_mask_left, gfMul_masked bits mod b c h]

theorem gfSqr_zero (bits : Nat) (mod : UInt64) : gfSqr bits mod 0 = 0 :=
  gfMul_zero_left bits mod 0

theorem gfSqr_one (bits : Nat) (mod : UInt64) (h : ValidField bits mod) :
    gfSqr bits mod 1 = 1 := by
  unfold gfSqr
  rw [gfMul_one_left bits mod 1 h, fromUint64_one bits h.1]

theorem gfSqr_masked (bits : Nat) (mod a : UInt64) (h : ValidField bits mod) :
    gfSqr bits mod a &&& fieldMask bits = gfSqr bits mod a :=
  gfMul_masked bits mod a a h

theorem gfSqr_xor (bits : Nat) (mod a b : UInt64) (h : ValidField bits mod) :
    gfSqr bits mod (a ^^^ b) = gfSqr bits mod a ^^^ gfSqr bits mod b := by
  unfold gfSqr
  rw [gfMul_xor_left bits mod a b (a ^^^ b) h,
    gfMul_xor_right bits mod a a b, gfMul_xor_right bits mod b a b,
    gfMul_comm bits mod b a h]
  let p := gfMul bits mod a b
  change (gfMul bits mod a a ^^^ p) ^^^ (p ^^^ gfMul bits mod b b) =
    gfMul bits mod a a ^^^ gfMul bits mod b b
  calc (gfMul bits mod a a ^^^ p) ^^^ (p ^^^ gfMul bits mod b b)
      = gfMul bits mod a a ^^^ (p ^^^ (p ^^^ gfMul bits mod b b)) := UInt64.xor_assoc _ _ _
    _ = gfMul bits mod a a ^^^ ((p ^^^ p) ^^^ gfMul bits mod b b) := by rw [UInt64.xor_assoc]
    _ = gfMul bits mod a a ^^^ gfMul bits mod b b := by rw [UInt64.xor_self, UInt64.zero_xor]

theorem gfSqr_mul (bits : Nat) (mod a b : UInt64) (h : ValidField bits mod) :
    gfSqr bits mod (gfMul bits mod a b) = gfMul bits mod (gfSqr bits mod a) (gfSqr bits mod b) := by
  unfold gfSqr
  calc gfMul bits mod (gfMul bits mod a b) (gfMul bits mod a b)
      = gfMul bits mod a (gfMul bits mod b (gfMul bits mod a b)) := gfMul_assoc bits mod a b _ h
    _ = gfMul bits mod a (gfMul bits mod (gfMul bits mod b a) b) := by rw [← gfMul_assoc bits mod b a b h]
    _ = gfMul bits mod a (gfMul bits mod (gfMul bits mod a b) b) := by rw [gfMul_comm bits mod b a h]
    _ = gfMul bits mod a (gfMul bits mod a (gfMul bits mod b b)) := by rw [gfMul_assoc bits mod a b b h]
    _ = gfMul bits mod (gfMul bits mod a a) (gfMul bits mod b b) := (gfMul_assoc bits mod a a _ h).symm

theorem gfInv_zero (bits : Nat) (mod : UInt64) : gfInv bits mod 0 = 0 := by
  simp [gfInv]

theorem gfInv_one (bits : Nat) (mod : UInt64) (h : ValidField bits mod) (h2 : 2 ≤ bits) :
    gfInv bits mod 1 = 1 := by
  unfold gfInv
  dsimp only
  have h1m : (1 : UInt64) &&& fieldMask bits = 1 := fromUint64_one bits h.1
  have h10 : ((1 : UInt64) == 0) = false := by decide
  have hb2 : decide (bits < 2) = false := by simp; omega
  simp only [h1m, h10, hb2, Bool.or_self, Bool.false_eq_true, ↓reduceIte, gfSqr_one bits mod h]
  have aux : ∀ k, gfInvLoop bits mod k 1 1 = 1 := by
    intro k
    induction k with
    | zero => rfl
    | succ m ih =>
      simp only [gfInvLoop, gfSqr_one bits mod h, gfMul_one_left bits mod 1 h, fromUint64_one bits h.1]
      exact ih
  exact aux (bits - 2)

end Minisketch
