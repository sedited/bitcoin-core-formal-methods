import Aes

namespace Aes

private theorem uint8_xor_assoc (a b c : UInt8) : (a ^^^ b) ^^^ c = a ^^^ (b ^^^ c) := by
  apply UInt8.eq_of_toBitVec_eq
  ext i hi
  simp only [UInt8.toBitVec_xor, BitVec.getElem_xor]
  cases a.toBitVec[i] <;> cases b.toBitVec[i] <;> cases c.toBitVec[i] <;> rfl

private theorem uint8_xor_comm (a b : UInt8) : a ^^^ b = b ^^^ a := by
  apply UInt8.eq_of_toBitVec_eq
  ext i hi
  simp only [UInt8.toBitVec_xor, BitVec.getElem_xor]
  cases a.toBitVec[i] <;> cases b.toBitVec[i] <;> rfl

local instance : Std.Associative (α := UInt8) (· ^^^ ·) := ⟨uint8_xor_assoc⟩
local instance : Std.Commutative (α := UInt8) (· ^^^ ·) := ⟨uint8_xor_comm⟩

private theorem uint8_xor_self (a : UInt8) : a ^^^ a = 0 := by
  apply UInt8.eq_of_toBitVec_eq
  ext i hi
  simp only [UInt8.toBitVec_xor, BitVec.getElem_xor, UInt8.toBitVec_ofNat, BitVec.getElem_zero]
  cases a.toBitVec[i] <;> rfl

private theorem uint8_xor_zero (a : UInt8) : a ^^^ 0 = a := by
  apply UInt8.eq_of_toBitVec_eq
  ext i hi
  simp only [UInt8.toBitVec_xor, BitVec.getElem_xor, UInt8.toBitVec_ofNat, BitVec.getElem_zero]
  cases a.toBitVec[i] <;> rfl

private theorem uint8_zero_xor (a : UInt8) : 0 ^^^ a = a := by
  rw [uint8_xor_comm, uint8_xor_zero]

private theorem uint8_xor_cancel (a b : UInt8) : (a ^^^ b) ^^^ b = a := by
  rw [uint8_xor_assoc, uint8_xor_self, uint8_xor_zero]

private theorem forall_uint8 (P : UInt8 → Prop)
    (h : ∀ a b : Fin 16, P (UInt8.ofNat (16 * a.1 + b.1))) (x : UInt8) : P x := by
  have hx : x = UInt8.ofNat (16 * (x.toNat / 16) + x.toNat % 16) := by
    rw [Nat.div_add_mod, UInt8.ofNat_toNat]
  rw [hx]
  exact h ⟨x.toNat / 16, by have := x.toNat_lt; omega⟩ ⟨x.toNat % 16, Nat.mod_lt _ (by omega)⟩

theorem invSbox_sbox (x : UInt8) : invSbox (sbox x) = x :=
  forall_uint8 (fun y => invSbox (sbox y) = y) (by decide) x

theorem sbox_invSbox (x : UInt8) : sbox (invSbox x) = x :=
  forall_uint8 (fun y => sbox (invSbox y) = y) (by decide) x

theorem addRoundKey_involutive (s rk : Block) : addRoundKey (addRoundKey s rk) rk = s := by
  cases s; cases rk
  simp only [addRoundKey, uint8_xor_cancel]

theorem invSubBytes_subBytes (s : Block) : invSubBytes (subBytes s) = s := by
  cases s
  simp only [invSubBytes, subBytes, invSbox_sbox]

theorem subBytes_invSubBytes (s : Block) : subBytes (invSubBytes s) = s := by
  cases s
  simp only [subBytes, invSubBytes, sbox_invSbox]

theorem invShiftRows_shiftRows (s : Block) : invShiftRows (shiftRows s) = s := by
  cases s; rfl

theorem shiftRows_invShiftRows (s : Block) : shiftRows (invShiftRows s) = s := by
  cases s; rfl

private theorem xtime_xor (a b : UInt8) : xtime (a ^^^ b) = xtime a ^^^ xtime b := by
  have hbit : ∀ x : UInt8, ((x &&& 0x80) != 0) = x.toBitVec[7] :=
    forall_uint8 (fun y => ((y &&& 0x80) != 0) = y.toBitVec[7]) (by decide)
  have hshl : ((a ^^^ b) <<< 1) = (a <<< 1) ^^^ (b <<< 1) := by
    apply UInt8.eq_of_toBitVec_eq
    ext i hi
    simp only [UInt8.toBitVec_xor, UInt8.toBitVec_shiftLeft, BitVec.getElem_xor]
    cases h : decide (i = 0) <;> simp [h]
  unfold xtime
  rw [hshl, hbit (a ^^^ b), hbit a, hbit b]
  simp only [UInt8.toBitVec_xor, BitVec.getElem_xor]
  cases a.toBitVec[7] <;> cases b.toBitVec[7]
  · simp only [Bool.false_xor, Bool.false_eq_true, ↓reduceIte, uint8_xor_zero]
  · simp only [Bool.false_xor, Bool.false_eq_true, ↓reduceIte, uint8_xor_zero]; ac_rfl
  · simp only [Bool.true_xor, Bool.not_false, Bool.false_eq_true, ↓reduceIte, uint8_xor_zero]; ac_rfl
  · simp only [Bool.true_xor, Bool.not_true, Bool.false_eq_true, ↓reduceIte, uint8_xor_zero]
    have hcancel : ((a <<< 1) ^^^ (0x1b : UInt8)) ^^^ ((b <<< 1) ^^^ (0x1b : UInt8)) =
        ((a <<< 1) ^^^ (b <<< 1)) ^^^ ((0x1b : UInt8) ^^^ (0x1b : UInt8)) := by ac_rfl
    rw [hcancel, uint8_xor_self, uint8_xor_zero]

private theorem gfMul2_xor (a b : UInt8) : gfMul2 (a ^^^ b) = gfMul2 a ^^^ gfMul2 b :=
  xtime_xor a b

private theorem gfMul3_xor (a b : UInt8) : gfMul3 (a ^^^ b) = gfMul3 a ^^^ gfMul3 b := by
  simp only [gfMul3, xtime_xor]; ac_rfl

private theorem gfMul9_xor (a b : UInt8) : gfMul9 (a ^^^ b) = gfMul9 a ^^^ gfMul9 b := by
  simp only [gfMul9, xtime_xor]; ac_rfl

private theorem gfMul11_xor (a b : UInt8) : gfMul11 (a ^^^ b) = gfMul11 a ^^^ gfMul11 b := by
  simp only [gfMul11, xtime_xor]; ac_rfl

private theorem gfMul13_xor (a b : UInt8) : gfMul13 (a ^^^ b) = gfMul13 a ^^^ gfMul13 b := by
  simp only [gfMul13, xtime_xor]; ac_rfl

private theorem gfMul14_xor (a b : UInt8) : gfMul14 (a ^^^ b) = gfMul14 a ^^^ gfMul14 b := by
  simp only [gfMul14, xtime_xor]; ac_rfl

private theorem invMix_c0 (a : UInt8) :
    gfMul14 (gfMul2 a) ^^^ gfMul11 a ^^^ gfMul13 a ^^^ gfMul9 (gfMul3 a) = a :=
  forall_uint8 (fun y => gfMul14 (gfMul2 y) ^^^ gfMul11 y ^^^ gfMul13 y ^^^ gfMul9 (gfMul3 y) = y) (by decide) a

private theorem invMix_c1 (a : UInt8) :
    gfMul14 (gfMul3 a) ^^^ gfMul11 (gfMul2 a) ^^^ gfMul13 a ^^^ gfMul9 a = 0 :=
  forall_uint8 (fun y => gfMul14 (gfMul3 y) ^^^ gfMul11 (gfMul2 y) ^^^ gfMul13 y ^^^ gfMul9 y = 0) (by decide) a

private theorem invMix_c2 (a : UInt8) :
    gfMul14 a ^^^ gfMul11 (gfMul3 a) ^^^ gfMul13 (gfMul2 a) ^^^ gfMul9 a = 0 :=
  forall_uint8 (fun y => gfMul14 y ^^^ gfMul11 (gfMul3 y) ^^^ gfMul13 (gfMul2 y) ^^^ gfMul9 y = 0) (by decide) a

private theorem invMix_c3 (a : UInt8) :
    gfMul14 a ^^^ gfMul11 a ^^^ gfMul13 (gfMul3 a) ^^^ gfMul9 (gfMul2 a) = 0 :=
  forall_uint8 (fun y => gfMul14 y ^^^ gfMul11 y ^^^ gfMul13 (gfMul3 y) ^^^ gfMul9 (gfMul2 y) = 0) (by decide) a

private theorem mix_c0 (a : UInt8) :
    gfMul2 (gfMul14 a) ^^^ gfMul3 (gfMul9 a) ^^^ gfMul13 a ^^^ gfMul11 a = a :=
  forall_uint8 (fun y => gfMul2 (gfMul14 y) ^^^ gfMul3 (gfMul9 y) ^^^ gfMul13 y ^^^ gfMul11 y = y) (by decide) a

private theorem mix_c1 (a : UInt8) :
    gfMul2 (gfMul11 a) ^^^ gfMul3 (gfMul14 a) ^^^ gfMul9 a ^^^ gfMul13 a = 0 :=
  forall_uint8 (fun y => gfMul2 (gfMul11 y) ^^^ gfMul3 (gfMul14 y) ^^^ gfMul9 y ^^^ gfMul13 y = 0) (by decide) a

private theorem mix_c2 (a : UInt8) :
    gfMul2 (gfMul13 a) ^^^ gfMul3 (gfMul11 a) ^^^ gfMul14 a ^^^ gfMul9 a = 0 :=
  forall_uint8 (fun y => gfMul2 (gfMul13 y) ^^^ gfMul3 (gfMul11 y) ^^^ gfMul14 y ^^^ gfMul9 y = 0) (by decide) a

private theorem mix_c3 (a : UInt8) :
    gfMul2 (gfMul9 a) ^^^ gfMul3 (gfMul13 a) ^^^ gfMul11 a ^^^ gfMul14 a = 0 :=
  forall_uint8 (fun y => gfMul2 (gfMul9 y) ^^^ gfMul3 (gfMul13 y) ^^^ gfMul11 y ^^^ gfMul14 y = 0) (by decide) a

private theorem xor4_rearrange (x0 y0 z0 w0 x1 y1 z1 w1 x2 y2 z2 w2 x3 y3 z3 w3 : UInt8) :
    (x0 ^^^ y0 ^^^ z0 ^^^ w0) ^^^ (x1 ^^^ y1 ^^^ z1 ^^^ w1) ^^^
    (x2 ^^^ y2 ^^^ z2 ^^^ w2) ^^^ (x3 ^^^ y3 ^^^ z3 ^^^ w3) =
    (x0 ^^^ x1 ^^^ x2 ^^^ x3) ^^^ (y0 ^^^ y1 ^^^ y2 ^^^ y3) ^^^
    (z0 ^^^ z1 ^^^ z2 ^^^ z3) ^^^ (w0 ^^^ w1 ^^^ w2 ^^^ w3) := by ac_rfl

private theorem invMixCol_row0 (a0 a1 a2 a3 : UInt8) :
    let (m0, m1, m2, m3) := mixCol a0 a1 a2 a3
    gfMul14 m0 ^^^ gfMul11 m1 ^^^ gfMul13 m2 ^^^ gfMul9 m3 = a0 := by
  simp only [mixCol, gfMul14_xor, gfMul11_xor, gfMul13_xor, gfMul9_xor]
  rw [xor4_rearrange, invMix_c0, invMix_c1, invMix_c2, invMix_c3]
  simp only [uint8_xor_zero]

private theorem invMixCol_row1 (a0 a1 a2 a3 : UInt8) :
    let (m0, m1, m2, m3) := mixCol a0 a1 a2 a3
    gfMul9 m0 ^^^ gfMul14 m1 ^^^ gfMul11 m2 ^^^ gfMul13 m3 = a1 := by
  simp only [mixCol, gfMul14_xor, gfMul11_xor, gfMul13_xor, gfMul9_xor]
  rw [xor4_rearrange]
  have h0 : gfMul9 (gfMul2 a0) ^^^ gfMul14 a0 ^^^ gfMul11 a0 ^^^ gfMul13 (gfMul3 a0) = 0 := by
    rw [← invMix_c3 a0]; ac_rfl
  have h1 : gfMul9 (gfMul3 a1) ^^^ gfMul14 (gfMul2 a1) ^^^ gfMul11 a1 ^^^ gfMul13 a1 = a1 := by
    have heq : gfMul9 (gfMul3 a1) ^^^ gfMul14 (gfMul2 a1) ^^^ gfMul11 a1 ^^^ gfMul13 a1 =
        gfMul14 (gfMul2 a1) ^^^ gfMul11 a1 ^^^ gfMul13 a1 ^^^ gfMul9 (gfMul3 a1) := by ac_rfl
    rw [heq, invMix_c0]
  have h2 : gfMul9 a2 ^^^ gfMul14 (gfMul3 a2) ^^^ gfMul11 (gfMul2 a2) ^^^ gfMul13 a2 = 0 := by
    rw [← invMix_c1 a2]; ac_rfl
  have h3 : gfMul9 a3 ^^^ gfMul14 a3 ^^^ gfMul11 (gfMul3 a3) ^^^ gfMul13 (gfMul2 a3) = 0 := by
    rw [← invMix_c2 a3]; ac_rfl
  rw [h0, h1, h2, h3]
  simp only [uint8_xor_zero, uint8_zero_xor]

private theorem invMixCol_row2 (a0 a1 a2 a3 : UInt8) :
    let (m0, m1, m2, m3) := mixCol a0 a1 a2 a3
    gfMul13 m0 ^^^ gfMul9 m1 ^^^ gfMul14 m2 ^^^ gfMul11 m3 = a2 := by
  simp only [mixCol, gfMul14_xor, gfMul11_xor, gfMul13_xor, gfMul9_xor]
  rw [xor4_rearrange]
  have h0 : gfMul13 (gfMul2 a0) ^^^ gfMul9 a0 ^^^ gfMul14 a0 ^^^ gfMul11 (gfMul3 a0) = 0 := by
    rw [← invMix_c2 a0]; ac_rfl
  have h1 : gfMul13 (gfMul3 a1) ^^^ gfMul9 (gfMul2 a1) ^^^ gfMul14 a1 ^^^ gfMul11 a1 = 0 := by
    rw [← invMix_c3 a1]; ac_rfl
  have h2 : gfMul13 a2 ^^^ gfMul9 (gfMul3 a2) ^^^ gfMul14 (gfMul2 a2) ^^^ gfMul11 a2 = a2 := by
    have heq : gfMul13 a2 ^^^ gfMul9 (gfMul3 a2) ^^^ gfMul14 (gfMul2 a2) ^^^ gfMul11 a2 =
        gfMul14 (gfMul2 a2) ^^^ gfMul11 a2 ^^^ gfMul13 a2 ^^^ gfMul9 (gfMul3 a2) := by ac_rfl
    rw [heq, invMix_c0]
  have h3 : gfMul13 a3 ^^^ gfMul9 a3 ^^^ gfMul14 (gfMul3 a3) ^^^ gfMul11 (gfMul2 a3) = 0 := by
    rw [← invMix_c1 a3]; ac_rfl
  rw [h0, h1, h2, h3]
  simp only [uint8_xor_zero, uint8_zero_xor]

private theorem invMixCol_row3 (a0 a1 a2 a3 : UInt8) :
    let (m0, m1, m2, m3) := mixCol a0 a1 a2 a3
    gfMul11 m0 ^^^ gfMul13 m1 ^^^ gfMul9 m2 ^^^ gfMul14 m3 = a3 := by
  simp only [mixCol, gfMul14_xor, gfMul11_xor, gfMul13_xor, gfMul9_xor]
  rw [xor4_rearrange]
  have h0 : gfMul11 (gfMul2 a0) ^^^ gfMul13 a0 ^^^ gfMul9 a0 ^^^ gfMul14 (gfMul3 a0) = 0 := by
    rw [← invMix_c1 a0]; ac_rfl
  have h1 : gfMul11 (gfMul3 a1) ^^^ gfMul13 (gfMul2 a1) ^^^ gfMul9 a1 ^^^ gfMul14 a1 = 0 := by
    rw [← invMix_c2 a1]; ac_rfl
  have h2 : gfMul11 a2 ^^^ gfMul13 (gfMul3 a2) ^^^ gfMul9 (gfMul2 a2) ^^^ gfMul14 a2 = 0 := by
    rw [← invMix_c3 a2]; ac_rfl
  have h3 : gfMul11 a3 ^^^ gfMul13 a3 ^^^ gfMul9 (gfMul3 a3) ^^^ gfMul14 (gfMul2 a3) = a3 := by
    have heq : gfMul11 a3 ^^^ gfMul13 a3 ^^^ gfMul9 (gfMul3 a3) ^^^ gfMul14 (gfMul2 a3) =
        gfMul14 (gfMul2 a3) ^^^ gfMul11 a3 ^^^ gfMul13 a3 ^^^ gfMul9 (gfMul3 a3) := by ac_rfl
    rw [heq, invMix_c0]
  rw [h0, h1, h2, h3]
  simp only [uint8_xor_zero, uint8_zero_xor]

private theorem mixCol_row0 (a0 a1 a2 a3 : UInt8) :
    let (m0, m1, m2, m3) := invMixCol a0 a1 a2 a3
    gfMul2 m0 ^^^ gfMul3 m1 ^^^ m2 ^^^ m3 = a0 := by
  simp only [invMixCol, gfMul2_xor, gfMul3_xor]
  rw [xor4_rearrange, mix_c0, mix_c1, mix_c2, mix_c3]
  simp only [uint8_xor_zero]

private theorem mixCol_row1 (a0 a1 a2 a3 : UInt8) :
    let (m0, m1, m2, m3) := invMixCol a0 a1 a2 a3
    m0 ^^^ gfMul2 m1 ^^^ gfMul3 m2 ^^^ m3 = a1 := by
  simp only [invMixCol, gfMul2_xor, gfMul3_xor]
  rw [xor4_rearrange]
  have h0 : gfMul14 a0 ^^^ gfMul2 (gfMul9 a0) ^^^ gfMul3 (gfMul13 a0) ^^^ gfMul11 a0 = 0 := by
    rw [← mix_c3 a0]; ac_rfl
  have h1 : gfMul11 a1 ^^^ gfMul2 (gfMul14 a1) ^^^ gfMul3 (gfMul9 a1) ^^^ gfMul13 a1 = a1 := by
    have heq : gfMul11 a1 ^^^ gfMul2 (gfMul14 a1) ^^^ gfMul3 (gfMul9 a1) ^^^ gfMul13 a1 =
        gfMul2 (gfMul14 a1) ^^^ gfMul3 (gfMul9 a1) ^^^ gfMul13 a1 ^^^ gfMul11 a1 := by ac_rfl
    rw [heq, mix_c0]
  have h2 : gfMul13 a2 ^^^ gfMul2 (gfMul11 a2) ^^^ gfMul3 (gfMul14 a2) ^^^ gfMul9 a2 = 0 := by
    rw [← mix_c1 a2]; ac_rfl
  have h3 : gfMul9 a3 ^^^ gfMul2 (gfMul13 a3) ^^^ gfMul3 (gfMul11 a3) ^^^ gfMul14 a3 = 0 := by
    rw [← mix_c2 a3]; ac_rfl
  rw [h0, h1, h2, h3]
  simp only [uint8_xor_zero, uint8_zero_xor]

private theorem mixCol_row2 (a0 a1 a2 a3 : UInt8) :
    let (m0, m1, m2, m3) := invMixCol a0 a1 a2 a3
    m0 ^^^ m1 ^^^ gfMul2 m2 ^^^ gfMul3 m3 = a2 := by
  simp only [invMixCol, gfMul2_xor, gfMul3_xor]
  rw [xor4_rearrange]
  have h0 : gfMul14 a0 ^^^ gfMul9 a0 ^^^ gfMul2 (gfMul13 a0) ^^^ gfMul3 (gfMul11 a0) = 0 := by
    rw [← mix_c2 a0]; ac_rfl
  have h1 : gfMul11 a1 ^^^ gfMul14 a1 ^^^ gfMul2 (gfMul9 a1) ^^^ gfMul3 (gfMul13 a1) = 0 := by
    rw [← mix_c3 a1]; ac_rfl
  have h2 : gfMul13 a2 ^^^ gfMul11 a2 ^^^ gfMul2 (gfMul14 a2) ^^^ gfMul3 (gfMul9 a2) = a2 := by
    have heq : gfMul13 a2 ^^^ gfMul11 a2 ^^^ gfMul2 (gfMul14 a2) ^^^ gfMul3 (gfMul9 a2) =
        gfMul2 (gfMul14 a2) ^^^ gfMul3 (gfMul9 a2) ^^^ gfMul13 a2 ^^^ gfMul11 a2 := by ac_rfl
    rw [heq, mix_c0]
  have h3 : gfMul9 a3 ^^^ gfMul13 a3 ^^^ gfMul2 (gfMul11 a3) ^^^ gfMul3 (gfMul14 a3) = 0 := by
    rw [← mix_c1 a3]; ac_rfl
  rw [h0, h1, h2, h3]
  simp only [uint8_xor_zero, uint8_zero_xor]

private theorem mixCol_row3 (a0 a1 a2 a3 : UInt8) :
    let (m0, m1, m2, m3) := invMixCol a0 a1 a2 a3
    gfMul3 m0 ^^^ m1 ^^^ m2 ^^^ gfMul2 m3 = a3 := by
  simp only [invMixCol, gfMul2_xor, gfMul3_xor]
  rw [xor4_rearrange]
  have h0 : gfMul3 (gfMul14 a0) ^^^ gfMul9 a0 ^^^ gfMul13 a0 ^^^ gfMul2 (gfMul11 a0) = 0 := by
    rw [← mix_c1 a0]; ac_rfl
  have h1 : gfMul3 (gfMul11 a1) ^^^ gfMul14 a1 ^^^ gfMul9 a1 ^^^ gfMul2 (gfMul13 a1) = 0 := by
    rw [← mix_c2 a1]; ac_rfl
  have h2 : gfMul3 (gfMul13 a2) ^^^ gfMul11 a2 ^^^ gfMul14 a2 ^^^ gfMul2 (gfMul9 a2) = 0 := by
    rw [← mix_c3 a2]; ac_rfl
  have h3 : gfMul3 (gfMul9 a3) ^^^ gfMul13 a3 ^^^ gfMul11 a3 ^^^ gfMul2 (gfMul14 a3) = a3 := by
    have heq : gfMul3 (gfMul9 a3) ^^^ gfMul13 a3 ^^^ gfMul11 a3 ^^^ gfMul2 (gfMul14 a3) =
        gfMul2 (gfMul14 a3) ^^^ gfMul3 (gfMul9 a3) ^^^ gfMul13 a3 ^^^ gfMul11 a3 := by ac_rfl
    rw [heq, mix_c0]
  rw [h0, h1, h2, h3]
  simp only [uint8_xor_zero, uint8_zero_xor]

theorem invMixCol_mixCol (a0 a1 a2 a3 : UInt8) :
    let (m0, m1, m2, m3) := mixCol a0 a1 a2 a3
    invMixCol m0 m1 m2 m3 = (a0, a1, a2, a3) := by
  simp only [invMixCol, Prod.mk.injEq]
  exact ⟨invMixCol_row0 a0 a1 a2 a3, invMixCol_row1 a0 a1 a2 a3,
         invMixCol_row2 a0 a1 a2 a3, invMixCol_row3 a0 a1 a2 a3⟩

theorem mixCol_invMixCol (a0 a1 a2 a3 : UInt8) :
    let (m0, m1, m2, m3) := invMixCol a0 a1 a2 a3
    mixCol m0 m1 m2 m3 = (a0, a1, a2, a3) := by
  simp only [mixCol, Prod.mk.injEq]
  exact ⟨mixCol_row0 a0 a1 a2 a3, mixCol_row1 a0 a1 a2 a3,
         mixCol_row2 a0 a1 a2 a3, mixCol_row3 a0 a1 a2 a3⟩

theorem invMixColumns_mixColumns (s : Block) : invMixColumns (mixColumns s) = s := by
  cases s with
  | mk b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 =>
    simp only [invMixColumns, mixColumns]
    have h0 := invMixCol_mixCol b0 b1 b2 b3
    have h1 := invMixCol_mixCol b4 b5 b6 b7
    have h2 := invMixCol_mixCol b8 b9 b10 b11
    have h3 := invMixCol_mixCol b12 b13 b14 b15
    simp only [h0, h1, h2, h3]

theorem mixColumns_invMixColumns (s : Block) : mixColumns (invMixColumns s) = s := by
  cases s with
  | mk b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 =>
    simp only [mixColumns, invMixColumns]
    have h0 := mixCol_invMixCol b0 b1 b2 b3
    have h1 := mixCol_invMixCol b4 b5 b6 b7
    have h2 := mixCol_invMixCol b8 b9 b10 b11
    have h3 := mixCol_invMixCol b12 b13 b14 b15
    simp only [h0, h1, h2, h3]

theorem decRound_encRound (rk s : Block) : decRound rk (encRound rk s) = s := by
  simp only [decRound, encRound, addRoundKey_involutive, invMixColumns_mixColumns,
    invShiftRows_shiftRows, invSubBytes_subBytes]

theorem encRound_decRound (rk s : Block) : encRound rk (decRound rk s) = s := by
  simp only [encRound, decRound, subBytes_invSubBytes, shiftRows_invShiftRows,
    mixColumns_invMixColumns, addRoundKey_involutive]

theorem aes256DecryptBlock_encryptBlock (rks : RoundKeys) (pt : Block) :
    aes256DecryptBlock rks (aes256EncryptBlock rks pt) = pt := by
  simp only [aes256DecryptBlock, aes256EncryptBlock, addRoundKey_involutive,
    invShiftRows_shiftRows, invSubBytes_subBytes, decRound_encRound]

theorem aes256EncryptBlock_decryptBlock (rks : RoundKeys) (ct : Block) :
    aes256EncryptBlock rks (aes256DecryptBlock rks ct) = ct := by
  simp only [aes256EncryptBlock, aes256DecryptBlock, addRoundKey_involutive,
    encRound_decRound, subBytes_invSubBytes, shiftRows_invShiftRows]

theorem block_toBytes_length (b : Block) : b.toBytes.length = aesBlockSize := by
  cases b; rfl

theorem block_ofBytes_toBytes (b : Block) : Block.ofBytes b.toBytes = b := by
  cases b; rfl

theorem block_toBytes_ofBytes (bs : List UInt8) (h : bs.length = aesBlockSize) :
    (Block.ofBytes bs).toBytes = bs := by
  match bs, h with
  | [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15], _ => rfl

theorem aes256_block_roundtrip (key blk : List UInt8) (h : blk.length = aesBlockSize) :
    (AES256Decrypt.init key).decrypt ((AES256Encrypt.init key).encrypt blk) = blk := by
  simp only [AES256Decrypt.init, AES256Encrypt.init, AES256Decrypt.decrypt, AES256Encrypt.encrypt,
    block_ofBytes_toBytes, aes256DecryptBlock_encryptBlock]
  exact block_toBytes_ofBytes blk h

theorem aes256_block_roundtrip_inv (key blk : List UInt8) (h : blk.length = aesBlockSize) :
    (AES256Encrypt.init key).encrypt ((AES256Decrypt.init key).decrypt blk) = blk := by
  simp only [AES256Decrypt.init, AES256Encrypt.init, AES256Decrypt.decrypt, AES256Encrypt.encrypt,
    block_ofBytes_toBytes, aes256EncryptBlock_decryptBlock]
  exact block_toBytes_ofBytes blk h

private theorem list_getD_of_take_eq {α : Type} (a b : List α) (n i : Nat) (d : α)
    (hi : i < n) (ht : a.take n = b.take n) : a.getD i d = b.getD i d := by
  have h1 : ∀ l : List α, l.getD i d = (l.take n).getD i d := by
    intro l
    simp only [List.getD_eq_getElem?_getD, List.getElem?_take, hi, ↓reduceIte]
  rw [h1 a, h1 b, ht]

private theorem list_forIn_yield_eq_foldl {α β : Type} (l : List α) (init : β) (f : α → β → β) :
    forIn (m := Id) l init (fun x s => pure (ForInStep.yield (f x s))) =
    l.foldl (fun s x => f x s) init := by
  induction l generalizing init with
  | nil => rfl
  | cons x xs ih =>
    rw [List.forIn_cons]
    exact ih (f x init)

theorem expandKey256_take_keySize (k1 k2 : List UInt8)
    (ht : k1.take aes256KeySize = k2.take aes256KeySize) :
    expandKey256 k1 = expandKey256 k2 := by
  have hg : ∀ i, i < 32 → k1.getD i 0 = k2.getD i 0 := fun i hi =>
    list_getD_of_take_eq k1 k2 aes256KeySize i 0 hi ht
  have hfold : ∀ (l : List Nat) (acc : Array Word), (∀ j ∈ l, j < 8) →
      l.foldl (fun w j => w.push (Word.mk (k1.getD (4 * j) 0) (k1.getD (4 * j + 1) 0)
        (k1.getD (4 * j + 2) 0) (k1.getD (4 * j + 3) 0))) acc =
      l.foldl (fun w j => w.push (Word.mk (k2.getD (4 * j) 0) (k2.getD (4 * j + 1) 0)
        (k2.getD (4 * j + 2) 0) (k2.getD (4 * j + 3) 0))) acc := by
    intro l
    induction l with
    | nil => intro _ _; rfl
    | cons j js ih =>
      intro acc hlt
      have hj : j < 8 := hlt j (List.mem_cons_self)
      simp only [List.foldl_cons, hg (4 * j) (by omega), hg (4 * j + 1) (by omega),
        hg (4 * j + 2) (by omega), hg (4 * j + 3) (by omega)]
      exact ih _ (fun x hx => hlt x (List.mem_cons_of_mem j hx))
  have hloop :
      forIn (m := Id) ([:8] : Std.Legacy.Range) (Array.mkEmpty 60)
        (fun j (w : Array Word) => pure (ForInStep.yield (w.push (Word.mk (k1.getD (4 * j) 0) (k1.getD (4 * j + 1) 0)
          (k1.getD (4 * j + 2) 0) (k1.getD (4 * j + 3) 0))))) =
      forIn (m := Id) ([:8] : Std.Legacy.Range) (Array.mkEmpty 60)
        (fun j (w : Array Word) => pure (ForInStep.yield (w.push (Word.mk (k2.getD (4 * j) 0) (k2.getD (4 * j + 1) 0)
          (k2.getD (4 * j + 2) 0) (k2.getD (4 * j + 3) 0))))) := by
    rw [Std.Legacy.Range.forIn_eq_forIn_range', list_forIn_yield_eq_foldl,
        Std.Legacy.Range.forIn_eq_forIn_range', list_forIn_yield_eq_foldl]
    have hmem : ∀ j ∈ List.range' ([:8] : Std.Legacy.Range).start ([:8] : Std.Legacy.Range).size
        ([:8] : Std.Legacy.Range).step, j < 8 := by
      intro j hj
      rw [List.mem_range'] at hj
      rcases hj with ⟨k, hk, rfl⟩
      change k < 8 at hk
      change 0 + 1 * k < 8
      omega
    exact hfold _ (Array.mkEmpty 60) hmem
  unfold expandKey256
  dsimp only [Id.run]
  rw [hloop]

theorem aes256_encrypt_take_keySize (k1 k2 pt : List UInt8)
    (ht : k1.take aes256KeySize = k2.take aes256KeySize) :
    (AES256Encrypt.init k1).encrypt pt = (AES256Encrypt.init k2).encrypt pt := by
  simp only [AES256Encrypt.init, AES256Encrypt.encrypt, expandKey256_take_keySize k1 k2 ht]

theorem cbcDecryptBlocks_encryptBlocks (rks : RoundKeys) (prev : Block) (blks : List Block) :
    cbcDecryptBlocks rks prev (cbcEncryptBlocks rks prev blks) = blks := by
  induction blks generalizing prev with
  | nil => rfl
  | cons pt rest ih =>
    simp only [cbcEncryptBlocks, cbcDecryptBlocks, aes256DecryptBlock_encryptBlock,
      addRoundKey_involutive, ih]

theorem cbcEncryptBlocks_length (rks : RoundKeys) (prev : Block) (blks : List Block) :
    (cbcEncryptBlocks rks prev blks).length = blks.length := by
  induction blks generalizing prev with
  | nil => rfl
  | cons pt rest ih => simp [cbcEncryptBlocks, ih]

theorem fromBlocks_length (blks : List Block) : (fromBlocks blks).length = 16 * blks.length := by
  induction blks with
  | nil => rfl
  | cons b rest ih =>
    have hb : b.toBytes.length = 16 := block_toBytes_length b
    simp only [fromBlocks, List.length_append, hb, ih, List.length_cons]
    omega

theorem toBlocks_fromBlocks (blks : List Block) :
    toBlocks blks.length (fromBlocks blks) = blks := by
  induction blks with
  | nil => rfl
  | cons b rest ih =>
    have hb : b.toBytes.length = 16 := block_toBytes_length b
    simp only [List.length_cons, fromBlocks, toBlocks]
    rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega),
        List.drop_append_of_le_length (by omega), List.drop_of_length_le (by omega),
        List.nil_append, block_ofBytes_toBytes, ih]

theorem fromBlocks_toBlocks (bs : List UInt8) (h : bs.length % 16 = 0) :
    fromBlocks (toBlocks (bs.length / 16) bs) = bs := by
  have hk : ∃ k, bs.length = 16 * k := ⟨bs.length / 16, by omega⟩
  rcases hk with ⟨k, hlen⟩
  induction k generalizing bs with
  | zero =>
    have h0 : bs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst h0; rfl
  | succ k ih =>
    have hdiv : bs.length / 16 = (bs.drop 16).length / 16 + 1 := by
      simp only [List.length_drop]; omega
    have ht : (bs.take 16).length = aesBlockSize := by
      rw [List.length_take]; simp [aesBlockSize]; omega
    rw [hdiv, toBlocks, fromBlocks, block_toBytes_ofBytes (bs.take 16) ht]
    rw [ih (bs.drop 16) (by simp [List.length_drop]; omega) (by simp [List.length_drop]; omega)]
    exact List.take_append_drop 16 bs

theorem padPkcs7_length (pt : List UInt8) :
    (padPkcs7 pt).length = pt.length + (16 - pt.length % 16) := by
  simp [padPkcs7, List.length_append, List.length_replicate]

theorem padPkcs7_length_mod (pt : List UInt8) : (padPkcs7 pt).length % 16 = 0 := by
  rw [padPkcs7_length]; omega

theorem padPkcs7_nonempty (pt : List UInt8) : (padPkcs7 pt).length ≥ 16 := by
  rw [padPkcs7_length]; omega

theorem unpadPkcs7_padPkcs7 (pt : List UInt8) : unpadPkcs7 (padPkcs7 pt) = some pt := by
  unfold padPkcs7 unpadPkcs7
  generalize hp_def : 16 - pt.length % 16 = p
  have hp1 : 1 ≤ p := by omega
  have hp16 : p ≤ 16 := by omega
  have hlast : (pt ++ List.replicate p (UInt8.ofNat p)).getLast? = some (UInt8.ofNat p) := by
    cases hp : p with
    | zero => omega
    | succ k =>
      rw [List.replicate_succ', ← List.append_assoc, List.getLast?_concat]
  have htoNat : (UInt8.ofNat p).toNat = p := by
    rw [UInt8.toNat_ofNat']
    exact Nat.mod_eq_of_lt (by omega)
  have hlen : (pt ++ List.replicate p (UInt8.ofNat p)).length = pt.length + p := by
    simp [List.length_append, List.length_replicate]
  have hcond : (p == 0 || p > 16 || p > pt.length + p) = false := by
    have h1 : (p == 0) = false := beq_false_of_ne (by omega)
    have h2 : decide (p > 16) = false := decide_eq_false (by omega)
    have h3 : decide (p > pt.length + p) = false := decide_eq_false (by omega)
    simp [h1, h2, h3]
  have hsub : pt.length + p - p = pt.length := Nat.add_sub_cancel pt.length p
  have hdrop : (pt ++ List.replicate p (UInt8.ofNat p)).drop pt.length =
      List.replicate p (UInt8.ofNat p) := by
    simp
  have htake : (pt ++ List.replicate p (UInt8.ofNat p)).take pt.length = pt := by
    simp
  have hall : (List.replicate p (UInt8.ofNat p)).all (· == UInt8.ofNat p) = true := by
    simp [List.all_replicate]
  rw [hlast]
  simp only [htoNat, hlen, hcond, Bool.false_eq_true, ↓reduceIte, hsub, hdrop, hall, htake]

theorem unpadPkcs7_nil : unpadPkcs7 [] = none := rfl

theorem unpadPkcs7_zero_last (xs : List UInt8) : unpadPkcs7 (xs ++ [0]) = none := by
  unfold unpadPkcs7
  simp

theorem unpadPkcs7_gt16_last (xs : List UInt8) (b : UInt8) (hb : b.toNat > 16) :
    unpadPkcs7 (xs ++ [b]) = none := by
  unfold unpadPkcs7
  have hgt : decide (b.toNat > 16) = true := decide_eq_true hb
  simp [hgt]

theorem unpadPkcs7_mismatch (pre mid : List UInt8) (bad p : UInt8)
    (hbad : bad ≠ p) (hlen : mid.length + 2 = p.toNat) :
    unpadPkcs7 (pre ++ bad :: mid ++ [p]) = none := by
  unfold unpadPkcs7
  rw [List.getLast?_concat]
  simp only
  split
  · rfl
  · have hlen_tot : (pre ++ bad :: mid ++ [p]).length = pre.length + p.toNat := by
      simp only [List.length_append, List.length_cons, List.length_nil]
      omega
    have hsub : (pre ++ bad :: mid ++ [p]).length - p.toNat = pre.length := by omega
    have hdrop : (pre ++ bad :: mid ++ [p]).drop pre.length = bad :: (mid ++ [p]) := by
      rw [List.append_assoc, List.drop_append_of_le_length (Nat.le_refl _),
          List.drop_of_length_le (Nat.le_refl _), List.nil_append, List.cons_append]
    have hneq : (bad == p) = false := beq_false_of_ne hbad
    simp only [hsub, hdrop, List.all_cons, hneq, Bool.false_and, Bool.false_eq_true, ↓reduceIte]

theorem cbcEncrypt_length_pad (enc : AES256Encrypt) (iv pt : List UInt8) (hne : pt.length > 0) :
    (cbcEncrypt enc iv true pt).length = pt.length + (16 - pt.length % 16) := by
  have hne' : pt.isEmpty = false := by
    cases pt with
    | nil => simp at hne
    | cons _ _ => rfl
  unfold cbcEncrypt
  simp only [hne', Bool.false_eq_true, ↓reduceIte, Bool.not_true, Bool.false_and]
  rw [fromBlocks_length, cbcEncryptBlocks_length]
  have hto : ∀ n (l : List UInt8), (toBlocks n l).length = n := by
    intro n
    induction n with
    | zero => intro l; rfl
    | succ n ih => intro l; simp [toBlocks, ih]
  rw [hto, padPkcs7_length]
  omega

theorem cbcDecrypt_bad_len (dec : AES256Decrypt) (iv ct : List UInt8)
    (h : ct = [] ∨ ct.length % 16 ≠ 0) :
    cbcDecrypt dec iv true ct = none := by
  unfold cbcDecrypt
  rcases h with rfl | hmod
  · simp
  · have hne : (ct.length % 16 != 0) = true := bne_iff_ne.mpr hmod
    simp [hne]

theorem cbc_pad_roundtrip (key iv pt : List UInt8) (hne : pt.length > 0) :
    (AES256CBCDecrypt.init key iv true).decrypt ((AES256CBCEncrypt.init key iv true).encrypt pt) = some pt := by
  have hne' : pt.isEmpty = false := by
    cases pt with
    | nil => simp at hne
    | cons _ _ => rfl
  simp only [AES256CBCDecrypt.init, AES256CBCEncrypt.init, AES256CBCDecrypt.decrypt,
    AES256CBCEncrypt.encrypt, AES256Encrypt.init, AES256Decrypt.init, cbcEncrypt, cbcDecrypt,
    hne', Bool.false_eq_true, ↓reduceIte, Bool.not_true, Bool.false_and]
  let inp := padPkcs7 pt
  let blks := toBlocks (inp.length / 16) inp
  let cblks := cbcEncryptBlocks (expandKey256 key) (Block.ofBytes iv) blks
  have hto_len : blks.length = inp.length / 16 := by
    have hto : ∀ n (l : List UInt8), (toBlocks n l).length = n := by
      intro n
      induction n with
      | zero => intro l; rfl
      | succ n ih => intro l; simp [toBlocks, ih]
    exact hto _ _
  have hcblks_len : cblks.length = inp.length / 16 := by
    rw [cbcEncryptBlocks_length, hto_len]
  have hinp_ge : inp.length ≥ 16 := padPkcs7_nonempty pt
  have hinp_mod : inp.length % 16 = 0 := padPkcs7_length_mod pt
  have hct_len : (fromBlocks cblks).length = 16 * cblks.length := fromBlocks_length cblks
  have hct_ne : (fromBlocks cblks).isEmpty = false := by
    have hpos : (fromBlocks cblks).length > 0 := by omega
    cases h : fromBlocks cblks with
    | nil => rw [h] at hpos; simp at hpos
    | cons _ _ => rfl
  have hct_mod : ((fromBlocks cblks).length % 16 != 0) = false := by
    have : (fromBlocks cblks).length % 16 = 0 := by omega
    simp [this]
  have hct_div : (fromBlocks cblks).length / 16 = cblks.length := by omega
  simp only [cblks, blks, inp] at hct_ne hct_mod hct_div ⊢
  rw [hct_ne, hct_mod]
  simp only [Bool.or_self, Bool.false_eq_true, ↓reduceIte, hct_div]
  rw [toBlocks_fromBlocks, cbcDecryptBlocks_encryptBlocks, fromBlocks_toBlocks inp hinp_mod]
  exact unpadPkcs7_padPkcs7 pt

theorem cbc_nopad_roundtrip (key iv pt : List UInt8) (hne : pt.length > 0) (hmod : pt.length % 16 = 0) :
    (AES256CBCDecrypt.init key iv false).decrypt ((AES256CBCEncrypt.init key iv false).encrypt pt) = some pt := by
  have hne' : pt.isEmpty = false := by
    cases pt with
    | nil => simp at hne
    | cons _ _ => rfl
  have hmod' : (pt.length % 16 != 0) = false := by simp [hmod]
  simp only [AES256CBCDecrypt.init, AES256CBCEncrypt.init, AES256CBCDecrypt.decrypt,
    AES256CBCEncrypt.encrypt, AES256Encrypt.init, AES256Decrypt.init, cbcEncrypt, cbcDecrypt,
    hne', hmod', Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.true_and]
  let blks := toBlocks (pt.length / 16) pt
  let cblks := cbcEncryptBlocks (expandKey256 key) (Block.ofBytes iv) blks
  have hto_len : blks.length = pt.length / 16 := by
    have hto : ∀ n (l : List UInt8), (toBlocks n l).length = n := by
      intro n
      induction n with
      | zero => intro l; rfl
      | succ n ih => intro l; simp [toBlocks, ih]
    exact hto _ _
  have hcblks_len : cblks.length = pt.length / 16 := by
    rw [cbcEncryptBlocks_length, hto_len]
  have hct_len : (fromBlocks cblks).length = 16 * cblks.length := fromBlocks_length cblks
  have hct_ne : (fromBlocks cblks).isEmpty = false := by
    have hpos : (fromBlocks cblks).length > 0 := by omega
    cases h : fromBlocks cblks with
    | nil => rw [h] at hpos; simp at hpos
    | cons _ _ => rfl
  have hct_mod : ((fromBlocks cblks).length % 16 != 0) = false := by
    have : (fromBlocks cblks).length % 16 = 0 := by omega
    simp [this]
  have hct_div : (fromBlocks cblks).length / 16 = cblks.length := by omega
  simp only [cblks, blks] at hct_ne hct_mod hct_div ⊢
  rw [hct_ne, hct_mod]
  simp only [Bool.or_self, Bool.false_eq_true, ↓reduceIte, hct_div]
  rw [toBlocks_fromBlocks, cbcDecryptBlocks_encryptBlocks, fromBlocks_toBlocks pt hmod]

end Aes
