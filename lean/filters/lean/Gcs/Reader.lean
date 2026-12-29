import Gcs.Writer

namespace GcsReader

open Bip158 GcsCore GcsBits GcsWriter

def rbits (r : BitStreamReader) : List Bool := (byteBits r.m_buffer).drop r.m_offset ++ bytesBits r.m_istream

def ROk (r : BitStreamReader) : Prop := r.m_offset ≤ 8

theorem rbits_length (r : BitStreamReader) (_h : ROk r) : (rbits r).length = remainingBits r := by
  simp [rbits, remainingBits, byteBits_length, bytesBits_length]

theorem chunk_val (b : UInt8) (off bits : Nat) (hoff : off < 8) (hb1 : 1 ≤ bits) (hb : bits ≤ 8 - off) :
    ((b <<< off.toUInt8) >>> (8 - bits).toUInt8).toUInt64.toNat = valBits (((byteBits b).drop off).take bits) := by
  unfold byteBits
  rw [bitsBE_drop _ _ _ (by omega), bitsBE_take _ _ _ hb, valBits_bitsBE, UInt8.toNat_toUInt64,
    UInt8.toNat_shiftRight, UInt8.toNat_shiftLeft]
  have e1 : off.toUInt8.toNat % 8 = off := by simp only [Nat.toUInt8, UInt8.toNat_ofNat']; omega
  have e2 : (8 - bits).toUInt8.toNat % 8 = 8 - bits := by simp only [Nat.toUInt8, UInt8.toNat_ofNat']; omega
  rw [e1, e2]
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_shiftRight, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft, Nat.testBit_mod_two_pow,
    Nat.testBit_div_two_pow]
  by_cases hj : j < bits
  · simp only [show 8 - bits + j < 8 by omega, show 8 - bits + j ≥ off by omega, hj, decide_true, Bool.true_and]
    congr 1
    omega
  · simp [hj, show ¬ (8 - bits + j < 8) by omega]

theorem readLoop_spec : ∀ (fuel : Nat) (r : BitStreamReader) (data : UInt64) (n : Nat) (pre : List Bool),
    n ≤ fuel → ROk r → n ≤ (rbits r).length → pre.length + n ≤ 64 → data.toNat = valBits pre →
    ∃ d r', readLoop fuel r data n = some (d, r') ∧ d.toNat = valBits (pre ++ (rbits r).take n) ∧ ROk r' ∧
      rbits r' = (rbits r).drop n
  | 0, r, data, n, pre, hf, hr, _, _, hd => by
    have : n = 0 := by omega
    subst this
    exact ⟨data, r, rfl, by simp [hd], hr, by simp⟩
  | fuel + 1, r, data, n, pre, hf, hr, hl, hpre, hd => by
    by_cases hn0 : n = 0
    · subst hn0
      exact ⟨data, r, by simp [readLoop], by simp [hd], hr, by simp⟩
    · obtain ⟨r1, hr1, hoff1, hbits1⟩ : ∃ r1 : BitStreamReader,
          (if r.m_offset = 8 then
            match r.m_istream with
            | b :: s => some (⟨b, 0, s⟩ : BitStreamReader)
            | [] => none
          else some r) = some r1 ∧ r1.m_offset < 8 ∧ rbits r1 = rbits r := by
        by_cases h8 : r.m_offset = 8
        · rw [ite_eq_left h8]
          match hs : r.m_istream with
          | b :: s =>
            refine ⟨⟨b, 0, s⟩, rfl, by simp, ?_⟩
            simp [rbits, h8, hs, bytesBits, byteBits_length]
          | [] =>
            exfalso
            simp [rbits, h8, hs, byteBits_length, bytesBits] at hl
            omega
        · rw [ite_eq_right h8]
          exact ⟨r, rfl, by unfold ROk at hr; omega, rfl⟩
      have hloop : readLoop (fuel + 1) r data n =
          readLoop fuel ⟨r1.m_buffer, r1.m_offset + min (8 - r1.m_offset) n, r1.m_istream⟩
            ((data <<< (min (8 - r1.m_offset) n).toUInt64) |||
              ((r1.m_buffer <<< r1.m_offset.toUInt8) >>> (8 - min (8 - r1.m_offset) n).toUInt8).toUInt64)
            (n - min (8 - r1.m_offset) n) := by
        rw [readLoop, ite_eq_left (show n > 0 by omega)]
        by_cases h8 : r.m_offset = 8
        · rw [ite_eq_left h8] at hr1
          split at hr1
          · next b s hs =>
            injection hr1 with e
            subst e
            simp only [h8, hs, ↓reduceIte]
            rfl
          · cases hr1
        · rw [ite_eq_right h8] at hr1
          injection hr1 with e
          subst e
          simp only [h8, ↓reduceIte]
          rfl
      rw [hloop]
      generalize hk : min (8 - r1.m_offset) n = k
      have hk1 : 1 ≤ k := by omega
      have hk2 : k ≤ 8 - r1.m_offset := by omega
      have hk3 : k ≤ n := by omega
      have hchunk := chunk_val r1.m_buffer r1.m_offset k hoff1 hk1 hk2
      have hX : ((byteBits r1.m_buffer).drop r1.m_offset).take k = (rbits r1).take k := by
        unfold rbits
        rw [List.take_append_of_le_length (by simp [byteBits_length]; omega)]
      rw [hX, hbits1] at hchunk
      generalize hXd : (rbits r).take k = X at hchunk
      have hXl : X.length = k := by rw [← hXd]; simp; omega
      have hdlt : data.toNat < 2 ^ pre.length := by rw [hd]; exact valBits_lt pre
      have hnew : ((data <<< k.toUInt64) |||
          ((r1.m_buffer <<< r1.m_offset.toUInt8) >>> (8 - k).toUInt8).toUInt64).toNat = valBits (pre ++ X) := by
        rw [UInt64.toNat_or, UInt64.toNat_shiftLeft, hchunk, valBits_append, hXl, ← hd]
        have e : k.toUInt64.toNat % 64 = k := by simp only [Nat.toUInt64, UInt64.toNat_ofNat']; omega
        rw [e, Nat.shiftLeft_eq]
        have hlt : data.toNat * 2 ^ k < 2 ^ 64 := by
          calc data.toNat * 2 ^ k < 2 ^ pre.length * 2 ^ k := Nat.mul_lt_mul_of_pos_right hdlt (Nat.two_pow_pos _)
            _ = 2 ^ (pre.length + k) := (Nat.pow_add _ _ _).symm
            _ ≤ 2 ^ 64 := Nat.pow_le_pow_right (by omega) (by omega)
        have hXlt : valBits X < 2 ^ k := by
          have := valBits_lt X
          rw [hXl] at this
          exact this
        rw [Nat.mod_eq_of_lt hlt, Nat.mul_comm data.toNat, ← Nat.two_pow_add_eq_or_of_lt hXlt]
      have hr2 : rbits ⟨r1.m_buffer, r1.m_offset + k, r1.m_istream⟩ = (rbits r).drop k := by
        rw [← hbits1]
        simp only [rbits]
        rw [List.drop_append_of_le_length (by simp [byteBits_length]; omega), List.drop_drop]
      obtain ⟨d, r', h1, h2, h3, h4⟩ := readLoop_spec fuel ⟨r1.m_buffer, r1.m_offset + k, r1.m_istream⟩ _ (n - k)
        (pre ++ X) (by omega) (by unfold ROk; simp only; omega) (by rw [hr2]; simp; omega)
        (by simp [hXl]; omega) hnew
      refine ⟨d, r', h1, ?_, h3, ?_⟩
      · rw [h2, hr2, List.append_assoc, ← hXd, ← List.take_add, show k + (n - k) = n by omega]
      · rw [h4, hr2, List.drop_drop]
        congr 1
        omega

end GcsReader
