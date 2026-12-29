import Gcs.Core
import Gcs.BitLemmas

namespace GcsWriter

open Bip158 GcsCore GcsBits

def wbits (w : BitStreamWriter) : List Bool := bytesBits w.m_ostream ++ (byteBits w.m_buffer).take w.m_offset

def WOk (w : BitStreamWriter) : Prop :=
  w.m_offset < 8 ∧ ∀ j, j < 8 - w.m_offset → w.m_buffer.toNat.testBit j = false

theorem bitsBE_get? (x n j : Nat) : (bitsBE x n)[j]? = if j < n then some (x.testBit (n - 1 - j)) else none := by
  by_cases h : j < n
  · rw [ite_eq_left h, List.getElem?_eq_getElem (by rw [bitsBE_length]; exact h), bitsBE_getElem]
  · rw [ite_eq_right h, List.getElem?_eq_none (by rw [bitsBE_length]; omega)]

theorem shifted_testBit (data : UInt64) (n off i : Nat) (hn1 : 0 < n) (hn : n ≤ 64) (hoff : off < 8) (hi : i < 8) :
    (((data <<< (64 - n).toUInt64) >>> (64 - 8 + off).toUInt64).toUInt8).toNat.testBit (7 - i) =
      (decide (off ≤ i) && decide (i < off + n) && data.toNat.testBit (n - 1 - (i - off))) := by
  rw [UInt64.toNat_toUInt8, UInt64.toNat_shiftRight, UInt64.toNat_shiftLeft]
  have e1 : (64 - n).toUInt64.toNat % 64 = 64 - n := by
    simp only [Nat.toUInt64, UInt64.toNat_ofNat']
    omega
  have e2 : (64 - 8 + off).toUInt64.toNat % 64 = 56 + off := by
    simp only [Nat.toUInt64, UInt64.toNat_ofNat']
    omega
  rw [e1, e2, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft]
  by_cases h1 : off ≤ i
  · by_cases h2 : i < off + n
    · simp only [show 7 - i < 8 by omega, show 56 + off + (7 - i) < 64 by omega,
        show 56 + off + (7 - i) ≥ 64 - n by omega, h1, h2, decide_true, Bool.true_and]
      congr 1
      omega
    · have h3 : ¬ (64 - n ≤ 56 + off + (7 - i)) := by omega
      simp [h1, h2, h3]
  · simp [h1, show ¬ (56 + off + (7 - i) < 64) by omega]

theorem byte_step (buf : UInt8) (off n : Nat) (data : UInt64) (hoff : off < 8) (hn1 : 0 < n) (hn : n ≤ 64)
    (hz : ∀ j, j < 8 - off → buf.toNat.testBit j = false) :
    let buf' := buf ||| ((data <<< (64 - n).toUInt64) >>> (64 - 8 + off).toUInt64).toUInt8
    byteBits buf' = (byteBits buf).take off ++ (bitsBE data.toNat n).take (min (8 - off) n) ++
      List.replicate (8 - off - min (8 - off) n) false := by
  intro buf'
  apply List.ext_getElem?
  intro i
  unfold byteBits
  rw [bitsBE_get?]
  by_cases hi : i < 8
  · rw [ite_eq_left hi, show 8 - 1 - i = 7 - i by omega]
    simp only [buf', UInt8.toNat_or, Nat.testBit_or]
    rw [shifted_testBit data n off i hn1 hn hoff hi]
    by_cases hlt : i < off
    · rw [List.getElem?_append_left (by simp [bitsBE_length]; omega),
        List.getElem?_append_left (by simp [bitsBE_length]; omega), List.getElem?_take, ite_eq_left hlt, bitsBE_get?,
        ite_eq_left hi]
      simp [show ¬ off ≤ i by omega]
    · rw [hz (7 - i) (by omega), Bool.false_or]
      by_cases hk : i < off + min (8 - off) n
      · rw [List.getElem?_append_left (by simp [bitsBE_length]; omega),
          List.getElem?_append_right (by simp [bitsBE_length]; omega)]
        simp only [List.length_take, bitsBE_length]
        rw [List.getElem?_take, ite_eq_left (by omega), bitsBE_get?, ite_eq_left (by omega)]
        simp only [show off ≤ i by omega, show i < off + n by omega, decide_true, Bool.true_and]
        congr 2
        omega
      · rw [List.getElem?_append_right (by simp [bitsBE_length]; omega), List.getElem?_replicate]
        simp only [List.length_append, List.length_take, bitsBE_length]
        rw [ite_eq_left (by omega)]
        simp [show ¬ (i < off + n) by omega]
  · rw [ite_eq_right hi, List.getElem?_eq_none (by simp [bitsBE_length]; omega)]

theorem take_byte_step (buf : UInt8) (off n : Nat) (data : UInt64) (hoff : off < 8) (hn1 : 0 < n) (hn : n ≤ 64)
    (hz : ∀ j, j < 8 - off → buf.toNat.testBit j = false) :
    let buf' := buf ||| ((data <<< (64 - n).toUInt64) >>> (64 - 8 + off).toUInt64).toUInt8
    (byteBits buf').take (off + min (8 - off) n) = (byteBits buf).take off ++ (bitsBE data.toNat n).take (min (8 - off) n) ∧
      ∀ j, j < 8 - (off + min (8 - off) n) → buf'.toNat.testBit j = false := by
  intro buf'
  have hb := byte_step buf off n data hoff hn1 hn hz
  simp only at hb
  constructor
  · show (byteBits buf').take _ = _
    rw [hb, List.take_left' (by simp [byteBits_length, bitsBE_length]; omega)]
  · intro j hj
    have := congrArg (fun l => l[7 - j]?) hb
    unfold byteBits at this
    rw [bitsBE_get?, ite_eq_left (by omega), show 8 - 1 - (7 - j) = j by omega,
      List.getElem?_append_right (by simp [bitsBE_length]; omega), List.getElem?_replicate] at this
    simp only [List.length_append, List.length_take, bitsBE_length] at this
    rw [ite_eq_left (by omega)] at this
    exact Option.some.inj this

theorem writeLoop_spec : ∀ (fuel : Nat) (w : BitStreamWriter) (data : UInt64) (n : Nat),
    n ≤ fuel → n ≤ 64 → WOk w →
    WOk (writeLoop fuel w data n) ∧ wbits (writeLoop fuel w data n) = wbits w ++ bitsBE data.toNat n
  | 0, w, data, n, hf, _, hw => by
    have : n = 0 := by omega
    subst this
    simp [writeLoop, hw, bitsBE]
  | fuel + 1, w, data, n, hf, hn, hw => by
    by_cases hn0 : n = 0
    · subst hn0
      simp [writeLoop, hw, bitsBE]
    · obtain ⟨hoff, hz⟩ := hw
      have hstep := take_byte_step w.m_buffer w.m_offset n data hoff (by omega) hn hz
      simp only at hstep
      obtain ⟨htake, hzero⟩ := hstep
      generalize hb' : w.m_buffer ||| ((data <<< (64 - n).toUInt64) >>> (64 - 8 + w.m_offset).toUInt64).toUInt8 = b'
        at htake hzero
      generalize hk : min (8 - w.m_offset) n = k at htake hzero
      have hk1 : 1 ≤ k := by omega
      have hk2 : k ≤ 8 - w.m_offset := by omega
      have hk3 : k ≤ n := by omega
      have hsplit : bitsBE data.toNat n = (bitsBE data.toNat n).take k ++ bitsBE data.toNat (n - k) := by
        have := bitsBE_add data.toNat (n - k) k
        rw [show n - k + k = n by omega] at this
        rw [this, List.take_append_of_le_length (by rw [bitsBE_length]; exact Nat.le_refl _),
          List.take_of_length_le (by rw [bitsBE_length]; exact Nat.le_refl _)]
      generalize hB : (bitsBE data.toNat n).take k = B at htake hsplit
      generalize hR : bitsBE data.toNat (n - k) = R at hsplit
      have hloop : writeLoop (fuel + 1) w data n = writeLoop fuel
          (if w.m_offset + k = 8 then (⟨b', w.m_offset + k, w.m_ostream⟩ : BitStreamWriter).Flush
          else ⟨b', w.m_offset + k, w.m_ostream⟩) data (n - k) := by
        rw [writeLoop, ite_eq_left (by omega), hb', hk]
      rw [hloop, hsplit]
      by_cases hfull : w.m_offset + k = 8
      · rw [ite_eq_left hfull]
        have hfl : (⟨b', w.m_offset + k, w.m_ostream⟩ : BitStreamWriter).Flush = ⟨0, 0, w.m_ostream ++ [b']⟩ := by
          simp [BitStreamWriter.Flush, hfull]
        rw [hfl]
        have ih := writeLoop_spec fuel ⟨0, 0, w.m_ostream ++ [b']⟩ data (n - k) (by omega) (by omega)
          ⟨by simp, fun j _ => by simp⟩
        refine ⟨ih.1, ?_⟩
        rw [ih.2, hR]
        have hbb : byteBits b' = (byteBits w.m_buffer).take w.m_offset ++ B := by
          rw [← htake, hfull, List.take_of_length_le (by rw [byteBits_length]; exact Nat.le_refl _)]
        simp only [wbits, bytesBits_append, bytesBits, List.append_nil, List.take_zero, hbb, List.append_assoc]
      · rw [ite_eq_right hfull]
        have ih := writeLoop_spec fuel ⟨b', w.m_offset + k, w.m_ostream⟩ data (n - k) (by omega) (by omega)
          ⟨by simp only; omega, hzero⟩
        refine ⟨ih.1, ?_⟩
        rw [ih.2, hR]
        simp only [wbits, htake, List.append_assoc]

theorem write_spec (w : BitStreamWriter) (data : UInt64) (n : Nat) (hn : n ≤ 64) (hw : WOk w) :
    ∃ w', w.Write data n = some w' ∧ WOk w' ∧ wbits w' = wbits w ++ bitsBE data.toNat n := by
  have := writeLoop_spec n w data n (Nat.le_refl _) hn hw
  exact ⟨_, by simp [BitStreamWriter.Write, show ¬ (n > 64) by omega], this.1, this.2⟩

theorem pack_bytes (bs : List UInt8) (t : List Bool) (fuel : Nat) (ht : t.length < 8)
    (hf : bs.length + (if t = [] then 0 else 1) ≤ fuel) :
    pack fuel (bytesBits bs ++ t) = bs ++ (if t = [] then [] else [byteOfBits (t ++ List.replicate (8 - t.length) false)]) := by
  induction bs generalizing fuel with
  | nil =>
    have e1 : bytesBits [] ++ t = t := rfl
    rw [e1]
    by_cases h : t = []
    · subst h
      rcases fuel with _ | fuel <;> simp [pack]
    · rw [ite_eq_right h] at hf ⊢
      rcases fuel with _ | fuel
      · simp at hf
      · simp only [pack, h, ite_false]
        rw [List.take_of_length_le (by omega), List.drop_eq_nil_of_le (by omega)]
        rcases fuel with _ | fuel <;> simp [pack]
  | cons b bs ih =>
    rcases fuel with _ | fuel
    · simp at hf
    · simp only [bytesBits, List.append_assoc, pack]
      have hl : (byteBits b ++ (bytesBits bs ++ t)).take 8 = byteBits b :=
        List.take_left' (byteBits_length b)
      have hd : (byteBits b ++ (bytesBits bs ++ t)).drop 8 = bytesBits bs ++ t :=
        List.drop_left' (byteBits_length b)
      have hne : byteBits b ++ (bytesBits bs ++ t) ≠ [] := by
        intro e
        have := congrArg List.length e
        simp [byteBits_length] at this
      rw [ite_eq_right hne, hl, hd, byteBits_length, Nat.sub_self, List.replicate_zero, List.append_nil, byteOfBits_byteBits,
        ih fuel (by simp at hf; omega)]
      rfl

theorem byteOfBits_take (b : UInt8) (off : Nat) (hoff : off < 8) (hz : ∀ j, j < 8 - off → b.toNat.testBit j = false) :
    byteOfBits ((byteBits b).take off ++ List.replicate (8 - ((byteBits b).take off).length) false) = b := by
  have e : (byteBits b).take off ++ List.replicate (8 - ((byteBits b).take off).length) false = byteBits b := by
    apply List.ext_getElem
    · simp [byteBits_length]; omega
    · intro i h1 h2
      by_cases hi : i < off
      · rw [List.getElem_append_left (by simp [byteBits_length]; omega), List.getElem_take]
      · rw [List.getElem_append_right (by simp [byteBits_length]; omega), List.getElem_replicate]
        unfold byteBits at h2 ⊢
        rw [bitsBE_getElem _ _ _ h2, hz _ (by rw [bitsBE_length] at h2; omega)]
  rw [e, byteOfBits_byteBits]

theorem packBits_wbits (w : BitStreamWriter) (hw : WOk w) : (w.Flush).m_ostream = pack (wbits w).length (wbits w) := by
  obtain ⟨hoff, hz⟩ := hw
  unfold wbits
  by_cases h0 : w.m_offset = 0
  · have ht : (byteBits w.m_buffer).take w.m_offset = [] := by rw [h0]; rfl
    rw [pack_bytes _ _ _ (by rw [ht]; simp) (by rw [ite_eq_left ht]; simp [bytesBits_length]; omega), ite_eq_left ht]
    simp [BitStreamWriter.Flush, h0]
  · have hne : (byteBits w.m_buffer).take w.m_offset ≠ [] := by
      intro e
      have := congrArg List.length e
      simp [byteBits_length] at this
      omega
    rw [pack_bytes _ _ _ (by simp [byteBits_length]; omega)
      (by rw [ite_eq_right hne]; simp [bytesBits_length, byteBits_length]; omega), ite_eq_right hne, byteOfBits_take _ _ hoff hz]
    simp [BitStreamWriter.Flush, h0]

theorem flush_bits (w : BitStreamWriter) (hw : WOk w) :
    bytesBits (w.Flush).m_ostream = wbits w ++ List.replicate ((8 - w.m_offset) % 8) false := by
  obtain ⟨hoff, hz⟩ := hw
  by_cases h0 : w.m_offset = 0
  · simp [BitStreamWriter.Flush, h0, wbits]
  · simp only [BitStreamWriter.Flush, h0, ite_false, bytesBits_append, bytesBits, List.append_nil, wbits,
      List.append_assoc]
    congr 1
    apply List.ext_getElem
    · simp [byteBits_length]; omega
    · intro i h1 h2
      by_cases hi : i < w.m_offset
      · rw [List.getElem_append_left (by simp [byteBits_length]; omega), List.getElem_take]
      · rw [List.getElem_append_right (by simp [byteBits_length]; omega), List.getElem_replicate]
        unfold byteBits at h1 ⊢
        rw [bitsBE_getElem _ _ _ h1, hz _ (by rw [bitsBE_length] at h1; omega)]

end GcsWriter
