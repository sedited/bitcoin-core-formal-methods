import Common.Bytes
import Common.CompactSize
import ConsensusSer.Types

namespace ConsensusSer

/-- Encode a 64-bit unsigned integer using Bitcoin Core's CompactSize format
    (`WriteCompactSize` in `src/serialize.h`). -/
def writeCompactSize (n : UInt64) : List UInt8 :=
  if n < 253 then
    [n.toUInt8]
  else if n ≤ 0xffff then
    253 :: Bytes.le16bytes n.toUInt16
  else if n ≤ 0xffffffff then
    254 :: Bytes.le32bytes n.toUInt32
  else
    255 :: Bytes.le64bytes n

private def readCompactSizeRaw (bs : List UInt8) : Option (UInt64 × List UInt8) :=
  match bs with
  | [] => none
  | chSize :: rest =>
    if chSize < 253 then
      some (chSize.toUInt64, rest)
    else if chSize == 253 then
      match rest with
      | b0 :: b1 :: rest' =>
        let n := Bytes.le64 [b0, b1]
        if n < 253 then none else some (n, rest')
      | _ => none
    else if chSize == 254 then
      match rest with
      | b0 :: b1 :: b2 :: b3 :: rest' =>
        let n := Bytes.le64 [b0, b1, b2, b3]
        if n < 0x10000 then none else some (n, rest')
      | _ => none
    else
      match rest with
      | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest' =>
        let n := Bytes.le64 [b0, b1, b2, b3, b4, b5, b6, b7]
        if n < 0x100000000 then none else some (n, rest')
      | _ => none

/-- Decode a CompactSize-encoded unsigned integer from a byte stream
    (`ReadCompactSize` in `src/serialize.h`), rejecting non-canonical encodings
    and (when `rangeCheck = true`) values strictly greater than `MAX_SIZE`. -/
def readCompactSize (bs : List UInt8) (rangeCheck : Bool) : Option (UInt64 × List UInt8) :=
  match readCompactSizeRaw bs with
  | none => none
  | some (n, rest) =>
    if rangeCheck && decide (n.toNat > MAX_SIZE) then none else some (n, rest)

private theorem le64_le16bytes (n : UInt64) (h : n.toNat ≤ 0xffff) :
    Bytes.le64 (Bytes.le16bytes n.toUInt16) = n := by
  apply UInt64.toNat_inj.mp
  rw [Bytes.toNat_le64 _ (by simp [Bytes.le16bytes])]
  simp only [Bytes.le16bytes, Bytes.leNat, UInt16.toNat_toUInt8, UInt16.toNat_shiftRight,
    UInt64.toNat_toUInt16, Nat.shiftRight_eq_div_pow,
    show (8 : UInt16).toNat % 16 = 8 from rfl]
  omega

private theorem le64_le32bytes (n : UInt64) (h : n.toNat ≤ 0xffffffff) :
    Bytes.le64 (Bytes.le32bytes n.toUInt32) = n := by
  apply UInt64.toNat_inj.mp
  rw [Bytes.toNat_le64 _ (by simp [Bytes.le32bytes]), Bytes.le32bytes_leNat, UInt64.toNat_toUInt32]
  omega

private theorem readCompactSizeRaw_writeCompactSize (n : UInt64) (rest : List UInt8) :
    readCompactSizeRaw (writeCompactSize n ++ rest) = some (n, rest) := by
  unfold writeCompactSize
  by_cases h1 : n < 253
  · have h1' : n.toNat < 253 := UInt64.lt_iff_toNat_lt.mp h1
    rw [ite_eq_left h1]
    simp only [List.singleton_append, readCompactSizeRaw]
    have hlt8 : n.toUInt8 < 253 := by
      rw [UInt8.lt_iff_toNat_lt]; simp [UInt64.toNat_toUInt8]; omega
    have hback : n.toUInt8.toUInt64 = n := by
      apply UInt64.toNat_inj.mp; simp; omega
    simp only [hlt8, ↓reduceIte, hback]
  · rw [ite_eq_right h1]
    by_cases h2 : n ≤ 0xffff
    · have h2' : n.toNat ≤ 0xffff := UInt64.le_iff_toNat_le.mp h2
      rw [ite_eq_left h2]
      simp only [Bytes.le16bytes, List.cons_append, List.nil_append, readCompactSizeRaw]
      have hf1 : ¬ ((253 : UInt8) < 253) := by decide
      have hv : Bytes.le64 [n.toUInt16.toUInt8, (n.toUInt16 >>> 8).toUInt8] = n :=
        le64_le16bytes n h2'
      simp only [hf1, ↓reduceIte, beq_self_eq_true, hv, h1]
    · rw [ite_eq_right h2]
      have h2' : ¬ (n.toNat ≤ 0xffff) := fun hx => h2 (UInt64.le_iff_toNat_le.mpr hx)
      by_cases h3 : n ≤ 0xffffffff
      · have h3' : n.toNat ≤ 0xffffffff := UInt64.le_iff_toNat_le.mp h3
        rw [ite_eq_left h3]
        simp only [Bytes.le32bytes, List.cons_append, List.nil_append, readCompactSizeRaw]
        have hf1 : ¬ ((254 : UInt8) < 253) := by decide
        have hf2 : ((254 : UInt8) == 253) = false := by decide
        have hv : Bytes.le64 [n.toUInt32.toUInt8, (n.toUInt32 >>> 8).toUInt8,
            (n.toUInt32 >>> 16).toUInt8, (n.toUInt32 >>> 24).toUInt8] = n :=
          le64_le32bytes n h3'
        have hc : ¬ (n < 0x10000) := by
          rw [UInt64.lt_iff_toNat_lt]; change ¬ (n.toNat < 0x10000); omega
        simp only [hf1, hf2, ↓reduceIte, Bool.false_eq_true, beq_self_eq_true, hv, hc]
      · rw [ite_eq_right h3]
        have h3' : ¬ (n.toNat ≤ 0xffffffff) := fun hx => h3 (UInt64.le_iff_toNat_le.mpr hx)
        simp only [Bytes.le64bytes, List.cons_append, List.nil_append, readCompactSizeRaw]
        have hf1 : ¬ ((255 : UInt8) < 253) := by decide
        have hf2 : ((255 : UInt8) == 253) = false := by decide
        have hf3 : ((255 : UInt8) == 254) = false := by decide
        have hv : Bytes.le64 [n.toUInt8, (n >>> 8).toUInt8, (n >>> 16).toUInt8, (n >>> 24).toUInt8,
            (n >>> 32).toUInt8, (n >>> 40).toUInt8, (n >>> 48).toUInt8, (n >>> 56).toUInt8] = n :=
          Bytes.le64_le64bytes n
        have hc : ¬ (n < 0x100000000) := by
          rw [UInt64.lt_iff_toNat_lt]; change ¬ (n.toNat < 0x100000000); omega
        simp only [hf1, hf2, hf3, ↓reduceIte, Bool.false_eq_true, hv, hc]

/-- Roundtrip property for CompactSize serialization and deserialization. -/
theorem compactSize_roundtrip (n : UInt64) (rest : List UInt8) (rangeCheck : Bool)
    (h : rangeCheck = true → n.toNat ≤ MAX_SIZE) :
    readCompactSize (writeCompactSize n ++ rest) rangeCheck = some (n, rest) := by
  unfold readCompactSize
  rw [readCompactSizeRaw_writeCompactSize]
  have hrc : (rangeCheck && decide (n.toNat > MAX_SIZE)) = false := by
    cases rangeCheck with
    | false => rfl
    | true =>
      have hn := h rfl
      simp only [Bool.true_and, decide_eq_false_iff_not]
      omega
  simp [hrc]

private theorem readCompactSizeRaw_canonical (bs : List UInt8) (n : UInt64) (rest : List UInt8)
    (h : readCompactSizeRaw bs = some (n, rest)) :
    bs = writeCompactSize n ++ rest := by
  cases bs with
  | nil => simp [readCompactSizeRaw] at h
  | cons chSize tl =>
    simp only [readCompactSizeRaw] at h
    by_cases h1 : chSize < 253
    · simp only [h1, ↓reduceIte] at h
      cases h
      have hlt : chSize.toUInt64 < 253 := by
        rw [UInt64.lt_iff_toNat_lt]; rw [UInt8.lt_iff_toNat_lt] at h1
        simp [UInt8.toNat_toUInt64]; exact h1
      have hback : chSize.toUInt64.toUInt8 = chSize := by
        apply UInt8.toNat_inj.mp; simp
      simp [writeCompactSize, hlt, hback]
    · simp only [h1, ↓reduceIte] at h
      by_cases h2 : (chSize == 253) = true
      · simp only [h2, ↓reduceIte] at h
        have hch : chSize = 253 := beq_iff_eq.mp h2
        match tl with
        | [] => simp at h
        | [_] => simp at h
        | b0 :: b1 :: rest' =>
          simp only at h
          split at h
          · cases h
          · next hge =>
            cases h
            have hle : Bytes.le64 [b0, b1] ≤ 0xffff := by
              rw [UInt64.le_iff_toNat_le, Bytes.toNat_le64 _ (by simp)]
              have := b0.toNat_lt; have := b1.toNat_lt
              simp [Bytes.leNat]; omega
            simp only [writeCompactSize, hge, hle, ↓reduceIte, Bytes.le16bytes_le64,
              List.cons_append, List.nil_append, hch]
      · simp only [h2, Bool.false_eq_true, ↓reduceIte] at h
        by_cases h3 : (chSize == 254) = true
        · simp only [h3, ↓reduceIte] at h
          have hch : chSize = 254 := beq_iff_eq.mp h3
          match tl with
          | [] => simp at h
          | [_] => simp at h
          | [_, _] => simp at h
          | [_, _, _] => simp at h
          | b0 :: b1 :: b2 :: b3 :: rest' =>
            simp only at h
            split at h
            · cases h
            · next hge =>
              cases h
              have hgeNat : ¬ ((Bytes.le64 [b0, b1, b2, b3]).toNat < 0x10000) :=
                fun hx => hge (UInt64.lt_iff_toNat_lt.mpr hx)
              have hnot1 : ¬ (Bytes.le64 [b0, b1, b2, b3] < 253) := by
                rw [UInt64.lt_iff_toNat_lt]; change ¬ ((Bytes.le64 [b0, b1, b2, b3]).toNat < 253); omega
              have hnot2 : ¬ (Bytes.le64 [b0, b1, b2, b3] ≤ 0xffff) := by
                rw [UInt64.le_iff_toNat_le]; change ¬ ((Bytes.le64 [b0, b1, b2, b3]).toNat ≤ 0xffff); omega
              have hle : Bytes.le64 [b0, b1, b2, b3] ≤ 0xffffffff := by
                rw [UInt64.le_iff_toNat_le, Bytes.toNat_le64 _ (by simp)]
                have := b0.toNat_lt; have := b1.toNat_lt; have := b2.toNat_lt; have := b3.toNat_lt
                simp [Bytes.leNat]; omega
              simp only [writeCompactSize, hnot1, hnot2, hle, ↓reduceIte, Bytes.le32bytes_le64,
                List.cons_append, List.nil_append, hch]
        · simp only [h3, Bool.false_eq_true, ↓reduceIte] at h
          have hch : chSize = 255 := by
            apply UInt8.toNat_inj.mp
            have hlt256 := chSize.toNat_lt
            have hn1 : ¬ (chSize.toNat < 253) := fun hx => h1 (UInt8.lt_iff_toNat_lt.mpr hx)
            have hn2 : chSize.toNat ≠ 253 := fun hx => h2 (beq_iff_eq.mpr (UInt8.toNat_inj.mp hx))
            have hn3 : chSize.toNat ≠ 254 := fun hx => h3 (beq_iff_eq.mpr (UInt8.toNat_inj.mp hx))
            change chSize.toNat = 255
            omega
          match tl with
          | [] => simp at h
          | [_] => simp at h
          | [_, _] => simp at h
          | [_, _, _] => simp at h
          | [_, _, _, _] => simp at h
          | [_, _, _, _, _] => simp at h
          | [_, _, _, _, _, _] => simp at h
          | [_, _, _, _, _, _, _] => simp at h
          | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest' =>
            simp only at h
            split at h
            · cases h
            · next hge =>
              cases h
              have hgeNat : ¬ ((Bytes.le64 [b0, b1, b2, b3, b4, b5, b6, b7]).toNat < 0x100000000) :=
                fun hx => hge (UInt64.lt_iff_toNat_lt.mpr hx)
              have hnot1 : ¬ (Bytes.le64 [b0, b1, b2, b3, b4, b5, b6, b7] < 253) := by
                rw [UInt64.lt_iff_toNat_lt]
                change ¬ ((Bytes.le64 [b0, b1, b2, b3, b4, b5, b6, b7]).toNat < 253); omega
              have hnot2 : ¬ (Bytes.le64 [b0, b1, b2, b3, b4, b5, b6, b7] ≤ 0xffff) := by
                rw [UInt64.le_iff_toNat_le]
                change ¬ ((Bytes.le64 [b0, b1, b2, b3, b4, b5, b6, b7]).toNat ≤ 0xffff); omega
              have hnot3 : ¬ (Bytes.le64 [b0, b1, b2, b3, b4, b5, b6, b7] ≤ 0xffffffff) := by
                rw [UInt64.le_iff_toNat_le]
                change ¬ ((Bytes.le64 [b0, b1, b2, b3, b4, b5, b6, b7]).toNat ≤ 0xffffffff); omega
              simp only [writeCompactSize, hnot1, hnot2, hnot3, ↓reduceIte, Bytes.le64bytes_le64,
                List.cons_append, List.nil_append, hch]

/-- Canonical encoding uniqueness: any byte stream accepted by `readCompactSize`
    begins with the unique canonical `writeCompactSize` encoding of the decoded value. -/
theorem compactSize_canonical (bs : List UInt8) (rc : Bool) (n : UInt64) (rest : List UInt8)
    (h : readCompactSize bs rc = some (n, rest)) :
    bs = writeCompactSize n ++ rest := by
  unfold readCompactSize at h
  cases hraw : readCompactSizeRaw bs with
  | none => rw [hraw] at h; cases h
  | some p =>
    rcases p with ⟨n', rest'⟩
    rw [hraw] at h
    simp only at h
    split at h
    · cases h
    · cases h
      exact readCompactSizeRaw_canonical bs n rest hraw

/-- Every CompactSize encoding is at most 9 bytes long. -/
theorem compactSize_len_le_9 (n : UInt64) : (writeCompactSize n).length ≤ 9 := by
  unfold writeCompactSize
  split
  · simp
  · split
    · simp [Bytes.le16bytes]
    · split
      · simp [Bytes.le32bytes]
      · simp [Bytes.le64bytes]

/-- `Common.CompactSize.readCompactSize` agrees identically with `ConsensusSer.readCompactSize`. -/
theorem common_readCompactSize_eq (bs : List UInt8) (rc : Bool) :
    Common.CompactSize.readCompactSize bs rc = ConsensusSer.readCompactSize bs rc := by
  have hgt : ∀ n : UInt64,
      decide (n > Common.CompactSize.MAX_SIZE) = decide (n.toNat > ConsensusSer.MAX_SIZE) := by
    intro n
    simp only [decide_eq_decide, GT.gt, UInt64.lt_iff_toNat_lt]
    rfl
  unfold Common.CompactSize.readCompactSize ConsensusSer.readCompactSize
  cases bs with
  | nil => simp [Common.CompactSize.readBytes, readCompactSizeRaw]
  | cons chSize rest =>
    simp only [Common.CompactSize.readBytes, List.length_cons, Nat.le_add_left, ite_true,
      List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero,
      Option.bind_eq_bind, Option.bind_some, List.headD_cons, readCompactSizeRaw]
    by_cases h1 : chSize < 253
    · simp [h1, hgt]
    · by_cases h2 : chSize = 253
      · subst h2
        have hlt253 : ¬ ((253 : UInt8) < 253) := by decide
        have hbeq : ((253 : UInt8) == 253) = true := by decide
        match rest with
        | [] | [_] =>
          simp [hlt253]
        | b0 :: b1 :: rest' =>
          simp only [hlt253, ↓reduceIte, List.length_cons, Nat.le_add_left, List.take_succ_cons,
            List.take_zero, List.drop_succ_cons, List.drop_zero, Option.bind_some, hbeq]
          split <;> simp [hgt]
      · have hne253 : (chSize == 253) = false := beq_false_of_ne h2
        by_cases h3 : chSize = 254
        · subst h3
          have hlt254 : ¬ ((254 : UInt8) < 253) := by decide
          have hbeq : ((254 : UInt8) == 254) = true := by decide
          match rest with
          | [] | [_] | [_, _] | [_, _, _] =>
            simp [hlt254, hne253]
          | b0 :: b1 :: b2 :: b3 :: rest' =>
            simp only [hlt254, h2, ↓reduceIte, List.length_cons, Nat.le_add_left,
              List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero,
              Option.bind_some, hne253, Bool.false_eq_true, hbeq]
            split <;> simp [hgt]
        · have hne254 : (chSize == 254) = false := beq_false_of_ne h3
          match rest with
          | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _]
          | [_, _, _, _, _, _] | [_, _, _, _, _, _, _] =>
            simp [h1, h2, h3, hne253, hne254]
          | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest' =>
            simp only [h1, h2, h3, ↓reduceIte, List.length_cons, Nat.le_add_left,
              List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero,
              Option.bind_some, hne253, hne254, Bool.false_eq_true]
            split <;> simp [hgt]

end ConsensusSer
