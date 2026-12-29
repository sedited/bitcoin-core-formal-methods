import Common.Bytes

namespace Common.CompactSize

open Bytes

def MAX_SIZE : UInt64 := 0x02000000

def encode (n : Nat) : List UInt8 :=
  Bytes.compactSize n

def encodedLen (n : Nat) : Nat :=
  Bytes.compactSizeLen n

def serWriteData16 (os : List UInt8) (x : UInt16) : List UInt8 :=
  os ++ le16bytes x

def serWriteData32 (os : List UInt8) (x : UInt32) : List UInt8 :=
  os ++ le32bytes x

def serWriteData64 (os : List UInt8) (x : UInt64) : List UInt8 :=
  os ++ le64bytes x

def writeCompactSize (os : List UInt8) (nSize : UInt64) : List UInt8 :=
  if nSize < 253 then os ++ [nSize.toUInt8]
  else if nSize ≤ 0xffff then serWriteData16 (os ++ [253]) nSize.toUInt16
  else if nSize ≤ 0xffffffff then serWriteData32 (os ++ [254]) nSize.toUInt32
  else serWriteData64 (os ++ [255]) nSize

def readBytes (is : List UInt8) (n : Nat) : Option (List UInt8 × List UInt8) :=
  if n ≤ is.length then some (is.take n, is.drop n) else none

def readCompactSize (is : List UInt8) (rangeCheck : Bool) : Option (UInt64 × List UInt8) := do
  let (c, is) ← readBytes is 1
  let chSize := c.headD 0
  let (nSizeRet, is) ← if chSize < 253 then some (chSize.toUInt64, is)
    else if chSize = 253 then do
      let (b, is) ← readBytes is 2
      let n := le64 b
      if n < 253 then none else some (n, is)
    else if chSize = 254 then do
      let (b, is) ← readBytes is 4
      let n := le64 b
      if n < 0x10000 then none else some (n, is)
    else do
      let (b, is) ← readBytes is 8
      let n := le64 b
      if n < 0x100000000 then none else some (n, is)
  if rangeCheck && nSizeRet > MAX_SIZE then none else some (nSizeRet, is)

theorem encode_length_eq (n : Nat) : (encode n).length = encodedLen n :=
  Bytes.compactSize_length n

theorem encode_length_le_5 (n : Nat) (hn : n < 2 ^ 32) : (encode n).length ≤ 5 := by
  rw [encode_length_eq]
  unfold encodedLen Bytes.compactSizeLen
  split
  · omega
  · split
    · omega
    · split
      · omega
      · omega

private theorem toUInt8_eq_ofNat (n : Nat) (x : UInt64) (h : x.toNat = n) :
    x.toUInt8 = UInt8.ofNat n := by
  apply UInt8.toNat_inj.mp
  simp [UInt64.toNat_toUInt8, UInt8.toNat_ofNat', h]

private theorem le64_2 (a b : UInt8) : (le64 [a, b]).toNat = a.toNat + 256 * b.toNat := by
  rw [toNat_le64 _ (by simp)]
  simp [leNat]

private theorem le64_4 (a b c d : UInt8) :
    (le64 [a, b, c, d]).toNat = a.toNat + 256 * (b.toNat + 256 * (c.toNat + 256 * d.toNat)) := by
  rw [toNat_le64 _ (by simp)]
  simp [leNat]

theorem writeCompactSize_eq_encode (n : UInt64) :
    writeCompactSize [] n = encode n.toNat := by
  have hn := n.toNat_lt
  have c1 : n < 253 ↔ n.toNat < 253 := by rw [UInt64.lt_iff_toNat_lt]; rfl
  have c2 : n ≤ 0xffff ↔ n.toNat ≤ 0xffff := by rw [UInt64.le_iff_toNat_le]; rfl
  have c3 : n ≤ 0xffffffff ↔ n.toNat ≤ 0xffffffff := by rw [UInt64.le_iff_toNat_le]; rfl
  unfold writeCompactSize encode Bytes.compactSize serWriteData16 serWriteData32 serWriteData64
  by_cases h1 : n.toNat < 253
  · rw [ite_eq_left (c1.mpr h1), ite_eq_left h1, List.nil_append, toUInt8_eq_ofNat _ n rfl]
  · rw [ite_eq_right (fun h => h1 (c1.mp h)), ite_eq_right h1]
    by_cases h2 : n.toNat ≤ 0xffff
    · rw [ite_eq_left (c2.mpr h2), ite_eq_left h2]
      simp only [List.nil_append, le16bytes, List.cons_append, List.cons.injEq, true_and, and_true]
      constructor
      · apply UInt8.toNat_inj.mp
        simp only [UInt16.toNat_toUInt8, UInt64.toNat_toUInt16, UInt16.toNat_ofNat']
      · apply UInt8.toNat_inj.mp
        simp only [UInt16.toNat_toUInt8, UInt16.toNat_shiftRight, UInt64.toNat_toUInt16,
          UInt16.toNat_ofNat', Nat.shiftRight_eq_div_pow]
    · rw [ite_eq_right (fun h => h2 (c2.mp h)), ite_eq_right h2]
      by_cases h3 : n.toNat ≤ 0xffffffff
      · rw [ite_eq_left (c3.mpr h3), ite_eq_left h3]
        simp only [List.nil_append, le32bytes, List.cons_append, List.cons.injEq, true_and, and_true]
        refine ⟨?_, ?_, ?_, ?_⟩ <;> apply UInt8.toNat_inj.mp <;>
          simp only [UInt32.toNat_toUInt8, UInt32.toNat_shiftRight, UInt64.toNat_toUInt32,
            UInt32.toNat_ofNat', Nat.shiftRight_eq_div_pow,
            show (8 : UInt32).toNat % 32 = 8 from rfl,
            show (16 : UInt32).toNat % 32 = 16 from rfl,
            show (24 : UInt32).toNat % 32 = 24 from rfl] <;>
          omega
      · rw [ite_eq_right (fun h => h3 (c3.mp h)), ite_eq_right h3]
        simp only [List.nil_append, le64bytes, List.cons_append, List.cons.injEq, true_and, and_true]
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> apply UInt8.toNat_inj.mp <;>
          simp only [UInt64.toNat_toUInt8, UInt64.toNat_shiftRight, UInt64.toNat_ofNat',
            Nat.shiftRight_eq_div_pow,
            show (8 : UInt64).toNat % 64 = 8 from rfl,
            show (16 : UInt64).toNat % 64 = 16 from rfl,
            show (24 : UInt64).toNat % 64 = 24 from rfl,
            show (32 : UInt64).toNat % 64 = 32 from rfl,
            show (40 : UInt64).toNat % 64 = 40 from rfl,
            show (48 : UInt64).toNat % 64 = 48 from rfl,
            show (56 : UInt64).toNat % 64 = 56 from rfl] <;>
          omega

theorem readCompactSize_encode (N : Nat) (rest : List UInt8) (hN : N ≤ 0x02000000) :
    readCompactSize (encode N ++ rest) true = some (UInt64.ofNat N, rest) := by
  unfold encode Bytes.compactSize readCompactSize readBytes
  by_cases h1 : N < 253
  · rw [ite_eq_left h1]
    simp only [List.singleton_append, List.length_cons, Nat.le_add_left, ite_true, List.take_succ_cons,
      List.take_zero, List.drop_succ_cons, List.drop_zero, Option.bind_eq_bind, Option.bind_some,
      List.headD_cons]
    have hlt : UInt8.ofNat N < 253 := by
      rw [UInt8.lt_iff_toNat_lt]; simp [UInt8.toNat_ofNat']; omega
    simp only [hlt, ↓reduceIte, MAX_SIZE]
    have hle : ¬ (UInt8.ofNat N).toUInt64 > 0x02000000 := by
      rw [GT.gt, UInt64.lt_iff_toNat_lt]; simp [UInt8.toNat_toUInt64, UInt8.toNat_ofNat']; omega
    simp only [Bool.true_and, decide_eq_true_eq, hle, ↓reduceIte]
    congr 2
    apply UInt64.toNat_inj.mp
    simp [UInt8.toNat_toUInt64, UInt8.toNat_ofNat']
    omega
  · rw [ite_eq_right h1]
    by_cases h2 : N ≤ 0xffff
    · rw [ite_eq_left h2]
      simp only [le16bytes, List.cons_append, List.nil_append, List.length_cons, Nat.le_add_left,
        ite_true, List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero,
        Option.bind_eq_bind, Option.bind_some, List.headD_cons]
      have h253 : ¬ (253 : UInt8) < 253 := by decide
      simp only [h253, ↓reduceIte]
      have hv : le64 [(UInt16.ofNat N).toUInt8, ((UInt16.ofNat N) >>> 8).toUInt8] = UInt64.ofNat N := by
        apply UInt64.toNat_inj.mp
        rw [le64_2]
        simp only [UInt16.toNat_toUInt8, UInt16.toNat_shiftRight, UInt16.toNat_ofNat',
          UInt64.toNat_ofNat', Nat.shiftRight_eq_div_pow, show (8 : UInt16).toNat % 16 = 8 from rfl]
        omega
      simp only [hv]
      have hc : ¬ UInt64.ofNat N < 253 := by
        rw [UInt64.lt_iff_toNat_lt]; simp [UInt64.toNat_ofNat']; omega
      have hm : ¬ UInt64.ofNat N > MAX_SIZE := by
        rw [GT.gt, UInt64.lt_iff_toNat_lt]; simp [UInt64.toNat_ofNat', MAX_SIZE]; omega
      simp [hc, hm]
    · rw [ite_eq_right h2, ite_eq_left (show N ≤ 0xffffffff by omega)]
      simp only [le32bytes, List.cons_append, List.nil_append, List.length_cons, Nat.le_add_left,
        ite_true, List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero,
        Option.bind_eq_bind, Option.bind_some, List.headD_cons]
      have h254 : ¬ (254 : UInt8) < 253 := by decide
      have h254' : ¬ (254 : UInt8) = 253 := by decide
      simp only [h254, h254', ↓reduceIte]
      have hv : le64 [(UInt32.ofNat N).toUInt8, ((UInt32.ofNat N) >>> 8).toUInt8,
          ((UInt32.ofNat N) >>> 16).toUInt8, ((UInt32.ofNat N) >>> 24).toUInt8] = UInt64.ofNat N := by
        apply UInt64.toNat_inj.mp
        rw [le64_4]
        simp only [UInt32.toNat_toUInt8, UInt32.toNat_shiftRight, UInt32.toNat_ofNat',
          UInt64.toNat_ofNat', Nat.shiftRight_eq_div_pow,
          show (8 : UInt32).toNat % 32 = 8 from rfl,
          show (16 : UInt32).toNat % 32 = 16 from rfl,
          show (24 : UInt32).toNat % 32 = 24 from rfl]
        omega
      simp only [hv]
      have hc : ¬ UInt64.ofNat N < 0x10000 := by
        rw [UInt64.lt_iff_toNat_lt]; simp [UInt64.toNat_ofNat']; omega
      have hm : ¬ UInt64.ofNat N > MAX_SIZE := by
        rw [GT.gt, UInt64.lt_iff_toNat_lt]; simp [UInt64.toNat_ofNat', MAX_SIZE]; omega
      simp [hc, hm]

end Common.CompactSize
