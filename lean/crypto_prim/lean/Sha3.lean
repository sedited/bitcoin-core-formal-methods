import Common.Bytes

namespace Sha3

def RNDC : Array UInt64 :=
  #[0x0000000000000001, 0x0000000000008082, 0x800000000000808a, 0x8000000080008000,
    0x000000000000808b, 0x0000000080000001, 0x8000000080008081, 0x8000000000008009,
    0x000000000000008a, 0x0000000000000088, 0x0000000080008009, 0x000000008000000a,
    0x000000008000808b, 0x800000000000008b, 0x8000000000008089, 0x8000000000008003,
    0x8000000000008002, 0x8000000000000080, 0x000000000000800a, 0x800000008000000a,
    0x8000000080008081, 0x8000000000008080, 0x0000000080000001, 0x8000000080008008]

def rotl64 (x : UInt64) (n : UInt64) : UInt64 :=
  (x <<< n) ||| (x >>> (64 - n))

def keccakRound (st : Array UInt64) (rc : UInt64) : Array UInt64 :=
  let g (i : Nat) := st.getD i 0
  let bc0 := g 0 ^^^ g 5 ^^^ g 10 ^^^ g 15 ^^^ g 20
  let bc1 := g 1 ^^^ g 6 ^^^ g 11 ^^^ g 16 ^^^ g 21
  let bc2 := g 2 ^^^ g 7 ^^^ g 12 ^^^ g 17 ^^^ g 22
  let bc3 := g 3 ^^^ g 8 ^^^ g 13 ^^^ g 18 ^^^ g 23
  let bc4 := g 4 ^^^ g 9 ^^^ g 14 ^^^ g 19 ^^^ g 24
  let t0 := bc4 ^^^ rotl64 bc1 1
  let t1 := bc0 ^^^ rotl64 bc2 1
  let t2 := bc1 ^^^ rotl64 bc3 1
  let t3 := bc2 ^^^ rotl64 bc4 1
  let t4 := bc3 ^^^ rotl64 bc0 1
  let a0 := g 0 ^^^ t0; let a1 := g 1 ^^^ t1; let a2 := g 2 ^^^ t2; let a3 := g 3 ^^^ t3; let a4 := g 4 ^^^ t4
  let a5 := g 5 ^^^ t0; let a6 := g 6 ^^^ t1; let a7 := g 7 ^^^ t2; let a8 := g 8 ^^^ t3; let a9 := g 9 ^^^ t4
  let a10 := g 10 ^^^ t0; let a11 := g 11 ^^^ t1; let a12 := g 12 ^^^ t2; let a13 := g 13 ^^^ t3; let a14 := g 14 ^^^ t4
  let a15 := g 15 ^^^ t0; let a16 := g 16 ^^^ t1; let a17 := g 17 ^^^ t2; let a18 := g 18 ^^^ t3; let a19 := g 19 ^^^ t4
  let a20 := g 20 ^^^ t0; let a21 := g 21 ^^^ t1; let a22 := g 22 ^^^ t2; let a23 := g 23 ^^^ t3; let a24 := g 24 ^^^ t4
  let r0 := a0
  let r10 := rotl64 a1 1
  let r7 := rotl64 a10 3
  let r11 := rotl64 a7 6
  let r17 := rotl64 a11 10
  let r18 := rotl64 a17 15
  let r3 := rotl64 a18 21
  let r5 := rotl64 a3 28
  let r16 := rotl64 a5 36
  let r8 := rotl64 a16 45
  let r21 := rotl64 a8 55
  let r24 := rotl64 a21 2
  let r4 := rotl64 a24 14
  let r15 := rotl64 a4 27
  let r23 := rotl64 a15 41
  let r19 := rotl64 a23 56
  let r13 := rotl64 a19 8
  let r12 := rotl64 a13 25
  let r2 := rotl64 a12 43
  let r20 := rotl64 a2 62
  let r14 := rotl64 a20 18
  let r22 := rotl64 a14 39
  let r9 := rotl64 a22 61
  let r6 := rotl64 a9 20
  let r1 := rotl64 a6 44
  #[r0 ^^^ (~~~r1 &&& r2) ^^^ rc, r1 ^^^ (~~~r2 &&& r3), r2 ^^^ (~~~r3 &&& r4), r3 ^^^ (~~~r4 &&& r0), r4 ^^^ (~~~r0 &&& r1),
    r5 ^^^ (~~~r6 &&& r7), r6 ^^^ (~~~r7 &&& r8), r7 ^^^ (~~~r8 &&& r9), r8 ^^^ (~~~r9 &&& r5), r9 ^^^ (~~~r5 &&& r6),
    r10 ^^^ (~~~r11 &&& r12), r11 ^^^ (~~~r12 &&& r13), r12 ^^^ (~~~r13 &&& r14), r13 ^^^ (~~~r14 &&& r10), r14 ^^^ (~~~r10 &&& r11),
    r15 ^^^ (~~~r16 &&& r17), r16 ^^^ (~~~r17 &&& r18), r17 ^^^ (~~~r18 &&& r19), r18 ^^^ (~~~r19 &&& r15), r19 ^^^ (~~~r15 &&& r16),
    r20 ^^^ (~~~r21 &&& r22), r21 ^^^ (~~~r22 &&& r23), r22 ^^^ (~~~r23 &&& r24), r23 ^^^ (~~~r24 &&& r20), r24 ^^^ (~~~r20 &&& r21)]

def keccakF (st : Array UInt64) : Array UInt64 :=
  RNDC.foldl keccakRound st

def le64w (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) : UInt64 :=
  b0.toUInt64 ||| (b1.toUInt64 <<< 8) ||| (b2.toUInt64 <<< 16) ||| (b3.toUInt64 <<< 24) |||
  (b4.toUInt64 <<< 32) ||| (b5.toUInt64 <<< 40) ||| (b6.toUInt64 <<< 48) ||| (b7.toUInt64 <<< 56)

def wordsLE64 : List UInt8 → List UInt64
  | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: r => le64w b0 b1 b2 b3 b4 b5 b6 b7 :: wordsLE64 r
  | _ => []

def xorRate (st : Array UInt64) (blk : List UInt8) : Array UInt64 :=
  let ws := (wordsLE64 blk).toArray
  Array.ofFn (n := 25) fun i =>
    let cur := st.getD i.1 0
    if i.1 < 17 then cur ^^^ ws.getD i.1 0 else cur

def absorbBlock (st : Array UInt64) (blk : List UInt8) : Array UInt64 :=
  keccakF (xorRate st blk)

def rateBlocks : Nat → List UInt8 → List (List UInt8)
  | 0, _ => []
  | n + 1, m => m.take 136 :: rateBlocks n (m.drop 136)

def absorbBlocks (st : Array UInt64) (m : List UInt8) : Array UInt64 :=
  (rateBlocks (m.length / 136) m).foldl absorbBlock st

def padRem (rem : List UInt8) : List UInt8 :=
  if rem.length = 135 then
    rem ++ [0x86]
  else
    rem ++ [0x06] ++ List.replicate (134 - rem.length) 0 ++ [0x80]

def squeeze32 (st : Array UInt64) : List UInt8 :=
  Bytes.le64bytes (st.getD 0 0) ++ Bytes.le64bytes (st.getD 1 0) ++
  Bytes.le64bytes (st.getD 2 0) ++ Bytes.le64bytes (st.getD 3 0)

def initState : Array UInt64 := Array.replicate 25 0

def sha3_256 (m : List UInt8) : List UInt8 :=
  let p := m.length / 136 * 136
  let st := absorbBlocks initState (m.take p)
  squeeze32 (absorbBlock st (padRem (m.drop p)))

structure SHA3_256 where
  st : Array UInt64
  buf : List UInt8
  deriving DecidableEq, Repr

def SHA3_256.init : SHA3_256 := ⟨initState, []⟩

def SHA3_256.reset (_ : SHA3_256) : SHA3_256 := SHA3_256.init

def processRateBlocks (st : Array UInt64) (m : List UInt8) : Array UInt64 × List UInt8 :=
  let n := m.length / 136
  (absorbBlocks st (m.take (n * 136)), m.drop (n * 136))

def SHA3_256.write (h : SHA3_256) (data : List UInt8) : SHA3_256 :=
  let combined := h.buf ++ data
  let (st', rem) := processRateBlocks h.st combined
  ⟨st', rem⟩

def SHA3_256.finalize (h : SHA3_256) : List UInt8 :=
  squeeze32 (absorbBlock h.st (padRem h.buf))

theorem keccakRound_size (st : Array UInt64) (rc : UInt64) :
    (keccakRound st rc).size = 25 := rfl

theorem keccakF_size (st : Array UInt64) (h : st.size = 25) :
    (keccakF st).size = 25 := by
  unfold keccakF
  have hfold : ∀ (l : List UInt64) (s : Array UInt64), s.size = 25 → (l.foldl keccakRound s).size = 25 := by
    intro l
    induction l with
    | nil => intro s hs; exact hs
    | cons x xs ih => intro s _; exact ih (keccakRound s x) rfl
  rw [← Array.foldl_toList]
  exact hfold RNDC.toList st h

theorem squeeze32_length (st : Array UInt64) : (squeeze32 st).length = 32 := by
  unfold squeeze32 Bytes.le64bytes
  rfl

theorem sha3_256_length (m : List UInt8) : (sha3_256 m).length = 32 :=
  squeeze32_length _

theorem SHA3_256.finalize_length (h : SHA3_256) : h.finalize.length = 32 :=
  squeeze32_length _

theorem padRem_length (rem : List UInt8) (h : rem.length < 136) : (padRem rem).length = 136 := by
  unfold padRem
  split
  · simp only [List.length_append, List.length_cons, List.length_nil]; omega
  · simp only [List.length_append, List.length_cons, List.length_replicate, List.length_nil]; omega

theorem rateBlocks_append (a b : List UInt8) (ha : a.length % 136 = 0) :
    rateBlocks ((a ++ b).length / 136) (a ++ b) =
    rateBlocks (a.length / 136) a ++ rateBlocks (b.length / 136) b := by
  have hk : ∃ k, a.length = 136 * k := ⟨a.length / 136, by omega⟩
  rcases hk with ⟨k, hlen⟩
  induction k generalizing a with
  | zero =>
    have ha0 : a = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst ha0
    simp [rateBlocks]
  | succ k ih =>
    have hdiv1 : (a ++ b).length / 136 = (a.drop 136 ++ b).length / 136 + 1 := by
      simp only [List.length_append, List.length_drop]; omega
    have hdiv2 : a.length / 136 = (a.drop 136).length / 136 + 1 := by
      simp only [List.length_drop]; omega
    have htake : (a ++ b).take 136 = a.take 136 := by
      rw [List.take_append_of_le_length (by omega)]
    have hdrop : (a ++ b).drop 136 = a.drop 136 ++ b := by
      rw [List.drop_append_of_le_length (by omega)]
    rw [hdiv1, hdiv2, rateBlocks, rateBlocks, htake, hdrop, List.cons_append]
    congr 1
    exact ih (a.drop 136) (by simp [List.length_drop]; omega) (by simp [List.length_drop]; omega)

theorem absorbBlocks_append (st : Array UInt64) (a b : List UInt8) (ha : a.length % 136 = 0) :
    absorbBlocks st (a ++ b) = absorbBlocks (absorbBlocks st a) b := by
  unfold absorbBlocks
  rw [rateBlocks_append a b ha, List.foldl_append]

def SHA3_256.Valid (h : SHA3_256) (msg : List UInt8) : Prop :=
  h.buf = msg.drop (msg.length / 136 * 136) ∧
  h.st = absorbBlocks initState (msg.take (msg.length / 136 * 136))

theorem SHA3_256.init_valid : SHA3_256.init.Valid [] := by
  simp [Valid, init, absorbBlocks, rateBlocks]

theorem SHA3_256.reset_valid (h : SHA3_256) : h.reset.Valid [] :=
  SHA3_256.init_valid

theorem SHA3_256.write_buf_lt (h : SHA3_256) (data : List UInt8) :
    (h.write data).buf.length < 136 := by
  simp only [SHA3_256.write, processRateBlocks, List.length_drop]
  omega

theorem SHA3_256.write_nil (h : SHA3_256) (hbuf : h.buf.length < 136) :
    h.write [] = h := by
  cases h with
  | mk st buf =>
    simp only at hbuf
    have hdiv : buf.length / 136 = 0 := Nat.div_eq_of_lt hbuf
    simp [SHA3_256.write, processRateBlocks, hdiv, absorbBlocks, rateBlocks]

theorem SHA3_256.write_append (h : SHA3_256) (hbuf : h.buf.length < 136) (a b : List UInt8) :
    (h.write a).write b = h.write (a ++ b) := by
  cases h with
  | mk st buf =>
    simp only [SHA3_256.write, processRateBlocks]
    let c1 := buf ++ a
    let p := c1.length / 136 * 136
    have hp_mod : (c1.take p).length % 136 = 0 := by rw [List.length_take]; omega
    have htake_len : (c1.take p).length = p := by rw [List.length_take]; omega
    let c2 := c1.drop p ++ b
    let q := c2.length / 136 * 136
    have hc_eq : buf ++ (a ++ b) = c1.take p ++ c2 := by
      simp only [c1, c2, ← List.append_assoc, List.take_append_drop]
    have htot : (buf ++ (a ++ b)).length / 136 * 136 = p + q := by
      rw [hc_eq, List.length_append, htake_len]
      omega
    have htake_eq : (buf ++ (a ++ b)).take (p + q) = c1.take p ++ c2.take q := by
      rw [hc_eq, List.take_append, htake_len, List.take_take]
      simp [Nat.min_eq_right (Nat.le_add_right p q), Nat.add_sub_cancel_left]
    have hdrop_eq : (buf ++ (a ++ b)).drop (p + q) = c2.drop q := by
      rw [hc_eq, List.drop_append, htake_len]
      have hnil : (c1.take p).drop (p + q) = [] :=
        List.drop_eq_nil_of_le (by rw [htake_len]; omega)
      simp [hnil, Nat.add_sub_cancel_left]
    have hst_eq : absorbBlocks (absorbBlocks st (c1.take p)) (c2.take q) =
        absorbBlocks st ((buf ++ (a ++ b)).take ((buf ++ (a ++ b)).length / 136 * 136)) := by
      rw [htot, htake_eq, absorbBlocks_append st (c1.take p) (c2.take q) hp_mod]
    have hrem_eq : c2.drop q = (buf ++ (a ++ b)).drop ((buf ++ (a ++ b)).length / 136 * 136) := by
      rw [htot, hdrop_eq]
    have hst_eq' : absorbBlocks (absorbBlocks st (c1.take (c1.length / 136 * 136)))
        (c2.take (c2.length / 136 * 136)) =
        absorbBlocks st ((buf ++ (a ++ b)).take ((buf ++ (a ++ b)).length / 136 * 136)) := hst_eq
    have hrem_eq' : c2.drop (c2.length / 136 * 136) =
        (buf ++ (a ++ b)).drop ((buf ++ (a ++ b)).length / 136 * 136) := hrem_eq
    simp only [c1, c2] at hst_eq' hrem_eq'
    congr 1

theorem SHA3_256.write_valid {h : SHA3_256} {msg : List UInt8}
    (hv : h.Valid msg) (data : List UInt8) :
    (h.write data).Valid (msg ++ data) := by
  rcases hv with ⟨hbuf, hst⟩
  let p := msg.length / 136 * 136
  have hprefix_len : (msg.take p).length = p := by rw [List.length_take]; omega
  have hcomb : msg.take p ++ (msg.drop p ++ data) = msg ++ data := by
    rw [← List.append_assoc, List.take_append_drop]
  let comb := msg.drop p ++ data
  let q := comb.length / 136 * 136
  have hcomb_len : comb.length = msg.length - p + data.length := by
    simp [comb, List.length_drop]
  have htot : (msg ++ data).length / 136 * 136 = p + q := by
    simp only [List.length_append]
    omega
  have htake_eq : (msg ++ data).take (p + q) = msg.take p ++ comb.take q := by
    rw [← hcomb, List.take_append, hprefix_len, List.take_take]
    simp [Nat.min_eq_right (Nat.le_add_right p q), Nat.add_sub_cancel_left, comb]
  have hdrop_eq : (msg ++ data).drop (p + q) = comb.drop q := by
    rw [← hcomb, List.drop_append, hprefix_len]
    have hnil : (msg.take p).drop (p + q) = [] :=
      List.drop_eq_nil_of_le (by rw [hprefix_len]; omega)
    simp [hnil, Nat.add_sub_cancel_left, comb]
  have hcomb_take_mod : (msg.take p).length % 136 = 0 := by rw [hprefix_len]; omega
  refine ⟨?_, ?_⟩
  · simp only [write, processRateBlocks, hbuf, htot, hdrop_eq, comb, q, p]
  · simp only [write, processRateBlocks, hbuf, hst, htot, htake_eq, comb, q, p]
    rw [absorbBlocks_append initState (msg.take p) (comb.take q) hcomb_take_mod]

theorem SHA3_256.finalize_valid {h : SHA3_256} {msg : List UInt8}
    (hv : h.Valid msg) : h.finalize = sha3_256 msg := by
  rcases hv with ⟨hbuf, hst⟩
  unfold finalize sha3_256
  rw [hbuf, hst]

theorem SHA3_256.write_chunks_valid (chunks : List (List UInt8)) (h : SHA3_256) (msg : List UInt8)
    (hv : h.Valid msg) :
    (chunks.foldl SHA3_256.write h).Valid (msg ++ chunks.flatten) := by
  induction chunks generalizing h msg with
  | nil => simpa using hv
  | cons c cs ih =>
    simp only [List.foldl_cons, List.flatten_cons, ← List.append_assoc]
    exact ih (h.write c) (msg ++ c) (SHA3_256.write_valid hv c)

theorem SHA3_256.write_chunks_finalize (chunks : List (List UInt8)) :
    (chunks.foldl SHA3_256.write SHA3_256.init).finalize = sha3_256 chunks.flatten := by
  have hv := SHA3_256.write_chunks_valid chunks SHA3_256.init [] SHA3_256.init_valid
  simpa using SHA3_256.finalize_valid hv

def rotr64 (x : UInt64) (n : UInt64) : UInt64 :=
  (x >>> n) ||| (x <<< (64 - n))

private theorem ui64_ext_bits (a b : UInt64)
    (h : ∀ i : Nat, (hi : i < 64) → a.toBitVec[i] = b.toBitVec[i]) : a = b := by
  apply UInt64.eq_of_toBitVec_eq
  ext i hi
  exact h i hi

private theorem bv_getElem_congr {w : Nat} (x : BitVec w) {a b : Nat} (ha : a < w) (hb : b < w)
    (h : a = b) : x[a] = x[b] := by
  subst h; rfl

private theorem rotl64_getElem (x n : UInt64) (i : Nat) (hi : i < 64) :
    (rotl64 x n).toBitVec[i] = x.toBitVec[(i + (64 - n.toNat % 64)) % 64] := by
  have hnlt : n.toNat < 2 ^ 64 := n.toBitVec.isLt
  unfold rotl64
  simp only [UInt64.toBitVec_or, UInt64.toBitVec_shiftLeft, UInt64.toBitVec_shiftRight,
    UInt64.toBitVec_sub, BitVec.getElem_or, BitVec.shiftLeft_eq', BitVec.ushiftRight_eq',
    BitVec.getElem_shiftLeft, BitVec.getElem_ushiftRight,
    BitVec.toNat_umod, BitVec.toNat_sub, UInt64.toNat_toBitVec]
  have hb64 : BitVec.toNat (64 : BitVec 64) = 64 := rfl
  have hu64 : UInt64.toNat 64 = 64 := rfl
  simp only [hb64, hu64]
  by_cases hn0 : n.toNat % 64 = 0
  · have h64 : (2 ^ 64 - n.toNat + 64) % 2 ^ 64 % 64 = 0 := by omega
    have hmod : (i + (64 - 0)) % 64 = i := by omega
    simp only [hn0, h64, Nat.zero_add, Nat.sub_zero, Nat.not_lt_zero, decide_false, Bool.not_false,
      Bool.true_and, BitVec.getLsbD_eq_getElem hi, Bool.or_self]
    exact bv_getElem_congr x.toBitVec hi (Nat.mod_lt _ (by decide)) hmod.symm
  · have h64 : (2 ^ 64 - n.toNat + 64) % 2 ^ 64 % 64 = 64 - n.toNat % 64 := by omega
    simp only [h64]
    by_cases hc : i < n.toNat % 64
    · have hlt : 64 - n.toNat % 64 + i < 64 := by omega
      have hmod : (i + (64 - n.toNat % 64)) % 64 = 64 - n.toNat % 64 + i := by omega
      simp only [hc, decide_true, Bool.not_true, Bool.false_and, Bool.false_or,
        BitVec.getLsbD_eq_getElem hlt]
      exact bv_getElem_congr x.toBitVec hlt (Nat.mod_lt _ (by decide)) hmod.symm
    · have hge : 64 ≤ 64 - n.toNat % 64 + i := by omega
      have hmod : (i + (64 - n.toNat % 64)) % 64 = i - n.toNat % 64 := by omega
      have hlt2 : i - n.toNat % 64 < 64 := by omega
      simp only [hc, decide_false, Bool.not_false, Bool.true_and,
        BitVec.getLsbD_of_ge _ _ hge, Bool.or_false]
      exact bv_getElem_congr x.toBitVec hlt2 (Nat.mod_lt _ (by decide)) hmod.symm

private theorem rotr64_getElem (x n : UInt64) (i : Nat) (hi : i < 64) :
    (rotr64 x n).toBitVec[i] = x.toBitVec[(i + n.toNat % 64) % 64] := by
  have hnlt : n.toNat < 2 ^ 64 := n.toBitVec.isLt
  unfold rotr64
  simp only [UInt64.toBitVec_or, UInt64.toBitVec_shiftRight, UInt64.toBitVec_shiftLeft,
    UInt64.toBitVec_sub, BitVec.getElem_or, BitVec.ushiftRight_eq', BitVec.shiftLeft_eq',
    BitVec.getElem_ushiftRight, BitVec.getElem_shiftLeft,
    BitVec.toNat_umod, BitVec.toNat_sub, UInt64.toNat_toBitVec]
  have hb64 : BitVec.toNat (64 : BitVec 64) = 64 := rfl
  have hu64 : UInt64.toNat 64 = 64 := rfl
  simp only [hb64, hu64]
  by_cases hn0 : n.toNat % 64 = 0
  · have h64 : (2 ^ 64 - n.toNat + 64) % 2 ^ 64 % 64 = 0 := by omega
    have hmod : (i + 0) % 64 = i := by omega
    simp only [hn0, h64, Nat.zero_add, Nat.sub_zero, Nat.not_lt_zero, decide_false, Bool.not_false,
      Bool.true_and, BitVec.getLsbD_eq_getElem hi, Bool.or_self]
    exact bv_getElem_congr x.toBitVec hi (Nat.mod_lt _ (by decide)) hmod.symm
  · have h64 : (2 ^ 64 - n.toNat + 64) % 2 ^ 64 % 64 = 64 - n.toNat % 64 := by omega
    simp only [h64]
    by_cases hc : i + n.toNat % 64 < 64
    · have hlt : i < 64 - n.toNat % 64 := by omega
      have hmod : (i + n.toNat % 64) % 64 = i + n.toNat % 64 := Nat.mod_eq_of_lt hc
      have hadd : n.toNat % 64 + i = i + n.toNat % 64 := Nat.add_comm _ _
      simp only [hlt, decide_true, Bool.not_true, Bool.false_and, Bool.or_false,
        hadd, BitVec.getLsbD_eq_getElem hc]
      exact bv_getElem_congr x.toBitVec hc (Nat.mod_lt _ (by decide)) hmod.symm
    · have hge : ¬(i < 64 - n.toNat % 64) := by omega
      have hge2 : 64 ≤ n.toNat % 64 + i := by omega
      have hmod : (i + n.toNat % 64) % 64 = i - (64 - n.toNat % 64) := by omega
      have hlt2 : i - (64 - n.toNat % 64) < 64 := by omega
      simp only [hge, decide_false, Bool.not_false, Bool.true_and,
        BitVec.getLsbD_of_ge _ _ hge2, Bool.false_or]
      exact bv_getElem_congr x.toBitVec hlt2 (Nat.mod_lt _ (by decide)) hmod.symm

private theorem rotr64_rotl64 (x n : UInt64) : rotr64 (rotl64 x n) n = x := by
  apply ui64_ext_bits; intro i hi
  simp only [rotr64_getElem, rotl64_getElem]
  have hidx : ((i + n.toNat % 64) % 64 + (64 - n.toNat % 64)) % 64 = i := by omega
  exact bv_getElem_congr x.toBitVec (Nat.mod_lt _ (by decide)) hi hidx

private theorem rotl64_rotr64 (x n : UInt64) : rotl64 (rotr64 x n) n = x := by
  apply ui64_ext_bits; intro i hi
  simp only [rotl64_getElem, rotr64_getElem]
  have hidx : ((i + (64 - n.toNat % 64)) % 64 + n.toNat % 64) % 64 = i := by omega
  exact bv_getElem_congr x.toBitVec (Nat.mod_lt _ (by decide)) hi hidx

private theorem rotl64_xor (x y n : UInt64) :
    rotl64 (x ^^^ y) n = rotl64 x n ^^^ rotl64 y n := by
  apply ui64_ext_bits; intro i hi
  simp only [UInt64.toBitVec_xor, BitVec.getElem_xor, rotl64_getElem]

private theorem rotl64_rotl64 (x m n : UInt64)
    (hsum : m.toNat + n.toNat < 64) :
    rotl64 (rotl64 x m) n = rotl64 x (m + n) := by
  apply ui64_ext_bits; intro i hi
  simp only [rotl64_getElem]
  have hmn : (m + n).toNat = m.toNat + n.toNat := by
    rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]
  have hidx : ((i + (64 - n.toNat % 64)) % 64 + (64 - m.toNat % 64)) % 64 =
      (i + (64 - (m + n).toNat % 64)) % 64 := by
    rw [hmn]; omega
  exact bv_getElem_congr x.toBitVec (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) hidx

private theorem rotl64_32_32 (x : UInt64) : rotl64 (rotl64 x 32) 32 = x := by
  apply ui64_ext_bits; intro i hi
  simp only [rotl64_getElem]
  have hidx : ((i + (64 - (32 : UInt64).toNat % 64)) % 64 + (64 - (32 : UInt64).toNat % 64)) % 64 = i := by
    change ((i + (64 - 32 % 64)) % 64 + (64 - 32 % 64)) % 64 = i
    omega
  exact bv_getElem_congr x.toBitVec (Nat.mod_lt _ (by decide)) hi hidx

private theorem xor5_dist (a b c d e t : UInt64) :
    (a ^^^ t) ^^^ (b ^^^ t) ^^^ (c ^^^ t) ^^^ (d ^^^ t) ^^^ (e ^^^ t) =
    (a ^^^ b ^^^ c ^^^ d ^^^ e) ^^^ t := by
  apply ui64_ext_bits; intro i hi
  simp only [UInt64.toBitVec_xor, BitVec.getElem_xor]
  cases a.toBitVec[i] <;> cases b.toBitVec[i] <;> cases c.toBitVec[i] <;>
    cases d.toBitVec[i] <;> cases e.toBitVec[i] <;> cases t.toBitVec[i] <;> rfl

private theorem xor_cancel_right (a b : UInt64) : (a ^^^ b) ^^^ b = a := by
  rw [UInt64.xor_assoc, UInt64.xor_self, UInt64.xor_zero]

private def colStep (s : Nat) (r : UInt64) (c : Fin 5 → UInt64) : Fin 5 → UInt64 :=
  fun x => c x ^^^ c ⟨(x.val + 5 - s) % 5, Nat.mod_lt _ (by decide)⟩ ^^^
    rotl64 (c ⟨(x.val + s) % 5, Nat.mod_lt _ (by decide)⟩) r

private def colP (c : Fin 5 → UInt64) : Fin 5 → UInt64 :=
  fun x => c x ^^^ c ⟨(x.val + 1) % 5, Nat.mod_lt _ (by decide)⟩ ^^^
    c ⟨(x.val + 4) % 5, Nat.mod_lt _ (by decide)⟩

private def colP2 (c : Fin 5 → UInt64) : Fin 5 → UInt64 :=
  fun x => c x ^^^ c ⟨(x.val + 2) % 5, Nat.mod_lt _ (by decide)⟩ ^^^
    c ⟨(x.val + 3) % 5, Nat.mod_lt _ (by decide)⟩

private def colMInv (c : Fin 5 → UInt64) : Fin 5 → UInt64 :=
  colP2 (colStep 2 32 (colStep 1 16 (colStep 3 8 (colStep 4 4 (colStep 2 2 (colStep 1 1 c))))))

private theorem colStep_sq (s : Nat) (hs : s < 5) (r : UInt64) (hr2 : r.toNat + r.toNat < 64)
    (c : Fin 5 → UInt64) :
    colStep s r (colStep s r c) = colStep ((2 * s) % 5) (r + r) c := by
  funext x
  have hx := x.isLt
  unfold colStep
  rw [rotl64_xor, rotl64_xor, rotl64_rotl64 _ r r hr2]
  have e1 : ((x.val + 5 - s) % 5 + 5 - s) % 5 = (x.val + 5 - (2 * s) % 5) % 5 := by omega
  have e2 : ((x.val + 5 - s) % 5 + s) % 5 = x.val := by omega
  have e3 : ((x.val + s) % 5 + 5 - s) % 5 = x.val := by omega
  have e4 : ((x.val + s) % 5 + s) % 5 = (x.val + (2 * s) % 5) % 5 := by omega
  have hf1 : (⟨((x.val + 5 - s) % 5 + 5 - s) % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5) =
      ⟨(x.val + 5 - (2 * s) % 5) % 5, Nat.mod_lt _ (by decide)⟩ := Fin.ext e1
  have hf2 : (⟨((x.val + 5 - s) % 5 + s) % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5) = x := Fin.ext e2
  have hf3 : (⟨((x.val + s) % 5 + 5 - s) % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5) = x := Fin.ext e3
  have hf4 : (⟨((x.val + s) % 5 + s) % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5) =
      ⟨(x.val + (2 * s) % 5) % 5, Nat.mod_lt _ (by decide)⟩ := Fin.ext e4
  rw [hf1, hf2, hf3, hf4]
  let a0 := c x
  let a1 := c ⟨(x.val + 5 - s) % 5, Nat.mod_lt _ (by decide)⟩
  let a2 := rotl64 (c ⟨(x.val + s) % 5, Nat.mod_lt _ (by decide)⟩) r
  let a3 := c ⟨(x.val + 5 - (2 * s) % 5) % 5, Nat.mod_lt _ (by decide)⟩
  let a4 := rotl64 (c x) r
  let a5 := rotl64 (c ⟨(x.val + (2 * s) % 5) % 5, Nat.mod_lt _ (by decide)⟩) (r + r)
  change (a0 ^^^ a1 ^^^ a2) ^^^ (a1 ^^^ a3 ^^^ a4) ^^^ (a2 ^^^ a4 ^^^ a5) = a0 ^^^ a3 ^^^ a5
  apply ui64_ext_bits; intro i hi
  simp only [UInt64.toBitVec_xor, BitVec.getElem_xor]
  cases a0.toBitVec[i] <;> cases a1.toBitVec[i] <;> cases a2.toBitVec[i] <;>
    cases a3.toBitVec[i] <;> cases a4.toBitVec[i] <;> cases a5.toBitVec[i] <;> rfl

private theorem colStep_32_sq (c : Fin 5 → UInt64) :
    colStep 2 32 (colStep 2 32 c) = colP c := by
  funext x
  have hx := x.isLt
  unfold colStep colP
  rw [rotl64_xor, rotl64_xor, rotl64_32_32]
  have hf1 : (⟨((x.val + 5 - 2) % 5 + 5 - 2) % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5) =
      ⟨(x.val + 1) % 5, Nat.mod_lt _ (by decide)⟩ :=
    Fin.ext (show ((x.val + 5 - 2) % 5 + 5 - 2) % 5 = (x.val + 1) % 5 by omega)
  have hf2 : (⟨((x.val + 5 - 2) % 5 + 2) % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5) = x :=
    Fin.ext (show ((x.val + 5 - 2) % 5 + 2) % 5 = x.val by omega)
  have hf3 : (⟨((x.val + 2) % 5 + 5 - 2) % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5) = x :=
    Fin.ext (show ((x.val + 2) % 5 + 5 - 2) % 5 = x.val by omega)
  have hf4 : (⟨((x.val + 2) % 5 + 2) % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5) =
      ⟨(x.val + 4) % 5, Nat.mod_lt _ (by decide)⟩ :=
    Fin.ext (show ((x.val + 2) % 5 + 2) % 5 = (x.val + 4) % 5 by omega)
  rw [hf1, hf2, hf3, hf4]
  let a0 := c x
  let a1 := c ⟨(x.val + 5 - 2) % 5, Nat.mod_lt _ (by decide)⟩
  let a2 := rotl64 (c ⟨(x.val + 2) % 5, Nat.mod_lt _ (by decide)⟩) 32
  let a3 := c ⟨(x.val + 1) % 5, Nat.mod_lt _ (by decide)⟩
  let a4 := rotl64 (c x) 32
  let a5 := c ⟨(x.val + 4) % 5, Nat.mod_lt _ (by decide)⟩
  change (a0 ^^^ a1 ^^^ a2) ^^^ (a1 ^^^ a3 ^^^ a4) ^^^ (a2 ^^^ a4 ^^^ a5) = a0 ^^^ a3 ^^^ a5
  apply ui64_ext_bits; intro i hi
  simp only [UInt64.toBitVec_xor, BitVec.getElem_xor]
  cases a0.toBitVec[i] <;> cases a1.toBitVec[i] <;> cases a2.toBitVec[i] <;>
    cases a3.toBitVec[i] <;> cases a4.toBitVec[i] <;> cases a5.toBitVec[i] <;> rfl

private theorem colP2_colP (c : Fin 5 → UInt64) : colP2 (colP c) = c := by
  funext x
  have hx := x.isLt
  unfold colP2 colP
  have hf1 : (⟨((x.val + 2) % 5 + 1) % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5) =
      ⟨(x.val + 3) % 5, Nat.mod_lt _ (by decide)⟩ :=
    Fin.ext (show ((x.val + 2) % 5 + 1) % 5 = (x.val + 3) % 5 by omega)
  have hf2 : (⟨((x.val + 2) % 5 + 4) % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5) =
      ⟨(x.val + 1) % 5, Nat.mod_lt _ (by decide)⟩ :=
    Fin.ext (show ((x.val + 2) % 5 + 4) % 5 = (x.val + 1) % 5 by omega)
  have hf3 : (⟨((x.val + 3) % 5 + 1) % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5) =
      ⟨(x.val + 4) % 5, Nat.mod_lt _ (by decide)⟩ :=
    Fin.ext (show ((x.val + 3) % 5 + 1) % 5 = (x.val + 4) % 5 by omega)
  have hf4 : (⟨((x.val + 3) % 5 + 4) % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5) =
      ⟨(x.val + 2) % 5, Nat.mod_lt _ (by decide)⟩ :=
    Fin.ext (show ((x.val + 3) % 5 + 4) % 5 = (x.val + 2) % 5 by omega)
  rw [hf1, hf2, hf3, hf4]
  let a0 := c x
  let a1 := c ⟨(x.val + 1) % 5, Nat.mod_lt _ (by decide)⟩
  let a2 := c ⟨(x.val + 2) % 5, Nat.mod_lt _ (by decide)⟩
  let a3 := c ⟨(x.val + 3) % 5, Nat.mod_lt _ (by decide)⟩
  let a4 := c ⟨(x.val + 4) % 5, Nat.mod_lt _ (by decide)⟩
  change (a0 ^^^ a1 ^^^ a4) ^^^ (a2 ^^^ a3 ^^^ a1) ^^^ (a3 ^^^ a4 ^^^ a2) = a0
  apply ui64_ext_bits; intro i hi
  simp only [UInt64.toBitVec_xor, BitVec.getElem_xor]
  cases a0.toBitVec[i] <;> cases a1.toBitVec[i] <;> cases a2.toBitVec[i] <;>
    cases a3.toBitVec[i] <;> cases a4.toBitVec[i] <;> rfl

private theorem colMInv_colM (c : Fin 5 → UInt64) : colMInv (colStep 1 1 c) = c := by
  unfold colMInv
  rw [colStep_sq 1 (by decide) 1 (by decide) c,
      show (2 * 1) % 5 = 2 from rfl, show (1 : UInt64) + 1 = 2 from rfl,
      colStep_sq 2 (by decide) 2 (by decide) c,
      show (2 * 2) % 5 = 4 from rfl, show (2 : UInt64) + 2 = 4 from rfl,
      colStep_sq 4 (by decide) 4 (by decide) c,
      show (2 * 4) % 5 = 3 from rfl, show (4 : UInt64) + 4 = 8 from rfl,
      colStep_sq 3 (by decide) 8 (by decide) c,
      show (2 * 3) % 5 = 1 from rfl, show (8 : UInt64) + 8 = 16 from rfl,
      colStep_sq 1 (by decide) 16 (by decide) c,
      show (2 * 1) % 5 = 2 from rfl, show (16 : UInt64) + 16 = 32 from rfl,
      colStep_32_sq c, colP2_colP c]

private theorem colStep_comm (s1 s2 : Nat) (hs1 : s1 < 5) (hs2 : s2 < 5) (r1 r2 : UInt64)
    (c : Fin 5 → UInt64) :
    colStep s1 r1 (colStep s2 r2 c) = colStep s2 r2 (colStep s1 r1 c) := by
  funext x
  have hx := x.isLt
  unfold colStep
  rw [rotl64_xor, rotl64_xor, rotl64_xor, rotl64_xor]
  have hrot_comm : ∀ y : UInt64, rotl64 (rotl64 y r2) r1 = rotl64 (rotl64 y r1) r2 := by
    intro y
    apply ui64_ext_bits; intro i hi
    simp only [rotl64_getElem]
    have hidx : ((i + (64 - r1.toNat % 64)) % 64 + (64 - r2.toNat % 64)) % 64 =
        ((i + (64 - r2.toNat % 64)) % 64 + (64 - r1.toNat % 64)) % 64 := by
      rw [Nat.mod_add_mod, Nat.mod_add_mod]; congr 1; omega
    exact bv_getElem_congr y.toBitVec (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) hidx
  have hf1 : (⟨((x.val + 5 - s1) % 5 + 5 - s2) % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5) =
      ⟨((x.val + 5 - s2) % 5 + 5 - s1) % 5, Nat.mod_lt _ (by decide)⟩ :=
    Fin.ext (show ((x.val + 5 - s1) % 5 + 5 - s2) % 5 = ((x.val + 5 - s2) % 5 + 5 - s1) % 5 by omega)
  have hf2 : (⟨((x.val + 5 - s1) % 5 + s2) % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5) =
      ⟨((x.val + s2) % 5 + 5 - s1) % 5, Nat.mod_lt _ (by decide)⟩ :=
    Fin.ext (show ((x.val + 5 - s1) % 5 + s2) % 5 = ((x.val + s2) % 5 + 5 - s1) % 5 by omega)
  have hf3 : (⟨((x.val + s1) % 5 + 5 - s2) % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5) =
      ⟨((x.val + 5 - s2) % 5 + s1) % 5, Nat.mod_lt _ (by decide)⟩ :=
    Fin.ext (show ((x.val + s1) % 5 + 5 - s2) % 5 = ((x.val + 5 - s2) % 5 + s1) % 5 by omega)
  have hf4 : (⟨((x.val + s1) % 5 + s2) % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5) =
      ⟨((x.val + s2) % 5 + s1) % 5, Nat.mod_lt _ (by decide)⟩ :=
    Fin.ext (show ((x.val + s1) % 5 + s2) % 5 = ((x.val + s2) % 5 + s1) % 5 by omega)
  rw [hf1, hf2, hf3, hf4, hrot_comm]
  let w0 := c x
  let w1 := c ⟨(x.val + 5 - s2) % 5, Nat.mod_lt _ (by decide)⟩
  let w2 := rotl64 (c ⟨(x.val + s2) % 5, Nat.mod_lt _ (by decide)⟩) r2
  let w3 := c ⟨(x.val + 5 - s1) % 5, Nat.mod_lt _ (by decide)⟩
  let w4 := c ⟨((x.val + 5 - s2) % 5 + 5 - s1) % 5, Nat.mod_lt _ (by decide)⟩
  let w5 := rotl64 (c ⟨((x.val + s2) % 5 + 5 - s1) % 5, Nat.mod_lt _ (by decide)⟩) r2
  let w6 := rotl64 (c ⟨(x.val + s1) % 5, Nat.mod_lt _ (by decide)⟩) r1
  let w7 := rotl64 (c ⟨((x.val + 5 - s2) % 5 + s1) % 5, Nat.mod_lt _ (by decide)⟩) r1
  let w8 := rotl64 (rotl64 (c ⟨((x.val + s2) % 5 + s1) % 5, Nat.mod_lt _ (by decide)⟩) r1) r2
  change (w0 ^^^ w1 ^^^ w2) ^^^ (w3 ^^^ w4 ^^^ w5) ^^^ (w6 ^^^ w7 ^^^ w8) =
         (w0 ^^^ w3 ^^^ w6) ^^^ (w1 ^^^ w4 ^^^ w7) ^^^ (w2 ^^^ w5 ^^^ w8)
  apply ui64_ext_bits; intro i hi
  simp only [UInt64.toBitVec_xor, BitVec.getElem_xor]
  cases w0.toBitVec[i] <;> cases w1.toBitVec[i] <;> cases w2.toBitVec[i] <;>
    cases w3.toBitVec[i] <;> cases w4.toBitVec[i] <;> cases w5.toBitVec[i] <;>
    cases w6.toBitVec[i] <;> cases w7.toBitVec[i] <;> cases w8.toBitVec[i] <;> rfl

private theorem colStep_colP2_comm (s : Nat) (hs : s < 5) (r : UInt64) (c : Fin 5 → UInt64) :
    colStep s r (colP2 c) = colP2 (colStep s r c) := by
  funext x
  have hx := x.isLt
  unfold colStep colP2
  rw [rotl64_xor, rotl64_xor]
  have hf1 : (⟨((x.val + 5 - s) % 5 + 2) % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5) =
      ⟨((x.val + 2) % 5 + 5 - s) % 5, Nat.mod_lt _ (by decide)⟩ :=
    Fin.ext (show ((x.val + 5 - s) % 5 + 2) % 5 = ((x.val + 2) % 5 + 5 - s) % 5 by omega)
  have hf2 : (⟨((x.val + 5 - s) % 5 + 3) % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5) =
      ⟨((x.val + 3) % 5 + 5 - s) % 5, Nat.mod_lt _ (by decide)⟩ :=
    Fin.ext (show ((x.val + 5 - s) % 5 + 3) % 5 = ((x.val + 3) % 5 + 5 - s) % 5 by omega)
  have hf3 : (⟨((x.val + s) % 5 + 2) % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5) =
      ⟨((x.val + 2) % 5 + s) % 5, Nat.mod_lt _ (by decide)⟩ :=
    Fin.ext (show ((x.val + s) % 5 + 2) % 5 = ((x.val + 2) % 5 + s) % 5 by omega)
  have hf4 : (⟨((x.val + s) % 5 + 3) % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5) =
      ⟨((x.val + 3) % 5 + s) % 5, Nat.mod_lt _ (by decide)⟩ :=
    Fin.ext (show ((x.val + s) % 5 + 3) % 5 = ((x.val + 3) % 5 + s) % 5 by omega)
  rw [hf1, hf2, hf3, hf4]
  let w0 := c x
  let w1 := c ⟨(x.val + 2) % 5, Nat.mod_lt _ (by decide)⟩
  let w2 := c ⟨(x.val + 3) % 5, Nat.mod_lt _ (by decide)⟩
  let w3 := c ⟨(x.val + 5 - s) % 5, Nat.mod_lt _ (by decide)⟩
  let w4 := c ⟨((x.val + 2) % 5 + 5 - s) % 5, Nat.mod_lt _ (by decide)⟩
  let w5 := c ⟨((x.val + 3) % 5 + 5 - s) % 5, Nat.mod_lt _ (by decide)⟩
  let w6 := rotl64 (c ⟨(x.val + s) % 5, Nat.mod_lt _ (by decide)⟩) r
  let w7 := rotl64 (c ⟨((x.val + 2) % 5 + s) % 5, Nat.mod_lt _ (by decide)⟩) r
  let w8 := rotl64 (c ⟨((x.val + 3) % 5 + s) % 5, Nat.mod_lt _ (by decide)⟩) r
  change (w0 ^^^ w1 ^^^ w2) ^^^ (w3 ^^^ w4 ^^^ w5) ^^^ (w6 ^^^ w7 ^^^ w8) =
         (w0 ^^^ w3 ^^^ w6) ^^^ (w1 ^^^ w4 ^^^ w7) ^^^ (w2 ^^^ w5 ^^^ w8)
  apply ui64_ext_bits; intro i hi
  simp only [UInt64.toBitVec_xor, BitVec.getElem_xor]
  cases w0.toBitVec[i] <;> cases w1.toBitVec[i] <;> cases w2.toBitVec[i] <;>
    cases w3.toBitVec[i] <;> cases w4.toBitVec[i] <;> cases w5.toBitVec[i] <;>
    cases w6.toBitVec[i] <;> cases w7.toBitVec[i] <;> cases w8.toBitVec[i] <;> rfl

private theorem colM_colMInv (c : Fin 5 → UInt64) : colStep 1 1 (colMInv c) = c := by
  unfold colMInv
  rw [colStep_colP2_comm 1 (by decide) 1,
      colStep_comm 1 2 (by decide) (by decide) 1 32,
      colStep_comm 1 1 (by decide) (by decide) 1 16,
      colStep_comm 1 3 (by decide) (by decide) 1 8,
      colStep_comm 1 4 (by decide) (by decide) 1 4,
      colStep_comm 1 2 (by decide) (by decide) 1 2]
  exact colMInv_colM c

def keccakTheta (st : Array UInt64) : Array UInt64 :=
  let g (i : Nat) := st.getD i 0
  let bc0 := g 0 ^^^ g 5 ^^^ g 10 ^^^ g 15 ^^^ g 20
  let bc1 := g 1 ^^^ g 6 ^^^ g 11 ^^^ g 16 ^^^ g 21
  let bc2 := g 2 ^^^ g 7 ^^^ g 12 ^^^ g 17 ^^^ g 22
  let bc3 := g 3 ^^^ g 8 ^^^ g 13 ^^^ g 18 ^^^ g 23
  let bc4 := g 4 ^^^ g 9 ^^^ g 14 ^^^ g 19 ^^^ g 24
  let t0 := bc4 ^^^ rotl64 bc1 1
  let t1 := bc0 ^^^ rotl64 bc2 1
  let t2 := bc1 ^^^ rotl64 bc3 1
  let t3 := bc2 ^^^ rotl64 bc4 1
  let t4 := bc3 ^^^ rotl64 bc0 1
  #[g 0 ^^^ t0, g 1 ^^^ t1, g 2 ^^^ t2, g 3 ^^^ t3, g 4 ^^^ t4,
    g 5 ^^^ t0, g 6 ^^^ t1, g 7 ^^^ t2, g 8 ^^^ t3, g 9 ^^^ t4,
    g 10 ^^^ t0, g 11 ^^^ t1, g 12 ^^^ t2, g 13 ^^^ t3, g 14 ^^^ t4,
    g 15 ^^^ t0, g 16 ^^^ t1, g 17 ^^^ t2, g 18 ^^^ t3, g 19 ^^^ t4,
    g 20 ^^^ t0, g 21 ^^^ t1, g 22 ^^^ t2, g 23 ^^^ t3, g 24 ^^^ t4]

def keccakThetaInv (st : Array UInt64) : Array UInt64 :=
  let g (i : Nat) := st.getD i 0
  let c' : Fin 5 → UInt64 := fun x =>
    g x.val ^^^ g (x.val + 5) ^^^ g (x.val + 10) ^^^ g (x.val + 15) ^^^ g (x.val + 20)
  let c := colMInv c'
  let t0 := c ⟨4, by decide⟩ ^^^ rotl64 (c ⟨1, by decide⟩) 1
  let t1 := c ⟨0, by decide⟩ ^^^ rotl64 (c ⟨2, by decide⟩) 1
  let t2 := c ⟨1, by decide⟩ ^^^ rotl64 (c ⟨3, by decide⟩) 1
  let t3 := c ⟨2, by decide⟩ ^^^ rotl64 (c ⟨4, by decide⟩) 1
  let t4 := c ⟨3, by decide⟩ ^^^ rotl64 (c ⟨0, by decide⟩) 1
  #[g 0 ^^^ t0, g 1 ^^^ t1, g 2 ^^^ t2, g 3 ^^^ t3, g 4 ^^^ t4,
    g 5 ^^^ t0, g 6 ^^^ t1, g 7 ^^^ t2, g 8 ^^^ t3, g 9 ^^^ t4,
    g 10 ^^^ t0, g 11 ^^^ t1, g 12 ^^^ t2, g 13 ^^^ t3, g 14 ^^^ t4,
    g 15 ^^^ t0, g 16 ^^^ t1, g 17 ^^^ t2, g 18 ^^^ t3, g 19 ^^^ t4,
    g 20 ^^^ t0, g 21 ^^^ t1, g 22 ^^^ t2, g 23 ^^^ t3, g 24 ^^^ t4]

def keccakPiRho (st : Array UInt64) : Array UInt64 :=
  let a (i : Nat) := st.getD i 0
  let r0 := a 0
  let r10 := rotl64 (a 1) 1
  let r7 := rotl64 (a 10) 3
  let r11 := rotl64 (a 7) 6
  let r17 := rotl64 (a 11) 10
  let r18 := rotl64 (a 17) 15
  let r3 := rotl64 (a 18) 21
  let r5 := rotl64 (a 3) 28
  let r16 := rotl64 (a 5) 36
  let r8 := rotl64 (a 16) 45
  let r21 := rotl64 (a 8) 55
  let r24 := rotl64 (a 21) 2
  let r4 := rotl64 (a 24) 14
  let r15 := rotl64 (a 4) 27
  let r23 := rotl64 (a 15) 41
  let r19 := rotl64 (a 23) 56
  let r13 := rotl64 (a 19) 8
  let r12 := rotl64 (a 13) 25
  let r2 := rotl64 (a 12) 43
  let r20 := rotl64 (a 2) 62
  let r14 := rotl64 (a 20) 18
  let r22 := rotl64 (a 14) 39
  let r9 := rotl64 (a 22) 61
  let r6 := rotl64 (a 9) 20
  let r1 := rotl64 (a 6) 44
  #[r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16, r17, r18, r19, r20, r21, r22, r23, r24]

def keccakPiRhoInv (st : Array UInt64) : Array UInt64 :=
  let r (i : Nat) := st.getD i 0
  #[r 0, rotr64 (r 10) 1, rotr64 (r 20) 62, rotr64 (r 5) 28, rotr64 (r 15) 27,
    rotr64 (r 16) 36, rotr64 (r 1) 44, rotr64 (r 11) 6, rotr64 (r 21) 55, rotr64 (r 6) 20,
    rotr64 (r 7) 3, rotr64 (r 17) 10, rotr64 (r 2) 43, rotr64 (r 12) 25, rotr64 (r 22) 39,
    rotr64 (r 23) 41, rotr64 (r 8) 45, rotr64 (r 18) 15, rotr64 (r 3) 21, rotr64 (r 13) 8,
    rotr64 (r 14) 18, rotr64 (r 24) 2, rotr64 (r 9) 61, rotr64 (r 19) 56, rotr64 (r 4) 14]

def keccakChi (st : Array UInt64) : Array UInt64 :=
  let r (i : Nat) := st.getD i 0
  #[r 0 ^^^ (~~~r 1 &&& r 2), r 1 ^^^ (~~~r 2 &&& r 3), r 2 ^^^ (~~~r 3 &&& r 4), r 3 ^^^ (~~~r 4 &&& r 0), r 4 ^^^ (~~~r 0 &&& r 1),
    r 5 ^^^ (~~~r 6 &&& r 7), r 6 ^^^ (~~~r 7 &&& r 8), r 7 ^^^ (~~~r 8 &&& r 9), r 8 ^^^ (~~~r 9 &&& r 5), r 9 ^^^ (~~~r 5 &&& r 6),
    r 10 ^^^ (~~~r 11 &&& r 12), r 11 ^^^ (~~~r 12 &&& r 13), r 12 ^^^ (~~~r 13 &&& r 14), r 13 ^^^ (~~~r 14 &&& r 10), r 14 ^^^ (~~~r 10 &&& r 11),
    r 15 ^^^ (~~~r 16 &&& r 17), r 16 ^^^ (~~~r 17 &&& r 18), r 17 ^^^ (~~~r 18 &&& r 19), r 18 ^^^ (~~~r 19 &&& r 15), r 19 ^^^ (~~~r 15 &&& r 16),
    r 20 ^^^ (~~~r 21 &&& r 22), r 21 ^^^ (~~~r 22 &&& r 23), r 22 ^^^ (~~~r 23 &&& r 24), r 23 ^^^ (~~~r 24 &&& r 20), r 24 ^^^ (~~~r 20 &&& r 21)]

def keccakChiInv (st : Array UInt64) : Array UInt64 :=
  keccakChi (keccakChi (keccakChi st))

def keccakIota (rc : UInt64) (st : Array UInt64) : Array UInt64 :=
  st.setIfInBounds 0 (st.getD 0 0 ^^^ rc)

def keccakRoundInv (st : Array UInt64) (rc : UInt64) : Array UInt64 :=
  keccakThetaInv (keccakPiRhoInv (keccakChiInv (keccakIota rc st)))

def keccakFInv (st : Array UInt64) : Array UInt64 :=
  RNDC.toList.reverse.foldl keccakRoundInv st

private theorem array25_ext (a b : Array UInt64) (ha : a.size = 25) (hb : b.size = 25)
    (h : ∀ i : Fin 25, a.getD i.val 0 = b.getD i.val 0) : a = b := by
  apply Array.ext
  · rw [ha, hb]
  · intro i hi1 hi2
    have hget := h ⟨i, by omega⟩
    simp only [Array.getD, hi1, hi2, ↓reduceDIte] at hget
    exact hget

theorem keccakRound_decompose (st : Array UInt64) (rc : UInt64) :
    keccakRound st rc = keccakIota rc (keccakChi (keccakPiRho (keccakTheta st))) := rfl

private def chiStepB (b : Bool × Bool × Bool × Bool × Bool) : Bool × Bool × Bool × Bool × Bool :=
  let (x0, x1, x2, x3, x4) := b
  (x0 ^^ (!x1 && x2), x1 ^^ (!x2 && x3), x2 ^^ (!x3 && x4), x3 ^^ (!x4 && x0), x4 ^^ (!x0 && x1))

private theorem chiStepB4 (a0 a1 a2 a3 a4 : Bool) :
    chiStepB (chiStepB (chiStepB (chiStepB (a0, a1, a2, a3, a4)))) = (a0, a1, a2, a3, a4) := by
  cases a0 <;> cases a1 <;> cases a2 <;> cases a3 <;> cases a4 <;> rfl

private def chiRowW (a : UInt64 × UInt64 × UInt64 × UInt64 × UInt64) :
    UInt64 × UInt64 × UInt64 × UInt64 × UInt64 :=
  let (a0, a1, a2, a3, a4) := a
  (a0 ^^^ (~~~a1 &&& a2), a1 ^^^ (~~~a2 &&& a3), a2 ^^^ (~~~a3 &&& a4),
   a3 ^^^ (~~~a4 &&& a0), a4 ^^^ (~~~a0 &&& a1))

private theorem chiRowW_bit (a : UInt64 × UInt64 × UInt64 × UInt64 × UInt64) (i : Nat) (hi : i < 64) :
    let b := chiRowW a
    (b.1.toBitVec[i], b.2.1.toBitVec[i], b.2.2.1.toBitVec[i], b.2.2.2.1.toBitVec[i], b.2.2.2.2.toBitVec[i]) =
    chiStepB (a.1.toBitVec[i], a.2.1.toBitVec[i], a.2.2.1.toBitVec[i], a.2.2.2.1.toBitVec[i], a.2.2.2.2.toBitVec[i]) := by
  simp only [chiRowW, chiStepB, UInt64.toBitVec_xor, UInt64.toBitVec_and, UInt64.toBitVec_not,
    BitVec.getElem_xor, BitVec.getElem_and, BitVec.getElem_not]

private theorem chiRow4 (a0 a1 a2 a3 a4 : UInt64) :
    chiRowW (chiRowW (chiRowW (chiRowW (a0, a1, a2, a3, a4)))) = (a0, a1, a2, a3, a4) := by
  let a := (a0, a1, a2, a3, a4)
  let b := chiRowW a
  let c := chiRowW b
  let d := chiRowW c
  let e := chiRowW d
  have hbit : ∀ i, (hi : i < 64) →
      (e.1.toBitVec[i], e.2.1.toBitVec[i], e.2.2.1.toBitVec[i], e.2.2.2.1.toBitVec[i], e.2.2.2.2.toBitVec[i]) =
      (a0.toBitVec[i], a1.toBitVec[i], a2.toBitVec[i], a3.toBitVec[i], a4.toBitVec[i]) := by
    intro i hi
    have hb := chiRowW_bit a i hi
    have hc := chiRowW_bit b i hi
    have hd := chiRowW_bit c i hi
    have he := chiRowW_bit d i hi
    change (e.1.toBitVec[i], e.2.1.toBitVec[i], e.2.2.1.toBitVec[i], e.2.2.2.1.toBitVec[i], e.2.2.2.2.toBitVec[i]) = _
    rw [he, hd, hc, hb, chiStepB4]
  have heq : ∀ i, (hi : i < 64) →
      e.1.toBitVec[i] = a0.toBitVec[i] ∧ e.2.1.toBitVec[i] = a1.toBitVec[i] ∧
      e.2.2.1.toBitVec[i] = a2.toBitVec[i] ∧ e.2.2.2.1.toBitVec[i] = a3.toBitVec[i] ∧
      e.2.2.2.2.toBitVec[i] = a4.toBitVec[i] := by
    intro i hi
    have h := hbit i hi
    simpa only [Prod.mk.injEq] using h
  refine Prod.ext (ui64_ext_bits _ _ fun i hi => (heq i hi).1) ?_
  refine Prod.ext (ui64_ext_bits _ _ fun i hi => (heq i hi).2.1) ?_
  refine Prod.ext (ui64_ext_bits _ _ fun i hi => (heq i hi).2.2.1) ?_
  refine Prod.ext (ui64_ext_bits _ _ fun i hi => (heq i hi).2.2.2.1)
                  (ui64_ext_bits _ _ fun i hi => (heq i hi).2.2.2.2)

theorem keccakChiInv_keccakChi (st : Array UInt64) (h : st.size = 25) :
    keccakChiInv (keccakChi st) = st := by
  have r0 := chiRow4 (st.getD 0 0) (st.getD 1 0) (st.getD 2 0) (st.getD 3 0) (st.getD 4 0)
  have r1 := chiRow4 (st.getD 5 0) (st.getD 6 0) (st.getD 7 0) (st.getD 8 0) (st.getD 9 0)
  have r2 := chiRow4 (st.getD 10 0) (st.getD 11 0) (st.getD 12 0) (st.getD 13 0) (st.getD 14 0)
  have r3 := chiRow4 (st.getD 15 0) (st.getD 16 0) (st.getD 17 0) (st.getD 18 0) (st.getD 19 0)
  have r4 := chiRow4 (st.getD 20 0) (st.getD 21 0) (st.getD 22 0) (st.getD 23 0) (st.getD 24 0)
  apply array25_ext _ st rfl h
  intro ⟨i, hi⟩
  match i, hi with
  | 0, _ => exact congrArg Prod.fst r0
  | 1, _ => exact congrArg (fun p => p.2.1) r0
  | 2, _ => exact congrArg (fun p => p.2.2.1) r0
  | 3, _ => exact congrArg (fun p => p.2.2.2.1) r0
  | 4, _ => exact congrArg (fun p => p.2.2.2.2) r0
  | 5, _ => exact congrArg Prod.fst r1
  | 6, _ => exact congrArg (fun p => p.2.1) r1
  | 7, _ => exact congrArg (fun p => p.2.2.1) r1
  | 8, _ => exact congrArg (fun p => p.2.2.2.1) r1
  | 9, _ => exact congrArg (fun p => p.2.2.2.2) r1
  | 10, _ => exact congrArg Prod.fst r2
  | 11, _ => exact congrArg (fun p => p.2.1) r2
  | 12, _ => exact congrArg (fun p => p.2.2.1) r2
  | 13, _ => exact congrArg (fun p => p.2.2.2.1) r2
  | 14, _ => exact congrArg (fun p => p.2.2.2.2) r2
  | 15, _ => exact congrArg Prod.fst r3
  | 16, _ => exact congrArg (fun p => p.2.1) r3
  | 17, _ => exact congrArg (fun p => p.2.2.1) r3
  | 18, _ => exact congrArg (fun p => p.2.2.2.1) r3
  | 19, _ => exact congrArg (fun p => p.2.2.2.2) r3
  | 20, _ => exact congrArg Prod.fst r4
  | 21, _ => exact congrArg (fun p => p.2.1) r4
  | 22, _ => exact congrArg (fun p => p.2.2.1) r4
  | 23, _ => exact congrArg (fun p => p.2.2.2.1) r4
  | 24, _ => exact congrArg (fun p => p.2.2.2.2) r4
  | _ + 25, h => omega

theorem keccakChi_keccakChiInv (st : Array UInt64) (h : st.size = 25) :
    keccakChi (keccakChiInv st) = st :=
  keccakChiInv_keccakChi st h

private theorem array_getD_lt (a : Array UInt64) (i : Nat) (h : i < a.size) :
    a.getD i 0 = a[i] := by
  simp [Array.getD, h]

theorem keccakIota_involutive (rc : UInt64) (st : Array UInt64) (h : st.size = 25) :
    keccakIota rc (keccakIota rc st) = st := by
  apply array25_ext _ st (by simp [keccakIota, h]) h
  intro ⟨i, hi⟩
  unfold keccakIota
  have hlt : i < st.size := by omega
  have h0lt : 0 < st.size := by omega
  have hsz1 : (st.setIfInBounds 0 (st.getD 0 0 ^^^ rc)).size = 25 := by
    rw [Array.size_setIfInBounds, h]
  have hsz2 : ((st.setIfInBounds 0 (st.getD 0 0 ^^^ rc)).setIfInBounds 0
      ((st.setIfInBounds 0 (st.getD 0 0 ^^^ rc)).getD 0 0 ^^^ rc)).size = 25 := by
    rw [Array.size_setIfInBounds, hsz1]
  rw [array_getD_lt _ _ (by omega : i < _), array_getD_lt _ _ hlt]
  by_cases hi0 : i = 0
  · subst hi0
    have h0lt1 : 0 < (st.setIfInBounds 0 (st.getD 0 0 ^^^ rc)).size := by omega
    have h0lt2 : 0 < ((st.setIfInBounds 0 (st.getD 0 0 ^^^ rc)).setIfInBounds 0
        ((st.setIfInBounds 0 (st.getD 0 0 ^^^ rc)).getD 0 0 ^^^ rc)).size := by omega
    rw [Array.getElem_setIfInBounds_self (h := h0lt2),
        array_getD_lt _ _ h0lt1,
        Array.getElem_setIfInBounds_self (h := h0lt1),
        array_getD_lt _ _ h0lt,
        xor_cancel_right]
  · have hne : 0 ≠ i := Ne.symm hi0
    rw [Array.getElem_setIfInBounds_ne (by omega) hne,
        Array.getElem_setIfInBounds_ne hlt hne]

theorem keccakPiRhoInv_keccakPiRho (st : Array UInt64) (h : st.size = 25) :
    keccakPiRhoInv (keccakPiRho st) = st := by
  apply array25_ext _ st rfl h
  intro ⟨i, hi⟩
  match i, hi with
  | 0, _ => rfl
  | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ | 10, _ | 11, _ | 12, _
  | 13, _ | 14, _ | 15, _ | 16, _ | 17, _ | 18, _ | 19, _ | 20, _ | 21, _ | 22, _ | 23, _ | 24, _ =>
    exact rotr64_rotl64 _ _
  | _ + 25, h => omega

theorem keccakPiRho_keccakPiRhoInv (st : Array UInt64) (h : st.size = 25) :
    keccakPiRho (keccakPiRhoInv st) = st := by
  apply array25_ext _ st rfl h
  intro ⟨i, hi⟩
  match i, hi with
  | 0, _ => rfl
  | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ | 10, _ | 11, _ | 12, _
  | 13, _ | 14, _ | 15, _ | 16, _ | 17, _ | 18, _ | 19, _ | 20, _ | 21, _ | 22, _ | 23, _ | 24, _ =>
    exact rotl64_rotr64 _ _
  | _ + 25, h => omega

theorem keccakThetaInv_keccakTheta (st : Array UInt64) (h : st.size = 25) :
    keccakThetaInv (keccakTheta st) = st := by
  let g (i : Nat) := st.getD i 0
  let c : Fin 5 → UInt64 := fun x =>
    g x.val ^^^ g (x.val + 5) ^^^ g (x.val + 10) ^^^ g (x.val + 15) ^^^ g (x.val + 20)
  have hcol : (fun x : Fin 5 =>
      (keccakTheta st).getD x.val 0 ^^^ (keccakTheta st).getD (x.val + 5) 0 ^^^
      (keccakTheta st).getD (x.val + 10) 0 ^^^ (keccakTheta st).getD (x.val + 15) 0 ^^^
      (keccakTheta st).getD (x.val + 20) 0) = colStep 1 1 c := by
    funext ⟨x, hx⟩
    match x, hx with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ =>
      dsimp only [colStep, c, g]
      exact (xor5_dist _ _ _ _ _ _).trans (UInt64.xor_assoc _ _ _).symm
    | _ + 5, h => omega
  have hc_inv : colMInv (fun x : Fin 5 =>
      (keccakTheta st).getD x.val 0 ^^^ (keccakTheta st).getD (x.val + 5) 0 ^^^
      (keccakTheta st).getD (x.val + 10) 0 ^^^ (keccakTheta st).getD (x.val + 15) 0 ^^^
      (keccakTheta st).getD (x.val + 20) 0) = c := by
    rw [hcol, colMInv_colM c]
  apply array25_ext _ st rfl h
  intro ⟨i, hi⟩
  match i, hi with
  | 0, _ | 5, _ | 10, _ | 15, _ | 20, _ =>
    change (keccakTheta st).getD _ 0 ^^^ (colMInv _ ⟨4, by decide⟩ ^^^ rotl64 (colMInv _ ⟨1, by decide⟩) 1) = st.getD _ 0
    rw [hc_inv]
    exact xor_cancel_right _ _
  | 1, _ | 6, _ | 11, _ | 16, _ | 21, _ =>
    change (keccakTheta st).getD _ 0 ^^^ (colMInv _ ⟨0, by decide⟩ ^^^ rotl64 (colMInv _ ⟨2, by decide⟩) 1) = st.getD _ 0
    rw [hc_inv]
    exact xor_cancel_right _ _
  | 2, _ | 7, _ | 12, _ | 17, _ | 22, _ =>
    change (keccakTheta st).getD _ 0 ^^^ (colMInv _ ⟨1, by decide⟩ ^^^ rotl64 (colMInv _ ⟨3, by decide⟩) 1) = st.getD _ 0
    rw [hc_inv]
    exact xor_cancel_right _ _
  | 3, _ | 8, _ | 13, _ | 18, _ | 23, _ =>
    change (keccakTheta st).getD _ 0 ^^^ (colMInv _ ⟨2, by decide⟩ ^^^ rotl64 (colMInv _ ⟨4, by decide⟩) 1) = st.getD _ 0
    rw [hc_inv]
    exact xor_cancel_right _ _
  | 4, _ | 9, _ | 14, _ | 19, _ | 24, _ =>
    change (keccakTheta st).getD _ 0 ^^^ (colMInv _ ⟨3, by decide⟩ ^^^ rotl64 (colMInv _ ⟨0, by decide⟩) 1) = st.getD _ 0
    rw [hc_inv]
    exact xor_cancel_right _ _
  | _ + 25, h => omega

theorem keccakTheta_keccakThetaInv (st : Array UInt64) (h : st.size = 25) :
    keccakTheta (keccakThetaInv st) = st := by
  let g (i : Nat) := st.getD i 0
  let c' : Fin 5 → UInt64 := fun x =>
    g x.val ^^^ g (x.val + 5) ^^^ g (x.val + 10) ^^^ g (x.val + 15) ^^^ g (x.val + 20)
  let c := colMInv c'
  have hcol_k : ∀ x : Fin 5,
      (keccakThetaInv st).getD x.val 0 ^^^ (keccakThetaInv st).getD (x.val + 5) 0 ^^^
      (keccakThetaInv st).getD (x.val + 10) 0 ^^^ (keccakThetaInv st).getD (x.val + 15) 0 ^^^
      (keccakThetaInv st).getD (x.val + 20) 0 = c x := by
    intro ⟨x, hx⟩
    have hinv : colStep 1 1 c ⟨x, hx⟩ = c' ⟨x, hx⟩ := congrFun (colM_colMInv c') ⟨x, hx⟩
    have hstep : c' ⟨x, hx⟩ ^^^
        (c ⟨(x + 4) % 5, Nat.mod_lt _ (by decide)⟩ ^^^ rotl64 (c ⟨(x + 1) % 5, Nat.mod_lt _ (by decide)⟩) 1) =
        c ⟨x, hx⟩ := by
      rw [← hinv]
      unfold colStep
      have e4 : (x + 5 - 1) % 5 = (x + 4) % 5 := by omega
      have hf : (⟨(x + 5 - 1) % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5) =
          ⟨(x + 4) % 5, Nat.mod_lt _ (by decide)⟩ := Fin.ext e4
      rw [hf]
      let a0 := c ⟨x, hx⟩
      let a1 := c ⟨(x + 4) % 5, Nat.mod_lt _ (by decide)⟩
      let a2 := rotl64 (c ⟨(x + 1) % 5, Nat.mod_lt _ (by decide)⟩) 1
      change (a0 ^^^ a1 ^^^ a2) ^^^ (a1 ^^^ a2) = a0
      apply ui64_ext_bits; intro i hi
      simp only [UInt64.toBitVec_xor, BitVec.getElem_xor]
      cases a0.toBitVec[i] <;> cases a1.toBitVec[i] <;> cases a2.toBitVec[i] <;> rfl
    match x, hx with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ =>
      exact (xor5_dist _ _ _ _ _ _).trans hstep
    | _ + 5, h => omega
  have h0 := hcol_k ⟨0, by decide⟩
  have h1 := hcol_k ⟨1, by decide⟩
  have h2 := hcol_k ⟨2, by decide⟩
  have h3 := hcol_k ⟨3, by decide⟩
  have h4 := hcol_k ⟨4, by decide⟩
  apply array25_ext _ st rfl h
  intro ⟨i, hi⟩
  match i, hi with
  | 0, _ | 5, _ | 10, _ | 15, _ | 20, _ =>
    change (keccakThetaInv st).getD _ 0 ^^^ (_ ^^^ rotl64 _ 1) = st.getD _ 0
    rw [h4, h1]
    exact xor_cancel_right _ _
  | 1, _ | 6, _ | 11, _ | 16, _ | 21, _ =>
    change (keccakThetaInv st).getD _ 0 ^^^ (_ ^^^ rotl64 _ 1) = st.getD _ 0
    rw [h0, h2]
    exact xor_cancel_right _ _
  | 2, _ | 7, _ | 12, _ | 17, _ | 22, _ =>
    change (keccakThetaInv st).getD _ 0 ^^^ (_ ^^^ rotl64 _ 1) = st.getD _ 0
    rw [h1, h3]
    exact xor_cancel_right _ _
  | 3, _ | 8, _ | 13, _ | 18, _ | 23, _ =>
    change (keccakThetaInv st).getD _ 0 ^^^ (_ ^^^ rotl64 _ 1) = st.getD _ 0
    rw [h2, h4]
    exact xor_cancel_right _ _
  | 4, _ | 9, _ | 14, _ | 19, _ | 24, _ =>
    change (keccakThetaInv st).getD _ 0 ^^^ (_ ^^^ rotl64 _ 1) = st.getD _ 0
    rw [h3, h0]
    exact xor_cancel_right _ _
  | _ + 25, h => omega

theorem keccakRoundInv_keccakRound (st : Array UInt64) (rc : UInt64) (h : st.size = 25) :
    keccakRoundInv (keccakRound st rc) rc = st := by
  rw [keccakRound_decompose]
  unfold keccakRoundInv
  rw [keccakIota_involutive rc _ rfl,
      keccakChiInv_keccakChi _ rfl,
      keccakPiRhoInv_keccakPiRho _ rfl,
      keccakThetaInv_keccakTheta st h]

theorem keccakRound_keccakRoundInv (st : Array UInt64) (rc : UInt64) (h : st.size = 25) :
    keccakRound (keccakRoundInv st rc) rc = st := by
  rw [keccakRound_decompose]
  unfold keccakRoundInv
  rw [keccakTheta_keccakThetaInv _ rfl,
      keccakPiRho_keccakPiRhoInv _ rfl,
      keccakChi_keccakChiInv _ (by simp [keccakIota, h]),
      keccakIota_involutive rc st h]

theorem keccakRound_injective (rc : UInt64) (s1 s2 : Array UInt64)
    (h1 : s1.size = 25) (h2 : s2.size = 25) (heq : keccakRound s1 rc = keccakRound s2 rc) :
    s1 = s2 := by
  rw [← keccakRoundInv_keccakRound s1 rc h1, heq, keccakRoundInv_keccakRound s2 rc h2]

theorem keccakF_eq_foldl (st : Array UInt64) :
    keccakF st = RNDC.toList.foldl keccakRound st := by
  unfold keccakF
  rw [← Array.foldl_toList]

theorem keccakF_rndc_size : RNDC.size = 24 := rfl

private theorem foldl_keccakRoundInv_keccakRound : ∀ (rcs : List UInt64) (st : Array UInt64),
    st.size = 25 → rcs.reverse.foldl keccakRoundInv (rcs.foldl keccakRound st) = st
  | [], _, _ => rfl
  | rc :: rest, st, h => by
    simp only [List.foldl_cons, List.reverse_cons, List.foldl_append, List.foldl_nil]
    rw [foldl_keccakRoundInv_keccakRound rest (keccakRound st rc) rfl,
        keccakRoundInv_keccakRound st rc h]

private theorem foldl_keccakRound_keccakRoundInv : ∀ (rcs : List UInt64) (st : Array UInt64),
    st.size = 25 → rcs.foldl keccakRound (rcs.reverse.foldl keccakRoundInv st) = st
  | [], _, _ => rfl
  | rc :: rest, st, h => by
    simp only [List.foldl_cons, List.reverse_cons, List.foldl_append, List.foldl_nil]
    have hsz : (rest.reverse.foldl keccakRoundInv st).size = 25 := by
      have hloop : ∀ (l : List UInt64) (s : Array UInt64), s.size = 25 →
          (l.foldl keccakRoundInv s).size = 25 := by
        intro l
        induction l with
        | nil => intro s hs; exact hs
        | cons x xs ih => intro s _; exact ih (keccakRoundInv s x) rfl
      exact hloop rest.reverse st h
    rw [keccakRound_keccakRoundInv _ rc hsz,
        foldl_keccakRound_keccakRoundInv rest st h]

theorem keccakFInv_keccakF (st : Array UInt64) (h : st.size = 25) :
    keccakFInv (keccakF st) = st := by
  unfold keccakFInv
  rw [keccakF_eq_foldl]
  exact foldl_keccakRoundInv_keccakRound RNDC.toList st h

theorem keccakF_keccakFInv (st : Array UInt64) (h : st.size = 25) :
    keccakF (keccakFInv st) = st := by
  unfold keccakFInv
  rw [keccakF_eq_foldl]
  exact foldl_keccakRound_keccakRoundInv RNDC.toList st h

theorem keccakF_injective (s1 s2 : Array UInt64) (h1 : s1.size = 25) (h2 : s2.size = 25)
    (heq : keccakF s1 = keccakF s2) : s1 = s2 := by
  rw [← keccakFInv_keccakF s1 h1, heq, keccakFInv_keccakF s2 h2]

theorem keccakF_surjective (t : Array UInt64) (ht : t.size = 25) :
    ∃ s, s.size = 25 ∧ keccakF s = t := by
  have hsz : (keccakFInv t).size = 25 := by
    unfold keccakFInv
    have hloop : ∀ (l : List UInt64) (s : Array UInt64), s.size = 25 →
        (l.foldl keccakRoundInv s).size = 25 := by
      intro l
      induction l with
      | nil => intro s hs; exact hs
      | cons x xs ih => intro s _; exact ih (keccakRoundInv s x) rfl
    exact hloop RNDC.toList.reverse t ht
  exact ⟨keccakFInv t, hsz, keccakF_keccakFInv t ht⟩

end Sha3
