import Common.Bytes

namespace Sha512

def K : Array UInt64 :=
  #[0x428a2f98d728ae22, 0x7137449123ef65cd, 0xb5c0fbcfec4d3b2f, 0xe9b5dba58189dbbc,
    0x3956c25bf348b538, 0x59f111f1b605d019, 0x923f82a4af194f9b, 0xab1c5ed5da6d8118,
    0xd807aa98a3030242, 0x12835b0145706fbe, 0x243185be4ee4b28c, 0x550c7dc3d5ffb4e2,
    0x72be5d74f27b896f, 0x80deb1fe3b1696b1, 0x9bdc06a725c71235, 0xc19bf174cf692694,
    0xe49b69c19ef14ad2, 0xefbe4786384f25e3, 0x0fc19dc68b8cd5b5, 0x240ca1cc77ac9c65,
    0x2de92c6f592b0275, 0x4a7484aa6ea6e483, 0x5cb0a9dcbd41fbd4, 0x76f988da831153b5,
    0x983e5152ee66dfab, 0xa831c66d2db43210, 0xb00327c898fb213f, 0xbf597fc7beef0ee4,
    0xc6e00bf33da88fc2, 0xd5a79147930aa725, 0x06ca6351e003826f, 0x142929670a0e6e70,
    0x27b70a8546d22ffc, 0x2e1b21385c26c926, 0x4d2c6dfc5ac42aed, 0x53380d139d95b3df,
    0x650a73548baf63de, 0x766a0abb3c77b2a8, 0x81c2c92e47edaee6, 0x92722c851482353b,
    0xa2bfe8a14cf10364, 0xa81a664bbc423001, 0xc24b8b70d0f89791, 0xc76c51a30654be30,
    0xd192e819d6ef5218, 0xd69906245565a910, 0xf40e35855771202a, 0x106aa07032bbd1b8,
    0x19a4c116b8d2d0c8, 0x1e376c085141ab53, 0x2748774cdf8eeb99, 0x34b0bcb5e19b48a8,
    0x391c0cb3c5c95a63, 0x4ed8aa4ae3418acb, 0x5b9cca4f7763e373, 0x682e6ff3d6b2b8a3,
    0x748f82ee5defb2fc, 0x78a5636f43172f60, 0x84c87814a1f0ab72, 0x8cc702081a6439ec,
    0x90befffa23631e28, 0xa4506cebde82bde9, 0xbef9a3f7b2c67915, 0xc67178f2e372532b,
    0xca273eceea26619c, 0xd186b8c721c0c207, 0xeada7dd6cde0eb1e, 0xf57d4f7fee6ed178,
    0x06f067aa72176fba, 0x0a637dc5a2c898a6, 0x113f9804bef90dae, 0x1b710b35131c471b,
    0x28db77f523047d84, 0x32caab7b40c72493, 0x3c9ebe0a15c9bebc, 0x431d67c49c100d4c,
    0x4cc5d4becb3e42b6, 0x597f299cfc657e2a, 0x5fcb6fab3ad6faec, 0x6c44198c4a475817]

structure St where
  a : UInt64
  b : UInt64
  c : UInt64
  d : UInt64
  e : UInt64
  f : UInt64
  g : UInt64
  h : UInt64
  deriving DecidableEq, Repr

def Initialize : St :=
  ⟨0x6a09e667f3bcc908, 0xbb67ae8584caa73b, 0x3c6ef372fe94f82b, 0xa54ff53a5f1d36f1,
   0x510e527fade682d1, 0x9b05688c2b3e6c1f, 0x1f83d9abfb41bd6b, 0x5be0cd19137e2179⟩

def rotr64 (n : UInt64) (x : UInt64) : UInt64 := (x >>> n) ||| (x <<< (64 - n))

def Ch (x y z : UInt64) : UInt64 := z ^^^ (x &&& (y ^^^ z))

def Maj (x y z : UInt64) : UInt64 := (x &&& y) ||| (z &&& (x ||| y))

def Sigma0 (x : UInt64) : UInt64 := rotr64 28 x ^^^ rotr64 34 x ^^^ rotr64 39 x

def Sigma1 (x : UInt64) : UInt64 := rotr64 14 x ^^^ rotr64 18 x ^^^ rotr64 41 x

def sigma0 (x : UInt64) : UInt64 := rotr64 1 x ^^^ rotr64 8 x ^^^ (x >>> 7)

def sigma1 (x : UInt64) : UInt64 := rotr64 19 x ^^^ rotr64 61 x ^^^ (x >>> 6)

def round (s : St) (k w : UInt64) : St :=
  let t1 := s.h + Sigma1 s.e + Ch s.e s.f s.g + k + w
  let t2 := Sigma0 s.a + Maj s.a s.b s.c
  ⟨t1 + t2, s.a, s.b, s.c, s.d + t1, s.e, s.f, s.g⟩

def be64 (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) : UInt64 :=
  (b0.toUInt64 <<< 56) ||| (b1.toUInt64 <<< 48) ||| (b2.toUInt64 <<< 40) ||| (b3.toUInt64 <<< 32) |||
  (b4.toUInt64 <<< 24) ||| (b5.toUInt64 <<< 16) ||| (b6.toUInt64 <<< 8) ||| b7.toUInt64

def wordsBE64 : List UInt8 → List UInt64
  | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: r => be64 b0 b1 b2 b3 b4 b5 b6 b7 :: wordsBE64 r
  | _ => []

def transformWords (H : St) (w0 : Array UInt64) : St := Id.run do
  let mut w : Array UInt64 := Array.mkEmpty 80
  for i in [0:16] do
    w := w.push (w0.getD i 0)
  for i in [16:80] do
    let wi := sigma1 (w.getD (i - 2) 0) + w.getD (i - 7) 0 + sigma0 (w.getD (i - 15) 0) + w.getD (i - 16) 0
    w := w.push wi
  let mut st := H
  for i in [0:80] do
    st := round st (K.getD i 0) (w.getD i 0)
  return ⟨st.a + H.a, st.b + H.b, st.c + H.c, st.d + H.d,
          st.e + H.e, st.f + H.f, st.g + H.g, st.h + H.h⟩

def transform (H : St) (block : List UInt8) : St :=
  transformWords H (wordsBE64 block).toArray

def blocks : Nat → List UInt8 → List (List UInt8)
  | 0, _ => []
  | n + 1, m => m.take 128 :: blocks n (m.drop 128)

def hashBlocks (H : St) (m : List UInt8) : St :=
  (blocks (m.length / 128) m).foldl transform H

def be64u (x : UInt64) : List UInt8 :=
  [(x >>> 56).toUInt8, (x >>> 48).toUInt8, (x >>> 40).toUInt8, (x >>> 32).toUInt8,
   (x >>> 24).toUInt8, (x >>> 16).toUInt8, (x >>> 8).toUInt8, x.toUInt8]

def padTail (L : Nat) : List UInt8 :=
  (0x80 : UInt8) :: List.replicate ((239 - L % 128) % 128) (0 : UInt8) ++
    List.replicate 8 (0 : UInt8) ++ be64u ((UInt64.ofNat L) <<< 3)

def pad (m : List UInt8) : List UInt8 := m ++ padTail m.length

def digest (s : St) : List UInt8 :=
  be64u s.a ++ be64u s.b ++ be64u s.c ++ be64u s.d ++
  be64u s.e ++ be64u s.f ++ be64u s.g ++ be64u s.h

def sha512 (m : List UInt8) : List UInt8 := digest (hashBlocks Initialize (pad m))

structure CSHA512 where
  st : St
  buf : List UInt8
  bytes : Nat
  deriving DecidableEq, Repr

def CSHA512.init : CSHA512 := ⟨Initialize, [], 0⟩

def CSHA512.reset (_ : CSHA512) : CSHA512 := CSHA512.init

def CSHA512.size (h : CSHA512) : Nat := h.bytes

def processFullBlocks (H : St) (m : List UInt8) : St × List UInt8 :=
  let n := m.length / 128
  (hashBlocks H (m.take (n * 128)), m.drop (n * 128))

def CSHA512.write (h : CSHA512) (data : List UInt8) : CSHA512 :=
  let combined := h.buf ++ data
  let (st', rem) := processFullBlocks h.st combined
  ⟨st', rem, h.bytes + data.length⟩

def CSHA512.finalize (h : CSHA512) : List UInt8 :=
  digest (hashBlocks h.st (h.buf ++ padTail h.bytes))

theorem ch_eq_spec (x y z : UInt64) : Ch x y z = ((x &&& y) ^^^ (~~~x &&& z)) := by
  apply UInt64.eq_of_toBitVec_eq
  ext i hi
  simp only [Ch, UInt64.toBitVec_xor, UInt64.toBitVec_and, UInt64.toBitVec_not,
    BitVec.getElem_xor, BitVec.getElem_and, BitVec.getElem_not]
  cases x.toBitVec[i] <;> cases y.toBitVec[i] <;> cases z.toBitVec[i] <;> rfl

theorem maj_eq_spec (x y z : UInt64) : Maj x y z = ((x &&& y) ^^^ (x &&& z) ^^^ (y &&& z)) := by
  apply UInt64.eq_of_toBitVec_eq
  ext i hi
  simp only [Maj, UInt64.toBitVec_or, UInt64.toBitVec_and, UInt64.toBitVec_xor,
    BitVec.getElem_or, BitVec.getElem_and, BitVec.getElem_xor]
  cases x.toBitVec[i] <;> cases y.toBitVec[i] <;> cases z.toBitVec[i] <;> rfl

private theorem bv_getElem_congr {w : Nat} (x : BitVec w) {a b : Nat} (ha : a < w) (hb : b < w)
    (h : a = b) : x[a] = x[b] := by
  subst h; rfl

private theorem ui64_ext_bits (a b : UInt64)
    (h : ∀ i : Nat, (hi : i < 64) → a.toBitVec[i] = b.toBitVec[i]) : a = b := by
  apply UInt64.eq_of_toBitVec_eq
  ext i hi
  exact h i hi

private theorem rotr64_getElem (n x : UInt64) (i : Nat) (hi : i < 64) :
    (rotr64 n x).toBitVec[i] = x.toBitVec[(i + n.toNat % 64) % 64] := by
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

theorem rotr64_xor (n x y : UInt64) : rotr64 n (x ^^^ y) = rotr64 n x ^^^ rotr64 n y := by
  apply ui64_ext_bits; intro i hi
  simp only [UInt64.toBitVec_xor, BitVec.getElem_xor, rotr64_getElem]

theorem shr64_xor (n x y : UInt64) : (x ^^^ y) >>> n = (x >>> n) ^^^ (y >>> n) := by
  apply ui64_ext_bits; intro i hi
  simp only [UInt64.toBitVec_shiftRight, UInt64.toBitVec_xor, BitVec.ushiftRight_eq',
    BitVec.getElem_ushiftRight, BitVec.getElem_xor, BitVec.getLsbD_xor]

theorem rotr64_not (n x : UInt64) : rotr64 n (~~~x) = ~~~(rotr64 n x) := by
  apply ui64_ext_bits; intro i hi
  simp only [UInt64.toBitVec_not, BitVec.getElem_not, rotr64_getElem]

theorem rotr64_comm (m n x : UInt64) : rotr64 m (rotr64 n x) = rotr64 n (rotr64 m x) := by
  apply ui64_ext_bits; intro i hi
  simp only [rotr64_getElem]
  have hidx : ((i + m.toNat % 64) % 64 + n.toNat % 64) % 64 =
      ((i + n.toNat % 64) % 64 + m.toNat % 64) % 64 := by
    rw [Nat.mod_add_mod, Nat.mod_add_mod]
    congr 1; omega
  exact bv_getElem_congr x.toBitVec (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) hidx

theorem Sigma0_getElem (x : UInt64) (i : Nat) (hi : i < 64) :
    (Sigma0 x).toBitVec[i] =
    (x.toBitVec[(i + 28) % 64] ^^ x.toBitVec[(i + 34) % 64] ^^ x.toBitVec[(i + 39) % 64]) := by
  unfold Sigma0
  simp only [UInt64.toBitVec_xor, BitVec.getElem_xor, rotr64_getElem]
  have h28 : (28 : UInt64).toNat % 64 = 28 := rfl
  have h34 : (34 : UInt64).toNat % 64 = 34 := rfl
  have h39 : (39 : UInt64).toNat % 64 = 39 := rfl
  simp only [h28, h34, h39]

theorem Sigma1_getElem (x : UInt64) (i : Nat) (hi : i < 64) :
    (Sigma1 x).toBitVec[i] =
    (x.toBitVec[(i + 14) % 64] ^^ x.toBitVec[(i + 18) % 64] ^^ x.toBitVec[(i + 41) % 64]) := by
  unfold Sigma1
  simp only [UInt64.toBitVec_xor, BitVec.getElem_xor, rotr64_getElem]
  have h14 : (14 : UInt64).toNat % 64 = 14 := rfl
  have h18 : (18 : UInt64).toNat % 64 = 18 := rfl
  have h41 : (41 : UInt64).toNat % 64 = 41 := rfl
  simp only [h14, h18, h41]

theorem sigma0_getElem (x : UInt64) (i : Nat) (hi : i < 64) :
    (sigma0 x).toBitVec[i] =
    (x.toBitVec[(i + 1) % 64] ^^ x.toBitVec[(i + 8) % 64] ^^
      (if h : i + 7 < 64 then x.toBitVec[i + 7] else false)) := by
  unfold sigma0
  simp only [UInt64.toBitVec_xor, UInt64.toBitVec_shiftRight, BitVec.getElem_xor,
    BitVec.ushiftRight_eq', BitVec.getElem_ushiftRight, rotr64_getElem,
    BitVec.toNat_umod, UInt64.toNat_toBitVec]
  have h1 : (1 : UInt64).toNat % 64 = 1 := rfl
  have h8 : (8 : UInt64).toNat % 64 = 8 := rfl
  have h7 : (7 : UInt64).toNat % BitVec.toNat (64 : BitVec 64) = 7 := rfl
  simp only [h1, h8, h7]
  by_cases hc : i + 7 < 64
  · simp [hc, show 7 + i = i + 7 by omega]
  · simp [hc, BitVec.getLsbD_of_ge _ _ (by omega : 64 ≤ 7 + i)]

theorem sigma1_getElem (x : UInt64) (i : Nat) (hi : i < 64) :
    (sigma1 x).toBitVec[i] =
    (x.toBitVec[(i + 19) % 64] ^^ x.toBitVec[(i + 61) % 64] ^^
      (if h : i + 6 < 64 then x.toBitVec[i + 6] else false)) := by
  unfold sigma1
  simp only [UInt64.toBitVec_xor, UInt64.toBitVec_shiftRight, BitVec.getElem_xor,
    BitVec.ushiftRight_eq', BitVec.getElem_ushiftRight, rotr64_getElem,
    BitVec.toNat_umod, UInt64.toNat_toBitVec]
  have h19 : (19 : UInt64).toNat % 64 = 19 := rfl
  have h61 : (61 : UInt64).toNat % 64 = 61 := rfl
  have h6 : (6 : UInt64).toNat % BitVec.toNat (64 : BitVec 64) = 6 := rfl
  simp only [h19, h61, h6]
  by_cases hc : i + 6 < 64
  · simp [hc, show 6 + i = i + 6 by omega]
  · simp [hc, BitVec.getLsbD_of_ge _ _ (by omega : 64 ≤ 6 + i)]

private theorem ui64_xor3_interleave (a1 a2 a3 b1 b2 b3 : UInt64) :
    (a1 ^^^ b1) ^^^ (a2 ^^^ b2) ^^^ (a3 ^^^ b3) =
    (a1 ^^^ a2 ^^^ a3) ^^^ (b1 ^^^ b2 ^^^ b3) := by
  apply ui64_ext_bits; intro i hi
  simp only [UInt64.toBitVec_xor, BitVec.getElem_xor]
  cases a1.toBitVec[i] <;> cases a2.toBitVec[i] <;> cases a3.toBitVec[i] <;>
    cases b1.toBitVec[i] <;> cases b2.toBitVec[i] <;> cases b3.toBitVec[i] <;> rfl

theorem Sigma0_xor (x y : UInt64) : Sigma0 (x ^^^ y) = Sigma0 x ^^^ Sigma0 y := by
  unfold Sigma0
  rw [rotr64_xor, rotr64_xor, rotr64_xor]
  exact ui64_xor3_interleave _ _ _ _ _ _

theorem Sigma1_xor (x y : UInt64) : Sigma1 (x ^^^ y) = Sigma1 x ^^^ Sigma1 y := by
  unfold Sigma1
  rw [rotr64_xor, rotr64_xor, rotr64_xor]
  exact ui64_xor3_interleave _ _ _ _ _ _

theorem sigma0_xor (x y : UInt64) : sigma0 (x ^^^ y) = sigma0 x ^^^ sigma0 y := by
  unfold sigma0
  rw [rotr64_xor, rotr64_xor, shr64_xor]
  exact ui64_xor3_interleave _ _ _ _ _ _

theorem sigma1_xor (x y : UInt64) : sigma1 (x ^^^ y) = sigma1 x ^^^ sigma1 y := by
  unfold sigma1
  rw [rotr64_xor, rotr64_xor, shr64_xor]
  exact ui64_xor3_interleave _ _ _ _ _ _

theorem Sigma0_not (x : UInt64) : Sigma0 (~~~x) = ~~~(Sigma0 x) := by
  apply ui64_ext_bits; intro i hi
  rw [UInt64.toBitVec_not, BitVec.getElem_not, Sigma0_getElem (~~~x) i hi, Sigma0_getElem x i hi]
  simp only [UInt64.toBitVec_not, BitVec.getElem_not]
  cases x.toBitVec[(i + 28) % 64] <;> cases x.toBitVec[(i + 34) % 64] <;>
    cases x.toBitVec[(i + 39) % 64] <;> rfl

theorem Sigma1_not (x : UInt64) : Sigma1 (~~~x) = ~~~(Sigma1 x) := by
  apply ui64_ext_bits; intro i hi
  rw [UInt64.toBitVec_not, BitVec.getElem_not, Sigma1_getElem (~~~x) i hi, Sigma1_getElem x i hi]
  simp only [UInt64.toBitVec_not, BitVec.getElem_not]
  cases x.toBitVec[(i + 14) % 64] <;> cases x.toBitVec[(i + 18) % 64] <;>
    cases x.toBitVec[(i + 41) % 64] <;> rfl

theorem Sigma0_rotr_comm (n x : UInt64) : Sigma0 (rotr64 n x) = rotr64 n (Sigma0 x) := by
  unfold Sigma0
  rw [rotr64_xor, rotr64_xor, rotr64_comm 28 n x, rotr64_comm 34 n x, rotr64_comm 39 n x]

theorem Sigma1_rotr_comm (n x : UInt64) : Sigma1 (rotr64 n x) = rotr64 n (Sigma1 x) := by
  unfold Sigma1
  rw [rotr64_xor, rotr64_xor, rotr64_comm 14 n x, rotr64_comm 18 n x, rotr64_comm 41 n x]

def roundInv (s : St) (k w : UInt64) : St :=
  let t2 := Sigma0 s.b + Maj s.b s.c s.d
  let t1 := s.a - t2
  let h0 := t1 - w - k - Ch s.f s.g s.h - Sigma1 s.f
  ⟨s.b, s.c, s.d, s.e - t1, s.f, s.g, s.h, h0⟩

theorem roundInv_round (s : St) (k w : UInt64) : roundInv (round s k w) k w = s := by
  cases s with
  | mk a b c d e f g h =>
    simp only [round, roundInv, UInt64.add_sub_cancel]

theorem round_roundInv (s : St) (k w : UInt64) : round (roundInv s k w) k w = s := by
  cases s with
  | mk a b c d e f g h =>
    simp only [round, roundInv, UInt64.sub_add_cancel]

theorem round_injective (k w : UInt64) (s1 s2 : St) (h : round s1 k w = round s2 k w) :
    s1 = s2 := by
  rw [← roundInv_round s1 k w, h, roundInv_round s2 k w]

def addSt (a b : St) : St :=
  ⟨a.a + b.a, a.b + b.b, a.c + b.c, a.d + b.d,
   a.e + b.e, a.f + b.f, a.g + b.g, a.h + b.h⟩

def scheduleInit (w0 : Array UInt64) : Nat → Array UInt64
  | 0 => Array.mkEmpty 80
  | n + 1 => (scheduleInit w0 n).push (w0.getD n 0)

def scheduleExtend (w0 : Array UInt64) : Nat → Array UInt64
  | 0 => scheduleInit w0 16
  | n + 1 =>
    let w := scheduleExtend w0 n
    let i := 16 + n
    let wi := sigma1 (w.getD (i - 2) 0) + w.getD (i - 7) 0 + sigma0 (w.getD (i - 15) 0) + w.getD (i - 16) 0
    w.push wi

def buildSchedule (w0 : Array UInt64) : Array UInt64 :=
  scheduleExtend w0 64

def runRounds (H : St) (w : Array UInt64) : Nat → St
  | 0 => H
  | n + 1 => round (runRounds H w n) (K.getD n 0) (w.getD n 0)

def runRoundsInv (H : St) (w : Array UInt64) : Nat → St
  | 0 => H
  | n + 1 => runRoundsInv (roundInv H (K.getD n 0) (w.getD n 0)) w n

theorem runRoundsInv_runRounds (H : St) (w : Array UInt64) (n : Nat) :
    runRoundsInv (runRounds H w n) w n = H := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [runRounds, runRoundsInv, roundInv_round, ih]

theorem runRounds_runRoundsInv (H : St) (w : Array UInt64) (n : Nat) :
    runRounds (runRoundsInv H w n) w n = H := by
  induction n generalizing H with
  | zero => rfl
  | succ k ih =>
    simp only [runRounds, runRoundsInv]
    rw [ih, round_roundInv]

theorem runRounds_injective (w : Array UInt64) (n : Nat) (H1 H2 : St)
    (h : runRounds H1 w n = runRounds H2 w n) : H1 = H2 := by
  rw [← runRoundsInv_runRounds H1 w n, h, runRoundsInv_runRounds H2 w n]

private theorem array_getD_push {α : Type} (arr : Array α) (v d : α) (j : Nat) :
    (arr.push v).getD j d = if j = arr.size then v else arr.getD j d := by
  by_cases hj : j = arr.size
  · subst hj
    simp [Array.getD]
  · simp only [hj, ↓reduceIte, Array.getD, Array.size_push]
    by_cases hlt : j < arr.size
    · have hlt1 : j < arr.size + 1 := by omega
      simp only [hlt, hlt1, ↓reduceDIte]
      exact Array.getElem_push_lt hlt
    · have hge1 : ¬(j < arr.size + 1) := by omega
      simp [hlt, hge1]

theorem scheduleInit_size (w0 : Array UInt64) (n : Nat) : (scheduleInit w0 n).size = n := by
  induction n with
  | zero => rfl
  | succ k ih => simp [scheduleInit, ih]

theorem scheduleInit_getD (w0 : Array UInt64) (n i : Nat) (hi : i < n) :
    (scheduleInit w0 n).getD i 0 = w0.getD i 0 := by
  induction n with
  | zero => omega
  | succ k ih =>
    unfold scheduleInit
    rw [array_getD_push, scheduleInit_size]
    by_cases heq : i = k
    · subst heq; simp
    · simp [heq, ih (by omega)]

theorem scheduleExtend_size (w0 : Array UInt64) (n : Nat) : (scheduleExtend w0 n).size = 16 + n := by
  induction n with
  | zero => exact scheduleInit_size w0 16
  | succ k ih =>
    unfold scheduleExtend
    dsimp only
    rw [Array.size_push, ih]
    omega

theorem scheduleExtend_prefix (w0 : Array UInt64) (n i : Nat) (hi : i < 16 + n) :
    (scheduleExtend w0 (n + 1)).getD i 0 = (scheduleExtend w0 n).getD i 0 := by
  change ((scheduleExtend w0 n).push _).getD i 0 = (scheduleExtend w0 n).getD i 0
  rw [array_getD_push, scheduleExtend_size]
  have hne : i ≠ 16 + n := by omega
  simp [hne]

theorem scheduleExtend_getD_le (w0 : Array UInt64) (n m i : Nat) (hnm : n ≤ m) (hi : i < 16 + n) :
    (scheduleExtend w0 m).getD i 0 = (scheduleExtend w0 n).getD i 0 := by
  induction m with
  | zero =>
    have hn0 : n = 0 := by omega
    subst hn0; rfl
  | succ k ih =>
    by_cases hnk : n = k + 1
    · subst hnk; rfl
    · rw [scheduleExtend_prefix w0 k i (by omega)]
      exact ih (by omega)

theorem buildSchedule_size (w0 : Array UInt64) : (buildSchedule w0).size = 80 :=
  scheduleExtend_size w0 64

theorem buildSchedule_init (w0 : Array UInt64) (i : Nat) (hi : i < 16) :
    (buildSchedule w0).getD i 0 = w0.getD i 0 := by
  unfold buildSchedule
  rw [scheduleExtend_getD_le w0 0 64 i (by omega) hi]
  exact scheduleInit_getD w0 16 i hi

theorem buildSchedule_recurrence (w0 : Array UInt64) (i : Nat) (h1 : 16 ≤ i) (h2 : i < 80) :
    (buildSchedule w0).getD i 0 =
    sigma1 ((buildSchedule w0).getD (i - 2) 0) + (buildSchedule w0).getD (i - 7) 0 +
    sigma0 ((buildSchedule w0).getD (i - 15) 0) + (buildSchedule w0).getD (i - 16) 0 := by
  unfold buildSchedule
  have hstep : (scheduleExtend w0 (i - 15)).getD i 0 =
      sigma1 ((scheduleExtend w0 (i - 16)).getD (i - 2) 0) +
      (scheduleExtend w0 (i - 16)).getD (i - 7) 0 +
      sigma0 ((scheduleExtend w0 (i - 16)).getD (i - 15) 0) +
      (scheduleExtend w0 (i - 16)).getD (i - 16) 0 := by
    have hsub : i - 15 = (i - 16) + 1 := by omega
    rw [hsub]
    change ((scheduleExtend w0 (i - 16)).push
      (sigma1 ((scheduleExtend w0 (i - 16)).getD (16 + (i - 16) - 2) 0) +
       (scheduleExtend w0 (i - 16)).getD (16 + (i - 16) - 7) 0 +
       sigma0 ((scheduleExtend w0 (i - 16)).getD (16 + (i - 16) - 15) 0) +
       (scheduleExtend w0 (i - 16)).getD (16 + (i - 16) - 16) 0)).getD i 0 = _
    rw [array_getD_push, scheduleExtend_size]
    have hi_eq : i = 16 + (i - 16) := by omega
    have h2' : 16 + (i - 16) - 2 = i - 2 := by omega
    have h7' : 16 + (i - 16) - 7 = i - 7 := by omega
    have h15' : 16 + (i - 16) - 15 = i - 15 := by omega
    have h16' : 16 + (i - 16) - 16 = i - 16 := by omega
    split
    · rw [h2', h7', h15', h16', hsub]
    · contradiction
  rw [scheduleExtend_getD_le w0 (i - 15) 64 i (by omega) (by omega), hstep,
      scheduleExtend_getD_le w0 (i - 16) 64 (i - 2) (by omega) (by omega),
      scheduleExtend_getD_le w0 (i - 16) 64 (i - 7) (by omega) (by omega),
      scheduleExtend_getD_le w0 (i - 16) 64 (i - 15) (by omega) (by omega),
      scheduleExtend_getD_le w0 (i - 16) 64 (i - 16) (by omega) (by omega)]

private theorem list_forIn_yield_eq_foldl {α β : Type} (l : List α) (init : β) (f : α → β → β) :
    forIn (m := Id) l init (fun x s => pure (ForInStep.yield (f x s))) =
    l.foldl (fun s x => f x s) init := by
  induction l generalizing init with
  | nil => rfl
  | cons x xs ih =>
    rw [List.forIn_cons]
    exact ih (f x init)

private theorem range'_step1_succ (a n : Nat) :
    List.range' a (n + 1) 1 = List.range' a n 1 ++ [a + n] := by
  induction n generalizing a with
  | zero => simp [List.range']
  | succ k ih =>
    change a :: List.range' (a + 1) (k + 1) 1 = (a :: List.range' (a + 1) k 1) ++ [a + (k + 1)]
    rw [List.cons_append]
    congr 1
    rw [ih (a + 1)]
    have heq : a + 1 + k = a + (k + 1) := by omega
    rw [heq]

private theorem foldl_range'_scheduleInit (w0 : Array UInt64) (n : Nat) :
    (List.range' 0 n 1).foldl (fun w k => w.push (w0.getD k 0)) (Array.mkEmpty 80) =
    scheduleInit w0 n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [range'_step1_succ, List.foldl_append, ih]
    simp [scheduleInit]

private theorem foldl_range'_scheduleExtend (w0 : Array UInt64) (n : Nat) :
    (List.range' 16 n 1).foldl
      (fun w i =>
        w.push (sigma1 (w.getD (i - 2) 0) + w.getD (i - 7) 0 + sigma0 (w.getD (i - 15) 0) + w.getD (i - 16) 0))
      (scheduleInit w0 16) =
    scheduleExtend w0 n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [range'_step1_succ, List.foldl_append, ih]
    simp [scheduleExtend]

private theorem foldl_range'_runRounds (H : St) (w : Array UInt64) (n : Nat) :
    (List.range' 0 n 1).foldl (fun st k => round st (K.getD k 0) (w.getD k 0)) H =
    runRounds H w n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [range'_step1_succ, List.foldl_append, ih]
    simp [runRounds]

theorem transformWords_eq_spec (H : St) (w0 : Array UInt64) :
    transformWords H w0 = addSt (runRounds H (buildSchedule w0) 80) H := by
  have hw1 : forIn (m := Id) ([:16] : Std.Legacy.Range) (Array.mkEmpty 80)
      (fun i w => pure (ForInStep.yield (w.push (w0.getD i 0)))) = scheduleInit w0 16 := by
    rw [Std.Legacy.Range.forIn_eq_forIn_range', list_forIn_yield_eq_foldl]
    exact foldl_range'_scheduleInit w0 16
  have hw2 : forIn (m := Id) ([16:80] : Std.Legacy.Range) (scheduleInit w0 16)
      (fun i w => pure (ForInStep.yield (w.push (sigma1 (w.getD (i - 2) 0) + w.getD (i - 7) 0 +
        sigma0 (w.getD (i - 15) 0) + w.getD (i - 16) 0)))) = buildSchedule w0 := by
    rw [Std.Legacy.Range.forIn_eq_forIn_range', list_forIn_yield_eq_foldl]
    exact foldl_range'_scheduleExtend w0 64
  have hst : forIn (m := Id) ([:80] : Std.Legacy.Range) H
      (fun i st => pure (ForInStep.yield (round st (K.getD i 0) ((buildSchedule w0).getD i 0)))) =
      runRounds H (buildSchedule w0) 80 := by
    rw [Std.Legacy.Range.forIn_eq_forIn_range', list_forIn_yield_eq_foldl]
    exact foldl_range'_runRounds H (buildSchedule w0) 80
  unfold transformWords addSt
  dsimp only [Id.run]
  rw [hw1]
  dsimp only [Bind.bind, Monad.toBind, Id.instMonad]
  rw [hw2]
  rw [hst]
  rfl

theorem transform_eq_spec (H : St) (block : List UInt8) :
    transform H block = addSt (runRounds H (buildSchedule (wordsBE64 block).toArray) 80) H :=
  transformWords_eq_spec H (wordsBE64 block).toArray

private theorem wordsBE64_take8n (n : Nat) (b : List UInt8) :
    (wordsBE64 b).take n = wordsBE64 (b.take (8 * n)) := by
  induction n generalizing b with
  | zero => simp [wordsBE64]
  | succ k ih =>
    match b with
    | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest =>
      have h8 : 8 * (k + 1) = 8 * k + 8 := by omega
      rw [h8]
      simp only [wordsBE64, List.take_succ_cons]
      congr 1
      exact ih rest
    | [] => simp [wordsBE64]
    | [_] =>
      have h8 : 8 * (k + 1) = 8 * k + 8 := by omega
      rw [h8]; simp [wordsBE64]
    | [_, _] =>
      have h8 : 8 * (k + 1) = 8 * k + 8 := by omega
      rw [h8]; simp [wordsBE64]
    | [_, _, _] =>
      have h8 : 8 * (k + 1) = 8 * k + 8 := by omega
      rw [h8]; simp [wordsBE64]
    | [_, _, _, _] =>
      have h8 : 8 * (k + 1) = 8 * k + 8 := by omega
      rw [h8]; simp [wordsBE64]
    | [_, _, _, _, _] =>
      have h8 : 8 * (k + 1) = 8 * k + 8 := by omega
      rw [h8]; simp [wordsBE64]
    | [_, _, _, _, _, _] =>
      have h8 : 8 * (k + 1) = 8 * k + 8 := by omega
      rw [h8]; simp [wordsBE64]
    | [_, _, _, _, _, _, _] =>
      have h8 : 8 * (k + 1) = 8 * k + 8 := by omega
      rw [h8]; simp [wordsBE64]

theorem transform_take128 (H : St) (b1 b2 : List UInt8) (ht : b1.take 128 = b2.take 128) :
    transform H b1 = transform H b2 := by
  rw [transform_eq_spec, transform_eq_spec]
  have hw_eq : (wordsBE64 b1).take 16 = (wordsBE64 b2).take 16 := by
    rw [wordsBE64_take8n 16 b1, wordsBE64_take8n 16 b2]
    exact congrArg wordsBE64 ht
  have hget : ∀ i, i < 16 → (wordsBE64 b1).toArray.getD i 0 = (wordsBE64 b2).toArray.getD i 0 := by
    intro i hi
    have helem : ∀ (l : List UInt64), l.toArray.getD i 0 = (l.take 16).getD i 0 := by
      intro l
      simp only [Array.getD, List.size_toArray, List.getD_eq_getElem?_getD, List.getElem?_take]
      simp only [hi, ↓reduceIte]
      by_cases hlt : i < l.length
      · simp [hlt]
      · simp [hlt]
    rw [helem (wordsBE64 b1), helem (wordsBE64 b2), hw_eq]
  have hinit : ∀ n, n ≤ 16 →
      scheduleInit (wordsBE64 b1).toArray n = scheduleInit (wordsBE64 b2).toArray n := by
    intro n hn
    induction n with
    | zero => rfl
    | succ k ih =>
      simp only [scheduleInit, ih (by omega), hget k (by omega)]
  have hext : ∀ n,
      scheduleExtend (wordsBE64 b1).toArray n = scheduleExtend (wordsBE64 b2).toArray n := by
    intro n
    induction n with
    | zero => exact hinit 16 (Nat.le_refl 16)
    | succ k ih => simp only [scheduleExtend, ih]
  unfold buildSchedule
  rw [hext 64]

theorem round_shift (s : St) (k w : UInt64) :
    (round s k w).b = s.a ∧ (round s k w).c = s.b ∧ (round s k w).d = s.c ∧
    (round s k w).f = s.e ∧ (round s k w).g = s.f ∧ (round s k w).h = s.g := by
  simp [round]

theorem digest_length (s : St) : (digest s).length = 64 := by
  unfold digest be64u
  rfl

theorem sha512_length (m : List UInt8) : (sha512 m).length = 64 :=
  digest_length _

theorem CSHA512.finalize_length (h : CSHA512) : h.finalize.length = 64 :=
  digest_length _

theorem pad_length_mod (m : List UInt8) : (pad m).length % 128 = 0 := by
  unfold pad padTail be64u
  simp only [List.length_append, List.length_cons, List.length_replicate, List.length_nil]
  omega

theorem blocks_append (a b : List UInt8) (ha : a.length % 128 = 0) :
    blocks ((a ++ b).length / 128) (a ++ b) = blocks (a.length / 128) a ++ blocks (b.length / 128) b := by
  have hk : ∃ k, a.length = 128 * k := ⟨a.length / 128, by omega⟩
  rcases hk with ⟨k, hlen⟩
  induction k generalizing a with
  | zero =>
    have ha0 : a = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst ha0
    simp [blocks]
  | succ k ih =>
    have hdiv1 : (a ++ b).length / 128 = (a.drop 128 ++ b).length / 128 + 1 := by
      simp only [List.length_append, List.length_drop]; omega
    have hdiv2 : a.length / 128 = (a.drop 128).length / 128 + 1 := by
      simp only [List.length_drop]; omega
    have htake : (a ++ b).take 128 = a.take 128 := by
      rw [List.take_append_of_le_length (by omega)]
    have hdrop : (a ++ b).drop 128 = a.drop 128 ++ b := by
      rw [List.drop_append_of_le_length (by omega)]
    rw [hdiv1, hdiv2, blocks, blocks, htake, hdrop, List.cons_append]
    congr 1
    exact ih (a.drop 128) (by simp [List.length_drop]; omega) (by simp [List.length_drop]; omega)

theorem hashBlocks_append (H : St) (a b : List UInt8) (ha : a.length % 128 = 0) :
    hashBlocks H (a ++ b) = hashBlocks (hashBlocks H a) b := by
  unfold hashBlocks
  rw [blocks_append a b ha, List.foldl_append]

theorem hashBlocks_single (H : St) (blk : List UInt8) (h : blk.length = 128) :
    hashBlocks H blk = transform H blk := by
  unfold hashBlocks
  rw [h]
  simp [blocks, List.take_of_length_le (by omega : blk.length ≤ 128)]

def CSHA512.Valid (h : CSHA512) (msg : List UInt8) : Prop :=
  h.bytes = msg.length ∧
  h.buf = msg.drop (msg.length / 128 * 128) ∧
  h.st = hashBlocks Initialize (msg.take (msg.length / 128 * 128))

theorem CSHA512.init_valid : CSHA512.init.Valid [] := by
  simp [Valid, init, hashBlocks, blocks]

theorem CSHA512.reset_valid (h : CSHA512) : h.reset.Valid [] :=
  CSHA512.init_valid

theorem CSHA512.size_valid {h : CSHA512} {msg : List UInt8} (hv : h.Valid msg) :
    h.size = msg.length :=
  hv.1

theorem CSHA512.write_buf_lt (h : CSHA512) (data : List UInt8) :
    (h.write data).buf.length < 128 := by
  simp only [CSHA512.write, processFullBlocks, List.length_drop]
  omega

theorem CSHA512.write_nil (h : CSHA512) (hbuf : h.buf.length < 128) :
    h.write [] = h := by
  cases h with
  | mk st buf bytes =>
    simp only at hbuf
    have hdiv : buf.length / 128 = 0 := Nat.div_eq_of_lt hbuf
    simp [CSHA512.write, processFullBlocks, hdiv, hashBlocks, blocks]

theorem CSHA512.write_append (h : CSHA512) (hbuf : h.buf.length < 128) (a b : List UInt8) :
    (h.write a).write b = h.write (a ++ b) := by
  cases h with
  | mk st buf bytes =>
    simp only [CSHA512.write, processFullBlocks]
    let c1 := buf ++ a
    let p := c1.length / 128 * 128
    have hp_le : p ≤ c1.length := by omega
    have hp_mod : (c1.take p).length % 128 = 0 := by rw [List.length_take]; omega
    have htake_len : (c1.take p).length = p := by rw [List.length_take]; omega
    let c2 := c1.drop p ++ b
    let q := c2.length / 128 * 128
    have hc_eq : buf ++ (a ++ b) = c1.take p ++ c2 := by
      simp only [c1, c2, ← List.append_assoc, List.take_append_drop]
    have htot : (buf ++ (a ++ b)).length / 128 * 128 = p + q := by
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
    have hst_eq : hashBlocks (hashBlocks st (c1.take p)) (c2.take q) =
        hashBlocks st ((buf ++ (a ++ b)).take ((buf ++ (a ++ b)).length / 128 * 128)) := by
      rw [htot, htake_eq, hashBlocks_append st (c1.take p) (c2.take q) hp_mod]
    have hrem_eq : c2.drop q = (buf ++ (a ++ b)).drop ((buf ++ (a ++ b)).length / 128 * 128) := by
      rw [htot, hdrop_eq]
    have hbytes_eq : bytes + a.length + b.length = bytes + (a ++ b).length := by
      simp [List.length_append, Nat.add_assoc]
    have hst_eq' : hashBlocks (hashBlocks st (c1.take (c1.length / 128 * 128))) (c2.take (c2.length / 128 * 128)) =
        hashBlocks st ((buf ++ (a ++ b)).take ((buf ++ (a ++ b)).length / 128 * 128)) := hst_eq
    have hrem_eq' : c2.drop (c2.length / 128 * 128) =
        (buf ++ (a ++ b)).drop ((buf ++ (a ++ b)).length / 128 * 128) := hrem_eq
    simp only [c1, c2] at hst_eq' hrem_eq'
    congr 1

theorem CSHA512.write_valid {h : CSHA512} {msg : List UInt8}
    (hv : h.Valid msg) (data : List UInt8) :
    (h.write data).Valid (msg ++ data) := by
  rcases hv with ⟨hbytes, hbuf, hst⟩
  let p := msg.length / 128 * 128
  have hp_le : p ≤ msg.length := by omega
  have hp_mod : p % 128 = 0 := by omega
  have hprefix_len : (msg.take p).length = p := by rw [List.length_take]; omega
  have hcomb : msg.take p ++ (msg.drop p ++ data) = msg ++ data := by
    rw [← List.append_assoc, List.take_append_drop]
  let comb := msg.drop p ++ data
  let q := comb.length / 128 * 128
  have hcomb_len : comb.length = msg.length - p + data.length := by
    simp [comb, List.length_drop]
  have htot : (msg ++ data).length / 128 * 128 = p + q := by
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
  have hcomb_take_mod : (msg.take p).length % 128 = 0 := by rw [hprefix_len]; exact hp_mod
  refine ⟨?_, ?_, ?_⟩
  · simp [write, processFullBlocks, hbytes]
  · simp only [write, processFullBlocks, hbuf, htot, hdrop_eq, comb, q, p]
  · simp only [write, processFullBlocks, hbuf, hst, htot, htake_eq, comb, q, p]
    rw [hashBlocks_append Initialize (msg.take p) (comb.take q) hcomb_take_mod]

theorem CSHA512.finalize_valid {h : CSHA512} {msg : List UInt8}
    (hv : h.Valid msg) : h.finalize = sha512 msg := by
  rcases hv with ⟨hbytes, hbuf, hst⟩
  let p := msg.length / 128 * 128
  have hprefix_len : (msg.take p).length = p := by rw [List.length_take]; omega
  have hprefix_mod : (msg.take p).length % 128 = 0 := by rw [hprefix_len]; omega
  unfold finalize sha512 pad
  rw [hbytes, hbuf, hst]
  rw [← hashBlocks_append Initialize (msg.take p) (msg.drop p ++ padTail msg.length) hprefix_mod]
  rw [← List.append_assoc, List.take_append_drop]

theorem CSHA512.write_chunks_valid (chunks : List (List UInt8)) (h : CSHA512) (msg : List UInt8)
    (hv : h.Valid msg) :
    (chunks.foldl CSHA512.write h).Valid (msg ++ chunks.flatten) := by
  induction chunks generalizing h msg with
  | nil => simpa using hv
  | cons c cs ih =>
    simp only [List.foldl_cons, List.flatten_cons, ← List.append_assoc]
    exact ih (h.write c) (msg ++ c) (CSHA512.write_valid hv c)

theorem CSHA512.write_chunks_finalize (chunks : List (List UInt8)) :
    (chunks.foldl CSHA512.write CSHA512.init).finalize = sha512 chunks.flatten := by
  have hv := CSHA512.write_chunks_valid chunks CSHA512.init [] CSHA512.init_valid
  simpa using CSHA512.finalize_valid hv

end Sha512
