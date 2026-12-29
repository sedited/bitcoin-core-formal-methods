import Common.Bytes
import Common.Sha256

namespace Sha256

def rmdF1 (x y z : UInt32) : UInt32 := x ^^^ y ^^^ z
def rmdF2 (x y z : UInt32) : UInt32 := (x &&& y) ||| (~~~x &&& z)
def rmdF3 (x y z : UInt32) : UInt32 := (x ||| ~~~y) ^^^ z
def rmdF4 (x y z : UInt32) : UInt32 := (x &&& z) ||| (y &&& ~~~z)
def rmdF5 (x y z : UInt32) : UInt32 := x ^^^ (y ||| ~~~z)

def rmdR1 : Array Nat := #[
  0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15,
  7, 4, 13, 1, 10, 6, 15, 3, 12, 0, 9, 5, 2, 14, 11, 8,
  3, 10, 14, 4, 9, 15, 8, 1, 2, 7, 0, 6, 13, 11, 5, 12,
  1, 9, 11, 10, 0, 8, 12, 4, 13, 3, 7, 15, 14, 5, 6, 2,
  4, 0, 5, 9, 7, 12, 2, 10, 14, 1, 3, 8, 11, 6, 15, 13]

def rmdR2 : Array Nat := #[
  5, 14, 7, 0, 9, 2, 11, 4, 13, 6, 15, 8, 1, 10, 3, 12,
  6, 11, 3, 7, 0, 13, 5, 10, 14, 15, 8, 12, 4, 9, 1, 2,
  15, 5, 1, 3, 7, 14, 6, 9, 11, 8, 12, 2, 10, 0, 4, 13,
  8, 6, 4, 1, 3, 11, 15, 0, 5, 12, 2, 13, 9, 7, 10, 14,
  12, 15, 10, 4, 1, 5, 8, 7, 6, 2, 13, 14, 0, 3, 9, 11]

def rmdS1 : Array UInt32 := #[
  11, 14, 15, 12, 5, 8, 7, 9, 11, 13, 14, 15, 6, 7, 9, 8,
  7, 6, 8, 13, 11, 9, 7, 15, 7, 12, 15, 9, 11, 7, 13, 12,
  11, 13, 6, 7, 14, 9, 13, 15, 14, 8, 13, 6, 5, 12, 7, 5,
  11, 12, 14, 15, 14, 15, 9, 8, 9, 14, 5, 6, 8, 6, 5, 12,
  9, 15, 5, 11, 6, 8, 13, 12, 5, 12, 13, 14, 11, 8, 5, 6]

def rmdS2 : Array UInt32 := #[
  8, 9, 9, 11, 13, 15, 15, 5, 7, 7, 8, 11, 14, 14, 12, 6,
  9, 13, 15, 7, 12, 8, 9, 11, 7, 7, 12, 7, 6, 15, 13, 11,
  9, 7, 15, 11, 8, 6, 6, 14, 12, 13, 5, 14, 13, 13, 7, 5,
  15, 5, 8, 11, 14, 14, 6, 14, 6, 9, 12, 9, 12, 5, 15, 8,
  8, 5, 12, 9, 12, 5, 14, 6, 8, 13, 6, 5, 15, 13, 11, 11]

structure RmdSt where
  s0 : UInt32
  s1 : UInt32
  s2 : UInt32
  s3 : UInt32
  s4 : UInt32
  deriving DecidableEq, Repr

def rmdCompress (st : RmdSt) (block : List UInt8) : RmdSt := Id.run do
  let w := (wordsLE block).toArray
  let mut a1 := st.s0; let mut b1 := st.s1; let mut c1 := st.s2; let mut d1 := st.s3; let mut e1 := st.s4
  let mut a2 := st.s0; let mut b2 := st.s1; let mut c2 := st.s2; let mut d2 := st.s3; let mut e2 := st.s4
  for j in [0:80] do
    let f1v :=
      if j < 16 then rmdF1 b1 c1 d1
      else if j < 32 then rmdF2 b1 c1 d1
      else if j < 48 then rmdF3 b1 c1 d1
      else if j < 64 then rmdF4 b1 c1 d1
      else rmdF5 b1 c1 d1
    let k1v : UInt32 :=
      if j < 16 then 0x00000000
      else if j < 32 then 0x5a827999
      else if j < 48 then 0x6ed9eba1
      else if j < 64 then 0x8f1bbcdc
      else 0xa953fd4e
    let t1 := rotl (rmdS1.getD j 0) (a1 + f1v + w.getD (rmdR1.getD j 0) 0 + k1v) + e1
    a1 := e1; e1 := d1; d1 := rotl 10 c1; c1 := b1; b1 := t1
    let f2v :=
      if j < 16 then rmdF5 b2 c2 d2
      else if j < 32 then rmdF4 b2 c2 d2
      else if j < 48 then rmdF3 b2 c2 d2
      else if j < 64 then rmdF2 b2 c2 d2
      else rmdF1 b2 c2 d2
    let k2v : UInt32 :=
      if j < 16 then 0x50a28be6
      else if j < 32 then 0x5c4dd124
      else if j < 48 then 0x6d703ef3
      else if j < 64 then 0x7a6d76e9
      else 0x00000000
    let t2 := rotl (rmdS2.getD j 0) (a2 + f2v + w.getD (rmdR2.getD j 0) 0 + k2v) + e2
    a2 := e2; e2 := d2; d2 := rotl 10 c2; c2 := b2; b2 := t2
  let t := st.s1 + c1 + d2
  return ⟨t, st.s2 + d1 + e2, st.s3 + e1 + a2, st.s4 + a1 + b2, st.s0 + b1 + c2⟩

def ripemd160 (m : List UInt8) : List UInt8 :=
  let padLen := (64 + 55 - m.length % 64) % 64
  let padded := m ++ (0x80 :: List.replicate padLen 0) ++ Bytes.le64bytes (UInt64.ofNat (8 * m.length))
  let iv : RmdSt := ⟨0x67452301, 0xefcdab89, 0x98badcfe, 0x10325476, 0xc3d2e1f0⟩
  let st := (blocks (padded.length / 64) padded).foldl rmdCompress iv
  Bytes.le32bytes st.s0 ++ Bytes.le32bytes st.s1 ++ Bytes.le32bytes st.s2 ++ Bytes.le32bytes st.s3 ++ Bytes.le32bytes st.s4

def hash160 (m : List UInt8) : List UInt8 := ripemd160 (sha256 m)

def sha1Compress (st : RmdSt) (block : List UInt8) : RmdSt := Id.run do
  let w0 := (wordsBE block).toArray
  let mut w : Array UInt32 := Array.mkEmpty 80
  for i in [0:16] do
    w := w.push (w0.getD i 0)
  for i in [16:80] do
    let wi := rotl 1 (w.getD (i - 3) 0 ^^^ w.getD (i - 8) 0 ^^^ w.getD (i - 14) 0 ^^^ w.getD (i - 16) 0)
    w := w.push wi
  let mut a := st.s0; let mut b := st.s1; let mut c := st.s2; let mut d := st.s3; let mut e := st.s4
  for i in [0:80] do
    let (fv, kv) : UInt32 × UInt32 :=
      if i < 20 then (d ^^^ (b &&& (c ^^^ d)), 0x5a827999)
      else if i < 40 then (b ^^^ c ^^^ d, 0x6ed9eba1)
      else if i < 60 then ((b &&& c) ||| (d &&& (b ||| c)), 0x8f1bbcdc)
      else (b ^^^ c ^^^ d, 0xca62c1d6)
    let tmp := rotl 5 a + fv + e + kv + w.getD i 0
    e := d; d := c; c := rotl 30 b; b := a; a := tmp
  return ⟨st.s0 + a, st.s1 + b, st.s2 + c, st.s3 + d, st.s4 + e⟩

def sha1 (m : List UInt8) : List UInt8 :=
  let padded := pad m
  let iv : RmdSt := ⟨0x67452301, 0xefcdab89, 0x98badcfe, 0x10325476, 0xc3d2e1f0⟩
  let st := (blocks (padded.length / 64) padded).foldl sha1Compress iv
  Bytes.be32bytes st.s0 ++ Bytes.be32bytes st.s1 ++ Bytes.be32bytes st.s2 ++ Bytes.be32bytes st.s3 ++ Bytes.be32bytes st.s4

end Sha256
