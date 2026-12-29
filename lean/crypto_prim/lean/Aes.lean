namespace Aes

def aesBlockSize : Nat := 16

def aes256KeySize : Nat := 32

def sboxRows : Array (Array UInt8) :=
  #[#[0x63, 0x7c, 0x77, 0x7b, 0xf2, 0x6b, 0x6f, 0xc5, 0x30, 0x01, 0x67, 0x2b, 0xfe, 0xd7, 0xab, 0x76],
    #[0xca, 0x82, 0xc9, 0x7d, 0xfa, 0x59, 0x47, 0xf0, 0xad, 0xd4, 0xa2, 0xaf, 0x9c, 0xa4, 0x72, 0xc0],
    #[0xb7, 0xfd, 0x93, 0x26, 0x36, 0x3f, 0xf7, 0xcc, 0x34, 0xa5, 0xe5, 0xf1, 0x71, 0xd8, 0x31, 0x15],
    #[0x04, 0xc7, 0x23, 0xc3, 0x18, 0x96, 0x05, 0x9a, 0x07, 0x12, 0x80, 0xe2, 0xeb, 0x27, 0xb2, 0x75],
    #[0x09, 0x83, 0x2c, 0x1a, 0x1b, 0x6e, 0x5a, 0xa0, 0x52, 0x3b, 0xd6, 0xb3, 0x29, 0xe3, 0x2f, 0x84],
    #[0x53, 0xd1, 0x00, 0xed, 0x20, 0xfc, 0xb1, 0x5b, 0x6a, 0xcb, 0xbe, 0x39, 0x4a, 0x4c, 0x58, 0xcf],
    #[0xd0, 0xef, 0xaa, 0xfb, 0x43, 0x4d, 0x33, 0x85, 0x45, 0xf9, 0x02, 0x7f, 0x50, 0x3c, 0x9f, 0xa8],
    #[0x51, 0xa3, 0x40, 0x8f, 0x92, 0x9d, 0x38, 0xf5, 0xbc, 0xb6, 0xda, 0x21, 0x10, 0xff, 0xf3, 0xd2],
    #[0xcd, 0x0c, 0x13, 0xec, 0x5f, 0x97, 0x44, 0x17, 0xc4, 0xa7, 0x7e, 0x3d, 0x64, 0x5d, 0x19, 0x73],
    #[0x60, 0x81, 0x4f, 0xdc, 0x22, 0x2a, 0x90, 0x88, 0x46, 0xee, 0xb8, 0x14, 0xde, 0x5e, 0x0b, 0xdb],
    #[0xe0, 0x32, 0x3a, 0x0a, 0x49, 0x06, 0x24, 0x5c, 0xc2, 0xd3, 0xac, 0x62, 0x91, 0x95, 0xe4, 0x79],
    #[0xe7, 0xc8, 0x37, 0x6d, 0x8d, 0xd5, 0x4e, 0xa9, 0x6c, 0x56, 0xf4, 0xea, 0x65, 0x7a, 0xae, 0x08],
    #[0xba, 0x78, 0x25, 0x2e, 0x1c, 0xa6, 0xb4, 0xc6, 0xe8, 0xdd, 0x74, 0x1f, 0x4b, 0xbd, 0x8b, 0x8a],
    #[0x70, 0x3e, 0xb5, 0x66, 0x48, 0x03, 0xf6, 0x0e, 0x61, 0x35, 0x57, 0xb9, 0x86, 0xc1, 0x1d, 0x9e],
    #[0xe1, 0xf8, 0x98, 0x11, 0x69, 0xd9, 0x8e, 0x94, 0x9b, 0x1e, 0x87, 0xe9, 0xce, 0x55, 0x28, 0xdf],
    #[0x8c, 0xa1, 0x89, 0x0d, 0xbf, 0xe6, 0x42, 0x68, 0x41, 0x99, 0x2d, 0x0f, 0xb0, 0x54, 0xbb, 0x16]]

def invSboxRows : Array (Array UInt8) :=
  #[#[0x52, 0x09, 0x6a, 0xd5, 0x30, 0x36, 0xa5, 0x38, 0xbf, 0x40, 0xa3, 0x9e, 0x81, 0xf3, 0xd7, 0xfb],
    #[0x7c, 0xe3, 0x39, 0x82, 0x9b, 0x2f, 0xff, 0x87, 0x34, 0x8e, 0x43, 0x44, 0xc4, 0xde, 0xe9, 0xcb],
    #[0x54, 0x7b, 0x94, 0x32, 0xa6, 0xc2, 0x23, 0x3d, 0xee, 0x4c, 0x95, 0x0b, 0x42, 0xfa, 0xc3, 0x4e],
    #[0x08, 0x2e, 0xa1, 0x66, 0x28, 0xd9, 0x24, 0xb2, 0x76, 0x5b, 0xa2, 0x49, 0x6d, 0x8b, 0xd1, 0x25],
    #[0x72, 0xf8, 0xf6, 0x64, 0x86, 0x68, 0x98, 0x16, 0xd4, 0xa4, 0x5c, 0xcc, 0x5d, 0x65, 0xb6, 0x92],
    #[0x6c, 0x70, 0x48, 0x50, 0xfd, 0xed, 0xb9, 0xda, 0x5e, 0x15, 0x46, 0x57, 0xa7, 0x8d, 0x9d, 0x84],
    #[0x90, 0xd8, 0xab, 0x00, 0x8c, 0xbc, 0xd3, 0x0a, 0xf7, 0xe4, 0x58, 0x05, 0xb8, 0xb3, 0x45, 0x06],
    #[0xd0, 0x2c, 0x1e, 0x8f, 0xca, 0x3f, 0x0f, 0x02, 0xc1, 0xaf, 0xbd, 0x03, 0x01, 0x13, 0x8a, 0x6b],
    #[0x3a, 0x91, 0x11, 0x41, 0x4f, 0x67, 0xdc, 0xea, 0x97, 0xf2, 0xcf, 0xce, 0xf0, 0xb4, 0xe6, 0x73],
    #[0x96, 0xac, 0x74, 0x22, 0xe7, 0xad, 0x35, 0x85, 0xe2, 0xf9, 0x37, 0xe8, 0x1c, 0x75, 0xdf, 0x6e],
    #[0x47, 0xf1, 0x1a, 0x71, 0x1d, 0x29, 0xc5, 0x89, 0x6f, 0xb7, 0x62, 0x0e, 0xaa, 0x18, 0xbe, 0x1b],
    #[0xfc, 0x56, 0x3e, 0x4b, 0xc6, 0xd2, 0x79, 0x20, 0x9a, 0xdb, 0xc0, 0xfe, 0x78, 0xcd, 0x5a, 0xf4],
    #[0x1f, 0xdd, 0xa8, 0x33, 0x88, 0x07, 0xc7, 0x31, 0xb1, 0x12, 0x10, 0x59, 0x27, 0x80, 0xec, 0x5f],
    #[0x60, 0x51, 0x7f, 0xa9, 0x19, 0xb5, 0x4a, 0x0d, 0x2d, 0xe5, 0x7a, 0x9f, 0x93, 0xc9, 0x9c, 0xef],
    #[0xa0, 0xe0, 0x3b, 0x4d, 0xae, 0x2a, 0xf5, 0xb0, 0xc8, 0xeb, 0xbb, 0x3c, 0x83, 0x53, 0x99, 0x61],
    #[0x17, 0x2b, 0x04, 0x7e, 0xba, 0x77, 0xd6, 0x26, 0xe1, 0x69, 0x14, 0x63, 0x55, 0x21, 0x0c, 0x7d]]

def sbox (x : UInt8) : UInt8 :=
  (sboxRows.getD (x.toNat / 16) #[]).getD (x.toNat % 16) 0

def invSbox (x : UInt8) : UInt8 :=
  (invSboxRows.getD (x.toNat / 16) #[]).getD (x.toNat % 16) 0

structure Block where
  b0 : UInt8
  b1 : UInt8
  b2 : UInt8
  b3 : UInt8
  b4 : UInt8
  b5 : UInt8
  b6 : UInt8
  b7 : UInt8
  b8 : UInt8
  b9 : UInt8
  b10 : UInt8
  b11 : UInt8
  b12 : UInt8
  b13 : UInt8
  b14 : UInt8
  b15 : UInt8
  deriving DecidableEq, Repr

def Block.ofBytes (bs : List UInt8) : Block :=
  ⟨bs.getD 0 0, bs.getD 1 0, bs.getD 2 0, bs.getD 3 0,
   bs.getD 4 0, bs.getD 5 0, bs.getD 6 0, bs.getD 7 0,
   bs.getD 8 0, bs.getD 9 0, bs.getD 10 0, bs.getD 11 0,
   bs.getD 12 0, bs.getD 13 0, bs.getD 14 0, bs.getD 15 0⟩

def Block.toBytes (s : Block) : List UInt8 :=
  [s.b0, s.b1, s.b2, s.b3, s.b4, s.b5, s.b6, s.b7,
   s.b8, s.b9, s.b10, s.b11, s.b12, s.b13, s.b14, s.b15]

def addRoundKey (s rk : Block) : Block :=
  ⟨s.b0 ^^^ rk.b0, s.b1 ^^^ rk.b1, s.b2 ^^^ rk.b2, s.b3 ^^^ rk.b3,
   s.b4 ^^^ rk.b4, s.b5 ^^^ rk.b5, s.b6 ^^^ rk.b6, s.b7 ^^^ rk.b7,
   s.b8 ^^^ rk.b8, s.b9 ^^^ rk.b9, s.b10 ^^^ rk.b10, s.b11 ^^^ rk.b11,
   s.b12 ^^^ rk.b12, s.b13 ^^^ rk.b13, s.b14 ^^^ rk.b14, s.b15 ^^^ rk.b15⟩

def subBytes (s : Block) : Block :=
  ⟨sbox s.b0, sbox s.b1, sbox s.b2, sbox s.b3,
   sbox s.b4, sbox s.b5, sbox s.b6, sbox s.b7,
   sbox s.b8, sbox s.b9, sbox s.b10, sbox s.b11,
   sbox s.b12, sbox s.b13, sbox s.b14, sbox s.b15⟩

def invSubBytes (s : Block) : Block :=
  ⟨invSbox s.b0, invSbox s.b1, invSbox s.b2, invSbox s.b3,
   invSbox s.b4, invSbox s.b5, invSbox s.b6, invSbox s.b7,
   invSbox s.b8, invSbox s.b9, invSbox s.b10, invSbox s.b11,
   invSbox s.b12, invSbox s.b13, invSbox s.b14, invSbox s.b15⟩

def shiftRows (s : Block) : Block :=
  ⟨s.b0, s.b5, s.b10, s.b15,
   s.b4, s.b9, s.b14, s.b3,
   s.b8, s.b13, s.b2, s.b7,
   s.b12, s.b1, s.b6, s.b11⟩

def invShiftRows (s : Block) : Block :=
  ⟨s.b0, s.b13, s.b10, s.b7,
   s.b4, s.b1, s.b14, s.b11,
   s.b8, s.b5, s.b2, s.b15,
   s.b12, s.b9, s.b6, s.b3⟩

def xtime (a : UInt8) : UInt8 :=
  (a <<< 1) ^^^ (if (a &&& 0x80) != 0 then 0x1b else 0)

def gfMul2 (a : UInt8) : UInt8 := xtime a

def gfMul3 (a : UInt8) : UInt8 := xtime a ^^^ a

def gfMul9 (a : UInt8) : UInt8 := xtime (xtime (xtime a)) ^^^ a

def gfMul11 (a : UInt8) : UInt8 := xtime (xtime (xtime a) ^^^ a) ^^^ a

def gfMul13 (a : UInt8) : UInt8 := xtime (xtime (xtime a ^^^ a)) ^^^ a

def gfMul14 (a : UInt8) : UInt8 := xtime (xtime (xtime a ^^^ a) ^^^ a)

def mixCol (a0 a1 a2 a3 : UInt8) : UInt8 × UInt8 × UInt8 × UInt8 :=
  (gfMul2 a0 ^^^ gfMul3 a1 ^^^ a2 ^^^ a3,
   a0 ^^^ gfMul2 a1 ^^^ gfMul3 a2 ^^^ a3,
   a0 ^^^ a1 ^^^ gfMul2 a2 ^^^ gfMul3 a3,
   gfMul3 a0 ^^^ a1 ^^^ a2 ^^^ gfMul2 a3)

def invMixCol (a0 a1 a2 a3 : UInt8) : UInt8 × UInt8 × UInt8 × UInt8 :=
  (gfMul14 a0 ^^^ gfMul11 a1 ^^^ gfMul13 a2 ^^^ gfMul9 a3,
   gfMul9 a0 ^^^ gfMul14 a1 ^^^ gfMul11 a2 ^^^ gfMul13 a3,
   gfMul13 a0 ^^^ gfMul9 a1 ^^^ gfMul14 a2 ^^^ gfMul11 a3,
   gfMul11 a0 ^^^ gfMul13 a1 ^^^ gfMul9 a2 ^^^ gfMul14 a3)

def mixColumns (s : Block) : Block :=
  let (c0, c1, c2, c3) := mixCol s.b0 s.b1 s.b2 s.b3
  let (c4, c5, c6, c7) := mixCol s.b4 s.b5 s.b6 s.b7
  let (c8, c9, c10, c11) := mixCol s.b8 s.b9 s.b10 s.b11
  let (c12, c13, c14, c15) := mixCol s.b12 s.b13 s.b14 s.b15
  ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15⟩

def invMixColumns (s : Block) : Block :=
  let (c0, c1, c2, c3) := invMixCol s.b0 s.b1 s.b2 s.b3
  let (c4, c5, c6, c7) := invMixCol s.b4 s.b5 s.b6 s.b7
  let (c8, c9, c10, c11) := invMixCol s.b8 s.b9 s.b10 s.b11
  let (c12, c13, c14, c15) := invMixCol s.b12 s.b13 s.b14 s.b15
  ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15⟩

structure Word where
  w0 : UInt8
  w1 : UInt8
  w2 : UInt8
  w3 : UInt8
  deriving DecidableEq, Repr

def Word.xor (a b : Word) : Word :=
  ⟨a.w0 ^^^ b.w0, a.w1 ^^^ b.w1, a.w2 ^^^ b.w2, a.w3 ^^^ b.w3⟩

def rotWord (w : Word) : Word := ⟨w.w1, w.w2, w.w3, w.w0⟩

def subWord (w : Word) : Word := ⟨sbox w.w0, sbox w.w1, sbox w.w2, sbox w.w3⟩

def rconByte (i : Nat) : UInt8 :=
  match i with
  | 1 => 0x01
  | 2 => 0x02
  | 3 => 0x04
  | 4 => 0x08
  | 5 => 0x10
  | 6 => 0x20
  | 7 => 0x40
  | _ => 0x00

def wordsToBlock (c0 c1 c2 c3 : Word) : Block :=
  ⟨c0.w0, c0.w1, c0.w2, c0.w3,
   c1.w0, c1.w1, c1.w2, c1.w3,
   c2.w0, c2.w1, c2.w2, c2.w3,
   c3.w0, c3.w1, c3.w2, c3.w3⟩

structure RoundKeys where
  rk0 : Block
  rk1 : Block
  rk2 : Block
  rk3 : Block
  rk4 : Block
  rk5 : Block
  rk6 : Block
  rk7 : Block
  rk8 : Block
  rk9 : Block
  rk10 : Block
  rk11 : Block
  rk12 : Block
  rk13 : Block
  rk14 : Block
  deriving DecidableEq, Repr

def expandKey256 (key : List UInt8) : RoundKeys := Id.run do
  let g (i : Nat) := key.getD i 0
  let mut w : Array Word := Array.mkEmpty 60
  for i in [0:8] do
    w := w.push ⟨g (4 * i), g (4 * i + 1), g (4 * i + 2), g (4 * i + 3)⟩
  for i in [8:60] do
    let prev := w.getD (i - 1) ⟨0, 0, 0, 0⟩
    let prev8 := w.getD (i - 8) ⟨0, 0, 0, 0⟩
    let t :=
      if i % 8 == 0 then
        let s := subWord (rotWord prev)
        ⟨s.w0 ^^^ rconByte (i / 8), s.w1, s.w2, s.w3⟩
      else if i % 8 == 4 then
        subWord prev
      else
        prev
    w := w.push (prev8.xor t)
  let rk (r : Nat) :=
    wordsToBlock
      (w.getD (4 * r) ⟨0, 0, 0, 0⟩)
      (w.getD (4 * r + 1) ⟨0, 0, 0, 0⟩)
      (w.getD (4 * r + 2) ⟨0, 0, 0, 0⟩)
      (w.getD (4 * r + 3) ⟨0, 0, 0, 0⟩)
  return ⟨rk 0, rk 1, rk 2, rk 3, rk 4, rk 5, rk 6, rk 7,
          rk 8, rk 9, rk 10, rk 11, rk 12, rk 13, rk 14⟩

def encRound (rk s : Block) : Block :=
  addRoundKey (mixColumns (shiftRows (subBytes s))) rk

def decRound (rk s : Block) : Block :=
  invSubBytes (invShiftRows (invMixColumns (addRoundKey s rk)))

def aes256EncryptBlock (rks : RoundKeys) (pt : Block) : Block :=
  let s0 := addRoundKey pt rks.rk0
  let s1 := encRound rks.rk1 s0
  let s2 := encRound rks.rk2 s1
  let s3 := encRound rks.rk3 s2
  let s4 := encRound rks.rk4 s3
  let s5 := encRound rks.rk5 s4
  let s6 := encRound rks.rk6 s5
  let s7 := encRound rks.rk7 s6
  let s8 := encRound rks.rk8 s7
  let s9 := encRound rks.rk9 s8
  let s10 := encRound rks.rk10 s9
  let s11 := encRound rks.rk11 s10
  let s12 := encRound rks.rk12 s11
  let s13 := encRound rks.rk13 s12
  addRoundKey (shiftRows (subBytes s13)) rks.rk14

def aes256DecryptBlock (rks : RoundKeys) (ct : Block) : Block :=
  let s13 := invSubBytes (invShiftRows (addRoundKey ct rks.rk14))
  let s12 := decRound rks.rk13 s13
  let s11 := decRound rks.rk12 s12
  let s10 := decRound rks.rk11 s11
  let s9 := decRound rks.rk10 s10
  let s8 := decRound rks.rk9 s9
  let s7 := decRound rks.rk8 s8
  let s6 := decRound rks.rk7 s7
  let s5 := decRound rks.rk6 s6
  let s4 := decRound rks.rk5 s5
  let s3 := decRound rks.rk4 s4
  let s2 := decRound rks.rk3 s3
  let s1 := decRound rks.rk2 s2
  let s0 := decRound rks.rk1 s1
  addRoundKey s0 rks.rk0

structure AES256Encrypt where
  rks : RoundKeys
  deriving DecidableEq, Repr

def AES256Encrypt.init (key : List UInt8) : AES256Encrypt :=
  ⟨expandKey256 key⟩

def AES256Encrypt.encrypt (ctx : AES256Encrypt) (plaintext : List UInt8) : List UInt8 :=
  (aes256EncryptBlock ctx.rks (Block.ofBytes plaintext)).toBytes

structure AES256Decrypt where
  rks : RoundKeys
  deriving DecidableEq, Repr

def AES256Decrypt.init (key : List UInt8) : AES256Decrypt :=
  ⟨expandKey256 key⟩

def AES256Decrypt.decrypt (ctx : AES256Decrypt) (ciphertext : List UInt8) : List UInt8 :=
  (aes256DecryptBlock ctx.rks (Block.ofBytes ciphertext)).toBytes

def toBlocks : Nat → List UInt8 → List Block
  | 0, _ => []
  | n + 1, bs => Block.ofBytes (bs.take 16) :: toBlocks n (bs.drop 16)

def fromBlocks : List Block → List UInt8
  | [] => []
  | b :: rest => b.toBytes ++ fromBlocks rest

def padPkcs7 (pt : List UInt8) : List UInt8 :=
  let padLen := 16 - pt.length % 16
  pt ++ List.replicate padLen (UInt8.ofNat padLen)

def unpadPkcs7 (raw : List UInt8) : Option (List UInt8) :=
  match raw.getLast? with
  | none => none
  | some last =>
    let p := last.toNat
    if p == 0 || p > 16 || p > raw.length then none
    else
      let tail := raw.drop (raw.length - p)
      if tail.all (· == last) then
        some (raw.take (raw.length - p))
      else
        none

def cbcEncryptBlocks (rks : RoundKeys) (prev : Block) : List Block → List Block
  | [] => []
  | pt :: rest =>
    let ct := aes256EncryptBlock rks (addRoundKey pt prev)
    ct :: cbcEncryptBlocks rks ct rest

def cbcDecryptBlocks (rks : RoundKeys) (prev : Block) : List Block → List Block
  | [] => []
  | ct :: rest =>
    let pt := addRoundKey (aes256DecryptBlock rks ct) prev
    pt :: cbcDecryptBlocks rks ct rest

def cbcEncrypt (enc : AES256Encrypt) (iv : List UInt8) (pad : Bool) (data : List UInt8) : List UInt8 :=
  if data.isEmpty then []
  else if !pad && data.length % 16 != 0 then []
  else
    let input := if pad then padPkcs7 data else data
    let blks := toBlocks (input.length / 16) input
    fromBlocks (cbcEncryptBlocks enc.rks (Block.ofBytes iv) blks)

def cbcDecrypt (dec : AES256Decrypt) (iv : List UInt8) (pad : Bool) (data : List UInt8) : Option (List UInt8) :=
  if data.isEmpty || data.length % 16 != 0 then none
  else
    let blks := toBlocks (data.length / 16) data
    let raw := fromBlocks (cbcDecryptBlocks dec.rks (Block.ofBytes iv) blks)
    if pad then unpadPkcs7 raw else some raw

structure AES256CBCEncrypt where
  enc : AES256Encrypt
  iv : List UInt8
  pad : Bool
  deriving DecidableEq, Repr

def AES256CBCEncrypt.init (key iv : List UInt8) (pad : Bool) : AES256CBCEncrypt :=
  ⟨AES256Encrypt.init key, iv, pad⟩

def AES256CBCEncrypt.encrypt (ctx : AES256CBCEncrypt) (data : List UInt8) : List UInt8 :=
  cbcEncrypt ctx.enc ctx.iv ctx.pad data

structure AES256CBCDecrypt where
  dec : AES256Decrypt
  iv : List UInt8
  pad : Bool
  deriving DecidableEq, Repr

def AES256CBCDecrypt.init (key iv : List UInt8) (pad : Bool) : AES256CBCDecrypt :=
  ⟨AES256Decrypt.init key, iv, pad⟩

def AES256CBCDecrypt.decrypt (ctx : AES256CBCDecrypt) (data : List UInt8) : Option (List UInt8) :=
  cbcDecrypt ctx.dec ctx.iv ctx.pad data

end Aes
