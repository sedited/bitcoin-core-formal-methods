import Common.Bytes

namespace Sha256

def K : Array UInt32 :=
  #[0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
    0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
    0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
    0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
    0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
    0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
    0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
    0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2]

structure St where
  a : UInt32
  b : UInt32
  c : UInt32
  d : UInt32
  e : UInt32
  f : UInt32
  g : UInt32
  h : UInt32
  deriving DecidableEq, Repr

def IV : St := ⟨0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19⟩

def rotr (n : UInt32) (x : UInt32) : UInt32 := (x >>> n) ||| (x <<< (32 - n))

def rotl (n : UInt32) (x : UInt32) : UInt32 := (x <<< n) ||| (x >>> (32 - n))

def Ch (x y z : UInt32) : UInt32 := (x &&& y) ^^^ (~~~x &&& z)

def Maj (x y z : UInt32) : UInt32 := (x &&& y) ^^^ (x &&& z) ^^^ (y &&& z)

def Sigma0 (x : UInt32) : UInt32 := rotr 2 x ^^^ rotr 13 x ^^^ rotr 22 x

def Sigma1 (x : UInt32) : UInt32 := rotr 6 x ^^^ rotr 11 x ^^^ rotr 25 x

def sigma0 (x : UInt32) : UInt32 := rotr 7 x ^^^ rotr 18 x ^^^ (x >>> 3)

def sigma1 (x : UInt32) : UInt32 := rotr 17 x ^^^ rotr 19 x ^^^ (x >>> 10)

def be32 (b0 b1 b2 b3 : UInt8) : UInt32 :=
  (b0.toUInt32 <<< 24) ||| (b1.toUInt32 <<< 16) ||| (b2.toUInt32 <<< 8) ||| b3.toUInt32

def le32w (b0 b1 b2 b3 : UInt8) : UInt32 :=
  b0.toUInt32 ||| (b1.toUInt32 <<< 8) ||| (b2.toUInt32 <<< 16) ||| (b3.toUInt32 <<< 24)

def wordsBE : List UInt8 → List UInt32
  | b0 :: b1 :: b2 :: b3 :: r => be32 b0 b1 b2 b3 :: wordsBE r
  | _ => []

def wordsLE : List UInt8 → List UInt32
  | b0 :: b1 :: b2 :: b3 :: r => le32w b0 b1 b2 b3 :: wordsLE r
  | _ => []

def compressWords (H : St) (w0 : Array UInt32) : St := Id.run do
  let mut w : Array UInt32 := Array.mkEmpty 64
  for i in [0:16] do
    w := w.push (w0.getD i 0)
  for i in [16:64] do
    let wi := sigma1 (w.getD (i - 2) 0) + w.getD (i - 7) 0 + sigma0 (w.getD (i - 15) 0) + w.getD (i - 16) 0
    w := w.push wi
  let mut a := H.a
  let mut b := H.b
  let mut c := H.c
  let mut d := H.d
  let mut e := H.e
  let mut f := H.f
  let mut g := H.g
  let mut h := H.h
  for i in [0:64] do
    let t1 := h + Sigma1 e + Ch e f g + K.getD i 0 + w.getD i 0
    let t2 := Sigma0 a + Maj a b c
    h := g; g := f; f := e; e := d + t1
    d := c; c := b; b := a; a := t1 + t2
  return ⟨a + H.a, b + H.b, c + H.c, d + H.d, e + H.e, f + H.f, g + H.g, h + H.h⟩

def compress (H : St) (block : List UInt8) : St :=
  compressWords H (wordsBE block).toArray

def blocks : Nat → List UInt8 → List (List UInt8)
  | 0, _ => []
  | n + 1, m => m.take 64 :: blocks n (m.drop 64)

def hashBlocks (H : St) (m : List UInt8) : St :=
  (blocks (m.length / 64) m).foldl compress H

def padTail (L : Nat) : List UInt8 :=
  0x80 :: List.replicate ((64 + 55 - L % 64) % 64) 0 ++ Bytes.be64bytes (8 * L)

def pad (m : List UInt8) : List UInt8 := m ++ padTail m.length

def digest (s : St) : List UInt8 :=
  Bytes.be32bytes s.a ++ Bytes.be32bytes s.b ++ Bytes.be32bytes s.c ++ Bytes.be32bytes s.d ++
  Bytes.be32bytes s.e ++ Bytes.be32bytes s.f ++ Bytes.be32bytes s.g ++ Bytes.be32bytes s.h

def sha256 (m : List UInt8) : List UInt8 := digest (hashBlocks IV (pad m))

def hash256 (m : List UInt8) : List UInt8 := sha256 (sha256 m)

def sha256d (m : List UInt8) : List UInt8 := hash256 m

def ascii (s : String) : List UInt8 := s.toList.map fun c => c.toNat.toUInt8

def taggedHash (tag : String) (m : List UInt8) : List UInt8 :=
  let t := sha256 (ascii tag)
  sha256 (t ++ t ++ m)

structure HashWriter where
  st : St
  buf : List UInt8
  bytes : Nat
  deriving DecidableEq, Repr

def HashWriter.empty : HashWriter := ⟨IV, [], 0⟩

def processFullBlocks (H : St) (m : List UInt8) : St × List UInt8 :=
  let n := m.length / 64
  (hashBlocks H (m.take (n * 64)), m.drop (n * 64))

def HashWriter.write (hw : HashWriter) (data : List UInt8) : HashWriter :=
  let combined := hw.buf ++ data
  let (st', rem) := processFullBlocks hw.st combined
  ⟨st', rem, hw.bytes + data.length⟩

def HashWriter.getSha256 (hw : HashWriter) : List UInt8 :=
  digest (hashBlocks hw.st (hw.buf ++ padTail hw.bytes))

def HashWriter.getHash (hw : HashWriter) : List UInt8 :=
  sha256 hw.getSha256

def HashWriter.tagged (tag : String) : HashWriter :=
  let t := sha256 (ascii tag)
  HashWriter.empty.write (t ++ t)

theorem digest_length (s : St) : (digest s).length = 32 := by
  unfold digest Bytes.be32bytes
  rfl

theorem sha256_length (m : List UInt8) : (sha256 m).length = 32 :=
  digest_length _

theorem hash256_length (m : List UInt8) : (hash256 m).length = 32 :=
  sha256_length _

theorem blocks_append (a b : List UInt8) (ha : a.length % 64 = 0) :
    blocks ((a ++ b).length / 64) (a ++ b) = blocks (a.length / 64) a ++ blocks (b.length / 64) b := by
  have hk : ∃ k, a.length = 64 * k := ⟨a.length / 64, by omega⟩
  rcases hk with ⟨k, hlen⟩
  induction k generalizing a with
  | zero =>
    have ha0 : a = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst ha0
    simp [blocks]
  | succ k ih =>
    have hlen' : a.length = 64 * k + 64 := by omega
    have hdiv1 : (a ++ b).length / 64 = (a.drop 64 ++ b).length / 64 + 1 := by
      simp only [List.length_append, List.length_drop]; omega
    have hdiv2 : a.length / 64 = (a.drop 64).length / 64 + 1 := by
      simp only [List.length_drop]; omega
    have htake : (a ++ b).take 64 = a.take 64 := by
      rw [List.take_append_of_le_length (by omega)]
    have hdrop : (a ++ b).drop 64 = a.drop 64 ++ b := by
      rw [List.drop_append_of_le_length (by omega)]
    rw [hdiv1, hdiv2, blocks, blocks, htake, hdrop, List.cons_append]
    congr 1
    exact ih (a.drop 64) (by simp [List.length_drop]; omega) (by simp [List.length_drop]; omega)

theorem hashBlocks_append (H : St) (a b : List UInt8) (ha : a.length % 64 = 0) :
    hashBlocks H (a ++ b) = hashBlocks (hashBlocks H a) b := by
  unfold hashBlocks
  rw [blocks_append a b ha, List.foldl_append]

def HashWriter.Valid (hw : HashWriter) (msg : List UInt8) : Prop :=
  hw.bytes = msg.length ∧
  hw.buf = msg.drop (msg.length / 64 * 64) ∧
  hw.st = hashBlocks IV (msg.take (msg.length / 64 * 64))

theorem HashWriter.empty_valid : HashWriter.empty.Valid [] := by
  simp [Valid, empty, hashBlocks, blocks]

theorem HashWriter.write_valid {hw : HashWriter} {msg : List UInt8}
    (hv : hw.Valid msg) (data : List UInt8) :
    (hw.write data).Valid (msg ++ data) := by
  rcases hv with ⟨hbytes, hbuf, hst⟩
  let p := msg.length / 64 * 64
  have hp_le : p ≤ msg.length := by omega
  have hp_mod : p % 64 = 0 := by omega
  have hprefix_len : (msg.take p).length = p := by rw [List.length_take]; omega
  have hcomb : msg.take p ++ (msg.drop p ++ data) = msg ++ data := by
    rw [← List.append_assoc, List.take_append_drop]
  let comb := msg.drop p ++ data
  let q := comb.length / 64 * 64
  have hq_le : q ≤ comb.length := by omega
  have hcomb_len : comb.length = msg.length - p + data.length := by
    simp [comb, List.length_drop]
  have htot : (msg ++ data).length / 64 * 64 = p + q := by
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
  have hcomb_take_mod : (msg.take p).length % 64 = 0 := by rw [hprefix_len]; exact hp_mod
  refine ⟨?_, ?_, ?_⟩
  · simp [write, processFullBlocks, hbytes]
  · simp only [write, processFullBlocks, hbuf, htot, hdrop_eq, comb, q, p]
  · simp only [write, processFullBlocks, hbuf, hst, htot, htake_eq, comb, q, p]
    rw [hashBlocks_append IV (msg.take p) (comb.take q) hcomb_take_mod]

theorem HashWriter.getSha256_valid {hw : HashWriter} {msg : List UInt8}
    (hv : hw.Valid msg) : hw.getSha256 = sha256 msg := by
  rcases hv with ⟨hbytes, hbuf, hst⟩
  let p := msg.length / 64 * 64
  have hp_le : p ≤ msg.length := by omega
  have hprefix_len : (msg.take p).length = p := by rw [List.length_take]; omega
  have hprefix_mod : (msg.take p).length % 64 = 0 := by rw [hprefix_len]; omega
  unfold getSha256 sha256 pad
  rw [hbytes, hbuf, hst]
  rw [← hashBlocks_append IV (msg.take p) (msg.drop p ++ padTail msg.length) hprefix_mod]
  rw [← List.append_assoc, List.take_append_drop]

theorem HashWriter.getHash_valid {hw : HashWriter} {msg : List UInt8}
    (hv : hw.Valid msg) : hw.getHash = hash256 msg := by
  unfold getHash hash256
  rw [getSha256_valid hv]

def readBE32 (b : ByteArray) (off : Nat) : UInt32 :=
  be32 (b.data.getD off 0) (b.data.getD (off + 1) 0) (b.data.getD (off + 2) 0) (b.data.getD (off + 3) 0)

def pushBE32 (b : ByteArray) (x : UInt32) : ByteArray :=
  (((b.push (x >>> 24).toUInt8).push (x >>> 16).toUInt8).push (x >>> 8).toUInt8).push x.toUInt8

def pushBE64 (b : ByteArray) (x : UInt64) : ByteArray :=
  let hi : UInt32 := (x >>> 32).toUInt32
  let lo : UInt32 := x.toUInt32
  pushBE32 (pushBE32 b hi) lo

def sha256Pad (msg : ByteArray) : ByteArray := Id.run do
  let bitLen : UInt64 := UInt64.ofNat (msg.size * 8)
  let mut b := msg.push 0x80
  while b.size % 64 != 56 do
    b := b.push 0
  return pushBE64 b bitLen

def compressBlock (H : St) (blk : ByteArray) (off : Nat) : St := Id.run do
  let mut w0 : Array UInt32 := Array.mkEmpty 16
  for i in [0:16] do
    w0 := w0.push (readBE32 blk (off + 4 * i))
  return compressWords H w0

def sha256State (msg : ByteArray) : St := Id.run do
  let padded := sha256Pad msg
  let nBlocks := padded.size / 64
  let mut st := IV
  for i in [0:nBlocks] do
    st := compressBlock st padded (i * 64)
  return st

def sha256Bytes (msg : ByteArray) : ByteArray :=
  let st := sha256State msg
  let b0 := pushBE32 ByteArray.empty st.a
  let b1 := pushBE32 b0 st.b
  let b2 := pushBE32 b1 st.c
  let b3 := pushBE32 b2 st.d
  let b4 := pushBE32 b3 st.e
  let b5 := pushBE32 b4 st.f
  let b6 := pushBE32 b5 st.g
  pushBE32 b6 st.h

def hmacPads (key : ByteArray) : ByteArray × ByteArray := Id.run do
  let k0 := if key.size > 64 then sha256Bytes key else key
  let mut ipad := ByteArray.empty
  let mut opad := ByteArray.empty
  for i in [0:64] do
    let kb : UInt8 := if i < k0.size then k0.data.getD i 0 else 0
    ipad := ipad.push (kb ^^^ 0x36)
    opad := opad.push (kb ^^^ 0x5c)
  return (ipad, opad)

def hmacSha256 (key data : ByteArray) : ByteArray :=
  let (ipad, opad) := hmacPads key
  sha256Bytes (opad ++ sha256Bytes (ipad ++ data))

theorem pushBE32_size (b : ByteArray) (x : UInt32) :
    (pushBE32 b x).size = b.size + 4 := by
  simp [pushBE32, ByteArray.size_push]

theorem sha256Bytes_size (msg : ByteArray) : (sha256Bytes msg).size = 32 := by
  simp [sha256Bytes, pushBE32_size]

theorem hmacSha256_size (key data : ByteArray) : (hmacSha256 key data).size = 32 :=
  sha256Bytes_size _

end Sha256
