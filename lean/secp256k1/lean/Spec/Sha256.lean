namespace Spec

def K256 : List Nat := [
  0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
  0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
  0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
  0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
  0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
  0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
  0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
  0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2]

def H256 : List Nat := [0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19]

def w32 (x : Nat) : Nat := x % 2 ^ 32

def rotr (x k : Nat) : Nat := w32 (x >>> k ||| x <<< (32 - k))

def bsig0 (x : Nat) : Nat := rotr x 2 ^^^ rotr x 13 ^^^ rotr x 22

def bsig1 (x : Nat) : Nat := rotr x 6 ^^^ rotr x 11 ^^^ rotr x 25

def ssig0 (x : Nat) : Nat := rotr x 7 ^^^ rotr x 18 ^^^ (x >>> 3)

def ssig1 (x : Nat) : Nat := rotr x 17 ^^^ rotr x 19 ^^^ (x >>> 10)

def ch (x y z : Nat) : Nat := (x &&& y) ^^^ ((2 ^ 32 - 1 - x) &&& z)

def maj (x y z : Nat) : Nat := (x &&& y) ^^^ (x &&& z) ^^^ (y &&& z)

def padded (m : List UInt8) : List Nat :=
  let l := m.length
  let k := (55 + 64 - l % 64) % 64
  m.map UInt8.toNat ++ [0x80] ++ List.replicate k 0 ++ (List.range 8).map fun i => 8 * l / 256 ^ (7 - i) % 256

def words : List Nat → List Nat
  | a :: b :: c :: d :: t => (a * 2 ^ 24 + b * 2 ^ 16 + c * 2 ^ 8 + d) :: words t
  | _ => []

def blocks (l : List Nat) : List (List Nat) := (List.range (l.length / 16)).map fun i => (l.drop (16 * i)).take 16

def schedule (w : List Nat) : List Nat :=
  (List.range 48).foldl (fun w t => w ++ [w32 (ssig1 (w.getD (t + 14) 0) + w.getD (t + 9) 0 +
    ssig0 (w.getD (t + 1) 0) + w.getD t 0)]) w

def round (s : List Nat) (kw : Nat × Nat) : List Nat :=
  match s with
  | [a, b, c, d, e, f, g, h] =>
    let t1 := w32 (h + bsig1 e + ch e f g + kw.1 + kw.2)
    let t2 := w32 (bsig0 a + maj a b c)
    [w32 (t1 + t2), a, b, c, w32 (d + t1), e, f, g]
  | s => s

def compress (H : List Nat) (blk : List Nat) : List Nat :=
  let s := (K256.zip (schedule blk)).foldl round H
  (H.zip s).map fun x => w32 (x.1 + x.2)

def sha256 (m : List UInt8) : List UInt8 :=
  let H := (blocks (words (padded m))).foldl compress H256
  H.flatMap fun x => (List.range 4).map fun i => (x / 256 ^ (3 - i) % 256).toUInt8

def taggedHash (tag : String) (m : List UInt8) : List UInt8 :=
  let t := sha256 tag.toUTF8.toList
  sha256 (t ++ t ++ m)

end Spec
