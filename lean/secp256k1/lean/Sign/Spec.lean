import Spec.Std

namespace Spec

def xorB (a b : List UInt8) : List UInt8 := List.zipWith (· ^^^ ·) a b

def hmacSha256 (key msg : List UInt8) : List UInt8 :=
  let k := if key.length ≤ 64 then key else sha256 key
  let k0 := k ++ List.replicate (64 - k.length) 0
  sha256 (k0.map (· ^^^ 0x5c) ++ sha256 (k0.map (· ^^^ 0x36) ++ msg))

def int2octets (x : ℕ) : List UInt8 := be32 x

def bits2int (b : List UInt8) : ℕ := beNat b

def bits2octets (q : ℕ) (b : List UInt8) : List UInt8 := int2octets (bits2int b % q)

structure Drbg where
  K : List UInt8
  V : List UInt8
deriving DecidableEq

def drbgInit (seed : List UInt8) : Drbg :=
  let V := List.replicate 32 1
  let K := List.replicate 32 0
  let K := hmacSha256 K (V ++ [0] ++ seed)
  let V := hmacSha256 K V
  let K := hmacSha256 K (V ++ [1] ++ seed)
  let V := hmacSha256 K V
  ⟨K, V⟩

def drbgNext (s : Drbg) : Drbg := ⟨s.K, hmacSha256 s.K s.V⟩

def drbgRetry (s : Drbg) : Drbg :=
  let K := hmacSha256 s.K (s.V ++ [0])
  ⟨K, hmacSha256 K s.V⟩

def drbgT : Drbg → ℕ → List UInt8
  | s, 0 => (drbgNext s).V
  | s, i + 1 => drbgT (drbgRetry (drbgNext s)) i

def rfc6979Seed (q x : ℕ) (h1 extra : List UInt8) : List UInt8 := int2octets x ++ bits2octets q h1 ++ extra

def rfc6979Cand (q x : ℕ) (h1 extra : List UInt8) (i : ℕ) : ℕ :=
  bits2int (drbgT (drbgInit (rfc6979Seed q x h1 extra)) i)

def ecdsaSignK (d e k : ℕ) : Option (ℕ × ℕ × ℕ) :=
  match k • G with
  | .zero => none
  | .some x y _ =>
    let r := x.val % n
    let s0 := ((k : ZMod n)⁻¹ * ((e + r * d : ℕ) : ZMod n)).val
    let s := if n / 2 < s0 then n - s0 else s0
    let recid := (2 * (if n ≤ x.val then 1 else 0) + y.val % 2) ^^^ (if n / 2 < s0 then 1 else 0)
    if r = 0 ∨ s0 = 0 then none else some (r, s, recid)

def ecdsaAttempt (d : ℕ) (msg32 extra : List UInt8) (i : ℕ) : Option (ℕ × ℕ × ℕ) :=
  let k := rfc6979Cand n d msg32 extra i
  if 1 ≤ k ∧ k < n then ecdsaSignK d (beNat msg32 % n) k else none

def ecdsaSign (d : ℕ) (msg32 extra : List UInt8) (F : ℕ) : Option (ℕ × ℕ × ℕ) :=
  (List.range F).findSome? (ecdsaAttempt d msg32 extra)

def bip340Sign (sk m a : List UInt8) : Option (List UInt8) :=
  let d' := beNat sk
  if d' = 0 ∨ n ≤ d' then none
  else
    match d' • G with
    | .zero => none
    | .some px py _ =>
      let d := if py.val % 2 = 0 then d' else n - d'
      let t := xorB (be32 d) (taggedHash "BIP0340/aux" a)
      let rand := taggedHash "BIP0340/nonce" (t ++ be32 px.val ++ m)
      let k' := beNat rand % n
      if k' = 0 then none
      else
        match k' • G with
        | .zero => none
        | .some rx ry _ =>
          let k := if ry.val % 2 = 0 then k' else n - k'
          let e := beNat (taggedHash "BIP0340/challenge" (be32 rx.val ++ be32 px.val ++ m)) % n
          let sig := be32 rx.val ++ be32 ((k + e * d) % n)
          if bip340Valid (be32 px.val) m sig then some sig else none

end Spec
