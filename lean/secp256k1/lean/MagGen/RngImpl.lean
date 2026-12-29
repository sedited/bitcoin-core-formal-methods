import Sha256.Libsecp

namespace MagGen

open Libsecp

def freshSha : Sha := ⟨IV, List.replicate 64 0, 0⟩

structure Hmac where
  inner : Sha
  outer : Sha

def xorKey (k : List UInt8) (c : UInt8) : List UInt8 := k.map (· ^^^ c)

def hmac_initialize (chk : Bool) (key : List UInt8) : Option Hmac := do
  let rkey ← if key.length ≤ 64 then pure (key ++ List.replicate (64 - key.length) 0) else do
      let sha := sha256_initialize freshSha
      let sha ← sha256_write chk sha256_transform sha key
      let (d, _) ← sha256_finalize chk sha256_transform sha
      pure (d ++ List.replicate 32 0)
  let outer := sha256_initialize freshSha
  let rkey := xorKey rkey 0x5c
  let outer ← sha256_write chk sha256_transform outer rkey
  let inner := sha256_initialize freshSha
  let rkey := xorKey rkey (0x5c ^^^ 0x36)
  let inner ← sha256_write chk sha256_transform inner rkey
  pure ⟨inner, outer⟩

def hmac_write (chk : Bool) (h : Hmac) (data : List UInt8) : Option Hmac := do
  let inner ← sha256_write chk sha256_transform h.inner data
  pure { h with inner := inner }

def hmac_finalize (chk : Bool) (h : Hmac) : Option (List UInt8) := do
  let (temp, _) ← sha256_finalize chk sha256_transform h.inner
  let outer ← sha256_write chk sha256_transform h.outer temp
  let (out, _) ← sha256_finalize chk sha256_transform outer
  pure out

structure Rfc where
  v : List UInt8
  k : List UInt8
  retry : Bool

def hmac_kv (chk : Bool) (k v : List UInt8) (extra : List (List UInt8)) : Option (List UInt8) := do
  let h ← hmac_initialize chk k
  let h ← hmac_write chk h v
  let h ← extra.foldlM (fun h d => hmac_write chk h d) h
  hmac_finalize chk h

def rfc6979_initialize (chk : Bool) (key : List UInt8) : Option Rfc := do
  let v := List.replicate 32 0x01
  let k := List.replicate 32 0x00
  let k ← hmac_kv chk k v [[0x00], key]
  let v ← hmac_kv chk k v []
  let k ← hmac_kv chk k v [[0x01], key]
  let v ← hmac_kv chk k v []
  pure ⟨v, k, false⟩

def gen_loop (chk : Bool) (k : List UInt8) : Nat → List UInt8 → Nat → List UInt8 → Option (List UInt8 × List UInt8)
  | 0, v, _, out => pure (v, out)
  | fuel + 1, v, outlen, out =>
    if outlen > 0 then do
      let v ← hmac_kv chk k v []
      let now := if outlen > 32 then 32 else outlen
      gen_loop chk k fuel v (outlen - now) (out ++ v.take now)
    else pure (v, out)

def rfc6979_generate (chk : Bool) (rng : Rfc) (outlen : Nat) : Option (List UInt8 × Rfc) := do
  let (k, v) ← if rng.retry then do
      let k ← hmac_kv chk rng.k rng.v [[0x00]]
      let v ← hmac_kv chk k rng.v []
      pure (k, v)
    else pure (rng.k, rng.v)
  let (v, out) ← gen_loop chk k outlen v outlen []
  pure (out, ⟨v, k, true⟩)

def rng_nonces (chk : Bool) (keydata : List UInt8) : Option (List UInt8 × List UInt8) := do
  let rng ← rfc6979_initialize chk keydata
  let (n1, rng) ← rfc6979_generate chk rng 32
  let (n2, _) ← rfc6979_generate chk rng 32
  pure (n1, n2)

end MagGen
