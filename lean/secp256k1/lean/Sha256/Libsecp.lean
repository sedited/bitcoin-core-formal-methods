import Sha256.LibsecpTransform

namespace Libsecp

open Sha256 (St)

def vcheck (chk b : Bool) : Option Unit :=
  if chk && !b then none else some ()

structure Sha where
  s : St
  buf : List UInt8
  bytes : UInt64

def IV : St := ⟨0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19⟩

def sha256_initialize (hash : Sha) : Sha := { hash with s := IV, bytes := 0 }

def sha256_initialize_midstate (chk : Bool) (hash : Sha) (bytes : UInt64) (state : St) : Option Sha := do
  vcheck chk ((bytes &&& 0x3F) == 0)
  pure { hash with s := state, bytes := bytes }

def transform_loop : Nat → St → List UInt8 → Option St
  | 0, s, _ => some s
  | n + 1, s, p => if 64 ≤ p.length then transform_loop n (transform_impl s p) (p.drop 64) else none

def sha256_transform (state : St) (blocks64 : List UInt8) (n_blocks : UInt64) : Option St :=
  transform_loop n_blocks.toNat state blocks64

def memcpy (dst : List UInt8) (off : Nat) (src : List UInt8) (n : Nat) : Option (List UInt8) :=
  if off + n ≤ dst.length ∧ n ≤ src.length then some (dst.take off ++ src.take n ++ dst.drop (off + n)) else none

abbrev Comp := St → List UInt8 → UInt64 → Option St

def sha256_write (chk : Bool) (comp : Comp) (hash : Sha) (data : List UInt8) : Option Sha := do
  let len : UInt64 := UInt64.ofNat data.length
  let bufsize := hash.bytes &&& 0x3F
  let bytes := hash.bytes + len
  vcheck chk (bytes ≥ len)
  let chunk_len := 64 - bufsize
  (if bufsize ≠ 0 ∧ len ≥ chunk_len then do
      let buf ← memcpy hash.buf bufsize.toNat data chunk_len.toNat
      let data := data.drop chunk_len.toNat
      let len := len - chunk_len
      let s ← comp hash.s buf 1
      pure (s, buf, data, len, (0 : UInt64))
    else pure (hash.s, hash.buf, data, len, bufsize)) >>= fun (s, buf, data, len, bufsize) => do
  (if len ≥ 64 then do
      let n_blocks := len / 64
      let advance := n_blocks * 64
      let s ← comp s data n_blocks
      pure (s, data.drop advance.toNat, len - advance)
    else pure (s, data, len)) >>= fun (s, data, len) => do
  let buf ← if len ≠ 0 then memcpy buf bufsize.toNat data len.toNat else pure buf
  pure ⟨s, buf, bytes⟩

def write_be32 (x : UInt32) : List UInt8 :=
  [(x >>> 24).toUInt8, (x >>> 16).toUInt8, (x >>> 8).toUInt8, x.toUInt8]

def pad : List UInt8 := 0x80 :: List.replicate 63 0

def sha256_finalize (chk : Bool) (comp : Comp) (hash : Sha) : Option (List UInt8 × Sha) := do
  vcheck chk (hash.bytes < (1 : UInt64) <<< 61)
  let sizedesc := write_be32 (hash.bytes >>> 29).toUInt32 ++ write_be32 (hash.bytes <<< 3).toUInt32
  let hash ← sha256_write chk comp hash (pad.take (1 + ((119 - hash.bytes % 64) % 64)).toNat)
  let hash ← sha256_write chk comp hash sizedesc
  let s := hash.s
  let out := write_be32 s.a ++ write_be32 s.b ++ write_be32 s.c ++ write_be32 s.d ++ write_be32 s.e ++
    write_be32 s.f ++ write_be32 s.g ++ write_be32 s.h
  pure (out, { hash with s := ⟨0, 0, 0, 0, 0, 0, 0, 0⟩ })

end Libsecp
