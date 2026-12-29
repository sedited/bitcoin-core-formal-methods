import MagConst.Impl
import Sign.Impl
import CoreSign.Impl

namespace Ell

open Field Group Scalar MagGen Top Sign Libsecp MagConst

def prng (chk : Bool) (hasher : Sha) (cnt : UInt32) : Option (List UInt8) := do
  let blocks := hasher.bytes >>> 6
  let buf4 : List UInt8 := [cnt.toUInt8, (cnt >>> 8).toUInt8, (cnt >>> 16).toUInt8, (cnt >>> 24).toUInt8]
  let hash ← sha256_write chk sha256_transform hasher buf4
  let (out32, hash) ← sha256_finalize chk sha256_transform hash
  vcheck chk ((hash.bytes >>> 6) == blocks + 1)
  pure out32

def xell_loop (chk : Bool) (x : Fe) (hasher : Sha) : Nat → List UInt8 → Nat → UInt32 → Option (List UInt8 × Fe)
  | 0, _, _, _ => none
  | fuel + 1, pool, left, cnt => do
    let (pool, left, cnt) ← (if left == 0 then (do
        let pool ← prng chk hasher cnt
        pure (pool, 64, cnt + 1))
      else pure (pool, left, cnt))
    let left := left - 1
    let branch : Int := (((pool.getD (left >>> 1) 0).toNat >>> ((left &&& 1) <<< 2)) &&& 7 : Nat)
    let u32 ← prng chk hasher cnt
    let cnt := cnt + 1
    let u ← fe_set_b32_mod chk (Sign.bget u32)
    if chk then do
      let z ← fe_normalizes_to_zero_var chk u
      vcheck chk !z
    let r ← xswiftec_inv_var chk x u branch
    match r with
    | some t => pure (u32, t)
    | none => xell_loop chk x hasher fuel pool left cnt

def xelligatorswift_var (chk : Bool) (fuel : Nat) (x : Fe) (hasher : Sha) : Option (List UInt8 × Fe) :=
  xell_loop chk x hasher fuel [] 0 0

def elligatorswift_var (chk : Bool) (fuel : Nat) (p : Ge) (hasher : Sha) : Option (List UInt8 × Fe) := do
  let (u32, t) ← xelligatorswift_var chk fuel p.x hasher
  let t ← fe_normalize_var chk t
  let ot ← fe_is_odd chk t
  let oy ← fe_is_odd chk p.y
  if ot != oy then do
    let t ← fe_negate_unchecked chk t 1
    let t ← fe_normalize_var chk t
    pure (u32, t)
  else pure (u32, t)

def create_midstate : Sha256.St :=
  ⟨0xd29e1bf5, 0xf7025f42, 0x9b024773, 0x094cb7d5, 0xe59ed789, 0x03bc9786, 0x68335b35, 0x4e363b53⟩

def write_aux (chk : Bool) (hash : Sha) : Option (List UInt8) → Option Sha
  | some a => sha256_write chk sha256_transform hash (a.take 32)
  | none => pure hash

def ellswift_create (chk : Bool) (ctx : GenCtx) (fuel : Nat) (seckey32 : List UInt8)
    (auxrnd32 : Option (List UInt8)) : Option (Int × List UInt8) := do
  if ctx.built == 0 then none
  let (ret, _, p) ← pubkey_create_helper chk ctx seckey32
  let px ← fe_normalize_var chk p.x
  let py ← fe_normalize_var chk p.y
  let p := { p with x := px, y := py }
  let hash ← sha256_initialize_midstate chk freshSha 64 create_midstate
  let hash ← sha256_write chk sha256_transform hash (seckey32.take 32)
  let hash ← sha256_write chk sha256_transform hash zeros32
  let hash ← write_aux chk hash auxrnd32
  let (u32, t) ← elligatorswift_var chk fuel p hash
  let tb ← fe_get_b32 chk t
  pure (if ret then 1 else 0, memczero (u32 ++ tb) !ret)

def bip324_midstate : Sha256.St :=
  ⟨0x8c12d730, 0x827bd392, 0x9e4fb2ee, 0x207b373e, 0x2292bd7a, 0xaa5441bc, 0x15c3779f, 0xcfb52549⟩

def xdh_hash_function_bip324 (chk : Bool) (x32 ell_a64 ell_b64 : List UInt8) : Option (Int × List UInt8) := do
  let sha ← sha256_initialize_midstate chk freshSha 64 bip324_midstate
  let sha ← sha256_write chk sha256_transform sha (ell_a64.take 64)
  let sha ← sha256_write chk sha256_transform sha (ell_b64.take 64)
  let sha ← sha256_write chk sha256_transform sha (x32.take 32)
  let (output, _) ← sha256_finalize chk sha256_transform sha
  pure (1, output)

inductive XdhHash where
  | bip324 : XdhHash
  | custom : (List UInt8 → List UInt8 → List UInt8 → Option (Int × List UInt8)) → XdhHash

def call_hash (chk : Bool) : XdhHash → List UInt8 → List UInt8 → List UInt8 → Option (Int × List UInt8)
  | .bip324, sx, ell_a64, ell_b64 => xdh_hash_function_bip324 chk sx ell_a64 ell_b64
  | .custom f, sx, ell_a64, ell_b64 => f sx ell_a64 ell_b64

def ellswift_xdh (chk : Bool) (ell_a64 ell_b64 seckey32 : List UInt8) (party : Int) (hashfp : XdhHash) :
    Option (Int × List UInt8) := do
  let (sx, is_sec_valid) ← ellswift_xdh_x chk ell_a64 ell_b64 seckey32 party
  let (ret, output) ← call_hash chk hashfp sx ell_a64 ell_b64
  pure (if ret != 0 && is_sec_valid then 1 else 0, output)

def EllSwiftCreate (chk : Bool) (ctx : GenCtx) (fuel : Nat) (key : CoreSign.CKey) (ent32 : List UInt8) :
    Option (List UInt8) :=
  match key.data with
  | none => none
  | some kd => do
    if ent32.length != 32 then none
    let (success, encoded_pubkey) ← ellswift_create chk ctx fuel kd (some ent32)
    if success == 0 then none
    pure encoded_pubkey

def ComputeBIP324ECDHSecret (chk : Bool) (key : CoreSign.CKey) (their_ellswift our_ellswift : List UInt8)
    (initiating : Bool) : Option (List UInt8) :=
  match key.data with
  | none => none
  | some kd => do
    let (success, output) ← ellswift_xdh chk (if initiating then our_ellswift else their_ellswift)
      (if initiating then their_ellswift else our_ellswift) kd (if initiating then 0 else 1) .bip324
    if success == 0 then none
    pure output

end Ell
