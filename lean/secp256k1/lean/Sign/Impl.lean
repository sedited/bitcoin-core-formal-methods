import MagGen.ImplRng
import MagGen.GenTab
import Top.Impl

namespace Sign

open Field Group Scalar MagGen Top Libsecp

abbrev NonceFp := List UInt8 → List UInt8 → Option (List UInt8) → Option (List UInt8) → UInt32 →
  Option (Int × List UInt8)

abbrev NonceFpH := List UInt8 → List UInt8 → List UInt8 → List UInt8 → Option (List UInt8) →
  Option (Int × List UInt8)

inductive NonceFn (F : Type) where
  | lib
  | user (f : F)

def NonceFn.isLib {F : Type} : NonceFn F → Bool
  | .lib => true
  | .user _ => false

def NonceFn.call {F : Type} (libfn : F) : NonceFn F → F
  | .lib => libfn
  | .user f => f

def nonce_builtin {F : Type} (noncefp : Option (NonceFn F)) : Bool :=
  noncefp.isNone || noncefp.any NonceFn.isLib

def prec : List (List GeSt) := genTab.map (fun l => l.map Ecmult.geStOf)

def bget (l : List UInt8) : Nat → UInt8 := fun i => l.getD i 0

def gen_n (chk : Bool) : Nat → Rfc → Option (List UInt8 × Rfc)
  | 0, rng => rfc6979_generate chk rng 32
  | c + 1, rng => do
    let (_, rng) ← rfc6979_generate chk rng 32
    gen_n chk c rng

def nonce_function_rfc6979 (chk : Bool) (msg32 key32 : List UInt8) (algo16 data : Option (List UInt8))
    (counter : UInt32) : Option (Int × List UInt8) := do
  let (msg, _) ← set_b32 chk (at32 msg32 0)
  let msgmod32 ← get_b32 chk msg
  let keydata := key32.take 32 ++ msgmod32 ++ (match data with | some d => d.take 32 | none => []) ++
    (match algo16 with | some a => a.take 16 | none => [])
  let rng ← rfc6979_initialize chk keydata
  let (nonce32, _) ← gen_n chk counter.toNat rng
  pure (1, nonce32)

def ecdsa_sig_sign (chk : Bool) (ctx : GenCtx) (seckey message nonce : Sc) :
    Option (Bool × Sc × Sc × Int) := do
  let r ← ecmult_gen_ge chk prec ctx nonce
  let rx ← fe_normalize chk r.x
  let ry ← fe_normalize chk r.y
  let b ← fe_get_b32 chk rx
  let (sigr, overflow) ← set_b32 chk (bget b)
  let odd ← fe_is_odd chk ry
  let n ← mul chk sigr seckey
  let (n, _) ← add chk n message
  let sigs ← inverse chk nonce
  let sigs ← mul chk sigs n
  let high ← is_high chk sigs
  let (sigs, _) ← cond_negate chk sigs high.toInt
  let recid : Int := ((overflow.toNat * 2 + odd.toNat) ^^^ high.toInt.toNat : Nat)
  let zr ← is_zero chk sigr
  let zs ← is_zero chk sigs
  pure (!zr && !zs, sigr, sigs, recid)

def int_cmov (chk : Bool) (r a : Int) (flag : Int) : Option Int := do
  Modinv.vcheck chk (decide (flag = 0 ∨ flag = 1))
  Modinv.vcheck chk (decide (r ≥ 0 ∧ a ≥ 0))
  pure (if flag = 1 then a else r)

def ecdsa_nonce (chk : Bool) (noncefp : Option (NonceFn NonceFp)) (msg32 seckey : List UInt8)
    (noncedata : Option (List UInt8)) (count : UInt32) : Option (Int × List UInt8) :=
  if nonce_builtin noncefp then nonce_function_rfc6979 chk msg32 seckey none noncedata count
  else do
    let f ← noncefp
    f.call (nonce_function_rfc6979 chk) msg32 seckey none noncedata count

def sign_loop (chk : Bool) (ctx : GenCtx) (noncefp : Option (NonceFn NonceFp)) (msg32 seckey : List UInt8)
    (noncedata : Option (List UInt8)) (sec msg : Sc) :
    Nat → UInt32 → Sc × Sc × Int → Option (Bool × Sc × Sc × Int)
  | 0, _, _ => none
  | fuel + 1, count, (r, s, recid) => do
    let (ret, nonce32) ← ecdsa_nonce chk noncefp msg32 seckey noncedata count
    if ret == 0 then return (false, r, s, recid)
    let (non, valid) ← set_b32_seckey chk (bget nonce32)
    if valid then do
      let (ok, r, s, recid) ← ecdsa_sig_sign chk ctx sec msg non
      if ok then return (true, r, s, recid)
      sign_loop chk ctx noncefp msg32 seckey noncedata sec msg fuel (count + 1) (r, s, recid)
    else sign_loop chk ctx noncefp msg32 seckey noncedata sec msg fuel (count + 1) (r, s, recid)

def ecdsa_sign_inner (chk : Bool) (ctx : GenCtx) (fuel : Nat) (msg32 seckey : List UInt8)
    (noncefp : Option (NonceFn NonceFp)) (noncedata : Option (List UInt8)) : Option (Bool × Sc × Sc × Int) := do
  let (sec, is_sec_valid) ← set_b32_seckey chk (at32 seckey 0)
  let sec ← scalar_cmov chk sec MagGen.scalar_one (if is_sec_valid then 0 else 1)
  let (msg, _) ← set_b32 chk (at32 msg32 0)
  let (ret, r, s, recid) ← sign_loop chk ctx noncefp msg32 seckey noncedata sec msg fuel 0
    (MagGen.scalar_zero, MagGen.scalar_zero, 0)
  let ret := ret && is_sec_valid
  let r ← scalar_cmov chk r MagGen.scalar_zero (if ret then 0 else 1)
  let s ← scalar_cmov chk s MagGen.scalar_zero (if ret then 0 else 1)
  let recid ← int_cmov chk recid 0 (if ret then 0 else 1)
  pure (ret, r, s, recid)

def ecdsa_sign (chk : Bool) (ctx : GenCtx) (fuel : Nat) (msghash32 seckey : List UInt8)
    (noncefp : Option (NonceFn NonceFp)) (noncedata : Option (List UInt8)) : Option (Int × List UInt8) := do
  if ctx.built == 0 then none
  let (ret, r, s, _) ← ecdsa_sign_inner chk ctx fuel msghash32 seckey noncefp noncedata
  pure (if ret then 1 else 0, signature_save r s)

def recoverable_signature_save (r s : Sc) (recid : Int) : List UInt8 :=
  signature_save r s ++ [(Int.toNat recid).toUInt8]

def ecdsa_sign_recoverable (chk : Bool) (ctx : GenCtx) (fuel : Nat) (msghash32 seckey : List UInt8)
    (noncefp : Option (NonceFn NonceFp)) (noncedata : Option (List UInt8)) : Option (Int × List UInt8) := do
  if ctx.built == 0 then none
  let (ret, r, s, recid) ← ecdsa_sign_inner chk ctx fuel msghash32 seckey noncefp noncedata
  pure (if ret then 1 else 0, recoverable_signature_save r s recid)

def ec_seckey_verify (chk : Bool) (seckey : List UInt8) : Option Int := do
  let (_, ret) ← set_b32_seckey chk (at32 seckey 0)
  pure (if ret then 1 else 0)

def pubkey_create_helper (chk : Bool) (ctx : GenCtx) (seckey : List UInt8) : Option (Bool × Sc × Ge) := do
  let (sk, ret) ← set_b32_seckey chk (at32 seckey 0)
  let sk ← scalar_cmov chk sk MagGen.scalar_one (if ret then 0 else 1)
  let p ← ecmult_gen_ge chk prec ctx sk
  pure (ret, sk, p)

def memczero (l : List UInt8) (flag : Bool) : List UInt8 := if flag then l.map (fun _ => 0) else l

def ec_pubkey_create (chk : Bool) (ctx : GenCtx) (seckey : List UInt8) : Option (Int × List UInt8) := do
  if ctx.built == 0 then none
  let (ret, _, p) ← pubkey_create_helper chk ctx seckey
  let d ← pubkey_save chk p
  pure (if ret then 1 else 0, memczero d !ret)

def keypair_save (chk : Bool) (sk : Sc) (pk : Ge) : Option (List UInt8) := do
  let a ← get_b32 chk sk
  let b ← pubkey_save chk pk
  pure (a ++ b)

def keypair_create (chk : Bool) (ctx : GenCtx) (seckey32 : List UInt8) : Option (Int × List UInt8) := do
  if ctx.built == 0 then none
  let (ret, sk, pk) ← pubkey_create_helper chk ctx seckey32
  let kp ← keypair_save chk sk pk
  pure (if ret then 1 else 0, memczero kp !ret)

def keypair_seckey_load (chk : Bool) (keypair : List UInt8) : Option Sc := do
  let (sk, ret) ← set_b32_seckey chk (at32 keypair 0)
  if !ret then none
  pure sk

def keypair_load (chk : Bool) (keypair : List UInt8) : Option (Sc × Ge) := do
  let pk ← pubkey_load chk (keypair.drop 32)
  let sk ← keypair_seckey_load chk keypair
  pure (sk, pk)

def nonce_midstate : Sha256.St :=
  ⟨0x46615b35, 0xf4bfbff7, 0x9f8dc671, 0x83627ab3, 0x60217180, 0x57358661, 0x21a29e54, 0x68b07b4c⟩

def aux_midstate : Sha256.St :=
  ⟨0x24dd3219, 0x4eba7e70, 0xca0fabb9, 0x0fa3166d, 0x3afbe4b1, 0x4c44df97, 0x4aac2739, 0x249e850a⟩

def bip340_algo : List UInt8 := [66, 73, 80, 48, 51, 52, 48, 47, 110, 111, 110, 99, 101]

def ZERO_MASK : List UInt8 := [84, 241, 105, 207, 201, 226, 229, 114, 116, 128, 68, 31, 144, 186, 37, 196,
  136, 244, 97, 199, 11, 94, 165, 220, 170, 247, 175, 105, 39, 10, 165, 20]

def xor32 (a b : List UInt8) : List UInt8 := (List.range 32).map fun i => a.getD i 0 ^^^ b.getD i 0

def sha256_initialize_tagged (chk : Bool) (hash : Sha) (tag : List UInt8) : Option Sha := do
  let hash := sha256_initialize hash
  let hash ← sha256_write chk sha256_transform hash tag
  let (buf, hash) ← sha256_finalize chk sha256_transform hash
  let hash := sha256_initialize hash
  let hash ← sha256_write chk sha256_transform hash buf
  sha256_write chk sha256_transform hash buf

def nonce_function_bip340 (chk : Bool) (msg key32 xonly_pk32 : List UInt8) (algo : Option (List UInt8))
    (data : Option (List UInt8)) : Option (Int × List UInt8) := do
  let some algo := algo | pure (0, [])
  let masked_key ← match data with
    | some d => do
      let sha ← sha256_initialize_midstate chk freshSha 64 aux_midstate
      let sha ← sha256_write chk sha256_transform sha (d.take 32)
      let (m, _) ← sha256_finalize chk sha256_transform sha
      pure (xor32 m key32)
    | none => pure (xor32 key32 ZERO_MASK)
  let sha ← if algo == bip340_algo then sha256_initialize_midstate chk freshSha 64 nonce_midstate
    else sha256_initialize_tagged chk freshSha algo
  let sha ← sha256_write chk sha256_transform sha masked_key
  let sha ← sha256_write chk sha256_transform sha (xonly_pk32.take 32)
  let sha ← sha256_write chk sha256_transform sha msg
  let (nonce32, _) ← sha256_finalize chk sha256_transform sha
  pure (1, nonce32)

def nonce_function_bip340_fp (chk : Bool) : NonceFpH := fun msg key32 xonly_pk32 algo data =>
  nonce_function_bip340 chk msg key32 xonly_pk32 (some algo) data

def schnorrsig_nonce (chk : Bool) (noncefp : Option (NonceFn NonceFpH)) (msg seckey pk_buf : List UInt8)
    (ndata : Option (List UInt8)) : Option (Int × List UInt8) :=
  if nonce_builtin noncefp then nonce_function_bip340 chk msg seckey pk_buf (some bip340_algo) ndata
  else do
    let f ← noncefp
    f.call (nonce_function_bip340_fp chk) msg seckey pk_buf bip340_algo ndata

def zeros32 : List UInt8 := List.replicate 32 0

def zeros96 : List UInt8 := List.replicate 96 0

def neg_if (chk : Bool) (a : Sc) (c : Bool) : Option Sc := if c then negate chk a else pure a

def schnorrsig_sign_internal (chk : Bool) (ctx : GenCtx) (msg keypair : List UInt8)
    (noncefp : Option (NonceFn NonceFpH)) (ndata : Option (List UInt8)) : Option (Int × List UInt8) := do
  if ctx.built == 0 then none
  let (sk, pk) ← keypair_load chk keypair
  let odd ← fe_is_odd chk pk.y
  let sk ← neg_if chk sk (odd != 0)
  let seckey ← get_b32 chk sk
  let pk_buf ← fe_get_b32 chk pk.x
  let (r1, nonce) ← schnorrsig_nonce chk noncefp msg seckey pk_buf ndata
  let nonce32 := if nonce.length = 32 then nonce else zeros32
  let ret := r1 != 0
  let (k, _) ← set_b32 chk (bget nonce32)
  let kz ← is_zero chk k
  let ret := ret && !kz
  let k ← scalar_cmov chk k MagGen.scalar_one (if ret then 0 else 1)
  let r ← ecmult_gen_ge chk prec ctx k
  let ry ← fe_normalize_var chk r.y
  let oddr ← fe_is_odd chk ry
  let k ← neg_if chk k (oddr != 0)
  let rx ← fe_normalize_var chk r.x
  let sig0 ← fe_get_b32 chk rx
  let e ← Bip340.schnorrsig_challenge chk (Bip340.libsecpImpl chk freshSha) sig0 msg pk_buf
  let e ← mul chk e sk
  let (e, _) ← add chk e k
  let sig1 ← get_b32 chk e
  pure (if ret then 1 else 0, memczero (sig0 ++ sig1) !ret)

structure SchnorrsigExtraparams where
  magic : List UInt8
  noncefp : Option (NonceFn NonceFpH)
  ndata : Option (List UInt8)

def schnorrsig_extraparams_magic : List UInt8 := [0xda, 0x6f, 0xb3, 0x8c]

def schnorrsig_extraparams_init : SchnorrsigExtraparams := ⟨schnorrsig_extraparams_magic, none, none⟩

def schnorrsig_sign32_noncefp : Option (NonceFn NonceFpH) := some .lib

def schnorrsig_sign32 (chk : Bool) (ctx : GenCtx) (msg32 keypair : List UInt8) (aux_rand32 : Option (List UInt8)) :
    Option (Int × List UInt8) :=
  schnorrsig_sign_internal chk ctx (msg32.take 32) keypair schnorrsig_sign32_noncefp aux_rand32

def schnorrsig_custom_params : Option SchnorrsigExtraparams → Option (NonceFn NonceFpH) × Option (List UInt8)
  | none => (none, none)
  | some ep => (ep.noncefp, ep.ndata)

def schnorrsig_sign_custom (chk : Bool) (ctx : GenCtx) (msg keypair : List UInt8)
    (extraparams : Option SchnorrsigExtraparams) : Option (Int × List UInt8) := do
  if let some ep := extraparams then
    if memcmp_var (ep.magic.take 4) schnorrsig_extraparams_magic != 0 then none
  let (noncefp, ndata) := schnorrsig_custom_params extraparams
  schnorrsig_sign_internal chk ctx msg keypair noncefp ndata

end Sign
