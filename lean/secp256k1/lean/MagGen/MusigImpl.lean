import MagGen.Impl
import Ser.Impl

namespace MagGen

open Field Modinv Group Scalar Ecmult
open Libsecp (Sha sha256_initialize_midstate sha256_write sha256_finalize sha256_transform)

def ge_eq_var (chk : Bool) (a b : Ge) : Option Bool := do
  ge_verify chk a
  ge_verify chk b
  if a.infinity != b.infinity then return false
  if a.infinity != 0 then return true
  let tmp ← fe_normalize_weak chk a.x
  let e ← fe_equal chk tmp b.x
  if !e then return false
  let tmp ← fe_normalize_weak chk a.y
  let e ← fe_equal chk tmp b.y
  if !e then return false
  pure true

def ge_to_bytes_ext (chk : Bool) (ge : Ge) : Option (List UInt8) := do
  ge_verify chk ge
  if ge.infinity != 0 then pure Top.zeros64 else Top.ge_to_bytes chk ge

def ge_from_bytes_ext (chk : Bool) (data : List UInt8) : Option Ge := do
  let ge ← if data.take 64 == Top.zeros64 then ge_set_infinity chk else Top.ge_from_bytes chk data
  ge_verify chk ge
  pure ge

def is_zero_array (s : List UInt8) : Bool := s.foldl (· ||| ·) 0 == 0

def musig_secnonce_magic : List UInt8 := [0x22, 0x0e, 0xdc, 0xf1]

def musig_pubnonce_magic : List UInt8 := [0xf5, 0x7a, 0x3d, 0xa0]

def musig_aggnonce_magic : List UInt8 := [0xa8, 0xb7, 0xe4, 0x67]

def musig_keyagg_cache_magic : List UInt8 := [0xf4, 0xad, 0xbb, 0xdf]

def musig_secnonce_save (chk : Bool) (k0 k1 : Sc) (pk : Ge) : Option (List UInt8) := do
  let a ← get_b32 chk k0
  let b ← get_b32 chk k1
  let c ← Top.ge_to_bytes chk pk
  pure (musig_secnonce_magic ++ a ++ b ++ c)

def musig_secnonce_invalidate (secnonce : List UInt8) (flag : Bool) : List UInt8 := Sign.memczero secnonce flag

def musig_pubnonce_save (chk : Bool) (g0 g1 : Ge) : Option (List UInt8) := do
  let a ← Top.ge_to_bytes chk g0
  let b ← Top.ge_to_bytes chk g1
  pure (musig_pubnonce_magic ++ a ++ b)

def musig_pubnonce_load (chk : Bool) (nonce : List UInt8) : Option (Ge × Ge) := do
  if nonce.take 4 != musig_pubnonce_magic then none
  let g0 ← Top.ge_from_bytes chk (nonce.drop 4)
  let g1 ← Top.ge_from_bytes chk (nonce.drop 68)
  pure (g0, g1)

def musig_aggnonce_save (chk : Bool) (g0 g1 : Ge) : Option (List UInt8) := do
  let a ← ge_to_bytes_ext chk g0
  let b ← ge_to_bytes_ext chk g1
  pure (musig_aggnonce_magic ++ a ++ b)

def sum_pubnonces_loop (chk : Bool) (pubnonces : List (List UInt8)) : Nat → Nat → Gej × Gej → Option (Gej × Gej)
  | 0, _, s => pure s
  | k + 1, i, (s0, s1) =>
    if i < pubnonces.length then do
      let nonce ← pubnonces[i]?
      let (p0, p1) ← musig_pubnonce_load chk nonce
      let (s0, _) ← gej_add_ge_var chk s0 p0 none
      let (s1, _) ← gej_add_ge_var chk s1 p1 none
      sum_pubnonces_loop chk pubnonces k (i + 1) (s0, s1)
    else pure (s0, s1)

def musig_sum_pubnonces (chk : Bool) (pubnonces : List (List UInt8)) : Option (Gej × Gej) := do
  let s0 ← gej_set_infinity chk
  let s1 ← gej_set_infinity chk
  sum_pubnonces_loop chk pubnonces pubnonces.length 0 (s0, s1)

def musig_nonce_agg (chk : Bool) (fuel : Nat) (pubnonces : List (List UInt8)) : Option (Int × List UInt8) := do
  if pubnonces.length == 0 then none
  let (s0, s1) ← musig_sum_pubnonces chk pubnonces
  let l ← ge_set_all_gej_var chk fuel [s0, s1]
  let g0 ← l[0]?
  let g1 ← l[1]?
  let a ← musig_aggnonce_save chk g0 g1
  pure (1, a)

def musig_aux_midstate : Sha256.St :=
  ⟨0xa19e884b, 0xf463fe7e, 0x2f18f9a2, 0xbeb0f9ff, 0x0f37e8b0, 0x06ebd26f, 0xe3b243d2, 0x522fb150⟩

def musig_nonce_midstate : Sha256.St :=
  ⟨0x07101b64, 0x18003414, 0x0391bc43, 0x0e6258ee, 0x29d26b72, 0x8343937e, 0xb7a0a4fb, 0xff568a30⟩

def nonce_function_musig_helper (chk : Bool) (sha : Sha) (prefix_size : Nat) (data : Option (List UInt8))
    (len : Nat) : Option Sha := do
  vcheck chk (decide (1 ≤ prefix_size ∧ prefix_size ≤ 8))
  let sha ← sha256_write chk sha256_transform sha (List.replicate (prefix_size - 1) 0)
  match data with
  | some d => do
    let sha ← sha256_write chk sha256_transform sha [len.toUInt8]
    sha256_write chk sha256_transform sha (d.take len)
  | none => sha256_write chk sha256_transform sha [0]

def nonce_function_musig_k (chk : Bool) (sha : Sha) (i : UInt8) : Option Sc := do
  let sha_tmp ← sha256_write chk sha256_transform sha [i]
  let (buf, _) ← sha256_finalize chk sha256_transform sha_tmp
  let (k, _) ← set_b32 chk (bget buf)
  pure k

def nonce_function_musig_rand (chk : Bool) (session_secrand : List UInt8) :
    Option (List UInt8) → Option (List UInt8)
  | some sk => do
    let sha ← sha256_initialize_midstate chk freshSha 64 musig_aux_midstate
    let sha ← sha256_write chk sha256_transform sha (session_secrand.take 32)
    let (r, _) ← sha256_finalize chk sha256_transform sha
    pure (Sign.xor32 r sk)
  | none => pure (session_secrand.take 32)

def nonce_function_musig_msg (chk : Bool) (sha : Sha) (msg32 : Option (List UInt8)) : Option Sha := do
  let msg_present : UInt8 := if msg32.isSome then 1 else 0
  let sha ← sha256_write chk sha256_transform sha [msg_present]
  match msg32 with
  | some m => nonce_function_musig_helper chk sha 8 (some m) 32
  | none => pure sha

def nonce_function_musig (chk : Bool) (session_secrand : List UInt8) (msg32 seckey32 : Option (List UInt8))
    (pk33 : List UInt8) (agg_pk32 extra_input32 : Option (List UInt8)) : Option (Sc × Sc) := do
  let rand ← nonce_function_musig_rand chk session_secrand seckey32
  let sha ← sha256_initialize_midstate chk freshSha 64 musig_nonce_midstate
  let sha ← sha256_write chk sha256_transform sha rand
  let sha ← nonce_function_musig_helper chk sha 1 (some pk33) 33
  let sha ← nonce_function_musig_helper chk sha 1 agg_pk32 32
  let sha ← nonce_function_musig_msg chk sha msg32
  let sha ← nonce_function_musig_helper chk sha 4 extra_input32 32
  let k0 ← nonce_function_musig_k chk sha 0
  let k1 ← nonce_function_musig_k chk sha 1
  pure (k0, k1)

structure KeyaggCacheI where
  pk : Ge
  second_pk : Ge
  pks_hash : List UInt8
  parity_acc : UInt8
  tweak : Sc

def keyagg_cache_save (chk : Bool) (c : KeyaggCacheI) : Option (List UInt8) := do
  let a ← Top.ge_to_bytes chk c.pk
  let b ← ge_to_bytes_ext chk c.second_pk
  let t ← get_b32 chk c.tweak
  pure (musig_keyagg_cache_magic ++ a ++ b ++ c.pks_hash.take 32 ++ [c.parity_acc] ++ t)

def keyagg_cache_load (chk : Bool) (cache : List UInt8) : Option KeyaggCacheI := do
  if cache.take 4 != musig_keyagg_cache_magic then none
  let pk ← Top.ge_from_bytes chk (cache.drop 4)
  let second_pk ← ge_from_bytes_ext chk (cache.drop 68)
  let pks_hash := (cache.drop 132).take 32
  let parity_acc := cache.getD 164 0 &&& 1
  let (tweak, _) ← set_b32 chk (Top.at32 cache 165)
  pure ⟨pk, second_pk, pks_hash, parity_acc, tweak⟩

def musig_seckey_ret (chk : Bool) : Option (List UInt8) → Option Bool
  | some sk => do
    let (_, v) ← set_b32_seckey chk (Top.at32 sk 0)
    pure v
  | none => pure true

def musig_nonce_gen_internal (chk : Bool) (prec : List (List GeSt)) (ctx : GenCtx) (input_nonce : List UInt8)
    (seckey : Option (List UInt8)) (pubkey : List UInt8) (msg32 keyagg_cache extra_input32 : Option (List UInt8)) :
    Option (Int × List UInt8 × List UInt8) := do
  if ctx.built == 0 then none
  let ret ← musig_seckey_ret chk seckey
  let aggpk_ser ← match keyagg_cache with
    | some c => do
      let cache_i ← keyagg_cache_load chk c
      let b ← fe_get_b32 chk cache_i.pk.x
      pure (some b)
    | none => pure none
  let pk ← Top.pubkey_load chk pubkey
  let pk_ser ← Ser.ge_serialize33 chk pk
  let (k0, k1) ← nonce_function_musig chk input_nonce msg32 seckey pk_ser aggpk_ser extra_input32
  let z0 ← is_zero chk k0
  vcheck chk !z0
  let z1 ← is_zero chk k1
  vcheck chk !z1
  let secnonce ← musig_secnonce_save chk k0 k1 pk
  let secnonce := musig_secnonce_invalidate secnonce !ret
  let p0 ← ecmult_gen_gej chk prec ctx k0
  let p1 ← ecmult_gen_gej chk prec ctx k1
  let nonce_pts ← ge_set_all_gej chk [p0, p1]
  let g0 ← nonce_pts[0]?
  let g1 ← nonce_pts[1]?
  let pubnonce ← musig_pubnonce_save chk g0 g1
  pure (if ret then 1 else 0, secnonce, pubnonce)

def musig_nonce_gen (chk : Bool) (prec : List (List GeSt)) (ctx : GenCtx) (pubnonce session_secrand32 : List UInt8)
    (seckey : Option (List UInt8)) (pubkey : List UInt8) (msg32 keyagg_cache extra_input32 : Option (List UInt8)) :
    Option (Int × List UInt8 × List UInt8 × List UInt8) := do
  let secnonce := List.replicate 132 (0 : UInt8)
  let ret := !is_zero_array (session_secrand32.take 32)
  if !ret then return (0, musig_secnonce_invalidate secnonce true, pubnonce, session_secrand32)
  let (r, secnonce, pubnonce) ←
    musig_nonce_gen_internal chk prec ctx session_secrand32 seckey pubkey msg32 keyagg_cache extra_input32
  let ret := ret && r != 0
  pure (if ret then 1 else 0, secnonce, pubnonce, Sign.memczero session_secrand32 ret)

def musig_keyagglist_midstate : Sha256.St :=
  ⟨0xb399d5e0, 0xc8fff302, 0x6badac71, 0x07c5b7f1, 0x9701e2ef, 0x2a72ecf8, 0x201a4c7b, 0xab148a38⟩

def musig_keyaggcoef_midstate : Sha256.St :=
  ⟨0x6ef02c5a, 0x06a480de, 0x1f298665, 0x1d1134f2, 0x56a0b063, 0x52da4147, 0xf280d9d4, 0x4484be15⟩

def pks_hash_loop (chk : Bool) (pks : List (List UInt8)) : Nat → Nat → Sha → Option (Bool × Sha)
  | 0, _, sha => pure (true, sha)
  | k + 1, i, sha =>
    if i < pks.length then do
      let pk ← pks[i]?
      let (ret, ser_len, ser) ← Ser.ec_pubkey_serialize chk 33 pk true
      if ret == 0 then return (false, sha)
      vcheck chk (ser_len == 33)
      let sha ← sha256_write chk sha256_transform sha ser
      pks_hash_loop chk pks k (i + 1) sha
    else pure (true, sha)

def musig_compute_pks_hash (chk : Bool) (pks : List (List UInt8)) : Option (Int × List UInt8) := do
  let sha ← sha256_initialize_midstate chk freshSha 64 musig_keyagglist_midstate
  let (ok, sha) ← pks_hash_loop chk pks pks.length 0 sha
  if !ok then return (0, [])
  let (h, _) ← sha256_finalize chk sha256_transform sha
  pure (1, h)

def musig_keyaggcoef_internal (chk : Bool) (pks_hash : List UInt8) (pk second_pk : Ge) : Option Sc := do
  let inf ← ge_is_infinity chk pk
  vcheck chk (inf == 0)
  let sinf ← ge_is_infinity chk second_pk
  let eq ← if sinf == 0 then ge_eq_var chk pk second_pk else pure false
  if eq then pure scalar_one
  else do
    let sha ← sha256_initialize_midstate chk freshSha 64 musig_keyaggcoef_midstate
    let sha ← sha256_write chk sha256_transform sha (pks_hash.take 32)
    let buf ← Ser.ge_serialize33 chk pk
    let sha ← sha256_write chk sha256_transform sha buf
    let (h, _) ← sha256_finalize chk sha256_transform sha
    let (r, _) ← set_b32 chk (bget h)
    pure r

def musig_pubkey_agg_callback (chk : Bool) (pks_hash : List UInt8) (pks : List (List UInt8)) (second_pk : Ge)
    (idx : Nat) : Option (Int × Sc × Ge) := do
  let pkd ← pks[idx]?
  let pt ← Top.pubkey_load chk pkd
  let sc ← musig_keyaggcoef_internal chk pks_hash pt second_pk
  pure (1, sc, pt)

def multi_loop_cb (chk : Bool) (cb : Nat → Option (Int × Sc × Ge)) (n : Nat) : Nat → Nat → Gej → Option (Int × Gej)
  | 0, _, r => pure (1, r)
  | k + 1, i, r =>
    if i < n then do
      let (ret, scalar, point) ← cb i
      if ret == 0 then return (0, r)
      let pointj ← gej_set_ge chk point
      let tmpj ← ecmult_ng_null chk pointj scalar
      let r ← gej_add_var chk r tmpj
      multi_loop_cb chk cb n k (i + 1) r
    else pure (1, r)

def ecmult_multi_simple_var_cb (chk : Bool) (inp_g_sc : Option Sc) (cb : Nat → Option (Int × Sc × Ge)) (n : Nat) :
    Option (Int × Gej) := do
  let _ ← gej_set_infinity chk
  let tmpj ← gej_set_infinity chk
  let r ← ecmult_opt chk tmpj scalar_zero inp_g_sc
  multi_loop_cb chk cb n n 0 r

def ecmult_multi_var_cb (chk : Bool) (inp_g_sc : Option Sc) (cb : Nat → Option (Int × Sc × Ge)) (n : Nat) :
    Option (Int × Gej) := do
  let r ← gej_set_infinity chk
  match inp_g_sc, n with
  | none, 0 => pure (1, r)
  | some g, 0 => do
    let r ← ecmult chk r scalar_zero g
    pure (1, r)
  | _, _ => ecmult_multi_simple_var_cb chk inp_g_sc cb n

def second_pk_loop (chk : Bool) (pubkeys : List (List UInt8)) (pk0 : List UInt8) : Nat → Nat → Ge → Option Ge
  | 0, _, s => pure s
  | k + 1, i, s =>
    if i < pubkeys.length then do
      let pki ← pubkeys[i]?
      if pk0.take 64 != pki.take 64 then Top.pubkey_load chk pki
      else second_pk_loop chk pubkeys pk0 k (i + 1) s
    else pure s

def musig_pubkey_agg (chk : Bool) (agg_pk keyagg_cache : Bool) (pubkeys : List (List UInt8)) :
    Option (Int × Option (List UInt8) × Option (List UInt8)) := do
  let agg0 := if agg_pk then some Top.zeros64 else none
  if pubkeys.length == 0 then none
  let pk0 ← pubkeys[0]?
  let s ← ge_set_infinity chk
  let second_pk ← second_pk_loop chk pubkeys pk0 (pubkeys.length - 1) 1 s
  let (r, pks_hash) ← musig_compute_pks_hash chk pubkeys
  if r == 0 then return (0, agg0, none)
  let (r, pkj) ← ecmult_multi_var_cb chk none (musig_pubkey_agg_callback chk pks_hash pubkeys second_pk) pubkeys.length
  if r == 0 then return (0, agg0, none)
  let (pkp, _) ← ge_set_gej chk pkj
  let y ← fe_normalize_var chk pkp.y
  let pkp := { pkp with y := y }
  let inf ← ge_is_infinity chk pkp
  vcheck chk (inf == 0)
  let cache ← if keyagg_cache then do
      let c ← keyagg_cache_save chk ⟨pkp, second_pk, pks_hash, 0, scalar_zero⟩
      pure (some c)
    else pure none
  let agg ← if agg_pk then do
      let (p, _) ← Ser.extrakeys_ge_even_y chk pkp
      let d ← Top.xonly_pubkey_save chk p
      pure (some d)
    else pure none
  pure (1, agg, cache)

end MagGen
