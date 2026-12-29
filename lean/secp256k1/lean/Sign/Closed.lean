import Sign.Final
import Sign.Keys
import Sign.Api
import Sign.Schnorr
import Converge.Hd.Main
import Converge.Full.Main

namespace Sign

open Field Spec Group Scalar MagGen Top Modinv WeierstrassCurve.Affine

theorem ec_pubkey_create_spec' (chk : Bool) (ctx : GenCtx) (hc : GenInv ctx) (hb : ctx.built ≠ 0)
    (seckey : List UInt8) (hk : seckey.length = 32) :
    ec_pubkey_create chk ctx seckey =
      some (if 1 ≤ beNat seckey ∧ beNat seckey < n then (1, ptBytes (beNat seckey • G)) else (0, zeros64)) :=
  ec_pubkey_create_spec (h0 := Converge.Hd.h0c) (chk := chk) (ctx := ctx) (hc := hc) (hb := hb) (seckey := seckey)
    (hk := hk)

theorem keypair_create_spec' (chk : Bool) (ctx : GenCtx) (hc : GenInv ctx) (hb : ctx.built ≠ 0)
    (seckey : List UInt8) (hk : seckey.length = 32) :
    keypair_create chk ctx seckey =
      some (if 1 ≤ beNat seckey ∧ beNat seckey < n then (1, seckey ++ ptBytes (beNat seckey • G))
        else (0, zeros96)) :=
  keypair_create_spec (h0 := Converge.Hd.h0c) (chk := chk) (ctx := ctx) (hc := hc) (hb := hb) (seckey := seckey)
    (hk := hk)

theorem schnorrsig_sign_internal_spec' (chk : Bool) (ctx : GenCtx) (hc : GenInv ctx)
    (hb : ctx.built ≠ 0) (msg seckey : List UInt8) (hm : msg.length < 2 ^ 60) (hk : seckey.length = 32)
    (hv : 1 ≤ beNat seckey ∧ beNat seckey < n) (ndata : Option (List UInt8))
    (hd : ∀ d, ndata = some d → d.length = 32) :
    schnorrsig_sign_internal chk ctx msg (seckey ++ ptBytes (beNat seckey • G)) none ndata =
      some (match bip340Sign seckey msg (ndata.getD zeros32) with
        | some sig => (1, sig)
        | none => (0, zeros64)) :=
  schnorrsig_sign_internal_spec (h0 := Converge.Hd.h0c) (chk := chk) (ctx := ctx) (hc := hc) (hb := hb) (msg := msg)
    (seckey := seckey) (hm := hm) (hk := hk) (hv := hv) (ndata := ndata) (hd := hd)

theorem schnorrsig_sign32_spec' (chk : Bool) (ctx : GenCtx) (hc : GenInv ctx) (hb : ctx.built ≠ 0)
    (msg32 seckey : List UInt8) (hm : msg32.length = 32) (hk : seckey.length = 32)
    (hv : 1 ≤ beNat seckey ∧ beNat seckey < n) (aux : Option (List UInt8)) (ha : ∀ d, aux = some d → d.length = 32) :
    schnorrsig_sign32 chk ctx msg32 (seckey ++ ptBytes (beNat seckey • G)) aux =
      some (match bip340Sign seckey msg32 (aux.getD zeros32) with
        | some sig => (1, sig)
        | none => (0, zeros64)) :=
  schnorrsig_sign32_spec (h0 := Converge.Hd.h0c) (chk := chk) (ctx := ctx) (hc := hc) (hb := hb) (msg32 := msg32)
    (seckey := seckey) (hm := hm) (hk := hk) (hv := hv) (aux := aux) (ha := ha)

theorem schnorrsig_sign_custom_spec' (chk : Bool) (ctx : GenCtx) (hc : GenInv ctx) (hb : ctx.built ≠ 0)
    (msg seckey : List UInt8) (hm : msg.length < 2 ^ 60) (hk : seckey.length = 32)
    (hv : 1 ≤ beNat seckey ∧ beNat seckey < n) (ndata : Option (List UInt8))
    (hd : ∀ d, ndata = some d → d.length = 32) (noncefp : Option (NonceFn NonceFpH))
    (hp : nonce_builtin noncefp = true) :
    schnorrsig_sign_custom chk ctx msg (seckey ++ ptBytes (beNat seckey • G))
        (some ⟨schnorrsig_extraparams_magic, noncefp, ndata⟩) =
      some (match bip340Sign seckey msg (ndata.getD zeros32) with
        | some sig => (1, sig)
        | none => (0, zeros64)) :=
  schnorrsig_sign_custom_spec (h0 := Converge.Hd.h0c) (chk := chk) (ctx := ctx) (hc := hc) (hb := hb) (msg := msg)
    (seckey := seckey) (hm := hm) (hk := hk) (hv := hv) (ndata := ndata) (hd := hd) (noncefp := noncefp) (hp := hp)

theorem ecdsa_sign_spec' (chk : Bool) (h0n : H0nc) (ctx : GenCtx) (hc : GenInv ctx) (hb : ctx.built ≠ 0)
    (fuel : ℕ) (hf : fuel ≤ 2 ^ 32) (msg32 seckey : List UInt8) (hm : msg32.length = 32) (hk : seckey.length = 32)
    (data : Option (List UInt8)) (hd : ∀ d, data = some d → d.length = 32) :
    ecdsa_sign chk ctx fuel msg32 seckey none data =
      if 1 ≤ beNat seckey ∧ beNat seckey < n then
        (ecdsaSign (beNat seckey) msg32 (data.getD []) fuel).map (fun x => (1, sigBytes x.1 x.2.1))
      else (attemptsInvalid seckey msg32 (data.getD []) fuel).map (fun _ => (0, zeros64)) :=
  ecdsa_sign_spec (h0 := Converge.Hd.h0c) (chk := chk) (h0n := h0n) (ctx := ctx) (hc := hc) (hb := hb) (fuel := fuel)
    (hf := hf) (msg32 := msg32) (seckey := seckey) (hm := hm) (hk := hk) (data := data) (hd := hd)

theorem ecdsa_sign_recoverable_spec' (chk : Bool) (h0n : H0nc) (ctx : GenCtx) (hc : GenInv ctx)
    (hb : ctx.built ≠ 0) (fuel : ℕ) (hf : fuel ≤ 2 ^ 32) (msg32 seckey : List UInt8) (hm : msg32.length = 32)
    (hk : seckey.length = 32) (data : Option (List UInt8)) (hd : ∀ d, data = some d → d.length = 32) :
    ecdsa_sign_recoverable chk ctx fuel msg32 seckey none data =
      if 1 ≤ beNat seckey ∧ beNat seckey < n then
        (ecdsaSign (beNat seckey) msg32 (data.getD []) fuel).map
          (fun x => (1, sigBytes x.1 x.2.1 ++ [x.2.2.toUInt8]))
      else (attemptsInvalid seckey msg32 (data.getD []) fuel).map (fun _ => (0, zeros64 ++ [0])) :=
  ecdsa_sign_recoverable_spec (h0 := Converge.Hd.h0c) (chk := chk) (h0n := h0n) (ctx := ctx) (hc := hc) (hb := hb)
    (fuel := fuel) (hf := hf) (msg32 := msg32) (seckey := seckey) (hm := hm) (hk := hk) (data := data) (hd := hd)

theorem ecdsa_sign_sound' (chk : Bool) (h0n : H0nc) (ctx : GenCtx) (hc : GenInv ctx)
    (hb : ctx.built ≠ 0) (fuel : ℕ) (hf : fuel ≤ 2 ^ 32) (msg32 seckey : List UInt8) (hm : msg32.length = 32)
    (hk : seckey.length = 32) (data : Option (List UInt8)) (hd : ∀ d, data = some d → d.length = 32)
    (sig : List UInt8) (hs : ecdsa_sign chk ctx fuel msg32 seckey none data = some (1, sig)) :
    ∃ r s, sig = sigBytes r s ∧ ecdsaValidLowS (beNat seckey • G) (beNat msg32) r s = true :=
  ecdsa_sign_sound (h0 := Converge.Hd.h0c) (chk := chk) (h0n := h0n) (ctx := ctx) (hc := hc) (hb := hb) (fuel := fuel)
    (hf := hf) (msg32 := msg32) (seckey := seckey) (hm := hm) (hk := hk) (data := data) (hd := hd) (sig := sig)
    (hs := hs)

end Sign
