import CoreSign.Closed
import CoreSign.Sign

namespace CoreSign

open Field Spec Group Scalar MagGen Top Sign Ser CoreVerify Core CoreSha MagConst

theorem sign_attempt' (chk : Bool) (ctx : GenCtx) (hc : GenInv ctx) (hb : ctx.built ≠ 0) (F : ℕ) (hF : F ≤ 2 ^ 32)
    (hash kd : List UInt8) (hm : hash.length = 32) (hk : kd.length = 32) (hv : 1 ≤ beNat kd ∧ beNat kd < n) (j : ℕ) :
    ecdsa_sign chk ctx F hash kd none (if j = 0 then none else some (writeLE32 (UInt32.ofNat j) ++ zeros28)) =
      (ecdsaSign (beNat kd) hash (extraOf j) F).map (fun x => (1, sigBytes x.1 x.2.1)) :=
  sign_attempt (chk := chk) (h0 := Converge.Hd.h0c) (h0n := Converge.Hd.h0nc) (ctx := ctx) (hc := hc) (hb := hb)
    (F := F) (hF := hF) (hash := hash) (kd := kd) (hm := hm) (hk := hk) (hv := hv) (j := j)

theorem grind_loop_spec' (chk : Bool) (ctx : GenCtx) (hc : GenInv ctx) (hb : ctx.built ≠ 0) (F : ℕ)
    (hF : F ≤ 2 ^ 32) (hash kd : List UInt8) (hm : hash.length = 32) (hk : kd.length = 32)
    (hv : 1 ≤ beNat kd ∧ beNat kd < n) :
    ∀ (G j r s rc : ℕ), ecdsaSign (beNat kd) hash (extraOf j) F = some (r, s, rc) →
      grind_loop chk ctx F hash kd true G (UInt32.ofNat j) (1, sigBytes r s) =
        (grindSpec (beNat kd) hash F G j).map (fun x => (1, sigBytes x.1 x.2)) :=
  grind_loop_spec (chk := chk) (h0 := Converge.Hd.h0c) (h0n := Converge.Hd.h0nc) (ctx := ctx) (hc := hc) (hb := hb)
    (F := F) (hF := hF) (hash := hash) (kd := kd) (hm := hm) (hk := hk) (hv := hv)

theorem verifypubkey_self'' (chk : Bool) (ctx : GenCtx) (hc : GenInv ctx) (hb : ctx.built ≠ 0) (F : ℕ)
    (hF : F ≤ 2 ^ 32) (GF : ℕ) (kd : List UInt8) (hk : kd.length = 32) (hv : 1 ≤ beNat kd ∧ beNat kd < n) (c : Bool)
    (init pk : CPubKey) (hpk : CKey.GetPubKey chk ctx ⟨some kd, c⟩ init = some pk) (hash : U256)
    (hg : (grindSpec (beNat kd) hash.data F GF 0).isSome) :
    CKey.VerifyPubKey chk ctx Ecmult.ecmult F GF ⟨some kd, c⟩ pk hash = some true :=
  verifypubkey_self' (chk := chk) (h0n := Converge.Hd.h0nc) (ctx := ctx) (hc := hc) (hb := hb) (F := F) (hF := hF)
    (GF := GF) (kd := kd) (hk := hk) (hv := hv) (c := c) (init := init) (pk := pk) (hpk := hpk) (hash := hash)
    (hg := hg)

theorem cksign_spec'' (chk : Bool) (ctx : GenCtx) (hc : GenInv ctx) (hb : ctx.built ≠ 0) (F : ℕ) (hF : F ≤ 2 ^ 32)
    (GF : ℕ) (kd hash : List UInt8) (hk : kd.length = 32) (hm : hash.length = 32) (hv : 1 ≤ beNat kd ∧ beNat kd < n)
    (c : Bool) (tc : UInt32) :
    match grindSpec (beNat kd) hash F GF 0 with
    | none => CKey.Sign chk ctx Ecmult.ecmult F GF ⟨some kd, c⟩ hash true tc = none
    | some (r, s) => ∃ der, CKey.Sign chk ctx Ecmult.ecmult F GF ⟨some kd, c⟩ hash true tc = some (true, der) ∧
        r < 2 ^ 255 ∧ ecdsaValidLowS (beNat kd • G) (beNat hash) r s = true ∧ derR der = r ∧ derS der = s ∧
        ∀ ht, is_valid_sig_encoding (der ++ [ht]) = some true :=
  cksign_spec' (chk := chk) (h0n := Converge.Hd.h0nc) (ctx := ctx) (hc := hc) (hb := hb) (F := F) (hF := hF)
    (GF := GF) (kd := kd) (hash := hash) (hk := hk) (hm := hm) (hv := hv) (c := c) (tc := tc)

theorem signcompact_spec'' (chk : Bool) (ctx : GenCtx) (hc : GenInv ctx) (hb : ctx.built ≠ 0) (F : ℕ)
    (hF : F ≤ 2 ^ 32) (kd hash : List UInt8) (hk : kd.length = 32) (hm : hash.length = 32)
    (hv : 1 ≤ beNat kd ∧ beNat kd < n) (c : Bool) :
    CKey.SignCompact chk ctx Ecmult.ecmult F ⟨some kd, c⟩ hash =
      (ecdsaSign (beNat kd) hash [] F).map
        (fun x => (true, (27 + x.2.2 + (if c then 4 else 0)).toUInt8 :: (be32 x.1 ++ be32 x.2.1))) :=
  signcompact_spec' (chk := chk) (h0n := Converge.Hd.h0nc) (ctx := ctx) (hc := hc) (hb := hb) (F := F) (hF := hF)
    (kd := kd) (hash := hash) (hk := hk) (hm := hm) (hv := hv) (c := c)

theorem recovercompact_signcompact'' (chk : Bool) (ctx : GenCtx) (hc : GenInv ctx) (hb : ctx.built ≠ 0) (F : ℕ)
    (hF : F ≤ 2 ^ 32) (kd hash : List UInt8) (hk : kd.length = 32) (hm : hash.length = 32)
    (hv : 1 ≤ beNat kd ∧ beNat kd < n) (c : Bool) (init : CPubKey) (sig : List UInt8)
    (hs : CKey.SignCompact chk ctx Ecmult.ecmult F ⟨some kd, c⟩ hash = some (true, sig)) :
    ∃ gp, CKey.GetPubKey chk ctx ⟨some kd, c⟩ init = some gp ∧
      CPubKey.RecoverCompact chk Ecmult.ecmult init hash sig = some (true, gp) ∧ isCompressed gp = c :=
  recovercompact_signcompact' (chk := chk) (h0n := Converge.Hd.h0nc) (ctx := ctx) (hc := hc) (hb := hb) (F := F)
    (hF := hF) (kd := kd) (hash := hash) (hk := hk) (hm := hm) (hv := hv) (c := c) (init := init) (sig := sig)
    (hs := hs)

end CoreSign
