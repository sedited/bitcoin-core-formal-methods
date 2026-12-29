import CoreSign.CKey
import CoreSign.Compact
import CoreSign.Schnorr
import CoreSign.Key
import CoreSign.Pub
import CoreSign.RecoverCompact
import Converge.Hd.Main
import Converge.Full.Main

namespace CoreSign

open Field Spec Group Scalar MagGen Top Sign Ser CoreVerify Core CoreSha MagConst

theorem getpubkey_spec' (chk : Bool) (ctx : GenCtx) (hc : GenInv ctx) (hb : ctx.built ≠ 0)
    (kd : List UInt8) (hk : kd.length = 32) (hv : 1 ≤ beNat kd ∧ beNat kd < n) (c : Bool) (init : CPubKey) :
    ∃ pk, CKey.GetPubKey chk ctx ⟨some kd, c⟩ init = some pk ∧ pk.vch.take pk.size = serOf c (beNat kd • G) ∧
      pubkeyParse (pk.vch.take pk.size) = some (beNat kd • G) ∧ pk.IsValid = true ∧ isCompressed pk = c :=
  getpubkey_spec (h0 := Converge.Hd.h0c) (chk := chk) (ctx := ctx) (hc := hc) (hb := hb) (kd := kd) (hk := hk)
    (hv := hv) (c := c) (init := init)

theorem verifypubkey_self' (chk : Bool) (h0n : H0nc) (ctx : GenCtx) (hc : GenInv ctx)
    (hb : ctx.built ≠ 0) (F : ℕ) (hF : F ≤ 2 ^ 32) (GF : ℕ) (kd : List UInt8) (hk : kd.length = 32)
    (hv : 1 ≤ beNat kd ∧ beNat kd < n) (c : Bool) (init pk : CPubKey)
    (hpk : CKey.GetPubKey chk ctx ⟨some kd, c⟩ init = some pk) (hash : U256)
    (hg : (grindSpec (beNat kd) hash.data F GF 0).isSome) :
    CKey.VerifyPubKey chk ctx Ecmult.ecmult F GF ⟨some kd, c⟩ pk hash = some true :=
  verifypubkey_self (h0 := Converge.Hd.h0c) (h0v := Converge.Full.h0n) (chk := chk) (h0n := h0n) (ctx := ctx)
    (hc := hc) (hb := hb) (F := F) (hF := hF) (GF := GF) (kd := kd) (hk := hk) (hv := hv) (c := c) (init := init)
    (pk := pk) (hpk := hpk) (hash := hash) (hg := hg)

theorem cksign_spec' (chk : Bool) (h0n : H0nc) (ctx : GenCtx) (hc : GenInv ctx)
    (hb : ctx.built ≠ 0) (F : ℕ) (hF : F ≤ 2 ^ 32) (GF : ℕ) (kd hash : List UInt8) (hk : kd.length = 32)
    (hm : hash.length = 32) (hv : 1 ≤ beNat kd ∧ beNat kd < n) (c : Bool) (tc : UInt32) :
    match grindSpec (beNat kd) hash F GF 0 with
    | none => CKey.Sign chk ctx Ecmult.ecmult F GF ⟨some kd, c⟩ hash true tc = none
    | some (r, s) => ∃ der, CKey.Sign chk ctx Ecmult.ecmult F GF ⟨some kd, c⟩ hash true tc = some (true, der) ∧
        r < 2 ^ 255 ∧ ecdsaValidLowS (beNat kd • G) (beNat hash) r s = true ∧ derR der = r ∧ derS der = s ∧
        ∀ ht, is_valid_sig_encoding (der ++ [ht]) = some true :=
  cksign_spec (h0 := Converge.Hd.h0c) (h0v := Converge.Full.h0n) (chk := chk) (h0n := h0n) (ctx := ctx) (hc := hc)
    (hb := hb) (F := F) (hF := hF) (GF := GF) (kd := kd) (hash := hash) (hk := hk) (hm := hm) (hv := hv) (c := c)
    (tc := tc)

theorem signcompact_spec' (chk : Bool) (h0n : H0nc) (ctx : GenCtx)
    (hc : GenInv ctx) (hb : ctx.built ≠ 0) (F : ℕ) (hF : F ≤ 2 ^ 32) (kd hash : List UInt8) (hk : kd.length = 32)
    (hm : hash.length = 32) (hv : 1 ≤ beNat kd ∧ beNat kd < n) (c : Bool) :
    CKey.SignCompact chk ctx Ecmult.ecmult F ⟨some kd, c⟩ hash =
      (ecdsaSign (beNat kd) hash [] F).map
        (fun x => (true, (27 + x.2.2 + (if c then 4 else 0)).toUInt8 :: (be32 x.1 ++ be32 x.2.1))) :=
  signcompact_spec (h0 := Converge.Hd.h0c) (h0f := Converge.Full.h0) (h0v := Converge.Full.h0n) (chk := chk)
    (h0n := h0n) (ctx := ctx) (hc := hc) (hb := hb) (F := F) (hF := hF) (kd := kd) (hash := hash) (hk := hk)
    (hm := hm) (hv := hv) (c := c)

theorem cksignschnorr_spec' (chk : Bool) (ctx : GenCtx) (hc : GenInv ctx) (hb : ctx.built ≠ 0)
    (wbuf hbuf : List UInt8) (hw : wbuf.length = 64) (hh : hbuf.length = 64) (kd : List UInt8) (hk : kd.length = 32)
    (hv : 1 ≤ beNat kd ∧ beNat kd < n) (c : Bool) (hash aux : List UInt8) (hm : hash.length = 32)
    (ha : aux.length = 32) (mr : Option (List UInt8)) (hmr : ∀ m, mr = some m → m.length = 32) :
    CKey.SignSchnorr chk ctx Ecmult.ecmult wbuf hbuf ⟨some kd, c⟩ hash mr aux =
      some (match tweakedKey (beNat kd) mr with
        | none => (false, none)
        | some d' => match bip340Sign (be32 d') hash aux with
          | some sig => (true, some sig)
          | none => (false, some (List.replicate 64 0))) :=
  cksignschnorr_spec (h0 := Converge.Hd.h0c) (h0f := Converge.Full.h0) (chk := chk) (ctx := ctx) (hc := hc) (hb := hb)
    (wbuf := wbuf) (hbuf := hbuf) (hw := hw) (hh := hh) (kd := kd) (hk := hk) (hv := hv) (c := c) (hash := hash)
    (aux := aux) (hm := hm) (ha := ha) (mr := mr) (hmr := hmr)

theorem recovercompact_spec' (chk : Bool) (pk : CPubKey) (hash : List UInt8) (hm : hash.length = 32)
    (sig : List UInt8) :
    CPubKey.RecoverCompact chk Ecmult.ecmult pk hash sig =
      some (match recoverCompactSpec hash sig with
        | some (Q, c) => (true, pk.Set (serOf c Q))
        | none => (false, pk)) :=
  recovercompact_spec (h0 := Converge.Full.h0) (h0n := Converge.Full.h0n) (chk := chk) (pk := pk) (hash := hash)
    (hm := hm) (sig := sig)

theorem recovercompact_signcompact' (chk : Bool) (h0n : H0nc) (ctx : GenCtx) (hc : GenInv ctx)
    (hb : ctx.built ≠ 0) (F : ℕ) (hF : F ≤ 2 ^ 32) (kd hash : List UInt8) (hk : kd.length = 32)
    (hm : hash.length = 32) (hv : 1 ≤ beNat kd ∧ beNat kd < n) (c : Bool) (init : CPubKey) (sig : List UInt8)
    (hs : CKey.SignCompact chk ctx Ecmult.ecmult F ⟨some kd, c⟩ hash = some (true, sig)) :
    ∃ gp, CKey.GetPubKey chk ctx ⟨some kd, c⟩ init = some gp ∧
      CPubKey.RecoverCompact chk Ecmult.ecmult init hash sig = some (true, gp) ∧ isCompressed gp = c :=
  recovercompact_signcompact (h0 := Converge.Hd.h0c) (h0f := Converge.Full.h0) (h0v := Converge.Full.h0n)
    (chk := chk) (h0n := h0n) (ctx := ctx) (hc := hc) (hb := hb) (F := F) (hF := hF) (kd := kd) (hash := hash)
    (hk := hk) (hm := hm) (hv := hv) (c := c) (init := init) (sig := sig) (hs := hs)

theorem ckey_set_getpubkey' (chk : Bool) (ctx : GenCtx) (hc : GenInv ctx) (hb : ctx.built ≠ 0) (key k : CKey)
    (vch : List UInt8) (c : Bool) (hs : CKey.Set chk key vch c = some k) (hv : k.IsValid = true) (init : CPubKey) :
    ∃ pk, CKey.GetPubKey chk ctx k init = some pk ∧ pk.vch.take pk.size = serOf c (beNat vch • G) ∧
      pubkeyParse (pk.vch.take pk.size) = some (beNat vch • G) ∧ pk.IsValid = true ∧ isCompressed pk = c := by
  obtain ⟨rfl, hk, hr⟩ := ckey_set_some chk key k vch c hs hv
  exact getpubkey_spec' chk ctx hc hb vch hk hr c init

theorem computekeypair_copy_spec' (chk : Bool) (ctx : GenCtx) (hc : GenInv ctx) (hb : ctx.built ≠ 0)
    (wbuf hbuf : List UInt8) (hw : wbuf.length = 64) (hh : hbuf.length = 64) (kd : List UInt8) (hk : kd.length = 32)
    (hv : 1 ≤ beNat kd ∧ beNat kd < n) (c : Bool) (hash aux : List UInt8) (hm : hash.length = 32)
    (ha : aux.length = 32) (mr : Option (List UInt8)) (hmr : ∀ m, mr = some m → m.length = 32) :
    (CKey.ComputeKeyPair chk ctx Ecmult.ecmult wbuf hbuf ⟨some kd, c⟩ mr >>= fun kp =>
      KeyPair.SignSchnorr chk ctx Ecmult.ecmult (KeyPair.copy kp) hash aux) =
      some (match tweakedKey (beNat kd) mr with
        | none => (false, none)
        | some d' => match bip340Sign (be32 d') hash aux with
          | some sig => (true, some sig)
          | none => (false, some (List.replicate 64 0))) := by
  rw [computekeypair_copy_sign]
  exact cksignschnorr_spec' chk ctx hc hb wbuf hbuf hw hh kd hk hv c hash aux hm ha mr hmr

end CoreSign
