import Sign.Closed

namespace Sign

open Field Spec Group Scalar MagGen Top Modinv Ecmult WeierstrassCurve.Affine

theorem ecdsa_sig_sign_spec' (chk : Bool) (ctx : GenCtx) (hc : GenInv ctx) (sec msg non : Sc) (hd : sval sec < N)
    (hm : sval msg < N) (hk1 : 1 ≤ sval non) (hkn : sval non < N) :
    ∃ ok r s recid, ecdsa_sig_sign chk ctx sec msg non = some (ok, r, s, recid) ∧ sval r < N ∧ sval s < N ∧
      0 ≤ recid ∧
      match ecdsaSignK (sval sec) (sval msg) (sval non) with
      | some (r', s', rec') => ok = true ∧ sval r = r' ∧ sval s = s' ∧ recid = rec'
      | none => ok = false :=
  ecdsa_sig_sign_spec (chk := chk) (h0 := Converge.Hd.h0c) (h0n := Converge.Hd.h0nc) (ctx := ctx) (hc := hc)
    (sec := sec) (msg := msg) (non := non) (hd := hd) (hm := hm) (hk1 := hk1) (hkn := hkn)

theorem sign_loop_spec' (chk : Bool) (ctx : GenCtx) (hc : GenInv ctx) (msg32 key32 : List UInt8)
    (hm : msg32.length = 32) (hk : key32.length = 32) (data : Option (List UInt8))
    (hd : ∀ d, data = some d → d.length = 32) (sec msg : Sc) (dS : ℕ) (hsec : sval sec = dS) (hdn : dS < n)
    (hmsg : sval msg = beNat msg32 % n) :
    ∀ (fuel c : ℕ) (st : Sc × Sc × Int), c + fuel ≤ 2 ^ 32 →
      LoopRes ((List.range fuel).findSome? (fun j => ecdsaAttemptS dS key32 msg32 (data.getD []) (c + j)))
        (sign_loop chk ctx none msg32 key32 data sec msg fuel (UInt32.ofNat c) st) :=
  sign_loop_spec (chk := chk) (h0 := Converge.Hd.h0c) (h0n := Converge.Hd.h0nc) (ctx := ctx) (hc := hc)
    (msg32 := msg32) (key32 := key32) (hm := hm) (hk := hk) (data := data) (hd := hd) (sec := sec) (msg := msg)
    (dS := dS) (hsec := hsec) (hdn := hdn) (hmsg := hmsg)

theorem sign_inner_spec' (chk : Bool) (ctx : GenCtx) (hc : GenInv ctx) (fuel : ℕ) (hf : fuel ≤ 2 ^ 32)
    (msg32 seckey : List UInt8) (hm : msg32.length = 32) (hk : seckey.length = 32) (data : Option (List UInt8))
    (hd : ∀ d, data = some d → d.length = 32) :
    InnerRes (if 1 ≤ beNat seckey ∧ beNat seckey < n then ecdsaSign (beNat seckey) msg32 (data.getD []) fuel
      else attemptsInvalid seckey msg32 (data.getD []) fuel) (decide (1 ≤ beNat seckey ∧ beNat seckey < n))
      (ecdsa_sign_inner chk ctx fuel msg32 seckey none data) :=
  sign_inner_spec (chk := chk) (h0 := Converge.Hd.h0c) (h0n := Converge.Hd.h0nc) (ctx := ctx) (hc := hc)
    (fuel := fuel) (hf := hf) (msg32 := msg32) (seckey := seckey) (hm := hm) (hk := hk) (data := data) (hd := hd)

theorem ecdsa_sign_spec'' (chk : Bool) (ctx : GenCtx) (hc : GenInv ctx) (hb : ctx.built ≠ 0) (fuel : ℕ)
    (hf : fuel ≤ 2 ^ 32) (msg32 seckey : List UInt8) (hm : msg32.length = 32) (hk : seckey.length = 32)
    (data : Option (List UInt8)) (hd : ∀ d, data = some d → d.length = 32) :
    ecdsa_sign chk ctx fuel msg32 seckey none data =
      if 1 ≤ beNat seckey ∧ beNat seckey < n then
        (ecdsaSign (beNat seckey) msg32 (data.getD []) fuel).map (fun x => (1, sigBytes x.1 x.2.1))
      else (attemptsInvalid seckey msg32 (data.getD []) fuel).map (fun _ => (0, zeros64)) :=
  ecdsa_sign_spec' (chk := chk) (h0n := Converge.Hd.h0nc) (ctx := ctx) (hc := hc) (hb := hb) (fuel := fuel)
    (hf := hf) (msg32 := msg32) (seckey := seckey) (hm := hm) (hk := hk) (data := data) (hd := hd)

theorem ecdsa_sign_recoverable_spec'' (chk : Bool) (ctx : GenCtx) (hc : GenInv ctx) (hb : ctx.built ≠ 0) (fuel : ℕ)
    (hf : fuel ≤ 2 ^ 32) (msg32 seckey : List UInt8) (hm : msg32.length = 32) (hk : seckey.length = 32)
    (data : Option (List UInt8)) (hd : ∀ d, data = some d → d.length = 32) :
    ecdsa_sign_recoverable chk ctx fuel msg32 seckey none data =
      if 1 ≤ beNat seckey ∧ beNat seckey < n then
        (ecdsaSign (beNat seckey) msg32 (data.getD []) fuel).map
          (fun x => (1, sigBytes x.1 x.2.1 ++ [x.2.2.toUInt8]))
      else (attemptsInvalid seckey msg32 (data.getD []) fuel).map (fun _ => (0, zeros64 ++ [0])) :=
  ecdsa_sign_recoverable_spec' (chk := chk) (h0n := Converge.Hd.h0nc) (ctx := ctx) (hc := hc) (hb := hb)
    (fuel := fuel) (hf := hf) (msg32 := msg32) (seckey := seckey) (hm := hm) (hk := hk) (data := data) (hd := hd)

theorem ecdsa_sign_sound'' (chk : Bool) (ctx : GenCtx) (hc : GenInv ctx) (hb : ctx.built ≠ 0) (fuel : ℕ)
    (hf : fuel ≤ 2 ^ 32) (msg32 seckey : List UInt8) (hm : msg32.length = 32) (hk : seckey.length = 32)
    (data : Option (List UInt8)) (hd : ∀ d, data = some d → d.length = 32) (sig : List UInt8)
    (hs : ecdsa_sign chk ctx fuel msg32 seckey none data = some (1, sig)) :
    ∃ r s, sig = sigBytes r s ∧ ecdsaValidLowS (beNat seckey • G) (beNat msg32) r s = true :=
  ecdsa_sign_sound' (chk := chk) (h0n := Converge.Hd.h0nc) (ctx := ctx) (hc := hc) (hb := hb) (fuel := fuel)
    (hf := hf) (msg32 := msg32) (seckey := seckey) (hm := hm) (hk := hk) (data := data) (hd := hd) (sig := sig)
    (hs := hs)

end Sign
