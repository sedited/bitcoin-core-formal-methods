import Ell.Core
import Converge.Hd.Main
import Converge.Full.Main

namespace Ell

open Field Spec Modinv Group MagConst Libsecp MagGen Top
open Sha256 (BufRel)

theorem xswiftec_inv_var_spec'' (chk : Bool) (x u : Fe) (hx : Valid x) (hu : Valid u)
    (hxc : IsSquare (toF x ^ 3 + 7)) (c : Int) (hc : 0 ≤ c ∧ c < 8) :
    ∃ r, xswiftec_inv_var chk x u c = some r ∧ r.map toF = xswiftecInv (toF x) (toF u) c.toNat ∧
      ∀ t, r = some t → Valid t ∧ t.magnitude = 1 :=
  xswiftec_inv_var_val Converge.Full.h0 chk x u hx hu hxc c hc

theorem xelligatorswift_var_spec'' (chk : Bool) (fuel : ℕ) (hf : fuel ≤ 2 ^ 31) (x : Fe) (hx : Valid x)
    (hxc : IsSquare (toF x ^ 3 + 7)) (hasher : Sha) (M : List UInt8)
    (hr : BufRel hasher.s hasher.buf hasher.bytes.toNat M) (hl : M.length < 2 ^ 40) (hm : M.length % 64 ≤ 51) :
    LoopRel (xelligatorswift_var chk fuel x hasher)
      (ellFindV chk (toF x) ((List.range fuel).map (candOf (fun c => Sha256.sha256 (M ++ le4 c))))) := by
  have h := loop_spec Converge.Full.h0 chk x hx hxc hasher M hr hl hm fuel 0 [] 0 0 (by omega)
    (by unfold LState; simp)
  rw [← List.range_eq_range'] at h
  exact h

theorem elligatorswift_var_spec'' (chk : Bool) (fuel : ℕ) (hf : fuel ≤ 2 ^ 31) (p : Ge) (hpx : Valid p.x)
    (hpy : Valid p.y) (hny : p.y.normalized = 1) (hxc : IsSquare (toF p.x ^ 3 + 7)) (hasher : Sha)
    (M : List UInt8) (hr : BufRel hasher.s hasher.buf hasher.bytes.toNat M) (hl : M.length < 2 ^ 40)
    (hm : M.length % 64 ≤ 51) :
    ParRel (elligatorswift_var chk fuel p hasher)
      (ellFindV chk (toF p.x) ((List.range fuel).map (candOf (fun c => Sha256.sha256 (M ++ le4 c))))) (toF p.y) :=
  ell_var_spec Converge.Full.h0 chk fuel hf p hpx hpy hny hxc hasher M hr hl hm

theorem ellswift_create_spec'' (chk : Bool) (ctx : GenCtx) (hc : GenInv ctx) (hb : ctx.built ≠ 0) (fuel : ℕ)
    (hf : fuel ≤ 2 ^ 31) (seckey : List UInt8) (hk : seckey.length = 32) (aux : Option (List UInt8))
    (ha : ∀ a, aux = some a → a.length = 32) :
    ellswift_create chk ctx fuel seckey aux =
      (ellswiftCreateV chk seckey aux fuel).map (fun r => (if r.1 then 1 else 0, r.2)) :=
  create_spec Converge.Full.h0 Converge.Hd.h0c chk ctx hc hb fuel hf seckey hk aux ha

theorem ellswift_create_plain'' (ctx : GenCtx) (hc : GenInv ctx) (hb : ctx.built ≠ 0) (fuel : ℕ)
    (hf : fuel ≤ 2 ^ 31) (seckey : List UInt8) (hk : seckey.length = 32) (aux : Option (List UInt8))
    (ha : ∀ a, aux = some a → a.length = 32) :
    ellswift_create false ctx fuel seckey aux =
      (ellswiftCreate seckey aux fuel).map (fun r => (if r.1 then 1 else 0, r.2)) := by
  rw [ellswift_create_spec'' false ctx hc hb fuel hf seckey hk aux ha, createV_false]

theorem ellswift_create_verify'' (ctx : GenCtx) (hc : GenInv ctx) (hb : ctx.built ≠ 0) (fuel : ℕ)
    (hf : fuel ≤ 2 ^ 31) (seckey : List UInt8) (hk : seckey.length = 32) (aux : Option (List UInt8))
    (ha : ∀ a, aux = some a → a.length = 32) (r : Int × List UInt8)
    (h : ellswift_create true ctx fuel seckey aux = some r) :
    (ellswiftCreate seckey aux fuel).map (fun r => (if r.1 then 1 else 0, r.2)) = some r := by
  rw [ellswift_create_spec'' true ctx hc hb fuel hf seckey hk aux ha] at h
  obtain ⟨v, hV, hv⟩ := Option.map_eq_some_iff.mp h
  have e : ellswiftCreate seckey aux fuel = some v := by
    unfold ellswiftCreateV at hV
    unfold ellswiftCreate
    simp only [] at hV ⊢
    generalize ((if decide (1 ≤ beNat seckey ∧ beNat seckey < n) = true then beNat seckey else 1) • G : Pt 7) = P
      at hV ⊢
    rcases P with _ | ⟨x, y, h⟩
    · cases hV
    · obtain ⟨⟨u32, t⟩, hF, hV⟩ := Option.bind_eq_some_iff.mp hV
      exact Option.bind_eq_some_iff.mpr ⟨(u32, t), ellFindV_true x _ _ hF, hV⟩
  rw [e, Option.map_some, hv]

theorem ellswift_create_sound'' (chk : Bool) (ctx : GenCtx) (hc : GenInv ctx) (hb : ctx.built ≠ 0) (fuel : ℕ)
    (hf : fuel ≤ 2 ^ 31) (seckey : List UInt8) (hk : seckey.length = 32) (aux : Option (List UInt8))
    (ha : ∀ a, aux = some a → a.length = 32) (ell : List UInt8)
    (he : ellswift_create chk ctx fuel seckey aux = some (1, ell))
    (hu : chk = true ∨ (beNat (ell.take 32) : F) ≠ 0) (chk' : Bool) :
    (1 ≤ beNat seckey ∧ beNat seckey < n) ∧ ell.length = 64 ∧
      xOf (beNat seckey • G) = some (xswiftec (beNat (ell.take 32) : F) (beNat (ell.drop 32) : F)) ∧
      ellswift_decode chk' ell = some (1, ptBytes (beNat seckey • G)) :=
  create_sound Converge.Full.h0 Converge.Hd.h0c chk ctx hc hb fuel hf seckey hk aux ha ell he hu chk'

theorem ellswift_xdh_bip324'' (chk : Bool) (a b sk : List UInt8) (ha : a.length = 64) (hb : b.length = 64)
    (hk : sk.length = 32) (party : Int) (hv : 1 ≤ beNat sk ∧ beNat sk < n) :
    ∃ x32, ellswiftEcdhXonly (if party != 0 then a else b) (beNat sk) = some x32 ∧
      ellswift_xdh chk a b sk party .bip324 = some (1, taggedHash bip324Tag (a ++ b ++ x32)) :=
  xdh_spec Converge.Hd.h0c chk a b sk ha hb hk party hv

theorem EllSwiftCreate_spec'' (chk : Bool) (ctx : GenCtx) (hc : GenInv ctx) (hb : ctx.built ≠ 0) (fuel : ℕ)
    (hf : fuel ≤ 2 ^ 31) (kd : List UInt8) (hk : kd.length = 32) (hv : 1 ≤ beNat kd ∧ beNat kd < n) (c : Bool)
    (ent : List UInt8) (he : ent.length = 32) :
    EllSwiftCreate chk ctx fuel ⟨some kd, c⟩ ent = (ellswiftCreateV chk kd (some ent) fuel).map Prod.snd :=
  ckcreate_spec Converge.Full.h0 Converge.Hd.h0c chk ctx hc hb fuel hf kd hk hv c ent he

theorem EllSwiftCreate_plain'' (ctx : GenCtx) (hc : GenInv ctx) (hb : ctx.built ≠ 0) (fuel : ℕ)
    (hf : fuel ≤ 2 ^ 31) (kd : List UInt8) (hk : kd.length = 32) (hv : 1 ≤ beNat kd ∧ beNat kd < n) (c : Bool)
    (ent : List UInt8) (he : ent.length = 32) :
    EllSwiftCreate false ctx fuel ⟨some kd, c⟩ ent = (ellswiftCreate kd (some ent) fuel).map Prod.snd :=
  ckcreate_plain Converge.Full.h0 Converge.Hd.h0c ctx hc hb fuel hf kd hk hv c ent he

theorem EllSwiftCreate_sound'' (chk : Bool) (ctx : GenCtx) (hc : GenInv ctx) (hb : ctx.built ≠ 0) (fuel : ℕ)
    (hf : fuel ≤ 2 ^ 31) (kd : List UInt8) (hk : kd.length = 32) (hv : 1 ≤ beNat kd ∧ beNat kd < n) (c : Bool)
    (ent : List UInt8) (he : ent.length = 32) (enc : List UInt8)
    (hcr : EllSwiftCreate chk ctx fuel ⟨some kd, c⟩ ent = some enc)
    (hu : chk = true ∨ (beNat (enc.take 32) : F) ≠ 0) (chk' : Bool) :
    enc.length = 64 ∧ xOf (beNat kd • G) = some (xswiftec (beNat (enc.take 32) : F) (beNat (enc.drop 32) : F)) ∧
      ellswift_decode chk' enc = some (1, ptBytes (beNat kd • G)) :=
  ckcreate_sound Converge.Full.h0 Converge.Hd.h0c chk ctx hc hb fuel hf kd hk hv c ent he enc hcr hu chk'

theorem ComputeBIP324ECDHSecret_spec'' (chk : Bool) (kd : List UInt8) (hk : kd.length = 32)
    (hv : 1 ≤ beNat kd ∧ beNat kd < n) (c : Bool) (their our : List UInt8) (ht : their.length = 64)
    (ho : our.length = 64) (initiating : Bool) :
    ComputeBIP324ECDHSecret chk ⟨some kd, c⟩ their our initiating = v2Ecdh (beNat kd) their our initiating :=
  compute_spec Converge.Hd.h0c chk kd hk hv c their our ht ho initiating

theorem handshake_any'' (chk : Bool) (ka kb : List UInt8) (hka : ka.length = 32) (hkb : kb.length = 32)
    (hva : 1 ≤ beNat ka ∧ beNat ka < n) (hvb : 1 ≤ beNat kb ∧ beNat kb < n) (ca cb : Bool) (ea eb : List UInt8)
    (hla : ea.length = 64) (hlb : eb.length = 64)
    (hea : xOf (beNat ka • G) = some (xswiftec (beNat (ea.take 32) : F) (beNat (ea.drop 32) : F)))
    (heb : xOf (beNat kb • G) = some (xswiftec (beNat (eb.take 32) : F) (beNat (eb.drop 32) : F))) :
    ∃ s, ComputeBIP324ECDHSecret chk ⟨some ka, ca⟩ eb ea true = some s ∧
      ComputeBIP324ECDHSecret chk ⟨some kb, cb⟩ ea eb false = some s ∧
      s = taggedHash bip324Tag (ea ++ eb ++ be32 (match (beNat ka * beNat kb) • G with
        | .zero => 0
        | .some x _ _ => x).val) :=
  handshake_any Converge.Hd.h0c chk ka kb hka hkb hva hvb ca cb ea eb hla hlb hea heb

theorem handshake'' (chk : Bool) (ctx : GenCtx) (hc : GenInv ctx) (hb : ctx.built ≠ 0) (fuel : ℕ)
    (hf : fuel ≤ 2 ^ 31) (ka kb : List UInt8) (hka : ka.length = 32) (hkb : kb.length = 32)
    (hva : 1 ≤ beNat ka ∧ beNat ka < n) (hvb : 1 ≤ beNat kb ∧ beNat kb < n) (ca cb : Bool) (entA entB : List UInt8)
    (hA : entA.length = 32) (hB : entB.length = 32) (ea eb : List UInt8)
    (hcA : EllSwiftCreate chk ctx fuel ⟨some ka, ca⟩ entA = some ea)
    (hcB : EllSwiftCreate chk ctx fuel ⟨some kb, cb⟩ entB = some eb)
    (huA : chk = true ∨ (beNat (ea.take 32) : F) ≠ 0) (huB : chk = true ∨ (beNat (eb.take 32) : F) ≠ 0)
    (chk' : Bool) :
    ∃ s, ComputeBIP324ECDHSecret chk' ⟨some ka, ca⟩ eb ea true = some s ∧
      ComputeBIP324ECDHSecret chk' ⟨some kb, cb⟩ ea eb false = some s ∧
      s = taggedHash bip324Tag (ea ++ eb ++ be32 (match (beNat ka * beNat kb) • G with
        | .zero => 0
        | .some x _ _ => x).val) :=
  handshake Converge.Full.h0 Converge.Hd.h0c chk ctx hc hb fuel hf ka kb hka hkb hva hvb ca cb entA entB hA hB ea eb
    hcA hcB huA huB chk'

end Ell
