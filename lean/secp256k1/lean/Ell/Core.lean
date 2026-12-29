import Ell.Ecdh

namespace Ell

open Field Spec Modinv Group MagConst Libsecp MagGen Top

theorem createV_valid (chk : Bool) (seckey : List UInt8) (hv : 1 ≤ beNat seckey ∧ beNat seckey < n)
    (aux : Option (List UInt8)) (fuel : ℕ) (r : Bool × List UInt8) (h : ellswiftCreateV chk seckey aux fuel = some r) :
    r.1 = true := by
  unfold ellswiftCreateV at h
  simp only [decide_eq_true hv, ite_true] at h
  revert h
  cases (beNat seckey • G : Pt 7) with
  | zero => intro h; cases h
  | some x y _ =>
    intro h
    obtain ⟨⟨u32, t⟩, -, h⟩ := Option.bind_eq_some_iff.mp h
    simp only [Option.pure_def, Option.some.injEq] at h
    rw [← h]

theorem ckcreate_spec (h0 : H0) (h0c : H0c) (chk : Bool) (ctx : GenCtx) (hc : GenInv ctx) (hb : ctx.built ≠ 0)
    (fuel : ℕ) (hf : fuel ≤ 2 ^ 31) (kd : List UInt8) (hk : kd.length = 32) (hv : 1 ≤ beNat kd ∧ beNat kd < n)
    (c : Bool) (ent : List UInt8) (he : ent.length = 32) :
    EllSwiftCreate chk ctx fuel ⟨some kd, c⟩ ent = (ellswiftCreateV chk kd (some ent) fuel).map Prod.snd := by
  unfold EllSwiftCreate
  simp only [he, bne_self_eq_false, Bool.false_eq_true, ite_false]
  rw [create_spec h0 h0c chk ctx hc hb fuel hf kd hk (some ent) (fun a h => by cases h; exact he)]
  rcases hV : ellswiftCreateV chk kd (some ent) fuel with _ | ⟨b, enc⟩
  · rfl
  · have hb1 : b = true := createV_valid chk kd hv (some ent) fuel (b, enc) hV
    subst hb1
    rfl

theorem ckcreate_plain (h0 : H0) (h0c : H0c) (ctx : GenCtx) (hc : GenInv ctx) (hb : ctx.built ≠ 0) (fuel : ℕ)
    (hf : fuel ≤ 2 ^ 31) (kd : List UInt8) (hk : kd.length = 32) (hv : 1 ≤ beNat kd ∧ beNat kd < n) (c : Bool)
    (ent : List UInt8) (he : ent.length = 32) :
    EllSwiftCreate false ctx fuel ⟨some kd, c⟩ ent = (ellswiftCreate kd (some ent) fuel).map Prod.snd := by
  rw [ckcreate_spec h0 h0c false ctx hc hb fuel hf kd hk hv c ent he, createV_false]

theorem ckcreate_sound (h0 : H0) (h0c : H0c) (chk : Bool) (ctx : GenCtx) (hc : GenInv ctx) (hb : ctx.built ≠ 0)
    (fuel : ℕ) (hf : fuel ≤ 2 ^ 31) (kd : List UInt8) (hk : kd.length = 32) (hv : 1 ≤ beNat kd ∧ beNat kd < n)
    (c : Bool) (ent : List UInt8) (he : ent.length = 32) (enc : List UInt8)
    (hcr : EllSwiftCreate chk ctx fuel ⟨some kd, c⟩ ent = some enc)
    (hu : chk = true ∨ (beNat (enc.take 32) : F) ≠ 0) (chk' : Bool) :
    enc.length = 64 ∧ xOf (beNat kd • G) = some (xswiftec (beNat (enc.take 32) : F) (beNat (enc.drop 32) : F)) ∧
      ellswift_decode chk' enc = some (1, ptBytes (beNat kd • G)) := by
  rw [ckcreate_spec h0 h0c chk ctx hc hb fuel hf kd hk hv c ent he] at hcr
  obtain ⟨⟨b, e⟩, hV, he2⟩ := Option.map_eq_some_iff.mp hcr
  simp only [] at he2
  subst he2
  have hb1 : b = true := createV_valid chk kd hv (some ent) fuel (b, e) hV
  subst hb1
  have hc' : ellswift_create chk ctx fuel kd (some ent) = some (1, e) := by
    rw [create_spec h0 h0c chk ctx hc hb fuel hf kd hk (some ent) (fun a h => by cases h; exact he), hV]
    rfl
  obtain ⟨-, hl, hx, hd⟩ := create_sound h0 h0c chk ctx hc hb fuel hf kd hk (some ent)
    (fun a h => by cases h; exact he) e hc' hu chk'
  exact ⟨hl, hx, hd⟩

theorem handshake_any (h0c : H0c) (chk : Bool) (ka kb : List UInt8) (hka : ka.length = 32) (hkb : kb.length = 32)
    (hva : 1 ≤ beNat ka ∧ beNat ka < n) (hvb : 1 ≤ beNat kb ∧ beNat kb < n) (ca cb : Bool) (ea eb : List UInt8)
    (hla : ea.length = 64) (hlb : eb.length = 64)
    (hea : xOf (beNat ka • G) = some (xswiftec (beNat (ea.take 32) : F) (beNat (ea.drop 32) : F)))
    (heb : xOf (beNat kb • G) = some (xswiftec (beNat (eb.take 32) : F) (beNat (eb.drop 32) : F))) :
    ∃ s, ComputeBIP324ECDHSecret chk ⟨some ka, ca⟩ eb ea true = some s ∧
      ComputeBIP324ECDHSecret chk ⟨some kb, cb⟩ ea eb false = some s ∧
      s = taggedHash bip324Tag (ea ++ eb ++ be32 (match (beNat ka * beNat kb) • G with
        | .zero => 0
        | .some x _ _ => x).val) := by
  rw [compute_spec h0c chk ka hka hva ca eb ea hlb hla true, compute_spec h0c chk kb hkb hvb cb ea eb hla hlb false]
  obtain ⟨s, h1, h2⟩ := v2_sym (beNat ka) (beNat kb) hva hvb ea eb hea heb
  refine ⟨s, h1, h2, ?_⟩
  have hbG : (beNat kb • G : Pt 7) ≠ 0 := Ecmult.nsmul_ne_zero G SecpOrder.G_ne_zero _ (by omega) hvb.2
  have hab : ((beNat ka * beNat kb) • G : Pt 7) = beNat ka • (beNat kb • G) := by
    rw [mul_comm, mul_nsmul]
  have habG : ((beNat ka * beNat kb) • G : Pt 7) ≠ 0 := by
    rw [hab]; exact Ecmult.nsmul_ne_zero _ hbG _ (by omega) hva.2
  rw [xswiftec_eq] at heb
  rcases hR : ((beNat ka * beNat kb) • G : Pt 7) with _ | ⟨X, Y, hXY⟩
  · exact absurd hR habG
  have hx := ecdhX_eq _ _ (beNat kb • G) heb (beNat ka) X (by rw [← hab, hR]; rfl) eb rfl rfl
  unfold v2Ecdh at h1
  rw [hx] at h1
  simp only [Option.pure_def, Option.bind_eq_bind, Option.bind_some, ite_true, Option.some.injEq] at h1
  rw [← h1]

theorem handshake (h0 : H0) (h0c : H0c) (chk : Bool) (ctx : GenCtx) (hc : GenInv ctx) (hb : ctx.built ≠ 0)
    (fuel : ℕ) (hf : fuel ≤ 2 ^ 31) (ka kb : List UInt8) (hka : ka.length = 32) (hkb : kb.length = 32)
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
        | .some x _ _ => x).val) := by
  obtain ⟨hla, hxa, -⟩ := ckcreate_sound h0 h0c chk ctx hc hb fuel hf ka hka hva ca entA hA ea hcA huA chk'
  obtain ⟨hlb, hxb, -⟩ := ckcreate_sound h0 h0c chk ctx hc hb fuel hf kb hkb hvb cb entB hB eb hcB huB chk'
  exact handshake_any h0c chk' ka kb hka hkb hva hvb ca cb ea eb hla hlb hxa hxb

end Ell
