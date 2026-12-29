import Sign.Bip340Sound
import Sign.SigSign

namespace Sign

open Spec Top Field WeierstrassCurve.Affine

def bip340SignCore (sk m a : List UInt8) : Option (List UInt8) :=
  let d' := beNat sk
  if d' = 0 ∨ n ≤ d' then none
  else
    match d' • G with
    | .zero => none
    | .some px py _ =>
      let d := if py.val % 2 = 0 then d' else n - d'
      let t := xorB (be32 d) (taggedHash "BIP0340/aux" a)
      let rand := taggedHash "BIP0340/nonce" (t ++ be32 px.val ++ m)
      let k' := beNat rand % n
      if k' = 0 then none
      else
        match k' • G with
        | .zero => none
        | .some rx ry _ =>
          let k := if ry.val % 2 = 0 then k' else n - k'
          let e := beNat (taggedHash "BIP0340/challenge" (be32 rx.val ++ be32 px.val ++ m)) % n
          some (be32 rx.val ++ be32 ((k + e * d) % n))

theorem bip_valid (px pyE : F) (hP : (Eb 7).toAffine.Nonsingular px pyE) (dE : ℕ)
    (hPe : dE • G = Point.some px pyE hP) (hpy : pyE.val % 2 = 0) (rx ryE : F)
    (hR : (Eb 7).toAffine.Nonsingular rx ryE) (kE : ℕ) (hkE : kE • G = Point.some rx ryE hR) (hry : ryE.val % 2 = 0)
    (m : List UInt8) :
    bip340Valid (be32 px.val) m (be32 rx.val ++
      be32 ((kE + beNat (taggedHash "BIP0340/challenge" (be32 rx.val ++ be32 px.val ++ m)) % n * dE) % n)) = true := by
  generalize he : beNat (taggedHash "BIP0340/challenge" (be32 rx.val ++ be32 px.val ++ m)) % n = e
  have hsn : (kE + e * dE) % n < n := Nat.mod_lt _ (by decide)
  have hs256 : (kE + e * dE) % n < 2 ^ 256 := lt_trans hsn (by decide)
  unfold bip340Valid
  rw [ite_eq_left ⟨be32_len _, by simp [be32_len]⟩, beNat_be32 _ (F_lt px), liftX_even px pyE hP hpy]
  simp only
  rw [List.take_left' (be32_len _), List.drop_left' (be32_len _), beNat_be32 _ (F_lt rx), beNat_be32 _ hs256,
    ite_eq_left ⟨ZMod.val_lt rx, hsn⟩, he, ← hPe, ← smul_mod, add_nsmul, mul_nsmul', add_sub_cancel_right, hkE]
  simp [hry]

theorem bip340Sign_core (sk m a : List UInt8) : bip340Sign sk m a = bip340SignCore sk m a := by
  unfold bip340Sign bip340SignCore
  by_cases h0 : beNat sk = 0 ∨ n ≤ beNat sk
  · rw [ite_eq_left h0, ite_eq_left h0]
  rw [ite_eq_right h0, ite_eq_right h0]
  obtain ⟨px, py, hP, eP⟩ := gen_nonzero (beNat sk) (by omega) (by omega)
  rw [eP]
  simp only
  obtain ⟨pyE, hPE, ePE, hpyE⟩ := even_point (beNat sk) (by omega) (by omega) px py hP eP
  generalize hk : beNat (taggedHash "BIP0340/nonce" (xorB (be32 (if py.val % 2 = 0 then beNat sk else n - beNat sk))
    (taggedHash "BIP0340/aux" a) ++ be32 px.val ++ m)) % n = k
  have hkn : k < n := hk ▸ Nat.mod_lt _ (by decide)
  by_cases hk0 : k = 0
  · rw [ite_eq_left hk0, ite_eq_left hk0]
  rw [ite_eq_right hk0, ite_eq_right hk0]
  obtain ⟨rx, ry, hR, eR⟩ := gen_nonzero k (by omega) hkn
  rw [eR]
  simp only
  obtain ⟨ryE, hRE, eRE, hryE⟩ := even_point k (by omega) hkn rx ry hR eR
  rw [ite_eq_left (bip_valid px pyE hPE _ ePE hpyE rx ryE hRE _ eRE hryE m)]

end Sign
