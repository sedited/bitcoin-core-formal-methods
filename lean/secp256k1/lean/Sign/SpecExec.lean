import Sign.Spec
import Spec.Vec

namespace Spec

def ecdsaSignKE (d e k : ℕ) : Option (ℕ × ℕ × ℕ) :=
  match toAff (smulJ k GJ) with
  | none => none
  | some (x, y) =>
    let r := x % n
    let s0 := invMod n k * ((e + r * d) % n) % n
    let s := if n / 2 < s0 then n - s0 else s0
    let recid := (2 * (if n ≤ x then 1 else 0) + y % 2) ^^^ (if n / 2 < s0 then 1 else 0)
    if r = 0 ∨ s0 = 0 then none else some (r, s, recid)

def ecdsaAttemptE (d : ℕ) (msg32 extra : List UInt8) (i : ℕ) : Option (ℕ × ℕ × ℕ) :=
  let k := rfc6979Cand n d msg32 extra i
  if 1 ≤ k ∧ k < n then ecdsaSignKE d (beNat msg32 % n) k else none

def bip340SignE (sk m a : List UInt8) : Option (List UInt8) :=
  let d' := beNat sk
  if d' = 0 ∨ n ≤ d' then none
  else
    match toAff (smulJ d' GJ) with
    | none => none
    | some (px, py) =>
      let d := if py % 2 = 0 then d' else n - d'
      let t := xorB (be32 d) (taggedHash "BIP0340/aux" a)
      let rand := taggedHash "BIP0340/nonce" (t ++ be32 px ++ m)
      let k' := beNat rand % n
      if k' = 0 then none
      else
        match toAff (smulJ k' GJ) with
        | none => none
        | some (rx, ry) =>
          let k := if ry % 2 = 0 then k' else n - k'
          let e := beNat (taggedHash "BIP0340/challenge" (be32 rx ++ be32 px ++ m)) % n
          let sig := be32 rx ++ be32 ((k + e * d) % n)
          if bip340E (be32 px) m sig then some sig else none

theorem n_lt300 : n < 2 ^ 300 := by
  rw [show (300 : ℕ) = 256 + 44 from rfl, pow_add]
  exact Nat.lt_of_lt_of_le (show n < 2 ^ 256 by decide) (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos 44))

theorem inv_val_eq (k a : ℕ) : ((k : ZMod n)⁻¹ * (a : ZMod n)).val = invMod n k * (a % n) % n := by
  rw [← ZMod.val_natCast (n := n) (invMod n k * (a % n)), Nat.cast_mul, ZMod.natCast_mod,
    invMod_eq n k (by decide) n_lt300]

theorem smulG_rep (k : ℕ) (hk : k < n) : Rep (toAff (smulJ k GJ)) (k • G) :=
  toAff_rep _ _ (smulJ_rep k GJ G repJG (lt300 hk))

theorem ecdsaSignK_eq (d e k : ℕ) (hk : k < n) : ecdsaSignK d e k = ecdsaSignKE d e k := by
  have hR := smulG_rep k hk
  unfold ecdsaSignK ecdsaSignKE
  rcases hT : toAff (smulJ k GJ) with _ | ⟨x, y⟩
  · rw [hT] at hR
    simp only [Rep] at hR
    rw [hR]
  · rw [hT] at hR
    obtain ⟨hx, hy, hns, hR⟩ := hR
    rw [hR]
    simp only [val_cast hx, val_cast hy, inv_val_eq]

theorem ecdsaAttempt_eq (d : ℕ) (msg32 extra : List UInt8) (i : ℕ) :
    ecdsaAttempt d msg32 extra i = ecdsaAttemptE d msg32 extra i := by
  unfold ecdsaAttempt ecdsaAttemptE
  dsimp only
  split
  · rename_i h
    exact ecdsaSignK_eq _ _ _ h.2
  · rfl

theorem bip340Sign_eq (sk m a : List UInt8) : bip340Sign sk m a = bip340SignE sk m a := by
  unfold bip340Sign bip340SignE
  by_cases h0 : beNat sk = 0 ∨ n ≤ beNat sk
  · rw [ite_eq_left h0, ite_eq_left h0]
  rw [ite_eq_right h0, ite_eq_right h0]
  have hP := smulG_rep (beNat sk) (by omega)
  rcases hT : toAff (smulJ (beNat sk) GJ) with _ | ⟨px, py⟩
  · rw [hT] at hP
    simp only [Rep] at hP
    rw [hP]
  · rw [hT] at hP
    obtain ⟨hx, hy, hns, hP⟩ := hP
    rw [hP]
    simp only [val_cast hx, val_cast hy]
    generalize hk : beNat (taggedHash "BIP0340/nonce" (xorB (be32 (if py % 2 = 0 then beNat sk else n - beNat sk))
      (taggedHash "BIP0340/aux" a) ++ be32 px ++ m)) % n = k
    have hkn : k < n := hk ▸ Nat.mod_lt _ (by decide)
    by_cases hk0 : k = 0
    · rw [ite_eq_left hk0, ite_eq_left hk0]
    rw [ite_eq_right hk0, ite_eq_right hk0]
    have hR := smulG_rep k hkn
    rcases hT2 : toAff (smulJ k GJ) with _ | ⟨rx, ry⟩
    · rw [hT2] at hR
      simp only [Rep] at hR
      rw [hR]
    · rw [hT2] at hR
      obtain ⟨hrx, hry, hns2, hR⟩ := hR
      rw [hR]
      simp only [val_cast hrx, val_cast hry, bip340_eq]

end Spec
