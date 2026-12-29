import Spec.Std
import Spec.ExecJ

namespace Spec

open WeierstrassCurve.Affine

instance : Fact n.Prime := ⟨n_prime⟩

def ORep : Option (ℕ × ℕ) → Option (Pt 7) → Prop
  | none, none => True
  | some e, some P => Rep (some e) P
  | _, _ => False

def liftXoE (x : ℕ) (odd : Bool) : Option (ℕ × ℕ) :=
  if x < p then
    let c := ad (mm (mm x x) x) 7
    let y := Prime.powMod c ((p + 1) / 4) p
    if mm y y = c then
      let y' := if y % 2 = odd.toNat then y else sb 0 y
      if y' % 2 = odd.toNat then some (x, y') else none
    else none
  else none

def pubkeyParseE : List UInt8 → Option (ℕ × ℕ)
  | [] => none
  | t :: rest =>
    if (t = 2 ∨ t = 3) ∧ rest.length = 32 then liftXoE (beNat rest) (t = 3)
    else if (t = 4 ∨ t = 6 ∨ t = 7) ∧ rest.length = 64 then
      let x := beNat (rest.take 32)
      let y := beNat (rest.drop 32)
      if x < p ∧ y < p ∧ (t = 4 ∨ y % 2 = (t.toNat - 6)) then
        if mm y y = ad (mm (mm x x) x) 7 then some (x, y) else none
      else none
    else none

def GJ : JP := (Gx, Gy, 1)

def negJ : JP → JP
  | (X, Y, Z) => (X, sb 0 Y, Z)

def ecdsaE (e : ℕ × ℕ) (m r s : ℕ) : Bool :=
  if 1 ≤ r ∧ r < n ∧ 1 ≤ s ∧ s < n then
    let w := invMod n s
    let u1 := m % n * w % n
    let u2 := r * w % n
    match toAff (addJ (smulJ u1 GJ) (smulJ u2 (ofAff (some e)))) with
    | none => false
    | some (x, _) => x % n = r
  else false

def bip340E (pk msg sig : List UInt8) : Bool :=
  if pk.length = 32 ∧ sig.length = 64 then
    match liftXoE (beNat pk) false with
    | some (px, py) =>
      let r := beNat (sig.take 32)
      let s := beNat (sig.drop 32)
      if r < p ∧ s < n then
        let e := beNat (taggedHash "BIP0340/challenge" (be32 r ++ be32 px ++ msg)) % n
        match toAff (addJ (smulJ s GJ) (negJ (smulJ e (ofAff (some (px, py)))))) with
        | none => false
        | some (x, y) => y % 2 = 0 ∧ x = r
      else false
    | none => false
  else false

def tapTweakE (Q32 : List UInt8) (parity : Bool) (e : ℕ × ℕ) (t : ℕ) : Bool :=
  if t < n then
    match toAff (addJ (ofAff (some e)) (smulJ t GJ)) with
    | none => false
    | some (x, y) => be32 x = Q32 ∧ y % 2 = parity.toNat
  else false

theorem val_cast {a : ℕ} (h : a < p) : (a : F).val = a := by
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt h]

theorem cast_inj {a b : ℕ} (ha : a < p) (hb : b < p) : (a : F) = b ↔ a = b := by
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

theorem powModAux_lt (m : ℕ) (hm : 0 < m) : ∀ f a e acc, Prime.powModAux f a e m acc < m := by
  intro f
  induction f with
  | zero => intro a e acc; exact Nat.mod_lt _ hm
  | succ f ih =>
    intro a e acc
    unfold Prime.powModAux
    split
    · exact Nat.mod_lt _ hm
    · exact ih _ _ _

theorem powMod_lt (a e : ℕ) : Prime.powMod a e p < p := powModAux_lt p (by decide) _ _ _ _

theorem rep_some {x y : ℕ} (hx : x < p) (hy : y < p) {X Y : F} (hX : X = x) (hY : Y = y)
    (h : (Eb 7).toAffine.Nonsingular X Y) : Rep (some (x, y)) (Point.some X Y h : Pt 7) := by
  subst hX hY
  exact ⟨hx, hy, h, rfl⟩

theorem repG : Rep (some (Gx, Gy)) G := ⟨by decide, by decide, _, rfl⟩

theorem repJG : RepJ GJ G := ofAff_rep _ _ repG

theorem negJ_rep (P : JP) (Q : Pt 7) (h : RepJ P Q) : RepJ (negJ P) (-Q) := by
  obtain ⟨X, Y, Z⟩ := P
  obtain ⟨hX, hY, hZ, hon, rfl⟩ := h
  refine ⟨hX, sb_lt _ _, hZ, fun hz => ?_, ?_⟩
  · have := hon hz
    unfold OnJ at this ⊢
    simp only [negJ, sb_cast, Nat.cast_zero, zero_sub, neg_sq]
    exact this
  · simp only [negJ, sb_cast, Nat.cast_zero, zero_sub, ptJ_neg]

theorem liftXoE_rep (x : ℕ) (odd : Bool) : ORep (liftXoE x odd) (liftXo x odd) := by
  unfold liftXoE liftXo
  by_cases hx : x < p
  swap
  · simp [hx, ORep]
  simp only [hx, ite_true]
  generalize hc : ad (mm (mm x x) x) 7 = c
  have cF : (c : F) = (x : F) ^ 3 + 7 := by
    rw [← hc, ad_cast, mm_cast, mm_cast]; push_cast; ring
  have clt : c < p := hc ▸ ad_lt _ _
  generalize hy : Prime.powMod c ((p + 1) / 4) p = y
  have ylt : y < p := hy ▸ powMod_lt _ _
  have yF : ((x : F) ^ 3 + 7) ^ ((p + 1) / 4) = (y : F) := by
    rw [← cF, natCast_pow_eq _ _ (by decide), hy]
  simp only [yF]
  by_cases hyy : mm y y = c
  · have h' : (y : F) ^ 2 = (x : F) ^ 3 + 7 := by
      rw [← cF, ← (cast_inj (mm_lt _ _) clt).mpr hyy, mm_cast]; ring
    rw [dite_eq_left h', ite_eq_left hyy]
    by_cases hp : y % 2 = odd.toNat
    · have hp' : (y : F).val % 2 = odd.toNat := by rw [val_cast ylt]; exact hp
      simp only [hp, hp', ite_true, mk]
      exact rep_some hx ylt rfl rfl _
    · have hp' : ¬ (y : F).val % 2 = odd.toNat := by rw [val_cast ylt]; exact hp
      have e : (-(y : F)) = ((sb 0 y : ℕ) : F) := by rw [sb_cast]; simp
      simp only [hp, hp', ite_false]
      by_cases hq : sb 0 y % 2 = odd.toNat
      · have hq' : (-(y : F)).val % 2 = odd.toNat := by rw [e, val_cast (sb_lt _ _)]; exact hq
        simp only [hq, hq', ite_true, mk]
        exact rep_some hx (sb_lt _ _) rfl e _
      · have hq' : ¬ (-(y : F)).val % 2 = odd.toNat := by rw [e, val_cast (sb_lt _ _)]; exact hq
        simp only [hq, hq', ite_false]
        trivial
  · have h' : ¬ (y : F) ^ 2 = (x : F) ^ 3 + 7 := by
      intro e
      apply hyy
      rw [← cast_inj (mm_lt _ _) clt, mm_cast, cF, ← e]; ring
    rw [dite_eq_right h', ite_eq_right hyy]
    trivial

theorem pubkeyParseE_rep (b : List UInt8) : ORep (pubkeyParseE b) (pubkeyParse b) := by
  cases b with
  | nil => trivial
  | cons t rest =>
    simp only [pubkeyParseE, pubkeyParse]
    by_cases h1 : (t = 2 ∨ t = 3) ∧ rest.length = 32
    · rw [ite_eq_left h1, ite_eq_left h1]
      exact liftXoE_rep _ _
    · rw [ite_eq_right h1, ite_eq_right h1]
      by_cases h2 : (t = 4 ∨ t = 6 ∨ t = 7) ∧ rest.length = 64
      · rw [ite_eq_left h2, ite_eq_left h2]
        by_cases h3 : beNat (rest.take 32) < p ∧ beNat (rest.drop 32) < p ∧
            (t = 4 ∨ beNat (rest.drop 32) % 2 = t.toNat - 6)
        · rw [ite_eq_left h3, ite_eq_left h3]
          generalize beNat (rest.take 32) = x at h3 ⊢
          generalize beNat (rest.drop 32) = y at h3 ⊢
          have he : (y : F) ^ 2 = (x : F) ^ 3 + 7 ↔ mm y y = ad (mm (mm x x) x) 7 := by
            rw [← cast_inj (mm_lt _ _) (ad_lt _ _), mm_cast, ad_cast, mm_cast, mm_cast]
            constructor <;> intro e <;> (push_cast at e ⊢; linear_combination e)
          by_cases h4 : mm y y = ad (mm (mm x x) x) 7
          · rw [dite_eq_left (he.mpr h4), ite_eq_left h4]
            exact rep_some h3.1 h3.2.1 rfl rfl _
          · rw [dite_eq_right (fun q => h4 (he.mp q)), ite_eq_right h4]
            trivial
        · rw [ite_eq_right h3, ite_eq_right h3]
          trivial
      · rw [ite_eq_right h2, ite_eq_right h2]
        trivial

theorem lt300 {a : ℕ} (h : a < n) : a < 2 ^ 300 := by
  have : n < 2 ^ 300 := by decide
  omega

theorem ecdsa_eq (e : ℕ × ℕ) (P : Pt 7) (h : Rep (some e) P) (m r s : ℕ) : ecdsaValid P m r s = ecdsaE e m r s := by
  unfold ecdsaValid ecdsaE
  by_cases hc : 1 ≤ r ∧ r < n ∧ 1 ≤ s ∧ s < n
  swap
  · rw [ite_eq_right hc, ite_eq_right hc]
  rw [ite_eq_left hc, ite_eq_left hc]
  have hw : (s : ZMod n)⁻¹ = ((invMod n s : ℕ) : ZMod n) := (invMod_eq n s (by decide) (by decide)).symm
  have hu1 : (((m % n : ℕ) : ZMod n) * (s : ZMod n)⁻¹).val = m % n * invMod n s % n := by
    rw [hw, ← Nat.cast_mul, ZMod.val_natCast]
  have hu2 : ((r : ZMod n) * (s : ZMod n)⁻¹).val = r * invMod n s % n := by
    rw [hw, ← Nat.cast_mul, ZMod.val_natCast]
  simp only [hu1, hu2]
  have hR := toAff_rep _ _ (addJ_rep _ _ _ _ (smulJ_rep (m % n * invMod n s % n) GJ G repJG
    (lt300 (Nat.mod_lt _ (by decide)))) (smulJ_rep (r * invMod n s % n) _ P (ofAff_rep _ _ h)
    (lt300 (Nat.mod_lt _ (by decide)))))
  rcases hT : toAff (addJ (smulJ (m % n * invMod n s % n) GJ) (smulJ (r * invMod n s % n) (ofAff (some e)))) with
    _ | ⟨x, y⟩
  · rw [hT] at hR
    simp only [Rep] at hR
    rw [hR]
  · rw [hT] at hR
    obtain ⟨hx, hy, hns, hR⟩ := hR
    rw [hR]
    simp only [val_cast hx]

theorem bip340_eq (pk msg sig : List UInt8) : bip340Valid pk msg sig = bip340E pk msg sig := by
  unfold bip340Valid bip340E liftX
  by_cases hl : pk.length = 32 ∧ sig.length = 64
  swap
  · rw [ite_eq_right hl, ite_eq_right hl]
  rw [ite_eq_left hl, ite_eq_left hl]
  have hL := liftXoE_rep (beNat pk) false
  rcases hT : liftXoE (beNat pk) false with _ | ⟨px, py⟩
  · rw [hT] at hL
    rcases hS : liftXo (beNat pk) false with _ | P
    · rfl
    · rw [hS] at hL; exact absurd hL id
  · rw [hT] at hL
    rcases hS : liftXo (beNat pk) false with _ | P
    · rw [hS] at hL; exact absurd hL id
    rw [hS] at hL
    obtain ⟨hpx, hpy, hns, rfl⟩ := hL
    simp only
    by_cases hc : beNat (sig.take 32) < p ∧ beNat (sig.drop 32) < n
    swap
    · rw [ite_eq_right hc, ite_eq_right hc]
    rw [ite_eq_left hc, ite_eq_left hc]
    simp only [val_cast hpx]
    generalize hee : beNat (taggedHash "BIP0340/challenge" (be32 (beNat (sig.take 32)) ++ be32 px ++ msg)) % n = ee
    have heel : ee < n := hee ▸ Nat.mod_lt _ (by decide)
    have hR := toAff_rep _ _ (addJ_rep _ _ _ _ (smulJ_rep (beNat (sig.drop 32)) GJ G repJG (lt300 hc.2))
      (negJ_rep _ _ (smulJ_rep ee _ _ (ofAff_rep _ _ (rep_some hpx hpy rfl rfl hns)) (lt300 heel))))
    rw [sub_eq_add_neg]
    rcases hT : toAff (addJ (smulJ (beNat (sig.drop 32)) GJ) (negJ (smulJ ee (ofAff (some (px, py)))))) with
      _ | ⟨x, y⟩
    · rw [hT] at hR
      simp only [Rep] at hR
      rw [hR]
    · rw [hT] at hR
      obtain ⟨hx, hy, hns', hR⟩ := hR
      rw [hR]
      simp only [val_cast hx, val_cast hy]

theorem tapTweak_eq (Q32 : List UInt8) (parity : Bool) (e : ℕ × ℕ) (P : Pt 7) (h : Rep (some e) P) (t : ℕ) :
    tapTweakValid Q32 parity P t = tapTweakE Q32 parity e t := by
  unfold tapTweakValid tapTweakE
  by_cases ht : t < n
  swap
  · rw [ite_eq_right ht, ite_eq_right ht]
  rw [ite_eq_left ht, ite_eq_left ht]
  have hR := toAff_rep _ _ (addJ_rep _ _ _ _ (ofAff_rep _ _ h) (smulJ_rep t GJ G repJG (lt300 ht)))
  rcases hT : toAff (addJ (ofAff (some e)) (smulJ t GJ)) with _ | ⟨x, y⟩
  · rw [hT] at hR
    simp only [Rep] at hR
    rw [hR]
  · rw [hT] at hR
    obtain ⟨hx, hy, hns', hR⟩ := hR
    rw [hR]
    simp only [val_cast hx, val_cast hy]

set_option maxRecDepth 100000 in
theorem nG_eq : (n • G : Pt 7) = 0 := by
  have hR := toAff_rep _ _ (smulJ_rep n GJ G repJG (lt_of_lt_of_le (show n < 2 ^ 256 by decide) (Nat.pow_le_pow_right (by decide) (by decide))))
  have hc : toAff (smulJ n GJ) = none := by decide +kernel
  rw [hc] at hR
  exact hR

set_option maxRecDepth 100000 in
theorem lambdaG_eq : (lambda • G : Pt 7) = mk 7 seven_ne ((beta : F) * Gx) Gy (by
    rw [mul_pow, show (beta : F) ^ 3 = 1 by
      have : ((beta ^ 3 : ℕ) : F) = ((1 : ℕ) : F) := by
        rw [ZMod.natCast_eq_natCast_iff']; decide +kernel
      simpa using this, one_mul]; exact G_on) := by
  have hR := toAff_rep _ _ (smulJ_rep lambda GJ G repJG (lt_of_lt_of_le (show lambda < 2 ^ 256 by decide) (Nat.pow_le_pow_right (by decide) (by decide))))
  have hc : toAff (smulJ lambda GJ) = some (beta * Gx % p, Gy) := by decide +kernel
  rw [hc] at hR
  obtain ⟨_, _, _, hR⟩ := hR
  rw [hR]
  simp only [mk]
  congr 1

end Spec
