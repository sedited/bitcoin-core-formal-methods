import Ell.CreateSound
import Ecmult.Order
import Top.Xonly

namespace Ell

open Field Spec Modinv Group MagConst Libsecp MagGen Top WeierstrassCurve.Affine

theorem liftX_of (X : F) (hX : IsSquare (X ^ 3 + 7)) : ∃ Q : Pt 7, liftX X.val = some Q ∧ xOf Q = some X := by
  unfold liftX liftXo
  rw [ite_eq_left (ZMod.val_lt X)]
  simp only [ZMod.natCast_zmod_val]
  split
  · by_cases hy : ZMod.val ((X ^ 3 + 7) ^ ((p + 1) / 4)) % 2 = false.toNat
    · simp only [hy, ↓reduceIte]
      exact ⟨_, rfl, rfl⟩
    · have hy0 : (X ^ 3 + 7) ^ ((p + 1) / 4) ≠ 0 := fun e => hy (by rw [e]; rfl)
      have hq : ZMod.val (-(X ^ 3 + 7) ^ ((p + 1) / 4)) % 2 = false.toNat := by
        have := neg_parity _ hy0
        simp only [Bool.toNat_false] at hy ⊢
        omega
      simp only [hy, hq, ↓reduceIte]
      exact ⟨_, rfl, rfl⟩
  · rename_i h
    exact absurd (pow_e_sq_of _ hX) h

theorem xOf_neg (R : Pt 7) : xOf (-R) = xOf R := by
  cases R with
  | zero => rfl
  | some x y h => rfl

theorem same_x (P Q : Pt 7) (X : F) (hP : xOf P = some X) (hQ : xOf Q = some X) : Q = P ∨ Q = -P := by
  rcases P with _ | ⟨xP, yP, hP'⟩
  · cases hP
  rcases Q with _ | ⟨xQ, yQ, hQ'⟩
  · cases hQ
  simp only [xOf, Option.some.injEq] at hP hQ
  subst hP hQ
  have e1 := (nonsingular_iff 7 _ _ seven_ne).mp hP'
  have e2 := (nonsingular_iff 7 _ _ seven_ne).mp hQ'
  have hsq : (yQ - yP) * (yQ + yP) = 0 := by linear_combination e2 - e1
  rcases mul_eq_zero.mp hsq with hz | hz
  · left
    have : yQ = yP := by linear_combination hz
    subst this; rfl
  · right
    have : yQ = -yP := by linear_combination hz
    subst this
    rw [Point.neg_some]
    congr 1
    simp [WeierstrassCurve.Affine.negY, Eb]

theorem xOf_smul_same (P Q : Pt 7) (X : F) (hP : xOf P = some X) (hQ : xOf Q = some X) (d : ℕ) :
    xOf (d • Q) = xOf (d • P) := by
  rcases same_x P Q X hP hQ with h | h
  · rw [h]
  · rw [h, neg_nsmul, xOf_neg]

theorem ecdhX_eq (u t : F) (P : Pt 7) (hP : xOf P = some (swiftX u t)) (d : ℕ) (X : F)
    (hX : xOf (d • P) = some X) (theirs : List UInt8) (hu : (beNat (theirs.take 32) : F) = u)
    (ht : (beNat (theirs.drop 32) : F) = t) :
    ellswiftEcdhXonly theirs d = some (be32 X.val) := by
  obtain ⟨Q, eQ, hQ⟩ := liftX_of (swiftX u t) (Spec.swiftX_sq u t)
  unfold ellswiftEcdhXonly
  rw [hu, ht, xswiftec_eq, eQ]
  simp only []
  have e := xOf_smul_same P Q _ hP hQ d
  rw [hX] at e
  rcases hR : (d • Q : Pt 7) with _ | ⟨x, y, h⟩
  · rw [hR] at e; cases e
  · rw [hR] at e
    simp only [xOf, Option.some.injEq] at e
    subst e
    rfl

theorem xdh_spec (h0c : H0c) (chk : Bool) (a b sk : List UInt8) (ha : a.length = 64) (hb : b.length = 64)
    (hk : sk.length = 32) (party : Int) (hv : 1 ≤ beNat sk ∧ beNat sk < n) :
    ∃ x32, ellswiftEcdhXonly (if party != 0 then a else b) (beNat sk) = some x32 ∧
      Ell.ellswift_xdh chk a b sk party .bip324 = some (1, taggedHash bip324Tag (a ++ b ++ x32)) := by
  obtain ⟨sx, P, X, ex, hP, hX, hsl, hsv⟩ := ellswift_xdh_final h0c chk a b sk ha hb hk party
  have hvn : beNat sk < n ∧ beNat sk ≠ 0 := ⟨hv.2, by omega⟩
  rw [ite_eq_left hvn] at hX
  have hsx : sx = be32 X.val := by rw [← hsv, be32_bval sx hsl]
  refine ⟨be32 X.val, ecdhX_eq _ _ P hP (beNat sk) X hX _ rfl rfl, ?_⟩
  unfold Ell.ellswift_xdh
  rw [ex, rbind]
  dsimp only
  rw [decide_eq_true hvn, hsx]
  show (xdh_hash_function_bip324 chk (be32 X.val) a b >>= _) = _
  rw [xdh_hash_spec chk _ a b (by simp [be32]) ha hb, rbind]
  rfl

theorem compute_spec (h0c : H0c) (chk : Bool) (kd : List UInt8) (hk : kd.length = 32)
    (hv : 1 ≤ beNat kd ∧ beNat kd < n) (c : Bool) (their our : List UInt8) (ht : their.length = 64)
    (ho : our.length = 64) (initiating : Bool) :
    ComputeBIP324ECDHSecret chk ⟨some kd, c⟩ their our initiating = v2Ecdh (beNat kd) their our initiating := by
  obtain ⟨x32, hx, he⟩ := xdh_spec h0c chk (if initiating then our else their) (if initiating then their else our) kd
    (by split <;> assumption) (by split <;> assumption) hk (if initiating then 0 else 1) hv
  have hsel : (if ((if initiating then (0 : Int) else 1) != 0) = true then (if initiating then our else their)
      else (if initiating then their else our)) = their := by
    cases initiating <;> rfl
  rw [hsel] at hx
  unfold ComputeBIP324ECDHSecret v2Ecdh
  simp only []
  rw [he, rbind, hx, rbind]
  simp only [show ((1 : Int) == 0) = false from rfl, Bool.false_eq_true, ite_false]
  cases initiating <;> rfl

theorem ecdhX_sym (a b : ℕ) (ha : 1 ≤ a ∧ a < n) (hb : 1 ≤ b ∧ b < n) (ea eb : List UInt8)
    (hea : xOf (a • G) = some (xswiftec (beNat (ea.take 32) : F) (beNat (ea.drop 32) : F)))
    (heb : xOf (b • G) = some (xswiftec (beNat (eb.take 32) : F) (beNat (eb.drop 32) : F))) :
    ∃ x32, ellswiftEcdhXonly eb a = some x32 ∧ ellswiftEcdhXonly ea b = some x32 := by
  have hbG : (b • G : Pt 7) ≠ 0 := Ecmult.nsmul_ne_zero G SecpOrder.G_ne_zero b (by omega) hb.2
  have habG : (a • (b • G) : Pt 7) ≠ 0 := Ecmult.nsmul_ne_zero _ hbG a (by omega) ha.2
  have hcomm : (a • (b • G) : Pt 7) = b • (a • G) := by rw [← mul_nsmul, ← mul_nsmul, mul_comm]
  rcases hR : (a • (b • G) : Pt 7) with _ | ⟨X, Y, hXY⟩
  · exact absurd hR habG
  refine ⟨be32 X.val, ?_, ?_⟩
  · rw [xswiftec_eq] at heb
    exact ecdhX_eq _ _ (b • G) heb a X (by rw [hR]; rfl) eb rfl rfl
  · rw [xswiftec_eq] at hea
    exact ecdhX_eq _ _ (a • G) hea b X (by rw [← hcomm, hR]; rfl) ea rfl rfl

theorem v2_sym (a b : ℕ) (ha : 1 ≤ a ∧ a < n) (hb : 1 ≤ b ∧ b < n) (ea eb : List UInt8)
    (hea : xOf (a • G) = some (xswiftec (beNat (ea.take 32) : F) (beNat (ea.drop 32) : F)))
    (heb : xOf (b • G) = some (xswiftec (beNat (eb.take 32) : F) (beNat (eb.drop 32) : F))) :
    ∃ s, v2Ecdh a eb ea true = some s ∧ v2Ecdh b ea eb false = some s := by
  obtain ⟨x32, h1, h2⟩ := ecdhX_sym a b ha hb ea eb hea heb
  refine ⟨taggedHash bip324Tag (ea ++ eb ++ x32), ?_, ?_⟩
  · unfold v2Ecdh; rw [h1]; rfl
  · unfold v2Ecdh; rw [h2]; rfl

end Ell
