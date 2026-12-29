import Ell.Create2
import Ell.Sound

namespace Ell

open Field Spec Modinv Group MagConst Libsecp MagGen Top WeierstrassCurve.Affine

theorem neg_parity (t : F) (ht : t ≠ 0) : (-t).val % 2 ≠ t.val % 2 := by
  rw [ZMod.neg_val, ite_eq_right ht]
  have hl := ZMod.val_lt t
  have hp : p % 2 = 1 := by decide
  omega

theorem pt_eq_of_parity (x y y' : F) (h : (Eb 7).toAffine.Nonsingular x y) (h' : (Eb 7).toAffine.Nonsingular x y')
    (hpar : y'.val % 2 = y.val % 2) : (Point.some x y' h' : Pt 7) = Point.some x y h := by
  have e1 := (nonsingular_iff 7 x y seven_ne).mp h
  have e2 := (nonsingular_iff 7 x y' seven_ne).mp h'
  have hy0 : y ≠ 0 := by
    rintro rfl
    exact g_ne x (by rw [← e1]; ring)
  have hsq : (y' - y) * (y' + y) = 0 := by linear_combination e2 - e1
  rcases mul_eq_zero.mp hsq with hz | hz
  · have : y' = y := by linear_combination hz
    subst this; rfl
  · have : y' = -y := by linear_combination hz
    rw [this] at hpar
    exact absurd hpar (neg_parity y hy0)

theorem t'_facts (x y u t : F) (hx : IsSquare (x ^ 3 + 7)) (hu : u ≠ 0) (c : ℕ) (hc : c < 8)
    (hi : xswiftecInv x u c = some t) :
    xswiftec u (if t.val % 2 = y.val % 2 then t else -t) = x ∧
      (if t.val % 2 = y.val % 2 then t else -t).val % 2 = y.val % 2 := by
  have hs := xswiftecInv_sound x u c hc hu hx t hi
  have hne := xswiftecInv_ne x u c hc hx t hi
  by_cases hp : t.val % 2 = y.val % 2
  · rw [ite_eq_left hp]; exact ⟨hs, hp⟩
  · rw [ite_eq_right hp, xswiftec_neg]
    refine ⟨hs, ?_⟩
    have := neg_parity t hne
    omega

theorem create_sound (h0 : H0) (h0c : H0c) (chk : Bool) (ctx : GenCtx) (hc : GenInv ctx) (hb : ctx.built ≠ 0)
    (fuel : ℕ) (hf : fuel ≤ 2 ^ 31) (seckey : List UInt8) (hk : seckey.length = 32) (aux : Option (List UInt8))
    (ha : ∀ a, aux = some a → a.length = 32) (ell : List UInt8)
    (he : ellswift_create chk ctx fuel seckey aux = some (1, ell))
    (hu : chk = true ∨ (beNat (ell.take 32) : F) ≠ 0) (chk' : Bool) :
    (1 ≤ beNat seckey ∧ beNat seckey < n) ∧ ell.length = 64 ∧
      xOf (beNat seckey • G) = some (xswiftec (beNat (ell.take 32) : F) (beNat (ell.drop 32) : F)) ∧
      ellswift_decode chk' ell = some (1, ptBytes (beNat seckey • G)) := by
  rw [create_spec h0 h0c chk ctx hc hb fuel hf seckey hk aux ha] at he
  obtain ⟨⟨v, e⟩, hV, hve⟩ := Option.map_eq_some_iff.mp he
  simp only [Prod.mk.injEq] at hve
  obtain ⟨hv1, rfl⟩ := hve
  have hv : v = true := by cases v <;> simp_all
  subst hv
  unfold ellswiftCreateV at hV
  by_cases hval : 1 ≤ beNat seckey ∧ beNat seckey < n
  swap
  · exfalso
    simp only [decide_eq_false hval] at hV
    revert hV
    cases ((if false = true then beNat seckey else 1) • G : Pt 7) with
    | zero => intro hV; cases hV
    | some x y _ =>
      intro hV
      obtain ⟨⟨u32, t⟩, -, hV⟩ := Option.bind_eq_some_iff.mp hV
      simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hV
      exact absurd hV.1 (by simp)
  refine ⟨hval, ?_⟩
  simp only [decide_eq_true hval, ite_true] at hV
  obtain ⟨x, y, hxy, hK⟩ := Sign.gen_nonzero (beNat seckey) hval.1 hval.2
  rw [hK] at hV
  obtain ⟨⟨u32, t⟩, hF, hV⟩ := Option.bind_eq_some_iff.mp hV
  simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hV
  obtain ⟨-, rfl⟩ := hV
  obtain ⟨⟨c, hmem, hinv⟩, hz⟩ := ellFindV_mem chk x _ u32 t hF
  obtain ⟨hl32, hc8⟩ := cand_mem seckey aux fuel u32 c hmem
  have hxs : IsSquare (x ^ 3 + 7) := ⟨y, by rw [← (nonsingular_iff 7 x y seven_ne).mp hxy, pow_two]⟩
  set t' := if t.val % 2 = y.val % 2 then t else -t with ht'
  have htake : (u32 ++ be32 t'.val).take 32 = u32 := List.take_left' hl32
  have hdrop : (u32 ++ be32 t'.val).drop 32 = be32 t'.val := List.drop_left' hl32
  have hbe : (beNat (be32 t'.val) : F) = t' := by
    rw [Sign.beNat_be32 _ (lt_trans (ZMod.val_lt t') (by decide)), ZMod.natCast_zmod_val]
  have hu0 : (beNat u32 : F) ≠ 0 := by
    rcases hu with h | h
    · exact hz h
    · rw [htake] at h; exact h
  obtain ⟨hxt, hpt⟩ := t'_facts x y (beNat u32 : F) t hxs hu0 c hc8 hinv
  have hlen : (u32 ++ be32 t'.val).length = 64 := by simp [hl32, be32]
  refine ⟨hlen, ?_, ?_⟩
  · rw [htake, hdrop, hbe, hxt, hK]; rfl
  · obtain ⟨P, hPx, hPy, hdec⟩ := ellswift_decode_final h0 chk' _ hlen
    rw [htake, hdrop, hbe, ← xswiftec_eq, hxt] at hPx
    rw [hdrop, hbe] at hPy
    have hPeq : P = Point.some x y hxy := by
      rcases P with _ | ⟨xP, yP, hP⟩
      · cases hPx
      · simp only [xOf, Option.some.injEq] at hPx
        subst hPx
        simp only [yOf, Option.map_some, Option.some.injEq] at hPy
        exact pt_eq_of_parity xP y yP hxy hP (by rw [hPy, ht']; exact hpt)
    rw [hdec, hK, hPeq]

end Ell
