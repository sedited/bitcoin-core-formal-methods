import Ser.Pub
import Top.Xonly

namespace Ser

open Field Scalar Top Spec Group Sign WeierstrassCurve.Affine

theorem evenPt_some (x y : F) (h : (Eb 7).toAffine.Nonsingular x y) :
    ∃ y' h', evenPt (.some x y h) = .some x y' h' ∧ y'.val % 2 = 0 ∧ (y' = y ∨ y' = -y) := by
  have hc : y ^ 2 = x ^ 3 + 7 := (equation_iff 7 x y).mp h.1
  by_cases hy : y.val % 2 = 0
  · exact ⟨y, h, by simp [evenPt, hy], hy, Or.inl rfl⟩
  · obtain ⟨h', e'⟩ := neg_some_pt x y h
    refine ⟨-y, h', by simp only [evenPt, hy, ite_false]; exact e', ?_, Or.inr rfl⟩
    rw [Sign.neg_val_parity y (y_ne_zero x y hc)]; omega

theorem evenPt_ne (P : Pt 7) (hP : P ≠ 0) : evenPt P ≠ 0 := by
  match P, hP with
  | .zero, h => exact absurd rfl h
  | .some x y h, _ =>
    obtain ⟨y', h', e, -⟩ := evenPt_some x y h
    rw [e]; exact Point.some_ne_zero h'

theorem even_y_spec (chk : Bool) (g : Ge) (hg : GeOK g) (gi : g.infinity = 0) (hon : GeOn 7 g)
    (gyn : g.y.normalized = 1) (P : Pt 7) (hP : P ≠ 0) (e : toPt 7 g = P) :
    ∃ g', extrakeys_ge_even_y chk g = some (g', (yPar P : Int)) ∧ GeOK g' ∧ g'.infinity = 0 ∧ GeOn 7 g' ∧
      toPt 7 g' = evenPt P ∧ (toF g'.y).val % 2 = 0 := by
  match P, hP, e with
  | .zero, h, _ => exact absurd rfl h
  | .some x y h, _, e =>
    obtain ⟨-, hx, hy⟩ := pt_coords g hon x y h e
    have hc : y ^ 2 = x ^ 3 + 7 := (equation_iff 7 x y).mp h.1
    obtain ⟨o, eo, vo⟩ := fe_is_odd_F chk g.y hg.y gyn
    rw [hy] at vo
    unfold extrakeys_ge_even_y
    rw [ge_is_infinity, ge_verify_ok chk g hg, obind]
    simp only [pure_bind]
    rw [vbind _ (by simp [gi]), eo, obind]
    by_cases hev : y.val % 2 = 0
    · have : (o != 0) = false := by
        have : o = 0 := UInt64.toNat_inj.mp (by rw [vo, hev]; rfl)
        simp [this]
      rw [this]
      refine ⟨g, ?_, hg, gi, hon, ?_, by rw [hy]; exact hev⟩
      · simp [yPar, hev]
      · rw [e]; simp [evenPt, hev]
    · have : (o != 0) = true := by
        have : o ≠ 0 := fun h0 => hev (by rw [← vo, h0]; rfl)
        simpa using this
      rw [this]
      obtain ⟨ny, en, vn, mn, -, fn⟩ := fe_negate_F chk g.y 1 hg.y (by decide) (by decide) (hg.y.normmag gyn)
      rw [en, obind]
      have hok : GeOK { g with y := ny } := ⟨hg.x, vn, hg.mx, by rw [mn]; decide, hg.inf⟩
      have hon' : GeOn 7 { g with y := ny } := by
        intro _
        show OnJ 7 (toF g.x) (toF ny) 1
        rw [fn, hx, hy]
        unfold OnJ
        simp only [one_pow, mul_one, neg_sq]
        exact hc
      refine ⟨{ g with y := ny }, ?_, hok, gi, hon', ?_, ?_⟩
      · simp only [yPar]
        have : y.val % 2 = 1 := by omega
        rw [this]
        rfl
      · rw [toPt_fin (a := { g with y := ny }) gi]
        show ptJ 7 (toF g.x) (toF ny) 1 = evenPt (Point.some x y h)
        rw [fn, ptJ_neg, ← toPt_fin gi, e]
        simp [evenPt, hev]
      · show (toF ny).val % 2 = 0
        rw [fn, hy, Sign.neg_val_parity y (y_ne_zero x y hc)]
        omega

theorem xonly_from_pubkey_spec (chk : Bool) (P : Pt 7) (hP : P ≠ 0) :
    xonly_pubkey_from_pubkey chk (ptBytes P) = some (1, ptBytes (evenPt P), (yPar P : Int)) := by
  obtain ⟨g, eg, hg, gi, gon, gp, -, gyn⟩ := pubkey_load_spec chk P hP
  obtain ⟨g', e', hg', gi', gon', gp', gy'⟩ := even_y_spec chk g hg gi gon gyn P hP gp
  unfold xonly_pubkey_from_pubkey
  rw [eg, obind, e', obind]
  dsimp only
  rw [xonly_save_spec chk g' hg' gi' gon' gy', gp']
  rfl

theorem keypair_xonly_pub_spec (chk : Bool) (sk : List UInt8) (hk : sk.length = 32) (P : Pt 7) (hP : P ≠ 0) :
    keypair_xonly_pub chk (sk ++ ptBytes P) = some (1, ptBytes (evenPt P), (yPar P : Int)) := by
  unfold keypair_xonly_pub
  rw [List.drop_left' hk]
  exact xonly_from_pubkey_spec chk P hP

def xOnly : Pt 7 → List UInt8
  | .some x _ _ => be32 x.val
  | .zero => []

theorem xonly_serialize_spec (chk : Bool) (P : Pt 7) (hP : P ≠ 0) :
    xonly_pubkey_serialize chk (ptBytes P) = some (1, xOnly P) := by
  match P, hP with
  | .zero, h => exact absurd rfl h
  | .some x y h, hP =>
    obtain ⟨g, eg, hg, gi, gon, gp, gxn, -⟩ := pubkey_load_spec chk (.some x y h) hP
    obtain ⟨-, hx, -⟩ := pt_coords g gon x y h gp
    obtain ⟨b, eb, bl, bv⟩ := fe_get_b32_F chk g.x hg.x gxn
    unfold xonly_pubkey_serialize xonly_pubkey_load
    rw [eg, obind, eb, obind, ← be32_bval b bl, bv, hx]
    rfl

theorem xOnly_evenPt (P : Pt 7) : xOnly (evenPt P) = xOnly P := by
  match P with
  | .zero => rfl
  | .some x y h =>
    obtain ⟨y', h', e, -⟩ := evenPt_some x y h
    rw [e]
    rfl

end Ser
