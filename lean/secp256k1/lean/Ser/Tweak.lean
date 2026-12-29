import Ser.Xonly
import Sign.Keys
import Sign.Schnorr
import Top.Tweak
import Ecmult.Contract

namespace Ser

open Field Scalar Top Spec Group Sign Ecmult WeierstrassCurve.Affine

theorem zeros32_eq : be32 0 = zeros32 := by decide

theorem ec_seckey_negate_spec (chk : Bool) (seckey : List UInt8) (hk : seckey.length = 32) :
    ec_seckey_negate chk seckey =
      some (if 1 ≤ beNat seckey ∧ beNat seckey < n then (1, be32 (n - beNat seckey)) else (0, zeros32)) := by
  obtain ⟨sec, es, vs⟩ := seckey_valid chk seckey hk
  have hsl : sval sec < N := by rw [vs, N_eq]; exact Nat.mod_lt _ (by decide)
  unfold ec_seckey_negate
  rw [es, obind]
  dsimp only
  by_cases hv : 1 ≤ beNat seckey ∧ beNat seckey < n
  · rw [decide_eq_true hv]
    simp only [↓reduceIte]
    rw [cmov0 chk sec _ hsl (by decide), obind]
    obtain ⟨r, er, vr⟩ := negate_spec chk sec hsl
    obtain ⟨l, el, ll, lv⟩ := get_b32_spec chk r (by rw [vr]; exact Nat.mod_lt _ (by decide))
    rw [er, obind, el, obind, ite_eq_left hv, ← be32_bval l ll, lv, vr, vs, N_eq, Nat.mod_eq_of_lt hv.2,
      Nat.mod_eq_of_lt (by omega)]
    rfl
  · rw [decide_eq_false hv]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [cmov1 chk sec _ hsl (by decide), obind]
    obtain ⟨r, er, vr⟩ := negate_spec chk MagGen.scalar_zero (by decide)
    obtain ⟨l, el, ll, lv⟩ := get_b32_spec chk r (by rw [vr]; exact Nat.mod_lt _ (by decide))
    rw [er, obind, el, obind, ite_eq_right hv, ← be32_bval l ll, lv, vr]
    rfl

theorem helper_tweak (chk : Bool) (sec : Sc) (hs : sval sec < N) (tweak32 : List UInt8) (ht : tweak32.length = 32) :
    ∃ sec', ec_seckey_tweak_add_helper chk sec tweak32 =
      some (decide (beNat tweak32 < n ∧ (sval sec + beNat tweak32 % n) % n ≠ 0), sec') ∧
      sval sec' = (sval sec + beNat tweak32 % n) % n := by
  obtain ⟨t, et, vt⟩ := set_b32_spec chk (at32 tweak32 0)
  rw [b32_at tweak32 ht] at et vt
  have htl : sval t < N := by rw [vt]; exact Nat.mod_lt _ (by decide)
  obtain ⟨r, er, vr⟩ := add_spec chk sec t hs htl
  have hrl : sval r < N := by rw [vr]; exact Nat.mod_lt _ (by decide)
  refine ⟨r, ?_, by rw [vr, vt, N_eq]⟩
  unfold ec_seckey_tweak_add_helper eckey_seckey_tweak_add
  rw [et, obind]
  dsimp only
  rw [er, obind]
  dsimp only
  rw [is_zero_ok chk r hrl, obind, vr, vt, ← N_eq]
  by_cases h : N ≤ beNat tweak32
  · simp [h, show ¬ beNat tweak32 < N by omega]
  · simp [h, show beNat tweak32 < N by omega]

theorem ec_seckey_tweak_add_spec (chk : Bool) (seckey tweak32 : List UInt8) (hk : seckey.length = 32)
    (ht : tweak32.length = 32) :
    ec_seckey_tweak_add chk seckey tweak32 =
      some (if 1 ≤ beNat seckey ∧ beNat seckey < n ∧ beNat tweak32 < n ∧ (beNat seckey + beNat tweak32) % n ≠ 0
        then (1, be32 ((beNat seckey + beNat tweak32) % n)) else (0, zeros32)) := by
  obtain ⟨sec, es, vs⟩ := seckey_valid chk seckey hk
  have hsl : sval sec < N := by rw [vs, N_eq]; exact Nat.mod_lt _ (by decide)
  obtain ⟨sec', eh, vh⟩ := helper_tweak chk sec hsl tweak32 ht
  have hl' : sval sec' < N := by rw [vh, N_eq]; exact Nat.mod_lt _ (by decide)
  unfold ec_seckey_tweak_add
  rw [es, obind]
  dsimp only
  rw [eh, obind]
  dsimp only
  by_cases hc : 1 ≤ beNat seckey ∧ beNat seckey < n ∧ beNat tweak32 < n ∧ (beNat seckey + beNat tweak32) % n ≠ 0
  · have hv : decide (1 ≤ beNat seckey ∧ beNat seckey < n) = true := decide_eq_true ⟨hc.1, hc.2.1⟩
    have hsv : sval sec = beNat seckey := by rw [vs, Nat.mod_eq_of_lt hc.2.1]
    have hr : decide (beNat tweak32 < n ∧ (sval sec + beNat tweak32 % n) % n ≠ 0) = true := by
      rw [hsv, Nat.mod_eq_of_lt hc.2.2.1]; exact decide_eq_true hc.2.2
    rw [hv, hr]
    simp only [Bool.and_self, ↓reduceIte]
    rw [cmov0 chk sec' _ hl' (by decide), obind]
    obtain ⟨l, el, ll, lv⟩ := get_b32_spec chk sec' hl'
    rw [el, obind, ite_eq_left hc, ← be32_bval l ll, lv, vh, hsv, Nat.mod_eq_of_lt hc.2.2.1]
    rfl
  · have hret : (decide (1 ≤ beNat seckey ∧ beNat seckey < n) &&
        decide (beNat tweak32 < n ∧ (sval sec + beNat tweak32 % n) % n ≠ 0)) = false := by
      by_cases hv : 1 ≤ beNat seckey ∧ beNat seckey < n
      · have hsv : sval sec = beNat seckey := by rw [vs, Nat.mod_eq_of_lt hv.2]
        rw [hsv]
        simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
        right
        intro h
        rw [Nat.mod_eq_of_lt h.1] at h
        exact hc ⟨hv.1, hv.2, h.1, h.2⟩
      · simp [hv]
    rw [hret]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [cmov1 chk sec' _ hl' (by decide), obind]
    obtain ⟨l, el, ll, lv⟩ := get_b32_spec chk MagGen.scalar_zero (by decide)
    rw [el, obind, ite_eq_right hc, ← be32_bval l ll, lv]
    rfl

theorem pk_helper_spec (chk : Bool) (ecm : Ecm) (hE : EcmultContract ecm) (h0 : H0c) (g : Ge) (hg : GeOK g)
    (gi : g.infinity = 0) (gon : GeOn 7 g) (tweak32 : List UInt8) (ht : tweak32.length = 32) :
    ∃ r p', pubkey_tweak_add_helper chk ecm g tweak32 = some (r, p') ∧
      (if beNat tweak32 < n ∧ toPt 7 g + beNat tweak32 • G ≠ 0 then
        r = true ∧ GeOK p' ∧ p'.infinity = 0 ∧ GeOn 7 p' ∧ toPt 7 p' = toPt 7 g + beNat tweak32 • G
      else r = false ∧ p' = g) := by
  obtain ⟨t, et, vt⟩ := set_b32_spec chk (at32 tweak32 0)
  rw [b32_at tweak32 ht] at et vt
  unfold pubkey_tweak_add_helper
  rw [et, obind]
  dsimp only
  by_cases htn : beNat tweak32 < n
  · rw [show (if N ≤ beNat tweak32 then (1 : Int) else 0) = 0 by rw [N_eq, ite_eq_right (by omega)]]
    simp only [show ((0 : Int) != 0) = false by decide, Bool.false_eq_true, ↓reduceIte]
    have htv : sval t = beNat tweak32 := by rw [vt, N_eq, Nat.mod_eq_of_lt htn]
    obtain ⟨q, eq, tq⟩ := eckey_pubkey_tweak_add_spec chk ecm hE h0 g hg gi gon t (by rw [htv]; exact htn)
    rw [eq, obind, htv] at *
    rw [htv] at tq
    cases q with
    | none =>
      simp only [TR] at tq
      exact ⟨false, g, rfl, by rw [ite_eq_right (by simp [tq])]; exact ⟨rfl, rfl⟩⟩
    | some k =>
      obtain ⟨hk, ki, kon, kpt⟩ := tq
      have hne : toPt 7 g + beNat tweak32 • G ≠ 0 := by
        rw [← kpt, toPt_fin ki]
        intro h0'
        obtain ⟨hh, eh⟩ := toPt_some k ki kon
        rw [toPt_fin ki] at eh
        rw [eh] at h0'
        exact Point.some_ne_zero hh h0'
      exact ⟨true, k, rfl, by rw [ite_eq_left ⟨htn, hne⟩]; exact ⟨rfl, hk, ki, kon, kpt⟩⟩
  · rw [show (if N ≤ beNat tweak32 then (1 : Int) else 0) = 1 by rw [N_eq, ite_eq_left (by omega)]]
    simp only [show ((1 : Int) != 0) = true by decide, ↓reduceIte]
    exact ⟨false, g, rfl, by rw [ite_eq_right (by omega)]; exact ⟨rfl, rfl⟩⟩

theorem ec_pubkey_tweak_add_spec (chk : Bool) (ecm : Ecm) (hE : EcmultContract ecm) (h0 : H0c) (P : Pt 7)
    (hP : P ≠ 0) (tweak32 : List UInt8) (ht : tweak32.length = 32) :
    ec_pubkey_tweak_add chk ecm (ptBytes P) tweak32 =
      some (if beNat tweak32 < n ∧ P + beNat tweak32 • G ≠ 0 then (1, ptBytes (P + beNat tweak32 • G))
        else (0, zeros64)) := by
  obtain ⟨g, eg, hg, gi, gon, gp, -, -⟩ := pubkey_load_spec chk P hP
  obtain ⟨r, p', eh, hr⟩ := pk_helper_spec chk ecm hE h0 g hg gi gon tweak32 ht
  rw [gp] at hr
  unfold ec_pubkey_tweak_add
  rw [eg, obind, eh, obind]
  dsimp only
  by_cases hc : beNat tweak32 < n ∧ P + beNat tweak32 • G ≠ 0
  · rw [ite_eq_left hc] at hr ⊢
    obtain ⟨rt, hp', pi, pon, ppt⟩ := hr
    rw [rt]
    simp only [↓reduceIte]
    rw [pubkey_save_spec chk p' hp' pi pon, ppt]
    rfl
  · rw [ite_eq_right hc] at hr ⊢
    rw [hr.1]
    rfl

def evenKey (d : ℕ) : ℕ := if yPar (d • G) = 0 then d else n - d

theorem evenKey_pt (d : ℕ) (hd1 : 1 ≤ d) (hdn : d < n) : evenKey d • G = evenPt (d • G) ∧ evenKey d < n ∧
    1 ≤ evenKey d := by
  obtain ⟨x, y, h, e⟩ := gen_nonzero d hd1 hdn
  unfold evenKey
  rw [e]
  by_cases hy : y.val % 2 = 0
  · have h0 : yPar (Point.some x y h) = 0 := hy
    rw [ite_eq_left h0]
    refine ⟨?_, hdn, hd1⟩
    rw [e]
    simp only [evenPt, hy, ↓reduceIte]
  · have h0 : yPar (Point.some x y h) ≠ 0 := hy
    rw [ite_eq_right h0]
    refine ⟨?_, by omega, by omega⟩
    rw [show n - d = (n - d) % n from (Nat.mod_eq_of_lt (by omega)).symm, neg_smul_mod G d hdn, e]
    simp only [evenPt, hy, ↓reduceIte]

theorem smul_sum_ne (a b : ℕ) : a • G + b • G ≠ (0 : Pt 7) ↔ (a + b) % n ≠ 0 := by
  rw [← add_nsmul, smul_mod]
  constructor
  · intro h h0; rw [h0, zero_nsmul] at h; exact h rfl
  · intro h; exact nsmul_ne_zero G SecpOrder.G_ne_zero _ (by omega) (Nat.mod_lt _ (by decide))

theorem keypair_xonly_tweak_add_spec (chk : Bool) (ecm : Ecm) (hE : EcmultContract ecm) (h0 : H0c)
    (seckey tweak32 : List UInt8) (hk : seckey.length = 32) (ht : tweak32.length = 32)
    (hv : 1 ≤ beNat seckey ∧ beNat seckey < n) :
    keypair_xonly_tweak_add chk ecm (seckey ++ ptBytes (beNat seckey • G)) tweak32 =
      some (if beNat tweak32 < n ∧ (evenKey (beNat seckey) + beNat tweak32) % n ≠ 0 then
        (1, be32 ((evenKey (beNat seckey) + beNat tweak32) % n) ++
          ptBytes (((evenKey (beNat seckey) + beNat tweak32) % n) • G))
      else (0, zeros96)) := by
  obtain ⟨sk, g, ekl, vsk, hg, gi, gon, gp, -, gyn⟩ := keypair_load_spec chk seckey hk hv
  have hP0 : beNat seckey • G ≠ 0 := by
    obtain ⟨x, y, h, e⟩ := gen_nonzero _ hv.1 hv.2
    rw [e]; exact Point.some_ne_zero h
  obtain ⟨g', e', hg', gi', gon', gp', -⟩ := even_y_spec chk g hg gi gon gyn _ hP0 gp
  obtain ⟨hEk, hEn, hE1⟩ := evenKey_pt (beNat seckey) hv.1 hv.2
  have hskl : sval sk < N := by rw [vsk, N_eq]; exact hv.2
  obtain ⟨sk2, e2, v2⟩ : ∃ sk2, neg_if chk sk ((yPar (beNat seckey • G) : Int) == 1) = some sk2 ∧
      sval sk2 = evenKey (beNat seckey) := by
    unfold neg_if evenKey
    have hp : yPar (beNat seckey • G) < 2 := by
      obtain ⟨x, y, h, e⟩ := gen_nonzero _ hv.1 hv.2
      rw [e]; exact Nat.mod_lt _ (by decide)
    by_cases h0' : yPar (beNat seckey • G) = 0
    · rw [h0', ite_eq_left rfl]
      exact ⟨sk, rfl, vsk⟩
    · have h1 : yPar (beNat seckey • G) = 1 := by omega
      rw [h1]
      simp only [show (((1 : ℕ) : Int) == 1) = true by decide, ↓reduceIte, one_ne_zero]
      obtain ⟨r, er, vr⟩ := negate_spec chk sk hskl
      exact ⟨r, er, by rw [vr, vsk, N_eq, Nat.mod_eq_of_lt (by omega)]⟩
  have h2l : sval sk2 < N := by rw [v2, N_eq]; exact hEn
  obtain ⟨sk3, e3, v3⟩ := helper_tweak chk sk2 h2l tweak32 ht
  obtain ⟨r2, p', e4, hr2⟩ := pk_helper_spec chk ecm hE h0 g' hg' gi' gon' tweak32 ht
  rw [gp', ← hEk] at hr2
  rw [v2] at e3 v3
  unfold keypair_xonly_tweak_add
  rw [ekl, obind]
  dsimp only
  rw [e', obind]
  dsimp only
  rw [e2, obind, e3, obind]
  dsimp only
  rw [e4, obind]
  dsimp only
  by_cases hc : beNat tweak32 < n ∧ (evenKey (beNat seckey) + beNat tweak32) % n ≠ 0
  · have hne : evenKey (beNat seckey) • G + beNat tweak32 • G ≠ 0 := (smul_sum_ne _ _).mpr hc.2
    rw [ite_eq_left ⟨hc.1, hne⟩] at hr2
    obtain ⟨rt, hp', pi, pon, ppt⟩ := hr2
    rw [rt, ite_eq_left hc, Nat.mod_eq_of_lt hc.1, decide_eq_true hc]
    simp only [Bool.and_self, ↓reduceIte]
    have h3l : sval sk3 < N := by rw [v3, N_eq]; exact Nat.mod_lt _ (by decide)
    obtain ⟨l, el, ll, lv⟩ := get_b32_spec chk sk3 h3l
    unfold keypair_save
    rw [el, obind, pubkey_save_spec chk p' hp' pi pon, obind, ppt, ← add_nsmul, smul_mod G, ← be32_bval l ll, lv,
      v3, Nat.mod_eq_of_lt hc.1]
    rfl
  · rw [ite_eq_right hc]
    have hr1 : decide (beNat tweak32 < n ∧ (evenKey (beNat seckey) + beNat tweak32 % n) % n ≠ 0) = false := by
      rw [decide_eq_false_iff_not]
      intro h
      rw [Nat.mod_eq_of_lt h.1] at h
      exact hc h
    rw [hr1]
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    rfl

end Ser
