import MagGen.GenLoop
import MagGen.GenTabRep
import Group.AddGe
import MagGen.Impl
import Ecmult.PreG

namespace MagGen

open Field Spec Modinv Group Scalar Ecmult WeierstrassCurve.Affine

def prec_gen : List (List GeSt) := genTab.map (fun l => l.map geStOf)

theorem prec_get (b : ℕ) (hb : b < 43) :
    prec_gen[b]? = some ((genTab.getD b []).map geStOf) := by
  simp only [prec_gen, List.getElem?_map, List.getD_eq_getElem?_getD]
  rw [List.getElem?_eq_getElem (by rw [genTab_len]; exact hb)]
  rfl

def mB (d b : ℕ) : ℕ := d / 2 ^ (6 * b) % 64

def coefB (d b : ℕ) : ℤ := ((2 * mB d b : ℕ) - 63 : ℤ) * 2 ^ (6 * b)

theorem from_storage_mag (chk : Bool) (s : GeSt) (hx : stv s.x < Field.P) (hy : stv s.y < Field.P) :
    ∃ r, ge_from_storage chk s = some r ∧ GeOK r ∧ r.infinity = 0 ∧ r.x.magnitude = 1 ∧ r.y.magnitude = 1 ∧
      toF r.x = (stv s.x : F) ∧ toF r.y = (stv s.y : F) := by
  obtain ⟨x1, e1, v1, m1, n1, f1, -⟩ := fe_from_storage_F chk s.x hx
  obtain ⟨y1, e2, v2, m2, n2, f2, -⟩ := fe_from_storage_F chk s.y hy
  have hr : GeOK ⟨x1, y1, 0⟩ := ⟨v1, v2, by rw [m1]; decide, by rw [m2]; decide, Or.inl rfl⟩
  simp only [ge_from_storage]
  rw [e1, obind, e2, obind, ge_verify_ok chk _ hr, obind]
  exact ⟨_, rfl, hr, rfl, m1, m2, f1, f2⟩

theorem entry_point (chk : Bool) (b : ℕ) (hb : b < 43) (i : ℕ) (hi : i < 32) :
    ∃ r, ge_from_storage chk (geStOf ((genTab.getD b []).getD i (0, 0))) = some r ∧ GeOK r ∧ r.infinity = 0 ∧
      r.y.magnitude = 1 ∧ GeOn 7 r ∧ toPt 7 r = ((((2 * i : ℤ) - 63) * 2 ^ (6 * b)) • Hpt) := by
  have hr := genTab_rep b hb i hi
  set q := (genTab.getD b []).getD i (0, 0)
  obtain ⟨on, pt⟩ := rep_ptJ hr
  obtain ⟨h1, h2, -⟩ := hr
  have hp : p < 2 ^ 256 := by decide
  have sx : stv (geStOf q).x = q.1 := stv_stOf _ (by omega)
  have sy : stv (geStOf q).y = q.2 := stv_stOf _ (by omega)
  obtain ⟨r, e, hok, ri, -, my, fx, fy⟩ := from_storage_mag chk (geStOf q) (by rw [sx, P_eq_p]; exact h1)
    (by rw [sy, P_eq_p]; exact h2)
  rw [sx] at fx
  rw [sy] at fy
  refine ⟨r, e, hok, ri, my, fun _ => by rw [fx, fy]; exact on, ?_⟩
  rw [toPt_fin ri, fx, fy, pt]

theorem sel_point (chk : Bool) (b : ℕ) (hb : b < 43) (d : ℕ) (adds : GeSt)
    (hadds : adds = geStOf ((genTab.getD b []).getD (if mB d b < 32 then mB d b else 63 - mB d b) (0, 0)))
    (sign : UInt32) (hs : sign.toNat = mB d b / 32) :
    ∃ r ng y, ge_from_storage chk adds = some r ∧ fe_negate_unchecked chk r.y 1 = some ng ∧
      fe_cmov chk r.y ng (sign.toNat : Int) = some y ∧ GeOK { r with y := y } ∧ ({ r with y := y } : Ge).infinity = 0 ∧
      GeOn 7 { r with y := y } ∧ toPt 7 { r with y := y } = coefB d b • Hpt := by
  have hm : mB d b < 64 := Nat.mod_lt _ (by decide)
  have hi : (if mB d b < 32 then mB d b else 63 - mB d b) < 32 := by split <;> omega
  obtain ⟨r, e, hok, ri, my, hon, hpt⟩ := entry_point chk b hb _ hi
  rw [← hadds] at e
  obtain ⟨ng, e1, v1, m1, -, f1⟩ := fe_negate_F chk r.y 1 hok.y (by decide) (by decide) (by omega)
  have hf : (sign.toNat : Int) = 0 ∨ (sign.toNat : Int) = 1 := by rw [hs]; omega
  obtain ⟨y, e2, v2, m2, f2⟩ := cmov_F chk r.y ng _ hok.y v1 hf
  have hok' : GeOK { r with y := y } := ⟨hok.x, v2, hok.mx, by simp only; rw [m2, m1, my]; omega, hok.inf⟩
  refine ⟨r, ng, y, e, e1, e2, hok', ri, ?_, ?_⟩
  · intro _
    have hO := hon ri
    by_cases h : mB d b < 32
    · have h1 : (sign.toNat : Int) ≠ 1 := by rw [hs]; omega
      simp only [f2, h1, ite_false]
      exact hO
    · have h1 : (sign.toNat : Int) = 1 := by rw [hs]; omega
      simp only [f2, h1, ite_true, f1]
      unfold OnJ at hO ⊢
      rw [neg_sq]; exact hO
  · rw [toPt_fin ri] at hpt
    rw [toPt_fin (show ({ r with y := y } : Ge).infinity = 0 from ri)]
    simp only
    by_cases h : mB d b < 32
    · have : (sign.toNat : Int) ≠ 1 := by rw [hs]; omega
      simp only [f2, this, ite_false]
      rw [hpt, ite_eq_left h]
      unfold coefB
      push_cast
      rfl
    · have : (sign.toNat : Int) = 1 := by rw [hs]; omega
      simp only [f2, this, ite_true, f1]
      rw [ptJ_neg, hpt, ite_eq_right h, ← neg_zsmul]
      unfold coefB
      congr 1
      push_cast [show 63 - mB d b ≤ 63 from Nat.sub_le _ _, Nat.cast_sub (show mB d b ≤ 63 by omega)]
      ring

end MagGen
