import Group.Xo
import Group.Misc
import Top.Bytes

namespace Top

open Field Spec Group Modinv

def ptBytes : Pt 7 → List UInt8
  | .zero => zeros64
  | .some x y _ => le32 x.val ++ le32 y.val

theorem seven_pow : Prime.powMod 7 ((p - 1) / 2) p = p - 1 := by decide +kernel

theorem not_sq7 (y : F) : y ^ 2 ≠ 7 := by
  intro h
  have y0 : y ≠ 0 := by
    rintro rfl
    exact seven_ne (by rw [← h]; ring)
  have h1 : (7 : F) ^ ((p - 1) / 2) = 1 := by
    rw [← h, ← pow_mul, show 2 * ((p - 1) / 2) = p - 1 by decide]
    exact ZMod.pow_card_sub_one_eq_one y0
  rw [show (7 : F) = ((7 : ℕ) : F) by norm_num, natCast_pow_eq _ _ (by decide), seven_pow] at h1
  have : ((p - 1 : ℕ) : F) = ((1 : ℕ) : F) := by simpa using h1
  rw [ZMod.natCast_eq_natCast_iff'] at this
  exact absurd this (by decide)

theorem x_ne_zero (x y : F) (h : y ^ 2 = x ^ 3 + 7) : x ≠ 0 := by
  rintro rfl
  exact not_sq7 y (by rw [h]; ring)

theorem onJ1 {x y : F} : OnJ 7 x y 1 ↔ y ^ 2 = x ^ 3 + 7 := by simp [OnJ]

theorem toPt_some (g : Ge) (hi : g.infinity = 0) (hon : GeOn 7 g) :
    ∃ h, toPt 7 g = .some (toF g.x) (toF g.y) h :=
  ⟨_, by rw [toPt_fin hi, ptJ_one 7 _ _ seven_ne (onJ1.mp (hon hi))]⟩

theorem val_lt256 (x : F) : x.val < 2 ^ 256 := lt_trans (ZMod.val_lt x) (by decide)

theorem le32_val (x : F) : le32 x.val = stBytes (stOfNat x.val) := by
  rw [stBytes_eq, stv_stOfNat _ (val_lt256 x)]

theorem toF_of_val {a : Fe} {x : F} (h : (toF a).val = x.val) : toF a = x := by
  rw [← ZMod.natCast_zmod_val (toF a), h, ZMod.natCast_zmod_val]

theorem pubkey_save_spec (chk : Bool) (g : Ge) (hg : GeOK g) (hi : g.infinity = 0) (hon : GeOn 7 g) :
    pubkey_save chk g = some (ptBytes (toPt 7 g)) := by
  obtain ⟨h, e⟩ := toPt_some g hi hon
  obtain ⟨s, es, sx, sy⟩ := ge_to_storage_spec chk g hg hi
  rw [e]
  simp only [pubkey_save, ge_to_bytes, ptBytes]
  rw [ge_verify_ok chk _ hg, obind, vbind _ (by simp [hi]), es, obind, stBytes_eq, stBytes_eq, sx, sy]
  rfl

theorem stOf_pt (x y : F) (R : List UInt8) :
    stOf (le32 x.val ++ le32 y.val ++ R) 0 = stOfNat x.val ∧
      stOf (le32 x.val ++ le32 y.val ++ R) 32 = stOfNat y.val := by
  rw [le32_val, le32_val]
  exact ⟨stOf_stBytes [] _ _, stOf_stBytes (stBytes (stOfNat x.val)) R _⟩

theorem pubkey_load_spec (chk : Bool) (P : Pt 7) (hP : P ≠ 0) :
    ∃ g, pubkey_load chk (ptBytes P) = some g ∧ GeOK g ∧ g.infinity = 0 ∧ GeOn 7 g ∧ toPt 7 g = P ∧
      g.x.normalized = 1 ∧ g.y.normalized = 1 := by
  match P, hP with
  | .zero, h => exact absurd rfl h
  | .some x y hxy, _ =>
    have hc : y ^ 2 = x ^ 3 + 7 := (equation_iff 7 x y).mp hxy.1
    obtain ⟨xs, ys⟩ := stOf_pt x y []
    rw [List.append_nil] at xs ys
    have vx := stv_stOfNat _ (val_lt256 x)
    have vy := stv_stOfNat _ (val_lt256 y)
    obtain ⟨g, eg, hg, gi, gxn, gyn, fx, fy⟩ := ge_from_storage_spec chk ⟨stOfNat x.val, stOfNat y.val⟩
      (by rw [vx, P_eq_p]; exact ZMod.val_lt x) (by rw [vy, P_eq_p]; exact ZMod.val_lt y)
    have tx : toF g.x = x := toF_of_val (by rw [fx, vx])
    have ty : toF g.y = y := toF_of_val (by rw [fy, vy])
    have hz : decide (toF g.x = 0) = false := by rw [tx]; simpa using x_ne_zero x y hc
    simp only [pubkey_load, ge_from_bytes, ptBytes]
    rw [xs, ys, eg, obind, ge_verify_ok chk _ hg, obind, pure_bind, fe_is_zero_F chk _ hg.x gxn, obind, hz]
    simp only [Bool.false_eq_true, ite_false]
    refine ⟨g, rfl, hg, gi, fun _ => onJ1.mpr (by rw [tx, ty]; exact hc), ?_, gxn, gyn⟩
    rw [toPt_fin gi, ptJ_one 7 _ _ seven_ne (by rw [tx, ty]; exact hc)]
    congr 1

theorem pubkey_load_zeros (chk : Bool) : pubkey_load chk zeros64 = none := by
  have s0 : stOf zeros64 0 = ⟨0, 0, 0, 0⟩ := rfl
  have s1 : stOf zeros64 32 = ⟨0, 0, 0, 0⟩ := rfl
  obtain ⟨g, eg, hg, -, gxn, -, fx, -⟩ := ge_from_storage_spec chk ⟨⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩⟩
    (by decide) (by decide)
  have tx : toF g.x = 0 := toF_of_val (by rw [fx]; rfl)
  simp only [pubkey_load, ge_from_bytes]
  rw [s0, s1, eg, obind, ge_verify_ok chk _ hg, obind, pure_bind, fe_is_zero_F chk _ hg.x gxn, obind, tx]
  rfl

end Top
