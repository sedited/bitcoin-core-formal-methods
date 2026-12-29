import Ecdh.Impl
import MagConst.Const
import Ser.Pub
import Sign.Keys
import MagGen.Rng

namespace Ecdh

open Field Spec Group Scalar MagGen Top Sign Ser Libsecp WeierstrassCurve.Affine

def ecdhSpec (d : ℕ) (P : Pt 7) : List UInt8 := sha256 (ser33 (d • P))

theorem ecdh_null_eq_default (chk : Bool) (point scalar : List UInt8) :
    ecdh chk point scalar .null = ecdh chk point scalar ecdh_hash_function_default := rfl

theorem ecdh_null_eq_sha256 (chk : Bool) (point scalar : List UInt8) :
    ecdh chk point scalar .null = ecdh chk point scalar .sha256 := rfl

theorem version_byte (v : ℕ) :
    (((be32 v).getD 31 0 &&& 0x01) ||| 0x02) = (if v % 2 = 0 then 2 else 3 : UInt8) := by
  have e : (be32 v).getD 31 0 = (v % 256).toUInt8 := by simp [be32]
  rw [e]
  apply UInt8.toNat_inj.mp
  have hb : (v % 256) % 2 = v % 2 := by omega
  rw [UInt8.toNat_or, UInt8.toNat_and, show (0x01 : UInt8).toNat = 1 from rfl, show (0x02 : UInt8).toNat = 2 from rfl,
    Ser.toUInt8_toNat _ (Nat.mod_lt _ (by decide)), Nat.and_one_is_mod, hb]
  have h2 : v % 2 < 2 := Nat.mod_lt _ (by decide)
  by_cases h : v % 2 = 0
  · rw [h]; rfl
  · have h1 : v % 2 = 1 := by omega
    rw [h1]; rfl

theorem hash_spec (chk : Bool) (x y : F) :
    ecdh_hash_function_sha256 chk (be32 x.val) (be32 y.val) =
      some (1, Sha256.sha256 ((if y.val % 2 = 0 then 2 else 3) :: be32 x.val)) := by
  obtain ⟨h1, e1, r1⟩ := write_ok chk (sha256_initialize freshSha) [] [((be32 y.val).getD 31 0 &&& 0x01) ||| 0x02]
    (init_rel freshSha rfl) (by simp)
  obtain ⟨h2, e2, r2⟩ := write_ok chk h1 _ (be32 x.val) r1 (by simp [be32_len])
  obtain ⟨h3, e3⟩ := fin_ok chk h2 _ r2 (by simp [be32_len])
  unfold ecdh_hash_function_sha256
  simp only
  rw [e1, rbind, List.take_of_length_le (le_of_eq (be32_len _)), e2, rbind, e3, rbind, version_byte _]
  rfl

theorem ecdh_spec (chk : Bool) (h0 : H0c) (P : Pt 7) (hP : P ≠ 0) (scalar : List UInt8) (hs : scalar.length = 32) :
    ecdh chk (ptBytes P) scalar .null =
      some (if 1 ≤ beNat scalar ∧ beNat scalar < n then (1, ecdhSpec (beNat scalar) P) else (0, ecdhSpec 1 P)) := by
  obtain ⟨g, eg, hg, gi, gon, gp, -, -⟩ := pubkey_load_spec chk P hP
  obtain ⟨sec, es, vs⟩ := seckey_valid chk scalar hs
  have hsl : sval sec < N := by rw [vs, N_eq]; exact Nat.mod_lt _ (by decide)
  obtain ⟨sk, ec, vk⟩ : ∃ sk, scalar_cmov chk sec MagGen.scalar_one
      (if decide (1 ≤ beNat scalar ∧ beNat scalar < n) = true then 0 else 1) = some sk ∧
      sval sk = effKey scalar := by
    unfold effKey
    by_cases h : 1 ≤ beNat scalar ∧ beNat scalar < n
    · simp only [ite_eq_left h, decide_eq_true h, ↓reduceIte]
      exact ⟨sec, cmov0 chk sec _ hsl (by decide), by rw [vs, Nat.mod_eq_of_lt h.2]⟩
    · simp only [ite_eq_right h, decide_eq_false h, Bool.false_eq_true, ↓reduceIte]
      exact ⟨_, cmov1 chk sec _ hsl (by decide), rfl⟩
  obtain ⟨hk1, hkn⟩ := effKey_range scalar
  have e7 : (7 : F) * 1 ^ 6 = 7 := by norm_num
  have gon' : GeOn (7 * 1 ^ 6) g := by rw [e7]; exact gon
  obtain ⟨rj, erj, hrj, rjon, rjpt⟩ := MagConst.ecmult_const_gej_spec chk 1 one_ne_zero g hg gon' sk
    (by rw [vk, N_eq]; exact hkn)
  rw [e7] at rjon rjpt
  obtain ⟨r, r', er, hr, -, -, -, -, -, -, ron, -, rpt, -⟩ := ge_set_gej_spec chk 7 rj hrj rjon h0
  have hQ : toPt 7 r = effKey scalar • P := by rw [rpt, rjpt, vk, gp]
  have hQ0 : effKey scalar • P ≠ 0 := Ecmult.nsmul_ne_zero P hP _ (by omega) hkn
  generalize hQd : effKey scalar • P = Q at hQ hQ0
  match Q, hQ0, hQ with
  | .zero, h, _ => exact absurd rfl h
  | .some x y hxy, _, hQ =>
  obtain ⟨-, hx, hy⟩ := Sign.pt_coords r ron x y hxy hQ
  obtain ⟨rx, e1, vrx, -, nrx, frx, -⟩ := fe_normalize_F chk r.x hr.x
  obtain ⟨ry, e2, vry, -, nry, fry, -⟩ := fe_normalize_F chk r.y hr.y
  obtain ⟨bx, ebx, bxl, bxv⟩ := fe_get_b32_F chk rx vrx nrx
  obtain ⟨by_, eby, byl, byv⟩ := fe_get_b32_F chk ry vry nry
  have hbx : bx = be32 x.val := by rw [← be32_bval bx bxl, bxv, frx, hx]
  have hby : by_ = be32 y.val := by rw [← be32_bval by_ byl, byv, fry, hy]
  have hres : ecdhSpec (effKey scalar) P = Sha256.sha256 ((if y.val % 2 = 0 then 2 else 3) :: be32 x.val) := by
    rw [ecdhSpec, hQd, Top.sha256_eq]
    rfl
  unfold ecdh
  rw [eg, obind, es, obind]
  dsimp only
  rw [ec, obind]
  unfold MagConst.ecmult_const_ge
  rw [erj, obind, er, obind]
  dsimp only
  rw [pure_bind, e1, obind, e2, obind, ebx, obind, eby, obind, hbx, hby, hash_spec, obind]
  dsimp only
  unfold effKey at hres
  by_cases h : 1 ≤ beNat scalar ∧ beNat scalar < n
  · rw [ite_eq_left h] at hres
    rw [ite_eq_left h, decide_eq_true h, hres]
    rfl
  · rw [ite_eq_right h] at hres
    rw [ite_eq_right h, decide_eq_false h, hres]
    rfl

theorem ecdh_spec_default (chk : Bool) (h0 : H0c) (P : Pt 7) (hP : P ≠ 0) (scalar : List UInt8)
    (hs : scalar.length = 32) :
    ecdh chk (ptBytes P) scalar ecdh_hash_function_default =
      some (if 1 ≤ beNat scalar ∧ beNat scalar < n then (1, ecdhSpec (beNat scalar) P) else (0, ecdhSpec 1 P)) := by
  rw [← ecdh_null_eq_default]
  exact ecdh_spec chk h0 P hP scalar hs

end Ecdh
