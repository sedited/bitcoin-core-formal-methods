import MagConst.Table
import Scalar.BitsVar

namespace MagConst

open Field Spec Modinv Group Ecmult Scalar

def LS (v k : ℕ) : ℤ := 2 * ((v / 32 ^ k : ℕ) : ℤ) + 1 - 32 ^ (26 - k)

theorem LS_step (v k : ℕ) (hk : k < 26) : LS v k = 32 * LS v (k + 1) + (2 * ((v / 2 ^ (k * 5) % 2 ^ 5 : ℕ) : ℤ) - 31) := by
  unfold LS
  have e1 : 2 ^ (k * 5) = 32 ^ k := by rw [Nat.mul_comm, pow_mul]; rfl
  have e2 : v / 32 ^ (k + 1) = v / 32 ^ k / 32 := by rw [pow_succ, Nat.div_div_eq_div_mul]
  have e3 : (32 : ℤ) ^ (26 - k) = 32 * 32 ^ (26 - (k + 1)) := by
    rw [← pow_succ']; congr 1; omega
  rw [e1, e2, e3, show (2 : ℕ) ^ 5 = 32 from rfl]
  have := Nat.div_add_mod (v / 32 ^ k) 32
  push_cast
  omega

theorem LS_top (v : ℕ) (hv : v < 2 ^ 130) : LS v 25 = 2 * ((v / 2 ^ (25 * 5) % 2 ^ 5 : ℕ) : ℤ) - 31 := by
  unfold LS
  have e1 : 2 ^ (25 * 5) = 32 ^ 25 := by rw [Nat.mul_comm, pow_mul]; rfl
  rw [e1, show (2 : ℕ) ^ 5 = 32 from rfl]
  have h : v / 32 ^ 25 < 32 := by
    rw [Nat.div_lt_iff_lt_mul (by positivity)]
    calc v < 2 ^ 130 := hv
      _ = 32 * 32 ^ 25 := by norm_num
  rw [Nat.mod_eq_of_lt h]
  ring

theorem LS_zero (v : ℕ) : LS v 0 = 2 * (v : ℤ) + 1 - 2 ^ 130 := by
  unfold LS
  norm_num

theorem combine {G : Type} [AddCommGroup G] (P L : G) (a b c d : ℤ) :
    (2 ^ 5 : ℕ) • (a • P + b • L) + c • P + d • L = (32 * a + c) • P + (32 * b + d) • L := by
  rw [smul_add, ← natCast_zsmul, ← natCast_zsmul, smul_smul, smul_smul, add_zsmul, add_zsmul]
  push_cast
  abel

theorem dbl_n_spec (chk : Bool) (bE : F) (hb : bE ≠ 0) (hY : NoY bE) :
    ∀ k r, GejOK r → JOn bE r →
      ∃ r', dbl_n chk k r = some r' ∧ GejOK r' ∧ JOn bE r' ∧ toPtJ bE r' = (2 ^ k) • toPtJ bE r := by
  intro k
  induction k with
  | zero => intro r hr hon; exact ⟨r, rfl, hr, hon, by simp⟩
  | succ k ih =>
    intro r hr hon
    obtain ⟨d, ed, hd, -, hdon, hdpt, -⟩ := gej_double_spec chk bE hb hY r hr hon
    obtain ⟨r', e', hr', hon', hpt'⟩ := ih d hd hdon
    refine ⟨r', ?_, hr', hon', ?_⟩
    · rw [dbl_n, ed, obind]; exact e'
    · rw [hpt', hdpt, ← two_nsmul, ← mul_nsmul, pow_succ']

theorem bits_spec (chk : Bool) (v : Sc) (hv : sval v < N) (k : ℕ) (hk : k < 26) :
    ∃ b : UInt32, get_bits_var chk v (UInt32.ofNat (k * GROUP_SIZE)) (UInt32.ofNat GROUP_SIZE) = some b ∧
      b.toNat = sval v / 2 ^ (k * 5) % 2 ^ 5 ∧ b.toNat < 32 := by
  have ho : (UInt32.ofNat (k * GROUP_SIZE)).toNat = k * 5 := by
    simp only [GROUP_SIZE]; simp; omega
  have hc : (UInt32.ofNat GROUP_SIZE).toNat = 5 := rfl
  obtain ⟨b, eb, hb⟩ := get_bits_var_spec chk v _ _ hv (by rw [hc]; decide) (by rw [hc]; decide)
    (by rw [ho, hc]; omega)
  rw [ho, hc] at hb
  refine ⟨b, eb, hb, ?_⟩
  rw [hb]; exact Nat.mod_lt _ (by decide)

theorem const_step_spec (chk : Bool) (bE : F) (hb : bE ≠ 0) (hY : NoY bE) (P L : Pt bE) (pre_a pre_l : List Ge)
    (hta : CTab bE P pre_a) (htl : CTab bE L pre_l) (v1 v2 : Sc) (hv1 : sval v1 < N) (hv2 : sval v2 < N) (k : ℕ)
    (hk : k < 25) (r : Gej) (hr : GejOK r) (hon : JOn bE r)
    (hpt : toPtJ bE r = LS (sval v1) (k + 1) • P + LS (sval v2) (k + 1) • L) :
    ∃ r', const_step chk pre_a pre_l v1 v2 k r = some r' ∧ GejOK r' ∧ JOn bE r' ∧
      toPtJ bE r' = LS (sval v1) k • P + LS (sval v2) k • L := by
  obtain ⟨b1, eb1, fb1, lb1⟩ := bits_spec chk v1 hv1 k (by omega)
  obtain ⟨b2, eb2, fb2, lb2⟩ := bits_spec chk v2 hv2 k (by omega)
  obtain ⟨t1, et1, ht1, ti1, to1, tp1⟩ := table_get_ge_const_spec chk bE P pre_a hta b1 lb1
  obtain ⟨t2, et2, ht2, ti2, to2, tp2⟩ := table_get_ge_const_spec chk bE L pre_l htl b2 lb2
  obtain ⟨d, ed, hd, hdon, hdpt⟩ := dbl_n_spec chk bE hb hY GROUP_SIZE r hr hon
  obtain ⟨s1, es1, hs1, hs1on, hs1pt⟩ := gej_add_ge_spec chk bE hb d t1 hd ht1 ti1 hdon to1
  obtain ⟨s2, es2, hs2, hs2on, hs2pt⟩ := gej_add_ge_spec chk bE hb s1 t2 hs1 ht2 ti2 hs1on to2
  refine ⟨s2, ?_, hs2, hs2on, ?_⟩
  · simp only [const_step]
    rw [eb1, obind, eb2, obind, et1, obind, ite_eq_right (by simp only [CGROUPS, beq_iff_eq]; omega), ed, obind, es1, obind, et2, obind]
    exact es2
  · rw [hs2pt, hs1pt, hdpt, tp1, tp2, hpt, fb1, fb2, LS_step _ k (by omega), LS_step _ k (by omega)]
    simp only [GROUP_SIZE]
    exact combine P L _ _ _ _

theorem const_first_spec (chk : Bool) (bE : F) (hb : bE ≠ 0) (P L : Pt bE) (pre_a pre_l : List Ge)
    (hta : CTab bE P pre_a) (htl : CTab bE L pre_l) (v1 v2 : Sc) (hv1 : sval v1 < N) (hv2 : sval v2 < N)
    (hv1' : sval v1 < 2 ^ 130) (hv2' : sval v2 < 2 ^ 130) (r : Gej) :
    ∃ r', const_step chk pre_a pre_l v1 v2 25 r = some r' ∧ GejOK r' ∧ JOn bE r' ∧
      toPtJ bE r' = LS (sval v1) 25 • P + LS (sval v2) 25 • L := by
  obtain ⟨b1, eb1, fb1, lb1⟩ := bits_spec chk v1 hv1 25 (by omega)
  obtain ⟨b2, eb2, fb2, lb2⟩ := bits_spec chk v2 hv2 25 (by omega)
  obtain ⟨t1, et1, ht1, ti1, to1, tp1⟩ := table_get_ge_const_spec chk bE P pre_a hta b1 lb1
  obtain ⟨t2, et2, ht2, ti2, to2, tp2⟩ := table_get_ge_const_spec chk bE L pre_l htl b2 lb2
  obtain ⟨d, ed, hd, -, -, -, -, hdon, hdpt⟩ := gej_set_ge_spec chk bE t1 ht1
  obtain ⟨s2, es2, hs2, hs2on, hs2pt⟩ := gej_add_ge_spec chk bE hb d t2 hd ht2 ti2 (hdon to1) to2
  refine ⟨s2, ?_, hs2, hs2on, ?_⟩
  · simp only [const_step]
    rw [eb1, obind, eb2, obind, et1, obind, ite_eq_left (by rfl), ed, obind, et2, obind]
    exact es2
  · rw [hs2pt, hdpt, tp1, tp2, fb1, fb2, LS_top _ hv1', LS_top _ hv2']

theorem const_loop_spec (chk : Bool) (bE : F) (hb : bE ≠ 0) (hY : NoY bE) (P L : Pt bE) (pre_a pre_l : List Ge)
    (hta : CTab bE P pre_a) (htl : CTab bE L pre_l) (v1 v2 : Sc) (hv1 : sval v1 < N) (hv2 : sval v2 < N) :
    ∀ k r, k ≤ 25 → GejOK r → JOn bE r → toPtJ bE r = LS (sval v1) k • P + LS (sval v2) k • L →
      ∃ r', const_loop chk pre_a pre_l v1 v2 k r = some r' ∧ GejOK r' ∧ JOn bE r' ∧
        toPtJ bE r' = LS (sval v1) 0 • P + LS (sval v2) 0 • L := by
  intro k
  induction k with
  | zero => intro r _ hr hon hpt; exact ⟨r, rfl, hr, hon, hpt⟩
  | succ k ih =>
    intro r hk hr hon hpt
    obtain ⟨s, es, hs, hson, hspt⟩ := const_step_spec chk bE hb hY P L pre_a pre_l hta htl v1 v2 hv1 hv2 k
      (by omega) r hr hon hpt
    obtain ⟨r', e', h'⟩ := ih s (by omega) hs hson hspt
    refine ⟨r', ?_, h'⟩
    rw [const_loop, es, obind]
    exact e'

theorem const_ladder_spec (chk : Bool) (bE : F) (hb : bE ≠ 0) (hY : NoY bE) (P L : Pt bE) (pre_a pre_l : List Ge)
    (hta : CTab bE P pre_a) (htl : CTab bE L pre_l) (v1 v2 : Sc) (hv1 : sval v1 < N) (hv2 : sval v2 < N)
    (hv1' : sval v1 < 2 ^ 130) (hv2' : sval v2 < 2 ^ 130) (r : Gej) :
    ∃ r', const_loop chk pre_a pre_l v1 v2 CGROUPS r = some r' ∧ GejOK r' ∧ JOn bE r' ∧
      toPtJ bE r' = (2 * (sval v1 : ℤ) + 1 - 2 ^ 130) • P + (2 * (sval v2 : ℤ) + 1 - 2 ^ 130) • L := by
  obtain ⟨s, es, hs, hson, hspt⟩ := const_first_spec chk bE hb P L pre_a pre_l hta htl v1 v2 hv1 hv2 hv1' hv2' r
  obtain ⟨r', e', hr', hon', hpt'⟩ := const_loop_spec chk bE hb hY P L pre_a pre_l hta htl v1 v2 hv1 hv2 25 s le_rfl
    hs hson hspt
  refine ⟨r', ?_, hr', hon', by rw [hpt', LS_zero, LS_zero]⟩
  rw [show CGROUPS = 25 + 1 from rfl, const_loop, es, obind]
  exact e'

end MagConst
