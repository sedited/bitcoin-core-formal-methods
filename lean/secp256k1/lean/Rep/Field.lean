import Field
import Spec.Curve

namespace Spec

open Field
open Modinv

def toF (a : Fe) : F := (Field.val a.n : F)

theorem P_eq_p : Field.P = p := by decide

theorem natF_eq {a b : ℕ} : (a : F) = (b : F) ↔ a % Field.P = b % Field.P := by
  rw [P_eq_p]; exact ZMod.natCast_eq_natCast_iff' a b p

theorem natF_zero {a : ℕ} : (a : F) = 0 ↔ a % Field.P = 0 := by
  rw [show (0 : F) = ((0 : ℕ) : F) by simp, natF_eq]; simp

theorem natF_val {a : ℕ} (h : a < Field.P) : (a : F).val = a := by
  rw [ZMod.val_natCast, ← P_eq_p, Nat.mod_eq_of_lt h]

theorem toF_val (a : Fe) : (toF a).val = Field.val a.n % Field.P := by
  rw [toF, ZMod.val_natCast, P_eq_p]

def H0 : Prop := ∀ x : ℕ, x < Field.P → (vstate (-1) (Field.P : Int) (x : Int) 724).g = 0

def H0c : Prop := ∀ x : ℕ, x < Field.P → (hstate (Field.P : Int) (x : Int) 590).g = 0

theorem fe_mul_F (chk : Bool) (a b : Fe) (ha : Valid a) (hb : Valid b) (hma : a.magnitude ≤ 8)
    (hmb : b.magnitude ≤ 8) :
    ∃ r, fe_mul chk a b = some r ∧ Valid r ∧ r.magnitude = 1 ∧ r.normalized = 0 ∧ toF r = toF a * toF b := by
  obtain ⟨r, h1, h2, h3, h4, h5⟩ := fe_mul_spec chk a b ha hb hma hmb
  exact ⟨r, h1, h2, h3, h4, by unfold toF; rw [← Nat.cast_mul, natF_eq]; exact h5⟩

theorem fe_sqr_F (chk : Bool) (a : Fe) (ha : Valid a) (hma : a.magnitude ≤ 8) :
    ∃ r, fe_sqr chk a = some r ∧ Valid r ∧ r.magnitude = 1 ∧ r.normalized = 0 ∧ toF r = toF a ^ 2 := by
  obtain ⟨r, h1, h2, h3, h4, h5⟩ := fe_sqr_spec chk a ha hma
  exact ⟨r, h1, h2, h3, h4, by unfold toF; rw [sq, ← Nat.cast_mul, natF_eq]; exact h5⟩

theorem fe_add_F (chk : Bool) (r a : Fe) (hr : Valid r) (ha : Valid a) (hm : r.magnitude + a.magnitude ≤ 32) :
    ∃ o, fe_add chk r a = some o ∧ Valid o ∧ o.magnitude = r.magnitude + a.magnitude ∧ o.normalized = 0 ∧
      toF o = toF r + toF a := by
  obtain ⟨o, h1, h2, h3, h4, h5⟩ := fe_add_spec chk r a hr ha hm
  exact ⟨o, h1, h2, h3, h4, by unfold toF; rw [h5, Nat.cast_add]⟩

theorem fe_add_int_F (chk : Bool) (r : Fe) (a : Int) (hr : Valid r) (hm : r.magnitude ≤ 31) (ha0 : 0 ≤ a)
    (ha1 : a ≤ 0x7FFF) :
    ∃ o, fe_add_int chk r a = some o ∧ Valid o ∧ o.magnitude = r.magnitude + 1 ∧ o.normalized = 0 ∧
      toF o = toF r + (a.toNat : F) := by
  obtain ⟨o, h1, h2, h3, h4, h5⟩ := fe_add_int_spec chk r a hr hm ha0 ha1
  exact ⟨o, h1, h2, h3, h4, by unfold toF; rw [h5, Nat.cast_add]⟩

theorem fe_mul_int_F (chk : Bool) (r : Fe) (a : Int) (hr : Valid r) (ha0 : 0 ≤ a) (ha1 : a ≤ 32)
    (hm : a * r.magnitude ≤ 32) :
    ∃ o, fe_mul_int_unchecked chk r a = some o ∧ Valid o ∧ o.magnitude = r.magnitude * a ∧ o.normalized = 0 ∧
      toF o = (a.toNat : F) * toF r := by
  obtain ⟨o, h1, h2, h3, h4, h5⟩ := fe_mul_int_spec chk r a hr ha0 ha1 hm
  exact ⟨o, h1, h2, h3, h4, by unfold toF; rw [h5, Nat.cast_mul]⟩

theorem fe_negate_F (chk : Bool) (a : Fe) (m : Int) (ha : Valid a) (hm0 : 0 ≤ m) (hm1 : m ≤ 31)
    (hmag : a.magnitude ≤ m) :
    ∃ o, fe_negate_unchecked chk a m = some o ∧ Valid o ∧ o.magnitude = m + 1 ∧ o.normalized = 0 ∧
      toF o = -toF a := by
  obtain ⟨o, h1, h2, h3, h4, h5⟩ := fe_negate_spec chk a m ha hm0 hm1 hmag
  refine ⟨o, h1, h2, h3, h4, ?_⟩
  unfold toF
  rw [eq_neg_iff_add_eq_zero, ← Nat.cast_add, h5, Nat.cast_mul, P_eq_p, ZMod.natCast_self, mul_zero]

theorem fe_half_F (chk : Bool) (r : Fe) (hr : Valid r) (hm : r.magnitude ≤ 31) :
    ∃ o, fe_half chk r = some o ∧ Valid o ∧ o.magnitude = r.magnitude / 2 + 1 ∧ o.normalized = 0 ∧
      toF o = toF r / 2 := by
  obtain ⟨o, h1, h2, h3, h4, h5⟩ := fe_half_spec chk r hr hm
  refine ⟨o, h1, h2, h3, h4, ?_⟩
  rw [eq_div_iff two_ne]
  unfold toF
  rw [mul_comm, show (2 : F) = ((2 : ℕ) : F) by simp, ← Nat.cast_mul, natF_eq]
  exact h5

theorem fe_normalize_F (chk : Bool) (a : Fe) (ha : Valid a) :
    ∃ r, fe_normalize chk a = some r ∧ Valid r ∧ r.magnitude = 1 ∧ r.normalized = 1 ∧ toF r = toF a ∧
      Field.val r.n = (toF a).val := by
  obtain ⟨r, h1, h2, h3, h4, h5⟩ := fe_normalize_spec chk a ha
  exact ⟨r, h1, h2, h3, h4, by unfold toF; rw [h5, natF_eq, Nat.mod_mod], by rw [h5, toF_val]⟩

theorem fe_normalize_var_F (chk : Bool) (a : Fe) (ha : Valid a) :
    ∃ r, fe_normalize_var chk a = some r ∧ Valid r ∧ r.magnitude = 1 ∧ r.normalized = 1 ∧ toF r = toF a ∧
      Field.val r.n = (toF a).val := by
  obtain ⟨r, h1, h2, h3, h4, h5⟩ := fe_normalize_var_spec chk a ha
  exact ⟨r, h1, h2, h3, h4, by unfold toF; rw [h5, natF_eq, Nat.mod_mod], by rw [h5, toF_val]⟩

theorem fe_normalize_weak_F (chk : Bool) (a : Fe) (ha : Valid a) :
    ∃ r, fe_normalize_weak chk a = some r ∧ Valid r ∧ r.magnitude = 1 ∧ r.normalized = a.normalized ∧
      toF r = toF a := by
  obtain ⟨r, h1, h2, h3, h4, h5⟩ := fe_normalize_weak_spec chk a ha
  exact ⟨r, h1, h2, h3, h4, by unfold toF; rw [natF_eq]; exact h5⟩

theorem fe_normalizes_to_zero_F (chk : Bool) (a : Fe) (ha : Valid a) :
    fe_normalizes_to_zero chk a = some (decide (toF a = 0)) := by
  rw [fe_normalizes_to_zero_spec chk a ha]
  simp only [toF, natF_zero]

theorem fe_normalizes_to_zero_var_F (chk : Bool) (a : Fe) (ha : Valid a) :
    fe_normalizes_to_zero_var chk a = some (decide (toF a = 0)) := by
  rw [fe_normalizes_to_zero_var_spec chk a ha]
  simp only [toF, natF_zero]

theorem fe_set_int_F (chk : Bool) (a : Int) (h0 : 0 ≤ a) (h1 : a ≤ 0x7FFF) :
    ∃ r, fe_set_int chk a = some r ∧ Valid r ∧ r.normalized = 1 ∧ r.magnitude = (if a = 0 then 0 else 1) ∧
      toF r = (a.toNat : F) ∧ Field.val r.n = a.toNat := by
  obtain ⟨r, h1', h2, h3, h4, h5⟩ := fe_set_int_spec chk a h0 h1
  exact ⟨r, h1', h2, h3, h4, by unfold toF; rw [h5], h5⟩

theorem fe_is_zero_F (chk : Bool) (a : Fe) (ha : Valid a) (hn : a.normalized = 1) :
    fe_is_zero chk a = some (decide (toF a = 0)) := by
  rw [fe_is_zero_spec chk a ha hn]
  simp only [toF, natF_zero]

theorem fe_is_odd_F (chk : Bool) (a : Fe) (ha : Valid a) (hn : a.normalized = 1) :
    ∃ o, fe_is_odd chk a = some o ∧ o.toNat = (toF a).val % 2 := by
  obtain ⟨o, h1, h2⟩ := fe_is_odd_spec chk a ha hn
  exact ⟨o, h1, by rw [h2, toF_val]⟩

theorem fe_equal_F (chk : Bool) (a b : Fe) (ha : Valid a) (hb : Valid b) (hma : a.magnitude ≤ 1)
    (hmb : b.magnitude ≤ 30) : fe_equal chk a b = some (decide (toF a = toF b)) := by
  rw [fe_equal_spec chk a b ha hb hma hmb]
  simp only [toF, natF_eq]

theorem fe_cmp_var_F (chk : Bool) (a b : Fe) (ha : Valid a) (hb : Valid b) (hna : a.normalized = 1)
    (hnb : b.normalized = 1) :
    fe_cmp_var chk a b = some (if (toF a).val > (toF b).val then 1 else if (toF a).val < (toF b).val then -1 else 0) := by
  obtain ⟨-, -, -, -, -, va⟩ := norm_limbs a ha hna
  obtain ⟨-, -, -, -, -, vb⟩ := norm_limbs b hb hnb
  rw [fe_cmp_var_spec chk a b ha hb hna hnb, toF_val, toF_val, Nat.mod_eq_of_lt va, Nat.mod_eq_of_lt vb]

theorem fe_inv_F (chk : Bool) (x : Fe) (hx : Valid x) (h0 : H0c) (hz : toF x ≠ 0) :
    ∃ r, fe_inv chk x = some r ∧ Valid r ∧ r.normalized = 1 ∧ r.magnitude = (if x.magnitude > 0 then 1 else 0) ∧
      toF r = (toF x)⁻¹ := by
  obtain ⟨r, h1, h2, h3, h4, h5, h6⟩ := fe_inv_spec chk x hx (h0 _ (Nat.mod_lt _ (by decide)))
  refine ⟨r, h1, h2, h3, h4, ?_⟩
  apply eq_inv_of_mul_eq_one_left
  have hz' : ¬ Field.val x.n % Field.P = 0 := fun e => hz (natF_zero.mpr e)
  rw [ite_eq_right hz'] at h6
  unfold toF
  rw [← Nat.cast_mul, show (1 : F) = ((1 : ℕ) : F) by simp, natF_eq]
  exact h6

theorem fe_inv_var_F (chk : Bool) (fuel : ℕ) (hfuel : 12 ≤ fuel) (x : Fe) (hx : Valid x) (h0 : H0) (hz : toF x ≠ 0) :
    ∃ r, fe_inv_var chk fuel x = some r ∧ Valid r ∧ r.normalized = 1 ∧
      r.magnitude = (if x.magnitude > 0 then 1 else 0) ∧ toF r = (toF x)⁻¹ := by
  obtain ⟨r, h1, h2, h3, h4, h5, h6⟩ := fe_inv_var_spec chk fuel hfuel x hx (h0 _ (Nat.mod_lt _ (by decide)))
  refine ⟨r, h1, h2, h3, h4, ?_⟩
  apply eq_inv_of_mul_eq_one_left
  have hz' : ¬ Field.val x.n % Field.P = 0 := fun e => hz (natF_zero.mpr e)
  rw [ite_eq_right hz'] at h6
  unfold toF
  rw [← Nat.cast_mul, show (1 : F) = ((1 : ℕ) : F) by simp, natF_eq]
  exact h6

theorem isSq_iff (a : ℕ) : IsSq a ↔ IsSquare (a : F) := by
  constructor
  · rintro ⟨y, hy⟩
    exact ⟨y, by rw [← Nat.cast_mul, natF_eq, hy]⟩
  · rintro ⟨y, hy⟩
    refine ⟨y.val, ?_⟩
    have : ((y.val * y.val : ℕ) : F) = (a : F) := by rw [Nat.cast_mul, ZMod.natCast_val, ZMod.cast_id', id, hy]
    exact natF_eq.mp this

theorem fe_sqrt_F (chk : Bool) (a : Fe) (ha : Valid a) (hm : a.magnitude ≤ 8) :
    ∃ r ret, fe_sqrt chk a = some (r, ret) ∧ Valid r ∧ r.magnitude = 1 ∧ r.normalized = 0 ∧
      (ret = true ↔ IsSquare (toF a)) ∧ (ret = true → toF r ^ 2 = toF a) := by
  obtain ⟨r, ret, h1, h2, h3, h4, h5, h6, -, -⟩ := fe_sqrt_spec chk a ha hm
  refine ⟨r, ret, h1, h2, h3, h4, by rw [h5, isSq_iff]; rfl, fun h => ?_⟩
  unfold toF
  rw [sq, ← Nat.cast_mul, natF_eq]
  exact h6 h

theorem fe_is_square_var_F (x : Fe) (hx : Valid x) (b : Bool) (h : fe_is_square_var true x = some b) :
    b = true ↔ IsSquare (toF x) := by
  rw [fe_is_square_var_verify x hx b h, isSq_iff]
  rfl

theorem fe_cmov_F (chk : Bool) (r a : Fe) (flag : Int) (hr : Valid r) (ha : Valid a) (hf : flag = 0 ∨ flag = 1) :
    ∃ o, fe_cmov chk r a flag = some o ∧ Valid o ∧ toF o = (if flag = 1 then toF a else toF r) := by
  obtain ⟨o, h1, h2, h3, -⟩ := fe_cmov_spec chk r a flag hr ha hf
  refine ⟨o, h1, h2, ?_⟩
  unfold toF
  rw [h3]
  split <;> rfl

theorem fe_set_b32_limit_F (chk : Bool) (r : Fe) (a : Nat → UInt8) :
    ∃ o ok, fe_set_b32_limit chk r a = some (o, ok) ∧ ok = decide (b32 a < Field.P) ∧
      (ok = true → Valid o ∧ o.magnitude = 1 ∧ o.normalized = 1 ∧ toF o = (b32 a : F) ∧ (toF o).val = b32 a) := by
  obtain ⟨o, ok, h1, h2, -, h4, -⟩ := fe_set_b32_limit_spec chk r a
  refine ⟨o, ok, h1, h2, fun hok => ?_⟩
  obtain ⟨v, m, nn, e⟩ := h4 hok
  have hlt : b32 a < Field.P := by rw [h2] at hok; simpa using hok
  exact ⟨v, m, nn, by unfold toF; rw [e], by rw [toF_val, e, Nat.mod_eq_of_lt hlt]⟩

theorem fe_set_b32_mod_F (chk : Bool) (a : Nat → UInt8) :
    ∃ r, fe_set_b32_mod chk a = some r ∧ Valid r ∧ r.magnitude = 1 ∧ r.normalized = 0 ∧ toF r = (b32 a : F) := by
  obtain ⟨r, h1, h2, h3, h4, h5⟩ := fe_set_b32_mod_spec chk a
  exact ⟨r, h1, h2, h3, h4, by unfold toF; rw [h5]⟩

theorem fe_get_b32_F (chk : Bool) (a : Fe) (ha : Valid a) (hn : a.normalized = 1) :
    ∃ l, fe_get_b32 chk a = some l ∧ l.length = 32 ∧ bval l = (toF a).val := by
  obtain ⟨l, h1, h2, h3, h4⟩ := fe_get_b32_spec chk a ha hn
  exact ⟨l, h1, h2, by rw [h3, toF_val, Nat.mod_eq_of_lt h4]⟩

theorem fe_to_storage_F (chk : Bool) (a : Fe) (ha : Valid a) (hn : a.normalized = 1) :
    ∃ s, fe_to_storage chk a = some s ∧ stv s = (toF a).val := by
  obtain ⟨s, h1, h2, h3, -⟩ := fe_to_storage_spec chk a ha hn
  exact ⟨s, h1, by rw [toF_val, ← h2, Nat.mod_eq_of_lt h3]⟩

theorem fe_from_storage_F (chk : Bool) (s : St) (h : stv s < Field.P) :
    ∃ r, fe_from_storage chk s = some r ∧ Valid r ∧ r.magnitude = 1 ∧ r.normalized = 1 ∧ toF r = (stv s : F) ∧
      (toF r).val = stv s := by
  obtain ⟨r, h1, h2, h3, h4, h5⟩ := fe_from_storage_spec chk s h
  exact ⟨r, h1, h2, h3, h4, by unfold toF; rw [h5], by rw [toF_val, h5, Nat.mod_eq_of_lt h]⟩

end Spec
