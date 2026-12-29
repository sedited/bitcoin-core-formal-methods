import Field.Norm

namespace Field

def bv (a : Nat → UInt8) : Nat → Nat
  | 0 => 0
  | k + 1 => bv a k * 256 + (a k).toNat

def b32 (a : Nat → UInt8) : Nat := bv a 32

def bval (l : List UInt8) : Nat := l.foldl (fun acc b => acc * 256 + b.toNat) 0

theorem land15 (x : Nat) : x &&& 15 = x % 16 := Nat.and_two_pow_sub_one_eq_mod x 4

theorem u8_lt (x : UInt8) : x.toNat < 256 := x.toNat_lt

macro "bsimp" : tactic => `(tactic| simp only [UInt64.toNat_or, UInt64.toNat_shiftLeft, UInt64.toNat_shiftRight,
  UInt8.toNat_toUInt64, UInt8.toNat_and, UInt8.toNat_shiftRight, UInt64.toNat_ofNat, UInt8.toNat_ofNat, Nat.reducePow, Nat.reduceMod,
  Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, land15])

theorem impl_set_b32_mod_spec (a : Nat → UInt8) :
    val (impl_set_b32_mod a) = b32 a ∧ (impl_set_b32_mod a).n0.toNat < 2 ^ 52 ∧ (impl_set_b32_mod a).n1.toNat < 2 ^ 52 ∧
      (impl_set_b32_mod a).n2.toNat < 2 ^ 52 ∧ (impl_set_b32_mod a).n3.toNat < 2 ^ 52 ∧
      (impl_set_b32_mod a).n4.toNat < 2 ^ 48 := by
  have := u8_lt (a 0); have := u8_lt (a 1); have := u8_lt (a 2); have := u8_lt (a 3); have := u8_lt (a 4)
  have := u8_lt (a 5); have := u8_lt (a 6); have := u8_lt (a 7); have := u8_lt (a 8); have := u8_lt (a 9)
  have := u8_lt (a 10); have := u8_lt (a 11); have := u8_lt (a 12); have := u8_lt (a 13); have := u8_lt (a 14)
  have := u8_lt (a 15); have := u8_lt (a 16); have := u8_lt (a 17); have := u8_lt (a 18); have := u8_lt (a 19)
  have := u8_lt (a 20); have := u8_lt (a 21); have := u8_lt (a 22); have := u8_lt (a 23); have := u8_lt (a 24)
  have := u8_lt (a 25); have := u8_lt (a 26); have := u8_lt (a 27); have := u8_lt (a 28); have := u8_lt (a 29)
  have := u8_lt (a 30); have := u8_lt (a 31)
  simp only [impl_set_b32_mod, val, b32, bv]
  bsimp
  simp (disch := omega) only [Nat.mod_eq_of_lt]
  simp (disch := omega) only [or_low 4, or_low 8, or_low 12, or_low 16, or_low 20, or_low 24, or_low 28, or_low 32,
    or_low 36, or_low 40, or_low 44, or_low 48]
  omega

theorem limit_flag (q : L5) (b0 : q.n0.toNat < 2 ^ 52) (b1 : q.n1.toNat < 2 ^ 52) (b2 : q.n2.toNat < 2 ^ 52)
    (b3 : q.n3.toNat < 2 ^ 52) (b4 : q.n4.toNat < 2 ^ 48) :
    (!(q.n4 == 0x0FFFFFFFFFFFF && (q.n3 &&& q.n2 &&& q.n1) == 0xFFFFFFFFFFFFF && decide (q.n0 ≥ 0xFFFFEFFFFFC2F))) =
      decide (val q < P) := by
  have e3 := land3 b3 b2 b1
  simp only [u64_beq, u64_le, UInt64.toNat_and, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod] at *
  rw [Bool.eq_iff_iff]
  simp only [Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not, decide_eq_true_eq, e3]
  simp only [val, P]
  omega

theorem impl_set_b32_limit_spec (a : Nat → UInt8) :
    (impl_set_b32_limit a).1 = impl_set_b32_mod a ∧ (impl_set_b32_limit a).2 = decide (b32 a < P) := by
  obtain ⟨hv, b0, b1, b2, b3, b4⟩ := impl_set_b32_mod_spec a
  refine ⟨rfl, ?_⟩
  simp only [impl_set_b32_limit]
  rw [limit_flag _ b0 b1 b2 b3 b4, hv]

theorem fold_be64 (c : Nat) (w : UInt64) :
    (write_be64 w).foldl (fun acc b => acc * 256 + b.toNat) c = c * 2 ^ 64 + w.toNat := by
  have := w.toNat_lt
  simp only [write_be64, List.foldl, UInt64.toNat_toUInt8, UInt64.toNat_shiftRight, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod,
    Nat.shiftRight_eq_div_pow]
  omega

theorem impl_get_b32_spec (a : L5) (b0 : a.n0.toNat < 2 ^ 52) (b1 : a.n1.toNat < 2 ^ 52) (b2 : a.n2.toNat < 2 ^ 52)
    (b3 : a.n3.toNat < 2 ^ 52) (b4 : a.n4.toNat < 2 ^ 48) :
    (impl_get_b32 a).length = 32 ∧ bval (impl_get_b32 a) = val a := by
  refine ⟨rfl, ?_⟩
  simp only [bval, impl_get_b32, List.foldl_append, fold_be64]
  have w1 : ((a.n4 <<< 16) ||| (a.n3 >>> 36)).toNat = a.n4.toNat * 2 ^ 16 + a.n3.toNat / 2 ^ 36 := by
    bsimp
    rw [Nat.mod_eq_of_lt (by omega), or_disj 16 (by omega) (by omega)]
  have w2 : ((a.n3 <<< 28) ||| (a.n2 >>> 24)).toNat = a.n3.toNat * 2 ^ 28 % 2 ^ 64 + a.n2.toNat / 2 ^ 24 := by
    bsimp
    rw [or_disj 28 (by omega) (by omega)]
  have w3 : ((a.n2 <<< 40) ||| (a.n1 >>> 12)).toNat = a.n2.toNat * 2 ^ 40 % 2 ^ 64 + a.n1.toNat / 2 ^ 12 := by
    bsimp
    rw [or_disj 40 (by omega) (by omega)]
  have w4 : ((a.n1 <<< 52) ||| a.n0).toNat = a.n1.toNat * 2 ^ 52 % 2 ^ 64 + a.n0.toNat := by
    bsimp
    rw [or_disj 52 (by omega) (by omega)]
  rw [w1, w2, w3, w4]
  simp only [val]
  omega

end Field
