import Field.Spec

namespace Field

open Modinv


def pass1 (r : L5) : L5 × UInt64 :=
  let t0 := r.n0
  let t1 := r.n1
  let t2 := r.n2
  let t3 := r.n3
  let t4 := r.n4
  let x := t4 >>> 48
  let t4 := t4 &&& 0x0FFFFFFFFFFFF
  let t0 := t0 + x * 0x1000003D1
  let t1 := t1 + (t0 >>> 52)
  let t0 := t0 &&& 0xFFFFFFFFFFFFF
  let t2 := t2 + (t1 >>> 52)
  let t1 := t1 &&& 0xFFFFFFFFFFFFF
  let m := t1
  let t3 := t3 + (t2 >>> 52)
  let t2 := t2 &&& 0xFFFFFFFFFFFFF
  let m := m &&& t2
  let t4 := t4 + (t3 >>> 52)
  let t3 := t3 &&& 0xFFFFFFFFFFFFF
  let m := m &&& t3
  (⟨t0, t1, t2, t3, t4⟩, m)

structure SmallL5 (q : L5) : Prop where
  b0 : q.n0.toNat < 2 ^ 52
  b1 : q.n1.toNat < 2 ^ 52
  b2 : q.n2.toNat < 2 ^ 52
  b3 : q.n3.toNat < 2 ^ 52
  b4 : q.n4.toNat < 2 ^ 48 + 2 ^ 12

theorem pass1_spec (r : L5) (h0 : r.n0.toNat < 2 ^ 63) (h1 : r.n1.toNat < 2 ^ 63) (h2 : r.n2.toNat < 2 ^ 63)
    (h3 : r.n3.toNat < 2 ^ 63) :
    SmallL5 (pass1 r).1 ∧ val (pass1 r).1 + P * (r.n4.toNat / 2 ^ 48) = val r ∧
      (pass1 r).2 = (pass1 r).1.n1 &&& (pass1 r).1.n2 &&& (pass1 r).1.n3 := by
  obtain ⟨n0, n1, n2, n3, n4⟩ := r
  simp only at h0 h1 h2 h3
  have hn4 := n4.toNat_lt
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, rfl⟩ <;> simp only [pass1, val, P] <;> msimp <;> wsimp <;> omega

theorem land3 {a b c : Nat} (ha : a < 2 ^ 52) (hb : b < 2 ^ 52) (hc : c < 2 ^ 52) :
    (a &&& b &&& c = 4503599627370495) ↔ (a = 4503599627370495 ∧ b = 4503599627370495 ∧ c = 4503599627370495) := by
  have e := land_eq_m (land_lt (b := b) ha) hc
  have e2 := land_eq_m ha hb
  simp only [Nat.reducePow, Nat.reduceSub] at e e2
  rw [e, e2, and_assoc]

theorem b2u_and (a b : Bool) : b2u a &&& b2u b = b2u (a && b) := by cases a <;> cases b <;> rfl

theorem b2u_or (a b : Bool) : b2u a ||| b2u b = b2u (a || b) := by cases a <;> cases b <;> rfl

theorem shr48 (t : UInt64) (h : t.toNat < 2 ^ 49) : t >>> 48 = b2u (decide (2 ^ 48 ≤ t.toNat)) := by
  apply UInt64.toNat_inj.mp
  rw [b2u_toNat, UInt64.toNat_shiftRight]
  simp only [UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod, Nat.shiftRight_eq_div_pow]
  split <;> rename_i hh <;> simp only [decide_eq_true_eq] at hh <;> omega

theorem flag_spec (q : L5) (hq : SmallL5 q) (h4 : q.n4.toNat < 2 ^ 49) :
    ((q.n4 >>> 48) ||| (b2u (q.n4 == 0x0FFFFFFFFFFFF) &&& b2u ((q.n1 &&& q.n2 &&& q.n3) == 0xFFFFFFFFFFFFF) &&&
      b2u (decide (q.n0 ≥ 0xFFFFEFFFFFC2F)))) = b2u (decide (P ≤ val q)) := by
  obtain ⟨b0, b1, b2, b3, b4⟩ := hq
  rw [shr48 _ h4, b2u_and, b2u_and, b2u_or]
  congr 1
  have e3 := land3 b1 b2 b3
  simp only [u64_beq, u64_le, UInt64.toNat_and, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod] at *
  rw [Bool.eq_iff_iff]
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, e3]
  simp only [val, P]
  omega

def norm2 (chk : Bool) (q : L5) (m : UInt64) : Option L5 := do
  let t0 := q.n0
  let t1 := q.n1
  let t2 := q.n2
  let t3 := q.n3
  let t4 := q.n4
  vcheck chk (t4 >>> 49 == 0)
  let x := (t4 >>> 48) ||| (b2u (t4 == 0x0FFFFFFFFFFFF) &&& b2u (m == 0xFFFFFFFFFFFFF) &&& b2u (t0 ≥ 0xFFFFEFFFFFC2F))
  let t0 := t0 + x * 0x1000003D1
  let t1 := t1 + (t0 >>> 52)
  let t0 := t0 &&& 0xFFFFFFFFFFFFF
  let t2 := t2 + (t1 >>> 52)
  let t1 := t1 &&& 0xFFFFFFFFFFFFF
  let t3 := t3 + (t2 >>> 52)
  let t2 := t2 &&& 0xFFFFFFFFFFFFF
  let t4 := t4 + (t3 >>> 52)
  let t3 := t3 &&& 0xFFFFFFFFFFFFF
  vcheck chk (t4 >>> 48 == x)
  let t4 := t4 &&& 0x0FFFFFFFFFFFF
  pure ⟨t0, t1, t2, t3, t4⟩

theorem normalize_split (chk : Bool) (r : L5) : impl_normalize chk r = norm2 chk (pass1 r).1 (pass1 r).2 := rfl

theorem shr49 (t : UInt64) (h : t.toNat < 2 ^ 49) : (t >>> 49 == 0) = true := by
  rw [u64_beq, UInt64.toNat_shiftRight]
  simp only [UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod, Nat.shiftRight_eq_div_pow, decide_eq_true_eq]
  omega

theorem P_lt : P < 2 ^ 256 := by decide

theorem mod_hi (x : Nat) (h1 : P ≤ x) (h2 : x < 2 * P) : x % P = x - P := by
  rw [Nat.mod_eq_sub_mod h1, Nat.mod_eq_of_lt (by omega)]

theorem qval_lt (q : L5) (b0 : q.n0.toNat < 2 ^ 52) (b1 : q.n1.toNat < 2 ^ 52) (b2 : q.n2.toNat < 2 ^ 52)
    (b3 : q.n3.toNat < 2 ^ 52) (b4 : q.n4.toNat < 2 ^ 48 + 2 ^ 12) : val q < 2 * P := by
  simp only [val, P]; omega

theorem impl_normalize_spec (chk : Bool) (r : L5) (h0 : r.n0.toNat < 2 ^ 63) (h1 : r.n1.toNat < 2 ^ 63)
    (h2 : r.n2.toNat < 2 ^ 63) (h3 : r.n3.toNat < 2 ^ 63) :
    ∃ o, impl_normalize chk r = some o ∧ val o = val r % P ∧ o.n0.toNat < 2 ^ 52 ∧ o.n1.toNat < 2 ^ 52 ∧
      o.n2.toNat < 2 ^ 52 ∧ o.n3.toNat < 2 ^ 52 ∧ o.n4.toNat < 2 ^ 48 := by
  obtain ⟨hs, hv, hm⟩ := pass1_spec r h0 h1 h2 h3
  rw [normalize_split, hm]
  generalize (pass1 r).1 = q at hs hv
  have h4 : q.n4.toNat < 2 ^ 49 := by have := hs.b4; omega
  have hn4 := r.n4.toNat_lt
  simp only [norm2]
  rw [vbind _ (shr49 _ h4), flag_spec q hs h4]
  obtain ⟨b0, b1, b2, b3, b4⟩ := hs
  obtain ⟨t0, t1, t2, t3, t4⟩ := q
  simp only at b0 b1 b2 b3 b4 h4
  by_cases hp : P ≤ val ⟨t0, t1, t2, t3, t4⟩
  · have hq2 := qval_lt ⟨t0, t1, t2, t3, t4⟩ b0 b1 b2 b3 b4
    simp only [hp, decide_true, b2u, ↓reduceIte]
    rw [vbind _ (by simp only [val, P] at hp; rw [u64_beq]; msimp; wsimp; simp only [decide_eq_true_eq]; omega)]
    refine ⟨_, rfl, ?_⟩
    rw [← hv, Nat.add_mul_mod_self_left, mod_hi _ hp hq2]
    simp only [val, P] at hp ⊢
    msimp
    wsimp
    omega
  · simp only [hp, decide_false, b2u, Bool.false_eq_true, ↓reduceIte]
    rw [vbind _ (by simp only [val, P] at hp; rw [u64_beq]; msimp; wsimp; simp only [decide_eq_true_eq]; omega)]
    refine ⟨_, rfl, ?_⟩
    rw [← hv, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    simp only [val, P] at hp ⊢
    msimp
    wsimp
    omega

theorem normalize_weak_split (chk : Bool) (r : L5) :
    impl_normalize_weak chk r = (do vcheck chk ((pass1 r).1.n4 >>> 49 == 0); pure (pass1 r).1) := rfl

theorem impl_normalize_weak_spec (chk : Bool) (r : L5) (h0 : r.n0.toNat < 2 ^ 63) (h1 : r.n1.toNat < 2 ^ 63)
    (h2 : r.n2.toNat < 2 ^ 63) (h3 : r.n3.toNat < 2 ^ 63) :
    ∃ o, impl_normalize_weak chk r = some o ∧ val o + P * (r.n4.toNat / 2 ^ 48) = val r ∧ SmallL5 o := by
  obtain ⟨hs, hv, -⟩ := pass1_spec r h0 h1 h2 h3
  rw [normalize_weak_split, vbind _ (shr49 _ (by have := hs.b4; omega))]
  exact ⟨_, rfl, hv, hs⟩

def normv2 (chk : Bool) (q : L5) (m : UInt64) : Option L5 := do
  let t0 := q.n0
  let t1 := q.n1
  let t2 := q.n2
  let t3 := q.n3
  let t4 := q.n4
  vcheck chk (t4 >>> 49 == 0)
  let x := (t4 >>> 48) ||| (b2u (t4 == 0x0FFFFFFFFFFFF) &&& b2u (m == 0xFFFFFFFFFFFFF) &&& b2u (t0 ≥ 0xFFFFEFFFFFC2F))
  if x != 0 then do
    let t0 := t0 + 0x1000003D1
    let t1 := t1 + (t0 >>> 52)
    let t0 := t0 &&& 0xFFFFFFFFFFFFF
    let t2 := t2 + (t1 >>> 52)
    let t1 := t1 &&& 0xFFFFFFFFFFFFF
    let t3 := t3 + (t2 >>> 52)
    let t2 := t2 &&& 0xFFFFFFFFFFFFF
    let t4 := t4 + (t3 >>> 52)
    let t3 := t3 &&& 0xFFFFFFFFFFFFF
    vcheck chk (t4 >>> 48 == x)
    let t4 := t4 &&& 0x0FFFFFFFFFFFF
    pure ⟨t0, t1, t2, t3, t4⟩
  else
    pure ⟨t0, t1, t2, t3, t4⟩

theorem normalize_var_split (chk : Bool) (r : L5) : impl_normalize_var chk r = normv2 chk (pass1 r).1 (pass1 r).2 := rfl

theorem one_bne : ((1 : UInt64) != 0) = true := rfl

theorem zero_bne : ((0 : UInt64) != 0) = false := rfl

theorem impl_normalize_var_spec (chk : Bool) (r : L5) (h0 : r.n0.toNat < 2 ^ 63) (h1 : r.n1.toNat < 2 ^ 63)
    (h2 : r.n2.toNat < 2 ^ 63) (h3 : r.n3.toNat < 2 ^ 63) :
    ∃ o, impl_normalize_var chk r = some o ∧ val o = val r % P ∧ o.n0.toNat < 2 ^ 52 ∧ o.n1.toNat < 2 ^ 52 ∧
      o.n2.toNat < 2 ^ 52 ∧ o.n3.toNat < 2 ^ 52 ∧ o.n4.toNat < 2 ^ 48 := by
  obtain ⟨hs, hv, hm⟩ := pass1_spec r h0 h1 h2 h3
  rw [normalize_var_split, hm]
  generalize (pass1 r).1 = q at hs hv
  have h4 : q.n4.toNat < 2 ^ 49 := by have := hs.b4; omega
  have hn4 := r.n4.toNat_lt
  simp only [normv2]
  rw [vbind _ (shr49 _ h4), flag_spec q hs h4]
  obtain ⟨b0, b1, b2, b3, b4⟩ := hs
  obtain ⟨t0, t1, t2, t3, t4⟩ := q
  simp only at b0 b1 b2 b3 b4 h4
  by_cases hp : P ≤ val ⟨t0, t1, t2, t3, t4⟩
  · have hq2 := qval_lt ⟨t0, t1, t2, t3, t4⟩ b0 b1 b2 b3 b4
    simp only [hp, decide_true, b2u, one_bne, ↓reduceIte]
    rw [vbind _ (by simp only [val, P] at hp; rw [u64_beq]; msimp; wsimp; simp only [decide_eq_true_eq]; omega)]
    refine ⟨_, rfl, ?_⟩
    rw [← hv, Nat.add_mul_mod_self_left, mod_hi _ hp hq2]
    simp only [val, P] at hp ⊢
    msimp
    wsimp
    omega
  · simp only [hp, decide_false, b2u, Bool.false_eq_true, zero_bne, ↓reduceIte]
    refine ⟨_, rfl, ?_⟩
    rw [← hv, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    refine ⟨rfl, b0, b1, b2, b3, by simp only [val, P] at hp ⊢; omega⟩

def nz2 (chk : Bool) (q : L5) : Option Bool := do
  vcheck chk (q.n4 >>> 49 == 0)
  pure ((q.n0 ||| q.n1 ||| q.n2 ||| q.n3 ||| q.n4) == 0 ||
    ((q.n0 ^^^ 0x1000003D0) &&& q.n1 &&& q.n2 &&& q.n3 &&& (q.n4 ^^^ 0xF000000000000)) == 0xFFFFFFFFFFFFF)

theorem nz_split (chk : Bool) (r : L5) : impl_normalizes_to_zero chk r = nz2 chk (pass1 r).1 := rfl

theorem nzv_split (chk : Bool) (r : L5) : impl_normalizes_to_zero_var chk r =
    (if (pass1 r).1.n0 != 0 && ((pass1 r).1.n0 ^^^ 0x1000003D0) != 0xFFFFFFFFFFFFF then pure false
      else nz2 chk (pass1 r).1) := rfl

theorem xor_eq_iff (t c d : Nat) : t ^^^ c = d ↔ t = d ^^^ c := by
  constructor
  · intro h; subst h; rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
  · intro h; subst h; rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]

theorem zflag (q : L5) (hq : SmallL5 q) (h4 : q.n4.toNat < 2 ^ 49) :
    ((q.n0 ||| q.n1 ||| q.n2 ||| q.n3 ||| q.n4) == 0 ||
      ((q.n0 ^^^ 0x1000003D0) &&& q.n1 &&& q.n2 &&& q.n3 &&& (q.n4 ^^^ 0xF000000000000)) == 0xFFFFFFFFFFFFF) =
    decide (val q = 0 ∨ val q = P) := by
  obtain ⟨b0, b1, b2, b3, b4⟩ := hq
  have x0 : q.n0.toNat ^^^ 4294968272 < 2 ^ 52 := Nat.xor_lt_two_pow b0 (by decide)
  have x4 : q.n4.toNat ^^^ 4222124650659840 < 2 ^ 52 := Nat.xor_lt_two_pow (by omega) (by decide)
  have e1 := land_eq_m (land_lt (b := q.n3.toNat) (land_lt (b := q.n2.toNat) (land_lt (b := q.n1.toNat) x0))) x4
  have e2 := land_eq_m (land_lt (b := q.n2.toNat) (land_lt (b := q.n1.toNat) x0)) b3
  have e3 := land_eq_m (land_lt (b := q.n1.toNat) x0) b2
  have e4 := land_eq_m x0 b1
  simp only [Nat.reducePow, Nat.reduceSub] at e1 e2 e3 e4
  simp only [u64_beq, UInt64.toNat_or, UInt64.toNat_and, UInt64.toNat_xor, UInt64.toNat_ofNat, Nat.reducePow,
    Nat.reduceMod, Nat.or_eq_zero_iff, e1, e2, e3, e4, xor_eq_iff, Nat.reduceXor]
  rw [Bool.eq_iff_iff]
  simp only [Bool.or_eq_true, decide_eq_true_eq]
  simp only [val, P]
  omega

theorem mod2_zero (x : Nat) (h : x < 2 * P) : (x % P = 0) ↔ (x = 0 ∨ x = P) := by
  constructor
  · intro h0
    by_cases hp : P ≤ x
    · rw [mod_hi x hp h] at h0; omega
    · rw [Nat.mod_eq_of_lt (by omega)] at h0; omega
  · rintro (h0 | h0)
    · rw [h0]; rfl
    · rw [h0, Nat.mod_self]

theorem impl_normalizes_to_zero_spec (chk : Bool) (r : L5) (h0 : r.n0.toNat < 2 ^ 63) (h1 : r.n1.toNat < 2 ^ 63)
    (h2 : r.n2.toNat < 2 ^ 63) (h3 : r.n3.toNat < 2 ^ 63) :
    impl_normalizes_to_zero chk r = some (decide (val r % P = 0)) := by
  obtain ⟨hs, hv, -⟩ := pass1_spec r h0 h1 h2 h3
  have h4 : (pass1 r).1.n4.toNat < 2 ^ 49 := by have := hs.b4; omega
  rw [nz_split, nz2, vbind _ (shr49 _ h4), zflag _ hs h4]
  have hq2 := qval_lt _ hs.b0 hs.b1 hs.b2 hs.b3 hs.b4
  simp only [← hv, Nat.add_mul_mod_self_left, mod2_zero _ hq2]
  rfl

theorem impl_normalizes_to_zero_var_spec (chk : Bool) (r : L5) (h0 : r.n0.toNat < 2 ^ 63)
    (h1 : r.n1.toNat < 2 ^ 63) (h2 : r.n2.toNat < 2 ^ 63) (h3 : r.n3.toNat < 2 ^ 63) :
    impl_normalizes_to_zero_var chk r = some (decide (val r % P = 0)) := by
  rw [nzv_split]
  split
  · rename_i hc
    obtain ⟨hs, hv, -⟩ := pass1_spec r h0 h1 h2 h3
    have := hs.b0; have := hs.b1; have := hs.b2; have := hs.b3; have := hs.b4
    have hn4 := r.n4.toNat_lt
    have hq2 := qval_lt _ hs.b0 hs.b1 hs.b2 hs.b3 hs.b4
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, ← UInt64.toNat_inj, UInt64.toNat_xor, UInt64.toNat_ofNat,
      Nat.reducePow, Nat.reduceMod, xor_eq_iff, Nat.reduceXor] at hc
    simp only [← hv, Nat.add_mul_mod_self_left, mod2_zero _ hq2]
    simp only [pure, Option.some.injEq]
    apply Eq.symm
    simp only [decide_eq_false_iff_not]
    simp only [val, P]
    omega
  · rw [← nz_split]
    exact impl_normalizes_to_zero_spec chk r h0 h1 h2 h3

end Field
