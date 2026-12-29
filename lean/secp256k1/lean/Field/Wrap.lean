import Field.Ops
import Field.Bytes
import Field.Sqr

namespace Field

open Modinv

theorem vm_ok (chk : Bool) (a : Fe) (m : Int) (h0 : 0 ≤ m) (h1 : m ≤ 32) (h : a.magnitude ≤ m) :
    verify_magnitude chk a m = some () := by
  simp only [verify_magnitude]
  rw [vbind _ (decide_eq_true (by omega)), vbind _ (decide_eq_true (by omega))]
  exact vcheck_ok (decide_eq_true h)

theorem int_bne_zero : ((0 : Int) != 0) = false := rfl

theorem int_bne_one : ((1 : Int) != 0) = true := rfl

theorem impl_verify_ok (chk : Bool) (a : Fe) (h : Valid a) : impl_verify chk a = some () := by
  obtain ⟨⟨hm0, hm1⟩, hn, hnm, ⟨l0, l1, l2, l3, l4⟩, hnorm⟩ := h
  obtain ⟨⟨n0, n1, n2, n3, n4⟩, mag, nrm⟩ := a
  simp only at *
  rcases hn with rfl | rfl
  · have e : (UInt64.ofInt (2 * mag)).toNat = 2 * mag.toNat := by rw [ofInt_toNat (by omega) (by omega)]; omega
    simp only [impl_verify, int_bne_zero, Bool.false_eq_true, ↓reduceIte]
    simp only [u64_le, UInt64.toNat_mul, e, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
    rw [vbind _ (decide_eq_true (by omega)), vbind _ (decide_eq_true (by omega)), vbind _ (decide_eq_true (by omega)),
      vbind _ (decide_eq_true (by omega)), vbind _ (decide_eq_true (by omega))]
    rfl
  · obtain ⟨b0, b1, b2, b3, hv⟩ := hnorm rfl
    simp only [val, P] at b0 b1 b2 b3 hv
    simp only [impl_verify, int_bne_one, ↓reduceIte]
    have e : (UInt64.ofInt 1).toNat = 1 := rfl
    simp only [u64_le, UInt64.toNat_mul, e, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
    rw [vbind _ (decide_eq_true (by omega)), vbind _ (decide_eq_true (by omega)), vbind _ (decide_eq_true (by omega)),
      vbind _ (decide_eq_true (by omega)), vbind _ (decide_eq_true (by omega))]
    split
    · rename_i hc
      have e3 := land3 b3 b2 b1
      simp only [Bool.and_eq_true, u64_beq, UInt64.toNat_and, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod, decide_eq_true_eq,
        e3] at hc
      exact vcheck_ok (by simp only [u64_lt, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod, decide_eq_true_eq]; omega)
    · rfl

theorem fe_verify_ok (chk : Bool) (a : Fe) (h : Valid a) : fe_verify chk a = some () := by
  have hv := impl_verify_ok chk a h
  obtain ⟨⟨hm0, hm1⟩, hn, hnm, -, -⟩ := h
  simp only [fe_verify]
  rw [vm_ok chk a 32 (by decide) (by decide) hm1, obind]
  rw [vbind _ (by rcases hn with h | h <;> simp [h])]
  rcases hn with h | h
  · simp only [h, int_bne_zero, Bool.false_eq_true, ↓reduceIte]
    exact hv
  · simp only [h, int_bne_one, ↓reduceIte]
    rw [vm_ok chk a 1 (by decide) (by decide) (hnm h), obind]
    exact hv

theorem mag_bound (a : Fe) (h : Valid a) : a.n.n0.toNat < 2 ^ 63 ∧ a.n.n1.toNat < 2 ^ 63 ∧ a.n.n2.toNat < 2 ^ 63 ∧
    a.n.n3.toNat < 2 ^ 63 := by
  obtain ⟨⟨hm0, hm1⟩, -, -, ⟨l0, l1, l2, l3, l4⟩, -⟩ := h
  omega

theorem valid_out (o : L5) (m : Nat) (hm : m ≤ 32) (h : MagOK m o) : Valid ⟨o, m, 0⟩ := by
  refine ⟨⟨?_, ?_⟩, Or.inl rfl, ?_, ?_, ?_⟩
  · show (0 : Int) ≤ (m : Int); omega
  · show (m : Int) ≤ 32; omega
  · intro h; exact absurd h (by simp)
  · show MagOK (m : Int).toNat o; simpa using h
  · intro h; exact absurd h (by simp)

theorem valid_norm (o : L5) (b0 : o.n0.toNat < 2 ^ 52) (b1 : o.n1.toNat < 2 ^ 52) (b2 : o.n2.toNat < 2 ^ 52)
    (b3 : o.n3.toNat < 2 ^ 52) (hv : val o < P) : Valid ⟨o, 1, 1⟩ := by
  have b4 : o.n4.toNat < 2 ^ 48 := by simp only [val, P] at hv; omega
  exact ⟨⟨by simp, by simp⟩, Or.inr rfl, fun _ => by simp,
    by simp only [MagOK, Int.toNat_one]; omega, fun _ => ⟨b0, b1, b2, b3, hv⟩⟩

theorem P_pos : 0 < P := by decide

theorem fe_normalize_spec (chk : Bool) (a : Fe) (ha : Valid a) :
    ∃ r, fe_normalize chk a = some r ∧ Valid r ∧ r.magnitude = 1 ∧ r.normalized = 1 ∧ val r.n = val a.n % P := by
  obtain ⟨h0, h1, h2, h3⟩ := mag_bound a ha
  obtain ⟨o, ho, hv, b0, b1, b2, b3, b4⟩ := impl_normalize_spec chk a.n h0 h1 h2 h3
  have hr := valid_norm o b0 b1 b2 b3 (by rw [hv]; exact Nat.mod_lt _ P_pos)
  simp only [fe_normalize]
  rw [fe_verify_ok chk a ha, obind, ho, obind, fe_verify_ok chk _ hr]
  exact ⟨_, rfl, hr, rfl, rfl, hv⟩

theorem fe_normalize_var_spec (chk : Bool) (a : Fe) (ha : Valid a) :
    ∃ r, fe_normalize_var chk a = some r ∧ Valid r ∧ r.magnitude = 1 ∧ r.normalized = 1 ∧ val r.n = val a.n % P := by
  obtain ⟨h0, h1, h2, h3⟩ := mag_bound a ha
  obtain ⟨o, ho, hv, b0, b1, b2, b3, b4⟩ := impl_normalize_var_spec chk a.n h0 h1 h2 h3
  have hr := valid_norm o b0 b1 b2 b3 (by rw [hv]; exact Nat.mod_lt _ P_pos)
  simp only [fe_normalize_var]
  rw [fe_verify_ok chk a ha, obind, ho, obind, fe_verify_ok chk _ hr]
  exact ⟨_, rfl, hr, rfl, rfl, hv⟩

theorem fe_normalize_weak_spec (chk : Bool) (a : Fe) (ha : Valid a) :
    ∃ r, fe_normalize_weak chk a = some r ∧ Valid r ∧ r.magnitude = 1 ∧ r.normalized = a.normalized ∧
      val r.n % P = val a.n % P := by
  obtain ⟨h0, h1, h2, h3⟩ := mag_bound a ha
  obtain ⟨o, ho, hv, ⟨b0, b1, b2, b3, b4⟩⟩ := impl_normalize_weak_spec chk a.n h0 h1 h2 h3
  have hr : Valid ⟨o, 1, a.normalized⟩ := by
    obtain ⟨-, hn, -, -, hnorm⟩ := ha
    refine ⟨⟨by simp, by simp⟩, hn, fun _ => by simp, by simp only [MagOK, Int.toNat_one]; omega, ?_⟩
    intro h1
    obtain ⟨c0, c1, c2, c3, cv⟩ := hnorm h1
    have hz : a.n.n4.toNat / 2 ^ 48 = 0 := by simp only [val, P] at cv; omega
    rw [hz, Nat.mul_zero, Nat.add_zero] at hv
    exact ⟨b0, b1, b2, b3, by rw [hv]; exact cv⟩
  simp only [fe_normalize_weak]
  rw [fe_verify_ok chk a ha, obind, ho, obind, fe_verify_ok chk _ hr]
  refine ⟨_, rfl, hr, rfl, rfl, ?_⟩
  simp only at hv ⊢
  rw [← hv, Nat.add_mul_mod_self_left]

theorem fe_normalizes_to_zero_spec (chk : Bool) (a : Fe) (ha : Valid a) :
    fe_normalizes_to_zero chk a = some (decide (val a.n % P = 0)) := by
  obtain ⟨h0, h1, h2, h3⟩ := mag_bound a ha
  simp only [fe_normalizes_to_zero]
  rw [fe_verify_ok chk a ha, obind, impl_normalizes_to_zero_spec chk a.n h0 h1 h2 h3]

theorem fe_normalizes_to_zero_var_spec (chk : Bool) (a : Fe) (ha : Valid a) :
    fe_normalizes_to_zero_var chk a = some (decide (val a.n % P = 0)) := by
  obtain ⟨h0, h1, h2, h3⟩ := mag_bound a ha
  simp only [fe_normalizes_to_zero_var]
  rw [fe_verify_ok chk a ha, obind, impl_normalizes_to_zero_var_spec chk a.n h0 h1 h2 h3]

theorem bk_ok (chk : Bool) (x : Int) (h0 : -2 ^ 31 ≤ x) (h1 : x < 2 ^ 31) : bk chk x = some x := by
  cases chk
  · rfl
  · simp only [bk, i32, ite_true]
    rw [ite_eq_left ⟨h0, h1⟩]

theorem vle32_ok (chk : Bool) (x : Int) (h0 : -2 ^ 31 ≤ x) (h1 : x < 2 ^ 31) (h : x ≤ 32) : vle32 chk x = some () := by
  cases chk
  · rfl
  · simp only [vle32, ite_true, i32]
    rw [ite_eq_left ⟨h0, h1⟩]
    exact vcheck_ok (decide_eq_true h)

theorem fe_add_spec (chk : Bool) (r a : Fe) (hr : Valid r) (ha : Valid a) (hm : r.magnitude + a.magnitude ≤ 32) :
    ∃ o, fe_add chk r a = some o ∧ Valid o ∧ o.magnitude = r.magnitude + a.magnitude ∧ o.normalized = 0 ∧
      val o.n = val r.n + val a.n := by
  have hr' := hr
  have ha' := ha
  obtain ⟨⟨r0, r1⟩, -, -, rl, -⟩ := hr'
  obtain ⟨⟨a0, a1⟩, -, -, al, -⟩ := ha'
  obtain ⟨hv, hl⟩ := impl_add_spec r.n a.n _ _ rl al (by omega)
  have hs : r.magnitude + a.magnitude = ((r.magnitude.toNat + a.magnitude.toNat : Nat) : Int) := by omega
  have ho : Valid ⟨impl_add r.n a.n, ((r.magnitude.toNat + a.magnitude.toNat : Nat) : Int), 0⟩ :=
    valid_out _ _ (by omega) (by simpa using hl)
  simp only [fe_add]
  rw [fe_verify_ok chk r hr, obind, fe_verify_ok chk a ha, obind]
  rw [vle32_ok chk _ (by omega) (by omega) hm, obind, bk_ok chk _ (by omega) (by omega), obind, hs, fe_verify_ok chk _ ho]
  exact ⟨_, rfl, ho, rfl, rfl, hv⟩

theorem fe_add_int_spec (chk : Bool) (r : Fe) (a : Int) (hr : Valid r) (hm : r.magnitude ≤ 31) (ha0 : 0 ≤ a)
    (ha1 : a ≤ 0x7FFF) :
    ∃ o, fe_add_int chk r a = some o ∧ Valid o ∧ o.magnitude = r.magnitude + 1 ∧ o.normalized = 0 ∧
      val o.n = val r.n + a.toNat := by
  have hr' := hr
  obtain ⟨⟨r0, r1⟩, -, -, rl, -⟩ := hr'
  obtain ⟨hv, hl⟩ := impl_add_int_spec r.n _ a rl ha0 ha1 (by omega)
  have hs : r.magnitude + 1 = ((r.magnitude.toNat + 1 : Nat) : Int) := by omega
  have ho : Valid ⟨impl_add_int r.n a, ((r.magnitude.toNat + 1 : Nat) : Int), 0⟩ :=
    valid_out _ _ (by omega) (by simpa using hl)
  simp only [fe_add_int]
  rw [vbind _ (decide_eq_true ⟨ha0, ha1⟩), fe_verify_ok chk r hr, obind, bk_ok chk _ (by omega) (by omega), obind, hs,
    fe_verify_ok chk _ ho]
  exact ⟨_, rfl, ho, rfl, rfl, hv⟩

theorem fe_mul_int_spec (chk : Bool) (r : Fe) (a : Int) (hr : Valid r) (ha0 : 0 ≤ a) (ha1 : a ≤ 32)
    (hm : a * r.magnitude ≤ 32) :
    ∃ o, fe_mul_int_unchecked chk r a = some o ∧ Valid o ∧ o.magnitude = r.magnitude * a ∧ o.normalized = 0 ∧
      val o.n = a.toNat * val r.n := by
  have hr' := hr
  obtain ⟨⟨r0, r1⟩, -, -, rl, -⟩ := hr'
  have hn1 : 0 ≤ a * r.magnitude := Int.mul_nonneg ha0 r0
  have hn2 : 0 ≤ r.magnitude * a := Int.mul_nonneg r0 ha0
  have hc : r.magnitude * a = a * r.magnitude := Int.mul_comm _ _
  have hma : r.magnitude.toNat * a.toNat ≤ 32 := by
    have : ((r.magnitude.toNat * a.toNat : Nat) : Int) = a * r.magnitude := by
      rw [Int.natCast_mul, Int.toNat_of_nonneg r0, Int.toNat_of_nonneg ha0, Int.mul_comm]
    omega
  obtain ⟨hv, hl⟩ := impl_mul_int_spec r.n _ a rl ha0 ha1 hma
  have hs : r.magnitude * a = ((r.magnitude.toNat * a.toNat : Nat) : Int) := by
    rw [Int.natCast_mul, Int.toNat_of_nonneg r0, Int.toNat_of_nonneg ha0]
  have ho : Valid ⟨impl_mul_int_unchecked r.n a, ((r.magnitude.toNat * a.toNat : Nat) : Int), 0⟩ :=
    valid_out _ _ hma (by simpa using hl)
  simp only [fe_mul_int_unchecked]
  rw [fe_verify_ok chk r hr, obind, vbind _ (decide_eq_true ⟨ha0, ha1⟩)]
  rw [vle32_ok chk _ (by omega) (by omega) hm, obind, bk_ok chk _ (by omega) (by omega), obind, hs, fe_verify_ok chk _ ho]
  exact ⟨_, rfl, ho, rfl, rfl, hv⟩

theorem fe_negate_spec (chk : Bool) (a : Fe) (m : Int) (ha : Valid a) (hm0 : 0 ≤ m) (hm1 : m ≤ 31)
    (hmag : a.magnitude ≤ m) :
    ∃ o, fe_negate_unchecked chk a m = some o ∧ Valid o ∧ o.magnitude = m + 1 ∧ o.normalized = 0 ∧
      val o.n + val a.n = 2 * (m.toNat + 1) * P := by
  have ha' := ha
  obtain ⟨⟨a0, a1⟩, -, -, al, -⟩ := ha'
  have em : m = ((m.toNat : Nat) : Int) := by omega
  obtain ⟨n, hn, hv, hl⟩ := impl_negate_spec chk a.n m.toNat a.magnitude.toNat al (by omega) (by omega)
  have ho : Valid ⟨n, ((m.toNat + 1 : Nat) : Int), 0⟩ := valid_out _ _ (by omega) hl
  simp only [fe_negate_unchecked]
  rw [fe_verify_ok chk a ha, obind, vbind _ (decide_eq_true ⟨hm0, hm1⟩), vm_ok chk a m hm0 (by omega) hmag, obind]
  rw [em, hn, obind]
  have e2 : ((m.toNat : Nat) : Int) + 1 = ((m.toNat + 1 : Nat) : Int) := by omega
  rw [e2, fe_verify_ok chk _ ho]
  exact ⟨_, rfl, ho, rfl, rfl, hv⟩

theorem fe_half_spec (chk : Bool) (r : Fe) (hr : Valid r) (hm : r.magnitude ≤ 31) :
    ∃ o, fe_half chk r = some o ∧ Valid o ∧ o.magnitude = r.magnitude / 2 + 1 ∧ o.normalized = 0 ∧
      (2 * val o.n) % P = val r.n % P := by
  have hr' := hr
  obtain ⟨⟨r0, r1⟩, -, -, rl, -⟩ := hr'
  obtain ⟨n, hn, hv, hl⟩ := impl_half_spec chk r.n _ rl (by omega)
  have hs : (r.magnitude >>> 1) + 1 = ((r.magnitude.toNat / 2 + 1 : Nat) : Int) := by
    rw [Int.shiftRight_eq_div_pow]; omega
  have ho : Valid ⟨n, ((r.magnitude.toNat / 2 + 1 : Nat) : Int), 0⟩ := valid_out _ _ (by omega) hl
  simp only [fe_half]
  rw [fe_verify_ok chk r hr, obind, vm_ok chk r 31 (by decide) (by decide) hm, obind, hn, obind, hs,
    fe_verify_ok chk _ ho]
  refine ⟨_, rfl, ho, by show ((r.magnitude.toNat / 2 + 1 : Nat) : Int) = r.magnitude / 2 + 1; omega, rfl, ?_⟩
  simp only
  rw [hv, Nat.add_mul_mod_self_right]

theorem mag8 (a : Fe) (h : Valid a) (hm : a.magnitude ≤ 8) : a.n.n0.toNat < 2 ^ 56 ∧ a.n.n1.toNat < 2 ^ 56 ∧
    a.n.n2.toNat < 2 ^ 56 ∧ a.n.n3.toNat < 2 ^ 56 ∧ a.n.n4.toNat < 2 ^ 52 := by
  obtain ⟨⟨hm0, hm1⟩, -, -, ⟨l0, l1, l2, l3, l4⟩, -⟩ := h
  omega

theorem fe_mul_spec (chk : Bool) (a b : Fe) (ha : Valid a) (hb : Valid b) (hma : a.magnitude ≤ 8)
    (hmb : b.magnitude ≤ 8) :
    ∃ r, fe_mul chk a b = some r ∧ Valid r ∧ r.magnitude = 1 ∧ r.normalized = 0 ∧
      val r.n % P = (val a.n * val b.n) % P := by
  obtain ⟨a0, a1, a2, a3, a4⟩ := mag8 a ha hma
  obtain ⟨b0, b1, b2, b3, b4⟩ := mag8 b hb hmb
  obtain ⟨n, hn, hv, c0, c1, c2, c3, c4⟩ := mul_inner_spec chk a.n b.n a0 a1 a2 a3 a4 b0 b1 b2 b3 b4
  have ho : Valid ⟨n, ((1 : Nat) : Int), 0⟩ := valid_out _ _ (by decide) (by simp only [MagOK]; omega)
  simp only [fe_mul]
  rw [fe_verify_ok chk a ha, obind, fe_verify_ok chk b hb, obind, vm_ok chk a 8 (by decide) (by decide) hma, obind,
    vm_ok chk b 8 (by decide) (by decide) hmb, obind, hn, obind]
  rw [show (1 : Int) = ((1 : Nat) : Int) from rfl, fe_verify_ok chk _ ho]
  exact ⟨_, rfl, ho, rfl, rfl, hv⟩

theorem fe_sqr_spec (chk : Bool) (a : Fe) (ha : Valid a) (hma : a.magnitude ≤ 8) :
    ∃ r, fe_sqr chk a = some r ∧ Valid r ∧ r.magnitude = 1 ∧ r.normalized = 0 ∧
      val r.n % P = (val a.n * val a.n) % P := by
  obtain ⟨a0, a1, a2, a3, a4⟩ := mag8 a ha hma
  obtain ⟨n, hn, hv, c0, c1, c2, c3, c4⟩ := sqr_inner_spec chk a.n a0 a1 a2 a3 a4
  have ho : Valid ⟨n, ((1 : Nat) : Int), 0⟩ := valid_out _ _ (by decide) (by simp only [MagOK]; omega)
  simp only [fe_sqr]
  rw [fe_verify_ok chk a ha, obind, vm_ok chk a 8 (by decide) (by decide) hma, obind, hn, obind]
  rw [show (1 : Int) = ((1 : Nat) : Int) from rfl, fe_verify_ok chk _ ho]
  exact ⟨_, rfl, ho, rfl, rfl, hv⟩

theorem fe_set_b32_mod_spec (chk : Bool) (a : Nat → UInt8) :
    ∃ r, fe_set_b32_mod chk a = some r ∧ Valid r ∧ r.magnitude = 1 ∧ r.normalized = 0 ∧ val r.n = b32 a := by
  obtain ⟨hv, b0, b1, b2, b3, b4⟩ := impl_set_b32_mod_spec a
  have ho : Valid ⟨impl_set_b32_mod a, ((1 : Nat) : Int), 0⟩ :=
    valid_out _ _ (by decide) (by simp only [MagOK]; omega)
  simp only [fe_set_b32_mod]
  rw [show (1 : Int) = ((1 : Nat) : Int) from rfl, fe_verify_ok chk _ ho]
  exact ⟨_, rfl, ho, rfl, rfl, hv⟩

theorem fe_set_b32_limit_spec (chk : Bool) (r : Fe) (a : Nat → UInt8) :
    ∃ o ok, fe_set_b32_limit chk r a = some (o, ok) ∧ ok = decide (b32 a < P) ∧ o.n = impl_set_b32_mod a ∧
      (ok = true → Valid o ∧ o.magnitude = 1 ∧ o.normalized = 1 ∧ val o.n = b32 a) ∧
      (ok = false → o.magnitude = -1 ∧ o.normalized = r.normalized) := by
  obtain ⟨hv, b0, b1, b2, b3, b4⟩ := impl_set_b32_mod_spec a
  obtain ⟨e1, e2⟩ := impl_set_b32_limit_spec a
  simp only [fe_set_b32_limit]
  by_cases hp : b32 a < P
  · have ho := valid_norm (impl_set_b32_mod a) b0 b1 b2 b3 (by rw [hv]; exact hp)
    have e3 : impl_set_b32_limit a = (impl_set_b32_mod a, true) := by
      rw [← e1, show true = (impl_set_b32_limit a).2 by rw [e2]; simp [hp]]
    rw [e3]
    simp only [↓reduceIte]
    rw [fe_verify_ok chk _ ho, obind]
    exact ⟨_, _, rfl, by simp [hp], rfl, fun _ => ⟨ho, rfl, rfl, hv⟩, fun h => absurd h (by decide)⟩
  · have e3 : impl_set_b32_limit a = (impl_set_b32_mod a, false) := by
      rw [← e1, show false = (impl_set_b32_limit a).2 by rw [e2]; simp [hp]]
    rw [e3]
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact ⟨_, _, rfl, by simp [hp], rfl, fun h => absurd h (by decide), fun _ => ⟨rfl, rfl⟩⟩

theorem fe_get_b32_spec (chk : Bool) (a : Fe) (ha : Valid a) (hn : a.normalized = 1) :
    ∃ l, fe_get_b32 chk a = some l ∧ l.length = 32 ∧ bval l = val a.n ∧ val a.n < P := by
  obtain ⟨b0, b1, b2, b3, hv⟩ := ha.norm hn
  have b4 : a.n.n4.toNat < 2 ^ 48 := by simp only [val, P] at hv; omega
  obtain ⟨hl, hb⟩ := impl_get_b32_spec a.n b0 b1 b2 b3 b4
  simp only [fe_get_b32]
  rw [fe_verify_ok chk a ha, obind, vbind _ (by simp [hn])]
  exact ⟨_, rfl, hl, hb, hv⟩

end Field
