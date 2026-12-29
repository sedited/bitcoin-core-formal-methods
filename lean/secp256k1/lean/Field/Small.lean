import Field.Wrap

namespace Field

open Modinv

theorem fe_set_int_spec (chk : Bool) (a : Int) (h0 : 0 ≤ a) (h1 : a ≤ 0x7FFF) :
    ∃ r, fe_set_int chk a = some r ∧ Valid r ∧ r.normalized = 1 ∧ r.magnitude = (if a = 0 then 0 else 1) ∧
      val r.n = a.toNat := by
  have e0 : (UInt64.ofInt a).toNat = a.toNat := ofInt_toNat h0 (by omega)
  have hv : val (impl_set_int a) = a.toNat := by simp only [val, impl_set_int, e0]; simp
  have hr : Valid ⟨impl_set_int a, if a != 0 then 1 else 0, 1⟩ := by
    by_cases ha : a = 0
    · subst ha
      have hm : (if ((0 : Int) != 0) = true then (1 : Int) else 0) = 0 := rfl
      rw [hm]
      refine ⟨⟨Int.le_refl _, by decide⟩, Or.inr rfl, fun _ => by decide, ?_, fun _ => ?_⟩
      · simp only [MagOK, impl_set_int]; decide
      · simp only [NormOK, impl_set_int, val, P]; decide
    · have hb : (a != 0) = true := by simp [ha]
      rw [hb, ite_eq_left rfl]
      exact valid_norm _ (by simp only [impl_set_int, e0]; omega) (by show (0 : UInt64).toNat < 2 ^ 52; decide)
        (by show (0 : UInt64).toNat < 2 ^ 52; decide) (by show (0 : UInt64).toNat < 2 ^ 52; decide)
        (by rw [hv]; simp only [P]; omega)
  simp only [fe_set_int]
  rw [vbind _ (decide_eq_true ⟨h0, h1⟩), fe_verify_ok chk _ hr]
  refine ⟨_, rfl, hr, rfl, ?_, hv⟩
  by_cases ha : a = 0 <;> simp [ha]

theorem norm_limbs (a : Fe) (ha : Valid a) (hn : a.normalized = 1) :
    a.n.n0.toNat < 2 ^ 52 ∧ a.n.n1.toNat < 2 ^ 52 ∧ a.n.n2.toNat < 2 ^ 52 ∧ a.n.n3.toNat < 2 ^ 52 ∧
      a.n.n4.toNat < 2 ^ 48 ∧ val a.n < P := by
  obtain ⟨b0, b1, b2, b3, hv⟩ := ha.norm hn
  have b4 : a.n.n4.toNat < 2 ^ 48 := by simp only [val, P] at hv; omega
  exact ⟨b0, b1, b2, b3, b4, hv⟩

theorem fe_is_zero_spec (chk : Bool) (a : Fe) (ha : Valid a) (hn : a.normalized = 1) :
    fe_is_zero chk a = some (decide (val a.n % P = 0)) := by
  obtain ⟨b0, b1, b2, b3, b4, hv⟩ := norm_limbs a ha hn
  simp only [fe_is_zero]
  rw [fe_verify_ok chk a ha, obind, vbind _ (by simp [hn])]
  simp only [impl_is_zero, u64_beq, UInt64.toNat_or, Nat.or_eq_zero_iff, UInt64.toNat_ofNat, Nat.reducePow,
    Nat.reduceMod, pure, Option.some.injEq, decide_eq_decide]
  rw [Nat.mod_eq_of_lt hv]
  simp only [val]
  omega

theorem fe_is_odd_spec (chk : Bool) (a : Fe) (ha : Valid a) (hn : a.normalized = 1) :
    ∃ o, fe_is_odd chk a = some o ∧ o.toNat = val a.n % P % 2 := by
  obtain ⟨b0, b1, b2, b3, b4, hv⟩ := norm_limbs a ha hn
  simp only [fe_is_odd]
  rw [fe_verify_ok chk a ha, obind, vbind _ (by simp [hn])]
  refine ⟨_, rfl, ?_⟩
  simp only [impl_is_odd, UInt64.toNat_and, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod, land_one]
  rw [Nat.mod_eq_of_lt hv]
  simp only [val]
  omega

theorem fe_cmp_var_spec (chk : Bool) (a b : Fe) (ha : Valid a) (hb : Valid b) (hna : a.normalized = 1)
    (hnb : b.normalized = 1) :
    fe_cmp_var chk a b = some (if val a.n > val b.n then 1 else if val a.n < val b.n then -1 else 0) := by
  obtain ⟨a0, a1, a2, a3, a4, -⟩ := norm_limbs a ha hna
  obtain ⟨c0, c1, c2, c3, c4, -⟩ := norm_limbs b hb hnb
  simp only [fe_cmp_var]
  rw [fe_verify_ok chk a ha, obind, fe_verify_ok chk b hb, obind, vbind _ (by simp [hna]), vbind _ (by simp [hnb])]
  simp only [pure, Option.some.injEq]
  simp only [impl_cmp_var, cmp_limb, gt_iff_lt, UInt64.lt_iff_toNat_lt, val]
  repeat' split
  all_goals omega

theorem fe_equal_spec (chk : Bool) (a b : Fe) (ha : Valid a) (hb : Valid b) (hma : a.magnitude ≤ 1)
    (hmb : b.magnitude ≤ 30) : fe_equal chk a b = some (decide (val a.n % P = val b.n % P)) := by
  obtain ⟨na, hna, hnv, hnm, -, hnval⟩ := fe_negate_spec chk a 1 ha (by decide) (by decide) hma
  have hbm := hb.mag
  obtain ⟨s, hs, hsv, -, -, hsval⟩ := fe_add_spec chk na b hnv hb (by rw [hnm]; omega)
  simp only [fe_equal]
  rw [fe_verify_ok chk a ha, obind, fe_verify_ok chk b hb, obind, vm_ok chk a 1 (by decide) (by decide) hma, obind,
    vm_ok chk b 30 (by decide) (by decide) hmb, obind, hna, obind, hs, obind, fe_normalizes_to_zero_spec chk s hsv]
  simp only [Option.some.injEq, decide_eq_decide]
  rw [hsval]
  simp only [show (1 : Int).toNat = 1 from rfl] at hnval
  simp only [P] at *
  omega

theorem mask_sel (x y m : UInt64) (h : m = 0xFFFFFFFFFFFFFFFF ∨ m = 0) :
    (x &&& m) ||| (y &&& ~~~m) = if m = 0 then y else x := by
  have hx := x.toNat_lt
  have hy := y.toNat_lt
  rcases h with rfl | rfl
  · rw [show ~~~(0xFFFFFFFFFFFFFFFF : UInt64) = 0 by decide, ite_eq_right (by decide)]
    apply UInt64.toNat_inj.mp
    simp only [UInt64.toNat_or, UInt64.toNat_and, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod, Nat.and_zero,
      Nat.or_zero]
    rw [Nat.and_two_pow_sub_one_eq_mod x.toNat 64, Nat.mod_eq_of_lt hx]
  · rw [show ~~~(0 : UInt64) = 0xFFFFFFFFFFFFFFFF by decide, ite_eq_left rfl]
    apply UInt64.toNat_inj.mp
    simp only [UInt64.toNat_or, UInt64.toNat_and, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod, Nat.and_zero,
      Nat.zero_or]
    rw [Nat.and_two_pow_sub_one_eq_mod y.toNat 64, Nat.mod_eq_of_lt hy]

theorem flag_mask (flag : Int) (hf : flag = 0 ∨ flag = 1) :
    (UInt64.ofInt flag + ~~~(0 : UInt64) = 0xFFFFFFFFFFFFFFFF ∨ UInt64.ofInt flag + ~~~(0 : UInt64) = 0) ∧
      (UInt64.ofInt flag + ~~~(0 : UInt64) = 0 ↔ flag = 1) := by
  rcases hf with rfl | rfl
  · exact ⟨Or.inl (by decide), by decide⟩
  · exact ⟨Or.inr (by decide), by decide⟩

theorem impl_cmov_spec (chk : Bool) (r a : L5) (flag : Int) (hf : flag = 0 ∨ flag = 1) :
    impl_cmov chk r a flag = some (if flag = 1 then a else r) := by
  obtain ⟨hm, he⟩ := flag_mask flag hf
  simp only [impl_cmov]
  rw [vbind _ (decide_eq_true hf)]
  simp only [mask_sel _ _ _ hm, he]
  by_cases h : flag = 1 <;> simp [h]

theorem magok_mono {m m' : Nat} {a : L5} (h : MagOK m a) (hm : m ≤ m') : MagOK m' a := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := h
  have k1 : 2 * m * (2 ^ 52 - 1) ≤ 2 * m' * (2 ^ 52 - 1) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hm)
  have k2 : 2 * m * (2 ^ 48 - 1) ≤ 2 * m' * (2 ^ 48 - 1) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hm)
  exact ⟨Nat.le_trans h0 k1, Nat.le_trans h1 k1, Nat.le_trans h2 k1, Nat.le_trans h3 k1, Nat.le_trans h4 k2⟩

theorem fe_cmov_spec (chk : Bool) (r a : Fe) (flag : Int) (hr : Valid r) (ha : Valid a) (hf : flag = 0 ∨ flag = 1) :
    ∃ o, fe_cmov chk r a flag = some o ∧ Valid o ∧ o.n = (if flag = 1 then a.n else r.n) ∧
      o.magnitude = max a.magnitude r.magnitude ∧ (o.normalized = 1 ↔ r.normalized = 1 ∧ a.normalized = 1) := by
  have hr' := hr
  have ha' := ha
  obtain ⟨⟨r0, r1⟩, rn, rnm, rl, rno⟩ := hr'
  obtain ⟨⟨a0, a1⟩, an, anm, al, ano⟩ := ha'
  have hmag : (if a.magnitude > r.magnitude then a.magnitude else r.magnitude) = max a.magnitude r.magnitude := by
    split <;> omega
  have hnrm : (if a.normalized != 0 then r.normalized else 0) = 1 ↔ r.normalized = 1 ∧ a.normalized = 1 := by
    rcases an with h | h <;> simp [h]
  have ho : Valid ⟨if flag = 1 then a.n else r.n, if a.magnitude > r.magnitude then a.magnitude else r.magnitude,
      if a.normalized != 0 then r.normalized else 0⟩ := by
    refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
    · show 0 ≤ (if a.magnitude > r.magnitude then a.magnitude else r.magnitude)
      rw [hmag]; omega
    · show (if a.magnitude > r.magnitude then a.magnitude else r.magnitude) ≤ 32
      rw [hmag]; omega
    · show (if a.normalized != 0 then r.normalized else 0) = 0 ∨ (if a.normalized != 0 then r.normalized else 0) = 1
      split
      · exact rn
      · exact Or.inl rfl
    · intro h
      obtain ⟨h1, h2⟩ := hnrm.mp h
      have := rnm h1
      have := anm h2
      show (if a.magnitude > r.magnitude then a.magnitude else r.magnitude) ≤ 1
      rw [hmag]
      omega
    · show MagOK (if a.magnitude > r.magnitude then a.magnitude else r.magnitude).toNat _
      rw [hmag]
      split
      · exact magok_mono al (by omega)
      · exact magok_mono rl (by omega)
    · intro h
      obtain ⟨h1, h2⟩ := hnrm.mp h
      show NormOK (if flag = 1 then a.n else r.n)
      split
      · exact ano h2
      · exact rno h1
  simp only [fe_cmov]
  rw [vbind _ (decide_eq_true hf), fe_verify_ok chk a ha, obind, fe_verify_ok chk r hr, obind,
    impl_cmov_spec chk r.n a.n flag hf, obind, fe_verify_ok chk _ ho]
  exact ⟨_, rfl, ho, rfl, hmag, hnrm⟩

def stv (s : St) : Nat := s.s0.toNat + 2 ^ 64 * s.s1.toNat + 2 ^ 128 * s.s2.toNat + 2 ^ 192 * s.s3.toNat

theorem impl_to_storage_spec (a : L5) (b0 : a.n0.toNat < 2 ^ 52) (b1 : a.n1.toNat < 2 ^ 52)
    (b2 : a.n2.toNat < 2 ^ 52) (b3 : a.n3.toNat < 2 ^ 52) (b4 : a.n4.toNat < 2 ^ 48) :
    stv (impl_to_storage a) = val a := by
  have w0 : (a.n0 ||| a.n1 <<< 52).toNat = a.n0.toNat + a.n1.toNat * 2 ^ 52 % 2 ^ 64 := by
    bsimp
    rw [or_low 52 (by omega) (by omega)]
  have w1 : (a.n1 >>> 12 ||| a.n2 <<< 40).toNat = a.n1.toNat / 2 ^ 12 + a.n2.toNat * 2 ^ 40 % 2 ^ 64 := by
    bsimp
    rw [or_low 40 (by omega) (by omega)]
  have w2 : (a.n2 >>> 24 ||| a.n3 <<< 28).toNat = a.n2.toNat / 2 ^ 24 + a.n3.toNat * 2 ^ 28 % 2 ^ 64 := by
    bsimp
    rw [or_low 28 (by omega) (by omega)]
  have w3 : (a.n3 >>> 36 ||| a.n4 <<< 16).toNat = a.n3.toNat / 2 ^ 36 + a.n4.toNat * 2 ^ 16 := by
    bsimp
    rw [Nat.mod_eq_of_lt (by omega), or_low 16 (by omega) (by omega)]
  simp only [stv, impl_to_storage, w0, w1, w2, w3, val]
  omega

theorem impl_from_storage_spec (s : St) :
    val (impl_from_storage s) = stv s ∧ (impl_from_storage s).n0.toNat < 2 ^ 52 ∧
      (impl_from_storage s).n1.toNat < 2 ^ 52 ∧ (impl_from_storage s).n2.toNat < 2 ^ 52 ∧
      (impl_from_storage s).n3.toNat < 2 ^ 52 ∧ (impl_from_storage s).n4.toNat < 2 ^ 48 := by
  have h0 := s.s0.toNat_lt
  have h1 := s.s1.toNat_lt
  have h2 := s.s2.toNat_lt
  have h3 := s.s3.toNat_lt
  have w0 : (s.s0 &&& 0xFFFFFFFFFFFFF).toNat = s.s0.toNat % 2 ^ 52 := by msimp
  have w1 : (s.s0 >>> 52 ||| ((s.s1 <<< 12) &&& 0xFFFFFFFFFFFFF)).toNat =
      s.s0.toNat / 2 ^ 52 + s.s1.toNat * 2 ^ 12 % 2 ^ 64 % 2 ^ 52 := by
    simp only [UInt64.toNat_or, UInt64.toNat_and, UInt64.toNat_shiftLeft, UInt64.toNat_shiftRight, UInt64.toNat_ofNat,
      Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, Nat.reducePow, Nat.reduceMod, land_m52]
    rw [or_low 12 (by omega) (by omega)]
  have w2 : (s.s1 >>> 40 ||| ((s.s2 <<< 24) &&& 0xFFFFFFFFFFFFF)).toNat =
      s.s1.toNat / 2 ^ 40 + s.s2.toNat * 2 ^ 24 % 2 ^ 64 % 2 ^ 52 := by
    simp only [UInt64.toNat_or, UInt64.toNat_and, UInt64.toNat_shiftLeft, UInt64.toNat_shiftRight, UInt64.toNat_ofNat,
      Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, Nat.reducePow, Nat.reduceMod, land_m52]
    rw [or_low 24 (by omega) (by omega)]
  have w3 : (s.s2 >>> 28 ||| ((s.s3 <<< 36) &&& 0xFFFFFFFFFFFFF)).toNat =
      s.s2.toNat / 2 ^ 28 + s.s3.toNat * 2 ^ 36 % 2 ^ 64 % 2 ^ 52 := by
    simp only [UInt64.toNat_or, UInt64.toNat_and, UInt64.toNat_shiftLeft, UInt64.toNat_shiftRight, UInt64.toNat_ofNat,
      Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, Nat.reducePow, Nat.reduceMod, land_m52]
    rw [or_low 36 (by omega) (by omega)]
  have w4 : (s.s3 >>> 16).toNat = s.s3.toNat / 2 ^ 16 := by msimp
  simp only [impl_from_storage, stv, val, w0, w1, w2, w3, w4]
  omega

theorem l5_eq (o n : L5) (fv : val o = val n) (f0 : o.n0.toNat < 2 ^ 52) (f1 : o.n1.toNat < 2 ^ 52)
    (f2 : o.n2.toNat < 2 ^ 52) (f3 : o.n3.toNat < 2 ^ 52) (f4 : o.n4.toNat < 2 ^ 48) (b0 : n.n0.toNat < 2 ^ 52)
    (b1 : n.n1.toNat < 2 ^ 52) (b2 : n.n2.toNat < 2 ^ 52) (b3 : n.n3.toNat < 2 ^ 52) (b4 : n.n4.toNat < 2 ^ 48) :
    o = n := by
  obtain ⟨o0, o1, o2, o3, o4⟩ := o
  obtain ⟨n0, n1, n2, n3, n4⟩ := n
  simp only [val] at fv f0 f1 f2 f3 f4 b0 b1 b2 b3 b4
  have : o0.toNat = n0.toNat ∧ o1.toNat = n1.toNat ∧ o2.toNat = n2.toNat ∧ o3.toNat = n3.toNat ∧
      o4.toNat = n4.toNat := by omega
  obtain ⟨e0, e1, e2, e3, e4⟩ := this
  rw [UInt64.toNat_inj.mp e0, UInt64.toNat_inj.mp e1, UInt64.toNat_inj.mp e2, UInt64.toNat_inj.mp e3,
    UInt64.toNat_inj.mp e4]

theorem fe_to_storage_spec (chk : Bool) (a : Fe) (ha : Valid a) (hn : a.normalized = 1) :
    ∃ s, fe_to_storage chk a = some s ∧ stv s = val a.n ∧ stv s < P ∧ impl_from_storage s = a.n := by
  obtain ⟨b0, b1, b2, b3, b4, hv⟩ := norm_limbs a ha hn
  have e := impl_to_storage_spec a.n b0 b1 b2 b3 b4
  simp only [fe_to_storage]
  rw [fe_verify_ok chk a ha, obind, vbind _ (by simp [hn])]
  refine ⟨_, rfl, e, by rw [e]; exact hv, ?_⟩
  obtain ⟨fv, f0, f1, f2, f3, f4⟩ := impl_from_storage_spec (impl_to_storage a.n)
  rw [e] at fv
  exact l5_eq _ _ fv f0 f1 f2 f3 f4 b0 b1 b2 b3 b4

theorem fe_from_storage_spec (chk : Bool) (s : St) (h : stv s < P) :
    ∃ r, fe_from_storage chk s = some r ∧ Valid r ∧ r.magnitude = 1 ∧ r.normalized = 1 ∧ val r.n = stv s := by
  obtain ⟨hv, b0, b1, b2, b3, -⟩ := impl_from_storage_spec s
  have hr := valid_norm _ b0 b1 b2 b3 (by rw [hv]; exact h)
  simp only [fe_from_storage]
  rw [fe_verify_ok chk _ hr]
  exact ⟨_, rfl, hr, rfl, rfl, hv⟩

theorem impl_verify_norm_lt (o : L5) (b0 : o.n0.toNat < 2 ^ 52) (b1 : o.n1.toNat < 2 ^ 52)
    (b2 : o.n2.toNat < 2 ^ 52) (b3 : o.n3.toNat < 2 ^ 52) (b4 : o.n4.toNat < 2 ^ 48)
    (h : impl_verify true ⟨o, 1, 1⟩ = some ()) : val o < P := by
  apply Classical.byContradiction
  intro hge
  simp only [impl_verify, int_bne_one, ite_true] at h
  have e : UInt64.ofInt (1 : Int) = 1 := rfl
  simp only [e, UInt64.mul_one] at h
  obtain ⟨o0, o1, o2, o3, o4⟩ := o
  simp only [val, P] at hge b0 b1 b2 b3 b4
  simp only at h
  rw [vbind _ (by simp only [u64_le, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod, decide_eq_true_eq]; omega),
    vbind _ (by simp only [u64_le, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod, decide_eq_true_eq]; omega),
    vbind _ (by simp only [u64_le, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod, decide_eq_true_eq]; omega),
    vbind _ (by simp only [u64_le, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod, decide_eq_true_eq]; omega),
    vbind _ (by simp only [u64_le, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod, decide_eq_true_eq]; omega)] at h
  have e3 := land3 b3 b2 b1
  have hc : (o4 == 0x0FFFFFFFFFFFF && (o3 &&& o2 &&& o1) == 0xFFFFFFFFFFFFF) = true := by
    simp only [Bool.and_eq_true, u64_beq, UInt64.toNat_and, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod,
      decide_eq_true_eq, e3]
    omega
  rw [ite_eq_left hc] at h
  simp only [vcheck, u64_lt, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod] at h
  rw [ite_eq_left (by simp only [Bool.true_and, Bool.not_eq_true', decide_eq_false_iff_not]; omega)] at h
  exact absurd h (by simp)

theorem fe_from_storage_verify_fails (s : St) (h : P ≤ stv s) : fe_from_storage true s = none := by
  obtain ⟨hv, b0, b1, b2, b3, b4⟩ := impl_from_storage_spec s
  simp only [fe_from_storage, fe_verify]
  rw [vm_ok true _ 32 (by decide) (by decide) (by show (1 : Int) ≤ 32; decide), obind, vbind _ (by decide),
    show ((1 : Int) != 0) = true from rfl, ite_eq_left rfl, vm_ok true _ 1 (by decide) (by decide)
      (by show (1 : Int) ≤ 1; decide), obind]
  cases hi : impl_verify true ⟨impl_from_storage s, 1, 1⟩ with
  | none => rfl
  | some u =>
    have := impl_verify_norm_lt _ b0 b1 b2 b3 b4 hi
    omega

theorem storage_cmov_spec (chk : Bool) (r a : St) (flag : Int) (hf : flag = 0 ∨ flag = 1) :
    storage_cmov chk r a flag = some (if flag = 1 then a else r) := by
  obtain ⟨hm, he⟩ := flag_mask flag hf
  simp only [storage_cmov]
  rw [vbind _ (decide_eq_true hf)]
  simp only [mask_sel _ _ _ hm, he]
  by_cases h : flag = 1 <;> simp [h]

end Field
