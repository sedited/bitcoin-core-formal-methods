import MagGen.GenBits

namespace MagGen

open Field Modinv Group Scalar Ecmult

theorem lget_get {α : Type} (l : List α) (j : ℕ) (h : j < l.length) : lget l (j : ℤ) = some l[j] := by
  simp [lget, List.getElem?_eq_getElem h]

theorem lset_get {α : Type} (l : List α) (j : ℕ) (v : α) (h : j < l.length) : lset l j v = some (l.set j v) := by
  simp [lset, h]

theorem div_bit (x r : ℕ) (hr : r < 32) : x % 2 ^ 32 / 2 ^ r % 2 = x / 2 ^ r % 2 := by
  have k : ∀ y i : ℕ, y / 2 ^ i % 2 = if y.testBit i then 1 else 0 := by
    intro y i
    rw [Nat.testBit_eq_decide_div_mod_eq]
    have := Nat.mod_lt (y / 2 ^ i) (show 0 < 2 by decide)
    by_cases h : y / 2 ^ i % 2 = 1 <;> simp [h]; omega
  rw [k, k, Nat.testBit_mod_two_pow]
  simp [hr]

theorem bit_of (d q r : ℕ) (hr : r < 32) : d / 2 ^ (32 * q) % 2 ^ 32 / 2 ^ r % 2 = d / 2 ^ (32 * q + r) % 2 := by
  rw [div_bit _ _ hr, Nat.div_div_eq_div_mul, ← pow_add]

theorem u32_ofNat_toNat (a : ℕ) (h : a < 2 ^ 32) : (UInt32.ofNat a).toNat = a := by
  rw [UInt32.toNat_ofNat']; exact Nat.mod_eq_of_lt h

theorem u32_succ (a : ℕ) (h : a + 1 < 2 ^ 32) : UInt32.ofNat a + 1 = UInt32.ofNat (a + 1) := by
  apply UInt32.toNat_inj.mp
  rw [UInt32.toNat_add, u32_ofNat_toNat a (by omega), u32_ofNat_toNat (a + 1) h]
  simp
  omega

theorem tooth_inner (rec : List UInt32) (d : ℕ) (hrl : rec.length = 9)
    (hrec : ∀ k, k < 9 → (rec.getD k 0).toNat = d / 2 ^ (32 * k) % 2 ^ 32) (b : ℕ) (hb : b < 43) :
    ∀ k t (bits : UInt32), t + k = 6 → bits.toNat % 2 ^ t = d / 2 ^ (6 * b) % 2 ^ t →
      ∃ bits', tooth_loop rec k (UInt32.ofNat t) bits (UInt32.ofNat (6 * b + t)) =
        some (bits', UInt32.ofNat (6 * b + 6)) ∧ bits'.toNat % 64 = d / 2 ^ (6 * b) % 64 := by
  intro k
  induction k with
  | zero =>
    intro t bits ht hbits
    obtain rfl : t = 6 := by omega
    exact ⟨bits, rfl, hbits⟩
  | succ k ih =>
    intro t bits ht hbits
    have ht6 : t < 6 := by omega
    have hlt : (UInt32.ofNat t < COMB_TEETH.toUInt32) = True := by
      apply propext; constructor
      · intro _; trivial
      · intro _
        rw [UInt32.lt_iff_toNat_lt, u32_ofNat_toNat t (by omega)]
        exact ht6
    simp only [tooth_loop, hlt, ite_true]
    have hp : (UInt32.ofNat (6 * b + t) >>> 5).toNat = (6 * b + t) / 32 := by
      rw [UInt32.toNat_shiftRight, u32_ofNat_toNat _ (by omega), show (5 : UInt32).toNat % 32 = 5 from rfl,
        Nat.shiftRight_eq_div_pow]
    have hq : (6 * b + t) / 32 < 9 := by omega
    rw [hp, lget_get rec _ (by omega), obind]
    have hlt31 : (UInt32.ofNat t).toNat < 31 := by rw [u32_ofNat_toNat t (by omega)]; omega
    simp only [hlt31, ite_true]
    have hs : (UInt32.ofNat (6 * b + t) &&& 0x1f).toNat = (6 * b + t) % 32 := by
      rw [UInt32.toNat_and, u32_ofNat_toNat _ (by omega), show (0x1f : UInt32).toNat = 2 ^ 5 - 1 from rfl,
        Nat.and_two_pow_sub_one_eq_mod]
    have hbit : (rotr32 rec[(6 * b + t) / 32] (UInt32.ofNat (6 * b + t) &&& 0x1f)).toNat % 2 =
        d / 2 ^ (6 * b) / 2 ^ t % 2 := by
      rw [rotr_bit _ _ (by rw [hs]; omega), hs]
      have := hrec ((6 * b + t) / 32) hq
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some] at this
      rw [this, bit_of _ _ _ (Nat.mod_lt _ (by decide)), Nat.div_div_eq_div_mul, ← pow_add]
      congr 3
      omega
    have hstep := step_bits bits (rotr32 rec[(6 * b + t) / 32] (UInt32.ofNat (6 * b + t) &&& 0x1f)) t ht6
    rw [hbit, hbits, ← Nat.mod_pow_succ] at hstep
    have := ih (t + 1) _ (by omega) hstep
    rw [show COMB_SPACING.toUInt32 = 1 from rfl, u32_succ _ (by omega), u32_succ _ (by omega)]
    rw [show 6 * b + t + 1 = 6 * b + (t + 1) by omega]
    exact this

theorem tooth_loop_spec (rec : List UInt32) (d : ℕ) (hrl : rec.length = 9)
    (hrec : ∀ k, k < 9 → (rec.getD k 0).toNat = d / 2 ^ (32 * k) % 2 ^ 32) (b : ℕ) (hb : b < 43) :
    ∃ bits, tooth_loop rec COMB_TEETH 0 0 (UInt32.ofNat (6 * b)) = some (bits, UInt32.ofNat (6 * b + 6)) ∧
      bits.toNat % 64 = d / 2 ^ (6 * b) % 64 := by
  have := tooth_inner rec d hrl hrec b hb 6 0 0 rfl (by simp [Nat.mod_one])
  rw [Nat.add_zero] at this
  exact this

theorem recode_spec (chk : Bool) (d : Sc) (hd : sval d < N) :
    ∀ k i (rec : List UInt32), i + k = 8 → rec.length = 9 →
      (∀ j, j < 9 → (rec.getD j 0).toNat = if j < i then sval d / 2 ^ (32 * j) % 2 ^ 32 else 0) →
      ∃ rec', recode_loop chk d k i rec = some rec' ∧ rec'.length = 9 ∧
        ∀ j, j < 9 → (rec'.getD j 0).toNat = sval d / 2 ^ (32 * j) % 2 ^ 32 := by
  intro k
  induction k with
  | zero =>
    intro i rec hi hl hr
    obtain rfl : i = 8 := by omega
    refine ⟨rec, rfl, hl, fun j hj => ?_⟩
    rw [hr j hj]
    split
    · rfl
    · obtain rfl : j = 8 := by omega
      have : sval d / 2 ^ (32 * 8) = 0 := Nat.div_eq_of_lt (by have := N_lt; omega)
      rw [this]
      simp
  | succ k ih =>
    intro i rec hi hl hr
    have hi8 : i < 8 := by omega
    have hc : i < 8 ∧ i < (COMB_BITS + 31) / 32 := ⟨hi8, by show i < 9; omega⟩
    simp only [recode_loop]
    rw [ite_eq_left hc]
    obtain ⟨v, ev, hv⟩ := get_bits_limb32_spec chk d (UInt32.ofNat (32 * i)) 32 hd (by decide) (by decide)
      (by rw [u32_ofNat_toNat _ (by omega)]; simp; omega) (by rw [u32_ofNat_toNat _ (by omega)]; simp; omega)
    rw [ev, obind, lset_get rec i v (by omega), obind]
    rw [u32_ofNat_toNat _ (by omega)] at hv
    apply ih (i + 1) _ (by omega) (by simp [hl])
    intro j hj
    by_cases hji : j = i
    · subst hji
      rw [List.getD_eq_getElem?_getD, List.getElem?_set_self (by omega), Option.getD_some, hv]
      simp
    · rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hji), ← List.getD_eq_getElem?_getD, hr j hj]
      by_cases h1 : j < i
      · simp [h1, show j < i + 1 by omega]
      · simp [h1, show ¬ j < i + 1 by omega]

theorem storage_cmov_spec (chk : Bool) (r a : St) (flag : Int) (hf : flag = 0 ∨ flag = 1) :
    storage_cmov chk r a flag = some (if flag = 1 then a else r) := by
  have hm : ∀ x : UInt64, x &&& ~~~(0 : UInt64) = x := fun x => by
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_and, show (~~~(0 : UInt64)).toNat = 2 ^ 64 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_eq_of_lt x.toNat_lt
  have hz : ∀ x : UInt64, x &&& 0 = 0 := fun x => by
    apply UInt64.toNat_inj.mp; simp
  have ho : ∀ x : UInt64, x ||| 0 = x := fun x => by
    apply UInt64.toNat_inj.mp; simp
  have ho' : ∀ x : UInt64, 0 ||| x = x := fun x => by
    apply UInt64.toNat_inj.mp; simp
  unfold storage_cmov
  rw [vbind _ (by simp [hf])]
  rcases hf with rfl | rfl
  · simp only [show UInt64.ofInt 0 + ~~~(0 : UInt64) = ~~~0 from by decide, show ~~~(~~~(0 : UInt64)) = 0 from by decide,
      hm, hz, ho]
    rfl
  · simp only [show UInt64.ofInt 1 + ~~~(0 : UInt64) = 0 from by decide,
      hm, hz, ho']
    rfl

theorem ge_storage_cmov_spec (chk : Bool) (r a : GeSt) (flag : Int) (hf : flag = 0 ∨ flag = 1) :
    ge_storage_cmov chk r a flag = some (if flag = 1 then a else r) := by
  unfold ge_storage_cmov
  rw [vbind _ (by simp [hf]), storage_cmov_spec chk _ _ _ hf, obind, storage_cmov_spec chk _ _ _ hf, obind]
  split <;> rfl

theorem cmov_loop_spec (chk : Bool) (tab : List GeSt) (hl : tab.length = 32) (abs : UInt32) (ha : abs.toNat < 32) :
    ∀ k i (adds : GeSt), i + k = 32 → (abs.toNat < i → adds = tab[abs.toNat]'(by omega)) →
      cmov_loop chk tab abs k i adds = some (tab[abs.toNat]'(by omega)) := by
  intro k
  induction k with
  | zero =>
    intro i adds hi h
    obtain rfl : i = 32 := by omega
    rw [h ha]; rfl
  | succ k ih =>
    intro i adds hi h
    have hi32 : i < COMB_POINTS := by show i < 32; omega
    simp only [cmov_loop, hi32, ite_true]
    rw [lget_get tab i (by omega), obind]
    have hf : (if i.toUInt32 == abs then (1 : Int) else 0) = 0 ∨ (if i.toUInt32 == abs then (1 : Int) else 0) = 1 := by
      split <;> simp
    rw [ge_storage_cmov_spec chk _ _ _ hf, obind]
    apply ih (i + 1) _ (by omega)
    intro hlt
    by_cases he : abs.toNat = i
    · have : (i.toUInt32 == abs) = true := by
        rw [beq_iff_eq]; apply UInt32.toNat_inj.mp
        rw [← he, Nat.toUInt32, u32_ofNat_toNat _ (by omega)]
      simp only [this, ite_true]
      congr 1
      exact he.symm
    · have : (i.toUInt32 == abs) = false := by
        rw [beq_eq_false_iff_ne]; intro e; apply he
        rw [← e, Nat.toUInt32, u32_ofNat_toNat _ (by omega)]
      simp only [this, Bool.false_eq_true, ite_false]
      exact h (by omega)

end MagGen
