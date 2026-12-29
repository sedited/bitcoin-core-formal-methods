import Modinv.Impl

namespace Modinv

open Divsteps

theorem vcheck_bind {chk b : Bool} {β : Type} (k : Unit → Option β) (h : b = true) :
    (vcheck chk b >>= k) = k () := by
  subst h; cases chk <;> rfl

theorem i128_bind {x : Int} {β : Type} (k : Int → Option β) (h : -2 ^ 127 ≤ x ∧ x < 2 ^ 127) :
    (i128 x >>= k) = k x := by
  unfold i128
  rw [ite_eq_left_of_eq_true _ _ (eq_true (show INT128_MIN ≤ x ∧ x ≤ INT128_MAX by simp only [INT128_MIN, INT128_MAX]; omega))]
  rfl

theorem i64_bind {x : Int} {β : Type} (k : Int64 → Option β) (h : -2 ^ 63 ≤ x ∧ x < 2 ^ 63) :
    (i64 x >>= k) = k (Int64.ofInt x) := by
  simp only [i64]
  rw [ite_eq_left_of_eq_true _ _ (eq_true h)]
  rfl

theorem toInt_ofInt_of {x : Int} (h : -2 ^ 63 ≤ x ∧ x < 2 ^ 63) : (Int64.ofInt x).toInt = x := by
  rw [Int64.toInt_ofInt]
  apply Int.bmod_eq_of_le <;> simp only [Int64.size] <;> omega

theorem natAbs_toInt (a : Int64) : a.toInt.natAbs ≤ 2 ^ 63 := by
  have := a.le_toInt
  have := a.toInt_lt
  omega

theorem abs_mul_le {a b : Int} {A B : Nat} (ha : a.natAbs ≤ A) (hb : b.natAbs ≤ B) : (a * b).natAbs ≤ A * B := by
  rw [Int.natAbs_mul]
  exact Nat.mul_le_mul ha hb

theorem prod64 (a b : Int64) : -2 ^ 126 ≤ a.toInt * b.toInt ∧ a.toInt * b.toInt ≤ 2 ^ 126 := by
  have := abs_mul_le (natAbs_toInt a) (natAbs_toInt b)
  omega

theorem mul_bind {a b : Int64} {β : Type} (k : Int → Option β) :
    (i128_mul a b >>= k) = k (a.toInt * b.toInt) := by
  have := prod64 a b
  exact i128_bind k (by omega)

theorem accum_bind {chk : Bool} {r : Int} {a b : Int64} {β : Type} (k : Int → Option β)
    (h : -2 ^ 127 ≤ r + a.toInt * b.toInt ∧ r + a.toInt * b.toInt < 2 ^ 127) :
    (i128_accum_mul chk r a b >>= k) = k (r + a.toInt * b.toInt) := by
  have := prod64 a b
  simp only [i128_accum_mul, bind_assoc]
  rw [i128_bind _ (by omega)]
  rw [vcheck_bind _ (by
    by_cases h0 : 0 ≤ a.toInt * b.toInt
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h0)]; apply decide_eq_true; simp only [INT128_MAX]; omega
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h0)]; apply decide_eq_true; simp only [INT128_MIN]; omega)]
  rw [i128_bind _ h]

theorem rshift_bind {chk : Bool} {r : Int} {β : Type} (k : Int → Option β) :
    (i128_rshift chk r 62 >>= k) = k (r / 2 ^ 62) := by
  simp only [i128_rshift, bind_assoc]
  rw [vcheck_bind _ (by decide)]
  simp only [Int.shiftRight_eq_div_pow]
  rfl

theorem to_i64_bind {chk : Bool} {a : Int} {β : Type} (k : Int64 → Option β) (h : -2 ^ 63 ≤ a ∧ a < 2 ^ 63) :
    (i128_to_i64 chk a >>= k) = k (Int64.ofInt a) := by
  simp only [i128_to_i64, bind_assoc]
  rw [vcheck_bind _ (by simp; omega)]
  rfl

theorem toNat_ofInt' (c : Int) : (UInt64.ofInt c).toNat = (c % 2 ^ 64).toNat := by
  simp only [UInt64.ofInt, UInt64.toNat_ofNat']
  omega

theorem low62 (c : Int) :
    ((i128_to_u64 c &&& ((0xFFFFFFFFFFFFFFFF : UInt64) >>> 2)).toInt64).toInt = c % 2 ^ 62 := by
  have h1 : ((i128_to_u64 c &&& ((0xFFFFFFFFFFFFFFFF : UInt64) >>> 2))).toNat = (c % 2 ^ 62).toNat := by
    simp only [i128_to_u64, UInt64.toNat_and]
    rw [show ((0xFFFFFFFFFFFFFFFF : UInt64) >>> 2).toNat = 2 ^ 62 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
    simp only [toNat_ofInt']
    omega
  have h2 : ((i128_to_u64 c &&& ((0xFFFFFFFFFFFFFFFF : UInt64) >>> 2))).toNat < 2 ^ 62 := by
    rw [h1]; omega
  generalize (i128_to_u64 c &&& ((0xFFFFFFFFFFFFFFFF : UInt64) >>> 2)) = w at *
  have : w.toInt64.toInt = (w.toNat : Int) := by
    simp only [Int64.toInt, UInt64.toBitVec_toInt64, BitVec.toInt]
    simp only [UInt64.toNat_toBitVec]
    split <;> omega
  rw [this, h1]
  omega

theorem low62_mod0 (c : Int) :
    ((i128_to_u64 c &&& ((0xFFFFFFFFFFFFFFFF : UInt64) >>> 2)) == 0) = decide (c % 2 ^ 62 = 0) := by
  have h1 : ((i128_to_u64 c &&& ((0xFFFFFFFFFFFFFFFF : UInt64) >>> 2))).toNat = (c % 2 ^ 62).toNat := by
    simp only [i128_to_u64, UInt64.toNat_and]
    rw [show ((0xFFFFFFFFFFFFFFFF : UInt64) >>> 2).toNat = 2 ^ 62 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
    simp only [toNat_ofInt']
    omega
  generalize (i128_to_u64 c &&& ((0xFFFFFFFFFFFFFFFF : UInt64) >>> 2)) = w at *
  have e : (w == 0) = decide (w.toNat = 0) := by
    rw [Bool.eq_iff_iff]; simp [← UInt64.toNat_inj]
  rw [e]
  rw [Bool.eq_iff_iff]
  simp only [decide_eq_true_eq]
  omega

theorem expand5 (a b x0 x1 x2 x3 x4 y0 y1 y2 y3 y4 : Int) :
    a * (x0 + 2 ^ 62 * x1 + 2 ^ 124 * x2 + 2 ^ 186 * x3 + 2 ^ 248 * x4) +
      b * (y0 + 2 ^ 62 * y1 + 2 ^ 124 * y2 + 2 ^ 186 * y3 + 2 ^ 248 * y4) =
    (a * x0 + b * y0) + 2 ^ 62 * (a * x1 + b * y1) + 2 ^ 124 * (a * x2 + b * y2) +
      2 ^ 186 * (a * x3 + b * y3) + 2 ^ 248 * (a * x4 + b * y4) := by
  simp only [Int.mul_add, Int.mul_left_comm a, Int.mul_left_comm b]
  omega

theorem add64_bind {a b : Int64} {β : Type} (k : Int64 → Option β)
    (h : -2 ^ 63 ≤ a.toInt + b.toInt ∧ a.toInt + b.toInt < 2 ^ 63) :
    (add64 a b >>= k) = k (Int64.ofInt (a.toInt + b.toInt)) := i64_bind k h

theorem sub64_bind {a b : Int64} {β : Type} (k : Int64 → Option β)
    (h : -2 ^ 63 ≤ a.toInt - b.toInt ∧ a.toInt - b.toInt < 2 ^ 63) :
    (sub64 a b >>= k) = k (Int64.ofInt (a.toInt - b.toInt)) := i64_bind k h

theorem abs64_bind {chk : Bool} {v : Int64} {β : Type} (k : Int64 → Option β) (h : -2 ^ 63 < v.toInt) :
    (abs64 chk v >>= k) = k (Int64.ofInt (v.toInt.natAbs : Int)) := by
  simp only [abs64, bind_assoc]
  rw [vcheck_bind _ (by simp only [decide_eq_true_eq]; omega)]
  simp only [Int64.lt_iff_toInt_lt, Int64.toInt_zero]
  by_cases hv : v.toInt < 0
  · simp only [hv, ite_true]
    rw [sub64_bind _ (by have := v.toInt_lt; simp only [Int64.toInt_zero]; omega)]
    simp only [Int64.toInt_zero]
    congr 2
    omega
  · simp only [hv, ite_false]
    show k v = _
    congr 1
    rw [show ((v.toInt.natAbs : Nat) : Int) = v.toInt by omega, Int64.ofInt_toInt]

theorem one_shl_62 : ((1 : Int64) <<< 62).toInt = 2 ^ 62 := by decide

theorem sar63_toInt (x : Int64) : (x >>> 63).toInt = x.toInt / 2 ^ 63 := by
  show (BitVec.sshiftRight' x.toBitVec ((63 : Int64).toBitVec.smod 64)).toInt = _
  rw [BitVec.toInt_sshiftRight']
  have : ((63 : Int64).toBitVec.smod 64).toNat = 63 := by decide
  rw [this, Int.shiftRight_eq_div_pow]
  rfl

theorem sar63 (x : Int64) : x >>> 63 = if x < 0 then -1 else 0 := by
  apply Int64.toInt_inj.mp
  rw [sar63_toInt]
  have h1 := x.le_toInt
  have h2 := x.toInt_lt
  have hm : (-1 : Int64).toInt = -1 := by decide
  split
  · rename_i h
    rw [Int64.lt_iff_toInt_lt, Int64.toInt_zero] at h
    rw [hm]; omega
  · rename_i h
    rw [Int64.lt_iff_toInt_lt, Int64.toInt_zero] at h
    rw [Int64.toInt_zero]; omega

theorem and_mask (u x : Int64) : (u &&& (x >>> 63)).toInt = if x.toInt < 0 then u.toInt else 0 := by
  rw [sar63]
  simp only [Int64.lt_iff_toInt_lt, Int64.toInt_zero]
  split
  · have : u &&& -1 = u := Int64.and_neg_one
    rw [this]
  · have : u &&& 0 = 0 := Int64.and_zero
    rw [this]; rfl

theorem toNat_toUInt64 (md : Int64) : (md.toUInt64.toNat : Int) = md.toInt % 2 ^ 64 := by
  have h1 : md.toUInt64.toNat = md.toBitVec.toNat := by rw [← UInt64.toNat_toBitVec, Int64.toBitVec_toUInt64]
  simp only [Int64.toInt, BitVec.toInt]
  rw [h1]
  have := md.toBitVec.isLt
  split <;> omega

theorem toInt_toInt64 (w : UInt64) : w.toInt64.toInt = if w.toNat < 2 ^ 63 then (w.toNat : Int) else w.toNat - 2 ^ 64 := by
  simp only [Int64.toInt, UInt64.toBitVec_toInt64, BitVec.toInt, UInt64.toNat_toBitVec]
  split <;> split <;> omega

theorem mul_mod64 (a c : Int) : (a * (c % 2 ^ 64)) % 2 ^ 62 = (a * c) % 2 ^ 62 := by
  rw [Int.mul_emod, Int.emod_emod_of_dvd _ (by decide : (2 : Int) ^ 62 ∣ 2 ^ 64), ← Int.mul_emod]

theorem corr (md : Int64) (c : Int) (inv : UInt64) (h : -2 ^ 62 ≤ md.toInt ∧ md.toInt ≤ 2 ^ 62) :
    ((md.toUInt64 - ((inv * i128_to_u64 c + md.toUInt64) &&& (0xFFFFFFFFFFFFFFFF : UInt64) >>> 2)).toInt64).toInt
      = md.toInt - ((inv.toNat : Int) * c + md.toInt) % 2 ^ 62 := by
  have hX : (((inv * i128_to_u64 c + md.toUInt64) &&& (0xFFFFFFFFFFFFFFFF : UInt64) >>> 2).toNat : Int) =
      ((inv.toNat : Int) * c + md.toInt) % 2 ^ 62 := by
    simp only [UInt64.toNat_and]
    rw [show ((0xFFFFFFFFFFFFFFFF : UInt64) >>> 2).toNat = 2 ^ 62 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
    simp only [UInt64.toNat_add, UInt64.toNat_mul, i128_to_u64, toNat_ofInt']
    rw [Nat.mod_mod_of_dvd _ (by decide : 2 ^ 62 ∣ 2 ^ 64)]
    have hmd := toNat_toUInt64 md
    have hc : ((c % 2 ^ 64).toNat : Int) = c % 2 ^ 64 := by omega
    have h2 : ((2 : Nat) : Int) = 2 := rfl
    simp only [Int.natCast_emod, Int.natCast_add, Int.natCast_mul, Int.natCast_pow, h2, hmd, hc]
    rw [Int.add_emod, Int.emod_emod_of_dvd _ (by decide : (2 : Int) ^ 62 ∣ 2 ^ 64),
      Int.emod_emod_of_dvd _ (by decide : (2 : Int) ^ 62 ∣ 2 ^ 64), mul_mod64, ← Int.add_emod]
  generalize ((inv * i128_to_u64 c + md.toUInt64) &&& (0xFFFFFFFFFFFFFFFF : UInt64) >>> 2) = X at *
  have hmd := toNat_toUInt64 md
  rw [toInt_toInt64, UInt64.toNat_sub]
  have := X.toNat_lt
  have := md.toUInt64.toNat_lt
  split <;> omega

theorem cond_bind {chk : Bool} {cd ce : Int} {m md me : Int64} {β : Type} (k : Int × Int → Option β)
    (h1 : -2 ^ 127 ≤ cd + m.toInt * md.toInt ∧ cd + m.toInt * md.toInt < 2 ^ 127)
    (h2 : -2 ^ 127 ≤ ce + m.toInt * me.toInt ∧ ce + m.toInt * me.toInt < 2 ^ 127) :
    ((if (m != 0) = true then (do
        let cd ← i128_accum_mul chk cd m md
        let ce ← i128_accum_mul chk ce m me
        pure (cd, ce))
      else pure (cd, ce) : Option (Int × Int)) >>= k) =
      k (cd + m.toInt * md.toInt, ce + m.toInt * me.toInt) := by
  by_cases hm : m = 0
  · subst hm
    simp only [bne_self_eq_false, Bool.false_eq_true, ite_false, Int64.toInt_zero, Int.zero_mul, Int.add_zero]
    rfl
  · have : (m != 0) = true := by simp [hm]
    rw [ite_eq_left_of_eq_true _ _ (eq_true this), bind_assoc, accum_bind _ h1, bind_assoc, accum_bind _ h2]
    rfl

theorem cancel (c M0 Minv m0 : Int) (hinv : (M0 * Minv) % 2 ^ 62 = 1) :
    (c + M0 * (m0 - (Minv * c + m0) % 2 ^ 62)) % 2 ^ 62 = 0 := by
  have e1 : (Minv * c + m0) % 2 ^ 62 + 2 ^ 62 * ((Minv * c + m0) / 2 ^ 62) = Minv * c + m0 := by omega
  have e2 : 1 + 2 ^ 62 * ((M0 * Minv) / 2 ^ 62) = M0 * Minv := by omega
  generalize (Minv * c + m0) / 2 ^ 62 = K at *
  generalize (M0 * Minv) / 2 ^ 62 = J at *
  have : c + M0 * (m0 - (Minv * c + m0) % 2 ^ 62) = 2 ^ 62 * (M0 * K - J * c) := by
    rw [show (Minv * c + m0) % 2 ^ 62 = Minv * c + m0 - 2 ^ 62 * K by omega]
    grind
  rw [this, Int.mul_emod_right]

theorem inv_limb (M0 R inv : Int) (h : ((M0 + 2 ^ 62 * R) * inv) % 2 ^ 62 = 1) : (M0 * inv) % 2 ^ 62 = 1 := by
  rw [show (M0 + 2 ^ 62 * R) * inv = M0 * inv + 2 ^ 62 * (R * inv) by grind, Int.add_mul_emod_self_left] at h
  exact h

theorem val_mk (a b c d e : Int64) : val ⟨a, b, c, d, e⟩ =
    a.toInt + 2 ^ 62 * b.toInt + 2 ^ 124 * c.toInt + 2 ^ 186 * d.toInt + 2 ^ 248 * e.toInt := rfl

theorem expand1 (a x0 x1 x2 x3 x4 : Int) :
    (x0 + 2 ^ 62 * x1 + 2 ^ 124 * x2 + 2 ^ 186 * x3 + 2 ^ 248 * x4) * a =
    x0 * a + 2 ^ 62 * (x1 * a) + 2 ^ 124 * (x2 * a) + 2 ^ 186 * (x3 * a) + 2 ^ 248 * (x4 * a) := by
  simp only [Int.add_mul, Int.mul_assoc]

theorem expand5_val (a b : Int) (x y : S62) :
    a * val x + b * val y =
    (a * x.v0.toInt + b * y.v0.toInt) + 2 ^ 62 * (a * x.v1.toInt + b * y.v1.toInt) +
      2 ^ 124 * (a * x.v2.toInt + b * y.v2.toInt) + 2 ^ 186 * (a * x.v3.toInt + b * y.v3.toInt) +
      2 ^ 248 * (a * x.v4.toInt + b * y.v4.toInt) := expand5 _ _ _ _ _ _ _ _ _ _ _ _

theorem expand1_val (x : S62) (m : Int) :
    val x * m = x.v0.toInt * m + 2 ^ 62 * (x.v1.toInt * m) + 2 ^ 124 * (x.v2.toInt * m) +
      2 ^ 186 * (x.v3.toInt * m) + 2 ^ 248 * (x.v4.toInt * m) := expand1 _ _ _ _ _ _

theorem sar62 (x : Int64) : (x >>> 62).toInt = x.toInt / 2 ^ 62 := by
  show (BitVec.sshiftRight' x.toBitVec ((62 : Int64).toBitVec.smod 64)).toInt = _
  rw [BitVec.toInt_sshiftRight']
  have : ((62 : Int64).toBitVec.smod 64).toNat = 62 := by decide
  rw [this, Int.shiftRight_eq_div_pow]
  rfl

theorem and_m62 (x : Int64) : (x &&& ((0xFFFFFFFFFFFFFFFF : UInt64) >>> 2).toInt64).toInt = x.toInt % 2 ^ 62 := by
  have h1 : (x &&& ((0xFFFFFFFFFFFFFFFF : UInt64) >>> 2).toInt64).toBitVec.toNat = x.toBitVec.toNat % 2 ^ 62 := by
    rw [show (x &&& ((0xFFFFFFFFFFFFFFFF : UInt64) >>> 2).toInt64).toBitVec = x.toBitVec &&& BitVec.ofNat 64 (2 ^ 62 - 1) from rfl]
    rw [BitVec.toNat_and, show (BitVec.ofNat 64 (2 ^ 62 - 1)).toNat = 2 ^ 62 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
  have h2 := x.toBitVec.isLt
  simp only [Int64.toInt, BitVec.toInt] at *
  rw [h1]
  split <;> split <;> omega

theorem and_neg1 (x : Int64) : x &&& -1 = x := Int64.and_neg_one

theorem and_zero' (x : Int64) : x &&& 0 = 0 := Int64.and_zero

theorem xor_neg1 (x : Int64) : (x ^^^ -1).toInt = -x.toInt - 1 := by
  rw [Int64.xor_neg_one, Int64.toInt_not]
  have := x.le_toInt
  have := x.toInt_lt
  apply Int.bmod_eq_of_le <;> omega

theorem xor_zero' (x : Int64) : x ^^^ 0 = x := Int64.xor_zero

theorem toInt_neg1 : (-1 : Int64).toInt = -1 := by decide

theorem shr62_eq0 (x : Int64) : (x >>> 62 == 0) = decide (x.toInt / 2 ^ 62 = 0) := by
  rw [← sar62]
  rw [Bool.eq_iff_iff]
  simp only [beq_iff_eq, decide_eq_true_eq]
  constructor
  · intro h; rw [h]; rfl
  · intro h; exact Int64.toInt_inj.mp (by rw [h]; rfl)

theorem m62_toInt : (((0xFFFFFFFFFFFFFFFF : UInt64) >>> 2).toInt64).toInt = 2 ^ 62 - 1 := by decide

theorem negm62_toInt : (-((0xFFFFFFFFFFFFFFFF : UInt64) >>> 2).toInt64).toInt = -(2 ^ 62 - 1) := by decide

theorem and_ite (x : Int64) (c : Prop) [Decidable c] : (x &&& if c then -1 else 0) = if c then x else 0 := by
  split
  · exact and_neg1 x
  · exact and_zero' x

macro "mstep" : tactic => `(tactic| first | (rw [cond_bind]; dsimp only; rotate_left; omega; omega) | rw [mul_bind] | (rw [accum_bind]; rotate_left; omega) | rw [rshift_bind] | (rw [low62_mod0, vcheck_bind]; rotate_left; simp only [decide_eq_true_eq]; omega) | (rw [to_i64_bind]; rotate_left; omega) | (rw [vcheck_bind]; rotate_left; simp only [decide_eq_true_eq]; omega) | (rw [abs64_bind]; rotate_left; omega) | (rw [sub64_bind]; rotate_left; simp (disch := omega) only [toInt_ofInt_of, one_shl_62]; omega) | (rw [vcheck_bind]; rotate_left; simp only [decide_eq_true_eq, Int64.le_iff_toInt_le]; simp (disch := omega) only [toInt_ofInt_of, one_shl_62]; omega) | (rw [add64_bind]; rotate_left; simp only [and_mask]; split <;> split <;> omega))

theorem add64_ex {a b : Int64} {β : Type} {k : Int64 → Option β} {P : β → Prop}
    (h : -2 ^ 63 ≤ a.toInt + b.toInt ∧ a.toInt + b.toInt < 2 ^ 63)
    (hk : ∀ c : Int64, c.toInt = a.toInt + b.toInt → ∃ y, k c = some y ∧ P y) :
    ∃ y, (add64 a b >>= k) = some y ∧ P y := by
  rw [add64_bind _ h]; exact hk _ (toInt_ofInt_of h)

theorem sub64_ex {a b : Int64} {β : Type} {k : Int64 → Option β} {P : β → Prop}
    (h : -2 ^ 63 ≤ a.toInt - b.toInt ∧ a.toInt - b.toInt < 2 ^ 63)
    (hk : ∀ c : Int64, c.toInt = a.toInt - b.toInt → ∃ y, k c = some y ∧ P y) :
    ∃ y, (sub64 a b >>= k) = some y ∧ P y := by
  rw [sub64_bind _ h]; exact hk _ (toInt_ofInt_of h)

theorem vcheck_ex {chk b : Bool} {β : Type} {k : Unit → Option β} {P : β → Prop} (h : b = true)
    (hk : ∃ y, k () = some y ∧ P y) : ∃ y, (vcheck chk b >>= k) = some y ∧ P y := by
  rw [vcheck_bind _ h]; exact hk

macro "nsimp" : tactic => `(tactic| simp (disch := omega) only [toInt_ofInt_of, sar62, and_m62, xor_neg1, toInt_neg1,
  Int64.toInt_zero, m62_toInt, negm62_toInt, Int.sub_zero, Int.add_zero])

macro "nstep" : tactic => `(tactic| first | (with_reducible refine add64_ex ?_ ?_; ((try nsimp); omega); intro c hc; (try simp (disch := omega) only [toInt_ofInt_of, sar62, and_m62, xor_neg1, toInt_neg1, Int64.toInt_zero, m62_toInt, negm62_toInt, Int.sub_zero, Int.add_zero, Int.sub_neg] at hc)) | (with_reducible refine sub64_ex ?_ ?_; ((try nsimp); omega); intro c hc; (try simp (disch := omega) only [toInt_ofInt_of, sar62, and_m62, xor_neg1, toInt_neg1, Int64.toInt_zero, m62_toInt, negm62_toInt, Int.sub_zero, Int.add_zero, Int.sub_neg] at hc)) | (with_reducible refine vcheck_ex ?_ ?_; (simp only [decide_eq_true_eq, ge_iff_le, Int64.le_iff_toInt_le, shr62_eq0, val_mk]; (try nsimp); omega)))

end Modinv
