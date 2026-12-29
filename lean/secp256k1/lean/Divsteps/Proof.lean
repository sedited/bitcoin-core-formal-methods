import Divsteps.Impl

namespace Divsteps

def bstep (s : St) : St :=
  if s.zeta < 0 ∧ s.g % 2 = 1 then
    ⟨-s.zeta - 2, s.g, (s.g - s.f) >>> 1, s.q <<< 1, s.r <<< 1, s.q - s.u, s.r - s.v⟩
  else if s.g % 2 = 1 then
    ⟨s.zeta - 1, s.f, (s.g + s.f) >>> 1, s.u <<< 1, s.v <<< 1, s.q + s.u, s.r + s.v⟩
  else
    ⟨s.zeta - 1, s.f, s.g >>> 1, s.u <<< 1, s.v <<< 1, s.q, s.r⟩

theorem sar63_eq (z : Int64) : (z >>> 63).toUInt64 = if z < 0 then -1 else 0 := by
  have h1 := BitVec.toInt_lt (x := z.toBitVec)
  have h2 := BitVec.le_toInt (x := z.toBitVec)
  have e : z.toInt = z.toBitVec.toInt := rfl
  have hz : z < 0 ↔ z.toInt < 0 := by rw [Int64.lt_iff_toInt_lt]; simp
  apply UInt64.toBitVec_inj.mp
  apply BitVec.toInt_inj.mp
  split
  · rename_i h
    simp [Int.shiftRight_eq_div_pow]
    rw [hz] at h; omega
  · rename_i h
    simp [Int.shiftRight_eq_div_pow]
    rw [hz] at h; omega

theorem and_one_eq (g : UInt64) : g &&& 1 = if g % 2 = 1 then 1 else 0 := by
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_and, UInt64.toNat_one, Nat.and_one_is_mod]
  split
  · rename_i h
    rw [← UInt64.toNat_inj, UInt64.toNat_mod] at h
    simp at h ⊢
    omega
  · rename_i h
    rw [← UInt64.toNat_inj, UInt64.toNat_mod] at h
    simp at h ⊢
    omega

theorem xor_neg_one_sub (a : UInt64) : (a ^^^ -1) - -1 = -a := by
  apply UInt64.toBitVec_inj.mp
  simp [BitVec.not_eq_neg_add]
  grind

theorem xor_zero_sub (a : UInt64) : (a ^^^ 0) - 0 = a := by simp

theorem uand_neg_one (a : UInt64) : a &&& -1 = a := by
  apply UInt64.toBitVec_inj.mp
  simp

theorem zeta_flip (z : Int64) : ((z.toUInt64 ^^^ -1) - 1).toInt64 = -z - 2 := by
  apply Int64.toBitVec_inj.mp
  simp [BitVec.not_eq_neg_add]
  grind

theorem zeta_dec (z : Int64) : ((z.toUInt64 ^^^ 0) - 1).toInt64 = z - 1 := by
  apply Int64.toBitVec_inj.mp
  simp

theorem step_eq_bstep (s : St) : step s = bstep s := by
  rcases s with ⟨zeta, f, g, u, v, q, r⟩
  simp only [step, bstep, sar63_eq, and_one_eq]
  by_cases h1 : zeta < 0 <;> by_cases h2 : g % 2 = 1 <;>
    simp only [h1, h2, ite_true, ite_false, UInt64.neg_zero, xor_zero_sub, xor_neg_one_sub, uand_neg_one, zeta_dec,
      zeta_flip, UInt64.and_zero, UInt64.add_zero, true_and, and_true, St.mk.injEq] <;> grind

structure Sp where
  d : Int
  f : Int
  g : Int
  u : Int
  v : Int
  q : Int
  r : Int

def hddivstep (s : Sp) : Sp :=
  if 0 < s.d ∧ s.g % 2 = 1 then
    ⟨2 - s.d, s.g, (s.g - s.f) / 2, 2 * s.q, 2 * s.r, s.q - s.u, s.r - s.v⟩
  else if s.g % 2 = 1 then
    ⟨2 + s.d, s.f, (s.g + s.f) / 2, 2 * s.u, 2 * s.v, s.q + s.u, s.r + s.v⟩
  else
    ⟨2 + s.d, s.f, s.g / 2, 2 * s.u, 2 * s.v, s.q, s.r⟩

def iter {α : Type} (h : α → α) : Nat → α → α
  | 0, a => a
  | n + 1, a => h (iter h n a)

theorem iter_succ' {α : Type} (h : α → α) (n : Nat) (a : α) : iter h (n + 1) a = iter h n (h a) := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih => rw [iter, ih]; rfl

def AbsSum (x y b : Int) : Prop := x + y ≤ b ∧ x - y ≤ b ∧ -x + y ≤ b ∧ -x - y ≤ b

structure SInv (k : Nat) (F G : Int) (s : Sp) : Prop where
  fodd : s.f % 2 = 1
  fg : s.u * F + s.v * G = 2 ^ k * s.f
  gg : s.q * F + s.r * G = 2 ^ k * s.g
  det : s.u * s.r - s.v * s.q = 2 ^ k
  uv : AbsSum s.u s.v (2 ^ k)
  qr : AbsSum s.q s.r (2 ^ k)

theorem sinv_step {k : Nat} {F G : Int} {s : Sp} (h : SInv k F G s) : SInv (k + 1) F G (hddivstep s) := by
  obtain ⟨hf, h1, h2, h3, ⟨a1, a2, a3, a4⟩, ⟨b1, b2, b3, b4⟩⟩ := h
  rcases s with ⟨d, f, g, u, v, q, r⟩
  simp only at *
  have hp : (2 : Int) ^ (k + 1) = 2 * 2 ^ k := by rw [Int.pow_succ]; omega
  unfold hddivstep
  split
  · rename_i hc
    simp only at hc
    have hw : g - f = 2 * ((g - f) / 2) := by omega
    generalize (g - f) / 2 = w at *
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [AbsSum, hp] at * <;> generalize 2 ^ k = P at * <;> first | omega | grind
  · rename_i hc
    simp only at hc
    split
    · rename_i hc2
      simp only at hc2
      have hw : g + f = 2 * ((g + f) / 2) := by omega
      generalize (g + f) / 2 = w at *
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [AbsSum, hp] at * <;> generalize 2 ^ k = P at * <;> first | omega | grind
    · rename_i hc2
      simp only at hc2
      have hw : g = 2 * (g / 2) := by omega
      generalize g / 2 = w at *
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [AbsSum, hp] at * <;> generalize 2 ^ k = P at * <;> first | omega | grind

theorem pow_dvd_pow' {a b : Nat} (h : a ≤ b) : (2 : Int) ^ a ∣ 2 ^ b := by
  exact_mod_cast Int.natCast_dvd_natCast.mpr (Nat.pow_dvd_pow 2 h)

theorem mod64_dvd (x : Int) : (2 : Int) ^ 64 ∣ x % 2 ^ 64 - x :=
  ⟨-(x / 2 ^ 64), by omega⟩

theorem half_dvd {m : Nat} (hm : m + 1 ≤ 64) {D X : Int} (hD : 2 ^ (m + 1) ∣ D - X) (hX : X % 2 = 0) :
    2 ^ m ∣ (D % 2 ^ 64) / 2 - X / 2 := by
  have h1 : (2 : Int) ^ (m + 1) ∣ D % 2 ^ 64 - X := by
    have := Int.dvd_add (Int.dvd_trans (pow_dvd_pow' hm) (mod64_dvd D)) hD
    rwa [show D % 2 ^ 64 - D + (D - X) = D % 2 ^ 64 - X by omega] at this
  obtain ⟨c, hc⟩ := h1
  rw [show (2 : Int) ^ (m + 1) = 2 ^ m * 2 from Int.pow_succ _ _, Int.mul_right_comm] at hc
  refine ⟨c, ?_⟩
  generalize D % 2 ^ 64 = A at *
  generalize 2 ^ m * c = w at *
  omega

theorem dvd_weaken {m : Nat} {x : Int} (h : 2 ^ (m + 1) ∣ x) : 2 ^ m ∣ x :=
  Int.dvd_trans (pow_dvd_pow' (Nat.le_succ m)) h

theorem parity_of_dvd {m : Nat} {a b : Int} (h : 2 ^ (m + 1) ∣ a - b) : (a % 2 = 1 ↔ b % 2 = 1) := by
  obtain ⟨c, hc⟩ := Int.dvd_trans (pow_dvd_pow' (Nat.succ_le_succ (Nat.zero_le m))) h
  simp only [Int.pow_succ, Int.pow_zero, Int.one_mul] at hc
  omega

theorem ofInt_sub' (x y : Int) : BitVec.ofInt 64 (x - y) = BitVec.ofInt 64 x - BitVec.ofInt 64 y := by
  rw [Int.sub_eq_add_neg, BitVec.ofInt_add, BitVec.ofInt_neg, BitVec.sub_eq_add_neg]

theorem shl1 (a : UInt64) : (a <<< 1).toBitVec = a.toBitVec + a.toBitVec := by
  apply BitVec.toNat_inj.mp
  simp [Nat.shiftLeft_eq]
  omega

theorem toInt_of_ofInt {z : Int64} {Z : Int} (h : z.toBitVec = BitVec.ofInt 64 Z) (h1 : -2 ^ 63 ≤ Z) (h2 : Z < 2 ^ 63) :
    z.toInt = Z := by
  simp only [Int64.toInt, h, BitVec.toInt_ofInt]
  apply Int.bmod_eq_of_le <;> omega

theorem toInt_of_ofInt' {z : UInt64} {Z : Int} (h : z.toBitVec = BitVec.ofInt 64 Z) (h1 : -2 ^ 63 ≤ Z) (h2 : Z < 2 ^ 63) :
    z.toInt64.toInt = Z := by
  simp only [Int64.toInt, UInt64.toBitVec_toInt64, h, BitVec.toInt_ofInt]
  apply Int.bmod_eq_of_le <;> omega

theorem neg_iff {z : Int64} {Z : Int} (h : z.toBitVec = BitVec.ofInt 64 Z) (h1 : -2 ^ 63 ≤ Z) (h2 : Z < 2 ^ 63) :
    z < 0 ↔ Z < 0 := by
  rw [Int64.lt_iff_toInt_lt, toInt_of_ofInt h h1 h2]
  simp

theorem umod2 (a : UInt64) : a % 2 = 1 ↔ a.toNat % 2 = 1 := by
  rw [← UInt64.toNat_inj, UInt64.toNat_mod]
  simp

structure StRel (m : Nat) (s : St) (S : Sp) : Prop where
  dodd : S.d % 2 = 1
  zeta : s.zeta.toBitVec = BitVec.ofInt 64 (-(S.d + 1) / 2)
  u : s.u.toBitVec = BitVec.ofInt 64 (8 * S.u)
  v : s.v.toBitVec = BitVec.ofInt 64 (8 * S.v)
  q : s.q.toBitVec = BitVec.ofInt 64 (8 * S.q)
  r : s.r.toBitVec = BitVec.ofInt 64 (8 * S.r)
  f : 2 ^ m ∣ (s.f.toNat : Int) - S.f
  g : 2 ^ m ∣ (s.g.toNat : Int) - S.g

theorem rel_step {m : Nat} (hm : m + 1 ≤ 64) {s : St} {S : Sp} (hd1 : -2 ^ 62 ≤ S.d) (hd2 : S.d ≤ 2 ^ 62)
    (hf : S.f % 2 = 1) (h : StRel (m + 1) s S) : StRel m (bstep s) (hddivstep S) := by
  obtain ⟨hdo, hz, hu, hv, hq, hr, hF, hG⟩ := h
  rcases s with ⟨zeta, f, g, u, v, q, r⟩
  rcases S with ⟨d, F, G, U, V, Q, R⟩
  simp only at *
  have c1 : zeta < 0 ↔ 0 < d := by rw [neg_iff hz (by omega) (by omega)]; omega
  have c2 : g % 2 = 1 ↔ G % 2 = 1 := by
    rw [umod2]
    have := parity_of_dvd hG
    omega
  have hfl := UInt64.toNat_lt f
  have hgl := UInt64.toNat_lt g
  unfold bstep hddivstep
  by_cases e1 : 0 < d <;> by_cases e2 : G % 2 = 1 <;> simp only [c1, c2, e1, e2, and_true, and_false, ite_true, ite_false]
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> try dsimp only
    · omega
    · simp only [Int64.toBitVec_sub, Int64.toBitVec_neg, hz]
      rw [show -(2 - d + 1) / 2 = -(-(d + 1) / 2) - 2 by omega, ofInt_sub', BitVec.ofInt_neg]
      rfl
    · rw [shl1, hq, ← BitVec.ofInt_add]; congr 1; omega
    · rw [shl1, hr, ← BitVec.ofInt_add]; congr 1; omega
    · rw [UInt64.toBitVec_sub, hq, hu, ← ofInt_sub']; congr 1; omega
    · rw [UInt64.toBitVec_sub, hr, hv, ← ofInt_sub']; congr 1; omega
    · exact dvd_weaken hG
    · have hx := half_dvd hm (D := (g.toNat : Int) - f.toNat) (X := G - F)
        (by rw [show (g.toNat : Int) - f.toNat - (G - F) = (g.toNat - G) - (f.toNat - F) by omega]; exact Int.dvd_sub hG hF)
        (by omega)
      rwa [show ((((g - f) >>> 1).toNat : Nat) : Int) = ((g.toNat : Int) - f.toNat) % 2 ^ 64 / 2 by
        simp only [UInt64.toNat_shiftRight, UInt64.toNat_sub, Nat.shiftRight_eq_div_pow, UInt64.reduceToNat, Nat.reduceMod, Nat.reducePow]; omega]
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> try dsimp only
    · omega
    · simp only [Int64.toBitVec_sub, hz]
      rw [show -(2 + d + 1) / 2 = -(d + 1) / 2 - 1 by omega, ofInt_sub']
      rfl
    · rw [shl1, hu, ← BitVec.ofInt_add]; congr 1; omega
    · rw [shl1, hv, ← BitVec.ofInt_add]; congr 1; omega
    · exact hq
    · exact hr
    · exact dvd_weaken hF
    · have hx := half_dvd hm (D := (g.toNat : Int)) (X := G)
        (by exact hG) (by omega)
      rwa [show (((g >>> 1).toNat : Nat) : Int) = (g.toNat : Int) % 2 ^ 64 / 2 by
        simp only [UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow, UInt64.reduceToNat, Nat.reduceMod, Nat.reducePow]; omega]
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> try dsimp only
    · omega
    · simp only [Int64.toBitVec_sub, hz]
      rw [show -(2 + d + 1) / 2 = -(d + 1) / 2 - 1 by omega, ofInt_sub']
      rfl
    · rw [shl1, hu, ← BitVec.ofInt_add]; congr 1; omega
    · rw [shl1, hv, ← BitVec.ofInt_add]; congr 1; omega
    · rw [UInt64.toBitVec_add, hq, hu, ← BitVec.ofInt_add]; congr 1; omega
    · rw [UInt64.toBitVec_add, hr, hv, ← BitVec.ofInt_add]; congr 1; omega
    · exact dvd_weaken hF
    · have hx := half_dvd hm (D := (g.toNat : Int) + f.toNat) (X := G + F)
        (by rw [show (g.toNat : Int) + f.toNat - (G + F) = (g.toNat - G) + (f.toNat - F) by omega]; exact Int.dvd_add hG hF)
        (by omega)
      rwa [show ((((g + f) >>> 1).toNat : Nat) : Int) = ((g.toNat : Int) + f.toNat) % 2 ^ 64 / 2 by
        simp only [UInt64.toNat_shiftRight, UInt64.toNat_add, Nat.shiftRight_eq_div_pow, UInt64.reduceToNat, Nat.reduceMod, Nat.reducePow]; omega]
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> try dsimp only
    · omega
    · simp only [Int64.toBitVec_sub, hz]
      rw [show -(2 + d + 1) / 2 = -(d + 1) / 2 - 1 by omega, ofInt_sub']
      rfl
    · rw [shl1, hu, ← BitVec.ofInt_add]; congr 1; omega
    · rw [shl1, hv, ← BitVec.ofInt_add]; congr 1; omega
    · exact hq
    · exact hr
    · exact dvd_weaken hF
    · have hx := half_dvd hm (D := (g.toNat : Int)) (X := G)
        (by exact hG) (by omega)
      rwa [show (((g >>> 1).toNat : Nat) : Int) = (g.toNat : Int) % 2 ^ 64 / 2 by
        simp only [UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow, UInt64.reduceToNat, Nat.reduceMod, Nat.reducePow]; omega]

def sinit (zeta F G : Int) : Sp := ⟨-2 * zeta - 1, F, G, 1, 0, 0, 1⟩

def spec (zeta F G : Int) : Sp := iter hddivstep 59 (sinit zeta F G)

structure Joint (M k : Nat) (zeta : Int64) (f0 g0 : UInt64) (F G : Int) : Prop where
  rel : StRel (M - k) (iter bstep k (init zeta f0 g0)) (iter hddivstep k (sinit zeta.toInt F G))
  sinv : SInv k F G (iter hddivstep k (sinit zeta.toInt F G))
  dlo : -(2 ^ 61 + 1 + 2 * k) ≤ (iter hddivstep k (sinit zeta.toInt F G)).d
  dhi : (iter hddivstep k (sinit zeta.toInt F G)).d ≤ 2 ^ 61 + 1 + 2 * k

theorem d_step (S : Sp) : (0 < S.d ∧ (hddivstep S).d = 2 - S.d) ∨ (hddivstep S).d = 2 + S.d := by
  unfold hddivstep
  split
  · rename_i h
    exact Or.inl ⟨h.1, rfl⟩
  · split <;> exact Or.inr rfl

theorem joint {M : Nat} (hM1 : 59 ≤ M) (hM2 : M ≤ 64) {zeta : Int64} {f0 g0 : UInt64} {F G : Int}
    (hz1 : -2 ^ 60 ≤ zeta.toInt) (hz2 : zeta.toInt ≤ 2 ^ 60) (hF : F % 2 = 1)
    (hf : 2 ^ M ∣ (f0.toNat : Int) - F) (hg : 2 ^ M ∣ (g0.toNat : Int) - G) :
    ∀ k, k ≤ 59 → Joint M k zeta f0 g0 F G := by
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩ <;>
      simp only [iter, init, sinit, Nat.sub_zero, AbsSum] <;> try omega
    · rw [show -(-2 * zeta.toInt - 1 + 1) / 2 = zeta.toInt by omega]
      exact BitVec.ofInt_toInt.symm
    all_goals first | rfl | assumption | grind
  | succ k ih =>
    intro hk
    obtain ⟨hr, hs, hlo, hhi⟩ := ih (by omega)
    have hm : M - (k + 1) + 1 = M - k := by omega
    rw [← hm] at hr
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [iter]
      exact rel_step (by omega) (by omega) (by omega) hs.fodd hr
    · exact sinv_step hs
    · simp only [iter]; rcases d_step (iter hddivstep k (sinit zeta.toInt F G)) with h | h <;> omega
    · simp only [iter]; rcases d_step (iter hddivstep k (sinit zeta.toInt F G)) with h | h <;> omega

theorem loop_eq (n : Nat) : ∀ i s, i + n = 62 → loop i s = iter step n s := by
  induction n with
  | zero => intro i s h; rw [loop]; simp only [show ¬ i < 62 by omega, ite_false]; rfl
  | succ n ih =>
    intro i s h
    rw [loop]
    simp only [show i < 62 by omega, ite_true]
    rw [ih (i + 1) (step s) (by omega), iter_succ']

theorem iter_step (n : Nat) (s : St) : iter step n s = iter bstep n s := by
  rw [show step = bstep from funext step_eq_bstep]

theorem divsteps_59_iter (zeta : Int64) (f0 g0 : UInt64) :
    divsteps_59 zeta f0 g0 =
      ((iter bstep 59 (init zeta f0 g0)).zeta,
        ⟨(iter bstep 59 (init zeta f0 g0)).u.toInt64, (iter bstep 59 (init zeta f0 g0)).v.toInt64,
         (iter bstep 59 (init zeta f0 g0)).q.toInt64, (iter bstep 59 (init zeta f0 g0)).r.toInt64⟩) := by
  simp only [divsteps_59, loop_eq 59 3 _ rfl, iter_step]

theorem divsteps_59_eq_spec (zeta : Int64) (f0 g0 : UInt64) (F G : Int)
    (hz1 : -2 ^ 60 ≤ zeta.toInt) (hz2 : zeta.toInt ≤ 2 ^ 60) (hF : F % 2 = 1)
    (hf : 2 ^ 59 ∣ (f0.toNat : Int) - F) (hg : 2 ^ 59 ∣ (g0.toNat : Int) - G) :
    2 * (divsteps_59 zeta f0 g0).1.toInt + 1 = -(spec zeta.toInt F G).d ∧
    (divsteps_59 zeta f0 g0).2.u.toInt = 8 * (spec zeta.toInt F G).u ∧
    (divsteps_59 zeta f0 g0).2.v.toInt = 8 * (spec zeta.toInt F G).v ∧
    (divsteps_59 zeta f0 g0).2.q.toInt = 8 * (spec zeta.toInt F G).q ∧
    (divsteps_59 zeta f0 g0).2.r.toInt = 8 * (spec zeta.toInt F G).r := by
  obtain ⟨⟨hdo, hz, hu, hv, hq, hr, -, -⟩, hs, hlo, hhi⟩ := joint (Nat.le_refl 59) (by omega) hz1 hz2 hF hf hg 59 (Nat.le_refl 59)
  obtain ⟨-, -, -, -, ⟨a1, a2, a3, a4⟩, ⟨b1, b2, b3, b4⟩⟩ := hs
  rw [divsteps_59_iter]
  simp only [spec] at *
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [toInt_of_ofInt hz (by omega) (by omega)]; omega
  · exact toInt_of_ofInt' hu (by omega) (by omega)
  · exact toInt_of_ofInt' hv (by omega) (by omega)
  · exact toInt_of_ofInt' hq (by omega) (by omega)
  · exact toInt_of_ofInt' hr (by omega) (by omega)

theorem loop_state (zeta : Int64) (f0 g0 : UInt64) (F G : Int)
    (hz1 : -2 ^ 60 ≤ zeta.toInt) (hz2 : zeta.toInt ≤ 2 ^ 60) (hF : F % 2 = 1)
    (hf : 2 ^ 59 ∣ (f0.toNat : Int) - F) (hg : 2 ^ 59 ∣ (g0.toNat : Int) - G) (k : Nat) (hk : k ≤ 59) :
    (iter step k (init zeta f0 g0)).u.toInt64.toInt = 8 * (iter hddivstep k (sinit zeta.toInt F G)).u ∧
    (iter step k (init zeta f0 g0)).v.toInt64.toInt = 8 * (iter hddivstep k (sinit zeta.toInt F G)).v ∧
    (iter step k (init zeta f0 g0)).q.toInt64.toInt = 8 * (iter hddivstep k (sinit zeta.toInt F G)).q ∧
    (iter step k (init zeta f0 g0)).r.toInt64.toInt = 8 * (iter hddivstep k (sinit zeta.toInt F G)).r ∧
    (iter step k (init zeta f0 g0)).u.toInt64.toInt.natAbs +
      (iter step k (init zeta f0 g0)).v.toInt64.toInt.natAbs ≤ 2 ^ (k + 3) ∧
    (iter step k (init zeta f0 g0)).q.toInt64.toInt.natAbs +
      (iter step k (init zeta f0 g0)).r.toInt64.toInt.natAbs ≤ 2 ^ (k + 3) ∧
    2 ^ (k + 3) ≤ 2 ^ 62 := by
  obtain ⟨⟨-, -, hu, hv, hq, hr, -, -⟩, hs, -, -⟩ := joint (Nat.le_refl 59) (by omega) hz1 hz2 hF hf hg k hk
  obtain ⟨-, -, -, -, ⟨a1, a2, a3, a4⟩, ⟨b1, b2, b3, b4⟩⟩ := hs
  have hp : (2 : Int) ^ k ≤ 2 ^ 59 := by exact_mod_cast Nat.pow_le_pow_right (by decide) hk
  have h3 : (2 : Nat) ^ (k + 3) = 8 * 2 ^ k := by rw [Nat.pow_add]; omega
  have h3' : (2 : Nat) ^ (k + 3) ≤ 2 ^ 62 := Nat.pow_le_pow_right (by decide) (by omega)
  rw [iter_step]
  rw [toInt_of_ofInt' hu (by omega) (by omega), toInt_of_ofInt' hv (by omega) (by omega),
    toInt_of_ofInt' hq (by omega) (by omega), toInt_of_ofInt' hr (by omega) (by omega)]
  have hpn : ((2 ^ k : Nat) : Int) = 2 ^ k := by push_cast; rfl
  refine ⟨rfl, rfl, rfl, rfl, ?_, ?_, h3'⟩ <;> rw [h3] <;> omega

theorem divsteps_59_matrix (zeta : Int64) (f0 g0 : UInt64) (F G : Int)
    (hz1 : -2 ^ 60 ≤ zeta.toInt) (hz2 : zeta.toInt ≤ 2 ^ 60) (hF : F % 2 = 1)
    (hf : 2 ^ 59 ∣ (f0.toNat : Int) - F) (hg : 2 ^ 59 ∣ (g0.toNat : Int) - G) :
    (divsteps_59 zeta f0 g0).2.u.toInt * F + (divsteps_59 zeta f0 g0).2.v.toInt * G =
      2 ^ 62 * (spec zeta.toInt F G).f ∧
    (divsteps_59 zeta f0 g0).2.q.toInt * F + (divsteps_59 zeta f0 g0).2.r.toInt * G =
      2 ^ 62 * (spec zeta.toInt F G).g ∧
    (divsteps_59 zeta f0 g0).2.u.toInt * (divsteps_59 zeta f0 g0).2.r.toInt -
      (divsteps_59 zeta f0 g0).2.v.toInt * (divsteps_59 zeta f0 g0).2.q.toInt = 2 ^ 65 ∧
    (divsteps_59 zeta f0 g0).2.u.toInt.natAbs + (divsteps_59 zeta f0 g0).2.v.toInt.natAbs ≤ 2 ^ 62 ∧
    (divsteps_59 zeta f0 g0).2.q.toInt.natAbs + (divsteps_59 zeta f0 g0).2.r.toInt.natAbs ≤ 2 ^ 62 ∧
    (spec zeta.toInt F G).f % 2 = 1 := by
  obtain ⟨-, hu, hv, hq, hr⟩ := divsteps_59_eq_spec zeta f0 g0 F G hz1 hz2 hF hf hg
  obtain ⟨-, hs, -, -⟩ := joint (Nat.le_refl 59) (by omega) hz1 hz2 hF hf hg 59 (Nat.le_refl 59)
  obtain ⟨ho, h1, h2, h3, ⟨a1, a2, a3, a4⟩, ⟨b1, b2, b3, b4⟩⟩ := hs
  simp only [spec] at *
  rw [hu, hv, hq, hr]
  generalize iter hddivstep 59 (sinit zeta.toInt F G) = S at *
  refine ⟨?_, ?_, ?_, ?_, ?_, ho⟩
  · grind
  · grind
  · grind
  · omega
  · omega

def checksAt (f0 g0 : UInt64) (i : Nat) (s : St) : Prop :=
  s.f &&& 1 = 1 ∧
  s.u * f0 + s.v * g0 = s.f <<< UInt64.ofNat i ∧
  s.q * f0 + s.r * g0 = s.g <<< UInt64.ofNat i ∧
  -591 ≤ (step s).zeta ∧ (step s).zeta ≤ 591

def loopChecks (f0 g0 : UInt64) (i : Nat) (s : St) : Prop :=
  if i < 62 then checksAt f0 g0 i s ∧ loopChecks f0 g0 (i + 1) (step s) else True
termination_by 62 - i

def detCheck (t : Trans) : Prop :=
  (if 0 ≤ t.v.toInt * t.q.toInt then -2 ^ 127 + t.v.toInt * t.q.toInt ≤ t.u.toInt * t.r.toInt
   else t.u.toInt * t.r.toInt ≤ 2 ^ 127 - 1 + t.v.toInt * t.q.toInt) ∧
  t.u.toInt * t.r.toInt - t.v.toInt * t.q.toInt = 2 ^ 65

theorem loopChecks_of (f0 g0 : UInt64) (n : Nat) : ∀ i s, i + n = 62 →
    (∀ j, j < n → checksAt f0 g0 (i + j) (iter step j s)) → loopChecks f0 g0 i s := by
  induction n with
  | zero => intro i s h _; rw [loopChecks]; simp [show ¬ i < 62 by omega]
  | succ n ih =>
    intro i s h hc
    rw [loopChecks]
    simp only [show i < 62 by omega, ite_true]
    refine ⟨hc 0 (by omega), ih (i + 1) (step s) (by omega) ?_⟩
    intro j hj
    have := hc (j + 1) (by omega)
    rwa [iter_succ', show i + (j + 1) = i + 1 + j by omega] at this

theorem loopChecks_at (f0 g0 : UInt64) (j : Nat) : ∀ i s, i + j < 62 →
    loopChecks f0 g0 i s → checksAt f0 g0 (i + j) (iter step j s) := by
  induction j with
  | zero =>
    intro i s h hl
    rw [loopChecks] at hl
    simp only [show i < 62 by omega, ite_true] at hl
    exact hl.1
  | succ j ih =>
    intro i s h hl
    rw [loopChecks] at hl
    simp only [show i < 62 by omega, ite_true] at hl
    rw [iter_succ', show i + (j + 1) = i + 1 + j by omega]
    exact ih (i + 1) (step s) (by omega) hl.2

theorem tbv (a : UInt64) : a.toBitVec = BitVec.ofInt 64 (a.toNat : Int) := by
  apply BitVec.eq_of_toNat_eq
  have := a.toNat_lt
  simp only [UInt64.toNat_toBitVec, BitVec.toNat_ofInt]
  omega

theorem ofInt_congr {a b : Int} (h : (2 : Int) ^ 64 ∣ a - b) : BitVec.ofInt 64 a = BitVec.ofInt 64 b := by
  have : a % 2 ^ 64 = b % 2 ^ 64 := Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd h)
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofInt]
  omega

theorem shl_toBitVec (a : UInt64) (i : Nat) (hi : i < 64) :
    (a <<< UInt64.ofNat i).toBitVec = BitVec.ofInt 64 ((a.toNat : Int) * 2 ^ i) := by
  rw [tbv]
  apply ofInt_congr
  have h1 : (UInt64.ofNat i).toNat % 64 = i := by simp only [UInt64.toNat_ofNat']; omega
  simp only [UInt64.toNat_shiftLeft, h1, Nat.shiftLeft_eq, Int.natCast_emod, Int.natCast_mul, Int.natCast_pow]
  have := mod64_dvd ((a.toNat : Int) * 2 ^ i)
  exact this

theorem prod_check {a b x f0 g0 : UInt64} {U V Sf : Int} {j : Nat} (hj : j < 59)
    (hu : a.toBitVec = BitVec.ofInt 64 (8 * U)) (hv : b.toBitVec = BitVec.ofInt 64 (8 * V))
    (hfd : 2 ^ (64 - j) ∣ (x.toNat : Int) - Sf) (hfg : U * f0.toNat + V * g0.toNat = 2 ^ j * Sf) :
    a * f0 + b * g0 = x <<< UInt64.ofNat (3 + j) := by
  apply UInt64.toBitVec_inj.mp
  rw [shl_toBitVec _ _ (by omega), UInt64.toBitVec_add, UInt64.toBitVec_mul, UInt64.toBitVec_mul, hu, hv, tbv f0, tbv g0,
    ← BitVec.ofInt_mul, ← BitVec.ofInt_mul, ← BitVec.ofInt_add]
  apply ofInt_congr
  obtain ⟨c, hc⟩ := hfd
  have hPQ : (2 : Int) ^ (64 - j) * 2 ^ j = 2 ^ 64 := by rw [← Int.pow_add]; congr 1; omega
  have h3 : (2 : Int) ^ (3 + j) = 8 * 2 ^ j := by rw [Int.pow_add]; rfl
  refine ⟨-8 * c, ?_⟩
  rw [h3]
  generalize (2 : Int) ^ (64 - j) = Q at *
  generalize (2 : Int) ^ j = P at *
  rw [← hPQ]
  grind

theorem zinv (zeta F G : Int) (h1 : -532 ≤ zeta) (h2 : zeta ≤ 592) : ∀ k, k ≤ 59 →
    -1185 ≤ (iter hddivstep k (sinit zeta F G)).d ∧ (iter hddivstep k (sinit zeta F G)).d ≤ 1063 + 2 * k := by
  intro k
  induction k with
  | zero => intro _; simp only [iter, sinit]; omega
  | succ k ih =>
    intro hk
    have := ih (by omega)
    simp only [iter]
    rcases d_step (iter hddivstep k (sinit zeta F G)) with h | h <;> omega

theorem core_checks (zeta : Int64) (f0 g0 : UInt64) (hz1 : -2 ^ 60 ≤ zeta.toInt) (hz2 : zeta.toInt ≤ 2 ^ 60)
    (hf : f0 % 2 = 1) (j : Nat) (hj : j < 59) :
    (iter step j (init zeta f0 g0)).f &&& 1 = 1 ∧
    (iter step j (init zeta f0 g0)).u * f0 + (iter step j (init zeta f0 g0)).v * g0 =
      (iter step j (init zeta f0 g0)).f <<< UInt64.ofNat (3 + j) ∧
    (iter step j (init zeta f0 g0)).q * f0 + (iter step j (init zeta f0 g0)).r * g0 =
      (iter step j (init zeta f0 g0)).g <<< UInt64.ofNat (3 + j) := by
  have hF : (f0.toNat : Int) % 2 = 1 := by have := (umod2 f0).mp hf; omega
  have J := joint (M := 64) (zeta := zeta) (f0 := f0) (g0 := g0) (F := f0.toNat) (G := g0.toNat) (by omega) (Nat.le_refl 64) hz1 hz2 hF
    (by simp) (by simp)
  rw [iter_step]
  obtain ⟨⟨-, -, hu, hv, hq, hr, hfd, hgd⟩, hs, -, -⟩ := J j (by omega)
  refine ⟨?_, prod_check (f0 := f0) (g0 := g0) hj hu hv hfd hs.fg, prod_check (f0 := f0) (g0 := g0) hj hq hr hgd hs.gg⟩
  apply UInt64.toNat_inj.mp
  have hp := parity_of_dvd (m := 63 - j) (by rw [show 63 - j + 1 = 64 - j by omega]; exact hfd)
  have := hs.fodd
  simp only [UInt64.toNat_and, Nat.and_one_is_mod, UInt64.reduceToNat]
  omega

theorem det_of_bounds (zeta : Int64) (f0 g0 : UInt64) (hz1 : -2 ^ 60 ≤ zeta.toInt) (hz2 : zeta.toInt ≤ 2 ^ 60)
    (hf : f0 % 2 = 1) : detCheck (divsteps_59 zeta f0 g0).2 := by
  have hF : (f0.toNat : Int) % 2 = 1 := by have := (umod2 f0).mp hf; omega
  obtain ⟨-, -, hdet, hb1, hb2, -⟩ := divsteps_59_matrix zeta f0 g0 f0.toNat g0.toNat hz1 hz2 hF (by simp) (by simp)
  generalize (divsteps_59 zeta f0 g0).2 = t at *
  have p1 : (t.u.toInt * t.r.toInt).natAbs ≤ 2 ^ 124 := by
    rw [Int.natAbs_mul]
    exact Nat.le_trans (Nat.mul_le_mul (show t.u.toInt.natAbs ≤ 2 ^ 62 by omega) (show t.r.toInt.natAbs ≤ 2 ^ 62 by omega))
      (by decide)
  have p2 : (t.v.toInt * t.q.toInt).natAbs ≤ 2 ^ 124 := by
    rw [Int.natAbs_mul]
    exact Nat.le_trans (Nat.mul_le_mul (show t.v.toInt.natAbs ≤ 2 ^ 62 by omega) (show t.q.toInt.natAbs ≤ 2 ^ 62 by omega))
      (by decide)
  refine ⟨?_, hdet⟩
  generalize t.u.toInt * t.r.toInt = a at *
  generalize t.v.toInt * t.q.toInt = b at *
  split <;> omega

theorem verify_checks (zeta : Int64) (f0 g0 : UInt64) (hz1 : -532 ≤ zeta.toInt) (hz2 : zeta.toInt ≤ 592)
    (hf : f0 % 2 = 1) : loopChecks f0 g0 3 (init zeta f0 g0) ∧ detCheck (divsteps_59 zeta f0 g0).2 := by
  have hF : (f0.toNat : Int) % 2 = 1 := by have := (umod2 f0).mp hf; omega
  have J := joint (M := 64) (zeta := zeta) (f0 := f0) (g0 := g0) (F := f0.toNat) (G := g0.toNat) (by omega) (Nat.le_refl 64) (by omega) (by omega) hF
    (by simp) (by simp)
  constructor
  · apply loopChecks_of f0 g0 59 3 _ rfl
    intro j hj
    obtain ⟨c1, c2, c3⟩ := core_checks zeta f0 g0 (by omega) (by omega) hf j hj
    rw [iter_step]
    obtain ⟨⟨hdo', hz', -, -, -, -, -, -⟩, -, hlo', hhi'⟩ := J (j + 1) (by omega)
    have zi := zinv zeta.toInt f0.toNat g0.toNat hz1 hz2 j (by omega)
    have zd := d_step (iter hddivstep j (sinit zeta.toInt f0.toNat g0.toNat))
    rw [iter_step] at c1 c2 c3
    refine ⟨c1, c2, c3, ?_, ?_⟩
    · rw [step_eq_bstep, Int64.le_iff_toInt_le]
      have := toInt_of_ofInt hz' (by omega) (by omega)
      simp only [iter] at this hlo' hhi' ⊢
      rw [this]
      have e : (-591 : Int64).toInt = -591 := by decide
      rw [e]
      rcases zd with h | h <;> omega
    · rw [step_eq_bstep, Int64.le_iff_toInt_le]
      have := toInt_of_ofInt hz' (by omega) (by omega)
      simp only [iter] at this hlo' hhi' ⊢
      rw [this]
      have e : (591 : Int64).toInt = 591 := by decide
      rw [e]
      rcases zd with h | h <;> omega
  · exact det_of_bounds zeta f0 g0 (by omega) (by omega) hf

theorem g_zero (zeta F : Int) : ∀ k, (iter hddivstep k (sinit zeta F 0)).g = 0 ∧
    (iter hddivstep k (sinit zeta F 0)).d = -2 * zeta - 1 + 2 * k := by
  intro k
  induction k with
  | zero => simp [iter, sinit]
  | succ k ih =>
    obtain ⟨h1, h2⟩ := ih
    simp only [iter]
    generalize iter hddivstep k (sinit zeta F 0) = S at *
    unfold hddivstep
    rw [h1]
    simp only [Int.zero_emod, Int.zero_ne_one, and_false, ite_false]
    simp only [Int.zero_ediv, true_and]
    omega

theorem zeta_bounds (zeta : Int64) (c0a : -591 ≤ zeta - 1) (c0b : zeta - 1 ≤ 591) : -590 ≤ zeta ∧ zeta ≤ 592 := by
  have h1 := BitVec.toInt_lt (x := zeta.toBitVec)
  have h2 := BitVec.le_toInt (x := zeta.toBitVec)
  have e : zeta.toInt = zeta.toBitVec.toInt := rfl
  rw [← e] at h1 h2
  simp only [Int64.le_iff_toInt_le, Int64.toInt_sub, Int.bmod_def] at *
  simp at *
  generalize zeta.toInt = Z at *
  split at c0a <;> split at c0b <;> omega

theorem verify_checks_iff (zeta : Int64) :
    (∀ f0 g0 : UInt64, f0 % 2 = 1 → loopChecks f0 g0 3 (init zeta f0 g0)) ↔
      -532 ≤ zeta.toInt ∧ zeta.toInt ≤ 592 := by
  constructor
  · intro h
    have hl := h 1 0 (by decide)
    have c0 := loopChecks_at 1 0 0 3 _ (by omega) hl
    obtain ⟨-, -, -, c0a, c0b⟩ := c0
    have e0 : (step (iter step 0 (init zeta 1 0))).zeta = zeta - 1 := by
      rw [step_eq_bstep]; simp [iter, init, bstep]
    rw [e0] at c0a c0b
    have hb := zeta_bounds zeta c0a c0b
    rw [Int64.le_iff_toInt_le, Int64.le_iff_toInt_le] at hb
    have e1 : (-590 : Int64).toInt = -590 := by decide
    have e2 : (592 : Int64).toInt = 592 := by decide
    rw [e1, e2] at hb
    refine ⟨?_, hb.2⟩
    have c58 := loopChecks_at 1 0 58 3 _ (by omega) hl
    obtain ⟨-, -, -, c58a, -⟩ := c58
    rw [show step (iter step 58 (init zeta 1 0)) = iter step 59 (init zeta 1 0) from rfl, iter_step] at c58a
    obtain ⟨⟨-, hz, -, -, -, -, -, -⟩, -, hlo, hhi⟩ := joint (M := 64) (F := 1) (G := 0) (zeta := zeta) (f0 := 1) (g0 := 0)
      (by omega) (Nat.le_refl 64) (by omega) (by omega) (by decide) (by decide) (by decide) 59 (by omega)
    have := toInt_of_ofInt hz (by omega) (by omega)
    rw [Int64.le_iff_toInt_le, this] at c58a
    have e3 : (-591 : Int64).toInt = -591 := by decide
    rw [e3] at c58a
    have := (g_zero zeta.toInt 1 59).2
    omega
  · intro h f0 g0 hf
    exact (verify_checks zeta f0 g0 h.1 h.2 hf).1

theorem zeta_bounds_flip (zeta : Int64) (c0a : -591 ≤ -zeta - 2) (c0b : -zeta - 2 ≤ 591) :
    -593 ≤ zeta.toInt ∧ zeta.toInt ≤ 589 := by
  have h1 := BitVec.toInt_lt (x := zeta.toBitVec)
  have h2 := BitVec.le_toInt (x := zeta.toBitVec)
  have e : zeta.toInt = zeta.toBitVec.toInt := rfl
  rw [← e] at h1 h2
  simp only [Int64.le_iff_toInt_le, Int64.toInt_sub, Int64.toInt_neg, Int.bmod_def] at *
  simp at *
  generalize zeta.toInt = Z at *
  split at c0a <;> split at c0b <;> omega

theorem zeta_first (zeta : Int64) (f0 g0 : UInt64) (h1 : -591 ≤ (step (init zeta f0 g0)).zeta)
    (h2 : (step (init zeta f0 g0)).zeta ≤ 591) : -2 ^ 60 ≤ zeta.toInt ∧ zeta.toInt ≤ 2 ^ 60 := by
  rw [step_eq_bstep] at h1 h2
  simp only [bstep, init] at h1 h2
  by_cases c : zeta < 0 ∧ g0 % 2 = 1
  · simp only [c, and_self, ite_true] at h1 h2
    have := zeta_bounds_flip zeta h1 h2
    omega
  · by_cases c2 : g0 % 2 = 1
    · have hz0 : ¬ zeta < 0 := fun h => c ⟨h, c2⟩
      simp only [c2, hz0, and_true, ite_true, ite_false] at h1 h2
      have := zeta_bounds zeta h1 h2
      rw [Int64.le_iff_toInt_le, Int64.le_iff_toInt_le] at this
      have e1 : (-590 : Int64).toInt = -590 := by decide
      have e2 : (592 : Int64).toInt = 592 := by decide
      rw [e1, e2] at this
      omega
    · simp only [c2, and_false, ite_false] at h1 h2
      have := zeta_bounds zeta h1 h2
      rw [Int64.le_iff_toInt_le, Int64.le_iff_toInt_le] at this
      have e1 : (-590 : Int64).toInt = -590 := by decide
      have e2 : (592 : Int64).toInt = 592 := by decide
      rw [e1, e2] at this
      omega

theorem loopChecks_iff (zeta : Int64) (f0 g0 : UInt64) :
    loopChecks f0 g0 3 (init zeta f0 g0) ↔
      f0 % 2 = 1 ∧ ∀ j, j < 59 → -591 ≤ (iter step (j + 1) (init zeta f0 g0)).zeta ∧
        (iter step (j + 1) (init zeta f0 g0)).zeta ≤ 591 := by
  constructor
  · intro h
    refine ⟨?_, fun j hj => ?_⟩
    · obtain ⟨c, -⟩ := loopChecks_at f0 g0 0 3 _ (by omega) h
      have := and_one_eq f0
      simp only [iter, init] at c
      rw [c] at this
      split at this
      · assumption
      · exact absurd this (by decide)
    · obtain ⟨-, -, -, a, b⟩ := loopChecks_at f0 g0 j 3 _ (by omega) h
      exact ⟨a, b⟩
  · intro ⟨hf, hz⟩
    obtain ⟨hz1, hz2⟩ := zeta_first zeta f0 g0 (hz 0 (by omega)).1 (hz 0 (by omega)).2
    apply loopChecks_of f0 g0 59 3 _ rfl
    intro j hj
    obtain ⟨c1, c2, c3⟩ := core_checks zeta f0 g0 hz1 hz2 hf j hj
    exact ⟨c1, c2, c3, (hz j hj).1, (hz j hj).2⟩

theorem detCheck_of_loopChecks (zeta : Int64) (f0 g0 : UInt64) (h : loopChecks f0 g0 3 (init zeta f0 g0)) :
    detCheck (divsteps_59 zeta f0 g0).2 := by
  obtain ⟨hf, hz⟩ := (loopChecks_iff zeta f0 g0).mp h
  obtain ⟨hz1, hz2⟩ := zeta_first zeta f0 g0 (hz 0 (by omega)).1 (hz 0 (by omega)).2
  exact det_of_bounds zeta f0 g0 hz1 hz2 hf

def batches (fs gs : Nat → UInt64) : Nat → Int64
  | 0 => -1
  | j + 1 => (divsteps_59 (batches fs gs j) (fs j) (gs j)).1

theorem caller_zeta (fs gs : Nat → UInt64) (hf : ∀ j, fs j % 2 = 1) :
    ∀ j : Nat, j ≤ 10 → -(59 * (j : Int) + 1) ≤ (batches fs gs j).toInt ∧ (batches fs gs j).toInt ≤ 59 * (j : Int) - 1 := by
  intro j
  induction j with
  | zero => intro _; simp only [batches]; decide
  | succ j ih =>
    intro hj
    obtain ⟨l, u⟩ := ih (by omega)
    have hF : ((fs j).toNat : Int) % 2 = 1 := by have := (umod2 (fs j)).mp (hf j); omega
    obtain ⟨hz, -⟩ := divsteps_59_eq_spec (batches fs gs j) (fs j) (gs j) (fs j).toNat (gs j).toNat
      (by omega) (by omega) hF (by simp) (by simp)
    simp only [batches]
    have key : ∀ k, k ≤ 59 →
        -(2 * (59 * (j : Int) + k)) + 1 ≤ (iter hddivstep k (sinit (batches fs gs j).toInt (fs j).toNat (gs j).toNat)).d ∧
        (iter hddivstep k (sinit (batches fs gs j).toInt (fs j).toNat (gs j).toNat)).d ≤ 2 * (59 * (j : Int) + k) + 1 := by
      intro k
      induction k with
      | zero => intro _; simp only [iter, sinit]; omega
      | succ k ihk =>
        intro hk
        have := ihk (by omega)
        simp only [iter]
        rcases d_step (iter hddivstep k (sinit (batches fs gs j).toInt (fs j).toNat (gs j).toNat)) with h | h <;> omega
    have := key 59 (Nat.le_refl 59)
    simp only [spec] at hz
    omega

end Divsteps
