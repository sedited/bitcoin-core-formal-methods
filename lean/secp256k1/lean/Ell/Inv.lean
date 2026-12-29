import Ell.Sound
import MagConst.InvSpec4

namespace MagConst

open Field Spec Modinv Group

def RV (r : Option (Option Fe)) (o : Option F) : Prop :=
  ∃ res, r = some res ∧ res.map toF = o ∧ ∀ t, res = some t → Valid t ∧ t.magnitude = 1

theorem rv_none : RV (some none) none := ⟨none, rfl, rfl, fun t h => by cases h⟩

theorem fe_sqrt_V (chk : Bool) (a : Fe) (ha : Valid a) (hm : a.magnitude ≤ 8) :
    ∃ r ret, fe_sqrt chk a = some (r, ret) ∧ Valid r ∧ r.magnitude = 1 ∧ (ret = true ↔ IsSquare (toF a)) ∧
      (ret = true → toF r = toF a ^ ((p + 1) / 4)) := by
  obtain ⟨r, ret, h1, h2, h3, -, h5, h6, -, ⟨s, hs⟩⟩ := fe_sqrt_spec chk a ha hm
  have hsq : IsSquare (toF r) := ⟨(s : F), by unfold toF; rw [← Nat.cast_mul, natF_eq]; exact hs⟩
  refine ⟨r, ret, h1, h2, h3, by rw [h5, isSq_iff]; rfl, fun h => root_unique _ _ ?_ hsq⟩
  unfold toF
  rw [sq, ← Nat.cast_mul, natF_eq]
  exact h6 h

theorem c3_val : toF ellswift_c3 = (1 - m3sqrt) / 2 := by
  have e : toF ellswift_c3 = -(C1 : F) := by
    rw [show toF ellswift_c3 = ((0x7ae96a2b657c07106e64479eac3434e99cf0497512f58995c1396c28719501ef : ℕ) : F) by
      unfold toF; congr 1, eq_neg_iff_add_eq_zero, ← Nat.cast_add, natF_zero]
    decide
  rw [e, m3sqrt_eq]
  have h2 := two_ne
  field_simp
  ring

theorem c4_val : toF ellswift_c4 = (1 + m3sqrt) / 2 := by
  have e : toF ellswift_c4 = (C1 : F) + 1 := by
    rw [show toF ellswift_c4 = ((0x851695d49a83f8ef919bb86153cbcb16630fb68aed0a766a3ec693d68e6afa41 : ℕ) : F) by
      unfold toF; congr 1, show (C1 : F) + 1 = ((C1 + 1 : ℕ) : F) by push_cast; rfl]
    exact congrArg _ (by decide)
  rw [e, m3sqrt_eq]
  have h2 := two_ne
  field_simp
  ring

theorem selB_alt (U V W : F) (n : ℕ) (hn : n < 8) :
    selB U V W n = some ((if n % 8 % 2 = n % 8 / 4 % 2 then -W else W) *
      (U * (if n % 2 = 1 then (1 + m3sqrt) / 2 else (1 - m3sqrt) / 2) + V)) := by
  interval_cases n <;>
    simp only [selB, Nat.reduceAnd, Nat.reduceMod, Nat.reduceDiv, Nat.reduceEqDiff, ↓reduceIte,
      Option.some.injEq] <;> ring

theorem tail_core (chk : Bool) (m u v k : Fe) (hm : Valid m) (mm : m.magnitude ≤ 2) (hu : Valid u)
    (mu : u.magnitude ≤ 1) (hv : Valid v) (mv : v.magnitude ≤ 2) (hk : Valid k) (mk : k.magnitude ≤ 1) :
    RV (do
      let u ← fe_mul chk u k
      let u ← fe_add chk u v
      let t ← fe_mul chk m u
      pure (some t)) (some (toF m * (toF u * toF k + toF v))) := by
  have v0 := hv.mag.1
  have u0 := hu.mag.1
  have m0 := hm.mag.1
  obtain ⟨u2, e2, v2, m2, -, f2⟩ := fe_mul_F chk u k hu hk (by omega) (by omega)
  obtain ⟨u3, e3, v3, m3, -, f3⟩ := fe_add_F chk u2 v v2 hv (by omega)
  obtain ⟨t, e4, v4, m4, -, f4⟩ := fe_mul_F chk m u3 hm v3 (by omega) (by omega)
  refine ⟨some t, ?_, ?_, fun t' h => by cases h; exact ⟨v4, m4⟩⟩
  · rw [e2, obind, e3, obind, e4, obind]; rfl
  · simp only [Option.map_some, f4, f3, f2]

theorem c3_mag : ellswift_c3.magnitude ≤ 1 := by decide

theorem c4_mag : ellswift_c4.magnitude ≤ 1 := by decide

theorem cond_cast (n : ℕ) (hn : n < 8) :
    ((n : Int) % 8 % 2 = (n : Int) % 8 / 4 % 2) ↔ (n % 8 % 2 = n % 8 / 4 % 2) := by
  interval_cases n <;> decide

theorem odd_cast (n : ℕ) (hn : n < 8) : (((n : Int) % 2 == 1) = true) ↔ n % 2 = 1 := by
  interval_cases n <;> decide

theorem inv_tail_val (chk : Bool) (s v u : Fe) (hs : Valid s) (ms : s.magnitude ≤ 8) (hv : Valid v)
    (mv : v.magnitude ≤ 2) (hu : Valid u) (mu : u.magnitude ≤ 1) (hsq : IsSquare (toF s)) (c : Int)
    (hc : 0 ≤ c ∧ c < 8) :
    RV (inv_tail chk s v u c) (selB (toF u) (toF v) (toF s ^ ((p + 1) / 4)) c.toNat) := by
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, c = (n : Int) := ⟨c.toNat, (Int.toNat_of_nonneg hc.1).symm⟩
  have hn : n < 8 := by omega
  rw [Int.toNat_natCast, selB_alt _ _ _ n hn]
  obtain ⟨m, ret, e1, vm, mm, hret, hval⟩ := fe_sqrt_V chk s hs ms
  have hr : ret = true := hret.mpr hsq
  have fm := hval hr
  obtain ⟨mn, en, vn, mgn, -, fn⟩ := fe_negate_F chk m 1 vm (by decide) (by decide) (by omega)
  have go : RV (do
      let m ← if (n : Int) % 8 % 2 = (n : Int) % 8 / 4 % 2 then fe_negate_unchecked chk m 1 else pure m
      let u ← fe_mul chk u (if ((n : Int) % 2 == 1) = true then ellswift_c4 else ellswift_c3)
      let u ← fe_add chk u v
      let t ← fe_mul chk m u
      pure (some t))
      (some ((if n % 8 % 2 = n % 8 / 4 % 2 then -toF s ^ ((p + 1) / 4) else toF s ^ ((p + 1) / 4)) *
        (toF u * (if n % 2 = 1 then (1 + m3sqrt) / 2 else (1 - m3sqrt) / 2) + toF v))) := by
    have hkv : Valid (if ((n : Int) % 2 == 1) = true then ellswift_c4 else ellswift_c3) := by
      split; exact c4_valid; exact c3_valid
    have hkm : (if ((n : Int) % 2 == 1) = true then ellswift_c4 else ellswift_c3).magnitude ≤ 1 := by
      split; exact c4_mag; exact c3_mag
    have hkf : toF (if ((n : Int) % 2 == 1) = true then ellswift_c4 else ellswift_c3) =
        (if n % 2 = 1 then (1 + m3sqrt) / 2 else (1 - m3sqrt) / 2) := by
      by_cases h : n % 2 = 1
      · rw [ite_eq_left h, ite_eq_left ((odd_cast n hn).mpr h), c4_val]
      · rw [ite_eq_right h, ite_eq_right (fun e => h ((odd_cast n hn).mp e)), c3_val]
    by_cases h1 : n % 8 % 2 = n % 8 / 4 % 2
    · rw [ite_eq_left ((cond_cast n hn).mpr h1), en, obind, ite_eq_left h1]
      obtain ⟨res, e, f, g⟩ := tail_core chk mn u v _ vn (by omega) hu mu hv mv hkv hkm
      refine ⟨res, e, ?_, g⟩
      rw [f, hkf, fn, fm]
    · rw [ite_eq_right (fun e => h1 ((cond_cast n hn).mp e)), pure_bind, ite_eq_right h1]
      obtain ⟨res, e, f, g⟩ := tail_core chk m u v _ vm (by omega) hu mu hv mv hkv hkm
      refine ⟨res, e, ?_, g⟩
      rw [f, hkf, fm]
  simp only [inv_tail]
  rw [e1, obind]
  dsimp only
  cases chk
  · simp only [Bool.false_eq_true, ite_false, pure_bind]
    exact go
  · simp only [ite_true]
    rw [hr, vbind _ rfl]
    exact go

theorem g3_F (chk : Bool) (u1 : Fe) (vu : Valid u1) (mu : u1.magnitude ≤ 1) :
    ∃ g3, (do
      let g ← fe_sqr chk u1
      let g ← fe_mul chk g u1
      fe_add_int chk g B) = some g3 ∧ Valid g3 ∧ g3.magnitude ≤ 2 ∧ toF g3 = toF u1 ^ 3 + 7 := by
  have u0 := vu.mag.1
  obtain ⟨g1, e7, v7, m7, -, f7⟩ := fe_sqr_F chk u1 vu (by omega)
  obtain ⟨g2, e8, v8, m8, -, f8⟩ := fe_mul_F chk g1 u1 v7 vu (by omega) (by omega)
  obtain ⟨g3, e9, v9, m9, -, f9⟩ := fe_add_int_F chk g2 B v8 (by omega) (by decide) (by decide)
  refine ⟨g3, by rw [e7, obind, e8, obind, e9], v9, by omega, ?_⟩
  rw [f9, f8, f7]; simp only [B]; push_cast; ring

theorem blockAr_val (h0 : H0) (chk : Bool) (s3 x1 u1 : Fe) (v6 : Valid s3) (m6 : s3.magnitude ≤ 3) (vx : Valid x1)
    (mx : x1.magnitude ≤ 1) (vu : Valid u1) (mu : u1.magnitude ≤ 1) (hs0 : toF s3 ≠ 0)
    (hs3 : toF s3 = -(toF u1 ^ 2 + toF u1 * toF x1 + toF x1 ^ 2)) (c : Int) (hc : 0 ≤ c ∧ c < 8) :
    RV (blockAr chk s3 x1 u1 c) ((sqrtB (-(toF u1 ^ 3 + 7) / (toF u1 ^ 2 + toF u1 * toF x1 + toF x1 ^ 2))).bind
      fun w => selB (toF u1) (toF x1) w c.toNat) := by
  have u0 := vu.mag.1
  obtain ⟨g1, e7, v7, m7, -, f7⟩ := fe_sqr_F chk u1 vu (by omega)
  obtain ⟨g2, e8, v8, m8, -, f8⟩ := fe_mul_F chk g1 u1 v7 vu (by omega) (by omega)
  obtain ⟨g3, e9, v9, m9, -, f9⟩ := fe_add_int_F chk g2 B v8 (by omega) (by decide) (by decide)
  have fg : toF g3 = toF u1 ^ 3 + 7 := by rw [f9, f8, f7]; simp only [B]; push_cast; ring
  obtain ⟨m4', e10, v10, m10, -, f10⟩ := fe_mul_F chk s3 g3 v6 v9 (by omega) (by omega)
  obtain ⟨sq, esq, hsq⟩ := sqOK chk m4' v10
  have hq : -(toF u1 ^ 3 + 7) / (toF u1 ^ 2 + toF u1 * toF x1 + toF x1 ^ 2) = toF s3 * toF g3 / toF s3 ^ 2 := by
    rw [fg, hs3]
    have hd : toF u1 ^ 2 + toF u1 * toF x1 + toF x1 ^ 2 ≠ 0 := fun e => hs0 (by rw [hs3, e, neg_zero])
    field_simp
  unfold blockAr
  rw [e7, obind, e8, obind, e9, obind, e10, obind, esq, obind]
  by_cases hq1 : sq = true
  · rw [hq1]
    simp only [Bool.not_true, Bool.false_eq_true, ite_false]
    have hsqv : IsSquare (toF s3 * toF g3) := by rw [← f10]; exact hsq.mp hq1
    obtain ⟨si, esi, vsi, -, msi, fsi⟩ := fe_inv_var_F chk Top.fuel (by decide) s3 v6 h0 hs0
    have msi' : si.magnitude ≤ 1 := by rw [msi]; split <;> omega
    obtain ⟨s5, e11, v11, m11, -, f11⟩ := fe_mul_F chk si g3 vsi v9 (by omega) (by omega)
    have hs5 : toF s5 = -(toF u1 ^ 3 + 7) / (toF u1 ^ 2 + toF u1 * toF x1 + toF x1 ^ 2) := by
      rw [hq, f11, fsi]; field_simp
    have hs5q : IsSquare (toF s5) := by
      rw [hs5, hq]; exact sq_div _ _ hsqv ⟨toF s3, pow_two _⟩
    rw [esi, obind, e11, obind, ← hs5, sqrtB_of_sq _ hs5q, Option.bind_some]
    exact inv_tail_val chk s5 x1 u1 v11 (by omega) vx (by omega) vu (by omega) hs5q c hc
  · rw [bool_false hq1]
    have hn : ¬ IsSquare (-(toF u1 ^ 3 + 7) / (toF u1 ^ 2 + toF u1 * toF x1 + toF x1 ^ 2)) := by
      intro h
      apply hq1
      rw [hsq, f10]
      rw [hq] at h
      have e : toF s3 * toF g3 = toF s3 * toF g3 / toF s3 ^ 2 * toF s3 ^ 2 := by field_simp
      rw [e]; exact sq_mul _ _ h ⟨toF s3, pow_two _⟩
    rw [sqrtB_of_not_sq _ hn, Option.bind_none]
    exact rv_none

end MagConst
