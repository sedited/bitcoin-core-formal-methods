import MagConst.Ladder
import MagConst.OddG
import MagConst.Half
import Ecmult.Correct

namespace MagConst

open Field Spec Modinv Group Ecmult Scalar

theorem noYs7 (Cv : F) (hCv : Cv ≠ 0) : NoYs (7 * Cv ^ 6) := by
  intro C hC
  rw [show (7 : F) * Cv ^ 6 * C ^ 6 = 7 * (Cv * C) ^ 6 by ring]
  exact noY_7 _ (mul_ne_zero hCv hC)

theorem ord7 (Cv : F) (hCv : Cv ≠ 0) : Ord (7 * Cv ^ 6) := by
  intro A hA k h0 hk
  obtain ⟨A', rfl⟩ := (psi 7 Cv seven_ne hCv).surjective A
  rw [← map_nsmul]
  intro h
  have hA' : A' ≠ 0 := by rintro rfl; exact hA (map_zero _)
  apply nsmul_ne_zero A' hA' k h0 hk
  apply (psi 7 Cv seven_ne hCv).injective
  rw [h, map_zero]

theorem psi_rescale (C Z X Y : F) (hC : C ≠ 0) (hZ : Z ≠ 0) (P : Pt 7)
    (h : ptJ (7 * C ^ 6) X Y Z = psi 7 C seven_ne hC P) :
    ptJ (7 * (C * Z) ^ 6) X Y 1 = psi 7 (C * Z) seven_ne (mul_ne_zero hC hZ) P := by
  have hP : P = ptJ 7 X Y (Z * C) := by
    apply (psi 7 C seven_ne hC).injective
    rw [← h, psi_ptJ, mul_div_cancel_right₀ _ hC]
  rw [hP, psi_ptJ]
  have e : Z * C / (C * Z) = 1 := by field_simp
  rw [e, show (7 : F) * (C * Z) ^ 6 = 7 * (C * Z) ^ 6 from rfl]

theorem psi_unscale (C Zg X Y Z : F) (hC : C ≠ 0) (hZg : Zg ≠ 0) (Q : Pt 7)
    (h : ptJ (7 * (C * Zg) ^ 6) X Y Z = psi 7 (C * Zg) seven_ne (mul_ne_zero hC hZg) Q) :
    ptJ (7 * C ^ 6) X Y (Z * Zg) = psi 7 C seven_ne hC Q := by
  have hQ : Q = ptJ 7 X Y (Z * (C * Zg)) := by
    apply (psi 7 (C * Zg) seven_ne (mul_ne_zero hC hZg)).injective
    rw [← h, psi_ptJ, mul_div_cancel_right₀ _ (mul_ne_zero hC hZg)]
  rw [hQ, psi_ptJ]
  congr 1
  field_simp

theorem range_check_spec (chk : Bool) (v : Sc) (hv : sval v < N) (hv' : sval v < 2 ^ 129) :
    ∀ fuel i, i + fuel = 256 → 129 ≤ i → range_check chk v fuel i = some () := by
  intro fuel
  induction fuel with
  | zero => intro i _ _; rfl
  | succ f ih =>
    intro i hi h1
    have ho : (UInt32.ofNat i).toNat = i := by simp; omega
    have hc : (1 : UInt32).toNat = 1 := rfl
    obtain ⟨b, eb, hb⟩ := get_bits_limb32_spec chk v (UInt32.ofNat i) 1 hv (by rw [hc]; decide) (by rw [hc]; decide)
      (by rw [ho, hc]; omega) (by rw [ho, hc]; omega)
    rw [ho, hc] at hb
    have hb0 : b = 0 := by
      apply UInt32.toNat_inj.mp
      rw [hb, UInt32.toNat_zero]
      have : sval v / 2 ^ i = 0 := Nat.div_eq_of_lt (lt_of_lt_of_le hv' (Nat.pow_le_pow_right (by decide) h1))
      rw [this]
    rw [range_check, ite_eq_left (by omega), eb, obind, hb0, vbind _ (show ((0 : UInt32) == 0) = true from rfl)]
    exact ih (i + 1) (by omega) (by omega)

theorem mapM_some {α β : Type} [Inhabited α] [Inhabited β] (f : α → Option β) :
    ∀ l : List α, (∀ j, j < l.length → ∃ y, f (l.getD j default) = some y) →
      ∃ l', l.mapM f = some l' ∧ l'.length = l.length ∧ ∀ j, j < l.length → f (l.getD j default) = some (l'.getD j default) := by
  intro l
  induction l with
  | nil => intro _; exact ⟨[], rfl, rfl, fun j hj => absurd hj (by simp)⟩
  | cons x xs ih =>
    intro h
    obtain ⟨y, hy⟩ := h 0 (by simp)
    obtain ⟨ys, hys, hl, hjs⟩ := ih (fun j hj => by
      obtain ⟨z, hz⟩ := h (j + 1) (by simp; omega)
      exact ⟨z, by simpa using hz⟩)
    refine ⟨y :: ys, ?_, by simp [hl], fun j hj => ?_⟩
    · simp only [List.mapM_cons]
      simp only [List.getD_cons_zero] at hy
      rw [hy, obind, hys]
      rfl
    · cases j with
      | zero => simpa using hy
      | succ j => simpa using hjs j (by simp at hj ⊢; omega)

theorem lambda_tab (chk : Bool) (C : F) (hC : C ≠ 0) (P : Pt (7 * C ^ 6)) (pre : List Ge) (ht : CTab (7 * C ^ 6) P pre) :
    ∃ pl, pre.mapM (ge_mul_lambda chk) = some pl ∧ CTab (7 * C ^ 6) (lambda • P) pl := by
  have hb : (7 : F) * C ^ 6 ≠ 0 := mul_ne_zero seven_ne (pow_ne_zero 6 hC)
  obtain ⟨pl, e, hl, hj⟩ := mapM_some (ge_mul_lambda chk) pre (fun j hj => by
    obtain ⟨r, er, -⟩ := ge_mul_lambda_spec chk _ hb (pre.getD j default) (ht.ok j (by rw [← ht.lp]; exact hj))
    exact ⟨r, er⟩)
  have key : ∀ j, j < 16 → GeOK (pl.getD j default) ∧ (pl.getD j default).infinity = 0 ∧
      (pl.getD j default).y.magnitude ≤ 1 ∧ GeOn (7 * C ^ 6) (pl.getD j default) ∧
      toPt (7 * C ^ 6) (pl.getD j default) = (2 * j + 1) • (lambda • P) := by
    intro j hj16
    have hj' : j < pre.length := by rw [ht.lp]; exact hj16
    obtain ⟨r, er, hr, ri, ry, -, -, -, hon, hpt⟩ := ge_mul_lambda_spec chk _ hb (pre.getD j default) (ht.ok j hj16)
    have hrr : r = pl.getD j default := by
      have := hj j hj'
      rw [er] at this
      exact Option.some.inj this
    subst hrr
    refine ⟨hr, by rw [ri]; exact ht.inf j hj16, by rw [ry]; exact ht.my j hj16, hon (ht.on j hj16), ?_⟩
    rw [hpt, ← lambda_E h1_holds C hC, ht.pt j hj16, ← mul_nsmul, ← mul_nsmul, Nat.mul_comm]
  exact ⟨pl, e, ⟨by rw [hl, ht.lp], fun j h => (key j h).1, fun j h => (key j h).2.1, fun j h => (key j h).2.2.1,
    fun j h => (key j h).2.2.2.1, fun j h => (key j h).2.2.2.2⟩⟩

theorem scal_ident (q KVv h r1 r2 v1 v2 s : ℕ) (hs : s = (q + KVv) % N) (hK : KVv = (2 ^ 129 - 1) * (1 + LAM) % N)
    (hh : h = (s + s % 2 * N) / 2) (hr : (r1 + r2 * LAM) % N = h) (hv1 : v1 = (r1 + 2 ^ 128) % N)
    (hv2 : v2 = (r2 + 2 ^ 128) % N) :
    ((2 * (v1 : ℤ) + 1 - 2 ^ 130) + (2 * (v2 : ℤ) + 1 - 2 ^ 130) * (Spec.lambda : ℤ)) % (n : ℤ) = (q : ℤ) % (n : ℤ) := by
  rw [← ZMod.intCast_eq_intCast_iff']
  have c1 : (v1 : ZMod n) = (r1 : ZMod n) + 2 ^ 128 := by
    rw [hv1, ← n_eq_N, ZMod.natCast_mod]; push_cast; ring
  have c2 : (v2 : ZMod n) = (r2 : ZMod n) + 2 ^ 128 := by
    rw [hv2, ← n_eq_N, ZMod.natCast_mod]; push_cast; ring
  have c3 : (h : ZMod n) = (r1 : ZMod n) + (r2 : ZMod n) * (Spec.lambda : ZMod n) := by
    rw [← hr, ← n_eq_N, ZMod.natCast_mod, ← LAM_eq]; push_cast; ring
  have c4 : 2 * (h : ZMod n) = (s : ZMod n) := by
    have e : 2 * h = s + s % 2 * N := by
      rw [hh]
      have : (s + s % 2 * N) % 2 = 0 := by simp only [N] at *; omega
      omega
    have := congrArg (fun x : ℕ => (x : ZMod n)) e
    simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat] at this
    rw [this, ← n_eq_N, ZMod.natCast_self, mul_zero, add_zero]
  have c5 : (s : ZMod n) = (q : ZMod n) + (KVv : ZMod n) := by
    rw [hs, ← n_eq_N, ZMod.natCast_mod]; push_cast; ring
  have c6 : (KVv : ZMod n) = (2 ^ 129 - 1) * (1 + (Spec.lambda : ZMod n)) := by
    rw [hK, ← n_eq_N, ZMod.natCast_mod, ← LAM_eq]
    rw [Nat.cast_mul, Nat.cast_add, Nat.cast_sub (by decide)]
    push_cast; ring
  push_cast
  rw [c1, c2]
  linear_combination c4 + c5 + c6 - 2 * c3

theorem mem_getD_ok {α : Type} [Inhabited α] (l : List α) (P : α → Prop) (h : ∀ j, j < l.length → P (l.getD j default)) :
    ∀ g ∈ l, P g := by
  intro g hg
  obtain ⟨j, hj, e⟩ := List.mem_iff_getElem.mp hg
  have := h j hj
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some] at this
  rw [← e]; exact this

theorem ecmult_const_gej_spec (chk : Bool) (Cv : F) (hCv : Cv ≠ 0) (a : Ge) (ha : GeOK a)
    (hon : GeOn (7 * Cv ^ 6) a) (q : Sc) (hq : sval q < N) :
    ∃ r, ecmult_const_gej chk a q = some r ∧ GejOK r ∧ JOn (7 * Cv ^ 6) r ∧
      toPtJ (7 * Cv ^ 6) r = (sval q) • toPt (7 * Cv ^ 6) a := by
  have hb0 : (7 : F) * Cv ^ 6 ≠ 0 := mul_ne_zero seven_ne (pow_ne_zero 6 hCv)
  by_cases ai : a.infinity = 0
  swap
  · obtain ⟨r, er, hr, ri, -, -, -⟩ := gej_set_infinity_spec chk
    refine ⟨r, ?_, hr, fun h => absurd h (by rw [ri]; decide), ?_⟩
    · simp only [ecmult_const_gej]
      rw [ge_is_infinity_spec chk a ha, obind, ite_eq_left (by simp [ai])]
      exact er
    · rw [toPtJ_inf (by rw [ri]; decide), toPt_inf ai]; exact (nsmul_zero _).symm
  obtain ⟨s, es, hsv⟩ := add_spec chk q const_K hq (by rw [sv_K]; exact K_lt)
  have hsl : sval s < N := by rw [hsv]; exact Nat.mod_lt _ (by decide)
  obtain ⟨h, eh, hhv, hhl⟩ := scalar_half_spec chk s hsl
  obtain ⟨r1, r2, esp, hr1, hr2, hrr, b1, b2⟩ := split_lambda_spec chk h hhl
  obtain ⟨v1, ev1, hv1v⟩ := add_spec chk r1 S_OFFSET hr1 (by rw [sv_off]; decide)
  obtain ⟨v2, ev2, hv2v⟩ := add_spec chk r2 S_OFFSET hr2 (by rw [sv_off]; decide)
  have hv1l : sval v1 < 2 ^ 129 := by
    rw [hv1v, sv_off]; exact split_offset _ hr1 (split_lambda_128 _ K1B (by decide) b1)
  have hv2l : sval v2 < 2 ^ 129 := by
    rw [hv2v, sv_off]; exact split_offset _ hr2 (split_lambda_128 _ K2B (by decide) b2)
  have hv1N : sval v1 < N := by rw [hv1v]; exact Nat.mod_lt _ (by decide)
  have hv2N : sval v2 < N := by rw [hv2v]; exact Nat.mod_lt _ (by decide)
  have rc1 := range_check_spec chk v1 hv1N hv1l 127 129 rfl le_rfl
  have rc2 := range_check_spec chk v2 hv2N hv2l 127 129 rfl le_rfl
  obtain ⟨r0, er0, hr0, r0i, -, -, -, hr0on, hr0pt⟩ := gej_set_ge_spec chk (7 * Cv ^ 6) a ha
  have r0inf : r0.infinity = 0 := by rw [r0i]; exact ai
  obtain ⟨pre, zr, z, eot, plen, zlen, vz, mz, z0, pok, zok, ppt⟩ :=
    odd_table_specG chk (7 * Cv ^ 6) hb0 (noYs7 Cv hCv) (ord7 Cv hCv) r0 hr0 (hr0on hon) r0inf
  obtain ⟨out, eg, olen, ohyp⟩ := ge_table_set_globalz_spec chk (7 * Cv ^ 6) pre zr (by rw [plen]; decide)
    (by rw [plen, zlen]) (mem_getD_ok pre GeOK (fun j hj => (pok j (by rw [plen] at hj; exact hj)).1))
    (fun j hj => (pok j (by rw [plen] at hj; omega)).2) (fun j hj => zok j (by rw [plen] at hj; exact hj))
  have hmy := globalz_mag eg
  obtain ⟨A7, hA7⟩ := (psi 7 Cv seven_ne hCv).surjective (toPt (7 * Cv ^ 6) a)
  have hA0 : A7 ≠ 0 := by
    rintro rfl
    rw [map_zero, toPt_fin ai, ptJ_some hb0 one_ne_zero (hon ai)] at hA7
    exact WeierstrassCurve.Affine.Point.some_ne_zero _ hA7.symm
  set K := Cv * toF z with hKdef
  have hK : K ≠ 0 := mul_ne_zero hCv z0
  have hbK : (7 : F) * K ^ 6 ≠ 0 := mul_ne_zero seven_ne (pow_ne_zero 6 hK)
  have hta : CTab (7 * K ^ 6) (psi 7 K seven_ne hK A7) out := by
    have hpt : ∀ j, j < 16 → ptJ (7 * K ^ 6) (toF (out.getD j default).x) (toF (out.getD j default).y) 1 =
        psi 7 K seven_ne hK ((2 * j + 1) • A7) := by
      intro j hj
      obtain ⟨-, fx, fy, -⟩ := ohyp j (by rw [plen]; exact hj)
      rw [plen] at fx fy
      have e := ppt j hj
      rw [← fx, ← fy, hr0pt, ← hA7, ← map_nsmul] at e
      exact psi_rescale Cv (toF z) _ _ hCv z0 _ e
    have hinf : ∀ j, j < 16 → (out.getD j default).infinity = 0 := by
      intro j hj
      obtain ⟨-, -, -, fi⟩ := ohyp j (by rw [plen]; exact hj)
      rw [fi]; exact (pok j hj).2
    refine ⟨by rw [olen, plen], fun j hj => (ohyp j (by rw [plen]; exact hj)).1, hinf,
      fun j hj => hmy j (by rw [olen, plen]; exact hj), fun j hj hi => ?_, fun j hj => ?_⟩
    · have hne : ptJ (7 * K ^ 6) (toF (out.getD j default).x) (toF (out.getD j default).y) 1 ≠ 0 := by
        rw [hpt j hj]
        intro e
        apply nsmul_ne_zero A7 hA0 (2 * j + 1) (by omega) (by unfold n; omega)
        apply (psi 7 K seven_ne hK).injective
        rw [e, map_zero]
      exact (onJ_of_ptJ_ne hne).2
    · rw [toPt_fin (hinf j hj), hpt j hj, map_nsmul]
  obtain ⟨pl, epl, htl⟩ := lambda_tab chk K hK _ out hta
  obtain ⟨rl, erl, hrl, hrlon, hrlpt⟩ := const_ladder_spec chk (7 * K ^ 6) hbK (noY_7 K hK) _ _ out pl hta htl v1 v2
    hv1N hv2N (by omega) (by omega) r0
  have hrlz := hrl.mz
  obtain ⟨zf, ezf, vzf, mzf, -, fzf⟩ := fe_mul_F chk rl.z z hrl.z vz (by omega) (by omega)
  have hres : GejOK { rl with z := zf } := gejOK_mk hrl.x hrl.y vzf hrl.mx hrl.my (by omega) hrl.inf
  set Xs : ℤ := (2 * (sval v1 : ℤ) + 1 - 2 ^ 130) + (2 * (sval v2 : ℤ) + 1 - 2 ^ 130) * (Spec.lambda : ℤ)
  have hX : Xs • A7 = (sval q : ℤ) • A7 := by
    apply zsmul_congr
    exact scal_ident (sval q) KV (sval h) (sval r1) (sval r2) (sval v1) (sval v2) (sval s) (by rw [hsv, sv_K]) K_def
      hhv hrr (by rw [hv1v, sv_off]) (by rw [hv2v, sv_off])
  have hQ : toPtJ (7 * K ^ 6) rl = psi 7 K seven_ne hK ((sval q) • A7) := by
    rw [hrlpt, ← natCast_zsmul A7 (sval q), ← hX]
    simp only [Xs]
    rw [add_zsmul, map_add, map_zsmul, map_zsmul, mul_comm _ ((Spec.lambda : ℕ) : ℤ), mul_zsmul, natCast_zsmul]
    rw [smul_comm (Spec.lambda) (2 * (sval v2 : ℤ) + 1 - 2 ^ 130) (psi 7 K seven_ne hK A7)]
  refine ⟨{ rl with z := zf }, ?_, hres, ?_, ?_⟩
  · simp only [ecmult_const_gej]
    rw [ge_is_infinity_spec chk a ha, obind, ite_eq_right (by simp [ai]), es, obind, eh, obind, esp, obind, ev1, obind,
      ev2, obind]
    cases chk
    · simp only [Bool.false_eq_true, ite_false]
      rw [er0, obind, odd_multiples_table_globalz, show CTABLE = 16 from rfl, eot, obind]
      dsimp only
      rw [eg, obind, pure_bind]
      dsimp only
      rw [epl, obind, erl, obind, ezf, obind]
      rfl
    · simp only [ite_true]
      rw [rc1, obind, rc2, obind, er0, obind, odd_multiples_table_globalz, show CTABLE = 16 from rfl, eot, obind]
      dsimp only
      rw [eg, obind, pure_bind]
      dsimp only
      rw [epl, obind, erl, obind, ezf, obind]
      rfl
  · intro hi
    obtain ⟨hz, ho⟩ := hrlon hi
    refine ⟨by show toF zf ≠ 0; rw [fzf]; exact mul_ne_zero hz z0, ?_⟩
    show OnJ (7 * Cv ^ 6) (toF rl.x) (toF rl.y) (toF zf)
    rw [fzf]
    unfold OnJ at ho ⊢
    rw [hKdef] at ho
    linear_combination ho
  · rw [← hA7, ← map_nsmul]
    by_cases hi : rl.infinity = 0
    · rw [toPtJ_fin (a := { rl with z := zf }) hi]
      show ptJ (7 * Cv ^ 6) (toF rl.x) (toF rl.y) (toF zf) = _
      rw [toPtJ_fin hi] at hQ
      rw [fzf]
      exact psi_unscale Cv (toF z) _ _ _ hCv z0 _ hQ
    · rw [toPtJ_inf (a := { rl with z := zf }) hi]
      rw [toPtJ_inf hi] at hQ
      have : (sval q) • A7 = 0 := by
        apply (psi 7 K seven_ne hK).injective
        rw [← hQ, map_zero]
      rw [this, map_zero]

end MagConst
