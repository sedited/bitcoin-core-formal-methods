import Ecmult.Wnafs

namespace Ecmult

open Field Spec Modinv Group Scalar Wnaf

theorem max_bits_ge (b x : ℤ) : b ≤ max_bits b x ∧ x ≤ max_bits b x ∧ (max_bits b x = b ∨ max_bits b x = x) := by
  unfold max_bits
  split <;> omega

theorem wsum_to (x : ℕ → ℤ) (k : ℕ) (bx : ℤ) (hk : k ≤ 129) (hb : bx ≤ k)
    (hz : ∀ i : ℕ, i < 129 → bx ≤ i → x i = 0) : wsum x k = wsum x 129 := by
  rw [show (129 : ℕ) = k + (129 - k) by omega, wsum_zero_tail x k (129 - k) (fun i h1 h2 => hz i (by omega) (by omega))]

theorem final_spec (chk : Bool) (r : Gej) (Zfe : Fe) (hr : GejOK r) (zv : Valid Zfe) (zm : Zfe.magnitude ≤ 8)
    (hZ : toF Zfe ≠ 0) (hon : JOn (7 * toF Zfe ^ 6) r) (Q : Pt 7)
    (hpt : toPtJ (7 * toF Zfe ^ 6) r = psi 7 (toF Zfe) seven_ne hZ Q) :
    ∃ res, (gej_is_infinity chk r >>= fun inf => if inf == 0 then (fe_mul chk r.z Zfe >>= fun z => pure { r with z := z })
      else pure r) = some res ∧ GejOK res ∧ JOn 7 res ∧ toPtJ 7 res = Q := by
  rw [gej_is_infinity_spec chk r hr, obind]
  by_cases hi : r.infinity = 0
  · rw [ite_eq_left (by simp [hi])]
    obtain ⟨z, ez, vz, mz, -, fz⟩ := fe_mul_F chk r.z Zfe hr.z zv (by have := hr.mz; omega) zm
    obtain ⟨z0, o⟩ := hon hi
    rw [ez, obind]
    refine ⟨_, rfl, ⟨hr.x, hr.y, vz, hr.mx, hr.my, by rw [mz], hr.inf⟩, fun _ => ⟨?_, ?_⟩, ?_⟩
    · show toF z ≠ 0
      rw [fz]; exact mul_ne_zero z0 hZ
    · show OnJ 7 (toF r.x) (toF r.y) (toF z)
      rw [fz]
      unfold OnJ at o ⊢
      linear_combination o
    · apply (psi 7 (toF Zfe) seven_ne hZ).injective
      rw [← hpt, toPtJ_fin hi, toPtJ_fin (show ({ r with z := z } : Gej).infinity = 0 from hi), psi_ptJ]
      show ptJ (7 * toF Zfe ^ 6) (toF r.x) (toF r.y) (toF z / toF Zfe) = _
      rw [fz, mul_div_assoc, div_self hZ, mul_one]
  · rw [ite_eq_right (by simpa using hi)]
    refine ⟨r, rfl, hr, fun h => absurd h hi, ?_⟩
    apply (psi 7 (toF Zfe) seven_ne hZ).injective
    rw [← hpt, toPtJ_inf hi, toPtJ_inf hi, map_zero]

theorem strauss_g_spec (chk : Bool) (no : ℕ) (ps : PointState) (pre_a : List Ge) (aux : List Fe) (Zfe : Fe)
    (bits : ℤ) (ng : Sc) (A : Pt 7) (hng : sval ng < N) (zv : Valid Zfe) (zm : Zfe.magnitude ≤ 8) (hZ : toF Zfe ≠ 0)
    (a0 : no = 0 → A = 0) (tab : 0 < no → ATab (toF Zfe) hZ A pre_a aux)
    (d1 : 0 < no → DigOK 5 ps.wnaf_na_1 ps.bits_na_1) (dl : 0 < no → DigOK 5 ps.wnaf_na_lam ps.bits_na_lam)
    (hb0 : 0 ≤ bits) (hb : bits ≤ 129) (hb1 : 0 < no → ps.bits_na_1 ≤ bits) (hbl : 0 < no → ps.bits_na_lam ≤ bits) :
    ∃ res, strauss_g chk no ps pre_a aux Zfe bits ng = some res ∧ GejOK res ∧ JOn 7 res ∧
      toPtJ 7 res = wsum ps.wnaf_na_1 129 • A + wsum ps.wnaf_na_lam 129 • (lambda • A) + sval ng • G := by
  obtain ⟨r1, r2, w1, b1, w2, b2, eS, e1, e2, D1, D2, hsum⟩ := g_wnafs chk (fun _ => 0) (fun _ => 0) ng hng
  obtain ⟨m1, m2, m3⟩ := max_bits_ge bits b1
  obtain ⟨n1, n2, n3⟩ := max_bits_ge (max_bits bits b1) b2
  set bb := max_bits (max_bits bits b1) b2 with hbb
  have bb0 : 0 ≤ bb := by omega
  have bb1 : bb ≤ 129 := by obtain ⟨-, q, -⟩ := D1; obtain ⟨-, q', -⟩ := D2; omega
  obtain ⟨r0, er0, hr0, ri0, -⟩ := gej_set_infinity_spec chk
  let c : LoopCtx := ⟨no, pre_a, aux, ps, w1, w2, b1, b2, Zfe⟩
  have H : LoopHyp c A hZ := ⟨zv, zm, a0, tab, d1, dl, D1, D2⟩
  obtain ⟨r', e', hr', hon', hpt'⟩ := loop_spec chk c A hZ H bb.toNat (by omega) r0 0 hr0
    (fun h => absurd h (by rw [ri0]; decide)) (by rw [toPtJ_inf (by rw [ri0]; decide), map_zero])
  rw [nsmul_zero, zero_add] at hpt'
  obtain ⟨res, eres, hres, honres, hptres⟩ := final_spec chk r' Zfe hr' zv zm hZ hon' _ hpt'
  refine ⟨res, ?_, hres, honres, ?_⟩
  · unfold strauss_g
    rw [eS, obind]
    dsimp only
    rw [show ((WINDOW_G : ℕ) : ℤ) = 15 from rfl, e1, obind]
    dsimp only
    rw [e2, obind]
    dsimp only
    rw [er0, obind, ← hbb, e', obind]
    exact eres
  · rw [hptres]
    simp only [wsums, c]
    have hk : (bb.toNat : ℤ) = bb := Int.toNat_of_nonneg bb0
    obtain ⟨-, -, -, z1⟩ := D1
    obtain ⟨-, -, -, z2⟩ := D2
    rw [wsum_to w1 bb.toNat b1 (by omega) (by omega) z1, wsum_to w2 bb.toNat b2 (by omega) (by omega) z2]
    have hG : wsum w1 129 • G + wsum w2 129 • ((2 ^ 128 : ℕ) • G) = sval ng • G := by
      rw [← natCast_zsmul G (2 ^ 128), smul_smul, ← add_zsmul, ← natCast_zsmul G (sval ng)]
      refine congrArg (fun x : ℤ => x • G) ?_
      rw [← hsum, Nat.cast_pow, Nat.cast_ofNat]
      ring
    by_cases hno : 0 < no
    · obtain ⟨-, -, -, y1⟩ := d1 hno
      obtain ⟨-, -, -, yl⟩ := dl hno
      rw [wsum_to ps.wnaf_na_1 bb.toNat ps.bits_na_1 (by omega) (by have := hb1 hno; omega) y1,
        wsum_to ps.wnaf_na_lam bb.toNat ps.bits_na_lam (by omega) (by have := hbl hno; omega) yl, add_assoc, hG]
    · have hA := a0 (by omega)
      subst hA
      simp only [nsmul_zero, zsmul_zero, zero_add]
      exact hG

end Ecmult
