import MagGen.GenMain
import Scalar.ConstTimeSpec
import Group.Affine
import Ecmult.G128

namespace MagGen

open Field Spec Modinv Group Scalar Ecmult WeierstrassCurve.Affine

theorem feConst_valid (v : ℕ) (h : v < Field.P) : Valid (feConst v) := by
  have h52 : ∀ k, v / 2 ^ k % 2 ^ 52 < 2 ^ 52 := fun k => Nat.mod_lt _ (by positivity)
  have hP : Field.P < 2 ^ 256 := by decide
  have h4 : v / 2 ^ 208 < 2 ^ 48 := by omega
  have hv0 : v ≠ 0 ∨ v = 0 := by omega
  refine ⟨⟨by unfold feConst; split <;> simp, by unfold feConst; split <;> simp⟩, Or.inr rfl,
    fun _ => by unfold feConst; split <;> simp, ?_, fun _ => ?_⟩
  · unfold feConst
    by_cases hz : v = 0
    · subst hz; simp only [MagOK, ite_true]; decide
    · simp only [MagOK, hz, ite_false]
      simp only [UInt64.toNat_ofNat', Int.toNat_one]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> omega
  · unfold feConst
    simp only [NormOK, Field.val, UInt64.toNat_ofNat']
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> omega

theorem feConst_F (v : ℕ) (h : v < Field.P) : toF (feConst v) = (v : F) := by
  have hP : Field.P < 2 ^ 256 := by decide
  unfold toF feConst
  congr 1
  simp only [Field.val, UInt64.toNat_ofNat']
  omega

theorem feConst_mag (v : ℕ) (h : v ≠ 0) : (feConst v).magnitude = 1 := by
  unfold feConst; simp [h]

theorem g_ok : GeOK ge_const_g ∧ ge_const_g.infinity = 0 ∧ GeOn 7 ge_const_g ∧ toPt 7 ge_const_g = G := by
  have hx := feConst_valid Gx (by decide)
  have hy := feConst_valid Gy (by decide)
  have fx := feConst_F Gx (by decide)
  have fy := feConst_F Gy (by decide)
  refine ⟨⟨hx, hy, by rw [show ge_const_g.x = feConst Gx from rfl, feConst_mag _ (by decide)]; decide,
    by rw [show ge_const_g.y = feConst Gy from rfl, feConst_mag _ (by decide)]; decide, Or.inl rfl⟩, rfl, ?_, ?_⟩
  · intro _
    show OnJ 7 (toF (feConst Gx)) (toF (feConst Gy)) 1
    rw [fx, fy]
    unfold OnJ; rw [one_pow, mul_one]; exact G_on
  · rw [toPt_fin rfl]
    show ptJ 7 (toF (feConst Gx)) (toF (feConst Gy)) 1 = G
    rw [fx, fy]
    exact G_ptJ

theorem ecmult_gen_ge_spec (chk : Bool) (h0 : H0c) (ctx : GenCtx) (h : GenInv ctx) (gn : Sc) (hg : sval gn < N) :
    ∃ r, ecmult_gen_ge chk prec_gen ctx gn = some r ∧ GeOK r ∧ GeOn 7 r ∧ toPt 7 r = sval gn • G := by
  obtain ⟨rj, e, hr, hon, hpt⟩ := ecmult_gen_gej_spec chk ctx h gn hg
  obtain ⟨r, a', e2, hr2, -, -, -, -, -, -, hon2, -, hpt2, -⟩ := ge_set_gej_spec chk 7 rj hr hon h0
  unfold ecmult_gen_ge
  rw [e, obind, e2, obind]
  exact ⟨r, rfl, hr2, hon2, by rw [hpt2, hpt]⟩

theorem blind_none_spec (chk : Bool) (ctx : GenCtx) :
    ∃ ctx', ecmult_gen_blind chk prec_gen ctx none = some ctx' ∧ GenInv ctx' ∧ ctx'.built = ctx.built := by
  obtain ⟨D, eD, hD⟩ := scalar_diff_spec chk
  obtain ⟨gok, ginf, gon, gpt⟩ := g_ok
  obtain ⟨ng, eng, hng, nginf, -, -, -, -, ngon, ngpt⟩ := ge_neg_spec chk 7 ge_const_g gok
  have hDN : sval D < N := by rw [hD]; exact Dval_lt
  obtain ⟨so, eso, hso⟩ := add_spec chk scalar_one D (by decide) hDN
  unfold ecmult_gen_blind
  rw [eD, obind]
  simp only
  rw [eng, obind, eso, obind]
  refine ⟨_, rfl, ⟨by rw [hso]; exact Nat.mod_lt _ (by decide), hng, by rw [nginf, ginf], ngon gon, fe_one_valid,
    by rw [fe_one_mag], by rw [fe_one_F]; exact one_ne_zero, ?_⟩, rfl⟩
  simp only
  rw [ngpt, gpt, hso, hD, ← natCast_zsmul, ← natCast_zsmul, ← neg_one_zsmul, ← add_zsmul]
  apply zsmul_congr
  rw [show sval scalar_one = 1 from rfl, show (n : ℤ) = 115792089237316195423570985008687907852837564279074904382605163141518161494337 from rfl]
  norm_num [Dval, N]

theorem blind_seed_spec (chk : Bool) (h0 : H0c) (ctx : GenCtx) (h : GenInv ctx) (n1 n2 : ℕ → UInt8) :
    ∃ ctx', ecmult_gen_blind chk prec_gen ctx (some (n1, n2)) = some ctx' ∧ GenInv ctx' ∧ ctx'.built = ctx.built := by
  obtain ⟨hso, hgok, hginf, hgon, hpv, hpm, hp0, hinv⟩ := h
  obtain ⟨D, eD, hD⟩ := scalar_diff_spec chk
  have hDN : sval D < N := by rw [hD]; exact Dval_lt
  obtain ⟨kd, ekd, -, -⟩ := get_b32_spec chk ctx.scalar_offset hso
  obtain ⟨f, ef, vf, mf, -, ff⟩ := fe_set_b32_mod_F chk n1
  have hf01 : (if decide (toF f = 0) = true then (1 : Int) else 0) = 0 ∨
      (if decide (toF f = 0) = true then (1 : Int) else 0) = 1 := flag01 _
  obtain ⟨f2, ef2, vf2, mf2, ff2⟩ := cmov_F chk f fe_one _ vf fe_one_valid hf01
  have hf2m : f2.magnitude ≤ 1 := by rw [mf2, fe_one_mag, mf]; omega
  have hf20 : toF f2 ≠ 0 := by
    rw [ff2]
    by_cases hz : toF f = 0
    · simp [hz, fe_one_F]
    · simp [hz]
  obtain ⟨b, eb, hb⟩ := set_b32_spec chk n2
  have hbN : sval b < N := by rw [hb]; exact Nat.mod_lt _ (by decide)
  have hb01 : (if decide (sval b = 0) = true then (1 : Int) else 0) = 0 ∨
      (if decide (sval b = 0) = true then (1 : Int) else 0) = 1 := flag01 _
  have hcm := scalar_cmov_spec chk b scalar_one _ hb01 hbN (by decide)
  set b' := (if (if decide (sval b = 0) = true then (1 : Int) else 0) = 1 then scalar_one else b) with hb'
  have hb'N : sval b' < N := by
    rw [hb']; by_cases hz : sval b = 0 <;> simp [hz] <;> first | decide | exact hbN
  have hb'0 : sval b' ≠ 0 := by
    rw [hb']
    by_cases hz : sval b = 0
    · simp [hz]; decide
    · simp [hz]
  let ctx1 : GenCtx := { ctx with proj_blind := f2 }
  have hinv1 : GenInv ctx1 := ⟨hso, hgok, hginf, hgon, vf2, hf2m, hf20, hinv⟩
  obtain ⟨geo, egeo, hgeo, hgeon, hgeopt⟩ := ecmult_gen_ge_spec chk h0 ctx1 hinv1 b' hb'N
  have hgeoinf : geo.infinity = 0 := by
    rcases hgeo.inf with e | e
    · exact e
    · exfalso
      have h1 := toPt_inf (b := 7) (a := geo) (by rw [e]; decide)
      rw [hgeopt] at h1
      exact nsmul_ne_zero G Group.G_ne _ (Nat.pos_of_ne_zero hb'0) (by rw [show n = N by decide]; exact hb'N) h1
  obtain ⟨nb, enb, hnb⟩ := negate_spec chk b' hb'N
  have hnbN : sval nb < N := by rw [hnb]; exact Nat.mod_lt _ (by decide)
  obtain ⟨so, eso, hso2⟩ := add_spec chk nb D hnbN hDN
  unfold ecmult_gen_blind
  rw [eD, obind]
  simp only
  rw [ekd, obind, ef, obind, fe_normalizes_to_zero_F chk f vf, obind, ef2, obind, eb, obind]
  simp only
  rw [is_zero_ok chk b hbN, obind, hcm, obind]
  rw [show ({ ctx with proj_blind := f2 } : GenCtx) = ctx1 from rfl, egeo, obind, enb, obind, eso, obind]
  refine ⟨_, rfl, ⟨by rw [hso2]; exact Nat.mod_lt _ (by decide), hgeo, hgeoinf, hgeon, vf2, hf2m, hf20, ?_⟩, rfl⟩
  simp only
  rw [hgeopt, hso2, hnb, hD, ← natCast_zsmul, ← natCast_zsmul, ← natCast_zsmul, ← add_zsmul]
  apply zsmul_congr
  have hb'le : sval b' ≤ N := le_of_lt hb'N
  generalize hx : sval b' = x at hb'N hb'le ⊢
  push_cast [Nat.cast_sub hb'le]
  simp only [show ((N : ℕ) : ℤ) = 115792089237316195423570985008687907852837564279074904382605163141518161494337 from rfl, show ((n : ℕ) : ℤ) = 115792089237316195423570985008687907852837564279074904382605163141518161494337 from rfl,
    show ((Dval : ℕ) : ℤ) = 0x80000000000000000000000000000001e7f9b4a5f9130fa66044722cc7ae9e1e from rfl]
  rw [show N = 115792089237316195423570985008687907852837564279074904382605163141518161494337 from rfl] at hb'N
  omega

theorem context_build_spec (chk : Bool) (ctx : GenCtx) :
    ∃ ctx', ecmult_gen_context_build chk prec_gen ctx = some ctx' ∧ GenInv ctx' ∧ ctx'.built = 1 := by
  obtain ⟨c, e, hc, -⟩ := blind_none_spec chk ctx
  unfold ecmult_gen_context_build
  rw [e, obind]
  exact ⟨_, rfl, hc, rfl⟩

end MagGen
