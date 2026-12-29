import MagGen.GenComb

namespace MagGen

open Field Spec Modinv Group Scalar Ecmult WeierstrassCurve.Affine

def Dval : ℕ := 0x80000000000000000000000000000001e7f9b4a5f9130fa66044722cc7ae9e1e

theorem scalar_diff_val (chk : Bool) : (scalar_diff chk).map sval = some Dval := by
  cases chk <;> decide +kernel

theorem scalar_diff_spec (chk : Bool) : ∃ D, scalar_diff chk = some D ∧ sval D = Dval := by
  have h := scalar_diff_val chk
  cases e : scalar_diff chk with
  | none => rw [e] at h; simp at h
  | some D => rw [e] at h; simp at h; exact ⟨D, rfl, h⟩

theorem Dval_lt : Dval < N := by decide

theorem Hpt_D : ((2 ^ 258 - 1 : ℤ)) • Hpt = (Dval : ℤ) • G := by
  have hG : G = (2 : ℤ) • Hpt := by rw [two_zsmul, two_H]
  rw [hG, smul_smul]
  apply zsmul_congr
  unfold Dval n
  decide

def GenInv (ctx : GenCtx) : Prop :=
  sval ctx.scalar_offset < N ∧ GeOK ctx.ge_offset ∧ ctx.ge_offset.infinity = 0 ∧ GeOn 7 ctx.ge_offset ∧
    Valid ctx.proj_blind ∧ ctx.proj_blind.magnitude ≤ 1 ∧ toF ctx.proj_blind ≠ 0 ∧
    toPt 7 ctx.ge_offset + sval ctx.scalar_offset • G = Dval • G

def CombOK (st : CombSt) (block : ℕ) (S : ℤ) : Prop :=
  (st.first = true ∧ block = 0 ∧ S = 0) ∨ (st.first = false ∧ GejOK st.r ∧ JOn 7 st.r ∧ toPtJ 7 st.r = S • Hpt)

theorem comb_block_spec (chk : Bool) (ctx : GenCtx) (hpv : Valid ctx.proj_blind) (hpm : ctx.proj_blind.magnitude ≤ 1)
    (hp0 : toF ctx.proj_blind ≠ 0) (rec : List UInt32) (d : ℕ) (hrl : rec.length = 9)
    (hrec : ∀ k, k < 9 → (rec.getD k 0).toNat = d / 2 ^ (32 * k) % 2 ^ 32) (b : ℕ) (hb : b < 43) (st : CombSt) (S : ℤ)
    (hst : CombOK st b S) :
    ∃ st', comb_block chk prec_gen ctx rec b st (UInt32.ofNat (6 * b)) = some (st', UInt32.ofNat (6 * b + 6)) ∧
      st'.first = false ∧ GejOK st'.r ∧ JOn 7 st'.r ∧ toPtJ 7 st'.r = (S + coefB d b) • Hpt := by
  obtain ⟨bits, et, hbits⟩ := tooth_loop_spec rec d hrl hrec b hb
  obtain ⟨hsign, habs⟩ := sign_abs bits (mB d b) hbits
  have hm : mB d b < 64 := Nat.mod_lt _ (by decide)
  unfold comb_block
  rw [et, obind]
  dsimp only
  set sign := (bits >>> (COMB_TEETH - 1).toUInt32) &&& 1 with hsdef
  set abs := (bits ^^^ (0 - sign)) &&& (COMB_POINTS - 1).toUInt32 with hadef
  have hs01 : (sign == 0 || sign == 1) = true := by
    by_cases h : mB d b < 32
    · have : sign = 0 := UInt32.toNat_inj.mp (by rw [hsign]; simp; omega)
      simp [this]
    · have : sign = 1 := UInt32.toNat_inj.mp (by rw [hsign]; simp; omega)
      simp [this]
  have habs32 : abs.toNat < 32 := by rw [habs]; split <;> omega
  rw [vbind _ hs01, vbind _ (decide_eq_true (show abs.toNat < COMB_POINTS from habs32)), prec_get b hb, obind]
  have htl : ((genTab.getD b []).map geStOf).length = 32 := by rw [List.length_map, genTab_len32 b hb]
  rw [cmov_loop_spec chk _ htl abs habs32 COMB_POINTS 0 st.adds (by rfl) (fun h => absurd h (by omega)), obind]
  have hget : ∀ (j : ℕ) (hj : j < ((genTab.getD b []).map geStOf).length),
      ((genTab.getD b []).map geStOf)[j] = geStOf ((genTab.getD b []).getD j (0, 0)) := by
    intro j hj
    rw [List.length_map] at hj
    rw [List.getElem_map]
    congr 1
    rw [List.getD_eq_getElem?_getD (l := genTab.getD b []), List.getElem?_eq_getElem hj, Option.getD_some]
  have hadds : ((genTab.getD b []).map geStOf)[abs.toNat]'(by omega) =
      geStOf ((genTab.getD b []).getD (if mB d b < 32 then mB d b else 63 - mB d b) (0, 0)) := by
    rw [hget, habs]
  obtain ⟨r, ng, y, e1, e2, e3, hok, hinf, hon, hpt⟩ := sel_point chk b hb d _ hadds sign hsign
  rw [e1, obind, e2, obind, e3, obind]
  rcases hst with ⟨hf, rfl, rfl⟩ | ⟨hf, hok0, hon0, hpt0⟩
  · rw [hf, ite_eq_left rfl]
    obtain ⟨g, eg, hg, -, -, -, -, hgon, hgpt⟩ := gej_set_ge_spec chk 7 _ hok
    obtain ⟨o, eo, ho, -, hoon, hopt, -, -, -⟩ :=
      gej_rescale_spec chk 7 g ctx.proj_blind hg hpv (by omega) hp0 (hgon hon)
    rw [eg, obind, eo, obind]
    refine ⟨_, rfl, rfl, ho, hoon, ?_⟩
    simp only
    rw [hopt, hgpt, hpt, zero_add]
  · rw [hf]
    simp only [Bool.false_eq_true, ite_false]
    obtain ⟨o, eo, ho, hoon, hopt⟩ := gej_add_ge_spec chk 7 seven_ne st.r _ hok0 hok hinf hon0 hon
    rw [eo, obind]
    refine ⟨_, rfl, rfl, ho, hoon, ?_⟩
    simp only
    rw [hopt, hpt0, hpt, add_zsmul]

theorem block_loop_spec (chk : Bool) (ctx : GenCtx) (hpv : Valid ctx.proj_blind) (hpm : ctx.proj_blind.magnitude ≤ 1)
    (hp0 : toF ctx.proj_blind ≠ 0) (rec : List UInt32) (d : ℕ) (hrl : rec.length = 9)
    (hrec : ∀ k, k < 9 → (rec.getD k 0).toNat = d / 2 ^ (32 * k) % 2 ^ 32) :
    ∀ k block (st : CombSt), block + k = 43 → CombOK st block (∑ c ∈ Finset.range block, coefB d c) →
      ∃ st', block_loop chk prec_gen ctx rec k block st (UInt32.ofNat (6 * block)) = some st' ∧
        st'.first = false ∧ GejOK st'.r ∧ JOn 7 st'.r ∧
        toPtJ 7 st'.r = (∑ c ∈ Finset.range 43, coefB d c) • Hpt := by
  intro k
  induction k with
  | zero =>
    intro block st hk hst
    obtain rfl : block = 43 := by omega
    rcases hst with ⟨-, h, -⟩ | ⟨hf, h1, h2, h3⟩
    · exact absurd h (by decide)
    · exact ⟨st, rfl, hf, h1, h2, h3⟩
  | succ k ih =>
    intro block st hk hst
    have hb : block < 43 := by omega
    simp only [block_loop, show block < COMB_BLOCKS from hb, ite_true]
    obtain ⟨st', e, hf, h1, h2, h3⟩ := comb_block_spec chk ctx hpv hpm hp0 rec d hrl hrec block hb st _ hst
    rw [e, obind]
    dsimp only
    rw [show 6 * block + 6 = 6 * (block + 1) by ring]
    apply ih (block + 1) st' (by omega)
    right
    refine ⟨hf, h1, h2, ?_⟩
    rw [h3, Finset.sum_range_succ]

theorem coef_sum (d : ℕ) : ∀ k, ∑ c ∈ Finset.range k, coefB d c = 2 * ((d % 2 ^ (6 * k) : ℕ) : ℤ) - (2 ^ (6 * k) - 1)
  | 0 => by simp
  | k + 1 => by
    rw [Finset.sum_range_succ, coef_sum d k, show 6 * (k + 1) = 6 * k + 6 by ring, pow_add,
      Nat.mod_mul (a := 2 ^ (6 * k)) (b := 2 ^ 6)]
    unfold coefB mB
    push_cast
    ring

theorem ecmult_gen_gej_spec (chk : Bool) (ctx : GenCtx) (h : GenInv ctx) (gn : Sc) (hg : sval gn < N) :
    ∃ r, ecmult_gen_gej chk prec_gen ctx gn = some r ∧ GejOK r ∧ JOn 7 r ∧ toPtJ 7 r = sval gn • G := by
  obtain ⟨hso, hgok, hginf, hgon, hpv, hpm, hp0, hinv⟩ := h
  unfold ecmult_gen_gej
  obtain ⟨d, ed, hd⟩ := add_spec chk ctx.scalar_offset gn hso hg
  rw [ed, obind]
  dsimp only
  have hdN : sval d < N := by rw [hd]; exact Nat.mod_lt _ (by decide)
  obtain ⟨rec, er, hrl, hrec⟩ := recode_spec chk d hdN 8 0 (List.replicate ((COMB_BITS + 31) / 32) 0) rfl rfl
    (fun j hj => by simp [List.getD_eq_getElem?_getD, List.getElem?_replicate]; split <;> rfl)
  rw [er, obind]
  obtain ⟨st, es, hf, h1, h2, h3⟩ := block_loop_spec chk ctx hpv hpm hp0 rec (sval d) hrl hrec 43 0
    ⟨true, gejDefault, ⟨zero_st, zero_st⟩⟩ rfl (Or.inl ⟨rfl, rfl, by simp⟩)
  have hcomb : comb_loop chk prec_gen ctx rec COMB_SPACING (COMB_SPACING - 1).toUInt32
      ⟨true, gejDefault, ⟨zero_st, zero_st⟩⟩ = some st := by
    simp only [comb_loop, show COMB_SPACING = 1 from rfl, show COMB_BLOCKS = 43 from rfl]
    rw [show ((1 - 1 : ℕ)).toUInt32 = UInt32.ofNat (6 * 0) from rfl, es, obind]
    rfl
  rw [hcomb, obind]
  obtain ⟨r, e, hr, hon, hpt⟩ := gej_add_ge_spec chk 7 seven_ne st.r ctx.ge_offset h1 hgok hginf h2 hgon
  refine ⟨r, e, hr, hon, ?_⟩
  rw [hpt, h3, coef_sum, Nat.mod_eq_of_lt (show sval d < 2 ^ (6 * 43) by have := N_lt; omega)]
  have hG : G = (2 : ℤ) • Hpt := by rw [two_zsmul, two_H]
  have hgeo : toPt 7 ctx.ge_offset = (Dval : ℤ) • G - (sval ctx.scalar_offset : ℤ) • G := by
    rw [eq_sub_iff_add_eq, natCast_zsmul, natCast_zsmul, hinv]
  rw [hgeo, sub_zsmul, show (2 ^ (6 * 43) - 1 : ℤ) = 2 ^ 258 - 1 by norm_num, Hpt_D, mul_comm, mul_zsmul,
    ← hG]
  have hcong : ((sval d : ℤ)) • G = ((sval ctx.scalar_offset + sval gn : ℕ) : ℤ) • G := by
    apply zsmul_congr
    rw [hd, show n = N by decide]
    push_cast
    rw [Int.emod_emod_of_dvd _ (dvd_refl _)]
  rw [hcong]
  push_cast
  rw [add_zsmul, ← natCast_zsmul]
  abel

end MagGen
