import MagGen.MusigNonce
import MagGen.MusigAgg
import Ser.Xonly
import Top.Xonly

namespace MagGen

open Field Spec Modinv Group Scalar Ecmult
open Libsecp (Sha sha256_write sha256_finalize sha256_transform sha256_initialize_midstate)

theorem ser33_len (P : Pt 7) (hP : P ≠ 0) : (Ser.ser33 P).length = 33 := by
  match P, hP with
  | .zero, h => exact absurd rfl h
  | .some x y _, _ =>
    simp only [Ser.ser33, List.length_cons, Sign.be32_len]

theorem ser33_inj (P Q : Pt 7) (hP : P ≠ 0) (hQ : Q ≠ 0) (h : Ser.ser33 P = Ser.ser33 Q) : P = Q := by
  have a := Ser.parse33_roundtrip P hP
  rw [h, Ser.parse33_roundtrip Q hQ] at a
  exact (Option.some.inj a).symm

theorem ser33_ne_zeros (P : Pt 7) (hP : P ≠ 0) : Ser.ser33 P ≠ List.replicate 33 0 := by
  match P, hP with
  | .zero, h => exact absurd rfl h
  | .some x y _, _ =>
    simp only [Ser.ser33]
    split <;> simp [List.replicate_succ]

theorem ptBytes_inj (chk : Bool) (P Q : Pt 7) (hP : P ≠ 0) (hQ : Q ≠ 0) (h : Top.ptBytes P = Top.ptBytes Q) :
    P = Q := by
  obtain ⟨g, eg, -, -, -, gp, -, -⟩ := Top.pubkey_load_spec chk P hP
  obtain ⟨g', eg', -, -, -, gp', -, -⟩ := Top.pubkey_load_spec chk Q hQ
  rw [h, eg'] at eg
  rw [← gp, ← gp', Option.some.inj eg]

theorem pt_ne_of_inf0 (g : Ge) (gi : g.infinity = 0) (hon : GeOn 7 g) : toPt 7 g ≠ 0 := by
  obtain ⟨hh, e⟩ := Top.toPt_some g gi hon
  rw [e]
  exact WeierstrassCurve.Affine.Point.some_ne_zero hh

theorem pks_hash_loop_spec (chk : Bool) (pks : List (Pt 7)) (hP : ∀ P ∈ pks, P ≠ 0) :
    ∀ k i (h : Sha) (M : List UInt8), i + k = pks.length → Sha256.BufRel h.s h.buf h.bytes.toNat M →
      M.length + 33 * k < 2 ^ 61 →
      ∃ h', pks_hash_loop chk (pks.map Top.ptBytes) k i h = some (true, h') ∧
        Sha256.BufRel h'.s h'.buf h'.bytes.toNat (M ++ (pks.drop i).flatMap Ser.ser33) := by
  intro k
  induction k with
  | zero =>
    intro i h M hi hr _
    refine ⟨h, rfl, ?_⟩
    rw [List.drop_of_length_le (by omega)]
    simpa using hr
  | succ k ih =>
    intro i h M hi hr hl
    have hil : i < pks.length := by omega
    have hpi := hP pks[i] (List.getElem_mem hil)
    have hs := ser33_len _ hpi
    obtain ⟨h1, e1, r1⟩ := MagGen.write_ok chk h M (Ser.ser33 pks[i]) hr (by omega)
    obtain ⟨h2, e2, r2⟩ := ih (i + 1) h1 _ (by omega) r1 (by rw [List.length_append, hs]; omega)
    refine ⟨h2, ?_, ?_⟩
    · simp only [pks_hash_loop, List.length_map, hil, ite_true]
      rw [List.getElem?_eq_getElem (by simpa using hil), obind, List.getElem_map,
        Ser.ec_pubkey_serialize_spec chk _ hpi true 33 (le_refl _), obind]
      simp only [ite_true]
      rw [show ((1 : Int) == 0) = false by decide]
      simp only [Bool.false_eq_true, ite_false]
      rw [vbind _ (by decide), e1, obind, e2]
    · rw [List.drop_eq_getElem_cons hil, List.flatMap_cons, ← List.append_assoc]
      exact r2

theorem flat_len : ∀ l : List (Pt 7), (∀ P ∈ l, P ≠ 0) → (l.flatMap Ser.ser33).length = 33 * l.length
  | [], _ => rfl
  | a :: l, h => by
    rw [List.flatMap_cons, List.length_append, ser33_len a (h a (by simp)),
      flat_len l (fun P hP => h P (by simp [hP])), List.length_cons]
    ring

theorem compute_pks_hash_spec (chk : Bool) (pks : List (Pt 7)) (hP : ∀ P ∈ pks, P ≠ 0)
    (hlen : pks.length < 2 ^ 50) :
    musig_compute_pks_hash chk (pks.map Top.ptBytes) = some (1, bip327HashKeys pks) := by
  obtain ⟨h1, e1, r1⟩ := Sign.midstate_rel chk (Sign.tagPrefix keyaggListTag) (Sign.tagPrefix_len _) _
    keyagglist_mid
  obtain ⟨h2, e2, r2⟩ := pks_hash_loop_spec chk pks hP pks.length 0 h1 _ (by omega) r1
    (by rw [Sign.tagPrefix_len]; omega)
  have hfl : ((pks.drop 0).flatMap Ser.ser33).length = 33 * pks.length := by
    rw [List.drop_zero, flat_len pks hP]
  obtain ⟨h3, e3⟩ := MagGen.fin_ok chk h2 _ r2 (by rw [List.length_append, Sign.tagPrefix_len, hfl]; omega)
  unfold musig_compute_pks_hash
  rw [e1, obind, List.length_map, e2, obind]
  simp only [Bool.not_true, Bool.false_eq_true, ite_false]
  rw [e3, obind, List.drop_zero, bip327HashKeys, Sign.tagged_eq]
  rfl

theorem ge_eq_var_spec (chk : Bool) (a b : Ge) (ha : GeOK a) (ia : a.infinity = 0) (oa : GeOn 7 a) (hb : GeOK b)
    (ib : b.infinity = 0) (ob : GeOn 7 b) : ge_eq_var chk a b = some (decide (toPt 7 a = toPt 7 b)) := by
  obtain ⟨hha, ea⟩ := Top.toPt_some a ia oa
  obtain ⟨hhb, eb⟩ := Top.toPt_some b ib ob
  obtain ⟨tx, etx, vtx, mtx, -, ftx⟩ := fe_normalize_weak_F chk a.x ha.x
  obtain ⟨ty, ety, vty, mty, -, fty⟩ := fe_normalize_weak_F chk a.y ha.y
  have qx := fe_equal_F chk tx b.x vtx hb.x (by omega) (by have := hb.mx; omega)
  have qy := fe_equal_F chk ty b.y vty hb.y (by omega) (by have := hb.my; omega)
  unfold ge_eq_var
  rw [ge_verify_ok chk a ha, obind, ge_verify_ok chk b hb, obind, ia, ib]
  simp only [bne_self_eq_false, Bool.false_eq_true, ite_false]
  rw [etx, obind, qx, obind, ftx, ea, eb]
  by_cases hx : toF a.x = toF b.x
  · simp only [hx, decide_true, Bool.not_true, Bool.false_eq_true, ite_false]
    rw [ety, obind, qy, obind, fty]
    by_cases hy : toF a.y = toF b.y
    · simp [hy]
    · simp [hy]
  · simp [hx]

theorem ptBytes_beq (chk : Bool) (A B : Pt 7) (hA : A ≠ 0) (hB : B ≠ 0) :
    (Top.ptBytes A != Top.ptBytes B) = (Ser.ser33 B != Ser.ser33 A) := by
  by_cases h : A = B
  · subst h
    simp
  · have h1 : Top.ptBytes A ≠ Top.ptBytes B := fun e => h (ptBytes_inj chk A B hA hB e)
    have h2 : Ser.ser33 B ≠ Ser.ser33 A := fun e => h (ser33_inj B A hB hA e).symm
    rw [bne_iff_ne.mpr h1, bne_iff_ne.mpr h2]

theorem take64_pt (P : Pt 7) (hP : P ≠ 0) : (Top.ptBytes P).take 64 = Top.ptBytes P :=
  List.take_of_length_le (le_of_eq (ptBytes_len P hP))

theorem headD_ne (pks : List (Pt 7)) (hP : ∀ P ∈ pks, P ≠ 0) (hne : pks ≠ []) : pks.headD 0 ≠ 0 := by
  obtain ⟨a, l, rfl⟩ := List.exists_cons_of_ne_nil hne
  exact hP a (by simp)

theorem second_pk_loop_spec (chk : Bool) (pks : List (Pt 7)) (hP : ∀ P ∈ pks, P ≠ 0) (hne : pks ≠ []) (s : Ge) :
    ∀ k i, i + k = pks.length →
      second_pk_loop chk (pks.map Top.ptBytes) (Top.ptBytes (pks.headD 0)) k i s =
        match (pks.drop i).find? (secondPred pks) with
        | some Q => Top.pubkey_load chk (Top.ptBytes Q)
        | none => some s := by
  have h0 := headD_ne pks hP hne
  intro k
  induction k with
  | zero =>
    intro i hi
    rw [List.drop_of_length_le (by omega)]
    rfl
  | succ k ih =>
    intro i hi
    have hil : i < pks.length := by omega
    have hpi := hP pks[i] (List.getElem_mem hil)
    simp only [second_pk_loop, List.length_map, hil, ite_true]
    rw [List.getElem?_eq_getElem (by simpa using hil), obind, List.getElem_map, take64_pt _ h0, take64_pt _ hpi,
      ptBytes_beq chk _ _ h0 hpi, List.drop_eq_getElem_cons hil]
    by_cases hc : secondPred pks pks[i] = true
    · have hc' : (Ser.ser33 pks[i] != Ser.ser33 (pks.headD 0)) = true := hc
      rw [hc', List.find?_cons_of_pos hc]
      rfl
    · have hc' : (Ser.ser33 pks[i] != Ser.ser33 (pks.headD 0)) = false := by simpa [secondPred] using hc
      rw [hc', List.find?_cons_of_neg hc]
      simp only [Bool.false_eq_true, ite_false]
      exact ih (i + 1) (by omega)

theorem find_ne (pks : List (Pt 7)) (hP : ∀ P ∈ pks, P ≠ 0) (Q : Pt 7)
    (h : (pks.drop 1).find? (secondPred pks) = some Q) : Q ≠ 0 :=
  hP Q (List.mem_of_mem_drop (List.mem_of_find?_eq_some h))

theorem second_key_eq (pks : List (Pt 7)) (hP : ∀ P ∈ pks, P ≠ 0) :
    bip327SecondKey pks = if bip327SecondPt pks = 0 then List.replicate 33 0 else Ser.ser33 (bip327SecondPt pks) := by
  unfold bip327SecondKey bip327SecondPt
  rcases h : (pks.drop 1).find? (secondPred pks) with _ | Q
  · simp
  · simp [find_ne pks hP Q h]

def SecondRel (pks : List (Pt 7)) (g : Ge) : Prop := GeOK g ∧ GeOn 7 g ∧ toPt 7 g = bip327SecondPt pks

theorem second_pk_spec (chk : Bool) (pks : List (Pt 7)) (hP : ∀ P ∈ pks, P ≠ 0) (hne : pks ≠ []) (s : Ge)
    (hs : GeOK s) (si : s.infinity = 1) :
    ∃ g, second_pk_loop chk (pks.map Top.ptBytes) (Top.ptBytes (pks.headD 0)) (pks.length - 1) 1 s = some g ∧
      SecondRel pks g := by
  have hl : 1 ≤ pks.length := List.length_pos_iff.mpr hne
  rw [second_pk_loop_spec chk pks hP hne s (pks.length - 1) 1 (by omega)]
  unfold SecondRel bip327SecondPt
  rcases h : (pks.drop 1).find? (secondPred pks) with _ | Q
  · exact ⟨s, rfl, hs, fun hi => absurd hi (by rw [si]; decide), toPt_inf (by rw [si]; decide)⟩
  · obtain ⟨g, eg, hg, -, gon, gp, -, -⟩ := Top.pubkey_load_spec chk Q (find_ne pks hP Q h)
    exact ⟨g, eg, hg, gon, gp⟩

theorem keyaggcoef_spec (chk : Bool) (pks : List (Pt 7)) (hP : ∀ P ∈ pks, P ≠ 0) (pk : Ge) (hpk : GeOK pk)
    (ipk : pk.infinity = 0) (opk : GeOn 7 pk) (second : Ge) (hs : SecondRel pks second) :
    ∃ c, musig_keyaggcoef_internal chk (bip327HashKeys pks) pk second = some c ∧ sval c < N ∧
      sval c = bip327KeyAggCoeff pks (toPt 7 pk) := by
  obtain ⟨hsg, hso, hsp⟩ := hs
  have npk := pt_ne_of_inf0 pk ipk opk
  have hL : (bip327HashKeys pks).length = 32 := Sign.tag_len _ _
  have hser := Ser.ge_serialize33_spec chk pk hpk opk (toPt 7 pk) npk rfl
  have hsl := ser33_len _ npk
  have hhash : ∃ c, (do
      let sha ← sha256_initialize_midstate chk freshSha 64 musig_keyaggcoef_midstate
      let sha ← sha256_write chk sha256_transform sha ((bip327HashKeys pks).take 32)
      let buf ← Ser.ge_serialize33 chk pk
      let sha ← sha256_write chk sha256_transform sha buf
      let (h, _) ← sha256_finalize chk sha256_transform sha
      let (r, _) ← set_b32 chk (bget h)
      pure r) = some c ∧ sval c < N ∧
        sval c = Spec.beNat (taggedHash "KeyAgg coefficient" (bip327HashKeys pks ++ Ser.ser33 (toPt 7 pk))) % Spec.n := by
    obtain ⟨h1, e1, r1⟩ := Sign.midstate_rel chk (Sign.tagPrefix keyaggCoefTag) (Sign.tagPrefix_len _) _
      keyaggcoef_mid
    obtain ⟨h2, e2, r2⟩ := MagGen.write_ok chk h1 _ (bip327HashKeys pks) r1 (by rw [Sign.tagPrefix_len, hL]; omega)
    obtain ⟨h3, e3, r3⟩ := MagGen.write_ok chk h2 _ (Ser.ser33 (toPt 7 pk)) r2
      (by rw [List.length_append, Sign.tagPrefix_len, hL, hsl]; omega)
    obtain ⟨h4, e4⟩ := MagGen.fin_ok chk h3 _ r3
      (by rw [List.length_append, List.length_append, Sign.tagPrefix_len, hL, hsl]; omega)
    obtain ⟨c, ec, hc⟩ := set_b32_spec chk (bget (Sha256.sha256 (Sign.tagPrefix keyaggCoefTag ++
      bip327HashKeys pks ++ Ser.ser33 (toPt 7 pk))))
    refine ⟨c, ?_, by rw [hc]; exact Nat.mod_lt _ (by decide), ?_⟩
    · rw [e1, obind, List.take_of_length_le (le_of_eq hL), e2, obind, hser, obind, e3, obind, e4, obind]
      dsimp only
      rw [ec, obind]
      rfl
    · rw [hc, b32_mbget _ (Sha256.sha256_len _), Top.beNat_eq, Sign.tagged_eq, show Spec.n = N by decide,
        List.append_assoc]
      rfl
  obtain ⟨c, ec, hcN, hc⟩ := hhash
  have hk := second_key_eq pks hP
  unfold musig_keyaggcoef_internal
  rw [ge_is_infinity_spec chk pk hpk, obind, ipk, vbind _ (by decide), ge_is_infinity_spec chk second hsg, obind]
  rcases hsg.inf with si | si
  · have nsp : toPt 7 second ≠ 0 := pt_ne_of_inf0 second si hso
    rw [hsp] at nsp
    rw [si, ge_eq_var_spec chk pk second hpk ipk opk hsg si hso]
    simp only [beq_self_eq_true, ite_true, obind]
    by_cases he : toPt 7 pk = toPt 7 second
    · refine ⟨scalar_one, by simp [he], by decide, ?_⟩
      unfold bip327KeyAggCoeff
      rw [hk, ite_eq_right nsp, he, hsp, ite_eq_left rfl]
      rfl
    · simp only [he, decide_false, Bool.false_eq_true, ite_false]
      refine ⟨c, ec, hcN, ?_⟩
      unfold bip327KeyAggCoeff
      rw [hk, ite_eq_right nsp, ite_eq_right (fun e => he (by rw [ser33_inj _ _ npk nsp e, hsp])), hc]
  · rw [si]
    simp only [show ((1 : Int) == 0) = false by decide, Bool.false_eq_true, ite_false, pure_bind]
    refine ⟨c, ec, hcN, ?_⟩
    have z : bip327SecondPt pks = 0 := by rw [← hsp]; exact toPt_inf (by rw [si]; decide)
    unfold bip327KeyAggCoeff
    rw [hk, ite_eq_left z, ite_eq_right (ser33_ne_zeros _ npk), hc]

theorem multi_loop_cb_eq (chk : Bool) (cb : ℕ → Option (Int × Sc × Ge)) (pts : List (Sc × Ge))
    (hcb : ∀ i (h : i < pts.length), cb i = some (1, pts[i].1, pts[i].2)) :
    ∀ k i r, multi_loop_cb chk cb pts.length k i r = (do
      let r' ← multi_loop chk pts k i r
      pure (1, r')) := by
  intro k
  induction k with
  | zero => intro i r; rfl
  | succ k ih =>
    intro i r
    by_cases hi : i < pts.length
    · simp only [multi_loop_cb, multi_loop, hi, ite_true]
      rw [hcb i hi, obind, List.getElem?_eq_getElem hi, obind]
      simp only [show ((1 : Int) == 0) = false by decide, Bool.false_eq_true, ite_false, bind_assoc, ih]
    · simp only [multi_loop_cb, multi_loop, hi, ite_false]
      rfl

theorem multi_var_cb_eq (chk : Bool) (cb : ℕ → Option (Int × Sc × Ge)) (pts : List (Sc × Ge)) (hne : pts ≠ [])
    (hcb : ∀ i (h : i < pts.length), cb i = some (1, pts[i].1, pts[i].2)) :
    ecmult_multi_var_cb chk none cb pts.length = (do
      let r ← ecmult_multi_simple_var chk none pts
      pure (1, r)) := by
  obtain ⟨i0, ei, -, -, -, -, -⟩ := gej_set_infinity_spec chk
  obtain ⟨m, hm⟩ : ∃ m, pts.length = m + 1 := ⟨pts.length - 1, by
    have := List.length_pos_iff.mpr hne
    omega⟩
  unfold ecmult_multi_var_cb ecmult_multi_simple_var_cb ecmult_multi_simple_var
  rw [ei, obind]
  simp only [hm]
  rw [← hm]
  simp only [bind_assoc, multi_loop_cb_eq chk cb pts hcb]

noncomputable def loadPt (chk : Bool) (P : Pt 7) : Ge := (Top.pubkey_load chk (Top.ptBytes P)).getD default

theorem loadPt_spec (chk : Bool) (P : Pt 7) (hP : P ≠ 0) :
    Top.pubkey_load chk (Top.ptBytes P) = some (loadPt chk P) ∧ GeOK (loadPt chk P) ∧ (loadPt chk P).infinity = 0 ∧
      GeOn 7 (loadPt chk P) ∧ toPt 7 (loadPt chk P) = P := by
  obtain ⟨g, eg, hg, gi, gon, gp, -, -⟩ := Top.pubkey_load_spec chk P hP
  have : loadPt chk P = g := by simp [loadPt, eg]
  rw [this]
  exact ⟨eg, hg, gi, gon, gp⟩

noncomputable def coefOf (chk : Bool) (pks : List (Pt 7)) (second : Ge) (P : Pt 7) : Sc :=
  (musig_keyaggcoef_internal chk (bip327HashKeys pks) (loadPt chk P) second).getD scalar_zero

theorem coefOf_spec (chk : Bool) (pks : List (Pt 7)) (hP : ∀ P ∈ pks, P ≠ 0) (second : Ge)
    (hs : SecondRel pks second) (P : Pt 7) (hP0 : P ≠ 0) :
    musig_keyaggcoef_internal chk (bip327HashKeys pks) (loadPt chk P) second = some (coefOf chk pks second P) ∧
      sval (coefOf chk pks second P) < N ∧ sval (coefOf chk pks second P) = bip327KeyAggCoeff pks P := by
  obtain ⟨-, hg, gi, gon, gp⟩ := loadPt_spec chk P hP0
  obtain ⟨c, ec, hcN, hc⟩ := keyaggcoef_spec chk pks hP (loadPt chk P) hg gi gon second hs
  have : coefOf chk pks second P = c := by simp [coefOf, ec]
  rw [this]
  exact ⟨ec, hcN, by rw [hc, gp]⟩

noncomputable def aggPts (chk : Bool) (pks : List (Pt 7)) (second : Ge) : List (Sc × Ge) :=
  pks.map fun P => (coefOf chk pks second P, loadPt chk P)

theorem callback_spec (chk : Bool) (pks : List (Pt 7)) (hP : ∀ P ∈ pks, P ≠ 0) (second : Ge)
    (hs : SecondRel pks second) :
    ∀ i (h : i < (aggPts chk pks second).length), musig_pubkey_agg_callback chk (bip327HashKeys pks)
      (pks.map Top.ptBytes) second i = some (1, (aggPts chk pks second)[i].1, (aggPts chk pks second)[i].2) := by
  intro i h
  have hi : i < pks.length := by simpa [aggPts] using h
  have hpi := hP pks[i] (List.getElem_mem hi)
  obtain ⟨el, -⟩ := loadPt_spec chk pks[i] hpi
  obtain ⟨ec, -⟩ := coefOf_spec chk pks hP second hs pks[i] hpi
  unfold musig_pubkey_agg_callback
  rw [List.getElem?_eq_getElem (by simpa using hi), obind, List.getElem_map, el, obind, ec, obind]
  simp [aggPts]

theorem aggPts_sum (chk : Bool) (pks : List (Pt 7)) (hP : ∀ P ∈ pks, P ≠ 0) (second : Ge)
    (hs : SecondRel pks second) :
    ((aggPts chk pks second).map fun x => sval x.1 • toPt 7 x.2).sum = bip327KeyAgg pks := by
  unfold aggPts bip327KeyAgg
  rw [List.map_map]
  congr 1
  apply List.map_congr_left
  intro P hm
  have hP0 := hP P hm
  simp only [Function.comp]
  rw [(coefOf_spec chk pks hP second hs P hP0).2.2, (loadPt_spec chk P hP0).2.2.2.2]

theorem aggPts_ok (chk : Bool) (pks : List (Pt 7)) (hP : ∀ P ∈ pks, P ≠ 0) (second : Ge)
    (hs : SecondRel pks second) : ∀ x ∈ aggPts chk pks second, sval x.1 < N ∧ GeOK x.2 ∧ GeOn 7 x.2 := by
  intro x hx
  obtain ⟨P, hm, rfl⟩ := List.mem_map.mp hx
  have hP0 := hP P hm
  obtain ⟨-, hg, -, gon, -⟩ := loadPt_spec chk P hP0
  exact ⟨(coefOf_spec chk pks hP second hs P hP0).2.1, hg, gon⟩

theorem get_b32_zero (chk : Bool) : get_b32 chk scalar_zero = some (List.replicate 32 0) := by
  cases chk <;> rfl

theorem musig_pubkey_agg_spec (chk : Bool) (h0 : H0c) (pks : List (Pt 7)) (hne : pks ≠ [])
    (hP : ∀ P ∈ pks, P ≠ 0) (hlen : pks.length < 2 ^ 50) (hQ : bip327KeyAgg pks ≠ 0) (agg cache : Bool) :
    musig_pubkey_agg chk agg cache (pks.map Top.ptBytes) = some (1,
      (if agg then some (Top.ptBytes (Ser.evenPt (bip327KeyAgg pks))) else none),
      (if cache then some (musig_keyagg_cache_magic ++ Top.ptBytes (bip327KeyAgg pks) ++
        Top.ptBytes (bip327SecondPt pks) ++ bip327HashKeys pks ++ [0] ++ List.replicate 32 0) else none)) := by
  obtain ⟨s, es, hs, si⟩ := ge_set_infinity_spec chk
  obtain ⟨second, esec, hsec⟩ := second_pk_spec chk pks hP hne s hs si
  have hpl : 0 < pks.length := List.length_pos_iff.mpr hne
  have hpts : aggPts chk pks second ≠ [] := by simpa [aggPts] using hne
  have hptl : (aggPts chk pks second).length = pks.length := by simp [aggPts]
  obtain ⟨r, er, hr, hron, hrpt⟩ := multi_simple_spec chk none (fun g h => by simp at h) (aggPts chk pks second)
    (aggPts_ok chk pks hP second hsec)
  rw [aggPts_sum chk pks hP second hsec, zero_nsmul, zero_add] at hrpt
  have ri := inf0_of_ne hr hrpt hQ
  obtain ⟨g, r', eg, hg, -, gi, -, -, -, -, gon, -, gpt, -⟩ := ge_set_gej_spec chk 7 r hr hron h0
  obtain ⟨y, ey, vy, my, ny, fy, -⟩ := fe_normalize_var_F chk g.y hg.y
  have hg' : GeOK { g with y := y } := ⟨hg.x, vy, hg.mx, by rw [my]; decide, hg.inf⟩
  have gi' : ({ g with y := y } : Ge).infinity = 0 := by rw [← ri]; exact gi
  have gon' : GeOn 7 { g with y := y } := fun h => by
    have := gon (by simpa using h)
    simpa [GeOn, fy] using this
  have gpt' : toPt 7 { g with y := y } = bip327KeyAgg pks := by
    rw [← hrpt, ← gpt]
    simp [toPt, fy]
  have hcb := callback_spec chk pks hP second hsec
  unfold musig_pubkey_agg
  have h0l : ((pks.map Top.ptBytes).length == 0) = false := by simp; omega
  simp only [h0l, Bool.false_eq_true, ite_false]
  rw [List.getElem?_eq_getElem (by simpa using hpl), obind, es, obind]
  simp only [List.getElem_map, List.length_map]
  have hhd : pks[0] = pks.headD 0 := by
    obtain ⟨a, l, rfl⟩ := List.exists_cons_of_ne_nil hne
    rfl
  rw [hhd, esec, obind, compute_pks_hash_spec chk pks hP hlen, obind]
  simp only [show ((1 : Int) == 0) = false by decide, Bool.false_eq_true, ite_false]
  rw [← hptl, multi_var_cb_eq chk _ _ hpts hcb, er, obind, pure_bind]
  simp only [show ((1 : Int) == 0) = false by decide, Bool.false_eq_true, ite_false]
  rw [eg, obind]
  dsimp only
  rw [ey, obind, ge_is_infinity_spec chk _ hg', obind, gi', vbind _ (by decide)]
  have hL : (bip327HashKeys pks).length = 32 := Sign.tag_len _ _
  have hcs : keyagg_cache_save chk ⟨{ g with y := y }, second, bip327HashKeys pks, 0, scalar_zero⟩ =
      some (musig_keyagg_cache_magic ++ Top.ptBytes (bip327KeyAgg pks) ++ Top.ptBytes (bip327SecondPt pks) ++
        bip327HashKeys pks ++ [0] ++ List.replicate 32 0) := by
    unfold keyagg_cache_save
    rw [ge_to_bytes_pt chk _ hg' gi' gon', obind, ge_to_bytes_ext_pt chk _ hsec.1 hsec.2.1, obind, get_b32_zero,
      obind, gpt', hsec.2.2]
    dsimp only
    rw [List.take_of_length_le (le_of_eq hL)]
    rfl
  obtain ⟨g'', e'', hg'', gi'', gon'', gp'', gy''⟩ := Ser.even_y_spec chk _ hg' gi' gon' ny (bip327KeyAgg pks) hQ gpt'
  have hxs := Top.xonly_save_spec chk g'' hg'' gi'' gon'' gy''
  rw [gp''] at hxs
  have gi0 : g.infinity = 0 := gi'
  rw [gi0] at hcs e''
  cases cache <;> cases agg <;> simp [hcs, e'', hxs]

end MagGen
