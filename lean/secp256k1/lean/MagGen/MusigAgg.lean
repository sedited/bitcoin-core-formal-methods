import MagGen.MusigImpl
import MagGen.Musig
import Top.Load

namespace MagGen

open Field Spec Modinv Group Scalar Ecmult

theorem ge_from_bytes_app (chk : Bool) (P : Pt 7) (hP : P ≠ 0) (R : List UInt8) :
    Top.ge_from_bytes chk (Top.ptBytes P ++ R) = Top.ge_from_bytes chk (Top.ptBytes P) := by
  match P, hP with
  | .zero, h => exact absurd rfl h
  | .some x y _, _ =>
    obtain ⟨a, b⟩ := Top.stOf_pt x y R
    obtain ⟨c, d⟩ := Top.stOf_pt x y []
    rw [List.append_nil] at c d
    simp only [Top.ge_from_bytes, Top.ptBytes]
    rw [a, b, c, d]

theorem ge_from_bytes_pt (chk : Bool) (P : Pt 7) (hP : P ≠ 0) :
    ∃ g, Top.ge_from_bytes chk (Top.ptBytes P) = some g ∧ GeOK g ∧ g.infinity = 0 ∧ GeOn 7 g ∧ toPt 7 g = P := by
  obtain ⟨g, eg, hg, gi, gon, gp, -, -⟩ := Top.pubkey_load_spec chk P hP
  refine ⟨g, ?_, hg, gi, gon, gp⟩
  unfold Top.pubkey_load at eg
  rcases h : Top.ge_from_bytes chk (Top.ptBytes P) with _ | g'
  · rw [h] at eg
    exact absurd eg (by simp)
  · rw [h, obind] at eg
    rcases hz : fe_is_zero chk g'.x with _ | z
    · rw [hz] at eg
      exact absurd eg (by simp)
    · rw [hz, obind] at eg
      cases z
      · simpa using eg
      · exact absurd eg (by simp)

theorem ge_to_bytes_pt (chk : Bool) (g : Ge) (hg : GeOK g) (hi : g.infinity = 0) (hon : GeOn 7 g) :
    Top.ge_to_bytes chk g = some (Top.ptBytes (toPt 7 g)) := Top.pubkey_save_spec chk g hg hi hon

theorem ge_to_bytes_ext_pt (chk : Bool) (g : Ge) (hg : GeOK g) (hon : GeOn 7 g) :
    ge_to_bytes_ext chk g = some (Top.ptBytes (toPt 7 g)) := by
  unfold ge_to_bytes_ext
  rw [ge_verify_ok chk g hg, obind]
  by_cases hi : g.infinity = 0
  · simp only [hi, bne_self_eq_false, Bool.false_eq_true, ite_false]
    exact ge_to_bytes_pt chk g hg hi hon
  · have : (g.infinity != 0) = true := by simpa using hi
    rw [this, toPt_inf hi]
    rfl

theorem ge_from_bytes_ext_zeros (chk : Bool) (R : List UInt8) :
    ∃ g, ge_from_bytes_ext chk (Top.zeros64 ++ R) = some g ∧ GeOK g ∧ g.infinity = 1 := by
  obtain ⟨g, eg, hg, gi⟩ := ge_set_infinity_spec chk
  refine ⟨g, ?_, hg, gi⟩
  have ht : (Top.zeros64 ++ R).take 64 = Top.zeros64 := by simp [Top.zeros64]
  unfold ge_from_bytes_ext
  rw [ht]
  simp only [beq_self_eq_true, ite_true]
  rw [eg, obind, ge_verify_ok chk g hg, obind]
  rfl

theorem ptBytes_ne_zeros64 (P : Pt 7) (hP : P ≠ 0) : Top.ptBytes P ≠ Top.zeros64 := by
  match P, hP with
  | .zero, h => exact absurd rfl h
  | .some x y hxy, _ =>
    intro heq
    have hs := congrArg (fun l => Top.stOf l 0) heq
    obtain ⟨hxs, _⟩ := Top.stOf_pt x y []
    rw [List.append_nil] at hxs
    simp only [Top.ptBytes] at hs
    rw [hxs] at hs
    have hs0 : Top.stOf Top.zeros64 0 = ⟨0, 0, 0, 0⟩ := rfl
    rw [hs0] at hs
    have hv := congrArg stv hs
    rw [Top.stv_stOfNat x.val (Top.val_lt256 x)] at hv
    have hxv0 : x.val = 0 := by simpa [stv] using hv
    have hx0 : x = 0 := by rw [← ZMod.natCast_zmod_val x, hxv0]; rfl
    exact Top.x_ne_zero x y ((equation_iff 7 x y).mp hxy.1) hx0

theorem ge_from_bytes_ext_nonzero (chk : Bool) (data : List UInt8) (hne : data.take 64 ≠ Top.zeros64) :
    ge_from_bytes_ext chk data = (do
      let ge ← Top.ge_from_bytes chk data
      ge_verify chk ge
      pure ge) := by
  unfold ge_from_bytes_ext
  have hb : (data.take 64 == Top.zeros64) = false := beq_false_of_ne hne
  simp [hb]

theorem ge_from_bytes_ext_pt (chk : Bool) (P : Pt 7) (hP : P ≠ 0) (R : List UInt8) :
    ∃ g, ge_from_bytes_ext chk (Top.ptBytes P ++ R) = some g ∧ GeOK g ∧ g.infinity = 0 ∧ GeOn 7 g ∧ toPt 7 g = P := by
  have hlen : (Top.ptBytes P).length = 64 := by
    match P, hP with
    | .zero, h => exact absurd rfl h
    | .some _ _ _, _ => simp [Top.ptBytes, Top.le32_length]
  have htake : (Top.ptBytes P ++ R).take 64 = Top.ptBytes P := List.take_left' hlen
  have hne : (Top.ptBytes P ++ R).take 64 ≠ Top.zeros64 := by
    rw [htake]
    exact ptBytes_ne_zeros64 P hP
  obtain ⟨g, eg, hg, gi, gon, gp⟩ := ge_from_bytes_pt chk P hP
  refine ⟨g, ?_, hg, gi, gon, gp⟩
  rw [ge_from_bytes_ext_nonzero chk (Top.ptBytes P ++ R) hne,
    ge_from_bytes_app chk P hP R, eg, obind, ge_verify_ok chk g hg, obind]
  rfl

theorem ge_from_bytes_ext_spec (chk : Bool) (P : Pt 7) (R : List UInt8) :
    ∃ g, ge_from_bytes_ext chk (Top.ptBytes P ++ R) = some g ∧ GeOK g ∧ GeOn 7 g ∧
      toPt 7 g = P ∧ (g.infinity = 0 ↔ P ≠ 0) := by
  by_cases hP : P = 0
  · subst hP
    obtain ⟨g, eg, hg, gi⟩ := ge_from_bytes_ext_zeros chk R
    refine ⟨g, ?_, hg, fun h0 => absurd (gi.symm.trans h0) (by decide), ?_, ?_⟩
    · simpa [Top.ptBytes] using eg
    · exact toPt_inf (by omega)
    · simp [gi]
  · obtain ⟨g, eg, hg, gi, gon, gp⟩ := ge_from_bytes_ext_pt chk P hP R
    exact ⟨g, eg, hg, gon, gp, by simp [gi, hP]⟩

theorem ge_from_bytes_ext_to_bytes_ext_roundtrip (chk : Bool) (g : Ge) (hg : GeOK g) (hon : GeOn 7 g) :
    ∃ b g', ge_to_bytes_ext chk g = some b ∧ ge_from_bytes_ext chk b = some g' ∧
      GeOK g' ∧ GeOn 7 g' ∧ toPt 7 g' = toPt 7 g := by
  obtain ⟨g', eg', hg', hon', hp', _⟩ := ge_from_bytes_ext_spec chk (toPt 7 g) []
  rw [List.append_nil] at eg'
  exact ⟨Top.ptBytes (toPt 7 g), g', ge_to_bytes_ext_pt chk g hg hon, eg', hg', hon', hp'⟩

theorem ge_to_bytes_ext_from_bytes_ext_roundtrip (chk : Bool) (P : Pt 7) :
    ∃ g, ge_from_bytes_ext chk (Top.ptBytes P) = some g ∧ ge_to_bytes_ext chk g = some (Top.ptBytes P) := by
  obtain ⟨g, eg, hg, hon, hp, _⟩ := ge_from_bytes_ext_spec chk P []
  rw [List.append_nil] at eg
  refine ⟨g, eg, ?_⟩
  rw [ge_to_bytes_ext_pt chk g hg hon, hp]

def NonceOK (x : Ge × Ge) : Prop :=
  GeOK x.1 ∧ x.1.infinity = 0 ∧ GeOn 7 x.1 ∧ GeOK x.2 ∧ x.2.infinity = 0 ∧ GeOn 7 x.2

theorem pubnonce_save_spec (chk : Bool) (x : Ge × Ge) (hx : NonceOK x) :
    musig_pubnonce_save chk x.1 x.2 =
      some (musig_pubnonce_magic ++ Top.ptBytes (toPt 7 x.1) ++ Top.ptBytes (toPt 7 x.2)) := by
  obtain ⟨g0, i0, o0, g1, i1, o1⟩ := hx
  unfold musig_pubnonce_save
  rw [ge_to_bytes_pt chk _ g0 i0 o0, obind, ge_to_bytes_pt chk _ g1 i1 o1, obind]
  rfl

theorem ptBytes_len (P : Pt 7) (hP : P ≠ 0) : (Top.ptBytes P).length = 64 := by
  match P, hP with
  | .zero, h => exact absurd rfl h
  | .some _ _ _, _ => simp [Top.ptBytes, Top.le32_length]

theorem pubnonce_load_spec (chk : Bool) (P0 P1 : Pt 7) (h0 : P0 ≠ 0) (h1 : P1 ≠ 0) :
    ∃ y, musig_pubnonce_load chk (musig_pubnonce_magic ++ Top.ptBytes P0 ++ Top.ptBytes P1) = some y ∧ NonceOK y ∧
      toPt 7 y.1 = P0 ∧ toPt 7 y.2 = P1 := by
  obtain ⟨a, ea, ha, ia, oa, pa⟩ := ge_from_bytes_pt chk P0 h0
  obtain ⟨b, eb, hb, ib, ob, pb⟩ := ge_from_bytes_pt chk P1 h1
  have l0 := ptBytes_len P0 h0
  refine ⟨(a, b), ?_, ⟨ha, ia, oa, hb, ib, ob⟩, pa, pb⟩
  unfold musig_pubnonce_load
  have t4 : (musig_pubnonce_magic ++ Top.ptBytes P0 ++ Top.ptBytes P1).take 4 = musig_pubnonce_magic := by
    rw [List.append_assoc]
    rfl
  have d4 : (musig_pubnonce_magic ++ Top.ptBytes P0 ++ Top.ptBytes P1).drop 4 = Top.ptBytes P0 ++ Top.ptBytes P1 := by
    rw [List.append_assoc]
    rfl
  have d68 : (musig_pubnonce_magic ++ Top.ptBytes P0 ++ Top.ptBytes P1).drop 68 = Top.ptBytes P1 := by
    rw [List.drop_left' (by simp [l0, musig_pubnonce_magic])]
  rw [t4, d4, d68, ge_from_bytes_app chk P0 h0, ea, eb]
  simp

theorem sum_pubnonces_loop_eq (chk : Bool) (pubnonces : List (List UInt8)) (nonces : List (Ge × Ge))
    (hl : pubnonces.length = nonces.length)
    (hp : ∀ j (h1 : j < pubnonces.length) (h2 : j < nonces.length), musig_pubnonce_load chk pubnonces[j] = some nonces[j]) :
    ∀ k i s, sum_pubnonces_loop chk pubnonces k i s = sum_loop chk nonces k i s := by
  intro k
  induction k with
  | zero => intro i s; rfl
  | succ k ih =>
    intro i s
    obtain ⟨s0, s1⟩ := s
    by_cases hi : i < pubnonces.length
    · have hi' : i < nonces.length := by omega
      simp only [sum_pubnonces_loop, sum_loop, hi, hi', ite_true]
      rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hi', obind, obind, hp i hi hi', obind]
      simp only [ih]
    · have hi' : ¬ i < nonces.length := by omega
      simp only [sum_pubnonces_loop, sum_loop, hi, hi', ite_false]

theorem musig_nonce_agg_eq (chk : Bool) (fuel : ℕ) (pubnonces : List (List UInt8)) (nonces : List (Ge × Ge))
    (hl : pubnonces.length = nonces.length) (hne : nonces ≠ [])
    (hp : ∀ j (h1 : j < pubnonces.length) (h2 : j < nonces.length), musig_pubnonce_load chk pubnonces[j] = some nonces[j]) :
    musig_nonce_agg chk fuel pubnonces = (do
      let l ← musig_nonce_agg_pts chk fuel nonces
      let g0 ← l[0]?
      let g1 ← l[1]?
      let a ← musig_aggnonce_save chk g0 g1
      pure (1, a)) := by
  have hz : (pubnonces.length == 0) = false := by
    have : nonces.length ≠ 0 := by simpa using hne
    simp [hl, this]
  unfold musig_nonce_agg musig_sum_pubnonces musig_nonce_agg_pts
  simp only [hz, Bool.false_eq_true, ite_false]
  simp only [sum_pubnonces_loop_eq chk pubnonces nonces hl hp, hl, bind_assoc]

theorem musig_nonce_agg_zero (chk : Bool) (fuel : ℕ) : musig_nonce_agg chk fuel [] = none := by
  simp [musig_nonce_agg]

theorem mapM_some {α β : Type} (f : α → Option β) (g : α → β) :
    ∀ l : List α, (∀ x ∈ l, f x = some (g x)) → l.mapM f = some (l.map g)
  | [], _ => rfl
  | a :: l, h => by
    rw [List.mapM_cons, h a (by simp), mapM_some f g l (fun x hx => h x (by simp [hx]))]
    rfl

noncomputable def saveBytes (x : Ge × Ge) : List UInt8 :=
  musig_pubnonce_magic ++ Top.ptBytes (toPt 7 x.1) ++ Top.ptBytes (toPt 7 x.2)

theorem loaded_exists (chk : Bool) : ∀ nonces : List (Ge × Ge), (∀ x ∈ nonces, NonceOK x) →
    ∃ L : List (Ge × Ge), L.length = nonces.length ∧ (∀ y ∈ L, NonceOK y) ∧
      L.map (fun y => toPt 7 y.1) = nonces.map (fun x => toPt 7 x.1) ∧
      L.map (fun y => toPt 7 y.2) = nonces.map (fun x => toPt 7 x.2) ∧
      ∀ j (h1 : j < (nonces.map saveBytes).length) (h2 : j < L.length),
        musig_pubnonce_load chk (nonces.map saveBytes)[j] = some L[j]
  | [], _ => ⟨[], rfl, by simp, rfl, rfl, fun j h1 => absurd h1 (by simp)⟩
  | x :: rest, hn => by
    obtain ⟨g0, i0, o0, g1, i1, o1⟩ := hn x (by simp)
    have n0 : toPt 7 x.1 ≠ 0 := by
      obtain ⟨hh, e⟩ := Top.toPt_some x.1 i0 o0
      rw [e]
      exact WeierstrassCurve.Affine.Point.some_ne_zero hh
    have n1 : toPt 7 x.2 ≠ 0 := by
      obtain ⟨hh, e⟩ := Top.toPt_some x.2 i1 o1
      rw [e]
      exact WeierstrassCurve.Affine.Point.some_ne_zero hh
    obtain ⟨y, ey, hy, p0, p1⟩ := pubnonce_load_spec chk _ _ n0 n1
    obtain ⟨L, hl, hL, m0, m1, hp⟩ := loaded_exists chk rest (fun z hz => hn z (by simp [hz]))
    refine ⟨y :: L, by simp [hl], ?_, by simp [m0, p0], by simp [m1, p1], ?_⟩
    · intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact hy
      · exact hL z hz
    · intro j h1 h2
      cases j with
      | zero => exact ey
      | succ j => exact hp j (by simpa using h1) (by simpa using h2)

theorem musig_nonce_agg_spec' (chk : Bool) (h0 : H0) (fuel : ℕ) (hfuel : 12 ≤ fuel) (nonces : List (Ge × Ge))
    (hne : nonces ≠ []) (hn : ∀ x ∈ nonces, NonceOK x) :
    (nonces.mapM fun x => musig_pubnonce_save chk x.1 x.2) = some (nonces.map saveBytes) ∧
      musig_nonce_agg chk fuel (nonces.map saveBytes) = some (1, musig_aggnonce_magic ++
        Top.ptBytes (nonces.map (fun x => toPt 7 x.1)).sum ++ Top.ptBytes (nonces.map (fun x => toPt 7 x.2)).sum) := by
  refine ⟨mapM_some _ saveBytes nonces (fun x hx => pubnonce_save_spec chk x (hn x hx)), ?_⟩
  obtain ⟨L, hl, hL, m0, m1, hp⟩ := loaded_exists chk nonces hn
  have hLne : L ≠ [] := fun h => hne (List.eq_nil_of_length_eq_zero (by rw [← hl, h]; rfl))
  rw [musig_nonce_agg_eq chk fuel _ L (by simp [hl]) hLne hp]
  obtain ⟨s0, s1, r, er, ⟨hrl, hr⟩, c0, c1⟩ := musig_nonce_agg_spec chk h0 fuel hfuel L
    (fun x hx => ⟨(hL x hx).1, (hL x hx).2.2.1, (hL x hx).2.2.2.1, (hL x hx).2.2.2.2.2⟩)
  obtain ⟨a0, b0, -, d0⟩ := hr 0 (by simp)
  obtain ⟨a1, b1, -, d1⟩ := hr 1 (by simp)
  have hr2 : r.length = 2 := by simpa using hrl
  have q0 : r[0]? = some (r.getD 0 default) := by
    rw [List.getElem?_eq_getElem (by omega), List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
    rfl
  have q1 : r[1]? = some (r.getD 1 default) := by
    rw [List.getElem?_eq_getElem (by omega), List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
    rfl
  rw [er, obind, q0, obind, q1, obind]
  unfold musig_aggnonce_save
  rw [ge_to_bytes_ext_pt chk _ a0 b0, obind, ge_to_bytes_ext_pt chk _ a1 b1, obind, d0, d1]
  simp only [List.getElem_cons_zero, List.getElem_cons_succ]
  rw [c0, c1, m0, m1]
  rfl

end MagGen
