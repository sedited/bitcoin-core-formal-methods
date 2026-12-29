import Sha256.CoreHash256
import Sha256.CoreFinal

namespace CoreSha

open Sha256 (St BufRel)

theorem finalize_buf (tr : TransformType) (hc : TrOK tr) (h : CSHA256) (M : List UInt8)
    (hr : BufRel h.s h.buf h.bytes.toNat M) (hl : M.length < 2 ^ 61) :
    ∃ h', Finalize tr h = some (Sha256.sha256 M, h') ∧ h'.buf.length = 64 := by
  have hL : h.bytes.toNat = M.length := hr.1
  have hm : (h.bytes % 64).toNat = M.length % 64 := by rw [UInt64.toNat_mod, hL]; rfl
  have hn : (1 + (119 - h.bytes % 64) % 64).toNat = 1 + (119 - M.length % 64) % 64 := by
    have e1 : (119 - h.bytes % 64).toNat = 119 - M.length % 64 := by
      rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, hm]; simp; omega), hm]; rfl
    have e2 : ((119 - h.bytes % 64) % 64).toNat = (119 - M.length % 64) % 64 := by
      rw [UInt64.toNat_mod, e1]; rfl
    rw [UInt64.toNat_add, e2]
    simp only [UInt64.toNat_one]
    exact Nat.mod_eq_of_lt (by omega)
  have hp : pad.take (1 + (119 - h.bytes % 64) % 64).toNat =
      0x80 :: List.replicate ((119 - M.length % 64) % 64) 0 := by
    rw [hn, pad_take _ (by omega) (by omega), Nat.add_sub_cancel_left]
  obtain ⟨h1, e1, hr1⟩ := write_spec tr hc h M (0x80 :: List.replicate ((119 - M.length % 64) % 64) 0) hr
    (by simp; omega)
  have hsz := WriteBE64_eq h.bytes (by omega)
  obtain ⟨h2, e2, hr2⟩ := write_spec tr hc h1 _ (Sha256.be64 (8 * h.bytes.toNat)) hr1
    (by simp [Sha256.be64]; omega)
  obtain ⟨h3, e3⟩ := finalize_spec tr hc h M hr hl
  refine ⟨h2, ?_, hr2.2.1⟩
  have e4 : Finalize tr h = some (WriteBE32 h2.s.a ++ WriteBE32 h2.s.b ++ WriteBE32 h2.s.c ++ WriteBE32 h2.s.d ++
      WriteBE32 h2.s.e ++ WriteBE32 h2.s.f ++ WriteBE32 h2.s.g ++ WriteBE32 h2.s.h, h2) := by
    simp only [Finalize, hp, e1, hsz, e2, Option.pure_def, Option.bind_eq_bind, Option.bind_some]
  rw [e4] at e3 ⊢
  rw [(Prod.mk.inj (Option.some.inj e3)).1]

theorem CHash256_spec (tr : TransformType) (hc : TrOK tr) (h : CHash256) (hb : h.sha.buf.length = 64)
    (ws : List (List UInt8)) (hl : ws.flatten.length < 2 ^ 61) :
    ((ws.foldl (fun st d => st.bind fun h => h.Write tr d) (some h.Reset)).bind (CHash256.Finalize tr)).map
      Prod.fst = some (Sha256.sha256 (Sha256.sha256 ws.flatten)) := by
  have lift : ∀ (ws : List (List UInt8)) (h : CSHA256),
      ws.foldl (fun st d => st.bind fun h => CHash256.Write tr h d) (some ⟨h⟩) =
        (ws.foldl (fun st d => st.bind fun h => CoreSha.Write tr h d) (some h)).map CHash256.mk := by
    intro ws
    induction ws with
    | nil => intro h; rfl
    | cons d ws ih =>
      intro h
      simp only [List.foldl_cons, Option.bind_some, CHash256.Write, Option.pure_def, Option.bind_eq_bind]
      cases e : CoreSha.Write tr h d with
      | none =>
        have hn : ∀ (ws : List (List UInt8)) (f : CHash256 → List UInt8 → Option CHash256),
            ws.foldl (fun st d => st.bind fun h => f h d) none = none := by
          intro ws f
          induction ws with
          | nil => rfl
          | cons _ _ ih' => exact ih'
        have hn' : ∀ (ws : List (List UInt8)) (f : CSHA256 → List UInt8 → Option CSHA256),
            ws.foldl (fun st d => st.bind fun h => f h d) none = none := by
          intro ws f
          induction ws with
          | nil => rfl
          | cons _ _ ih' => exact ih'
        simp only [Option.bind_none]
        rw [hn, hn']
        rfl
      | some h' =>
        simp only [Option.bind_some]
        exact ih h'
  have hr0 := rel_reset h.sha hb
  obtain ⟨h1, e1, hr1⟩ := fold_spec tr hc ws _ [] hr0 (by simp only [List.nil_append]; omega)
  rw [List.nil_append] at hr1
  obtain ⟨h2, e2, hb2⟩ := finalize_buf tr hc h1 _ hr1 hl
  have hr3 := rel_reset h2 hb2
  have hl32 := Sha256.sha256_len ws.flatten
  obtain ⟨h4, e4, hr4⟩ := write_spec tr hc (Reset h2) [] (Sha256.sha256 ws.flatten) hr3 (by simp [hl32])
  rw [List.nil_append] at hr4
  obtain ⟨h5, e5⟩ := finalize_spec tr hc h4 _ hr4 (by rw [hl32]; decide)
  rw [show h.Reset = ⟨CoreSha.Reset h.sha⟩ from rfl, lift, e1]
  simp only [Option.map_some, Option.bind_some, CHash256.Finalize, e2, e4, e5, Option.pure_def,
    Option.bind_eq_bind]

theorem Hash1_spec (tr : TransformType) (hc : TrOK tr) (buf in1 : List UInt8) (hb : buf.length = 64)
    (hl : in1.length < 2 ^ 61) : Hash1 tr buf in1 = some (Sha256.sha256 (Sha256.sha256 in1)) := by
  have := CHash256_spec tr hc ⟨⟨Initialize, buf, 0⟩⟩ hb [in1] (by simpa using hl)
  simp only [List.foldl_cons, List.foldl_nil, Option.bind_some, List.flatten_cons, List.flatten_nil,
    List.append_nil] at this
  have e : CHash256.create buf = CHash256.Reset ⟨⟨Initialize, buf, 0⟩⟩ := rfl
  rw [Hash1, e]
  revert this
  cases (CHash256.Reset ⟨⟨Initialize, buf, 0⟩⟩).Write tr in1 with
  | none => intro h; cases h
  | some w =>
    simp only [Option.bind_some, Option.bind_eq_bind, Option.pure_def]
    cases CHash256.Finalize tr w with
    | none => intro h; cases h
    | some p => intro h; simpa using h

theorem Hash2_spec (tr : TransformType) (hc : TrOK tr) (buf in1 in2 : List UInt8) (hb : buf.length = 64)
    (hl : in1.length + in2.length < 2 ^ 61) :
    Hash2 tr buf in1 in2 = some (Sha256.sha256 (Sha256.sha256 (in1 ++ in2))) := by
  have := CHash256_spec tr hc ⟨⟨Initialize, buf, 0⟩⟩ hb [in1, in2] (by simpa using hl)
  simp only [List.foldl_cons, List.foldl_nil, Option.bind_some, List.flatten_cons, List.flatten_nil,
    List.append_nil] at this
  have e : CHash256.create buf = CHash256.Reset ⟨⟨Initialize, buf, 0⟩⟩ := rfl
  rw [Hash2, e]
  revert this
  cases (CHash256.Reset ⟨⟨Initialize, buf, 0⟩⟩).Write tr in1 with
  | none => intro h; cases h
  | some w =>
    simp only [Option.bind_some, Option.bind_eq_bind, Option.pure_def]
    cases w.Write tr in2 with
    | none => intro h; cases h
    | some w2 =>
      simp only [Option.bind_some]
      cases CHash256.Finalize tr w2 with
      | none => intro h; cases h
      | some p => intro h; simpa using h

end CoreSha
