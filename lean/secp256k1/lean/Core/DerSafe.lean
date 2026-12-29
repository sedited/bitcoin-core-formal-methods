import Core.DerAux
import Scalar.Ops

namespace Core

open Scalar Modinv Field

theorem ite_pure_some {α : Type} (c : Prop) [Decidable c] (x y : α) :
    ∃ r, (if c then (pure x : Option α) else pure y) = some r := by
  by_cases h : c
  · exact ⟨x, by rw [ite_eq_left h]; rfl⟩
  · exact ⟨y, by rw [ite_eq_right h]; rfl⟩

theorem parse_compact_ok (chk : Bool) (t : Nat → UInt8) : ∃ r, parse_compact chk t = some r := by
  obtain ⟨a, ha, _⟩ := set_b32_spec chk t
  obtain ⟨b, hb, _⟩ := set_b32_spec chk (fun i => t (i + 32))
  simp only [parse_compact, ha, hb, Option.bind_eq_bind, Option.bind_some]
  exact ite_pure_some _ _ _

theorem sub_ok (a b : UInt64) (h : b.toNat ≤ a.toNat) : (a - b).toNat = a.toNat - b.toNat := by
  rw [UInt64.toNat_sub_of_le]; rw [UInt64.le_iff_toNat_le]; exact h

theorem ne_len (p len : UInt64) (h1 : p.toNat ≤ len.toNat) (h2 : ¬ p = len) : p.toNat < len.toNat := by
  have : p.toNat ≠ len.toNat := fun e => h2 (UInt64.toNat_inj.mp e)
  omega

theorem gt_iff (a b : UInt64) : a > b ↔ b.toNat < a.toNat := UInt64.lt_iff_toNat_lt

theorem seq_hdr_ok (I : Input) : ∃ r, seq_hdr I = some r ∧ ∀ pos, r = some pos → pos.toNat ≤ I.len.toNat := by
  simp only [seq_hdr]
  by_cases h0 : (0 : UInt64) = I.len
  · simp only [h0, ite_true]; exact ⟨none, rfl, fun _ h => by cases h⟩
  · simp only [h0, ite_false]
    have l0 : (0 : UInt64).toNat < I.len.toNat := ne_len 0 I.len (by simp) h0
    simp only [rd_ok I 0 l0, Option.bind_eq_bind, Option.bind_some]
    split
    · exact ⟨none, rfl, fun _ h => by cases h⟩
    · have e1 : ((0 : UInt64) + 1).toNat = 1 := by rw [add1 0 I.len l0]; rfl
      split
      · exact ⟨none, rfl, fun _ h => by cases h⟩
      · rename_i h1
        have l1 : ((0 : UInt64) + 1).toNat < I.len.toNat := ne_len _ I.len (by omega) h1
        simp only [rd_ok I _ l1, Option.bind_some]
        have e2 := add1 ((0 : UInt64) + 1) I.len l1
        split
        · split
          · exact ⟨none, rfl, fun _ h => by cases h⟩
          · rename_i hle
            rw [gt_iff] at hle
            refine ⟨_, rfl, fun pos h => ?_⟩
            cases h
            have hs := sub_ok I.len (0 + 1 + 1) (by omega)
            rw [addn _ _ I.len (by omega)]; omega
        · exact ⟨_, rfl, fun pos h => by cases h; omega⟩

theorem int_len_ok (I : Input) (pos : UInt64) (hp : pos.toNat ≤ I.len.toNat) :
    ∃ r, int_len I pos = some r ∧ ∀ l p, r = some (l, p) → p.toNat ≤ I.len.toNat := by
  simp only [int_len]
  by_cases h0 : pos = I.len
  · simp only [h0, ite_true]; exact ⟨none, rfl, fun _ _ h => by cases h⟩
  · simp only [h0, ite_false]
    have l0 := ne_len pos I.len hp h0
    simp only [rd_ok I pos l0, Option.bind_eq_bind, Option.bind_some]
    have e1 := add1 pos I.len l0
    split
    · rename_i hhi
      split
      · exact ⟨none, rfl, fun _ _ h => by cases h⟩
      · rename_i hle
        rw [gt_iff] at hle
        have hb := (I.b pos.toNat).toUInt64.toNat_lt
        have hsub := sub_ok I.len (pos + 1) (by omega)
        have hlbv : ((I.b pos.toNat).toUInt64 - 0x80).toNat ≤ I.len.toNat - (pos + 1).toNat := by omega
        obtain ⟨l', p', hs, h1, h2, _, _⟩ := strip_spec I (((I.b pos.toNat).toUInt64 - 0x80).toNat + 1)
          ((I.b pos.toNat).toUInt64 - 0x80) (pos + 1) (by omega) (by omega)
        simp only [skip_eq_strip, hs, Option.bind_some]
        split
        · exact ⟨none, rfl, fun _ _ h => by cases h⟩
        · rename_i h4
          have h4' : l'.toNat < 4 := by
            have : ¬ (4 : UInt64) ≤ l' := h4
            rw [UInt64.le_iff_toNat_le] at this; simp at this; omega
          simp only [read_len_spec I l'.toNat l' p' 0 rfl h4' (by omega) (by simpa using Nat.two_pow_pos _), Option.bind_some]
          refine ⟨_, rfl, fun l p h => ?_⟩
          cases h
          rw [addn _ _ I.len (by omega)]; omega
    · exact ⟨_, rfl, fun l p h => by cases h; omega⟩

theorem int_elem_ok (I : Input) (pos : UInt64) (hp : pos.toNat ≤ I.len.toNat) :
    ∃ r, int_elem I pos = some r ∧ ∀ s l, r = some (s, l) → s.toNat + l.toNat ≤ I.len.toNat := by
  simp only [int_elem]
  by_cases h0 : pos = I.len
  · simp only [h0, ite_true]; exact ⟨none, rfl, fun _ _ h => by cases h⟩
  · simp only [h0, ite_false]
    have l0 := ne_len pos I.len hp h0
    simp only [rd_ok I pos l0, Option.bind_eq_bind, Option.bind_some]
    split
    · exact ⟨none, rfl, fun _ _ h => by cases h⟩
    · have e1 := add1 pos I.len l0
      obtain ⟨r, hr, hb⟩ := int_len_ok I (pos + 1) (by omega)
      simp only [hr, Option.bind_some]
      rcases r with _ | ⟨l, p⟩
      · exact ⟨none, rfl, fun _ _ h => by cases h⟩
      · have hp' := hb l p rfl
        simp only
        split
        · exact ⟨none, rfl, fun _ _ h => by cases h⟩
        · rename_i hle
          rw [gt_iff, sub_ok I.len p hp'] at hle
          exact ⟨_, rfl, fun s l' h => by cases h; omega⟩

theorem fill_ok (I : Input) (rpos rlen spos slen : UInt64)
    (hr : rpos.toNat + rlen.toNat ≤ I.len.toNat) (hs : spos.toNat + slen.toNat ≤ I.len.toNat) :
    ∃ r, fill I rpos rlen spos slen = some r := by
  simp only [fill]
  obtain ⟨l1, p1, h1, e1, _, _, _⟩ := strip_spec I (rlen.toNat + 1) rlen rpos (by omega) (by omega)
  obtain ⟨l2, p2, h2, e2, _, _, _⟩ := strip_spec I (slen.toNat + 1) slen spos (by omega) (by omega)
  simp (disch := omega) only [h1, h2, copy_spec, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
  repeat' split
  all_goals exact ⟨_, rfl⟩

theorem finish_ok (chk : Bool) (ov : Bool) (t : Nat → UInt8) : ∃ r s, finish chk ov t = some (1, r, s) := by
  obtain ⟨⟨a, r0, s0⟩, hz⟩ := parse_compact_ok chk zero
  obtain ⟨⟨b, r1, s1⟩, ht⟩ := parse_compact_ok chk t
  simp only [finish]
  cases ov
  · simp only [Bool.false_eq_true, ite_false, ht, Option.bind_eq_bind, Option.bind_some]
    split
    · exact ⟨_, _, rfl⟩
    · simp only [hz, Option.bind_some]; exact ⟨_, _, rfl⟩
  · simp only [ite_true, hz, Option.bind_eq_bind, Option.bind_some]; exact ⟨_, _, rfl⟩

theorem parse_der_lax_total (chk : Bool) (I : Input) :
    ∃ ret r s, parse_der_lax chk I = some (ret, r, s) ∧ (ret = 0 ∨ ret = 1) := by
  obtain ⟨⟨a, r0, s0⟩, hz⟩ := parse_compact_ok chk zero
  simp only [parse_der_lax, hz, Option.bind_eq_bind, Option.bind_some]
  obtain ⟨h, hh, hhb⟩ := seq_hdr_ok I
  simp only [hh, Option.bind_some]
  rcases h with _ | pos
  · exact ⟨0, r0, s0, rfl, Or.inl rfl⟩
  · simp only
    obtain ⟨e1, he1, hb1⟩ := int_elem_ok I pos (hhb pos rfl)
    simp only [he1, Option.bind_some]
    rcases e1 with _ | ⟨rpos, rlen⟩
    · exact ⟨0, r0, s0, rfl, Or.inl rfl⟩
    · simp only
      have hr := hb1 rpos rlen rfl
      obtain ⟨e2, he2, hb2⟩ := int_elem_ok I (rpos + rlen) (by rw [addn _ _ I.len hr]; exact hr)
      simp only [he2, Option.bind_some]
      rcases e2 with _ | ⟨spos, slen⟩
      · exact ⟨0, r0, s0, rfl, Or.inl rfl⟩
      · simp only
        obtain ⟨⟨ov, t⟩, hf⟩ := fill_ok I rpos rlen spos slen hr (hb2 spos slen rfl)
        simp only [hf, Option.bind_some]
        obtain ⟨r, s, hfin⟩ := finish_ok chk ov t
        exact ⟨1, r, s, hfin, Or.inr rfl⟩

end Core
