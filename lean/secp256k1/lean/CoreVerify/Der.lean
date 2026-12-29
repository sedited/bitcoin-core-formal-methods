import Core.DerStrict

namespace CoreVerify

open Core Scalar

theorem parse_compact_lt (chk : Bool) (t : Nat → UInt8) (x : Int) (r s : Sc)
    (h : parse_compact chk t = some (x, r, s)) : sval r < N ∧ sval s < N := by
  obtain ⟨r1, e1, v1⟩ := set_b32_spec chk t
  obtain ⟨s1, e2, v2⟩ := set_b32_spec chk (fun i => t (i + 32))
  have hN : 0 < N := by decide
  simp only [parse_compact, e1, e2, Option.bind_eq_bind, Option.bind_some] at h
  generalize (if N ≤ Field.b32 t then (1 : Int) else 0) = o1 at h
  generalize (if N ≤ Field.b32 (fun i => t (i + 32)) then (1 : Int) else 0) = o2 at h
  by_cases c : o1 = 0 ∧ o2 = 0
  · obtain ⟨rfl, rfl⟩ := c
    simp only [and_self, ite_true, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl, rfl⟩ := h
    rw [v1, v2]
    exact ⟨Nat.mod_lt _ hN, Nat.mod_lt _ hN⟩
  · rw [ite_eq_right c] at h
    simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl, rfl⟩ := h
    exact ⟨hN, hN⟩

theorem finish_lt (chk ov : Bool) (t : Nat → UInt8) (x : Int) (r s : Sc)
    (h : finish chk ov t = some (x, r, s)) : sval r < N ∧ sval s < N := by
  obtain ⟨⟨a0, r0, s0⟩, hz⟩ := parse_compact_ok chk zero
  have b0 := parse_compact_lt chk zero a0 r0 s0 hz
  obtain ⟨⟨a1, r1, s1⟩, ht⟩ := parse_compact_ok chk t
  have b1 := parse_compact_lt chk t a1 r1 s1 ht
  cases ov
  · simp only [finish, Bool.false_eq_true, ite_false, ht, hz, Option.bind_eq_bind, Option.bind_some] at h
    split at h
    · simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl, rfl⟩ := h
      exact b1
    · simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl, rfl⟩ := h
      exact b0
  · simp only [finish, ite_true, hz, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq,
      Prod.mk.injEq] at h
    obtain ⟨-, rfl, rfl⟩ := h
    exact b0

theorem parse_der_lax_lt (chk : Bool) (I : Input) (ret : Int) (r s : Sc)
    (h : parse_der_lax chk I = some (ret, r, s)) : sval r < N ∧ sval s < N := by
  obtain ⟨⟨a, r0, s0⟩, hz⟩ := parse_compact_ok chk zero
  have b0 := parse_compact_lt chk zero a r0 s0 hz
  simp only [parse_der_lax, hz, Option.bind_eq_bind, Option.bind_some] at h
  obtain ⟨hh0, hh, hhb⟩ := seq_hdr_ok I
  simp only [hh, Option.bind_some] at h
  rcases hh0 with _ | pos
  · simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl, rfl⟩ := h
    exact b0
  · simp only at h
    obtain ⟨e1, he1, hb1⟩ := int_elem_ok I pos (hhb pos rfl)
    simp only [he1, Option.bind_some] at h
    rcases e1 with _ | ⟨rpos, rlen⟩
    · simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl, rfl⟩ := h
      exact b0
    · simp only at h
      have hr := hb1 rpos rlen rfl
      obtain ⟨e2, he2, hb2⟩ := int_elem_ok I (rpos + rlen) (by rw [Core.addn _ _ I.len hr]; exact hr)
      simp only [he2, Option.bind_some] at h
      rcases e2 with _ | ⟨spos, slen⟩
      · simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨-, rfl, rfl⟩ := h
        exact b0
      · simp only at h
        obtain ⟨⟨ov, t⟩, hf⟩ := fill_ok I rpos rlen spos slen hr (hb2 spos slen rfl)
        simp only [hf, Option.bind_some] at h
        exact finish_lt chk ov t ret r s h

end CoreVerify
