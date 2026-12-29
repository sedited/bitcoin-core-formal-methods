import Top.Parse
import Scalar.Ops2

namespace Top

open Field Spec Group Modinv Scalar

def sigBytes (r s : ℕ) : List UInt8 := le32 r ++ le32 s

def scOfNat (v : ℕ) : Sc :=
  ⟨UInt64.ofNat v, UInt64.ofNat (v / 2 ^ 64), UInt64.ofNat (v / 2 ^ 128), UInt64.ofNat (v / 2 ^ 192)⟩

def normS (s : ℕ) : ℕ := if n / 2 < s then n - s else s

theorem N_eq : Scalar.N = Spec.n := rfl

theorem sval_scOfNat (v : ℕ) (h : v < 2 ^ 256) : sval (scOfNat v) = v := by
  simp only [sval, scOfNat, UInt64.toNat_ofNat']
  omega

theorem le32_sc (v : ℕ) (h : v < 2 ^ 256) : le32 v = scBytes (scOfNat v) := by
  rw [scBytes_eq, sval_scOfNat v h]

theorem signature_load_spec (r s : ℕ) (hr : r < n) (hs : s < n) :
    ∃ a b, signature_load (sigBytes r s) = (a, b) ∧ sval a = r ∧ sval b = s := by
  have hr' : r < 2 ^ 256 := lt_trans hr (by decide)
  have hs' : s < 2 ^ 256 := lt_trans hs (by decide)
  refine ⟨scOfNat r, scOfNat s, ?_, sval_scOfNat r hr', sval_scOfNat s hs'⟩
  simp only [signature_load, sigBytes]
  rw [le32_sc r hr', le32_sc s hs']
  have h1 := scOf_scBytes [] (scBytes (scOfNat s)) (scOfNat r)
  have h2 := scOf_scBytes (scBytes (scOfNat r)) [] (scOfNat s)
  simp only [List.nil_append, List.append_nil, scBytes_length, List.length_nil] at h1 h2
  rw [h1, h2]

theorem signature_save_spec (a b : Sc) : signature_save a b = sigBytes (sval a) (sval b) := by
  simp only [signature_save, sigBytes, scBytes_eq]

theorem signature_parse_compact_spec (chk : Bool) (input64 : List UInt8) (hl : input64.length = 64) :
    signature_parse_compact chk input64 =
      some (if beNat (input64.take 32) < n ∧ beNat (input64.drop 32) < n then
        (1, sigBytes (beNat (input64.take 32)) (beNat (input64.drop 32))) else (0, zeros64)) := by
  have hb1 : b32 (at32 input64 0) = beNat (input64.take 32) := by
    rw [at32_b32 _ _ (by omega), beNat_eq, List.drop_zero]
  have hb2 : b32 (at32 input64 32) = beNat (input64.drop 32) := by
    rw [at32_b32 _ _ (by omega), beNat_eq, List.take_of_length_le (by simp; omega)]
  obtain ⟨r, e1, v1⟩ := set_b32_spec chk (at32 input64 0)
  obtain ⟨s, e2, v2⟩ := set_b32_spec chk (at32 input64 32)
  simp only [signature_parse_compact]
  rw [e1, obind, e2, obind]
  simp only [hb1, hb2, N_eq] at v1 v2 ⊢
  by_cases c1 : beNat (input64.take 32) < n
  · by_cases c2 : beNat (input64.drop 32) < n
    · simp only [show ¬ n ≤ beNat (input64.take 32) by omega, show ¬ n ≤ beNat (input64.drop 32) by omega, ite_false,
        c1, c2, and_self, ite_true, signature_save_spec, v1, v2, Nat.mod_eq_of_lt c1, Nat.mod_eq_of_lt c2]
      rfl
    · simp [show ¬ n ≤ beNat (input64.take 32) by omega, show n ≤ beNat (input64.drop 32) by omega, c2]
  · simp [show n ≤ beNat (input64.take 32) by omega, c1]

theorem NH_eq : Scalar.NH = n / 2 := rfl

theorem signature_normalize_spec (chk out : Bool) (r s : ℕ) (hr : r < n) (hs : s < n) :
    signature_normalize chk out (sigBytes r s) =
      some (if n / 2 < s then 1 else 0, if out then some (sigBytes r (normS s)) else none) := by
  obtain ⟨a, b, el, va, vb⟩ := signature_load_spec r s hr hs
  have hb : sval b < Scalar.N := by rw [vb]; exact hs
  simp only [signature_normalize, el]
  rw [is_high_spec chk b hb, obind, vb, NH_eq]
  have hi : (if n / 2 < s then (1 : Int32) else 0).toInt = if n / 2 < s then 1 else 0 := by split <;> rfl
  rw [hi]
  cases out
  · rfl
  · simp only [ite_true]
    by_cases h : n / 2 < s
    · obtain ⟨b', eb, vb'⟩ := negate_spec chk b hb
      simp only [h, ite_true, show ((1 : Int) != 0) = true by decide]
      rw [eb, obind, signature_save_spec, va, vb', vb, normS, ite_eq_left h, N_eq, Nat.mod_eq_of_lt (by omega)]
      rfl
    · simp only [h, ite_false, show ((0 : Int) != 0) = false by decide, Bool.false_eq_true]
      rw [obind_pure, signature_save_spec, va, vb, normS, ite_eq_right h]
      rfl

end Top
