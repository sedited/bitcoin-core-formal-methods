import Ser.Impl
import Core.DerStrict
import Bip340.Challenge
import Scalar.Split
import Top.Sig
import Sign.Bip340Sound

namespace Ser

open Field Scalar Top Core Spec

def DerOk (L : List UInt8) : Prop :=
  L ≠ [] ∧ L.getD 0 0 < 0x80 ∧ (1 < L.length → ¬ (L.getD 0 0 = 0 ∧ L.getD 1 0 < 0x80))

theorem bval_zero_cons (l : List UInt8) : bval (0 :: l) = bval l := by
  rw [bval_cons]; simp

theorem strip_ok : ∀ l : List UInt8, l ≠ [] → l.getD 0 0 < 0x80 →
    DerOk (der_strip l) ∧ (der_strip l).length ≤ l.length ∧ bval (der_strip l) = bval l
  | [], h, _ => absurd rfl h
  | [a], _, ha => ⟨⟨by simp [der_strip], by simpa [der_strip] using ha, by simp [der_strip]⟩, by simp [der_strip],
      by simp [der_strip]⟩
  | a :: b :: t, _, ha => by
    unfold der_strip
    by_cases c : (a == 0 && b < 0x80) = true
    · rw [ite_eq_left c]
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at c
      obtain ⟨h1, h2, h3⟩ := strip_ok (b :: t) (by simp) (by simpa using c.2)
      refine ⟨h1, by simp at h2 ⊢; omega, ?_⟩
      rw [h3, c.1, bval_zero_cons]
    · rw [ite_eq_right c]
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, not_and] at c
      refine ⟨⟨by simp, ha, fun _ h => ?_⟩, le_refl _, rfl⟩
      simp only [List.getD_cons_zero, List.getD_cons_succ] at h
      exact absurd h.2 (c h.1)

theorem u8_and80 (x : UInt8) : x &&& 0x80 = 0 ↔ x < 0x80 := by
  have hx := x.toNat_lt
  have e : (x &&& 0x80 = 0) ↔ (x &&& 0x80).toNat = 0 := by
    constructor
    · intro h; rw [h]; rfl
    · intro h; exact UInt8.toNat_inj.mp (by rw [h]; rfl)
  rw [e, UInt8.toNat_and, show (0x80 : UInt8).toNat = 128 from rfl, and128, UInt8.lt_iff_toNat_lt,
    show (0x80 : UInt8).toNat = 128 from rfl]
  omega

def derOf (R S : List UInt8) : List UInt8 :=
  [0x30, (4 + S.length + R.length).toUInt8, 0x02, R.length.toUInt8] ++ R ++ [0x02, S.length.toUInt8] ++ S

theorem toUInt8_toNat (k : ℕ) (h : k < 256) : k.toUInt8.toNat = k := by
  rw [Nat.toUInt8_eq, UInt8.toNat_ofNat', Nat.mod_eq_of_lt h]

section
variable (R S : List UInt8) (ht : UInt8)

theorem dget_pre (i : ℕ) (hi : i < 4) :
    (derOf R S ++ [ht])[i]? = [0x30, (4 + S.length + R.length).toUInt8, 0x02, R.length.toUInt8][i]? := by
  simp only [derOf, List.append_assoc]
  rw [List.getElem?_append_left (by simp; omega)]

theorem dget_R (j : ℕ) (hj : j < R.length) : (derOf R S ++ [ht])[4 + j]? = R[j]? := by
  simp only [derOf, List.append_assoc]
  rw [List.getElem?_append_right (by simp), show 4 + j - [0x30, (4 + S.length + R.length).toUInt8, 0x02,
    R.length.toUInt8].length = j by simp, List.getElem?_append_left hj]

theorem dget_m0 : (derOf R S ++ [ht])[R.length + 4]? = some 0x02 := by
  simp only [derOf, List.append_assoc]
  rw [List.getElem?_append_right (by simp), List.getElem?_append_right (by simp)]
  simp

theorem dget_m1 : (derOf R S ++ [ht])[5 + R.length]? = some S.length.toUInt8 := by
  simp only [derOf, List.append_assoc]
  rw [List.getElem?_append_right (by simp; omega), List.getElem?_append_right (by simp; omega)]
  simp only [List.length_cons, List.length_nil]
  rw [show 5 + R.length - 4 - R.length = 1 by omega]
  rfl

theorem dget_S (j : ℕ) (hj : j < S.length) : (derOf R S ++ [ht])[R.length + 6 + j]? = S[j]? := by
  simp only [derOf, List.append_assoc]
  rw [List.getElem?_append_right (by simp; omega), List.getElem?_append_right (by simp; omega)]
  rw [List.getElem?_append_right (by simp; omega)]
  simp only [List.length_cons, List.length_nil]
  rw [show R.length + 6 + j - (0 + 1 + 1 + 1 + 1) - R.length - (0 + 1 + 1) = j by omega,
    List.getElem?_append_left hj]

theorem derOf_len : (derOf R S ++ [ht]).length = R.length + S.length + 7 := by
  simp [derOf]; omega

end

theorem getD_eq_some (L : List UInt8) (j : ℕ) (h : j < L.length) : L[j]? = some (L.getD j 0) := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]; rfl

theorem derOf_valid (R S : List UInt8) (ht : UInt8) (hR : DerOk R) (hS : DerOk S) (hRl : R.length ≤ 33)
    (hSl : S.length ≤ 33) : is_valid_sig_encoding (derOf R S ++ [ht]) = some true := by
  obtain ⟨hR0, hRh, hRm⟩ := hR
  obtain ⟨hS0, hSh, hSm⟩ := hS
  have hR1 : 1 ≤ R.length := List.length_pos_iff.mpr hR0
  have hS1 : 1 ≤ S.length := List.length_pos_iff.mpr hS0
  have a0 := dget_pre R S ht 0 (by decide)
  have a1 := dget_pre R S ht 1 (by decide)
  have a2 := dget_pre R S ht 2 (by decide)
  have a3 := dget_pre R S ht 3 (by decide)
  have a4 := dget_R R S ht 0 (by omega)
  have mS := dget_m1 R S ht
  have m0 := dget_m0 R S ht
  have s0 := dget_S R S ht 0 (by omega)
  rw [getD_eq_some R 0 (by omega)] at a4
  rw [getD_eq_some S 0 (by omega), Nat.add_zero] at s0
  simp only [List.getElem?_cons_zero, List.getElem?_cons_succ] at a0 a1 a2 a3
  have hlen := derOf_len R S ht
  have lR : R.length.toUInt8.toNat = R.length := toUInt8_toNat _ (by omega)
  have lS : S.length.toUInt8.toNat = S.length := toUInt8_toNat _ (by omega)
  have l1 : (4 + S.length + R.length).toUInt8.toNat = 4 + S.length + R.length := toUInt8_toNat _ (by omega)
  have r1 : 1 < R.length → (derOf R S ++ [ht])[5]? = some (R.getD 1 0) := fun h => by
    rw [show 5 = 4 + 1 from rfl, dget_R R S ht 1 h, getD_eq_some R 1 h]
  have s1 : 1 < S.length → (derOf R S ++ [ht])[R.length + 7]? = some (S.getD 1 0) := fun h => by
    rw [show R.length + 7 = R.length + 6 + 1 by omega, dget_S R S ht 1 h, getD_eq_some S 1 h]
  unfold is_valid_sig_encoding
  simp only [at?, hlen, a0, a1, a2, a3, Option.bind_eq_bind, Option.bind_some, lR, l1]
  rw [ite_eq_right (show ¬ (R.length + S.length + 7 < 9) by omega),
    ite_eq_right (show ¬ (R.length + S.length + 7 > 73) by omega),
    ite_eq_right (show ¬ ((48 : UInt8) ≠ 48) by decide),
    ite_eq_right (show ¬ (4 + S.length + R.length ≠ R.length + S.length + 7 - 3) by omega),
    ite_eq_right (show ¬ (5 + R.length ≥ R.length + S.length + 7) by omega), mS]
  simp only [Option.bind_some, lS]
  rw [ite_eq_right (show ¬ (R.length + S.length + 7 ≠ R.length + S.length + 7) by omega),
    ite_eq_right (show ¬ ((2 : UInt8) ≠ 2) by decide), ite_eq_right (show ¬ (R.length = 0) by omega),
    show (4 : ℕ) = 4 + 0 from rfl, a4]
  simp only [Option.bind_some]
  rw [ite_eq_right (show ¬ (R.getD 0 0 &&& 128 ≠ 0) by rw [not_not, u8_and80]; exact hRh)]
  have tailS : ((derOf R S ++ [ht])[R.length + 4]?.bind fun a_3 =>
      if a_3 ≠ 2 then pure false
      else if S.length = 0 then pure false
      else (derOf R S ++ [ht])[R.length + 6]?.bind fun a_4 =>
        if a_4 &&& 128 ≠ 0 then pure false
        else if S.length > 1 then
          (derOf R S ++ [ht])[R.length + 7]?.bind fun a =>
            if a_4 = 0 ∧ a &&& 128 = 0 then pure false else pure true
        else pure true) = some true := by
    rw [m0]
    simp only [Option.bind_some]
    rw [ite_eq_right (show ¬ ((2 : UInt8) ≠ 2) by decide), ite_eq_right (show ¬ (S.length = 0) by omega), s0]
    simp only [Option.bind_some]
    rw [ite_eq_right (show ¬ (S.getD 0 0 &&& 128 ≠ 0) by rw [not_not, u8_and80]; exact hSh)]
    by_cases hS2 : S.length > 1
    · rw [ite_eq_left hS2, s1 hS2]
      simp only [Option.bind_some]
      rw [ite_eq_right (show ¬ (S.getD 0 0 = 0 ∧ S.getD 1 0 &&& 128 = 0) by rw [u8_and80]; exact hSm hS2)]
      rfl
    · rw [ite_eq_right hS2]
      rfl
  by_cases hR2 : R.length > 1
  · rw [ite_eq_left hR2, r1 hR2]
    simp only [Option.bind_some]
    rw [ite_eq_right (show ¬ (R.getD 0 0 = 0 ∧ R.getD 1 0 &&& 128 = 0) by rw [u8_and80]; exact hRm hR2)]
    exact tailS
  · rw [ite_eq_right hR2]
    exact tailS

theorem signature_load_app (r s : ℕ) (hr : r < n) (hs : s < n) (B : List UInt8) :
    ∃ a b, signature_load (sigBytes r s ++ B) = (a, b) ∧ sval a = r ∧ sval b = s := by
  have hr' : r < 2 ^ 256 := lt_trans hr (by decide)
  have hs' : s < 2 ^ 256 := lt_trans hs (by decide)
  refine ⟨scOfNat r, scOfNat s, ?_, sval_scOfNat r hr', sval_scOfNat s hs'⟩
  simp only [signature_load, sigBytes]
  rw [le32_sc r hr', le32_sc s hs']
  have h1 := scOf_scBytes [] (scBytes (scOfNat s) ++ B) (scOfNat r)
  have h2 := scOf_scBytes (scBytes (scOfNat r)) B (scOfNat s)
  simp only [List.nil_append, scBytes_length, List.length_nil, List.append_assoc] at h1 h2
  rw [List.append_assoc, h1, h2]

theorem getD_app (L : List UInt8) (x : UInt8) (i : ℕ) (h : i < L.length) : (L ++ [x]).getD i 0 = L.getD i 0 := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem getD_of_some (L : List UInt8) (i : ℕ) (v : UInt8) (h : L[i]? = some v) : L.getD i 0 = v := by
  rw [List.getD_eq_getElem?_getD, h]; rfl

theorem derOf_RS (R S : List UInt8) (hR1 : R.length ≤ 33) (hS1 : S.length ≤ 33) :
    derR (derOf R S) = bval R ∧ derS (derOf R S) = bval S := by
  have hl := derOf_len R S 0
  have hlen : (derOf R S).length = R.length + S.length + 6 := by simp at hl; omega
  have g3 : (derOf R S).getD 3 0 = R.length.toUInt8 := by
    rw [← getD_app _ 0 3 (by omega)]; exact getD_of_some _ _ _ (by rw [dget_pre R S 0 3 (by decide)]; rfl)
  have g5 : (derOf R S).getD (R.length + 5) 0 = S.length.toUInt8 := by
    rw [← getD_app _ 0 _ (by omega), show R.length + 5 = 5 + R.length by omega]
    exact getD_of_some _ _ _ (dget_m1 R S 0)
  have lR : R.length.toUInt8.toNat = R.length := toUInt8_toNat _ (by omega)
  have lS : S.length.toUInt8.toNat = S.length := toUInt8_toNat _ (by omega)
  constructor
  · unfold derR
    rw [g3, lR, bv_congr _ (fun i => R.getD i 0) _ (fun i hi => by
      rw [← getD_app _ 0 _ (by omega), getD_of_some _ _ _ (by rw [dget_R R S 0 i hi, getD_eq_some R i hi])]),
      Bip340.bv_getD R _ (le_refl _), List.take_length]
  · unfold derS
    rw [g3, lR, g5, lS, bv_congr _ (fun i => S.getD i 0) _ (fun i hi => by
      rw [← getD_app _ 0 _ (by omega), getD_of_some _ _ _ (by rw [dget_S R S 0 i hi, getD_eq_some S i hi])]),
      Bip340.bv_getD S _ (le_refl _), List.take_length]

theorem strip_be (chk : Bool) (a : Sc) (v : ℕ) (hv : v < n) (ha : sval a = v) :
    ∃ l, get_b32 chk a = some l ∧ DerOk (der_strip (0 :: l)) ∧ (der_strip (0 :: l)).length ≤ 33 ∧
      bval (der_strip (0 :: l)) = v := by
  obtain ⟨l, el, ll, lv⟩ := get_b32_spec chk a (by rw [ha, N_eq]; exact hv)
  obtain ⟨h1, h2, h3⟩ := strip_ok (0 :: l) (by simp) (by simp)
  refine ⟨l, el, h1, by simp [ll] at h2; omega, by rw [h3, bval_zero_cons, lv, ha]⟩

theorem serialize_der_spec (chk : Bool) (r s : ℕ) (hr : r < n) (hs : s < n) (outlen : ℕ) (ho : 72 ≤ outlen) :
    ∃ der, ecdsa_signature_serialize_der chk (sigBytes r s) outlen = some (1, der.length, der) ∧
      der.length ≤ 72 ∧ (∀ ht, is_valid_sig_encoding (der ++ [ht]) = some true) ∧ derR der = r ∧ derS der = s := by
  obtain ⟨a, b, el, va, vb⟩ := signature_load_spec r s hr hs
  obtain ⟨la, ea, oka, lena, vala⟩ := strip_be chk a r hr va
  obtain ⟨lb, eb, okb, lenb, valb⟩ := strip_be chk b s hs vb
  have hlen := derOf_len (der_strip (0 :: la)) (der_strip (0 :: lb)) 0
  simp only [List.length_append, List.length_singleton] at hlen
  obtain ⟨dR, dS⟩ := derOf_RS _ _ lena lenb
  refine ⟨derOf (der_strip (0 :: la)) (der_strip (0 :: lb)), ?_, by omega,
    fun ht => derOf_valid _ _ ht oka okb lena lenb, by rw [dR, vala], by rw [dS, valb]⟩
  unfold ecdsa_signature_serialize_der sig_serialize
  rw [el]
  simp only
  rw [ea, obind, eb, obind, ite_eq_right (by omega)]
  have hdl : (derOf (der_strip (0 :: la)) (der_strip (0 :: lb))).length =
      6 + (der_strip (0 :: lb)).length + (der_strip (0 :: la)).length := by
    simp only [derOf, List.length_append, List.length_cons, List.length_nil]
    omega
  rw [hdl]
  rfl

theorem serialize_der_lax (chk : Bool) (r s : ℕ) (hr : r < n) (hs : s < n) (der : List UInt8)
    (hR : derR der = r) (hS : derS der = s) (hv : is_valid_sig_encoding (der ++ [0]) = some true) :
    ∃ R S, parse_der_lax chk (sigInput der) = some (1, R, S) ∧ sval R = r ∧ sval S = s := by
  obtain ⟨R, S, e, h⟩ := strict_lax chk der 0 hv
  rw [hR, hS, N_eq, ite_eq_left ⟨hr, hs⟩] at h
  exact ⟨R, S, e, h.1, h.2⟩

theorem serialize_compact_spec (chk : Bool) (r s : ℕ) (hr : r < n) (hs : s < n) :
    ecdsa_signature_serialize_compact chk (sigBytes r s) = some (be32 r ++ be32 s) := by
  obtain ⟨a, b, el, va, vb⟩ := signature_load_spec r s hr hs
  obtain ⟨la, ea, lla, lva⟩ := get_b32_spec chk a (by rw [va, N_eq]; exact hr)
  obtain ⟨lb, eb, llb, lvb⟩ := get_b32_spec chk b (by rw [vb, N_eq]; exact hs)
  unfold ecdsa_signature_serialize_compact
  rw [el]
  simp only
  rw [ea, obind, eb, obind, ← be32_bval la lla, ← be32_bval lb llb, lva, lvb, va, vb]
  rfl

theorem serialize_compact_roundtrip (chk : Bool) (r s : ℕ) (hr : r < n) (hs : s < n) :
    signature_parse_compact chk (be32 r ++ be32 s) = some (1, sigBytes r s) := by
  have hl : (be32 r ++ be32 s).length = 64 := by simp [Sign.be32_len]
  rw [signature_parse_compact_spec chk _ hl, List.take_left' (Sign.be32_len r), List.drop_left' (Sign.be32_len r),
    Sign.beNat_be32 r (lt_trans hr (by decide)), Sign.beNat_be32 s (lt_trans hs (by decide)), ite_eq_left ⟨hr, hs⟩]

theorem recoverable_compact_spec (chk : Bool) (r s rc : ℕ) (hr : r < n) (hs : s < n) (hrc : rc < 256) :
    recoverable_signature_serialize_compact chk (sigBytes r s ++ [rc.toUInt8]) = some (be32 r ++ be32 s, (rc : Int)) := by
  obtain ⟨a, b, el, va, vb⟩ := signature_load_app r s hr hs [rc.toUInt8]
  obtain ⟨la, ea, lla, lva⟩ := get_b32_spec chk a (by rw [va, N_eq]; exact hr)
  obtain ⟨lb, eb, llb, lvb⟩ := get_b32_spec chk b (by rw [vb, N_eq]; exact hs)
  have h64 : (sigBytes r s ++ [rc.toUInt8]).getD 64 0 = rc.toUInt8 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp [sigBytes, le32_length])]
    simp [sigBytes, le32_length]
  unfold recoverable_signature_serialize_compact
  rw [el]
  simp only
  rw [h64, toUInt8_toNat rc hrc, ea, obind, eb, obind, ← be32_bval la lla, ← be32_bval lb llb, lva, lvb, va, vb]
  rfl

end Ser
