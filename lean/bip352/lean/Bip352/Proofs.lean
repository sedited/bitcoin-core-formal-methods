import Common.Bytes
import Common.Sha256
import Bech32
import Proofs
import ConvertBits
import Secp256k1
import Bip352.Types
import Bip352.Crypto
import Bip352.Address
import Bip352.Inputs

namespace Bip352

private theorem uint8_eq_of_toNat {a b : UInt8} (h : a.toNat = b.toNat) : a = b := by
  rw [← UInt8.ofNat_toNat (x := a), ← UInt8.ofNat_toNat (x := b), h]

private theorem uint32_eq_of_toNat {a b : UInt32} (h : a.toNat = b.toNat) : a = b := by
  rw [← UInt32.ofNat_toNat (x := a), ← UInt32.ofNat_toNat (x := b), h]

theorem outpoint_serialize_length (op : OutPoint) (h : op.hash.length = 32) :
    op.serialize.length = 36 := by
  simp [OutPoint.serialize, Bytes.le32bytes, h]

private theorem bswap32_toNat (x : UInt32) :
    (bswap32 x).toNat =
      (x.toNat % 256) * 16777216 +
      ((x.toNat / 256) % 256) * 65536 +
      ((x.toNat / 65536) % 256) * 256 +
      (x.toNat / 16777216) := by
  have hx := x.toNat_lt
  have hb0 : x.toUInt8.toNat = x.toNat % 256 := by simp [UInt32.toNat_toUInt8]
  have hb1 : (x >>> 8).toUInt8.toNat = (x.toNat / 256) % 256 := by
    simp [UInt32.toNat_toUInt8, UInt32.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
  have hb2 : (x >>> 16).toUInt8.toNat = (x.toNat / 65536) % 256 := by
    simp [UInt32.toNat_toUInt8, UInt32.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
  have hb3 : (x >>> 24).toUInt8.toNat = x.toNat / 16777216 := by
    simp only [UInt32.toNat_toUInt8, UInt32.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
    have hdiv : x.toNat / 2 ^ ((24 : UInt32).toNat % 32) < 256 := by
      simp only [show (24 : UInt32).toNat % 32 = 24 from rfl, Nat.reducePow]
      omega
    rw [Nat.mod_eq_of_lt hdiv]
    rfl
  unfold bswap32
  simp only [UInt32.toNat_or, UInt32.toNat_shiftLeft, UInt8.toNat_toUInt32, hb0, hb1, hb2, hb3]
  have h24 : (24 : UInt32).toNat % 32 = 24 := rfl
  have h16 : (16 : UInt32).toNat % 32 = 16 := rfl
  have h8 : (8 : UInt32).toNat % 32 = 8 := rfl
  rw [h24, h16, h8]
  simp only [Nat.shiftLeft_eq]
  have m0 : x.toNat % 256 * 2 ^ 24 % 2 ^ 32 = x.toNat % 256 * 2 ^ 24 :=
    Nat.mod_eq_of_lt (by omega)
  have m1 : x.toNat / 256 % 256 * 2 ^ 16 % 2 ^ 32 = x.toNat / 256 % 256 * 2 ^ 16 :=
    Nat.mod_eq_of_lt (by omega)
  have m2 : x.toNat / 65536 % 256 * 2 ^ 8 % 2 ^ 32 = x.toNat / 65536 % 256 * 2 ^ 8 :=
    Nat.mod_eq_of_lt (by omega)
  rw [m0, m1, m2]
  have o1 : x.toNat % 256 * 2 ^ 24 ||| x.toNat / 256 % 256 * 2 ^ 16 =
      x.toNat / 256 % 256 * 2 ^ 16 + 2 ^ 24 * (x.toNat % 256) := by
    rw [Nat.or_comm]
    exact Bytes.or_shift_eq_add _ _ 24 (by omega)
  have o2 : (x.toNat / 256 % 256 * 2 ^ 16 + 2 ^ 24 * (x.toNat % 256)) ||| x.toNat / 65536 % 256 * 2 ^ 8 =
      x.toNat / 65536 % 256 * 2 ^ 8 + 2 ^ 16 * (x.toNat / 256 % 256 + 256 * (x.toNat % 256)) := by
    have hre : x.toNat / 256 % 256 * 2 ^ 16 + 2 ^ 24 * (x.toNat % 256) =
        (x.toNat / 256 % 256 + 256 * (x.toNat % 256)) * 2 ^ 16 := by omega
    rw [hre, Nat.or_comm]
    exact Bytes.or_shift_eq_add _ _ 16 (by omega)
  have o3 : (x.toNat / 65536 % 256 * 2 ^ 8 + 2 ^ 16 * (x.toNat / 256 % 256 + 256 * (x.toNat % 256))) |||
        x.toNat / 16777216 =
      x.toNat / 16777216 + 2 ^ 8 * (x.toNat / 65536 % 256 + 256 * (x.toNat / 256 % 256 + 256 * (x.toNat % 256))) := by
    have hre : x.toNat / 65536 % 256 * 2 ^ 8 + 2 ^ 16 * (x.toNat / 256 % 256 + 256 * (x.toNat % 256)) =
        (x.toNat / 65536 % 256 + 256 * (x.toNat / 256 % 256 + 256 * (x.toNat % 256))) * 2 ^ 8 := by omega
    rw [hre, Nat.or_comm]
    exact Bytes.or_shift_eq_add _ _ 8 (by omega)
  rw [o1, o2, o3]
  omega

private theorem bytes4_swap (b0 b1 b2 b3 : Nat) (_h0 : b0 < 256) (h1 : b1 < 256)
    (h2 : b2 < 256) (h3 : b3 < 256) :
    let y := b0 * 16777216 + b1 * 65536 + b2 * 256 + b3
    y % 256 * 16777216 + y / 256 % 256 * 65536 + y / 65536 % 256 * 256 + y / 16777216 =
      b0 + 256 * b1 + 65536 * b2 + 16777216 * b3 := by
  dsimp only
  omega

theorem bswap32_involutive (x : UInt32) : bswap32 (bswap32 x) = x := by
  apply uint32_eq_of_toNat
  rw [bswap32_toNat, bswap32_toNat]
  have hx : x.toNat < 4294967296 := x.toNat_lt
  have h1 := bytes4_swap (x.toNat % 256) (x.toNat / 256 % 256) (x.toNat / 65536 % 256) (x.toNat / 16777216)
    (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) (by omega)
  dsimp only at h1
  rw [h1]
  have hdiv1 : x.toNat / 256 / 256 = x.toNat / 65536 := Nat.div_div_eq_div_mul _ _ _
  have hdiv2 : x.toNat / 65536 / 256 = x.toNat / 16777216 := Nat.div_div_eq_div_mul _ _ _
  omega

theorem bswap32_inj {a b : UInt32} (h : bswap32 a = bswap32 b) : a = b := by
  have := congrArg bswap32 h
  simpa [bswap32_involutive] using this

theorem bswap32_lt_iff_lexLt_le32bytes (a b : UInt32) :
    (bswap32 a < bswap32 b) ↔ Bytes.lexLt (Bytes.le32bytes a) (Bytes.le32bytes b) = true := by
  rw [UInt32.lt_iff_toNat_lt, bswap32_toNat, bswap32_toNat]
  unfold Bytes.le32bytes
  have ha : a.toNat < 4294967296 := a.toNat_lt
  have hb : b.toNat < 4294967296 := b.toNat_lt
  have ha0 : a.toUInt8.toNat = a.toNat % 256 := by simp [UInt32.toNat_toUInt8]
  have ha1 : (a >>> 8).toUInt8.toNat = (a.toNat / 256) % 256 := by
    simp [UInt32.toNat_toUInt8, UInt32.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
  have ha2 : (a >>> 16).toUInt8.toNat = (a.toNat / 65536) % 256 := by
    simp [UInt32.toNat_toUInt8, UInt32.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
  have ha3 : (a >>> 24).toUInt8.toNat = a.toNat / 16777216 := by
    simp only [UInt32.toNat_toUInt8, UInt32.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
    rw [show (24 : UInt32).toNat % 32 = 24 from rfl, Nat.mod_eq_of_lt (by omega)]
  have hb0 : b.toUInt8.toNat = b.toNat % 256 := by simp [UInt32.toNat_toUInt8]
  have hb1 : (b >>> 8).toUInt8.toNat = (b.toNat / 256) % 256 := by
    simp [UInt32.toNat_toUInt8, UInt32.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
  have hb2 : (b >>> 16).toUInt8.toNat = (b.toNat / 65536) % 256 := by
    simp [UInt32.toNat_toUInt8, UInt32.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
  have hb3 : (b >>> 24).toUInt8.toNat = b.toNat / 16777216 := by
    simp only [UInt32.toNat_toUInt8, UInt32.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
    rw [show (24 : UInt32).toNat % 32 = 24 from rfl, Nat.mod_eq_of_lt (by omega)]
  simp only [Bytes.lexLt, gt_iff_lt, UInt8.lt_iff_toNat_lt, ha0, ha1, ha2, ha3, hb0, hb1, hb2, hb3]
  by_cases c0 : a.toNat % 256 < b.toNat % 256
  · simp only [c0, ↓reduceIte, iff_true]; omega
  · by_cases c0' : b.toNat % 256 < a.toNat % 256
    · simp only [c0, c0', ↓reduceIte, Bool.false_eq_true, iff_false]; omega
    · simp only [c0, c0', ↓reduceIte]
      by_cases c1 : a.toNat / 256 % 256 < b.toNat / 256 % 256
      · simp only [c1, ↓reduceIte, iff_true]; omega
      · by_cases c1' : b.toNat / 256 % 256 < a.toNat / 256 % 256
        · simp only [c1, c1', ↓reduceIte, Bool.false_eq_true, iff_false]; omega
        · simp only [c1, c1', ↓reduceIte]
          by_cases c2 : a.toNat / 65536 % 256 < b.toNat / 65536 % 256
          · simp only [c2, ↓reduceIte, iff_true]; omega
          · by_cases c2' : b.toNat / 65536 % 256 < a.toNat / 65536 % 256
            · simp only [c2, c2', ↓reduceIte, Bool.false_eq_true, iff_false]; omega
            · simp only [c2, c2', ↓reduceIte]
              by_cases c3 : a.toNat / 16777216 < b.toNat / 16777216
              · simp only [c3, ↓reduceIte, iff_true]; omega
              · by_cases c3' : b.toNat / 16777216 < a.toNat / 16777216
                · simp only [c3, c3', ↓reduceIte, Bool.false_eq_true, iff_false]; omega
                · simp only [c3, c3', ↓reduceIte, Bool.false_eq_true, iff_false]; omega

theorem lexLt_irrefl (xs : List UInt8) : Bytes.lexLt xs xs = false := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    simp [Bytes.lexLt, ih]

theorem lexLt_asym {xs ys : List UInt8} (h : Bytes.lexLt xs ys = true) :
    Bytes.lexLt ys xs = false := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => simp [Bytes.lexLt] at h
    | cons _ _ => rfl
  | cons x xs ih =>
    cases ys with
    | nil => simp [Bytes.lexLt] at h
    | cons y ys =>
      simp only [Bytes.lexLt] at h ⊢
      by_cases hlt : x < y
      · have hgt : y > x := hlt
        have hnlt : ¬(y < x) := by
          intro h'; exact Nat.lt_asymm (UInt8.lt_iff_toNat_lt.mp hlt) (UInt8.lt_iff_toNat_lt.mp h')
        simp [hnlt, hgt]
      · by_cases hgt : x > y
        · simp [hlt, hgt] at h
        · simp only [hlt, hgt, ↓reduceIte] at h
          have heq : x = y := uint8_eq_of_toNat (by
            have h1 : ¬(x.toNat < y.toNat) := fun hc => hlt (UInt8.lt_iff_toNat_lt.mpr hc)
            have h2 : ¬(y.toNat < x.toNat) := fun hc => hgt (UInt8.lt_iff_toNat_lt.mpr hc)
            omega)
          subst heq
          simp [ih h]

theorem lexLt_trans {xs ys zs : List UInt8}
    (h1 : Bytes.lexLt xs ys = true) (h2 : Bytes.lexLt ys zs = true) :
    Bytes.lexLt xs zs = true := by
  induction xs generalizing ys zs with
  | nil =>
    cases ys with
    | nil => simp [Bytes.lexLt] at h1
    | cons _ _ =>
      cases zs with
      | nil => simp [Bytes.lexLt] at h2
      | cons _ _ => rfl
  | cons x xs ih =>
    cases ys with
    | nil => simp [Bytes.lexLt] at h1
    | cons y ys =>
      cases zs with
      | nil => simp [Bytes.lexLt] at h2
      | cons z zs =>
        simp only [Bytes.lexLt] at h1 h2 ⊢
        by_cases hxy : x < y
        · by_cases hyz : y < z
          · have hxz : x < z := UInt8.lt_iff_toNat_lt.mpr
              (Nat.lt_trans (UInt8.lt_iff_toNat_lt.mp hxy) (UInt8.lt_iff_toNat_lt.mp hyz))
            simp [hxz]
          · by_cases hyz' : y > z
            · simp [hyz, hyz'] at h2
            · have heq : y = z := uint8_eq_of_toNat (by
                have a1 : ¬(y.toNat < z.toNat) := fun hc => hyz (UInt8.lt_iff_toNat_lt.mpr hc)
                have a2 : ¬(z.toNat < y.toNat) := fun hc => hyz' (UInt8.lt_iff_toNat_lt.mpr hc)
                omega)
              subst heq
              simp [hxy]
        · by_cases hxy' : x > y
          · simp [hxy, hxy'] at h1
          · simp only [hxy, hxy', ↓reduceIte] at h1
            have heq : x = y := uint8_eq_of_toNat (by
              have a1 : ¬(x.toNat < y.toNat) := fun hc => hxy (UInt8.lt_iff_toNat_lt.mpr hc)
              have a2 : ¬(y.toNat < x.toNat) := fun hc => hxy' (UInt8.lt_iff_toNat_lt.mpr hc)
              omega)
            subst heq
            by_cases hxz : x < z
            · simp [hxz]
            · by_cases hxz' : x > z
              · simp [hxz, hxz'] at h2
              · simp only [hxz, hxz', ↓reduceIte] at h2 ⊢
                exact ih h1 h2

theorem lexLt_total (xs ys : List UInt8) :
    Bytes.lexLt xs ys = true ∨ xs = ys ∨ Bytes.lexLt ys xs = true := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => exact Or.inr (Or.inl rfl)
    | cons _ _ => exact Or.inl rfl
  | cons x xs ih =>
    cases ys with
    | nil => exact Or.inr (Or.inr rfl)
    | cons y ys =>
      by_cases hlt : x < y
      · exact Or.inl (by simp [Bytes.lexLt, hlt])
      · by_cases hgt : x > y
        · have hyx : y < x := hgt
          exact Or.inr (Or.inr (by simp [Bytes.lexLt, hyx]))
        · have heq : x = y := uint8_eq_of_toNat (by
            have a1 : ¬(x.toNat < y.toNat) := fun hc => hlt (UInt8.lt_iff_toNat_lt.mpr hc)
            have a2 : ¬(y.toNat < x.toNat) := fun hc => hgt (UInt8.lt_iff_toNat_lt.mpr hc)
            omega)
          subst heq
          rcases ih ys with h1 | rfl | h2
          · exact Or.inl (by simp [Bytes.lexLt, h1])
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr (by simp [Bytes.lexLt, h2]))

theorem lexLt_append_same_len {a1 a2 b1 b2 : List UInt8} (hlen : a1.length = a2.length) :
    Bytes.lexLt (a1 ++ b1) (a2 ++ b2) =
      if a1 != a2 then Bytes.lexLt a1 a2 else Bytes.lexLt b1 b2 := by
  induction a1 generalizing a2 with
  | nil =>
    cases a2 with
    | nil => simp
    | cons _ _ => simp at hlen
  | cons x xs ih =>
    cases a2 with
    | nil => simp at hlen
    | cons y ys =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      simp only [List.cons_append, Bytes.lexLt]
      by_cases hlt : x < y
      · have hne : x ≠ y := by
          intro hc; subst hc; exact Nat.lt_irrefl _ (UInt8.lt_iff_toNat_lt.mp hlt)
        simp [hlt, hne]
      · by_cases hgt : x > y
        · have hne : x ≠ y := by
            intro hc; subst hc; exact Nat.lt_irrefl _ (UInt8.lt_iff_toNat_lt.mp hgt)
          simp [hlt, hgt, hne]
        · have heq : x = y := uint8_eq_of_toNat (by
            have h1 : ¬(x.toNat < y.toNat) := fun hc => hlt (UInt8.lt_iff_toNat_lt.mpr hc)
            have h2 : ¬(y.toNat < x.toNat) := fun hc => hgt (UInt8.lt_iff_toNat_lt.mpr hc)
            omega)
          subst heq
          simp only [hlt, ↓reduceIte]
          have hcons : ((x :: xs) != (x :: ys)) = (xs != ys) := by
            simp [bne]
          rw [hcons]
          exact ih hlen

theorem bip352Comparator_iff_lexLt_serialize (a b : OutPoint) (hlen : a.hash.length = b.hash.length) :
    bip352Comparator a b = Bytes.lexLt a.serialize b.serialize := by
  unfold bip352Comparator OutPoint.serialize
  rw [lexLt_append_same_len hlen]
  by_cases hne : a.hash = b.hash
  · simp only [hne, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    cases h : Bytes.lexLt (Bytes.le32bytes a.n) (Bytes.le32bytes b.n)
    · simp only [decide_eq_false_iff_not]
      intro hlt
      have := (bswap32_lt_iff_lexLt_le32bytes a.n b.n).mp hlt
      rw [h] at this
      cases this
    · simp only [decide_eq_true_eq]
      exact (bswap32_lt_iff_lexLt_le32bytes a.n b.n).mpr h
  · have hb : (a.hash != b.hash) = true := by simp [hne]
    simp [hb]

theorem bip352Comparator_irrefl (a : OutPoint) : bip352Comparator a a = false := by
  unfold bip352Comparator
  simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, decide_eq_false_iff_not, UInt32.lt_iff_toNat_lt]
  exact Nat.lt_irrefl _

theorem bip352Comparator_asym {a b : OutPoint} (h : bip352Comparator a b = true) :
    bip352Comparator b a = false := by
  unfold bip352Comparator at h ⊢
  by_cases heq : a.hash = b.hash
  · simp only [heq, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at h
    simp only [heq, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, decide_eq_false_iff_not]
    intro h2
    exact Nat.lt_asymm (UInt32.lt_iff_toNat_lt.mp h) (UInt32.lt_iff_toNat_lt.mp h2)
  · have h1 : (a.hash != b.hash) = true := by simp [heq]
    have h2 : (b.hash != a.hash) = true := by simp [Ne.symm heq]
    simp only [h1, ↓reduceIte] at h
    simp only [h2, ↓reduceIte]
    exact lexLt_asym h

theorem bip352Comparator_trans {a b c : OutPoint}
    (h1 : bip352Comparator a b = true) (h2 : bip352Comparator b c = true) :
    bip352Comparator a c = true := by
  unfold bip352Comparator at h1 h2 ⊢
  by_cases hab : a.hash = b.hash
  · simp only [hab, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at h1
    by_cases hbc : b.hash = c.hash
    · have hac : a.hash = c.hash := hab.trans hbc
      simp only [hbc, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at h2
      simp only [hac, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq]
      exact UInt32.lt_iff_toNat_lt.mpr (Nat.lt_trans (UInt32.lt_iff_toNat_lt.mp h1) (UInt32.lt_iff_toNat_lt.mp h2))
    · have hac : a.hash ≠ c.hash := by rw [hab]; exact hbc
      have hb1 : (b.hash != c.hash) = true := by simp [hbc]
      simp only [hb1, ↓reduceIte] at h2
      rw [hab]
      simp [hb1, h2]
  · have hb1 : (a.hash != b.hash) = true := by simp [hab]
    simp only [hb1, ↓reduceIte] at h1
    by_cases hbc : b.hash = c.hash
    · rw [← hbc]
      simp [hb1, h1]
    · have hb2 : (b.hash != c.hash) = true := by simp [hbc]
      simp only [hb2, ↓reduceIte] at h2
      have hlt : Bytes.lexLt a.hash c.hash = true := lexLt_trans h1 h2
      have hac : a.hash ≠ c.hash := by
        intro hc; rw [hc, lexLt_irrefl] at hlt; cases hlt
      have hb3 : (a.hash != c.hash) = true := by simp [hac]
      simp [hb3, hlt]

theorem bip352Comparator_total (a b : OutPoint) :
    bip352Comparator a b = true ∨ a = b ∨ bip352Comparator b a = true := by
  unfold bip352Comparator
  rcases lexLt_total a.hash b.hash with h1 | heq | h2
  · have hne : a.hash ≠ b.hash := by intro hc; rw [hc, lexLt_irrefl] at h1; cases h1
    exact Or.inl (by simp [hne, h1])
  · simp only [heq, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq]
    by_cases hlt : bswap32 a.n < bswap32 b.n
    · exact Or.inl hlt
    · by_cases hgt : bswap32 b.n < bswap32 a.n
      · exact Or.inr (Or.inr hgt)
      · have hn : bswap32 a.n = bswap32 b.n := uint32_eq_of_toNat (by
          have a1 : ¬((bswap32 a.n).toNat < (bswap32 b.n).toNat) := fun hc => hlt (UInt32.lt_iff_toNat_lt.mpr hc)
          have a2 : ¬((bswap32 b.n).toNat < (bswap32 a.n).toNat) := fun hc => hgt (UInt32.lt_iff_toNat_lt.mpr hc)
          omega)
        have hn' : a.n = b.n := bswap32_inj hn
        cases a; cases b; simp at heq hn'; subst heq hn'
        exact Or.inr (Or.inl rfl)
  · have hne : b.hash ≠ a.hash := by intro hc; rw [hc, lexLt_irrefl] at h2; cases h2
    exact Or.inr (Or.inr (by simp [hne, h2]))

private def opMin (a b : OutPoint) : OutPoint :=
  if bip352Comparator b a then b else a

private theorem opMin_comm (a b : OutPoint) : opMin a b = opMin b a := by
  unfold opMin
  rcases bip352Comparator_total a b with hab | rfl | hba
  · rw [hab, bip352Comparator_asym hab]; simp
  · simp [bip352Comparator_irrefl]
  · rw [hba, bip352Comparator_asym hba]; simp

private theorem opMin_assoc (a b c : OutPoint) : opMin (opMin a b) c = opMin a (opMin b c) := by
  unfold opMin
  rcases bip352Comparator_total b a with hba | rfl | hab
  · simp only [hba, ↓reduceIte]
    rcases bip352Comparator_total c b with hcb | rfl | hbc
    · have hca := bip352Comparator_trans hcb hba
      simp [hcb, hca]
    · simp [bip352Comparator_irrefl, hba]
    · simp [bip352Comparator_asym hbc, hba]
  · simp only [bip352Comparator_irrefl, Bool.false_eq_true, ↓reduceIte]
    cases hcb : bip352Comparator c b <;> simp [bip352Comparator_irrefl, hcb]
  · simp only [bip352Comparator_asym hab, Bool.false_eq_true, ↓reduceIte]
    rcases bip352Comparator_total c b with hcb | rfl | hbc
    · simp only [hcb, ↓reduceIte]
    · simp [bip352Comparator_irrefl, bip352Comparator_asym hab]
    · have hac := bip352Comparator_trans hab hbc
      simp [bip352Comparator_asym hbc, bip352Comparator_asym hac, bip352Comparator_asym hab]

private theorem foldl_opMin_eq_opMin_foldl (a b : OutPoint) (xs : List OutPoint) :
    xs.foldl opMin (opMin a b) = opMin a (xs.foldl opMin b) := by
  induction xs generalizing a b with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.foldl_cons]
    rw [opMin_assoc, ih]

theorem smallestOutpoint_perm {xs ys : List OutPoint} (h : List.Perm xs ys) :
    smallestOutpoint xs = smallestOutpoint ys := by
  induction h with
  | nil => rfl
  | @cons x l1 l2 hperm ih =>
    cases l1 with
    | nil =>
      cases l2 with
      | nil => rfl
      | cons _ _ => simp [smallestOutpoint] at ih
    | cons a l1' =>
      cases l2 with
      | nil => simp [smallestOutpoint] at ih
      | cons b l2' =>
        simp only [smallestOutpoint, Option.some.injEq] at ih ⊢
        change l1'.foldl opMin a = l2'.foldl opMin b at ih
        change l1'.foldl opMin (opMin x a) = l2'.foldl opMin (opMin x b)
        rw [foldl_opMin_eq_opMin_foldl, foldl_opMin_eq_opMin_foldl, ih]
  | swap x y l =>
    simp only [smallestOutpoint, List.foldl_cons, Option.some.injEq]
    change l.foldl opMin (opMin y x) = l.foldl opMin (opMin x y)
    rw [opMin_comm]
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

private theorem opMin_le_left (a b : OutPoint) : bip352Comparator a (opMin a b) = false := by
  unfold opMin
  cases h : bip352Comparator b a
  · simp [bip352Comparator_irrefl]
  · simp [bip352Comparator_asym h]

private theorem opMin_le_right (a b : OutPoint) : bip352Comparator b (opMin a b) = false := by
  rw [opMin_comm]
  exact opMin_le_left b a

private theorem foldl_opMin_mem (a : OutPoint) (xs : List OutPoint) :
    xs.foldl opMin a ∈ a :: xs := by
  induction xs generalizing a with
  | nil => simp
  | cons x rest ih =>
    simp only [List.foldl_cons]
    have hmem := ih (opMin a x)
    simp only [List.mem_cons] at hmem ⊢
    rcases hmem with heq | hrest
    · rw [heq]
      unfold opMin
      split
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
    · exact Or.inr (Or.inr hrest)

private theorem foldl_opMin_le (a : OutPoint) (xs : List OutPoint) :
    ∀ x ∈ a :: xs, bip352Comparator x (xs.foldl opMin a) = false := by
  induction xs generalizing a with
  | nil =>
    intro x hx
    simp only [List.mem_singleton] at hx
    subst hx
    exact bip352Comparator_irrefl x
  | cons y rest ih =>
    intro x hx
    simp only [List.foldl_cons]
    simp only [List.mem_cons] at hx
    rcases hx with rfl | rfl | hrest
    · have h1 : bip352Comparator (opMin x y) (rest.foldl opMin (opMin x y)) = false :=
        ih (opMin x y) (opMin x y) (by simp)
      cases hlt : bip352Comparator x (rest.foldl opMin (opMin x y))
      · rfl
      · exfalso
        have h2 := opMin_le_left x y
        rcases bip352Comparator_total (opMin x y) x with hlt' | heq | hgt'
        · have := bip352Comparator_trans hlt' hlt
          rw [this] at h1; cases h1
        · rw [heq] at h1 hlt; rw [hlt] at h1; cases h1
        · rw [hgt'] at h2; cases h2
    · have h1 : bip352Comparator (opMin a x) (rest.foldl opMin (opMin a x)) = false :=
        ih (opMin a x) (opMin a x) (by simp)
      cases hlt : bip352Comparator x (rest.foldl opMin (opMin a x))
      · rfl
      · exfalso
        have h2 := opMin_le_right a x
        rcases bip352Comparator_total (opMin a x) x with hlt' | heq | hgt'
        · have := bip352Comparator_trans hlt' hlt
          rw [this] at h1; cases h1
        · rw [heq] at h1 hlt; rw [hlt] at h1; cases h1
        · rw [hgt'] at h2; cases h2
    · exact ih (opMin a y) x (List.mem_cons_of_mem _ hrest)

theorem smallestOutpoint_spec {xs : List OutPoint} {m : OutPoint}
    (h : smallestOutpoint xs = some m) :
    m ∈ xs ∧ ∀ x ∈ xs, bip352Comparator x m = false := by
  cases xs with
  | nil => simp [smallestOutpoint] at h
  | cons a rest =>
    simp only [smallestOutpoint, Option.some.injEq] at h
    subst h
    exact ⟨foldl_opMin_mem a rest, foldl_opMin_le a rest⟩

theorem inputHash_perm_invariant {xs ys : List OutPoint} (hperm : List.Perm xs ys)
    (pubkeySum33 : List UInt8) :
    (smallestOutpoint xs).map (fun op => taggedHashInputs op.serialize pubkeySum33) =
    (smallestOutpoint ys).map (fun op => taggedHashInputs op.serialize pubkeySum33) := by
  rw [smallestOutpoint_perm hperm]

theorem taggedHashInputs_length (op36 pk33 : List UInt8) :
    (taggedHashInputs op36 pk33).length = 32 :=
  Sha256.sha256_length _

theorem taggedHashSharedSecret_length (ss33 : List UInt8) (k : UInt32) :
    (taggedHashSharedSecret ss33 k).length = 32 :=
  Sha256.sha256_length _

theorem taggedHashLabel_length (sk32 : List UInt8) (m : UInt32) :
    (taggedHashLabel sk32 m).length = 32 :=
  Sha256.sha256_length _

theorem tag_strings_distinct :
    Sha256.ascii tagInputs ≠ Sha256.ascii tagSharedSecret ∧
    Sha256.ascii tagInputs ≠ Sha256.ascii tagLabel ∧
    Sha256.ascii tagSharedSecret ≠ Sha256.ascii tagLabel := by
  decide

theorem tag_domain_separation :
    Sha256.sha256 (Sha256.ascii tagInputs) ≠ Sha256.sha256 (Sha256.ascii tagSharedSecret) ∧
    Sha256.sha256 (Sha256.ascii tagInputs) ≠ Sha256.sha256 (Sha256.ascii tagLabel) ∧
    Sha256.sha256 (Sha256.ascii tagSharedSecret) ≠ Sha256.sha256 (Sha256.ascii tagLabel) := by
  decide +kernel

theorem tag_midstates_match_libsecp256k1 :
    (Sha256.HashWriter.tagged tagInputs).st =
      ⟨0xd4143ffc, 0x012ea4b5, 0x36e21c8f, 0xf7ec7b54,
       0x4dd4e2ac, 0x9bcaa0a4, 0xe244899b, 0xcd06903e⟩ ∧
    (Sha256.HashWriter.tagged tagSharedSecret).st =
      ⟨0x88831537, 0x5127079b, 0x69c2137b, 0xab0303e6,
       0x98fa21fa, 0x4a888523, 0xbd99daab, 0xf25e5e0a⟩ ∧
    (Sha256.HashWriter.tagged tagLabel).st =
      ⟨0x26b95d63, 0x8bf1b740, 0x10a5986f, 0x06a387a5,
       0x2d1c1c30, 0xd035951a, 0x2d7f0f96, 0x29e3e0db⟩ := by
  decide +kernel

theorem be32bytes_inj {a b : UInt32} (h : Bytes.be32bytes a = Bytes.be32bytes b) : a = b := by
  simp only [Bytes.be32bytes, List.cons.injEq, and_true] at h
  rcases h with ⟨h0, h1, h2, h3⟩
  apply uint32_eq_of_toNat
  have ha := a.toNat_lt
  have hb := b.toNat_lt
  have e0 := congrArg UInt8.toNat h0
  have e1 := congrArg UInt8.toNat h1
  have e2 := congrArg UInt8.toNat h2
  have e3 := congrArg UInt8.toNat h3
  simp only [UInt32.toNat_toUInt8, UInt32.toNat_shiftRight, Nat.shiftRight_eq_div_pow] at e0 e1 e2 e3
  simp only [show (24 : UInt32).toNat % 32 = 24 from rfl,
    show (16 : UInt32).toNat % 32 = 16 from rfl,
    show (8 : UInt32).toNat % 32 = 8 from rfl, Nat.reducePow] at e0 e1 e2
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at e0
  omega

theorem taggedHashSharedSecret_preimage_inj (ss : List UInt8) {k1 k2 : UInt32} (hne : k1 ≠ k2) :
    ss ++ Bytes.be32bytes k1 ≠ ss ++ Bytes.be32bytes k2 := by
  intro h
  exact hne (be32bytes_inj (List.append_cancel_left h))

theorem taggedHashLabel_preimage_inj (sk : List UInt8) {m1 m2 : UInt32} (hne : m1 ≠ m2) :
    sk ++ Bytes.be32bytes m1 ≠ sk ++ Bytes.be32bytes m2 := by
  intro h
  exact hne (be32bytes_inj (List.append_cancel_left h))

theorem serializeCompressedPoint_length {pt : Secp256k1.Point} {bs : List UInt8}
    (h : serializeCompressedPoint pt = some bs) : bs.length = 33 := by
  cases pt with
  | inf => simp [serializeCompressedPoint] at h
  | affine x y =>
    simp only [serializeCompressedPoint, Option.some.injEq] at h
    subst h
    simp [Secp256k1.natToBe32_length]

theorem serializeXOnlyPoint_length {pt : Secp256k1.Point} {bs : List UInt8}
    (h : serializeXOnlyPoint pt = some bs) : bs.length = 32 := by
  cases pt with
  | inf => simp [serializeXOnlyPoint] at h
  | affine x y =>
    simp only [serializeXOnlyPoint, Option.some.injEq] at h
    subst h
    exact Secp256k1.natToBe32_length _

theorem pointNeg_involutive (pt : Secp256k1.Point)
    (h : match pt with | .inf => True | .affine x y => x < Secp256k1.p ∧ y < Secp256k1.p) :
    pointNeg (pointNeg pt) = pt := by
  cases pt with
  | inf => rfl
  | affine x y =>
    rcases h with ⟨hx, hy⟩
    simp only [pointNeg, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy]
    by_cases hy0 : y = 0
    · subst hy0; simp
    · have h1 : (y == 0) = false := by simp [hy0]
      have h2 : Secp256k1.p - y < Secp256k1.p := by omega
      have h3 : (Secp256k1.p - y == 0) = false := by simp; omega
      simp only [h1, Bool.false_eq_true, ↓reduceIte, Nat.mod_eq_of_lt h2, h3]
      congr 1
      omega

theorem pointNeg_flips_parity (x y : Nat) (hy0 : 0 < y) (hyp : y < Secp256k1.p) :
    match pointNeg (.affine x y) with
    | .inf => False
    | .affine x' y' => x' = x % Secp256k1.p ∧ y' % 2 ≠ y % 2 := by
  simp only [pointNeg, Nat.mod_eq_of_lt hyp]
  have hne : (y == 0) = false := by simp; omega
  simp only [hne, Bool.false_eq_true, ↓reduceIte, true_and]
  have hp_odd : Secp256k1.p % 2 = 1 := by decide
  omega

theorem pointNeg_preserves_curve (x y : Nat) (hy0 : 0 < y) (hyp : y < Secp256k1.p)
    (hon : (y * y) % Secp256k1.p = ((x * x) % Secp256k1.p * x % Secp256k1.p + 7) % Secp256k1.p) :
    match pointNeg (.affine x y) with
    | .inf => False
    | .affine _ y' => (y' * y') % Secp256k1.p = ((x * x) % Secp256k1.p * x % Secp256k1.p + 7) % Secp256k1.p := by
  simp only [pointNeg, Nat.mod_eq_of_lt hyp]
  have hne : (y == 0) = false := by simp; omega
  simp only [hne, Bool.false_eq_true, ↓reduceIte]
  rw [← hon]
  have hsq : (Secp256k1.p - y) * (Secp256k1.p - y) + 2 * y * Secp256k1.p =
      Secp256k1.p * Secp256k1.p + y * y := by
    have hmul : (Secp256k1.p - y) * (Secp256k1.p - y) + y * (Secp256k1.p - y) =
        Secp256k1.p * (Secp256k1.p - y) := by
      rw [← Nat.add_mul, Nat.sub_add_cancel (Nat.le_of_lt hyp)]
    have hmul2 : Secp256k1.p * (Secp256k1.p - y) + Secp256k1.p * y = Secp256k1.p * Secp256k1.p := by
      rw [← Nat.mul_add, Nat.sub_add_cancel (Nat.le_of_lt hyp)]
    have hmul3 : y * (Secp256k1.p - y) + y * y = y * Secp256k1.p := by
      rw [← Nat.mul_add, Nat.sub_add_cancel (Nat.le_of_lt hyp)]
    have hcomm : Secp256k1.p * y = y * Secp256k1.p := Nat.mul_comm _ _
    have h2 : 2 * y * Secp256k1.p = y * Secp256k1.p + y * Secp256k1.p := by
      rw [Nat.two_mul, Nat.add_mul]
    omega
  have hm1 : ((Secp256k1.p - y) * (Secp256k1.p - y) + 2 * y * Secp256k1.p) % Secp256k1.p =
      ((Secp256k1.p - y) * (Secp256k1.p - y)) % Secp256k1.p := by
    rw [Nat.add_mul_mod_self_right]
  have hm2 : (Secp256k1.p * Secp256k1.p + y * y) % Secp256k1.p = (y * y) % Secp256k1.p := by
    rw [Nat.mul_add_mod]
  rw [← hm1, hsq, hm2]

theorem SilentPaymentsDestination.from_rejects_version_ge_31
    (scanPk spendPk : List UInt8) (ver : UInt8) (ext : List UInt8) (hv : ver ≥ 31) :
    SilentPaymentsDestination.from scanPk spendPk ver ext = none := by
  simp [SilentPaymentsDestination.from, hv]

theorem SilentPaymentsDestination.from_rejects_v0_with_ext
    (scanPk spendPk ext : List UInt8) (hext : ext ≠ []) :
    SilentPaymentsDestination.from scanPk spendPk 0 ext = none := by
  unfold SilentPaymentsDestination.from
  have h1 : ¬((0 : UInt8) ≥ 31) := by decide
  have h2 : ext.isEmpty = false := by cases ext with | nil => exact absurd rfl hext | cons _ _ => rfl
  simp [h1, h2]

theorem SilentPaymentsDestination.from_accessors
    (scanPk spendPk ext : List UInt8) (ver : UInt8) (dest : SilentPaymentsDestination)
    (h : SilentPaymentsDestination.from scanPk spendPk ver ext = some dest) :
    dest.getVersion = ver ∧
    dest.getScanPubKey = scanPk ∧
    dest.getSpendPubKey = spendPk ∧
    dest.getExtensionData = ext ∧
    ver < 31 ∧
    (ver = 0 → ext = []) ∧
    isValidCompressedPubKey scanPk = true ∧
    isValidCompressedPubKey spendPk = true := by
  unfold SilentPaymentsDestination.from at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · cases h
        · rename_i hv hext hscan hspend
          cases h
          refine ⟨rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩
          · exact UInt8.lt_iff_toNat_lt.mpr (by
              have : ¬(ver.toNat ≥ (31 : UInt8).toNat) := fun hc => hv (UInt8.le_iff_toNat_le.mpr hc)
              omega)
          · intro hv0
            subst hv0
            cases ext with
            | nil => rfl
            | cons _ _ => simp at hext
          · cases hsc : isValidCompressedPubKey scanPk with
            | true => rfl
            | false => simp [hsc] at hscan
          · cases hsp : isValidCompressedPubKey spendPk with
            | true => rfl
            | false => simp [hsp] at hspend

theorem isValidCompressedPubKey_length {pk : List UInt8} (h : isValidCompressedPubKey pk = true) :
    pk.length = 33 := by
  unfold isValidCompressedPubKey parseCompressedPubKey at h
  by_cases hlen : pk.length = 33
  · exact hlen
  · have hb : (pk.length == COMPRESSED_PUBKEY_SIZE) = false := by
      simp [COMPRESSED_PUBKEY_SIZE, hlen]
    simp [hb] at h

private theorem convertBits_8_5_lt_32 (bs : List UInt8) (ys : List Nat)
    (h : StrEncodings.convertBits 8 5 true (bs.map UInt8.toNat) = some ys) :
    ∀ y ∈ ys, y < 32 := by
  have hinv := StrEncodings.convertBits_range 8 5 true (bs.map UInt8.toNat) ys h
  intro y hy
  have := hinv y hy
  simpa using this

private theorem map_toUInt8_toNat_lt_256 (ns : List Nat) (h : ∀ x ∈ ns, x < 256) :
    (ns.map Nat.toUInt8).map UInt8.toNat = ns := by
  induction ns with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.cons.injEq]
    have hx := h x (by simp)
    refine ⟨?_, ih (fun y hy => h y (by simp [hy]))⟩
    simp [Nat.toUInt8, UInt8.toNat_ofNat', Nat.mod_eq_of_lt hx]

private theorem map_toNat_toUInt8 (bs : List UInt8) :
    (bs.map UInt8.toNat).map Nat.toUInt8 = bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.map_cons, List.cons.injEq]
    exact ⟨UInt8.ofNat_toNat, ih⟩

theorem decodeSilentPaymentsAddress_encode_roundtrip
    (hrp : List UInt8) (dest : SilentPaymentsDestination) (encoded : List UInt8)
    (hhrp_ne : hrp ≠ [])
    (hhrp_valid : ∀ c ∈ hrp, 33 ≤ c ∧ c ≤ 126 ∧ ¬(65 ≤ c ∧ c ≤ 90))
    (henc : encodeSilentPaymentsAddress hrp dest = some encoded) :
    decodeSilentPaymentsAddress encoded hrp = some dest := by
  unfold encodeSilentPaymentsAddress at henc
  split at henc
  · cases henc
  · split at henc
    · cases henc
    · split at henc
      · cases henc
      · split at henc
        · cases henc
        · rename_i hv hext hscan hspend
          dsimp only at henc
          have hrt := StrEncodings.convertBits_8_5_roundtrip (dest.scanPubKey ++ dest.spendPubKey ++ dest.extensionData)
          rcases hrt with ⟨words5, hcb85, hcb58⟩
          rw [hcb85] at henc
          dsimp only at henc
          split at henc
          · cases henc
          · rename_i hlen_ok
            cases henc
            have hwords_lt : ∀ y ∈ words5, y < 32 :=
              convertBits_8_5_lt_32 (dest.scanPubKey ++ dest.spendPubKey ++ dest.extensionData) words5 hcb85
            have hver_lt : dest.version.toNat < 32 := by
              have : ¬(dest.version.toNat ≥ (31 : UInt8).toNat) := fun hc => hv (UInt8.le_iff_toNat_le.mpr hc)
              have : (31 : UInt8).toNat = 31 := rfl
              omega
            have hdata5_lt : ∀ v ∈ dest.version :: words5.map Nat.toUInt8, v.toNat < 32 := by
              intro v hv_mem
              simp only [List.mem_cons, List.mem_map] at hv_mem
              rcases hv_mem with rfl | ⟨w, hw, rfl⟩
              · exact hver_lt
              · have hw32 := hwords_lt w hw
                simp [Nat.toUInt8, UInt8.toNat_ofNat', Nat.mod_eq_of_lt (by omega : w < 256)]
                exact hw32
            have hlen_le : hrp.length + 1 + (dest.version :: words5.map Nat.toUInt8).length + Bech32.checksumSize ≤
                Bech32.CharLimit.silentPayments.toNat := by
              have hel := Bech32.encode_length .bech32m hrp (dest.version :: words5.map Nat.toUInt8)
              have hcs : Bech32.checksumSize = 6 := rfl
              omega
            have hhrp_len : hrp.length ≥ 1 := by
              cases hrp with
              | nil => exact absurd rfl hhrp_ne
              | cons _ _ => simp
            have hbech := Bech32.decode_encode_roundtrip .bech32m (Or.inr rfl) hrp
              (dest.version :: words5.map Nat.toUInt8) .silentPayments hhrp_len hhrp_valid hdata5_lt hlen_le
            unfold decodeSilentPaymentsAddress
            rw [hbech]
            simp only [show (Bech32.Encoding.bech32m != Bech32.Encoding.bech32m) = false from rfl,
              bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
            have hmap5 : (words5.map Nat.toUInt8).map UInt8.toNat = words5 :=
              map_toUInt8_toNat_lt_256 words5 (fun y hy => Nat.lt_trans (hwords_lt y hy) (by decide))
            rw [hmap5, hcb58]
            dsimp only
            rw [map_toNat_toUInt8]
            have hscan_ok : isValidCompressedPubKey dest.scanPubKey = true := by
              cases h : isValidCompressedPubKey dest.scanPubKey <;> simp_all
            have hspend_ok : isValidCompressedPubKey dest.spendPubKey = true := by
              cases h : isValidCompressedPubKey dest.spendPubKey <;> simp_all
            have hscan_len : dest.scanPubKey.length = 33 := isValidCompressedPubKey_length hscan_ok
            have hspend_len : dest.spendPubKey.length = 33 := isValidCompressedPubKey_length hspend_ok
            have hraw_len : (dest.scanPubKey ++ dest.spendPubKey ++ dest.extensionData).length = 66 + dest.extensionData.length := by
              simp [hscan_len, hspend_len]; omega
            have hge66 : ¬((dest.scanPubKey ++ dest.spendPubKey ++ dest.extensionData).length < SILENT_PAYMENTS_V0_DATA_SIZE) := by
              rw [hraw_len]; unfold SILENT_PAYMENTS_V0_DATA_SIZE; omega
            have hv0_ok : (dest.version == 0 && (dest.scanPubKey ++ dest.spendPubKey ++ dest.extensionData).length != SILENT_PAYMENTS_V0_DATA_SIZE) = false := by
              by_cases hv0 : dest.version = 0
              · rw [hv0] at hext ⊢
                cases he : dest.extensionData with
                | nil => simp [SILENT_PAYMENTS_V0_DATA_SIZE, hscan_len, hspend_len]
                | cons _ _ => simp [he] at hext
              · simp [hv0]
            have htake1 : (dest.scanPubKey ++ dest.spendPubKey ++ dest.extensionData).take COMPRESSED_PUBKEY_SIZE = dest.scanPubKey := by
              rw [List.append_assoc, List.take_left' (by simp [COMPRESSED_PUBKEY_SIZE, hscan_len])]
            have htake2 : ((dest.scanPubKey ++ dest.spendPubKey ++ dest.extensionData).drop COMPRESSED_PUBKEY_SIZE).take COMPRESSED_PUBKEY_SIZE = dest.spendPubKey := by
              rw [List.append_assoc, List.drop_left' (by simp [COMPRESSED_PUBKEY_SIZE, hscan_len]),
                List.take_left' (by simp [COMPRESSED_PUBKEY_SIZE, hspend_len])]
            have hdrop66 : (dest.scanPubKey ++ dest.spendPubKey ++ dest.extensionData).drop SILENT_PAYMENTS_V0_DATA_SIZE = dest.extensionData := by
              rw [List.drop_left' (by simp [SILENT_PAYMENTS_V0_DATA_SIZE, hscan_len, hspend_len])]
            simp only [hge66, ↓reduceIte, hv, hv0_ok, Bool.false_eq_true, htake1, htake2, hdrop66]
            unfold SilentPaymentsDestination.from
            simp [hv, hext, hscan_ok, hspend_ok]

theorem encodeSilentPaymentsAddress_injective
    (hrp : List UInt8) (d1 d2 : SilentPaymentsDestination) (s : List UInt8)
    (hhrp_ne : hrp ≠ [])
    (hhrp_valid : ∀ c ∈ hrp, 33 ≤ c ∧ c ≤ 126 ∧ ¬(65 ≤ c ∧ c ≤ 90))
    (h1 : encodeSilentPaymentsAddress hrp d1 = some s)
    (h2 : encodeSilentPaymentsAddress hrp d2 = some s) :
    d1 = d2 := by
  have hd1 := decodeSilentPaymentsAddress_encode_roundtrip hrp d1 s hhrp_ne hhrp_valid h1
  have hd2 := decodeSilentPaymentsAddress_encode_roundtrip hrp d2 s hhrp_ne hhrp_valid h2
  rw [hd1] at hd2
  exact Option.some.inj hd2

theorem decodeSilentPaymentsAddress_rejects_bech32 (str hrp : List UInt8)
    (h : (Bech32.decode str .silentPayments).encoding ≠ .bech32m) :
    decodeSilentPaymentsAddress str hrp = none := by
  unfold decodeSilentPaymentsAddress
  dsimp only
  have hb : ((Bech32.decode str .silentPayments).encoding != .bech32m) = true := by
    cases he : (Bech32.decode str .silentPayments).encoding
    · decide
    · decide
    · exact absurd he h
  simp [hb]

theorem decodeSilentPaymentsAddress_rejects_wrong_hrp (str hrp : List UInt8)
    (h : (Bech32.decode str .silentPayments).hrp ≠ hrp) :
    decodeSilentPaymentsAddress str hrp = none := by
  unfold decodeSilentPaymentsAddress
  dsimp only
  split
  · rfl
  · have hb : ((Bech32.decode str .silentPayments).hrp != hrp) = true := by simp [h]
    simp [hb]

theorem decodeSilentPaymentsAddress_rejects_version_ge_31 (str hrp : List UInt8)
    (ver : UInt8) (rest : List UInt8)
    (hdata : (Bech32.decode str .silentPayments).data = ver :: rest)
    (hv : ver ≥ 31) :
    decodeSilentPaymentsAddress str hrp = none := by
  unfold decodeSilentPaymentsAddress
  dsimp only
  split
  · rfl
  · split
    · rfl
    · rw [hdata]
      dsimp only
      cases hcb : StrEncodings.convertBits 5 8 false (rest.map UInt8.toNat) with
      | none => rfl
      | some dataNats =>
        dsimp only
        split
        · rfl
        · rfl

theorem decodeSilentPaymentsAddress_rejects_short_payload (str hrp : List UInt8)
    (ver : UInt8) (rest : List UInt8) (dataNats : List Nat)
    (hdata : (Bech32.decode str .silentPayments).data = ver :: rest)
    (hcb : StrEncodings.convertBits 5 8 false (rest.map UInt8.toNat) = some dataNats)
    (hshort : dataNats.length < 66) :
    decodeSilentPaymentsAddress str hrp = none := by
  unfold decodeSilentPaymentsAddress
  dsimp only
  split
  · rfl
  · split
    · rfl
    · rw [hdata]
      dsimp only
      rw [hcb]
      dsimp only
      have hl : (dataNats.map Nat.toUInt8).length < SILENT_PAYMENTS_V0_DATA_SIZE := by
        simp [SILENT_PAYMENTS_V0_DATA_SIZE, hshort]
      simp only [hl, ↓reduceIte]

theorem decodeSilentPaymentsAddress_rejects_v0_wrong_len (str hrp : List UInt8)
    (rest : List UInt8) (dataNats : List Nat)
    (hdata : (Bech32.decode str .silentPayments).data = (0 : UInt8) :: rest)
    (hcb : StrEncodings.convertBits 5 8 false (rest.map UInt8.toNat) = some dataNats)
    (hlen : dataNats.length ≠ 66) :
    decodeSilentPaymentsAddress str hrp = none := by
  unfold decodeSilentPaymentsAddress
  dsimp only
  split
  · rfl
  · split
    · rfl
    · rw [hdata]
      dsimp only
      rw [hcb]
      dsimp only
      split
      · rfl
      · split
        · rfl
        · have hb : ((0 : UInt8) == 0 && (dataNats.map Nat.toUInt8).length != SILENT_PAYMENTS_V0_DATA_SIZE) = true := by
            simp [SILENT_PAYMENTS_V0_DATA_SIZE, hlen]
          simp only [hb, ↓reduceIte]

structure SecpGroup (G : Type) where
  add : G → G → G
  zero : G
  neg : G → G
  gen : G
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_left_neg : ∀ a, add (neg a) a = zero
  order_gen : Nat.repeat (fun x => add x gen) Secp256k1.n zero = zero
  order_minimal : ∀ k, 0 < k → k < Secp256k1.n →
    Nat.repeat (fun x => add x gen) k zero ≠ zero

namespace SecpGroup

def smul {G : Type} (grp : SecpGroup G) (k : Nat) (P : G) : G :=
  Nat.repeat (fun x => grp.add x P) k grp.zero

def sub {G : Type} (grp : SecpGroup G) (a b : G) : G :=
  grp.add a (grp.neg b)

theorem add_zero {G : Type} (grp : SecpGroup G) (a : G) : grp.add a grp.zero = a := by
  rw [grp.add_comm, grp.zero_add]

theorem add_right_neg {G : Type} (grp : SecpGroup G) (a : G) : grp.add a (grp.neg a) = grp.zero := by
  rw [grp.add_comm, grp.add_left_neg]

theorem add_left_cancel {G : Type} (grp : SecpGroup G) {a b c : G}
    (h : grp.add a b = grp.add a c) : b = c := by
  have h1 := congrArg (grp.add (grp.neg a)) h
  rw [← grp.add_assoc, ← grp.add_assoc, grp.add_left_neg, grp.zero_add, grp.zero_add] at h1
  exact h1

theorem sub_add_cancel {G : Type} (grp : SecpGroup G) (a b : G) :
    grp.sub (grp.add a b) b = a := by
  unfold sub
  rw [grp.add_assoc, grp.add_right_neg, grp.add_zero]

theorem smul_zero {G : Type} (grp : SecpGroup G) (P : G) : grp.smul 0 P = grp.zero := rfl

theorem smul_succ {G : Type} (grp : SecpGroup G) (k : Nat) (P : G) :
    grp.smul (k + 1) P = grp.add (grp.smul k P) P := rfl

theorem smul_one {G : Type} (grp : SecpGroup G) (P : G) : grp.smul 1 P = P := by
  change grp.add grp.zero P = P
  exact grp.zero_add P

theorem add_smul {G : Type} (grp : SecpGroup G) (a b : Nat) (P : G) :
    grp.smul (a + b) P = grp.add (grp.smul a P) (grp.smul b P) := by
  induction b with
  | zero => simp [smul_zero, grp.add_zero]
  | succ b ih =>
    rw [← Nat.add_assoc, smul_succ, smul_succ, ih, grp.add_assoc]

theorem smul_add {G : Type} (grp : SecpGroup G) (k : Nat) (P Q : G) :
    grp.smul k (grp.add P Q) = grp.add (grp.smul k P) (grp.smul k Q) := by
  induction k with
  | zero => simp [smul_zero, grp.zero_add]
  | succ k ih =>
    rw [smul_succ, smul_succ, smul_succ, ih]
    rw [grp.add_assoc, grp.add_assoc]
    congr 1
    rw [← grp.add_assoc, grp.add_comm (grp.smul k Q) P, grp.add_assoc]

theorem smul_mul {G : Type} (grp : SecpGroup G) (a b : Nat) (P : G) :
    grp.smul (a * b) P = grp.smul a (grp.smul b P) := by
  induction a with
  | zero => simp [smul_zero]
  | succ a ih =>
    rw [Nat.succ_mul, add_smul, smul_succ, ih]

theorem smul_comm {G : Type} (grp : SecpGroup G) (a b : Nat) (P : G) :
    grp.smul a (grp.smul b P) = grp.smul b (grp.smul a P) := by
  rw [← smul_mul, ← smul_mul, Nat.mul_comm]

theorem smul_zero_pt {G : Type} (grp : SecpGroup G) (k : Nat) :
    grp.smul k grp.zero = grp.zero := by
  induction k with
  | zero => rfl
  | succ k ih => rw [smul_succ, ih, grp.zero_add]

theorem smul_gen_mod_n {G : Type} (grp : SecpGroup G) (k : Nat) :
    grp.smul (k % Secp256k1.n) grp.gen = grp.smul k grp.gen := by
  have hdiv : k = Secp256k1.n * (k / Secp256k1.n) + k % Secp256k1.n := (Nat.div_add_mod k Secp256k1.n).symm
  conv => rhs; rw [hdiv]
  rw [add_smul, Nat.mul_comm, smul_mul]
  have hord : grp.smul Secp256k1.n grp.gen = grp.zero := grp.order_gen
  rw [hord, smul_zero_pt, grp.zero_add]

theorem smul_gen_neg {G : Type} (grp : SecpGroup G) (a : Nat) (han : a < Secp256k1.n) :
    grp.smul ((Secp256k1.n - a) % Secp256k1.n) grp.gen = grp.neg (grp.smul a grp.gen) := by
  rw [smul_gen_mod_n]
  apply grp.add_left_cancel (a := grp.smul a grp.gen)
  rw [← add_smul, Nat.add_sub_of_le (Nat.le_of_lt han), grp.add_right_neg]
  exact grp.order_gen

theorem smul_gen_inj_mod_n {G : Type} (grp : SecpGroup G) (a b : Nat)
    (h : grp.smul a grp.gen = grp.smul b grp.gen) :
    a % Secp256k1.n = b % Secp256k1.n := by
  rw [← smul_gen_mod_n grp a, ← smul_gen_mod_n grp b] at h
  have hn_pos : 0 < Secp256k1.n := by decide
  have ha' : a % Secp256k1.n < Secp256k1.n := Nat.mod_lt a hn_pos
  have hb' : b % Secp256k1.n < Secp256k1.n := Nat.mod_lt b hn_pos
  by_cases hlt : a % Secp256k1.n < b % Secp256k1.n
  · exfalso
    have hdiff_pos : 0 < b % Secp256k1.n - a % Secp256k1.n := by omega
    have hdiff_lt : b % Secp256k1.n - a % Secp256k1.n < Secp256k1.n := by omega
    have hzero : grp.smul (b % Secp256k1.n - a % Secp256k1.n) grp.gen = grp.zero := by
      apply grp.add_left_cancel (a := grp.smul (a % Secp256k1.n) grp.gen)
      rw [← add_smul, Nat.add_sub_of_le (Nat.le_of_lt hlt), grp.add_zero]
      exact h.symm
    exact grp.order_minimal (b % Secp256k1.n - a % Secp256k1.n) hdiff_pos hdiff_lt hzero
  · by_cases hgt : b % Secp256k1.n < a % Secp256k1.n
    · exfalso
      have hdiff_pos : 0 < a % Secp256k1.n - b % Secp256k1.n := by omega
      have hdiff_lt : a % Secp256k1.n - b % Secp256k1.n < Secp256k1.n := by omega
      have hzero : grp.smul (a % Secp256k1.n - b % Secp256k1.n) grp.gen = grp.zero := by
        apply grp.add_left_cancel (a := grp.smul (b % Secp256k1.n) grp.gen)
        rw [← add_smul, Nat.add_sub_of_le (Nat.le_of_lt hgt), grp.add_zero]
        exact h
      exact grp.order_minimal (a % Secp256k1.n - b % Secp256k1.n) hdiff_pos hdiff_lt hzero
    · omega

theorem ecdh_shared_secret_symmetry {G : Type} (grp : SecpGroup G)
    (inputHash aSum bScan : Nat) :
    let aSumPub := grp.smul aSum grp.gen
    let bScanPub := grp.smul bScan grp.gen
    grp.smul ((aSum * inputHash) % Secp256k1.n) bScanPub =
    grp.smul ((bScan * inputHash) % Secp256k1.n) aSumPub := by
  dsimp only
  rw [← smul_mul, ← smul_mul]
  rw [← smul_gen_mod_n grp ((aSum * inputHash) % Secp256k1.n * bScan),
    ← smul_gen_mod_n grp ((bScan * inputHash) % Secp256k1.n * aSum)]
  congr 1
  rw [Nat.mod_mul_mod, Nat.mod_mul_mod]
  congr 1
  rw [Nat.mul_assoc, Nat.mul_comm inputHash bScan, ← Nat.mul_assoc,
    Nat.mul_comm aSum bScan, Nat.mul_assoc, Nat.mul_comm aSum inputHash, ← Nat.mul_assoc]

theorem sender_receiver_unlabeled_agreement {G : Type} (grp : SecpGroup G)
    (inputHash aSum bScan bSpend tk : Nat) :
    let aSumPub := grp.smul aSum grp.gen
    let bScanPub := grp.smul bScan grp.gen
    let bSpendPub := grp.smul bSpend grp.gen
    let senderShared := grp.smul ((aSum * inputHash) % Secp256k1.n) bScanPub
    let receiverShared := grp.smul ((bScan * inputHash) % Secp256k1.n) aSumPub
    let outputPub := grp.add bSpendPub (grp.smul tk grp.gen)
    let spendKey := (bSpend + tk) % Secp256k1.n
    senderShared = receiverShared ∧ grp.smul spendKey grp.gen = outputPub := by
  refine ⟨ecdh_shared_secret_symmetry grp inputHash aSum bScan, ?_⟩
  rw [smul_gen_mod_n, add_smul]

theorem sender_receiver_labeled_agreement {G : Type} (grp : SecpGroup G)
    (bSpend tk labelTweak : Nat) :
    let bSpendPub := grp.smul bSpend grp.gen
    let labelPt := grp.smul labelTweak grp.gen
    let labeledSpendPub := grp.add bSpendPub labelPt
    let senderOutput := grp.add labeledSpendPub (grp.smul tk grp.gen)
    let receiverUnlabeled := grp.add bSpendPub (grp.smul tk grp.gen)
    let finalTweak := (tk + labelTweak) % Secp256k1.n
    let spendKey := (bSpend + finalTweak) % Secp256k1.n
    grp.sub senderOutput receiverUnlabeled = labelPt ∧
    grp.smul spendKey grp.gen = senderOutput := by
  dsimp only
  constructor
  · have hrearr : grp.add (grp.add (grp.smul bSpend grp.gen) (grp.smul labelTweak grp.gen)) (grp.smul tk grp.gen) =
        grp.add (grp.smul labelTweak grp.gen) (grp.add (grp.smul bSpend grp.gen) (grp.smul tk grp.gen)) := by
      rw [grp.add_comm (grp.smul bSpend grp.gen) (grp.smul labelTweak grp.gen), grp.add_assoc]
    rw [hrearr, sub_add_cancel]
  · rw [smul_gen_mod_n, add_smul, smul_gen_mod_n, add_smul, grp.add_comm (grp.smul tk grp.gen), ← grp.add_assoc]

theorem distinct_tweak_distinct_output {G : Type} (grp : SecpGroup G)
    (spendPub : G) (t1 t2 : Nat) (hne : t1 % Secp256k1.n ≠ t2 % Secp256k1.n) :
    grp.add spendPub (grp.smul t1 grp.gen) ≠ grp.add spendPub (grp.smul t2 grp.gen) := by
  intro heq
  exact hne (smul_gen_inj_mod_n grp t1 t2 (grp.add_left_cancel heq))

theorem distinct_label_distinct_output {G : Type} (grp : SecpGroup G)
    (spendPub : G) (l1 l2 tk : Nat) (hne : l1 % Secp256k1.n ≠ l2 % Secp256k1.n) :
    grp.add (grp.add spendPub (grp.smul l1 grp.gen)) (grp.smul tk grp.gen) ≠
    grp.add (grp.add spendPub (grp.smul l2 grp.gen)) (grp.smul tk grp.gen) := by
  intro heq
  have h1 : grp.add (grp.smul tk grp.gen) (grp.add spendPub (grp.smul l1 grp.gen)) =
      grp.add (grp.smul tk grp.gen) (grp.add spendPub (grp.smul l2 grp.gen)) := by
    rw [grp.add_comm, heq, grp.add_comm]
  have h2 := grp.add_left_cancel h1
  exact hne (smul_gen_inj_mod_n grp l1 l2 (grp.add_left_cancel h2))

private theorem repeat_fin_add (k : Nat) (x : Fin Secp256k1.n) :
    (Nat.repeat (fun (a : Fin Secp256k1.n) => ⟨(a.val + 1) % Secp256k1.n, Nat.mod_lt _ (by decide)⟩) k x).val =
    (x.val + k) % Secp256k1.n := by
  induction k with
  | zero => simp [Nat.repeat, Nat.mod_eq_of_lt x.isLt]
  | succ k ih =>
    simp only [Nat.repeat, ih]
    rw [Nat.mod_add_mod, Nat.add_assoc]

def zmodNGroup : SecpGroup (Fin Secp256k1.n) where
  add a b := ⟨(a.val + b.val) % Secp256k1.n, Nat.mod_lt _ (by decide)⟩
  zero := ⟨0, by decide⟩
  neg a := ⟨(Secp256k1.n - a.val) % Secp256k1.n, Nat.mod_lt _ (by decide)⟩
  gen := ⟨1, by decide⟩
  add_assoc a b c := by
    apply Fin.ext; dsimp only
    rw [Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]
  add_comm a b := by
    apply Fin.ext; dsimp only
    rw [Nat.add_comm]
  zero_add a := by
    apply Fin.ext; dsimp only
    rw [Nat.zero_add, Nat.mod_eq_of_lt a.isLt]
  add_left_neg a := by
    apply Fin.ext; dsimp only
    rw [Nat.mod_add_mod, Nat.sub_add_cancel (Nat.le_of_lt a.isLt), Nat.mod_self]
  order_gen := by
    apply Fin.ext
    rw [repeat_fin_add]
    simp
  order_minimal k hk0 hkn := by
    intro h
    have hv := congrArg Fin.val h
    rw [repeat_fin_add] at hv
    simp only [Nat.zero_add, Nat.mod_eq_of_lt hkn] at hv
    omega

end SecpGroup

theorem SilentPaymentsLabel.serialize_unserialize_roundtrip
    (vch : List UInt8) (lbl : SilentPaymentsLabel)
    (h : SilentPaymentsLabel.fromBytes vch = some lbl) :
    SilentPaymentsLabel.unserialize lbl.serialize = some lbl := by
  unfold SilentPaymentsLabel.fromBytes at h
  split at h
  · cases h
    simp [SilentPaymentsLabel.unserialize, SilentPaymentsLabel.serialize, SilentPaymentsLabel.fromBytes, *]
  · cases h

theorem getPubKeyFromInput_rejects_empty_taproot_witness
    (op : OutPoint) (scriptSig : List UInt8) (xonly : List UInt8) (hlen : xonly.length = 32) :
    getPubKeyFromInput ⟨op, scriptSig, []⟩ (0x51 :: 0x20 :: xonly) = none := by
  unfold getPubKeyFromInput
  have hlen34 : (0x51 :: 0x20 :: xonly).length = 34 := by simp [hlen]
  have hnotp2sh : Bytes.isPayToScriptHash (0x51 :: 0x20 :: xonly) = false := by
    simp [Bytes.isPayToScriptHash, hlen34]
  have hwp : Bytes.isWitnessProgram (0x51 :: 0x20 :: xonly) = some (1, xonly) := by
    unfold Bytes.isWitnessProgram
    simp [hlen34]
  simp [Solver.solver, hnotp2sh, hwp, hlen]

theorem getPubKeyFromInput_rejects_nums_h_scriptpath
    (op : OutPoint) (scriptSig : List UInt8) (xonly : List UInt8) (hlen : xonly.length = 32)
    (scriptItem : List UInt8) (leafByte : UInt8) (hleaf : leafByte ≠ ANNEX_TAG) :
    let control := leafByte :: NUMS_H
    getPubKeyFromInput ⟨op, scriptSig, [scriptItem, control]⟩ (0x51 :: 0x20 :: xonly) = none := by
  dsimp only
  unfold getPubKeyFromInput
  have hlen34 : (0x51 :: 0x20 :: xonly).length = 34 := by simp [hlen]
  have hnotp2sh : Bytes.isPayToScriptHash (0x51 :: 0x20 :: xonly) = false := by
    simp [Bytes.isPayToScriptHash, hlen34]
  have hwp : Bytes.isWitnessProgram (0x51 :: 0x20 :: xonly) = some (1, xonly) := by
    unfold Bytes.isWitnessProgram
    simp [hlen34]
  have hnums_len : NUMS_H.length = 32 := rfl
  have hctrl_len : (leafByte :: NUMS_H).length = 33 := by simp [hnums_len]
  have hleaf_b : (leafByte == ANNEX_TAG) = false := by simp [hleaf]
  simp [Solver.solver, hnotp2sh, hwp, hlen, hleaf_b,
    TAPROOT_CONTROL_BASE_SIZE, TAPROOT_CONTROL_MAX_SIZE, TAPROOT_CONTROL_NODE_SIZE,
    hctrl_len, List.take_of_length_le (Nat.le_of_eq hnums_len)]

theorem getPubKeyFromInput_p2wpkh_valid
    (op : OutPoint) (scriptSig sig key : List UInt8) (h20 : List UInt8)
    (hh20 : h20.length = 20) (hpk : isValidCompressedPubKey key = true) :
    getPubKeyFromInput ⟨op, scriptSig, [sig, key]⟩ (0x00 :: 0x14 :: h20) = some (.compressed key) := by
  unfold getPubKeyFromInput
  have hlen22 : (0x00 :: 0x14 :: h20).length = 22 := by simp [hh20]
  have hnotp2sh : Bytes.isPayToScriptHash (0x00 :: 0x14 :: h20) = false := by
    simp [Bytes.isPayToScriptHash, hlen22]
  have hwp : Bytes.isWitnessProgram (0x00 :: 0x14 :: h20) = some (0, h20) := by
    unfold Bytes.isWitnessProgram
    simp [hlen22]
  simp [Solver.solver, hnotp2sh, hwp, hh20, hpk]

theorem getPubKeyFromInput_p2pkh_empty_scriptsig
    (op : OutPoint) (wit : List (List UInt8)) (h20 : List UInt8) (hh20 : h20.length = 20) :
    getPubKeyFromInput ⟨op, [], wit⟩ ([0x76, 0xa9, 0x14] ++ h20 ++ [0x88, 0xac]) = none := by
  unfold getPubKeyFromInput
  have hsolver : Solver.solver ([0x76, 0xa9, 0x14] ++ h20 ++ [0x88, 0xac]) = (.pubkeyhash, [h20]) := by
    unfold Solver.solver
    have hnotp2sh : Bytes.isPayToScriptHash ([0x76, 0xa9, 0x14] ++ h20 ++ [0x88, 0xac]) = false := by
      simp [Bytes.isPayToScriptHash, hh20]
    have hnotwp : Bytes.isWitnessProgram ([0x76, 0xa9, 0x14] ++ h20 ++ [0x88, 0xac]) = none := by
      unfold Bytes.isWitnessProgram
      simp [hh20]
    have hnotopret : (([0x76, 0xa9, 0x14] ++ h20 ++ [0x88, 0xac]).length ≥ 1 &&
        ([0x76, 0xa9, 0x14] ++ h20 ++ [0x88, 0xac]).getD 0 0 == 0x6a &&
        Bytes.isPushOnly (([0x76, 0xa9, 0x14] ++ h20 ++ [0x88, 0xac]).drop 1)) = false := by
      simp
    have hnotpk : Solver.matchPayToPubkey ([0x76, 0xa9, 0x14] ++ h20 ++ [0x88, 0xac]) = none := by
      simp [Solver.matchPayToPubkey, hh20]
    have hpkh : Solver.matchPayToPubkeyHash ([0x76, 0xa9, 0x14] ++ h20 ++ [0x88, 0xac]) = some h20 := by
      unfold Solver.matchPayToPubkeyHash
      simp only [List.length_append, List.length_cons, List.length_nil, hh20, List.getD_eq_getElem?_getD,
        List.cons_append, List.nil_append]
      have h23 : (0x76 :: 0xa9 :: 0x14 :: (h20 ++ [0x88, 0xac]))[23]? = some (0x88 : UInt8) := by
        change (h20 ++ [0x88, 0xac])[20]? = some (0x88 : UInt8)
        rw [List.getElem?_append_right (by omega), hh20]; rfl
      have h24 : (0x76 :: 0xa9 :: 0x14 :: (h20 ++ [0x88, 0xac]))[24]? = some (0xac : UInt8) := by
        change (h20 ++ [0x88, 0xac])[21]? = some (0xac : UInt8)
        rw [List.getElem?_append_right (by omega), hh20]; rfl
      have hslice : List.take 20 (List.drop 3 (0x76 :: 0xa9 :: 0x14 :: (h20 ++ [0x88, 0xac]))) = h20 := by
        simp only [List.drop_succ_cons, List.drop_zero]
        exact List.take_left' hh20
      rw [h23, h24, hslice]
      rfl
    rw [hnotp2sh, hnotwp, hnotopret, hnotpk, hpkh]
    rfl
  rw [hsolver]
  simp [scanP2PKHScriptSig]

theorem getSilentPaymentsPrevoutsSummary_empty_vin (coins : List (OutPoint × Coin)) :
    getSilentPaymentsPrevoutsSummary [] coins = .error .notEligible := by
  simp [getSilentPaymentsPrevoutsSummary, collectPrevoutsAux, Bind.bind, Except.bind]

theorem getSilentPaymentsPrevoutsSummary_missing_coin
    (txin : TxIn) (rest : List TxIn) (coins : List (OutPoint × Coin))
    (hmiss : lookupCoin coins txin.prevout = none) :
    getSilentPaymentsPrevoutsSummary (txin :: rest) coins = .error .missingCoin := by
  simp [getSilentPaymentsPrevoutsSummary, collectPrevoutsAux, hmiss, Bind.bind, Except.bind]

theorem getSilentPaymentsPrevoutsSummary_rejects_unknown_witness_version
    (txin : TxIn) (rest : List TxIn) (coins : List (OutPoint × Coin)) (coin : Coin)
    (wv : Nat) (wp : List UInt8)
    (hcoin : lookupCoin coins txin.prevout = some coin)
    (hwp : Bytes.isWitnessProgram coin.scriptPubKey = some (wv, wp))
    (hgt : wv > 1) :
    getSilentPaymentsPrevoutsSummary (txin :: rest) coins = .error .notEligible := by
  simp [getSilentPaymentsPrevoutsSummary, collectPrevoutsAux, hcoin, hwp, hgt, Bind.bind, Except.bind]

theorem createInputPubkeysTweak_empty_none (op : OutPoint) :
    createInputPubkeysTweak [] [] op = none := by
  simp [createInputPubkeysTweak, sumPointsJ, Secp256k1.jToAffine, Secp256k1.jInf, Bind.bind, Option.bind]

theorem createOutputs_empty_recipients_none
    (plainKeys taprootKeys : List (List UInt8)) (op : OutPoint) :
    createOutputs [] plainKeys taprootKeys op = none := by
  simp [createOutputs]

theorem createOutputs_empty_keys_none
    (recipients : List SilentPaymentsDestination) (op : OutPoint) :
    createOutputs recipients [] [] op = none := by
  cases recipients with
  | nil => simp [createOutputs]
  | cons _ _ => simp [createOutputs]

theorem generateSilentPaymentsTaprootDestinations_empty
    (plainKeys taprootKeys : List (List UInt8)) (op : OutPoint) :
    generateSilentPaymentsTaprootDestinations [] plainKeys taprootKeys op = some [] := by
  simp [generateSilentPaymentsTaprootDestinations]

theorem createLabel_invalid_seckey_none (sk : List UInt8) (m : UInt32)
    (h : seckeyToScalar sk = none) :
    createLabel sk m = none := by
  simp [createLabel, h, Bind.bind, Option.bind]

theorem createLabeledSpendPubKey_invalid_none (spendPk : List UInt8) (lbl : SilentPaymentsLabel)
    (h : parseCompressedPubKey spendPk = none) :
    createLabeledSpendPubKey spendPk lbl = none := by
  simp [createLabeledSpendPubKey, h, Bind.bind, Option.bind]

theorem SilentPaymentsReceiver.generateLabeledAddress_rejects_zero (r : SilentPaymentsReceiver) :
    r.generateLabeledAddress 0 = none := by
  simp [SilentPaymentsReceiver.generateLabeledAddress]

theorem SilentPaymentsReceiver.getLabels_eq_field (r : SilentPaymentsReceiver) :
    r.getLabels = r.labels := rfl

private theorem labelMapLookup_insert_mem (m : List (SilentPaymentsLabel × List UInt8))
    (lbl : SilentPaymentsLabel) (tweak : List UInt8) :
    ∃ v, labelMapLookup (labelMapInsert m lbl tweak) lbl.vch = some (lbl, v) := by
  induction m with
  | nil => exact ⟨tweak, by simp [labelMapInsert, labelMapLookup]⟩
  | cons kv rest ih =>
    rcases kv with ⟨k, v⟩
    unfold labelMapInsert
    by_cases heq : lbl = k
    · subst heq
      exact ⟨v, by simp [labelMapLookup]⟩
    · have hbe : (lbl == k) = false := by simp [heq]
      simp only [hbe, Bool.false_eq_true, ↓reduceIte]
      split
      · exact ⟨tweak, by simp [labelMapLookup]⟩
      · rcases ih with ⟨v', hv'⟩
        have hne_vch : k.vch ≠ lbl.vch := by
          intro hc
          cases lbl; cases k; simp at hc; exact heq (congrArg SilentPaymentsLabel.mk hc.symm)
        have hbn : (k.vch == lbl.vch) = false := by simp [hne_vch]
        exact ⟨v', by simp [labelMapLookup, hbn, hv']⟩

private theorem labelMapLookup_insert_fresh (m : List (SilentPaymentsLabel × List UInt8))
    (lbl : SilentPaymentsLabel) (tweak : List UInt8)
    (hf : labelMapLookup m lbl.vch = none) :
    labelMapLookup (labelMapInsert m lbl tweak) lbl.vch = some (lbl, tweak) := by
  induction m with
  | nil => simp [labelMapInsert, labelMapLookup]
  | cons kv rest ih =>
    rcases kv with ⟨k, v⟩
    unfold labelMapLookup at hf
    by_cases hkv : k.vch = lbl.vch
    · simp [hkv] at hf
    · have hbn : (k.vch == lbl.vch) = false := by simp [hkv]
      simp only [hbn, Bool.false_eq_true, ↓reduceIte] at hf
      have hne : lbl ≠ k := by
        intro hc; subst hc; exact hkv rfl
      have hbe : (lbl == k) = false := by simp [hne]
      unfold labelMapInsert
      simp only [hbe, Bool.false_eq_true, ↓reduceIte]
      split
      · simp [labelMapLookup]
      · simp [labelMapLookup, hbn, ih hf]

private theorem labelMapLookup_insert_other (m : List (SilentPaymentsLabel × List UInt8))
    (lbl : SilentPaymentsLabel) (tweak keyBytes : List UInt8)
    (hne : keyBytes ≠ lbl.vch) :
    labelMapLookup (labelMapInsert m lbl tweak) keyBytes = labelMapLookup m keyBytes := by
  induction m with
  | nil =>
    have hb : (lbl.vch == keyBytes) = false := by simp [Ne.symm hne]
    simp [labelMapInsert, labelMapLookup, hb]
  | cons kv rest ih =>
    rcases kv with ⟨k, v⟩
    unfold labelMapInsert
    by_cases heq : lbl = k
    · subst heq
      simp
    · have hbe : (lbl == k) = false := by simp [heq]
      simp only [hbe, Bool.false_eq_true, ↓reduceIte]
      split
      · have hb : (lbl.vch == keyBytes) = false := by simp [Ne.symm hne]
        simp [labelMapLookup, hb]
      · unfold labelMapLookup
        by_cases hkv : k.vch = keyBytes
        · simp [hkv]
        · have hb : (k.vch == keyBytes) = false := by simp [hkv]
          simp [hb, ih]

private theorem hashToValidScalar_some_iff (h : List UInt8) (s : Nat) :
    hashToValidScalar h = some s ↔
    h.length = 32 ∧ s = Secp256k1.beNat h ∧ 0 < s ∧ s < Secp256k1.n := by
  unfold hashToValidScalar
  by_cases hl : h.length = 32
  · simp only [hl, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    by_cases hr : 0 < Secp256k1.beNat h ∧ Secp256k1.beNat h < Secp256k1.n
    · have hrb : (decide (0 < Secp256k1.beNat h) && decide (Secp256k1.beNat h < Secp256k1.n)) = true := by
        simp [hr.1, hr.2]
      simp only [hrb, ↓reduceIte, Option.some.injEq]
      constructor
      · intro heq; subst heq; exact ⟨trivial, rfl, hr.1, hr.2⟩
      · rintro ⟨_, rfl, _, _⟩; rfl
    · have hrb : (decide (0 < Secp256k1.beNat h) && decide (Secp256k1.beNat h < Secp256k1.n)) = false := by
        simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
        by_cases h0 : 0 < Secp256k1.beNat h
        · exact Or.inr (fun hn => hr ⟨h0, hn⟩)
        · exact Or.inl h0
      simp only [hrb, Bool.false_eq_true, ↓reduceIte, reduceCtorEq, false_iff]
      rintro ⟨_, rfl, h0, hn⟩
      exact hr ⟨h0, hn⟩
  · have hlb : (h.length != 32) = true := by simp [hl]
    simp [hlb, hl]

private theorem seckeyToScalar_some_iff (sk : List UInt8) (s : Nat) :
    seckeyToScalar sk = some s ↔
    sk.length = 32 ∧ s = Secp256k1.beNat sk ∧ 0 < s ∧ s < Secp256k1.n := by
  exact hashToValidScalar_some_iff sk s

private theorem createLabel_spec (scanKey32 : List UInt8) (m : UInt32) (lbl : SilentPaymentsLabel)
    (tweakBytes : List UInt8) :
    createLabel scanKey32 m = some (lbl, tweakBytes) ↔
    ∃ skScalar tweakScalar,
      seckeyToScalar scanKey32 = some skScalar ∧
      tweakBytes = taggedHashLabel scanKey32 m ∧
      hashToValidScalar tweakBytes = some tweakScalar ∧
      serializeCompressedPoint (Secp256k1.scalarMul tweakScalar Secp256k1.G) = some lbl.vch := by
  constructor
  · intro h
    unfold createLabel at h
    cases hsk : seckeyToScalar scanKey32 with
    | none => simp [hsk, Bind.bind, Option.bind] at h
    | some skScalar =>
      cases htw : hashToValidScalar (taggedHashLabel scanKey32 m) with
      | none => simp [hsk, htw, Bind.bind, Option.bind] at h
      | some tweakScalar =>
        cases hser : serializeCompressedPoint (Secp256k1.scalarMul tweakScalar Secp256k1.G) with
        | none => simp [hsk, htw, hser, Bind.bind, Option.bind] at h
        | some labelBytes =>
          simp only [hsk, htw, hser, Bind.bind, Option.bind, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨hlbl, htb⟩
          subst hlbl; subst htb
          exact ⟨skScalar, tweakScalar, rfl, rfl, htw, hser⟩
  · rintro ⟨skScalar, tweakScalar, hsk, rfl, htw, hser⟩
    cases lbl with
    | mk vch =>
      dsimp only at hser
      simp [createLabel, hsk, htw, hser, Bind.bind, Option.bind]

theorem createLabel_lengths_and_range (scanKey32 : List UInt8) (m : UInt32)
    (lbl : SilentPaymentsLabel) (tweakBytes : List UInt8)
    (h : createLabel scanKey32 m = some (lbl, tweakBytes)) :
    lbl.vch.length = COMPRESSED_PUBKEY_SIZE ∧
    tweakBytes.length = 32 ∧
    0 < Secp256k1.beNat tweakBytes ∧
    Secp256k1.beNat tweakBytes < Secp256k1.n ∧
    tweakBytes = taggedHashLabel scanKey32 m := by
  rcases (createLabel_spec scanKey32 m lbl tweakBytes).mp h with ⟨_, tweakScalar, _, htb, htw, hser⟩
  rcases (hashToValidScalar_some_iff tweakBytes tweakScalar).mp htw with ⟨htlen, hseq, hpos, hlt⟩
  subst hseq
  exact ⟨serializeCompressedPoint_length hser, htlen, hpos, hlt, htb⟩

private theorem createLabeledSpendPubKey_spec (spendPubKey33 : List UInt8) (lbl : SilentPaymentsLabel)
    (outPk : List UInt8) :
    createLabeledSpendPubKey spendPubKey33 lbl = some outPk ↔
    ∃ spendPt labelPt,
      parseCompressedPubKey spendPubKey33 = some spendPt ∧
      parseCompressedPubKey lbl.vch = some labelPt ∧
      serializeCompressedPoint (Secp256k1.pointAdd spendPt labelPt) = some outPk := by
  constructor
  · intro h
    unfold createLabeledSpendPubKey at h
    cases hsp : parseCompressedPubKey spendPubKey33 with
    | none => simp [hsp, Bind.bind, Option.bind] at h
    | some spendPt =>
      cases hlp : parseCompressedPubKey lbl.vch with
      | none => simp [hsp, hlp, Bind.bind, Option.bind] at h
      | some labelPt =>
        simp only [hsp, hlp, Bind.bind, Option.bind] at h
        exact ⟨spendPt, labelPt, rfl, rfl, h⟩
  · rintro ⟨spendPt, labelPt, hsp, hlp, hser⟩
    simp [createLabeledSpendPubKey, hsp, hlp, hser, Bind.bind, Option.bind]

theorem createLabeledSpendPubKey_length (spendPubKey33 : List UInt8) (lbl : SilentPaymentsLabel)
    (outPk : List UInt8) (h : createLabeledSpendPubKey spendPubKey33 lbl = some outPk) :
    outPk.length = COMPRESSED_PUBKEY_SIZE := by
  rcases (createLabeledSpendPubKey_spec spendPubKey33 lbl outPk).mp h with ⟨_, _, _, _, hser⟩
  exact serializeCompressedPoint_length hser

theorem createLabeledSpendPubKey_invalid_label_none (spendPubKey33 : List UInt8)
    (lbl : SilentPaymentsLabel) (h : parseCompressedPubKey lbl.vch = none) :
    createLabeledSpendPubKey spendPubKey33 lbl = none := by
  unfold createLabeledSpendPubKey
  cases hsp : parseCompressedPubKey spendPubKey33 <;> simp [h, Bind.bind, Option.bind]

theorem SilentPaymentsReceiver.buildLabeledDestination_spec
    (r : SilentPaymentsReceiver) (lbl : SilentPaymentsLabel) (dest : SilentPaymentsDestination)
    (h : r.buildLabeledDestination lbl = some dest) :
    dest.version = 0 ∧
    dest.extensionData = [] ∧
    seckeyToPubKey r.scanKey = some dest.scanPubKey ∧
    createLabeledSpendPubKey r.spendPubKey lbl = some dest.spendPubKey ∧
    isValidCompressedPubKey dest.scanPubKey = true ∧
    isValidCompressedPubKey dest.spendPubKey = true ∧
    SilentPaymentsDestination.from dest.scanPubKey dest.spendPubKey 0 [] = some dest := by
  unfold SilentPaymentsReceiver.buildLabeledDestination at h
  cases hsc : seckeyToPubKey r.scanKey with
  | none => simp [hsc, Bind.bind, Option.bind] at h
  | some scanPk =>
    cases hlsp : createLabeledSpendPubKey r.spendPubKey lbl with
    | none => simp [hsc, hlsp, Bind.bind, Option.bind] at h
    | some labeledSpend =>
      simp only [hsc, hlsp, Bind.bind, Option.bind] at h
      have hfrom := h
      unfold SilentPaymentsDestination.from at h
      split at h
      · cases h
      · split at h
        · cases h
        · split at h
          · cases h
          · split at h
            · cases h
            · rename_i _ _ hvs hvsp
              simp only [Option.some.injEq] at h
              subst h
              exact ⟨rfl, rfl, rfl, rfl, by simpa using hvs, by simpa using hvsp, hfrom⟩

theorem SilentPaymentsReceiver.buildLabeledDestination_preserves_scanPubKey
    (r : SilentPaymentsReceiver) (lbl1 lbl2 : SilentPaymentsLabel)
    (d1 d2 : SilentPaymentsDestination)
    (h1 : r.buildLabeledDestination lbl1 = some d1)
    (h2 : r.buildLabeledDestination lbl2 = some d2) :
    d1.scanPubKey = d2.scanPubKey := by
  have hs1 := (r.buildLabeledDestination_spec lbl1 d1 h1).2.2.1
  have hs2 := (r.buildLabeledDestination_spec lbl2 d2 h2).2.2.1
  rw [hs1] at hs2
  exact Option.some.inj hs2

theorem SilentPaymentsReceiver.generateLabeledAddress_spec
    (r : SilentPaymentsReceiver) (m : UInt32)
    (r' : SilentPaymentsReceiver) (dest : SilentPaymentsDestination)
    (h : r.generateLabeledAddress m = some (r', dest)) :
    m ≠ 0 ∧
    r'.scanKey = r.scanKey ∧
    r'.spendPubKey = r.spendPubKey ∧
    r'.changeLabel = r.changeLabel ∧
    ∃ lbl tweakBytes tweakScalar,
      createLabel r.scanKey m = some (lbl, tweakBytes) ∧
      tweakBytes = taggedHashLabel r.scanKey m ∧
      hashToValidScalar tweakBytes = some tweakScalar ∧
      r'.labels = labelMapInsert r.labels lbl tweakBytes ∧
      (∃ v, labelMapLookup r'.labels lbl.vch = some (lbl, v)) ∧
      dest.version = 0 ∧
      dest.extensionData = [] ∧
      seckeyToPubKey r.scanKey = some dest.scanPubKey ∧
      createLabeledSpendPubKey r.spendPubKey lbl = some dest.spendPubKey := by
  unfold SilentPaymentsReceiver.generateLabeledAddress at h
  by_cases hm0 : m = 0
  · subst hm0; simp at h
  · have hmb : (m == 0) = false := by simp [hm0]
    simp only [hmb, Bool.false_eq_true, ↓reduceIte] at h
    cases hcl : createLabel r.scanKey m with
    | none => simp [hcl, Bind.bind, Option.bind] at h
    | some lt =>
      rcases lt with ⟨lbl, tweakBytes⟩
      simp only [hcl, Bind.bind, Option.bind] at h
      let r1 : SilentPaymentsReceiver := { r with labels := labelMapInsert r.labels lbl tweakBytes }
      cases hbd : r1.buildLabeledDestination lbl with
      | none => simp [r1, hbd] at h
      | some d =>
        simp only [r1, hbd, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨hr', hd⟩
        subst hr'; subst hd
        rcases (createLabel_spec r.scanKey m lbl tweakBytes).mp hcl with ⟨_, tweakScalar, _, htb, htw, _⟩
        have hb := r1.buildLabeledDestination_spec lbl d hbd
        refine ⟨hm0, rfl, rfl, rfl, lbl, tweakBytes, tweakScalar, rfl, htb, htw, rfl,
          labelMapLookup_insert_mem r.labels lbl tweakBytes, hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1⟩

theorem SilentPaymentsReceiver.generateLabeledAddress_preserves_existing_labels
    (r : SilentPaymentsReceiver) (m : UInt32)
    (r' : SilentPaymentsReceiver) (dest : SilentPaymentsDestination)
    (h : r.generateLabeledAddress m = some (r', dest))
    (keyBytes : List UInt8) (entry : SilentPaymentsLabel × List UInt8)
    (hlook : labelMapLookup r.labels keyBytes = some entry) :
    ∃ entry', labelMapLookup r'.labels keyBytes = some entry' := by
  rcases r.generateLabeledAddress_spec m r' dest h with ⟨_, _, _, _, lbl, tweakBytes, _, _, _, _, hr'l, hmem, _, _, _, _⟩
  by_cases heq : keyBytes = lbl.vch
  · subst heq
    rcases hmem with ⟨v, hv⟩
    exact ⟨(lbl, v), hv⟩
  · rw [hr'l, labelMapLookup_insert_other r.labels lbl tweakBytes keyBytes heq]
    exact ⟨entry, hlook⟩

theorem SilentPaymentsReceiver.generateLabeledAddress_address_roundtrip
    (r : SilentPaymentsReceiver) (m : UInt32)
    (r' : SilentPaymentsReceiver) (dest : SilentPaymentsDestination)
    (hrp encoded : List UInt8)
    (hhrp_ne : hrp ≠ [])
    (hhrp_valid : ∀ c ∈ hrp, 33 ≤ c ∧ c ≤ 126 ∧ ¬(65 ≤ c ∧ c ≤ 90))
    (h : r.generateLabeledAddress m = some (r', dest))
    (henc : encodeSilentPaymentsAddress hrp dest = some encoded) :
    decodeSilentPaymentsAddress encoded hrp = some dest ∧
    dest.version = 0 ∧
    dest.scanPubKey.length = COMPRESSED_PUBKEY_SIZE ∧
    dest.spendPubKey.length = COMPRESSED_PUBKEY_SIZE := by
  rcases r.generateLabeledAddress_spec m r' dest h with ⟨_, _, _, _, lbl, _, _, _, _, _, _, _, hver, _, hsc, hlsp⟩
  have hsc_len : dest.scanPubKey.length = COMPRESSED_PUBKEY_SIZE := by
    unfold seckeyToPubKey at hsc
    cases hsk : seckeyToScalar r.scanKey with
    | none => simp [hsk, Bind.bind, Option.bind] at hsc
    | some s =>
      simp only [hsk, Bind.bind, Option.bind] at hsc
      exact serializeCompressedPoint_length hsc
  exact ⟨decodeSilentPaymentsAddress_encode_roundtrip hrp dest encoded hhrp_ne hhrp_valid henc,
    hver, hsc_len, createLabeledSpendPubKey_length r.spendPubKey lbl dest.spendPubKey hlsp⟩

theorem SilentPaymentsReceiver.init_registers_change_label
    (scanKey spendPubKey : List UInt8) (initLabels : List (SilentPaymentsLabel × List UInt8))
    (r : SilentPaymentsReceiver)
    (h : SilentPaymentsReceiver.init scanKey spendPubKey initLabels = some r) :
    ∃ v, labelMapLookup r.getLabels r.changeLabel.vch = some (r.changeLabel, v) := by
  unfold SilentPaymentsReceiver.init at h
  cases hpk : parseCompressedPubKey spendPubKey with
  | none => simp [hpk, Bind.bind, Option.bind] at h
  | some _ =>
    cases hcl : createLabel scanKey 0 with
    | none => simp [hpk, hcl, Bind.bind, Option.bind] at h
    | some cl =>
      rcases cl with ⟨chgLbl, chgTweak⟩
      simp only [hpk, hcl, Bind.bind, Option.bind, Option.some.injEq] at h
      subst h
      exact labelMapLookup_insert_mem _ chgLbl chgTweak

theorem SilentPaymentsReceiver.getChangeDestination_spec
    (scanKey spendPubKey : List UInt8) (initLabels : List (SilentPaymentsLabel × List UInt8))
    (r : SilentPaymentsReceiver) (dest : SilentPaymentsDestination)
    (hinit : SilentPaymentsReceiver.init scanKey spendPubKey initLabels = some r)
    (hchg : r.getChangeDestination = some dest) :
    dest.version = 0 ∧
    dest.extensionData = [] ∧
    seckeyToPubKey scanKey = some dest.scanPubKey ∧
    createLabeledSpendPubKey spendPubKey r.changeLabel = some dest.spendPubKey ∧
    (∃ chgTweak chgScalar,
      createLabel scanKey 0 = some (r.changeLabel, chgTweak) ∧
      chgTweak = taggedHashLabel scanKey 0 ∧
      hashToValidScalar chgTweak = some chgScalar) ∧
    (∃ v, labelMapLookup r.labels r.changeLabel.vch = some (r.changeLabel, v)) := by
  have hreg := SilentPaymentsReceiver.init_registers_change_label scanKey spendPubKey initLabels r hinit
  unfold SilentPaymentsReceiver.init at hinit
  cases hpk : parseCompressedPubKey spendPubKey with
  | none => simp [hpk, Bind.bind, Option.bind] at hinit
  | some _ =>
    cases hcl : createLabel scanKey 0 with
    | none => simp [hpk, hcl, Bind.bind, Option.bind] at hinit
    | some cl =>
      rcases cl with ⟨chgLbl, chgTweak⟩
      simp only [hpk, hcl, Bind.bind, Option.bind, Option.some.injEq] at hinit
      subst hinit
      have hb := SilentPaymentsReceiver.buildLabeledDestination_spec _ chgLbl dest hchg
      rcases (createLabel_spec scanKey 0 chgLbl chgTweak).mp hcl with ⟨_, chgScalar, _, htb, htw, _⟩
      exact ⟨hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1, ⟨chgTweak, chgScalar, rfl, htb, htw⟩, hreg⟩

theorem SilentPaymentsReceiver.getChangeDestination_same_scanPubKey_as_labeled
    (r : SilentPaymentsReceiver) (m : UInt32) (r' : SilentPaymentsReceiver)
    (dChg dLbl : SilentPaymentsDestination)
    (hchg : r.getChangeDestination = some dChg)
    (hlbl : r.generateLabeledAddress m = some (r', dLbl)) :
    dChg.scanPubKey = dLbl.scanPubKey := by
  have hs1 := (r.buildLabeledDestination_spec r.changeLabel dChg hchg).2.2.1
  have hs2 := (r.generateLabeledAddress_spec m r' dLbl hlbl).2.2.2.2
  rcases hs2 with ⟨_, _, _, _, _, _, _, _, _, _, hs2', _⟩
  rw [hs1] at hs2'
  exact Option.some.inj hs2'

theorem SilentPaymentsReceiver.getChangeDestination_address_roundtrip
    (r : SilentPaymentsReceiver) (dest : SilentPaymentsDestination)
    (hrp encoded : List UInt8)
    (hhrp_ne : hrp ≠ [])
    (hhrp_valid : ∀ c ∈ hrp, 33 ≤ c ∧ c ≤ 126 ∧ ¬(65 ≤ c ∧ c ≤ 90))
    (hchg : r.getChangeDestination = some dest)
    (henc : encodeSilentPaymentsAddress hrp dest = some encoded) :
    decodeSilentPaymentsAddress encoded hrp = some dest ∧ dest.version = 0 ∧ dest.extensionData = [] := by
  have hb := r.buildLabeledDestination_spec r.changeLabel dest hchg
  exact ⟨decodeSilentPaymentsAddress_encode_roundtrip hrp dest encoded hhrp_ne hhrp_valid henc, hb.1, hb.2.1⟩

private theorem createInputPubkeysTweak_spec
    (plainPubkeys taprootPubkeys : List (List UInt8)) (smallestOp : OutPoint)
    (summary : PrevoutsSummary) :
    createInputPubkeysTweak plainPubkeys taprootPubkeys smallestOp = some summary ↔
    ∃ plainPts taprootPts x y,
      plainPubkeys.mapM parseCompressedPubKey = some plainPts ∧
      taprootPubkeys.mapM Secp256k1.liftX = some taprootPts ∧
      Secp256k1.jToAffine (sumPointsJ (sumPointsJ Secp256k1.jInf plainPts) taprootPts) = .affine x y ∧
      summary.pubkeySum = .affine x y ∧
      serializeCompressedPoint (.affine x y) = some summary.pubkeySumCompressed ∧
      summary.inputHashBytes = taggedHashInputs smallestOp.serialize summary.pubkeySumCompressed ∧
      hashToValidScalar summary.inputHashBytes = some summary.inputHash := by
  constructor
  · intro h
    unfold createInputPubkeysTweak at h
    cases hp : plainPubkeys.mapM parseCompressedPubKey with
    | none => simp [hp, Bind.bind, Option.bind] at h
    | some plainPts =>
      cases ht : taprootPubkeys.mapM Secp256k1.liftX with
      | none => simp [hp, ht, Bind.bind, Option.bind] at h
      | some taprootPts =>
        simp only [hp, ht, Bind.bind, Option.bind] at h
        cases hj : Secp256k1.jToAffine (sumPointsJ (sumPointsJ Secp256k1.jInf plainPts) taprootPts) with
        | inf => simp [hj] at h
        | affine x y =>
          simp only [hj] at h
          cases hser : serializeCompressedPoint (.affine x y) with
          | none => simp [hser] at h
          | some sum33 =>
            cases hih : hashToValidScalar (taggedHashInputs smallestOp.serialize sum33) with
            | none => simp [hser, hih] at h
            | some ihScalar =>
              simp only [hser, hih, Option.some.injEq] at h
              subst h
              exact ⟨plainPts, taprootPts, x, y, rfl, rfl, hj, rfl, hser, rfl, hih⟩
  · rintro ⟨plainPts, taprootPts, x, y, hp, ht, hj, hps, hser, hihb, hih⟩
    cases summary with
    | mk pSum pComp ih ihBytes =>
      dsimp only at hps hser hihb hih
      subst hps; subst hihb
      simp [createInputPubkeysTweak, hp, ht, hj, hser, hih, Bind.bind, Option.bind]

theorem createInputPubkeysTweak_lengths_and_range
    (plainPubkeys taprootPubkeys : List (List UInt8)) (smallestOp : OutPoint)
    (summary : PrevoutsSummary)
    (h : createInputPubkeysTweak plainPubkeys taprootPubkeys smallestOp = some summary) :
    summary.pubkeySumCompressed.length = COMPRESSED_PUBKEY_SIZE ∧
    summary.inputHashBytes.length = 32 ∧
    0 < summary.inputHash ∧
    summary.inputHash < Secp256k1.n := by
  rcases (createInputPubkeysTweak_spec plainPubkeys taprootPubkeys smallestOp summary).mp h with
    ⟨_, _, _, _, _, _, _, _, hser, _, hih⟩
  rcases (hashToValidScalar_some_iff summary.inputHashBytes summary.inputHash).mp hih with ⟨hlen, _, hpos, hlt⟩
  exact ⟨serializeCompressedPoint_length hser, hlen, hpos, hlt⟩

theorem createInputPubkeysTweak_outpoints_perm
    (plainPubkeys taprootPubkeys : List (List UInt8))
    (ops1 ops2 : List OutPoint) (op1 op2 : OutPoint)
    (hperm : List.Perm ops1 ops2)
    (h1 : smallestOutpoint ops1 = some op1)
    (h2 : smallestOutpoint ops2 = some op2) :
    createInputPubkeysTweak plainPubkeys taprootPubkeys op1 =
    createInputPubkeysTweak plainPubkeys taprootPubkeys op2 := by
  have heq : op1 = op2 := by
    have hp := smallestOutpoint_perm hperm
    rw [h1, h2] at hp
    exact Option.some.inj hp
  rw [heq]

private theorem insertSortedBy_length {α : Type} (lt : α → α → Bool) (x : α) (xs : List α) :
    (insertSortedBy lt x xs).length = xs.length + 1 := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    unfold insertSortedBy
    split
    · rfl
    · simp [ih]

private theorem sortBy_length {α : Type} (lt : α → α → Bool) (xs : List α) :
    (sortBy lt xs).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp [sortBy, insertSortedBy_length, ih]

private theorem insertSortedBy_perm {α : Type} (lt : α → α → Bool) (x : α) (xs : List α) :
    List.Perm (insertSortedBy lt x xs) (x :: xs) := by
  induction xs with
  | nil => exact List.Perm.refl _
  | cons y ys ih =>
    unfold insertSortedBy
    split
    · exact List.Perm.refl _
    · exact (List.Perm.cons y ih).trans (List.Perm.swap x y ys)

private theorem sortBy_perm {α : Type} (lt : α → α → Bool) (xs : List α) :
    List.Perm (sortBy lt xs) xs := by
  induction xs with
  | nil => exact List.Perm.refl _
  | cons x xs ih =>
    exact (insertSortedBy_perm lt x (sortBy lt xs)).trans (List.Perm.cons x ih)

private def scanKeyLe (a b : List UInt8) : Prop :=
  a = b ∨ Bytes.lexLt a b = true

private theorem scanKeyLe_trans {a b c : List UInt8} (h1 : scanKeyLe a b) (h2 : scanKeyLe b c) :
    scanKeyLe a c := by
  rcases h1 with rfl | h1
  · exact h2
  · rcases h2 with rfl | h2
    · exact Or.inr h1
    · exact Or.inr (lexLt_trans h1 h2)

private theorem scanKeyLe_antisymm {a b : List UInt8} (h1 : scanKeyLe a b) (h2 : scanKeyLe b a) :
    a = b := by
  rcases h1 with rfl | h1
  · rfl
  · rcases h2 with rfl | h2
    · rfl
    · rw [lexLt_asym h1] at h2
      cases h2

private theorem recipientCmp_true_scanKeyLe {a b : Nat × SilentPaymentsDestination}
    (h : recipientCmp a b = true) : scanKeyLe a.2.scanPubKey b.2.scanPubKey := by
  unfold recipientCmp at h
  by_cases heq : a.2.scanPubKey = b.2.scanPubKey
  · exact Or.inl heq
  · have hb : (a.2.scanPubKey != b.2.scanPubKey) = true := by simp [heq]
    simp only [hb, ↓reduceIte] at h
    exact Or.inr h

private theorem recipientCmp_false_scanKeyLe {a b : Nat × SilentPaymentsDestination}
    (h : recipientCmp a b = false) : scanKeyLe b.2.scanPubKey a.2.scanPubKey := by
  unfold recipientCmp at h
  by_cases heq : a.2.scanPubKey = b.2.scanPubKey
  · exact Or.inl heq.symm
  · have hb : (a.2.scanPubKey != b.2.scanPubKey) = true := by simp [heq]
    simp only [hb, ↓reduceIte] at h
    rcases lexLt_total a.2.scanPubKey b.2.scanPubKey with h1 | h2 | h3
    · rw [h1] at h; cases h
    · exact absurd h2 heq
    · exact Or.inr h3

private theorem insertSortedBy_recipientCmp_pairwise (x : Nat × SilentPaymentsDestination)
    (xs : List (Nat × SilentPaymentsDestination))
    (hp : xs.Pairwise (fun a b => scanKeyLe a.2.scanPubKey b.2.scanPubKey)) :
    (insertSortedBy recipientCmp x xs).Pairwise (fun a b => scanKeyLe a.2.scanPubKey b.2.scanPubKey) := by
  induction xs with
  | nil => simp [insertSortedBy]
  | cons y ys ih =>
    unfold insertSortedBy
    cases hc : recipientCmp x y
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hyx : scanKeyLe y.2.scanPubKey x.2.scanPubKey := recipientCmp_false_scanKeyLe hc
      rw [List.pairwise_cons] at hp ⊢
      refine ⟨?_, ih hp.2⟩
      intro z hz
      have hmem : z ∈ x :: ys := (insertSortedBy_perm recipientCmp x ys).subset hz
      cases hmem with
      | head => exact hyx
      | tail _ hzy => exact hp.1 z hzy
    · simp only [↓reduceIte]
      have hxy : scanKeyLe x.2.scanPubKey y.2.scanPubKey := recipientCmp_true_scanKeyLe hc
      rw [List.pairwise_cons]
      refine ⟨?_, hp⟩
      intro z hz
      cases hz with
      | head => exact hxy
      | tail _ hzy =>
        rw [List.pairwise_cons] at hp
        exact scanKeyLe_trans hxy (hp.1 z hzy)

private theorem sortBy_recipientCmp_pairwise (xs : List (Nat × SilentPaymentsDestination)) :
    (sortBy recipientCmp xs).Pairwise (fun a b => scanKeyLe a.2.scanPubKey b.2.scanPubKey) := by
  induction xs with
  | nil => simp [sortBy]
  | cons x xs ih =>
    exact insertSortedBy_recipientCmp_pairwise x (sortBy recipientCmp xs) ih

private theorem insertSortedBy_fst_pairwise {α : Type} (x : Nat × α) (xs : List (Nat × α))
    (hp : xs.Pairwise (fun a b => a.1 ≤ b.1)) :
    (insertSortedBy (fun a b => a.1 < b.1) x xs).Pairwise (fun a b => a.1 ≤ b.1) := by
  induction xs with
  | nil => simp [insertSortedBy]
  | cons y ys ih =>
    unfold insertSortedBy
    cases hc : decide (x.1 < y.1)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hle : y.1 ≤ x.1 := by
        simp only [decide_eq_false_iff_not] at hc
        omega
      rw [List.pairwise_cons] at hp ⊢
      refine ⟨?_, ih hp.2⟩
      intro z hz
      have hmem : z ∈ x :: ys := (insertSortedBy_perm (fun a b => a.1 < b.1) x ys).subset hz
      cases hmem with
      | head => exact hle
      | tail _ hzy => exact hp.1 z hzy
    · simp only [↓reduceIte]
      have hle : x.1 ≤ y.1 := by
        simp only [decide_eq_true_eq] at hc
        omega
      rw [List.pairwise_cons]
      refine ⟨?_, hp⟩
      intro z hz
      cases hz with
      | head => exact hle
      | tail _ hzy =>
        rw [List.pairwise_cons] at hp
        exact Nat.le_trans hle (hp.1 z hzy)

private theorem sortBy_fst_pairwise {α : Type} (xs : List (Nat × α)) :
    (sortBy (fun a b => a.1 < b.1) xs).Pairwise (fun a b => a.1 ≤ b.1) := by
  induction xs with
  | nil => simp [sortBy]
  | cons x xs ih =>
    exact insertSortedBy_fst_pairwise x (sortBy (fun a b => a.1 < b.1) xs) ih

private theorem list_eq_of_perm_range_sorted {α : Type} (xs : List (Nat × α))
    (hperm : List.Perm (xs.map Prod.fst) (List.range xs.length))
    (hsort : xs.Pairwise (fun a b => a.1 ≤ b.1)) :
    ∀ (i : Nat) (hi : i < xs.length), xs[i].1 = i := by
  have haux : ∀ (l : List Nat) (a : Nat),
      List.Perm l (List.range' a l.length 1) →
      l.Pairwise (· ≤ ·) →
      l = List.range' a l.length 1 := by
    intro l
    induction l with
    | nil => intro _ _ _; rfl
    | cons x xs ih =>
      intro a hp hs
      have hxmem : x ∈ List.range' a (xs.length + 1) 1 := hp.subset (List.Mem.head _)
      have hamem : a ∈ x :: xs := hp.symm.subset (by simp [List.range'])
      rw [List.mem_range'] at hxmem
      rcases hxmem with ⟨j, _, hx_eq⟩
      have hax : a ≤ x := by omega
      have hxa : x ≤ a := by
        cases hamem with
        | head => exact Nat.le_refl _
        | tail _ hm => exact (List.pairwise_cons.mp hs).1 a hm
      have hxeq : x = a := Nat.le_antisymm hxa hax
      subst hxeq
      have hp' : List.Perm xs (List.range' (x + 1) xs.length 1) := by
        simp only [List.length_cons] at hp
        have hcons : List.range' x (xs.length + 1) 1 = x :: List.range' (x + 1) xs.length 1 := rfl
        rw [hcons] at hp
        exact (List.perm_cons x).mp hp
      have hrec := ih (x + 1) hp' (List.pairwise_cons.mp hs).2
      change x :: xs = x :: List.range' (x + 1) xs.length 1
      exact congrArg (List.cons x) hrec
  have hrange : List.range xs.length = List.range' 0 xs.length 1 := List.range_eq_range'
  have hmap_sort : (xs.map Prod.fst).Pairwise (· ≤ ·) := by
    rw [List.pairwise_map]
    exact hsort
  have hmap_eq : xs.map Prod.fst = List.range' 0 xs.length 1 := by
    have hp' : List.Perm (xs.map Prod.fst) (List.range' 0 (xs.map Prod.fst).length 1) := by
      rw [List.length_map, ← hrange]
      exact hperm
    have h1 := haux (xs.map Prod.fst) 0 hp' hmap_sort
    rw [List.length_map] at h1
    exact h1
  intro i hi
  have hi' : i < (xs.map Prod.fst).length := by rw [List.length_map]; exact hi
  have h1 : (xs.map Prod.fst)[i] = xs[i].1 := List.getElem_map ..
  rw [← h1]
  have h2 : (xs.map Prod.fst)[i]'hi' = (List.range' 0 xs.length 1)[i]'(by simp [hi]) := by
    simp [hmap_eq]
  rw [h2, List.getElem_range']
  omega

private theorem createOutputsLoop_spec
    (combinedScalar : Nat) :
    ∀ (xs : List (Nat × SilentPaymentsDestination))
      (prevScan : Option (List UInt8)) (curShared : List UInt8) (k : Nat)
      (acc res : List (Nat × List UInt8)),
    (∀ ps, prevScan = some ps →
      ∃ scanPt, parseCompressedPubKey ps = some scanPt ∧
        createSharedSecret scanPt combinedScalar = some curShared) →
    (∀ ps, prevScan = some ps → ∀ y ∈ xs, scanKeyLe ps y.2.scanPubKey) →
    xs.Pairwise (fun a b => scanKeyLe a.2.scanPubKey b.2.scanPubKey) →
    createOutputsLoop combinedScalar prevScan curShared k acc xs = some res →
    res.length = acc.length + xs.length ∧
    List.Perm (res.map Prod.fst) (acc.map Prod.fst ++ xs.map Prod.fst) ∧
    (∃ ks : List (Nat × List UInt8 × Nat × List UInt8),
      ks.length = xs.length ∧
      List.Perm res (acc ++ ks.map (fun e => (e.1, e.2.2.2))) ∧
      (∀ e ∈ ks,
        ∃ dest scanPt shared,
          (e.1, dest) ∈ xs ∧
          e.2.1 = dest.scanPubKey ∧
          e.2.2.1 < RECIPIENT_GROUP_LIMIT ∧
          parseCompressedPubKey dest.scanPubKey = some scanPt ∧
          createSharedSecret scanPt combinedScalar = some shared ∧
          createOutputPubKey shared dest.spendPubKey e.2.2.1.toUInt32 = some e.2.2.2) ∧
      (∀ ps, prevScan = some ps → ∀ e ∈ ks, e.2.1 = ps → k ≤ e.2.2.1) ∧
      ks.Pairwise (fun a b => a.2.1 = b.2.1 → a.2.2.1 < b.2.2.1) ∧
      List.Perm (ks.map Prod.fst) (xs.map Prod.fst)) := by
  intro xs
  induction xs with
  | nil =>
    intro prevScan curShared k acc res _ _ _ h
    simp only [createOutputsLoop, Option.some.injEq] at h
    subst h
    refine ⟨by simp, by simp, [], rfl, by simp,
      (fun _ hm => nomatch hm), (fun _ _ _ hm => nomatch hm), List.Pairwise.nil, List.Perm.refl _⟩
  | cons hd rest ih =>
    rcases hd with ⟨idx, dest⟩
    intro prevScan curShared k acc res hprev hle hpw h
    unfold createOutputsLoop at h
    have h0u : (0 : Nat).toUInt32 = 0 := rfl
    have hstep : ∃ shared k',
        (∃ scanPt, parseCompressedPubKey dest.scanPubKey = some scanPt ∧
          createSharedSecret scanPt combinedScalar = some shared) ∧
        (∀ ps, prevScan = some ps → dest.scanPubKey = ps → k ≤ k') ∧
        k' < RECIPIENT_GROUP_LIMIT ∧
        ∃ out32,
          createOutputPubKey shared dest.spendPubKey k'.toUInt32 = some out32 ∧
          createOutputsLoop combinedScalar (some dest.scanPubKey) shared (k' + 1) ((idx, out32) :: acc) rest = some res := by
      cases prevScan with
      | none =>
        cases hpk : parseCompressedPubKey dest.scanPubKey with
        | none => simp [hpk, Bind.bind, Option.bind] at h
        | some scanPt =>
          cases hss : createSharedSecret scanPt combinedScalar with
          | none => simp [hpk, hss, Bind.bind, Option.bind] at h
          | some ss =>
            simp only [hpk, hss, Bind.bind, Option.bind] at h
            by_cases hlim : 0 ≥ RECIPIENT_GROUP_LIMIT
            · simp [hlim] at h
            · simp only [hlim, ↓reduceIte, h0u] at h
              cases hout : createOutputPubKey ss dest.spendPubKey 0 with
              | none => simp [hout] at h
              | some out32 =>
                simp only [hout] at h
                exact ⟨ss, 0, ⟨scanPt, rfl, hss⟩,
                  (fun _ hc => nomatch hc), by omega, out32, by simpa [h0u] using hout, h⟩
      | some ps =>
        by_cases hsame : ps = dest.scanPubKey
        · subst ps
          simp only [beq_self_eq_true, ↓reduceIte, Bind.bind, Option.bind] at h
          by_cases hlim : k ≥ RECIPIENT_GROUP_LIMIT
          · simp [hlim] at h
          · simp only [hlim, ↓reduceIte] at h
            cases hout : createOutputPubKey curShared dest.spendPubKey k.toUInt32 with
            | none => simp [hout] at h
            | some out32 =>
              simp only [hout] at h
              exact ⟨curShared, k, hprev dest.scanPubKey rfl,
                (fun _ heq _ => by cases heq; exact Nat.le_refl k),
                by omega, out32, hout, h⟩
        · have hbf : (ps == dest.scanPubKey) = false := by simp [hsame]
          simp only [hbf, Bool.false_eq_true, ↓reduceIte] at h
          cases hpk : parseCompressedPubKey dest.scanPubKey with
          | none => simp [hpk, Bind.bind, Option.bind] at h
          | some scanPt =>
            cases hss : createSharedSecret scanPt combinedScalar with
            | none => simp [hpk, hss, Bind.bind, Option.bind] at h
            | some ss =>
              simp only [hpk, hss, Bind.bind, Option.bind] at h
              by_cases hlim : 0 ≥ RECIPIENT_GROUP_LIMIT
              · simp [hlim] at h
              · simp only [hlim, ↓reduceIte, h0u] at h
                cases hout : createOutputPubKey ss dest.spendPubKey 0 with
                | none => simp [hout] at h
                | some out32 =>
                  simp only [hout] at h
                  exact ⟨ss, 0, ⟨scanPt, rfl, hss⟩,
                    (fun ps' hps heq => by cases hps; exact absurd heq.symm hsame),
                    by omega, out32, by simpa [h0u] using hout, h⟩
    rcases hstep with ⟨shared, k', ⟨scanPt, hpk, hss⟩, hkge, hlim, out32, hout, hrec⟩
    rw [List.pairwise_cons] at hpw
    have hprev' : ∀ ps, some dest.scanPubKey = some ps →
        ∃ sp, parseCompressedPubKey ps = some sp ∧ createSharedSecret sp combinedScalar = some shared := by
      intro ps heq; cases heq; exact ⟨scanPt, hpk, hss⟩
    have hle' : ∀ ps, some dest.scanPubKey = some ps → ∀ y ∈ rest, scanKeyLe ps y.2.scanPubKey := by
      intro ps heq y hy; cases heq; exact hpw.1 y hy
    obtain ⟨hlen, hperm, ks, hkslen, hresperm, hks_spec, hks_ge, hks_pw, hks_idx⟩ :=
      ih (some dest.scanPubKey) shared (k' + 1) ((idx, out32) :: acc) res hprev' hle' hpw.2 hrec
    refine ⟨by simp [hlen]; omega, ?_, (idx, dest.scanPubKey, k', out32) :: ks, by simp [hkslen], ?_, ?_, ?_, ?_, ?_⟩
    · simp only [List.map_cons, List.cons_append] at hperm ⊢
      exact hperm.trans List.perm_middle.symm
    · simp only [List.map_cons]
      exact hresperm.trans List.perm_middle.symm
    · intro e he
      cases he with
      | head => exact ⟨dest, scanPt, shared, List.Mem.head _, rfl, hlim, hpk, hss, hout⟩
      | tail _ hm =>
        rcases hks_spec e hm with ⟨d, sp, sh, hmem, hsc, hklt, hpk', hss', hout'⟩
        exact ⟨d, sp, sh, List.Mem.tail _ hmem, hsc, hklt, hpk', hss', hout'⟩
    · intro ps hps e he heq
      cases he with
      | head => exact hkge ps hps heq
      | tail _ hm =>
        rcases hks_spec e hm with ⟨d, _, _, hmem, hsc, _, _, _, _⟩
        have h1 : scanKeyLe ps dest.scanPubKey := hle ps hps (idx, dest) (List.Mem.head _)
        have h2 : scanKeyLe dest.scanPubKey ps := by
          have h3 := hpw.1 (e.1, d) hmem
          rw [← hsc, heq] at h3
          exact h3
        have hdeq : dest.scanPubKey = ps := (scanKeyLe_antisymm h1 h2).symm
        have hk1 := hkge ps hps hdeq
        have hk2 := hks_ge dest.scanPubKey rfl e hm (heq.trans hdeq.symm)
        omega
    · rw [List.pairwise_cons]
      refine ⟨?_, hks_pw⟩
      intro e hm heq
      have hge := hks_ge dest.scanPubKey rfl e hm heq.symm
      dsimp only
      omega
    · simp only [List.map_cons]
      exact List.Perm.cons idx hks_idx

private theorem createOutputPubKey_length {ss spend : List UInt8} {k : UInt32} {out32 : List UInt8}
    (h : createOutputPubKey ss spend k = some out32) :
    out32.length = XONLY_PUBKEY_SIZE := by
  unfold createOutputPubKey at h
  cases htk : createOutputTweak ss k with
  | none => simp [htk, Bind.bind, Option.bind] at h
  | some tk =>
    cases hsp : parseCompressedPubKey spend with
    | none => simp [htk, hsp, Bind.bind, Option.bind] at h
    | some spendPt =>
      simp only [htk, hsp, Bind.bind, Option.bind] at h
      exact serializeXOnlyPoint_length h

private theorem zipIdx_map_spec {α : Type} (xs : List α) :
    let indexed := xs.zipIdx.map fun (d, i) => (i, d)
    indexed.length = xs.length ∧
    indexed.map Prod.fst = List.range xs.length ∧
    ∀ p ∈ indexed, ∃ (hi : p.1 < xs.length), p.2 = xs[p.1] := by
  have haux : ∀ (l : List α) (start : Nat),
      let idx := (l.zipIdx start).map fun (d, i) => (i, d)
      idx.length = l.length ∧
      idx.map Prod.fst = List.range' start l.length 1 ∧
      ∀ p ∈ idx, ∃ (k : Nat) (hk : k < l.length), p.1 = start + k ∧ p.2 = l[k] := by
    intro l
    induction l with
    | nil => intro start; simp [List.zipIdx]
    | cons x rest ih =>
      intro start
      rcases ih (start + 1) with ⟨hlen, hmap, hmem⟩
      refine ⟨by simp [List.zipIdx, hlen], by simp [List.zipIdx, List.range', hmap], ?_⟩
      intro p hp
      simp only [List.zipIdx, List.map_cons, List.mem_cons] at hp
      rcases hp with rfl | htail
      · exact ⟨0, Nat.succ_pos _, by omega, rfl⟩
      · rcases hmem p htail with ⟨k, hk, hp1, hp2⟩
        exact ⟨k + 1, Nat.succ_lt_succ hk, by omega, hp2⟩
  rcases haux xs 0 with ⟨hlen, hmap, hmem⟩
  refine ⟨hlen, by rw [hmap, List.range_eq_range'], ?_⟩
  intro p hp
  rcases hmem p hp with ⟨k, hk, hp1, hp2⟩
  have hpk : p.1 = k := by omega
  subst hpk
  exact ⟨hk, hp2⟩

theorem createOutputs_length
    (recipients : List SilentPaymentsDestination)
    (plainKeys taprootKeys : List (List UInt8)) (smallestOp : OutPoint)
    (outs : List (List UInt8))
    (h : createOutputs recipients plainKeys taprootKeys smallestOp = some outs) :
    outs.length = recipients.length := by
  unfold createOutputs at h
  split at h
  · cases h
  · split at h
    · cases h
    · cases hs1 : sumPlainSeckeys 0 plainKeys with
      | none => simp [hs1, Bind.bind, Option.bind] at h
      | some sum1 =>
        cases hs2 : sumTaprootSeckeys sum1 taprootKeys with
        | none => simp [hs1, hs2, Bind.bind, Option.bind] at h
        | some seckeySum =>
          simp only [hs1, hs2, Bind.bind, Option.bind] at h
          split at h
          · cases h
          · cases hser : serializeCompressedPoint (Secp256k1.scalarMul seckeySum Secp256k1.G) with
            | none => simp [hser] at h
            | some pubkeySum33 =>
              cases hih : hashToValidScalar (taggedHashInputs smallestOp.serialize pubkeySum33) with
              | none => simp [hser, hih] at h
              | some ihScalar =>
                simp only [hser, hih] at h
                let combinedScalar := (seckeySum * ihScalar) % Secp256k1.n
                let indexed := recipients.zipIdx.map fun (d, i) => (i, d)
                let sorted := sortBy recipientCmp indexed
                cases hgen : createOutputsLoop combinedScalar none [] 0 [] sorted with
                | none => simp [combinedScalar, indexed, sorted, hgen] at h
                | some generated =>
                  simp only [combinedScalar, indexed, sorted, hgen, Option.some.injEq] at h
                  subst h
                  have hloop := createOutputsLoop_spec combinedScalar sorted none [] 0 [] generated
                    (fun _ hc => nomatch hc) (fun _ hc => nomatch hc) (sortBy_recipientCmp_pairwise indexed) hgen
                  rw [List.length_map, sortBy_length, hloop.1, sortBy_length, (zipIdx_map_spec recipients).1]
                  simp

theorem createOutputs_all_32bytes
    (recipients : List SilentPaymentsDestination)
    (plainKeys taprootKeys : List (List UInt8)) (smallestOp : OutPoint)
    (outs : List (List UInt8))
    (h : createOutputs recipients plainKeys taprootKeys smallestOp = some outs) :
    ∀ o ∈ outs, o.length = XONLY_PUBKEY_SIZE := by
  unfold createOutputs at h
  split at h
  · cases h
  · split at h
    · cases h
    · cases hs1 : sumPlainSeckeys 0 plainKeys with
      | none => simp [hs1, Bind.bind, Option.bind] at h
      | some sum1 =>
        cases hs2 : sumTaprootSeckeys sum1 taprootKeys with
        | none => simp [hs1, hs2, Bind.bind, Option.bind] at h
        | some seckeySum =>
          simp only [hs1, hs2, Bind.bind, Option.bind] at h
          split at h
          · cases h
          · cases hser : serializeCompressedPoint (Secp256k1.scalarMul seckeySum Secp256k1.G) with
            | none => simp [hser] at h
            | some pubkeySum33 =>
              cases hih : hashToValidScalar (taggedHashInputs smallestOp.serialize pubkeySum33) with
              | none => simp [hser, hih] at h
              | some ihScalar =>
                simp only [hser, hih] at h
                let combinedScalar := (seckeySum * ihScalar) % Secp256k1.n
                let indexed := recipients.zipIdx.map fun (d, i) => (i, d)
                let sorted := sortBy recipientCmp indexed
                cases hgen : createOutputsLoop combinedScalar none [] 0 [] sorted with
                | none => simp [combinedScalar, indexed, sorted, hgen] at h
                | some generated =>
                  simp only [combinedScalar, indexed, sorted, hgen, Option.some.injEq] at h
                  subst h
                  obtain ⟨_, _, ks, _, hresperm, hks_spec, _, _, _⟩ :=
                    createOutputsLoop_spec combinedScalar sorted none [] 0 [] generated
                      (fun _ hc => nomatch hc) (fun _ hc => nomatch hc) (sortBy_recipientCmp_pairwise indexed) hgen
                  intro o ho
                  rw [List.mem_map] at ho
                  rcases ho with ⟨p, hp, rfl⟩
                  have hp_gen : p ∈ generated := (sortBy_perm _ generated).subset hp
                  have hp_ks : p ∈ ks.map (fun e => (e.1, e.2.2.2)) := by
                    simpa using hresperm.subset hp_gen
                  rw [List.mem_map] at hp_ks
                  rcases hp_ks with ⟨e, he, hpe⟩
                  rcases hks_spec e he with ⟨_, _, _, _, _, _, _, _, hout⟩
                  rw [← hpe]
                  exact createOutputPubKey_length hout

theorem createOutputs_general_spec
    (recipients : List SilentPaymentsDestination)
    (plainKeys taprootKeys : List (List UInt8)) (smallestOp : OutPoint)
    (outs : List (List UInt8))
    (h : createOutputs recipients plainKeys taprootKeys smallestOp = some outs) :
    outs.length = recipients.length ∧
    ∃ sum1 seckeySum pubkeySum33 ihScalar,
      sumPlainSeckeys 0 plainKeys = some sum1 ∧
      sumTaprootSeckeys sum1 taprootKeys = some seckeySum ∧
      seckeySum ≠ 0 ∧
      serializeCompressedPoint (Secp256k1.scalarMul seckeySum Secp256k1.G) = some pubkeySum33 ∧
      hashToValidScalar (taggedHashInputs smallestOp.serialize pubkeySum33) = some ihScalar ∧
      ∃ kOf : Fin recipients.length → Nat,
        (∀ i : Fin recipients.length,
          ∃ scanPt shared,
            kOf i < RECIPIENT_GROUP_LIMIT ∧
            parseCompressedPubKey recipients[i.val].scanPubKey = some scanPt ∧
            createSharedSecret scanPt ((seckeySum * ihScalar) % Secp256k1.n) = some shared ∧
            createOutputPubKey shared recipients[i.val].spendPubKey (kOf i).toUInt32 =
              some (outs[i.val]'(by rw [createOutputs_length recipients plainKeys taprootKeys smallestOp outs h]; exact i.isLt))) ∧
        (∀ i j : Fin recipients.length,
          i ≠ j → recipients[i.val].scanPubKey = recipients[j.val].scanPubKey → kOf i ≠ kOf j) := by
  have hlen_out := createOutputs_length recipients plainKeys taprootKeys smallestOp outs h
  unfold createOutputs at h
  split at h
  · cases h
  · split at h
    · cases h
    · cases hs1 : sumPlainSeckeys 0 plainKeys with
      | none => simp [hs1, Bind.bind, Option.bind] at h
      | some sum1 =>
        cases hs2 : sumTaprootSeckeys sum1 taprootKeys with
        | none => simp [hs1, hs2, Bind.bind, Option.bind] at h
        | some seckeySum =>
          simp only [hs1, hs2, Bind.bind, Option.bind] at h
          by_cases hsz : seckeySum = 0
          · simp [hsz] at h
          · have hszb : (seckeySum == 0) = false := by simp [hsz]
            simp only [hszb, Bool.false_eq_true, ↓reduceIte] at h
            cases hser : serializeCompressedPoint (Secp256k1.scalarMul seckeySum Secp256k1.G) with
            | none => simp [hser] at h
            | some pubkeySum33 =>
              cases hih : hashToValidScalar (taggedHashInputs smallestOp.serialize pubkeySum33) with
              | none => simp [hser, hih] at h
              | some ihScalar =>
                simp only [hser, hih] at h
                let combinedScalar := (seckeySum * ihScalar) % Secp256k1.n
                let indexed := recipients.zipIdx.map fun (d, i) => (i, d)
                let sorted := sortBy recipientCmp indexed
                cases hgen : createOutputsLoop combinedScalar none [] 0 [] sorted with
                | none => simp [combinedScalar, indexed, sorted, hgen] at h
                | some generated =>
                  simp only [combinedScalar, indexed, sorted, hgen, Option.some.injEq] at h
                  let restored := sortBy (fun a b => a.1 < b.1) generated
                  obtain ⟨hgenlen, hgenperm, ks, hkslen, hresperm, hks_spec, _, hks_pw, hks_idx⟩ :=
                    createOutputsLoop_spec combinedScalar sorted none [] 0 [] generated
                      (fun _ hc => nomatch hc) (fun _ hc => nomatch hc) (sortBy_recipientCmp_pairwise indexed) hgen
                  have hidx_spec := zipIdx_map_spec recipients
                  have hks_idx_range : List.Perm (ks.map Prod.fst) (List.range recipients.length) := by
                    have h1 : List.Perm (sorted.map Prod.fst) (indexed.map Prod.fst) :=
                      (sortBy_perm recipientCmp indexed).map Prod.fst
                    rw [hidx_spec.2.1] at h1
                    exact hks_idx.trans h1
                  have hks_nodup : (ks.map Prod.fst).Nodup :=
                    hks_idx_range.nodup_iff.mpr List.nodup_range
                  have hrest_len : restored.length = recipients.length := by
                    rw [sortBy_length, hgenlen, sortBy_length, hidx_spec.1]; simp
                  have hrest_perm_range : List.Perm (restored.map Prod.fst) (List.range restored.length) := by
                    have h1 : List.Perm (restored.map Prod.fst) (generated.map Prod.fst) :=
                      (sortBy_perm (fun a b => a.1 < b.1) generated).map Prod.fst
                    have h2 : List.Perm (generated.map Prod.fst) (sorted.map Prod.fst) := by
                      simpa using hgenperm
                    have h3 : List.Perm (sorted.map Prod.fst) (indexed.map Prod.fst) :=
                      (sortBy_perm recipientCmp indexed).map Prod.fst
                    rw [hrest_len, ← hidx_spec.2.1]
                    exact h1.trans (h2.trans h3)
                  have hrest_fst : ∀ (i : Nat) (hi : i < restored.length), restored[i].1 = i :=
                    list_eq_of_perm_range_sorted restored hrest_perm_range (sortBy_fst_pairwise generated)
                  have hrest_perm_ks : List.Perm restored (ks.map (fun e => (e.1, e.2.2.2))) := by
                    have h1 := sortBy_perm (fun a b => a.1 < b.1) generated
                    simpa using h1.trans hresperm
                  have hex_ks : ∀ i : Fin recipients.length,
                      ∃ e ∈ ks, e.1 = i.val ∧ e.2.2.2 = outs[i.val]'(by rw [hlen_out]; exact i.isLt) := by
                    intro i
                    have hi_r : i.val < restored.length := by rw [hrest_len]; exact i.isLt
                    have hmem_r : restored[i.val] ∈ restored := List.getElem_mem hi_r
                    have hmem_k : restored[i.val] ∈ ks.map (fun e => (e.1, e.2.2.2)) :=
                      hrest_perm_ks.subset hmem_r
                    rw [List.mem_map] at hmem_k
                    rcases hmem_k with ⟨e, he, heq⟩
                    have hf : e.1 = i.val := by
                      have h1 := congrArg Prod.fst heq
                      dsimp only at h1
                      rw [hrest_fst i.val hi_r] at h1
                      exact h1
                    have hsnd : e.2.2.2 = outs[i.val]'(by rw [hlen_out]; exact i.isLt) := by
                      have h2 := congrArg Prod.snd heq
                      dsimp only at h2
                      have hout_i : outs[i.val]'(by rw [hlen_out]; exact i.isLt) = restored[i.val].2 := by
                        subst h
                        exact List.getElem_map ..
                      rw [hout_i]
                      exact h2
                    exact ⟨e, he, hf, hsnd⟩
                  have he_unique : ∀ {e1 e2}, e1 ∈ ks → e2 ∈ ks → e1.1 = e2.1 → e1 = e2 := by
                    intro e1 e2 hm1 hm2 heq
                    have huniq : ∀ (l : List (Nat × List UInt8 × Nat × List UInt8)),
                        (l.map Prod.fst).Nodup →
                        ∀ {a b}, a ∈ l → b ∈ l → a.1 = b.1 → a = b := by
                      intro l
                      induction l with
                      | nil => intro _ _ _ h1; nomatch h1
                      | cons x xs ih2 =>
                        intro hnd a b ha hb hab
                        rw [List.map_cons, List.nodup_cons] at hnd
                        cases ha with
                        | head =>
                          cases hb with
                          | head => rfl
                          | tail _ hbx =>
                            exfalso
                            apply hnd.1
                            rw [hab]
                            exact List.mem_map_of_mem hbx
                        | tail _ hax =>
                          cases hb with
                          | head =>
                            exfalso
                            apply hnd.1
                            rw [← hab]
                            exact List.mem_map_of_mem hax
                          | tail _ hbx => exact ih2 hnd.2 hax hbx hab
                    exact huniq ks hks_nodup hm1 hm2 heq
                  let eOf (i : Fin recipients.length) : Nat × List UInt8 × Nat × List UInt8 :=
                    match ks.find? (fun e => e.1 == i.val) with
                    | some e => e
                    | none => (0, [], 0, [])
                  have heOf_spec : ∀ i : Fin recipients.length,
                      eOf i ∈ ks ∧ (eOf i).1 = i.val ∧
                      (eOf i).2.2.2 = outs[i.val]'(by rw [hlen_out]; exact i.isLt) := by
                    intro i
                    rcases hex_ks i with ⟨e, he, hf, hsnd⟩
                    have hfind : ∃ e', ks.find? (fun x => x.1 == i.val) = some e' := by
                      cases hfd : ks.find? (fun x => x.1 == i.val) with
                      | some e' => exact ⟨e', rfl⟩
                      | none =>
                        exfalso
                        have hnone := List.find?_eq_none.mp hfd e he
                        simp [hf] at hnone
                    rcases hfind with ⟨e', hfd⟩
                    have hm' := List.mem_of_find?_eq_some hfd
                    have hf' : e'.1 = i.val := by
                      have hp := List.find?_some hfd
                      simpa using hp
                    have heq : e' = e := he_unique hm' he (hf'.trans hf.symm)
                    have heOf_eq : eOf i = e := by simp [eOf, hfd, heq]
                    rw [heOf_eq]
                    exact ⟨he, hf, hsnd⟩
                  refine ⟨hlen_out, sum1, seckeySum, pubkeySum33, ihScalar, rfl, hs2, hsz, hser, hih,
                    fun i => (eOf i).2.2.1, ?_, ?_⟩
                  · intro i
                    rcases heOf_spec i with ⟨hm, hf, hsnd⟩
                    rcases hks_spec (eOf i) hm with ⟨dest, scanPt, shared, hmem_s, _, hklt, hpk, hss, hout⟩
                    have hmem_idx : ((eOf i).1, dest) ∈ indexed := (sortBy_perm recipientCmp indexed).subset hmem_s
                    rcases hidx_spec.2.2 ((eOf i).1, dest) hmem_idx with ⟨hi', hdest⟩
                    dsimp only at hi' hdest
                    have hdest_i : dest = recipients[i.val] := by
                      rw [hdest]
                      congr 1
                    rw [← hdest_i]
                    exact ⟨scanPt, shared, hklt, hpk, hss, by rw [← hsnd]; exact hout⟩
                  · intro i j hne hsc_eq
                    rcases heOf_spec i with ⟨hmi, hfi, _⟩
                    rcases heOf_spec j with ⟨hmj, hfj, _⟩
                    have he_ne : eOf i ≠ eOf j := by
                      intro hc
                      have h1 := congrArg Prod.fst hc
                      rw [hfi, hfj] at h1
                      exact hne (Fin.ext h1)
                    rcases hks_spec (eOf i) hmi with ⟨di, _, _, hmem_i, hsci, _, _, _, _⟩
                    rcases hks_spec (eOf j) hmj with ⟨dj, _, _, hmem_j, hscj, _, _, _, _⟩
                    have hdi : di = recipients[i.val] := by
                      rcases hidx_spec.2.2 ((eOf i).1, di) ((sortBy_perm recipientCmp indexed).subset hmem_i) with ⟨_, hd⟩
                      dsimp only at hd; rw [hd]; congr 1
                    have hdj : dj = recipients[j.val] := by
                      rcases hidx_spec.2.2 ((eOf j).1, dj) ((sortBy_perm recipientCmp indexed).subset hmem_j) with ⟨_, hd⟩
                      dsimp only at hd; rw [hd]; congr 1
                    have hsc_e : (eOf i).2.1 = (eOf j).2.1 := by
                      rw [hsci, hscj, hdi, hdj, hsc_eq]
                    have hpw_pair : ∀ (l : List (Nat × List UInt8 × Nat × List UInt8)),
                        l.Pairwise (fun a b => a.2.1 = b.2.1 → a.2.2.1 < b.2.2.1) →
                        ∀ {a b}, a ∈ l → b ∈ l → a ≠ b → a.2.1 = b.2.1 → a.2.2.1 ≠ b.2.2.1 := by
                      intro l
                      induction l with
                      | nil => intro _ _ _ ha; nomatch ha
                      | cons x xs ih2 =>
                        intro hp a b ha hb hab hsc
                        rw [List.pairwise_cons] at hp
                        cases ha with
                        | head =>
                          cases hb with
                          | head => exact absurd rfl hab
                          | tail _ hbx => exact Nat.ne_of_lt (hp.1 b hbx hsc)
                        | tail _ hax =>
                          cases hb with
                          | head => exact Nat.ne_of_gt (hp.1 a hax hsc.symm)
                          | tail _ hbx => exact ih2 hp.2 hax hbx hab hsc
                    exact hpw_pair ks hks_pw hmi hmj he_ne hsc_e

private theorem createOutputs_single_spec
    (dest : SilentPaymentsDestination)
    (plainKeys taprootKeys : List (List UInt8)) (smallestOp : OutPoint)
    (outs : List (List UInt8)) :
    createOutputs [dest] plainKeys taprootKeys smallestOp = some outs ↔
    ∃ sum1 seckeySum pubkeySum33 ihScalar scanPt shared out32,
      (plainKeys ≠ [] ∨ taprootKeys ≠ []) ∧
      sumPlainSeckeys 0 plainKeys = some sum1 ∧
      sumTaprootSeckeys sum1 taprootKeys = some seckeySum ∧
      seckeySum ≠ 0 ∧
      serializeCompressedPoint (Secp256k1.scalarMul seckeySum Secp256k1.G) = some pubkeySum33 ∧
      hashToValidScalar (taggedHashInputs smallestOp.serialize pubkeySum33) = some ihScalar ∧
      parseCompressedPubKey dest.scanPubKey = some scanPt ∧
      createSharedSecret scanPt ((seckeySum * ihScalar) % Secp256k1.n) = some shared ∧
      createOutputPubKey shared dest.spendPubKey 0 = some out32 ∧
      outs = [out32] := by
  constructor
  · intro h
    unfold createOutputs at h
    have hne_keys : plainKeys ≠ [] ∨ taprootKeys ≠ [] := by
      cases plainKeys with
      | nil =>
        cases taprootKeys with
        | nil => simp at h
        | cons _ _ => exact Or.inr (by simp)
      | cons _ _ => exact Or.inl (by simp)
    have hnotempty : (plainKeys.isEmpty && taprootKeys.isEmpty) = false := by
      rcases hne_keys with hp | ht
      · cases plainKeys with | nil => exact absurd rfl hp | cons _ _ => rfl
      · cases taprootKeys with | nil => exact absurd rfl ht | cons _ _ => simp
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, hnotempty] at h
    cases hs1 : sumPlainSeckeys 0 plainKeys with
    | none => simp [hs1, Bind.bind, Option.bind] at h
    | some sum1 =>
      cases hs2 : sumTaprootSeckeys sum1 taprootKeys with
      | none => simp [hs1, hs2, Bind.bind, Option.bind] at h
      | some seckeySum =>
        simp only [hs1, hs2, Bind.bind, Option.bind] at h
        by_cases hsz : seckeySum = 0
        · simp [hsz] at h
        · have hszb : (seckeySum == 0) = false := by simp [hsz]
          simp only [hszb, Bool.false_eq_true, ↓reduceIte] at h
          cases hser : serializeCompressedPoint (Secp256k1.scalarMul seckeySum Secp256k1.G) with
          | none => simp [hser] at h
          | some pubkeySum33 =>
            cases hih : hashToValidScalar (taggedHashInputs smallestOp.serialize pubkeySum33) with
            | none => simp [hser, hih] at h
            | some ihScalar =>
              simp only [hser, hih] at h
              change (do
                let generated ← createOutputsLoop ((seckeySum * ihScalar) % Secp256k1.n) none [] 0 [] [(0, dest)]
                let restored := sortBy (fun a b => a.1 < b.1) generated
                some (restored.map Prod.snd)) = some outs at h
              unfold createOutputsLoop at h
              cases hpk : parseCompressedPubKey dest.scanPubKey with
              | none => simp [hpk, Bind.bind, Option.bind] at h
              | some scanPt =>
                cases hss : createSharedSecret scanPt ((seckeySum * ihScalar) % Secp256k1.n) with
                | none => simp [hpk, hss, Bind.bind, Option.bind] at h
                | some shared =>
                  have h0u : (0 : Nat).toUInt32 = 0 := rfl
                  simp only [hpk, hss, Bind.bind, Option.bind, RECIPIENT_GROUP_LIMIT,
                    show ¬(0 ≥ 2323) by decide, ↓reduceIte, h0u] at h
                  cases hout : createOutputPubKey shared dest.spendPubKey 0 with
                  | none => simp [hout] at h
                  | some out32 =>
                    simp only [hout, createOutputsLoop, sortBy, insertSortedBy, List.map_cons,
                      List.map_nil, Option.some.injEq] at h
                    exact ⟨sum1, seckeySum, pubkeySum33, ihScalar, scanPt, shared, out32,
                      hne_keys, rfl, hs2, hsz, hser, hih, rfl, hss, hout, h.symm⟩
  · rintro ⟨sum1, seckeySum, pubkeySum33, ihScalar, scanPt, shared, out32,
      hne_keys, hs1, hs2, hsz, hser, hih, hpk, hss, hout, rfl⟩
    unfold createOutputs
    have hnotempty : (plainKeys.isEmpty && taprootKeys.isEmpty) = false := by
      rcases hne_keys with hp | ht
      · cases plainKeys with | nil => exact absurd rfl hp | cons _ _ => rfl
      · cases taprootKeys with | nil => exact absurd rfl ht | cons _ _ => simp
    have hszb : (seckeySum == 0) = false := by simp [hsz]
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, hnotempty,
      hs1, hs2, hszb, hser, hih, Bind.bind, Option.bind]
    change (do
      let generated ← createOutputsLoop ((seckeySum * ihScalar) % Secp256k1.n) none [] 0 [] [(0, dest)]
      let restored := sortBy (fun a b => a.1 < b.1) generated
      some (restored.map Prod.snd)) = some [out32]
    unfold createOutputsLoop
    simp [hpk, hss, hout, RECIPIENT_GROUP_LIMIT, createOutputsLoop, sortBy, insertSortedBy, Bind.bind, Option.bind]

private theorem sortBy_same_scan_group_id (scanPk : List UInt8) :
    ∀ (xs : List (Nat × SilentPaymentsDestination)),
    (∀ p ∈ xs, p.2.scanPubKey = scanPk) →
    xs.Pairwise (fun a b => a.1 < b.1) →
    sortBy recipientCmp xs = xs := by
  intro xs
  induction xs with
  | nil => intro _ _; rfl
  | cons x rest ih =>
    intro hsc hpw
    rw [List.pairwise_cons] at hpw
    have hrec := ih (fun p hp => hsc p (List.Mem.tail _ hp)) hpw.2
    unfold sortBy
    rw [hrec]
    cases rest with
    | nil => rfl
    | cons y ys =>
      unfold insertSortedBy recipientCmp
      have hx : x.2.scanPubKey = scanPk := hsc x (List.Mem.head _)
      have hy : y.2.scanPubKey = scanPk := hsc y (List.Mem.tail _ (List.Mem.head _))
      have hlt : x.1 < y.1 := hpw.1 y (List.Mem.head _)
      simp [hx, hy, hlt]

private theorem createOutputsLoop_same_scan_group
    (combinedScalar : Nat) (scanPk shared : List UInt8) (scanPt : Secp256k1.Point)
    (hpk : parseCompressedPubKey scanPk = some scanPt)
    (hss : createSharedSecret scanPt combinedScalar = some shared) :
    ∀ (xs : List (Nat × SilentPaymentsDestination)) (k : Nat) (acc : List (Nat × List UInt8))
      (res : List (Nat × List UInt8)),
    k ≤ RECIPIENT_GROUP_LIMIT →
    (∀ p ∈ xs, p.2.scanPubKey = scanPk) →
    createOutputsLoop combinedScalar (if k == 0 then none else some scanPk)
      (if k == 0 then [] else shared) k acc xs = some res →
    k + xs.length ≤ RECIPIENT_GROUP_LIMIT ∧
    ∃ (gen : List (Nat × List UInt8)) (hgl : gen.length = xs.length),
      res = gen.reverse ++ acc ∧
      ∀ (i : Nat) (hi : i < xs.length),
        (gen[i]'(hgl.symm ▸ hi)).1 = xs[i].1 ∧
        createOutputPubKey shared xs[i].2.spendPubKey (k + i).toUInt32 =
          some (gen[i]'(hgl.symm ▸ hi)).2 := by
  intro xs
  induction xs with
  | nil =>
    intro k acc res hk _ h
    simp only [createOutputsLoop, Option.some.injEq] at h
    subst h
    exact ⟨by simpa using hk, [], rfl, rfl, fun _ hi => absurd hi (Nat.not_lt_zero _)⟩
  | cons hd rest ih =>
    rcases hd with ⟨idx, dest⟩
    intro k acc res hk hsc h
    have hdest_sc : dest.scanPubKey = scanPk := hsc (idx, dest) (List.Mem.head _)
    unfold createOutputsLoop at h
    have h0u : (0 : Nat).toUInt32 = 0 := rfl
    have hstep : k < RECIPIENT_GROUP_LIMIT ∧
        ∃ out32,
          createOutputPubKey shared dest.spendPubKey k.toUInt32 = some out32 ∧
          createOutputsLoop combinedScalar (some scanPk) shared (k + 1) ((idx, out32) :: acc) rest = some res := by
      cases k with
      | zero =>
        simp only [beq_self_eq_true, ↓reduceIte, hdest_sc, hpk, hss, Bind.bind, Option.bind,
          RECIPIENT_GROUP_LIMIT, show ¬(0 ≥ 2323) by decide, h0u] at h
        cases hout : createOutputPubKey shared dest.spendPubKey 0 with
        | none => simp [hout] at h
        | some out32 =>
          simp only [hout] at h
          exact ⟨by decide, out32, rfl, h⟩
      | succ k' =>
        have hnz : (k' + 1 == 0) = false := rfl
        simp only [hnz, Bool.false_eq_true, ↓reduceIte, hdest_sc, beq_self_eq_true, Bind.bind, Option.bind] at h
        by_cases hlim : k' + 1 ≥ RECIPIENT_GROUP_LIMIT
        · simp [hlim] at h
        · simp only [hlim, ↓reduceIte] at h
          cases hout : createOutputPubKey shared dest.spendPubKey (k' + 1).toUInt32 with
          | none => rw [hout] at h; cases h
          | some out32 =>
            rw [hout] at h
            exact ⟨by omega, out32, rfl, h⟩
    rcases hstep with ⟨hklt, out32, hout, hrec⟩
    have hrec' : createOutputsLoop combinedScalar (if k + 1 == 0 then none else some scanPk)
        (if k + 1 == 0 then [] else shared) (k + 1) ((idx, out32) :: acc) rest = some res := by
      simpa using hrec
    obtain ⟨hlim_rest, gen_rest, hgen_len, hres_eq, hgen_spec⟩ :=
      ih (k + 1) ((idx, out32) :: acc) res (by omega) (fun p hp => hsc p (List.Mem.tail _ hp)) hrec'
    refine ⟨by simp; omega, (idx, out32) :: gen_rest, by simp [hgen_len], ?_, ?_⟩
    · rw [hres_eq, List.reverse_cons, List.append_assoc]
      rfl
    · intro i hi
      cases i with
      | zero =>
        simp only [List.getElem_cons_zero, Nat.add_zero]
        exact ⟨trivial, hout⟩
      | succ j =>
        have hj : j < rest.length := Nat.lt_of_succ_lt_succ hi
        have hs := hgen_spec j hj
        simp only [List.getElem_cons_succ]
        rw [show k + (j + 1) = k + 1 + j by omega]
        exact hs

private theorem sortBy_fst_reverse_id {α : Type} :
    ∀ (xs : List (Nat × α)),
    xs.Pairwise (fun a b => a.1 < b.1) →
    sortBy (fun a b => a.1 < b.1) xs.reverse = xs := by
  have hins : ∀ (a : Nat × α) (l : List (Nat × α)),
      (∀ x ∈ l, x.1 < a.1) →
      insertSortedBy (fun u v => u.1 < v.1) a l = l ++ [a] := by
    intro a l
    induction l with
    | nil => intro _; rfl
    | cons y ys ih =>
      intro hall
      have hlt : y.1 < a.1 := hall y (List.Mem.head _)
      have hbf : decide (a.1 < y.1) = false := by simp; omega
      unfold insertSortedBy
      simp only [hbf, Bool.false_eq_true, ↓reduceIte]
      rw [ih (fun x hx => hall x (List.Mem.tail _ hx))]
      rfl
  intro xs
  induction xs with
  | nil => intro _; rfl
  | cons x rest ih =>
    intro hpw
    rw [List.pairwise_cons] at hpw
    have hrec := ih hpw.2
    have hsort_app : ∀ (l : List (Nat × α)) (a : Nat × α),
        (∀ y ∈ l, a.1 < y.1) →
        sortBy (fun u v => u.1 < v.1) (l ++ [a]) = a :: sortBy (fun u v => u.1 < v.1) l := by
      intro l
      induction l with
      | nil => intro a _; rfl
      | cons y ys ih2 =>
        intro a hall
        simp only [List.cons_append, sortBy]
        rw [ih2 a (fun z hz => hall z (List.Mem.tail _ hz))]
        have hlt : a.1 < y.1 := hall y (List.Mem.head _)
        have hbf : decide (y.1 < a.1) = false := by simp; omega
        change insertSortedBy (fun u v => u.1 < v.1) y (a :: sortBy (fun u v => u.1 < v.1) ys) =
          a :: insertSortedBy (fun u v => u.1 < v.1) y (sortBy (fun u v => u.1 < v.1) ys)
        rw [insertSortedBy]
        simp only [hbf, Bool.false_eq_true, ↓reduceIte]
    rw [List.reverse_cons]
    have hlt_rev : ∀ y ∈ rest.reverse, x.1 < y.1 := fun y hy => hpw.1 y (List.mem_reverse.mp hy)
    rw [hsort_app rest.reverse x hlt_rev, hrec]

theorem createOutputs_same_scan_group_spec
    (scanPk : List UInt8)
    (recipients : List SilentPaymentsDestination)
    (plainKeys taprootKeys : List (List UInt8)) (smallestOp : OutPoint)
    (outs : List (List UInt8))
    (hsame : ∀ d ∈ recipients, d.scanPubKey = scanPk)
    (h : createOutputs recipients plainKeys taprootKeys smallestOp = some outs) :
    outs.length = recipients.length ∧
    recipients.length ≤ RECIPIENT_GROUP_LIMIT ∧
    ∃ sum1 seckeySum pubkeySum33 ihScalar scanPt shared,
      sumPlainSeckeys 0 plainKeys = some sum1 ∧
      sumTaprootSeckeys sum1 taprootKeys = some seckeySum ∧
      seckeySum ≠ 0 ∧
      serializeCompressedPoint (Secp256k1.scalarMul seckeySum Secp256k1.G) = some pubkeySum33 ∧
      hashToValidScalar (taggedHashInputs smallestOp.serialize pubkeySum33) = some ihScalar ∧
      parseCompressedPubKey scanPk = some scanPt ∧
      createSharedSecret scanPt ((seckeySum * ihScalar) % Secp256k1.n) = some shared ∧
      ∀ (i : Nat) (hi : i < recipients.length),
        createOutputPubKey shared recipients[i].spendPubKey i.toUInt32 =
          some (outs[i]'(by rw [createOutputs_length recipients plainKeys taprootKeys smallestOp outs h]; exact hi)) := by
  have hlen_out := createOutputs_length recipients plainKeys taprootKeys smallestOp outs h
  unfold createOutputs at h
  cases recipients with
  | nil => simp at h
  | cons d0 ds =>
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte] at h
    split at h
    · cases h
    · cases hs1 : sumPlainSeckeys 0 plainKeys with
      | none => simp [hs1, Bind.bind, Option.bind] at h
      | some sum1 =>
        cases hs2 : sumTaprootSeckeys sum1 taprootKeys with
        | none => simp [hs1, hs2, Bind.bind, Option.bind] at h
        | some seckeySum =>
          simp only [hs1, hs2, Bind.bind, Option.bind] at h
          by_cases hsz : seckeySum = 0
          · simp [hsz] at h
          · have hszb : (seckeySum == 0) = false := by simp [hsz]
            simp only [hszb, Bool.false_eq_true, ↓reduceIte] at h
            cases hser : serializeCompressedPoint (Secp256k1.scalarMul seckeySum Secp256k1.G) with
            | none => simp [hser] at h
            | some pubkeySum33 =>
              cases hih : hashToValidScalar (taggedHashInputs smallestOp.serialize pubkeySum33) with
              | none => simp [hser, hih] at h
              | some ihScalar =>
                simp only [hser, hih] at h
                let combinedScalar := (seckeySum * ihScalar) % Secp256k1.n
                let indexed := (d0 :: ds).zipIdx.map fun (d, i) => (i, d)
                have hidx_spec := zipIdx_map_spec (d0 :: ds)
                have hidx_pw : indexed.Pairwise (fun a b => a.1 < b.1) := by
                  have h1 : (indexed.map Prod.fst).Pairwise (· < ·) := by
                    rw [hidx_spec.2.1]
                    exact List.pairwise_lt_range
                  rwa [List.pairwise_map] at h1
                have hidx_sc : ∀ p ∈ indexed, p.2.scanPubKey = scanPk := by
                  intro p hp
                  rcases hidx_spec.2.2 p hp with ⟨hi, hp2⟩
                  rw [hp2]
                  exact hsame _ (List.getElem_mem hi)
                have hsorted_id : sortBy recipientCmp indexed = indexed :=
                  sortBy_same_scan_group_id scanPk indexed hidx_sc hidx_pw
                have hidx_cons : indexed = (0, d0) :: ((ds.zipIdx 1).map fun (d, i) => (i, d)) := rfl
                cases hgen : createOutputsLoop combinedScalar none [] 0 [] indexed with
                | none =>
                  simp only [combinedScalar, indexed, hsorted_id, hgen] at h
                  cases h
                | some generated =>
                  simp only [combinedScalar, indexed, hsorted_id, hgen, Option.some.injEq] at h
                  have hd0_sc : d0.scanPubKey = scanPk := hsame d0 (List.Mem.head _)
                  have hpk_ss : ∃ scanPt shared,
                      parseCompressedPubKey scanPk = some scanPt ∧
                      createSharedSecret scanPt combinedScalar = some shared := by
                    rw [hidx_cons] at hgen
                    unfold createOutputsLoop at hgen
                    rw [hd0_sc] at hgen
                    cases hpk : parseCompressedPubKey scanPk with
                    | none => simp [hpk, Bind.bind, Option.bind] at hgen
                    | some scanPt =>
                      cases hss : createSharedSecret scanPt combinedScalar with
                      | none => simp [hpk, hss, Bind.bind, Option.bind] at hgen
                      | some shared => exact ⟨scanPt, shared, rfl, hss⟩
                  rcases hpk_ss with ⟨scanPt, shared, hpk, hss⟩
                  have hgen0 : createOutputsLoop combinedScalar (if (0 : Nat) == 0 then none else some scanPk)
                      (if (0 : Nat) == 0 then [] else shared) 0 [] indexed = some generated := hgen
                  obtain ⟨hlim, gen, hgenlen, hgen_rev, hgen_spec⟩ :=
                    createOutputsLoop_same_scan_group combinedScalar scanPk shared scanPt hpk hss
                      indexed 0 [] generated (by decide) hidx_sc hgen0
                  have hgen_pw : gen.Pairwise (fun a b => a.1 < b.1) := by
                    have hmap_eq : gen.map Prod.fst = indexed.map Prod.fst := by
                      apply List.ext_getElem
                      · rw [List.length_map, List.length_map, hgenlen]
                      · intro i hi1 hi2
                        rw [List.getElem_map, List.getElem_map]
                        have hi' : i < indexed.length := by rw [List.length_map] at hi2; exact hi2
                        exact (hgen_spec i hi').1
                    have h1 : (gen.map Prod.fst).Pairwise (· < ·) := by
                      rw [hmap_eq, hidx_spec.2.1]
                      exact List.pairwise_lt_range
                    rwa [List.pairwise_map] at h1
                  have hrest_eq : sortBy (fun a b => a.1 < b.1) generated = gen := by
                    rw [hgen_rev, List.append_nil]
                    exact sortBy_fst_reverse_id gen hgen_pw
                  rw [hrest_eq] at h
                  have hidx_get : ∀ (i : Nat) (hi : i < (d0 :: ds).length),
                      (indexed[i]'(by rw [hidx_spec.1]; exact hi)).2 = (d0 :: ds)[i] := by
                    intro i hi
                    have hi' : i < indexed.length := by rw [hidx_spec.1]; exact hi
                    have hmem : indexed[i] ∈ indexed := List.getElem_mem hi'
                    rcases hidx_spec.2.2 indexed[i] hmem with ⟨hi2, h2⟩
                    have hfst : indexed[i].1 = i := by
                      have hmap : indexed.map Prod.fst = List.range (d0 :: ds).length := hidx_spec.2.1
                      have h1 := congrArg (fun l => l.getD i 0) hmap
                      have hl : (indexed.map Prod.fst).getD i 0 = indexed[i].1 := by
                        rw [List.getD_eq_getElem?_getD,
                            List.getElem?_eq_getElem (by rw [List.length_map]; exact hi')]
                        simp
                      have hr : (List.range (d0 :: ds).length).getD i 0 = i := by
                        rw [List.getD_eq_getElem?_getD,
                            List.getElem?_eq_getElem (by rw [List.length_range]; exact hi)]
                        simp
                      rw [hl, hr] at h1
                      exact h1
                    rw [h2]
                    congr 1
                  have hlim_rec : (d0 :: ds).length ≤ RECIPIENT_GROUP_LIMIT := by
                    have hl1 : indexed.length = (d0 :: ds).length := hidx_spec.1
                    omega
                  refine ⟨hlen_out, hlim_rec, sum1, seckeySum, pubkeySum33, ihScalar,
                    scanPt, shared, rfl, hs2, hsz, hser, hih, hpk, hss, ?_⟩
                  intro i hi
                  have hi' : i < indexed.length := by rw [hidx_spec.1]; exact hi
                  have hs := (hgen_spec i hi').2
                  rw [Nat.zero_add, hidx_get i hi] at hs
                  have hgen_i : i < gen.length := by rw [hgenlen]; exact hi'
                  have hout_i : outs[i]'(by rw [hlen_out]; exact hi) = gen[i].2 := by
                    subst h
                    exact List.getElem_map ..
                  rw [hout_i]
                  exact hs

theorem generateSilentPaymentsTaprootDestinations_length
    (spDests : List (Nat × SilentPaymentsDestination))
    (plainKeys taprootKeys : List (List UInt8)) (smallestOp : OutPoint)
    (res : List (Nat × List UInt8))
    (h : generateSilentPaymentsTaprootDestinations spDests plainKeys taprootKeys smallestOp = some res) :
    res.length = spDests.length := by
  unfold generateSilentPaymentsTaprootDestinations at h
  cases spDests with
  | nil =>
    simp only [List.isEmpty_nil, ↓reduceIte, Option.some.injEq] at h
    subst h; rfl
  | cons d ds =>
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte] at h
    let sortedDests := sortBy (fun a b => a.1 < b.1) (d :: ds)
    cases ho : createOutputs (sortedDests.map Prod.snd) plainKeys taprootKeys smallestOp with
    | none => simp [sortedDests, ho, Bind.bind, Option.bind] at h
    | some outs =>
      simp only [sortedDests, ho, Bind.bind, Option.bind, Option.some.injEq] at h
      subst h
      have hlo := createOutputs_length (sortedDests.map Prod.snd) plainKeys taprootKeys smallestOp outs ho
      rw [List.length_zip, List.length_map, hlo, List.length_map, Nat.min_self, sortBy_length]

theorem generateSilentPaymentsTaprootDestinations_all_32bytes
    (spDests : List (Nat × SilentPaymentsDestination))
    (plainKeys taprootKeys : List (List UInt8)) (smallestOp : OutPoint)
    (res : List (Nat × List UInt8))
    (h : generateSilentPaymentsTaprootDestinations spDests plainKeys taprootKeys smallestOp = some res) :
    ∀ p ∈ res, p.2.length = XONLY_PUBKEY_SIZE := by
  unfold generateSilentPaymentsTaprootDestinations at h
  cases spDests with
  | nil =>
    simp only [List.isEmpty_nil, ↓reduceIte, Option.some.injEq] at h
    subst h; intro _ hm; nomatch hm
  | cons d ds =>
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte] at h
    let sortedDests := sortBy (fun a b => a.1 < b.1) (d :: ds)
    cases ho : createOutputs (sortedDests.map Prod.snd) plainKeys taprootKeys smallestOp with
    | none => simp [sortedDests, ho, Bind.bind, Option.bind] at h
    | some outs =>
      simp only [sortedDests, ho, Bind.bind, Option.bind, Option.some.injEq] at h
      subst h
      intro p hp
      have hm := List.of_mem_zip hp
      exact createOutputs_all_32bytes (sortedDests.map Prod.snd) plainKeys taprootKeys smallestOp outs ho p.2 hm.2

theorem generateSilentPaymentsTaprootDestinations_indices_perm
    (spDests : List (Nat × SilentPaymentsDestination))
    (plainKeys taprootKeys : List (List UInt8)) (smallestOp : OutPoint)
    (res : List (Nat × List UInt8))
    (h : generateSilentPaymentsTaprootDestinations spDests plainKeys taprootKeys smallestOp = some res) :
    List.Perm (res.map Prod.fst) (spDests.map Prod.fst) ∧
    res.Pairwise (fun a b => a.1 ≤ b.1) := by
  unfold generateSilentPaymentsTaprootDestinations at h
  cases spDests with
  | nil =>
    simp only [List.isEmpty_nil, ↓reduceIte, Option.some.injEq] at h
    subst h; exact ⟨List.Perm.refl _, List.Pairwise.nil⟩
  | cons d ds =>
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte] at h
    let sortedDests := sortBy (fun a b => a.1 < b.1) (d :: ds)
    cases ho : createOutputs (sortedDests.map Prod.snd) plainKeys taprootKeys smallestOp with
    | none => simp [sortedDests, ho, Bind.bind, Option.bind] at h
    | some outs =>
      simp only [sortedDests, ho, Bind.bind, Option.bind, Option.some.injEq] at h
      subst h
      have hlo := createOutputs_length (sortedDests.map Prod.snd) plainKeys taprootKeys smallestOp outs ho
      have hlen_eq : (sortedDests.map Prod.fst).length = outs.length := by
        rw [List.length_map, hlo, List.length_map]
      have hmap_fst : ((sortedDests.map Prod.fst).zip outs).map Prod.fst = sortedDests.map Prod.fst := by
        have haux : ∀ {α β : Type} (l1 : List α) (l2 : List β), l1.length = l2.length →
            (l1.zip l2).map Prod.fst = l1 := by
          intro α β l1
          induction l1 with
          | nil => intro l2 _; simp
          | cons a as ih =>
            intro l2 hl
            cases l2 with
            | nil => simp at hl
            | cons b bs =>
              simp only [List.zip_cons_cons, List.map_cons]
              exact congrArg (List.cons a) (ih bs (Nat.succ.inj hl))
        exact haux (sortedDests.map Prod.fst) outs hlen_eq
      refine ⟨?_, ?_⟩
      · rw [hmap_fst]
        exact (sortBy_perm (fun a b => a.1 < b.1) (d :: ds)).map Prod.fst
      · have hpw : (sortedDests.map Prod.fst).Pairwise (· ≤ ·) := by
          rw [List.pairwise_map]
          exact sortBy_fst_pairwise (d :: ds)
        have hpw_zip : (((sortedDests.map Prod.fst).zip outs).map Prod.fst).Pairwise (· ≤ ·) := by
          rw [hmap_fst]; exact hpw
        rwa [List.pairwise_map] at hpw_zip

def OnCurve : Secp256k1.Point → Prop
  | .inf => True
  | .affine x y =>
      x < Secp256k1.p ∧ y < Secp256k1.p ∧
      (y * y) % Secp256k1.p = ((x * x) % Secp256k1.p * x % Secp256k1.p + 7) % Secp256k1.p

private theorem powModAux_lt (base exp m acc : Nat) (hm : 0 < m) (hacc : acc < m) :
    Secp256k1.powModAux base exp m acc < m := by
  unfold Secp256k1.powModAux
  split
  · exact hacc
  · apply powModAux_lt
    · exact hm
    · split
      · exact Nat.mod_lt _ hm
      · exact hacc
termination_by exp
decreasing_by omega

private theorem fSqrt_spec (a y : Nat) (h : Secp256k1.fSqrt a = some y) :
    y < Secp256k1.p ∧ (y * y) % Secp256k1.p = a % Secp256k1.p := by
  unfold Secp256k1.fSqrt at h
  dsimp only at h
  split at h
  · rename_i heq
    have hy := Option.some.inj h
    subst hy
    have hp_pos : 0 < Secp256k1.p := by decide
    have h1_lt : 1 % Secp256k1.p < Secp256k1.p := Nat.mod_lt 1 hp_pos
    exact ⟨powModAux_lt _ _ _ _ hp_pos h1_lt, beq_iff_eq.mp heq⟩
  · nomatch h

private theorem sq_sub_p_mod (y : Nat) (hy : y < Secp256k1.p) :
    (((Secp256k1.p - y) % Secp256k1.p) * ((Secp256k1.p - y) % Secp256k1.p)) % Secp256k1.p =
    (y * y) % Secp256k1.p := by
  by_cases hy0 : y = 0
  · subst hy0
    simp
  · have hlt : Secp256k1.p - y < Secp256k1.p := by omega
    rw [Nat.mod_eq_of_lt hlt]
    have hsq : (Secp256k1.p - y) * (Secp256k1.p - y) + 2 * y * Secp256k1.p =
        Secp256k1.p * Secp256k1.p + y * y := by
      have hmul : (Secp256k1.p - y) * (Secp256k1.p - y) + y * (Secp256k1.p - y) =
          Secp256k1.p * (Secp256k1.p - y) := by
        rw [← Nat.add_mul, Nat.sub_add_cancel (Nat.le_of_lt hy)]
      have hmul2 : Secp256k1.p * (Secp256k1.p - y) + Secp256k1.p * y = Secp256k1.p * Secp256k1.p := by
        rw [← Nat.mul_add, Nat.sub_add_cancel (Nat.le_of_lt hy)]
      have hmul3 : y * (Secp256k1.p - y) + y * y = y * Secp256k1.p := by
        rw [← Nat.mul_add, Nat.sub_add_cancel (Nat.le_of_lt hy)]
      have hcomm : Secp256k1.p * y = y * Secp256k1.p := Nat.mul_comm _ _
      have h2 : 2 * y * Secp256k1.p = y * Secp256k1.p + y * Secp256k1.p := by
        rw [Nat.two_mul, Nat.add_mul]
      omega
    have hm1 : ((Secp256k1.p - y) * (Secp256k1.p - y) + 2 * y * Secp256k1.p) % Secp256k1.p =
        ((Secp256k1.p - y) * (Secp256k1.p - y)) % Secp256k1.p := by
      rw [Nat.add_mul_mod_self_right]
    have hm2 : (Secp256k1.p * Secp256k1.p + y * y) % Secp256k1.p = (y * y) % Secp256k1.p := by
      rw [Nat.mul_add_mod]
    rw [← hm1, hsq, hm2]

theorem onCurve_pointNeg (P : Secp256k1.Point) (h : OnCurve P) : OnCurve (pointNeg P) := by
  cases P with
  | inf => exact trivial
  | affine x y =>
    rcases h with ⟨hx, hy, heq⟩
    simp only [pointNeg, OnCurve, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy]
    by_cases hy0 : y = 0
    · subst hy0
      simp only [beq_self_eq_true, ↓reduceIte]
      exact ⟨hx, hy, heq⟩
    · have hbf : (y == 0) = false := by simp [hy0]
      simp only [hbf, Bool.false_eq_true, ↓reduceIte]
      have hlt : Secp256k1.p - y < Secp256k1.p := by omega
      have hsq := sq_sub_p_mod y hy
      rw [Nat.mod_eq_of_lt hlt] at hsq
      exact ⟨hx, hlt, hsq.trans heq⟩

theorem onCurve_parseCompressedPubKey (pk : List UInt8) (P : Secp256k1.Point)
    (h : parseCompressedPubKey pk = some P) : OnCurve P := by
  simp +zetaHave only [parseCompressedPubKey, Secp256k1.parsePubKey, COMPRESSED_PUBKEY_SIZE] at h
  by_cases hlen : pk.length = 33
  · have hlen33 : (pk.length == 33) = true := by simp [hlen]
    simp only [hlen33, ↓reduceIte] at h
    split at h
    · split at h
      · nomatch h
      · rename_i hlt_not
        have hx : Secp256k1.beNat (pk.drop 1) < Secp256k1.p := Nat.lt_of_not_ge hlt_not
        split at h
        · nomatch h
        · rename_i y0 hfs
          have hP := Option.some.inj h
          subst hP
          rcases fSqrt_spec _ y0 hfs with ⟨hy0, hsq0⟩
          rw [Nat.mod_mod] at hsq0
          have hp_pos : 0 < Secp256k1.p := by decide
          dsimp only [OnCurve]
          split
          · exact ⟨hx, hy0, hsq0⟩
          · exact ⟨hx, Nat.mod_lt _ hp_pos, (sq_sub_p_mod y0 hy0).trans hsq0⟩
    · nomatch h
  · have hlen33 : (pk.length == 33) = false := by simp [hlen]
    simp [hlen33] at h

theorem onCurve_liftX (pk : List UInt8) (P : Secp256k1.Point)
    (h : Secp256k1.liftX pk = some P) : OnCurve P := by
  simp +zetaHave only [Secp256k1.liftX] at h
  split at h
  · nomatch h
  · split at h
    · nomatch h
    · rename_i hlt_not
      have hx : Secp256k1.beNat pk < Secp256k1.p := Nat.lt_of_not_ge hlt_not
      split at h
      · nomatch h
      · rename_i y0 hfs
        have hP := Option.some.inj h
        subst hP
        rcases fSqrt_spec _ y0 hfs with ⟨hy0, hsq0⟩
        rw [Nat.mod_mod] at hsq0
        have hp_pos : 0 < Secp256k1.p := by decide
        dsimp only [OnCurve]
        split
        · exact ⟨hx, hy0, hsq0⟩
        · exact ⟨hx, Nat.mod_lt _ hp_pos, (sq_sub_p_mod y0 hy0).trans hsq0⟩

structure Secp256k1ECGroupLaws : Prop where
  onCurve_scalarMul_G : ∀ k : Nat, OnCurve (Secp256k1.scalarMul k Secp256k1.G)
  onCurve_pointAdd : ∀ P Q : Secp256k1.Point, OnCurve P → OnCurve Q → OnCurve (Secp256k1.pointAdd P Q)
  scalarMul_comm_gen : ∀ a b : Nat,
    Secp256k1.scalarMul ((a * b) % Secp256k1.n) Secp256k1.G =
    Secp256k1.scalarMul (a % Secp256k1.n) (Secp256k1.scalarMul b Secp256k1.G)
  parseCompressedPubKey_serializeCompressedPoint : ∀ (P : Secp256k1.Point) (bs : List UInt8),
    OnCurve P → serializeCompressedPoint P = some bs → parseCompressedPubKey bs = some P
  pointAdd_assoc : ∀ P Q R : Secp256k1.Point,
    OnCurve P → OnCurve Q → OnCurve R →
    Secp256k1.pointAdd (Secp256k1.pointAdd P Q) R = Secp256k1.pointAdd P (Secp256k1.pointAdd Q R)
  pointAdd_comm : ∀ P Q : Secp256k1.Point,
    OnCurve P → OnCurve Q →
    Secp256k1.pointAdd P Q = Secp256k1.pointAdd Q P
  pointAdd_cancel_neg : ∀ P Q : Secp256k1.Point,
    OnCurve P → OnCurve Q →
    Secp256k1.pointAdd (Secp256k1.pointAdd Q P) (pointNeg Q) = P
  pointAdd_neg_eq_inf_imp_xonly_eq : ∀ P Q : Secp256k1.Point,
    OnCurve P → OnCurve Q →
    Secp256k1.pointAdd P (pointNeg Q) = .inf → serializeXOnlyPoint P = serializeXOnlyPoint Q
  liftX_serializeXOnlyPoint : ∀ (P : Secp256k1.Point) (x32 : List UInt8),
    OnCurve P → serializeXOnlyPoint P = some x32 →
    ∃ Q, Secp256k1.liftX x32 = some Q ∧ serializeXOnlyPoint Q = some x32 ∧ (Q = P ∨ pointNeg Q = P)

theorem createOutputs_scan_unlabeled_recovery
    (laws : Secp256k1ECGroupLaws)
    (r : SilentPaymentsReceiver)
    (dest : SilentPaymentsDestination)
    (plainKeys taprootKeys : List (List UInt8))
    (smallestOp : OutPoint)
    (summary : PrevoutsSummary)
    (outs : List (List UInt8))
    (hscan_dest : seckeyToPubKey r.scanKey = some dest.scanPubKey)
    (hspend_dest : dest.spendPubKey = r.spendPubKey)
    (hcreate : createOutputs [dest] plainKeys taprootKeys smallestOp = some outs)
    (hsum_match : ∀ sum1 seckeySum pubkeySum33 ihScalar,
      sumPlainSeckeys 0 plainKeys = some sum1 →
      sumTaprootSeckeys sum1 taprootKeys = some seckeySum →
      serializeCompressedPoint (Secp256k1.scalarMul seckeySum Secp256k1.G) = some pubkeySum33 →
      hashToValidScalar (taggedHashInputs smallestOp.serialize pubkeySum33) = some ihScalar →
      summary.pubkeySum = Secp256k1.scalarMul seckeySum Secp256k1.G ∧
      summary.inputHash = ihScalar ∧
      ∀ bScan, seckeyToScalar r.scanKey = some bScan → (bScan * ihScalar) % Secp256k1.n ≠ 0) :
    ∃ out32 shared tk,
      outs = [out32] ∧
      createOutputTweak shared 0 = some tk ∧
      r.scan summary outs = some [⟨out32, Secp256k1.natToBe32 tk, none⟩] := by
  rcases (createOutputs_single_spec dest plainKeys taprootKeys smallestOp outs).mp hcreate with
    ⟨sum1, seckeySum, pubkeySum33, ihScalar, scanPt, shared, out32,
     _, hs1, hs2, _, hser_sum, hih, hscan_pt, hshared, hout, rfl⟩
  rcases hsum_match sum1 seckeySum pubkeySum33 ihScalar hs1 hs2 hser_sum hih with ⟨hsum_pt, hsum_ih, hnz⟩
  unfold seckeyToPubKey at hscan_dest
  cases hsk : seckeyToScalar r.scanKey with
  | none => simp [hsk, Bind.bind, Option.bind] at hscan_dest
  | some bScan =>
    simp only [hsk, Bind.bind, Option.bind] at hscan_dest
    have hnz_b : (bScan * ihScalar) % Secp256k1.n ≠ 0 := hnz bScan hsk
    have hscan_eq : scanPt = Secp256k1.scalarMul bScan Secp256k1.G := by
      have hp := laws.parseCompressedPubKey_serializeCompressedPoint _ _ (laws.onCurve_scalarMul_G bScan) hscan_dest
      rw [hscan_pt] at hp
      exact Option.some.inj hp
    subst scanPt
    unfold createOutputPubKey at hout
    cases htk : createOutputTweak shared 0 with
    | none => simp [htk, Bind.bind, Option.bind] at hout
    | some tk =>
      cases hsp : parseCompressedPubKey dest.spendPubKey with
      | none => simp [htk, hsp, Bind.bind, Option.bind] at hout
      | some spendPt =>
        simp only [htk, hsp, Bind.bind, Option.bind] at hout
        have hsp_r : parseCompressedPubKey r.spendPubKey = some spendPt := by
          rwa [← hspend_dest]
        have hsp_oc : OnCurve spendPt := onCurve_parseCompressedPubKey dest.spendPubKey spendPt hsp
        have hout_oc : OnCurve (Secp256k1.pointAdd spendPt (Secp256k1.scalarMul tk Secp256k1.G)) :=
          laws.onCurve_pointAdd _ _ hsp_oc (laws.onCurve_scalarMul_G tk)
        rcases laws.liftX_serializeXOnlyPoint _ out32 hout_oc hout with ⟨Q, hlift, _, _⟩
        have hout_aff : ∃ ox oy, Secp256k1.pointAdd spendPt (Secp256k1.scalarMul tk Secp256k1.G) = .affine ox oy := by
          cases hpt : Secp256k1.pointAdd spendPt (Secp256k1.scalarMul tk Secp256k1.G) with
          | inf => rw [hpt] at hout; simp [serializeXOnlyPoint] at hout
          | affine ox oy => exact ⟨ox, oy, rfl⟩
        rcases hout_aff with ⟨ox, oy, haff⟩
        have hshared_r : createSharedSecret summary.pubkeySum ((bScan * summary.inputHash) % Secp256k1.n) = some shared := by
          rw [hsum_pt, hsum_ih]
          unfold createSharedSecret at hshared ⊢
          have hmod1 : (seckeySum * ihScalar) % Secp256k1.n % Secp256k1.n = (seckeySum * ihScalar) % Secp256k1.n :=
            Nat.mod_mod _ _
          have hmod2 : (bScan * ihScalar) % Secp256k1.n % Secp256k1.n = (bScan * ihScalar) % Secp256k1.n :=
            Nat.mod_mod _ _
          rw [hmod1] at hshared
          rw [hmod2]
          have hnzb : ((bScan * ihScalar) % Secp256k1.n == 0) = false := by simp [hnz_b]
          simp only [hnzb, Bool.false_eq_true, ↓reduceIte]
          by_cases ha0 : (seckeySum * ihScalar) % Secp256k1.n = 0
          · simp [ha0] at hshared
          · have hab : ((seckeySum * ihScalar) % Secp256k1.n == 0) = false := by simp [ha0]
            simp only [hab, Bool.false_eq_true, ↓reduceIte] at hshared
            have hpt_eq : Secp256k1.scalarMul ((bScan * ihScalar) % Secp256k1.n) (Secp256k1.scalarMul seckeySum Secp256k1.G) =
                Secp256k1.scalarMul ((seckeySum * ihScalar) % Secp256k1.n) (Secp256k1.scalarMul bScan Secp256k1.G) := by
              rw [← hmod2, ← laws.scalarMul_comm_gen ((bScan * ihScalar) % Secp256k1.n) seckeySum,
                  ← hmod1, ← laws.scalarMul_comm_gen ((seckeySum * ihScalar) % Secp256k1.n) bScan]
              congr 1
              rw [Nat.mod_mul_mod, Nat.mod_mul_mod]
              congr 1
              rw [Nat.mul_assoc, Nat.mul_comm ihScalar seckeySum, ← Nat.mul_assoc,
                  Nat.mul_comm bScan seckeySum, Nat.mul_assoc, Nat.mul_comm bScan ihScalar, ← Nat.mul_assoc]
            rw [hpt_eq]
            exact hshared
        refine ⟨out32, shared, tk, rfl, htk, ?_⟩
        unfold SilentPaymentsReceiver.scan
        simp only [filterValidXOnlyOutputs, hlift, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
          hsk, hsp_r, hshared_r, Bind.bind, Option.bind, List.length_cons, List.length_nil,
          RECIPIENT_GROUP_LIMIT, show min 1 2323 = 1 from rfl]
        unfold scanLoop
        simp only [show (0 : Nat).toUInt32 = 0 from rfl, htk, haff, Bind.bind, Option.bind]
        rw [haff] at hout
        simp only [hout, scanOutputsForK, beq_self_eq_true, ↓reduceIte, scanLoop, List.reverse_cons,
          List.reverse_nil, List.nil_append]

theorem createOutputs_scan_labeled_recovery
    (laws : Secp256k1ECGroupLaws)
    (r r' : SilentPaymentsReceiver)
    (m : UInt32)
    (dest : SilentPaymentsDestination)
    (plainKeys taprootKeys : List (List UInt8))
    (smallestOp : OutPoint)
    (summary : PrevoutsSummary)
    (outs : List (List UInt8))
    (hgen : r.generateLabeledAddress m = some (r', dest))
    (hfresh : ∀ lbl tw, createLabel r.scanKey m = some (lbl, tw) → labelMapLookup r.labels lbl.vch = none)
    (hcreate : createOutputs [dest] plainKeys taprootKeys smallestOp = some outs)
    (hsum_match : ∀ sum1 seckeySum pubkeySum33 ihScalar,
      sumPlainSeckeys 0 plainKeys = some sum1 →
      sumTaprootSeckeys sum1 taprootKeys = some seckeySum →
      serializeCompressedPoint (Secp256k1.scalarMul seckeySum Secp256k1.G) = some pubkeySum33 →
      hashToValidScalar (taggedHashInputs smallestOp.serialize pubkeySum33) = some ihScalar →
      summary.pubkeySum = Secp256k1.scalarMul seckeySum Secp256k1.G ∧
      summary.inputHash = ihScalar ∧
      ∀ bScan, seckeyToScalar r.scanKey = some bScan → (bScan * ihScalar) % Secp256k1.n ≠ 0)
    (hno_unlabeled_coll : ∀ bScan spendPt shared tk out32 unlab32,
      seckeyToScalar r.scanKey = some bScan →
      createSharedSecret summary.pubkeySum ((bScan * summary.inputHash) % Secp256k1.n) = some shared →
      parseCompressedPubKey r.spendPubKey = some spendPt →
      createOutputTweak shared 0 = some tk →
      outs = [out32] →
      serializeXOnlyPoint (Secp256k1.pointAdd spendPt (Secp256k1.scalarMul tk Secp256k1.G)) = some unlab32 →
      out32 ≠ unlab32)
    (hno_neg_coll : ∀ bScan spendPt shared tk out32 Q cand1Bytes,
      seckeyToScalar r.scanKey = some bScan →
      createSharedSecret summary.pubkeySum ((bScan * summary.inputHash) % Secp256k1.n) = some shared →
      parseCompressedPubKey r.spendPubKey = some spendPt →
      createOutputTweak shared 0 = some tk →
      outs = [out32] →
      Secp256k1.liftX out32 = some Q →
      pointNeg Q = Secp256k1.pointAdd (Secp256k1.pointAdd spendPt (Secp256k1.scalarMul tk Secp256k1.G))
        (Secp256k1.scalarMul (Secp256k1.beNat (taggedHashLabel r.scanKey m)) Secp256k1.G) →
      serializeCompressedPoint (Secp256k1.pointAdd Q (pointNeg (Secp256k1.pointAdd spendPt (Secp256k1.scalarMul tk Secp256k1.G)))) = some cand1Bytes →
      labelMapLookup r'.labels cand1Bytes = none)
    (hunlab_noninf : ∀ bScan spendPt shared tk,
      seckeyToScalar r.scanKey = some bScan →
      createSharedSecret summary.pubkeySum ((bScan * summary.inputHash) % Secp256k1.n) = some shared →
      parseCompressedPubKey r.spendPubKey = some spendPt →
      createOutputTweak shared 0 = some tk →
      ∃ ux uy, Secp256k1.pointAdd spendPt (Secp256k1.scalarMul tk Secp256k1.G) = .affine ux uy) :
    ∃ out32 shared tk lbl tweakBytes,
      outs = [out32] ∧
      createLabel r.scanKey m = some (lbl, tweakBytes) ∧
      createOutputTweak shared 0 = some tk ∧
      r'.scan summary outs =
        some [⟨out32, Secp256k1.natToBe32 ((tk + Secp256k1.beNat tweakBytes) % Secp256k1.n), some lbl⟩] := by
  rcases r.generateLabeledAddress_spec m r' dest hgen with
    ⟨_, hr'sk, hr'sp, _, lbl, tweakBytes, tweakScalar, hcl, htb, htw, hr'lbls, _, _, _, hscan_dest, hlsp⟩
  rcases (createLabel_spec r.scanKey m lbl tweakBytes).mp hcl with ⟨_, twSc2, _, _, htw2, hser_lbl⟩
  have htw_eq : twSc2 = tweakScalar := Option.some.inj (htw2.symm.trans htw)
  subst twSc2
  rcases (hashToValidScalar_some_iff tweakBytes tweakScalar).mp htw with ⟨_, hts_be, _, hts_lt⟩
  rcases (createLabeledSpendPubKey_spec r.spendPubKey lbl dest.spendPubKey).mp hlsp with
    ⟨spendPt, labelPt, hsp_r, hlp_parse, hser_lsp⟩
  have hlp_eq : labelPt = Secp256k1.scalarMul tweakScalar Secp256k1.G := by
    have hp := laws.parseCompressedPubKey_serializeCompressedPoint _ _ (laws.onCurve_scalarMul_G tweakScalar) hser_lbl
    rw [hlp_parse] at hp
    exact Option.some.inj hp
  subst labelPt
  rcases (createOutputs_single_spec dest plainKeys taprootKeys smallestOp outs).mp hcreate with
    ⟨sum1, seckeySum, pubkeySum33, ihScalar, scanPt, shared, out32,
     _, hs1, hs2, _, hser_sum, hih, hscan_pt, hshared, hout, rfl⟩
  rcases hsum_match sum1 seckeySum pubkeySum33 ihScalar hs1 hs2 hser_sum hih with ⟨hsum_pt, hsum_ih, hnz⟩
  unfold seckeyToPubKey at hscan_dest
  cases hsk : seckeyToScalar r.scanKey with
  | none => simp [hsk, Bind.bind, Option.bind] at hscan_dest
  | some bScan =>
    simp only [hsk, Bind.bind, Option.bind] at hscan_dest
    have hnz_b : (bScan * ihScalar) % Secp256k1.n ≠ 0 := hnz bScan hsk
    have hscan_eq : scanPt = Secp256k1.scalarMul bScan Secp256k1.G := by
      have hp := laws.parseCompressedPubKey_serializeCompressedPoint _ _ (laws.onCurve_scalarMul_G bScan) hscan_dest
      rw [hscan_pt] at hp
      exact Option.some.inj hp
    subst scanPt
    have hshared_r : createSharedSecret summary.pubkeySum ((bScan * summary.inputHash) % Secp256k1.n) = some shared := by
      rw [hsum_pt, hsum_ih]
      unfold createSharedSecret at hshared ⊢
      have hmod1 : (seckeySum * ihScalar) % Secp256k1.n % Secp256k1.n = (seckeySum * ihScalar) % Secp256k1.n :=
        Nat.mod_mod _ _
      have hmod2 : (bScan * ihScalar) % Secp256k1.n % Secp256k1.n = (bScan * ihScalar) % Secp256k1.n :=
        Nat.mod_mod _ _
      rw [hmod1] at hshared
      rw [hmod2]
      have hnzb : ((bScan * ihScalar) % Secp256k1.n == 0) = false := by simp [hnz_b]
      simp only [hnzb, Bool.false_eq_true, ↓reduceIte]
      by_cases ha0 : (seckeySum * ihScalar) % Secp256k1.n = 0
      · simp [ha0] at hshared
      · have hab : ((seckeySum * ihScalar) % Secp256k1.n == 0) = false := by simp [ha0]
        simp only [hab, Bool.false_eq_true, ↓reduceIte] at hshared
        have hpt_eq : Secp256k1.scalarMul ((bScan * ihScalar) % Secp256k1.n) (Secp256k1.scalarMul seckeySum Secp256k1.G) =
            Secp256k1.scalarMul ((seckeySum * ihScalar) % Secp256k1.n) (Secp256k1.scalarMul bScan Secp256k1.G) := by
          rw [← hmod2, ← laws.scalarMul_comm_gen ((bScan * ihScalar) % Secp256k1.n) seckeySum,
              ← hmod1, ← laws.scalarMul_comm_gen ((seckeySum * ihScalar) % Secp256k1.n) bScan]
          congr 1
          rw [Nat.mod_mul_mod, Nat.mod_mul_mod]
          congr 1
          rw [Nat.mul_assoc, Nat.mul_comm ihScalar seckeySum, ← Nat.mul_assoc,
              Nat.mul_comm bScan seckeySum, Nat.mul_assoc, Nat.mul_comm bScan ihScalar, ← Nat.mul_assoc]
        rw [hpt_eq]
        exact hshared
    unfold createOutputPubKey at hout
    cases htk : createOutputTweak shared 0 with
    | none => simp [htk, Bind.bind, Option.bind] at hout
    | some tk =>
      have hsp_oc : OnCurve spendPt := onCurve_parseCompressedPubKey r.spendPubKey spendPt hsp_r
      have hlabel_oc : OnCurve (Secp256k1.scalarMul tweakScalar Secp256k1.G) :=
        laws.onCurve_scalarMul_G tweakScalar
      have htk_oc : OnCurve (Secp256k1.scalarMul tk Secp256k1.G) := laws.onCurve_scalarMul_G tk
      have hlsp_oc : OnCurve (Secp256k1.pointAdd spendPt (Secp256k1.scalarMul tweakScalar Secp256k1.G)) :=
        laws.onCurve_pointAdd _ _ hsp_oc hlabel_oc
      have hlsp_parse : parseCompressedPubKey dest.spendPubKey =
          some (Secp256k1.pointAdd spendPt (Secp256k1.scalarMul tweakScalar Secp256k1.G)) :=
        laws.parseCompressedPubKey_serializeCompressedPoint _ _ hlsp_oc hser_lsp
      simp only [htk, hlsp_parse, Bind.bind, Option.bind] at hout
      let unlabPt := Secp256k1.pointAdd spendPt (Secp256k1.scalarMul tk Secp256k1.G)
      let labelPt' := Secp256k1.scalarMul tweakScalar Secp256k1.G
      have hunlab_oc : OnCurve unlabPt := laws.onCurve_pointAdd _ _ hsp_oc htk_oc
      have houtPt_rearr :
          Secp256k1.pointAdd (Secp256k1.pointAdd spendPt labelPt') (Secp256k1.scalarMul tk Secp256k1.G) =
          Secp256k1.pointAdd unlabPt labelPt' := by
        dsimp only [unlabPt]
        rw [laws.pointAdd_assoc _ _ _ hsp_oc hlabel_oc htk_oc,
            laws.pointAdd_comm labelPt' (Secp256k1.scalarMul tk Secp256k1.G) hlabel_oc htk_oc,
            ← laws.pointAdd_assoc _ _ _ hsp_oc htk_oc hlabel_oc]
      rw [houtPt_rearr] at hout
      have hout_oc : OnCurve (Secp256k1.pointAdd unlabPt labelPt') :=
        laws.onCurve_pointAdd _ _ hunlab_oc hlabel_oc
      rcases laws.liftX_serializeXOnlyPoint _ out32 hout_oc hout with ⟨Q, hlift, hQx, hQcases⟩
      have hQ_oc : OnCurve Q := onCurve_liftX out32 Q hlift
      rcases hunlab_noninf bScan spendPt shared tk hsk hshared_r hsp_r htk with ⟨ux, uy, hunlab_aff⟩
      let unlab32 := Secp256k1.natToBe32 (ux % Secp256k1.p)
      have hunlab_xonly : serializeXOnlyPoint unlabPt = some unlab32 := by
        dsimp only [unlabPt, unlab32]
        rw [hunlab_aff]
        rfl
      have hne_xonly : out32 ≠ unlab32 :=
        hno_unlabeled_coll bScan spendPt shared tk out32 unlab32 hsk hshared_r hsp_r htk rfl hunlab_xonly
      have hne_xonly_b : (out32 == unlab32) = false := by simp [hne_xonly]
      have hlookup_lbl : labelMapLookup r'.labels lbl.vch = some (lbl, tweakBytes) := by
        rw [hr'lbls]
        exact labelMapLookup_insert_fresh r.labels lbl tweakBytes (hfresh lbl tweakBytes hcl)
      have hnot_ge_n : ¬(Secp256k1.beNat tweakBytes ≥ Secp256k1.n) := by omega
      have hscan_k : scanOutputsForK r'.labels unlab32 (pointNeg (.affine ux uy)) tk [(out32, Q)] =
          some (some ⟨out32, Secp256k1.natToBe32 ((tk + Secp256k1.beNat tweakBytes) % Secp256k1.n), some lbl⟩) := by
        have hpneg : pointNeg (.affine ux uy) = pointNeg unlabPt := congrArg pointNeg hunlab_aff.symm
        rw [hpneg]
        unfold scanOutputsForK
        simp only [hne_xonly_b, Bool.false_eq_true, ↓reduceIte]
        rcases hQcases with hQ_pos | hQ_neg
        · have hcand1 : Secp256k1.pointAdd Q (pointNeg unlabPt) = labelPt' := by
            rw [hQ_pos]
            exact laws.pointAdd_cancel_neg labelPt' unlabPt hlabel_oc hunlab_oc
          rw [hcand1]
          dsimp only [labelPt']
          rw [hser_lbl]
          dsimp only
          rw [hlookup_lbl]
          simp [hnot_ge_n]
        · have hcand2 : Secp256k1.pointAdd (pointNeg Q) (pointNeg unlabPt) = labelPt' := by
            rw [hQ_neg]
            exact laws.pointAdd_cancel_neg labelPt' unlabPt hlabel_oc hunlab_oc
          cases hc1 : serializeCompressedPoint (Secp256k1.pointAdd Q (pointNeg unlabPt)) with
          | none =>
            exfalso
            have hinf : Secp256k1.pointAdd Q (pointNeg unlabPt) = .inf := by
              cases hadd : Secp256k1.pointAdd Q (pointNeg unlabPt) with
              | inf => rfl
              | affine _ _ => rw [hadd] at hc1; simp [serializeCompressedPoint] at hc1
            have hxeq := laws.pointAdd_neg_eq_inf_imp_xonly_eq Q unlabPt hQ_oc hunlab_oc hinf
            rw [hQx, hunlab_xonly] at hxeq
            exact hne_xonly (Option.some.inj hxeq)
          | some cand1Bytes =>
            have hQ_neg' : pointNeg Q = Secp256k1.pointAdd (Secp256k1.pointAdd spendPt (Secp256k1.scalarMul tk Secp256k1.G))
                (Secp256k1.scalarMul (Secp256k1.beNat (taggedHashLabel r.scanKey m)) Secp256k1.G) := by
              dsimp only [unlabPt, labelPt'] at hQ_neg
              rw [hts_be, htb] at hQ_neg
              exact hQ_neg
            have hmiss : labelMapLookup r'.labels cand1Bytes = none :=
              hno_neg_coll bScan spendPt shared tk out32 Q cand1Bytes hsk hshared_r hsp_r htk rfl hlift hQ_neg' hc1
            dsimp only
            rw [hmiss]
            dsimp only
            rw [hcand2]
            dsimp only [labelPt']
            rw [hser_lbl]
            dsimp only
            rw [hlookup_lbl]
            simp [hnot_ge_n]
      refine ⟨out32, shared, tk, lbl, tweakBytes, rfl, hcl, htk, ?_⟩
      unfold SilentPaymentsReceiver.scan
      simp only [filterValidXOnlyOutputs, hlift, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
        hr'sk, hr'sp, hsk, hsp_r, hshared_r, Bind.bind, Option.bind, List.length_cons, List.length_nil,
        RECIPIENT_GROUP_LIMIT, show min 1 2323 = 1 from rfl]
      unfold scanLoop
      simp only [show (0 : Nat).toUInt32 = 0 from rfl, htk, hunlab_aff, Bind.bind, Option.bind]
      have hunlab_xonly' : serializeXOnlyPoint (.affine ux uy) = some unlab32 := rfl
      rw [hunlab_xonly']
      simp only [hscan_k, scanLoop, List.reverse_cons, List.reverse_nil, List.nil_append]

private theorem labelMapLookup_insert_ne
    (m : List (SilentPaymentsLabel × List UInt8))
    (lbl : SilentPaymentsLabel) (tw : List UInt8) (k : List UInt8)
    (hne : lbl.vch ≠ k) :
    labelMapLookup (labelMapInsert m lbl tw) k = labelMapLookup m k := by
  induction m with
  | nil =>
    simp [labelMapInsert, labelMapLookup, hne]
  | cons p rest ih =>
    rcases p with ⟨l0, t0⟩
    unfold labelMapInsert
    split
    · rfl
    · split
      · simp [labelMapLookup, hne]
      · unfold labelMapLookup
        split
        · rfl
        · exact ih

private theorem labelMapLookup_foldl_none
    (xs : List (SilentPaymentsLabel × List UInt8))
    (acc : List (SilentPaymentsLabel × List UInt8))
    (k : List UInt8)
    (hacc : labelMapLookup acc k = none)
    (hfresh : ∀ p ∈ xs, p.1.vch ≠ k) :
    labelMapLookup (xs.foldl (fun a p => labelMapInsert a p.1 p.2) acc) k = none := by
  induction xs generalizing acc with
  | nil => exact hacc
  | cons p rest ih =>
    simp only [List.foldl_cons]
    apply ih
    · rw [labelMapLookup_insert_ne acc p.1 p.2 k (hfresh p (List.Mem.head _))]
      exact hacc
    · exact fun q hq => hfresh q (List.Mem.tail _ hq)

theorem createOutputs_scan_change_recovery
    (laws : Secp256k1ECGroupLaws)
    (scanKey spendPubKey : List UInt8)
    (initLabels : List (SilentPaymentsLabel × List UInt8))
    (r : SilentPaymentsReceiver)
    (dest : SilentPaymentsDestination)
    (plainKeys taprootKeys : List (List UInt8))
    (smallestOp : OutPoint)
    (summary : PrevoutsSummary)
    (outs : List (List UInt8))
    (hinit : SilentPaymentsReceiver.init scanKey spendPubKey initLabels = some r)
    (hinit_fresh : ∀ p ∈ initLabels, p.1.vch ≠ r.changeLabel.vch)
    (hchg : r.getChangeDestination = some dest)
    (hcreate : createOutputs [dest] plainKeys taprootKeys smallestOp = some outs)
    (hsum_match : ∀ sum1 seckeySum pubkeySum33 ihScalar,
      sumPlainSeckeys 0 plainKeys = some sum1 →
      sumTaprootSeckeys sum1 taprootKeys = some seckeySum →
      serializeCompressedPoint (Secp256k1.scalarMul seckeySum Secp256k1.G) = some pubkeySum33 →
      hashToValidScalar (taggedHashInputs smallestOp.serialize pubkeySum33) = some ihScalar →
      summary.pubkeySum = Secp256k1.scalarMul seckeySum Secp256k1.G ∧
      summary.inputHash = ihScalar ∧
      ∀ bScan, seckeyToScalar r.scanKey = some bScan → (bScan * ihScalar) % Secp256k1.n ≠ 0)
    (hno_unlabeled_coll : ∀ bScan spendPt shared tk out32 unlab32,
      seckeyToScalar r.scanKey = some bScan →
      createSharedSecret summary.pubkeySum ((bScan * summary.inputHash) % Secp256k1.n) = some shared →
      parseCompressedPubKey r.spendPubKey = some spendPt →
      createOutputTweak shared 0 = some tk →
      outs = [out32] →
      serializeXOnlyPoint (Secp256k1.pointAdd spendPt (Secp256k1.scalarMul tk Secp256k1.G)) = some unlab32 →
      out32 ≠ unlab32)
    (hno_neg_coll : ∀ bScan spendPt shared tk out32 Q cand1Bytes,
      seckeyToScalar r.scanKey = some bScan →
      createSharedSecret summary.pubkeySum ((bScan * summary.inputHash) % Secp256k1.n) = some shared →
      parseCompressedPubKey r.spendPubKey = some spendPt →
      createOutputTweak shared 0 = some tk →
      outs = [out32] →
      Secp256k1.liftX out32 = some Q →
      pointNeg Q = Secp256k1.pointAdd (Secp256k1.pointAdd spendPt (Secp256k1.scalarMul tk Secp256k1.G))
        (Secp256k1.scalarMul (Secp256k1.beNat (taggedHashLabel scanKey 0)) Secp256k1.G) →
      serializeCompressedPoint (Secp256k1.pointAdd Q (pointNeg (Secp256k1.pointAdd spendPt (Secp256k1.scalarMul tk Secp256k1.G)))) = some cand1Bytes →
      labelMapLookup r.labels cand1Bytes = none)
    (hunlab_noninf : ∀ bScan spendPt shared tk,
      seckeyToScalar r.scanKey = some bScan →
      createSharedSecret summary.pubkeySum ((bScan * summary.inputHash) % Secp256k1.n) = some shared →
      parseCompressedPubKey r.spendPubKey = some spendPt →
      createOutputTweak shared 0 = some tk →
      ∃ ux uy, Secp256k1.pointAdd spendPt (Secp256k1.scalarMul tk Secp256k1.G) = .affine ux uy) :
    ∃ out32 shared tk chgTweak,
      outs = [out32] ∧
      createLabel scanKey 0 = some (r.changeLabel, chgTweak) ∧
      createOutputTweak shared 0 = some tk ∧
      r.scan summary outs =
        some [⟨out32, Secp256k1.natToBe32 ((tk + Secp256k1.beNat chgTweak) % Secp256k1.n), some r.changeLabel⟩] := by
  unfold SilentPaymentsReceiver.init at hinit
  cases hpk_init : parseCompressedPubKey spendPubKey with
  | none => simp [hpk_init, Bind.bind, Option.bind] at hinit
  | some spendPt =>
    cases hcl : createLabel scanKey 0 with
    | none => simp [hpk_init, hcl, Bind.bind, Option.bind] at hinit
    | some cl =>
      rcases cl with ⟨chgLbl, chgTweak⟩
      simp only [hpk_init, hcl, Bind.bind, Option.bind, Option.some.injEq] at hinit
      subst hinit
      have hb := SilentPaymentsReceiver.buildLabeledDestination_spec _ chgLbl dest hchg
      have hscan_dest := hb.2.2.1
      have hlsp := hb.2.2.2.1
      rcases (createLabel_spec scanKey 0 chgLbl chgTweak).mp hcl with ⟨_, chgScalar, _, htb, htw, hser_lbl⟩
      rcases (hashToValidScalar_some_iff chgTweak chgScalar).mp htw with ⟨_, hts_be, _, hts_lt⟩
      rcases (createLabeledSpendPubKey_spec spendPubKey chgLbl dest.spendPubKey).mp hlsp with
        ⟨spendPt2, labelPt, hsp2, hlp_parse, hser_lsp⟩
      have hsp_eq : spendPt2 = spendPt := Option.some.inj (hsp2.symm.trans hpk_init)
      subst spendPt2
      have hlp_eq : labelPt = Secp256k1.scalarMul chgScalar Secp256k1.G := by
        have hp := laws.parseCompressedPubKey_serializeCompressedPoint _ _ (laws.onCurve_scalarMul_G chgScalar) hser_lbl
        rw [hlp_parse] at hp
        exact Option.some.inj hp
      subst labelPt
      rcases (createOutputs_single_spec dest plainKeys taprootKeys smallestOp outs).mp hcreate with
        ⟨sum1, seckeySum, pubkeySum33, ihScalar, scanPt, shared, out32,
         _, hs1, hs2, _, hser_sum, hih, hscan_pt, hshared, hout, rfl⟩
      rcases hsum_match sum1 seckeySum pubkeySum33 ihScalar hs1 hs2 hser_sum hih with ⟨hsum_pt, hsum_ih, hnz⟩
      unfold seckeyToPubKey at hscan_dest
      cases hsk : seckeyToScalar scanKey with
      | none => simp [hsk, Bind.bind, Option.bind] at hscan_dest
      | some bScan =>
        simp only [hsk, Bind.bind, Option.bind] at hscan_dest
        have hnz_b : (bScan * ihScalar) % Secp256k1.n ≠ 0 := hnz bScan hsk
        have hscan_eq : scanPt = Secp256k1.scalarMul bScan Secp256k1.G := by
          have hp := laws.parseCompressedPubKey_serializeCompressedPoint _ _ (laws.onCurve_scalarMul_G bScan) hscan_dest
          rw [hscan_pt] at hp
          exact Option.some.inj hp
        subst scanPt
        have hshared_r : createSharedSecret summary.pubkeySum ((bScan * summary.inputHash) % Secp256k1.n) = some shared := by
          rw [hsum_pt, hsum_ih]
          unfold createSharedSecret at hshared ⊢
          have hmod1 : (seckeySum * ihScalar) % Secp256k1.n % Secp256k1.n = (seckeySum * ihScalar) % Secp256k1.n :=
            Nat.mod_mod _ _
          have hmod2 : (bScan * ihScalar) % Secp256k1.n % Secp256k1.n = (bScan * ihScalar) % Secp256k1.n :=
            Nat.mod_mod _ _
          rw [hmod1] at hshared
          rw [hmod2]
          have hnzb : ((bScan * ihScalar) % Secp256k1.n == 0) = false := by simp [hnz_b]
          simp only [hnzb, Bool.false_eq_true, ↓reduceIte]
          by_cases ha0 : (seckeySum * ihScalar) % Secp256k1.n = 0
          · simp [ha0] at hshared
          · have hab : ((seckeySum * ihScalar) % Secp256k1.n == 0) = false := by simp [ha0]
            simp only [hab, Bool.false_eq_true, ↓reduceIte] at hshared
            have hpt_eq : Secp256k1.scalarMul ((bScan * ihScalar) % Secp256k1.n) (Secp256k1.scalarMul seckeySum Secp256k1.G) =
                Secp256k1.scalarMul ((seckeySum * ihScalar) % Secp256k1.n) (Secp256k1.scalarMul bScan Secp256k1.G) := by
              rw [← hmod2, ← laws.scalarMul_comm_gen ((bScan * ihScalar) % Secp256k1.n) seckeySum,
                  ← hmod1, ← laws.scalarMul_comm_gen ((seckeySum * ihScalar) % Secp256k1.n) bScan]
              congr 1
              rw [Nat.mod_mul_mod, Nat.mod_mul_mod]
              congr 1
              rw [Nat.mul_assoc, Nat.mul_comm ihScalar seckeySum, ← Nat.mul_assoc,
                  Nat.mul_comm bScan seckeySum, Nat.mul_assoc, Nat.mul_comm bScan ihScalar, ← Nat.mul_assoc]
            rw [hpt_eq]
            exact hshared
        unfold createOutputPubKey at hout
        cases htk : createOutputTweak shared 0 with
        | none => simp [htk, Bind.bind, Option.bind] at hout
        | some tk =>
          have hsp_oc : OnCurve spendPt := onCurve_parseCompressedPubKey spendPubKey spendPt hpk_init
          have hlabel_oc : OnCurve (Secp256k1.scalarMul chgScalar Secp256k1.G) :=
            laws.onCurve_scalarMul_G chgScalar
          have htk_oc : OnCurve (Secp256k1.scalarMul tk Secp256k1.G) := laws.onCurve_scalarMul_G tk
          have hlsp_oc : OnCurve (Secp256k1.pointAdd spendPt (Secp256k1.scalarMul chgScalar Secp256k1.G)) :=
            laws.onCurve_pointAdd _ _ hsp_oc hlabel_oc
          have hlsp_parse : parseCompressedPubKey dest.spendPubKey =
              some (Secp256k1.pointAdd spendPt (Secp256k1.scalarMul chgScalar Secp256k1.G)) :=
            laws.parseCompressedPubKey_serializeCompressedPoint _ _ hlsp_oc hser_lsp
          simp only [htk, hlsp_parse, Bind.bind, Option.bind] at hout
          let unlabPt := Secp256k1.pointAdd spendPt (Secp256k1.scalarMul tk Secp256k1.G)
          let labelPt' := Secp256k1.scalarMul chgScalar Secp256k1.G
          have hunlab_oc : OnCurve unlabPt := laws.onCurve_pointAdd _ _ hsp_oc htk_oc
          have houtPt_rearr :
              Secp256k1.pointAdd (Secp256k1.pointAdd spendPt labelPt') (Secp256k1.scalarMul tk Secp256k1.G) =
              Secp256k1.pointAdd unlabPt labelPt' := by
            dsimp only [unlabPt]
            rw [laws.pointAdd_assoc _ _ _ hsp_oc hlabel_oc htk_oc,
                laws.pointAdd_comm labelPt' (Secp256k1.scalarMul tk Secp256k1.G) hlabel_oc htk_oc,
                ← laws.pointAdd_assoc _ _ _ hsp_oc htk_oc hlabel_oc]
          rw [houtPt_rearr] at hout
          have hout_oc : OnCurve (Secp256k1.pointAdd unlabPt labelPt') :=
            laws.onCurve_pointAdd _ _ hunlab_oc hlabel_oc
          rcases laws.liftX_serializeXOnlyPoint _ out32 hout_oc hout with ⟨Q, hlift, hQx, hQcases⟩
          have hQ_oc : OnCurve Q := onCurve_liftX out32 Q hlift
          rcases hunlab_noninf bScan spendPt shared tk hsk hshared_r hpk_init htk with ⟨ux, uy, hunlab_aff⟩
          let unlab32 := Secp256k1.natToBe32 (ux % Secp256k1.p)
          have hunlab_xonly : serializeXOnlyPoint unlabPt = some unlab32 := by
            dsimp only [unlabPt, unlab32]; rw [hunlab_aff]; rfl
          have hne_xonly : out32 ≠ unlab32 :=
            hno_unlabeled_coll bScan spendPt shared tk out32 unlab32 hsk hshared_r hpk_init htk rfl hunlab_xonly
          have hne_xonly_b : (out32 == unlab32) = false := by simp [hne_xonly]
          let normalized := initLabels.foldl (fun acc (l, t) => labelMapInsert acc l t) []
          have hnorm_none : labelMapLookup normalized chgLbl.vch = none :=
            labelMapLookup_foldl_none initLabels [] chgLbl.vch rfl hinit_fresh
          have hlookup_lbl : labelMapLookup (labelMapInsert normalized chgLbl chgTweak) chgLbl.vch =
              some (chgLbl, chgTweak) :=
            labelMapLookup_insert_fresh normalized chgLbl chgTweak hnorm_none
          have hnot_ge_n : ¬(Secp256k1.beNat chgTweak ≥ Secp256k1.n) := by omega
          have hscan_k : scanOutputsForK (labelMapInsert normalized chgLbl chgTweak) unlab32 (pointNeg (.affine ux uy)) tk [(out32, Q)] =
              some (some ⟨out32, Secp256k1.natToBe32 ((tk + Secp256k1.beNat chgTweak) % Secp256k1.n), some chgLbl⟩) := by
            have hpneg : pointNeg (.affine ux uy) = pointNeg unlabPt := congrArg pointNeg hunlab_aff.symm
            rw [hpneg]
            unfold scanOutputsForK
            simp only [hne_xonly_b, Bool.false_eq_true, ↓reduceIte]
            rcases hQcases with hQ_pos | hQ_neg
            · have hcand1 : Secp256k1.pointAdd Q (pointNeg unlabPt) = labelPt' := by
                rw [hQ_pos]
                exact laws.pointAdd_cancel_neg labelPt' unlabPt hlabel_oc hunlab_oc
              rw [hcand1]
              dsimp only [labelPt']
              rw [hser_lbl]
              dsimp only
              rw [hlookup_lbl]
              simp [hnot_ge_n]
            · have hcand2 : Secp256k1.pointAdd (pointNeg Q) (pointNeg unlabPt) = labelPt' := by
                rw [hQ_neg]
                exact laws.pointAdd_cancel_neg labelPt' unlabPt hlabel_oc hunlab_oc
              cases hc1 : serializeCompressedPoint (Secp256k1.pointAdd Q (pointNeg unlabPt)) with
              | none =>
                exfalso
                have hinf : Secp256k1.pointAdd Q (pointNeg unlabPt) = .inf := by
                  cases hadd : Secp256k1.pointAdd Q (pointNeg unlabPt) with
                  | inf => rfl
                  | affine _ _ => rw [hadd] at hc1; simp [serializeCompressedPoint] at hc1
                have hxeq := laws.pointAdd_neg_eq_inf_imp_xonly_eq Q unlabPt hQ_oc hunlab_oc hinf
                rw [hQx, hunlab_xonly] at hxeq
                exact hne_xonly (Option.some.inj hxeq)
              | some cand1Bytes =>
                have hQ_neg' : pointNeg Q = Secp256k1.pointAdd (Secp256k1.pointAdd spendPt (Secp256k1.scalarMul tk Secp256k1.G))
                    (Secp256k1.scalarMul (Secp256k1.beNat (taggedHashLabel scanKey 0)) Secp256k1.G) := by
                  dsimp only [unlabPt, labelPt'] at hQ_neg
                  rw [hts_be, htb] at hQ_neg
                  exact hQ_neg
                have hmiss : labelMapLookup (labelMapInsert normalized chgLbl chgTweak) cand1Bytes = none :=
                  hno_neg_coll bScan spendPt shared tk out32 Q cand1Bytes hsk hshared_r hpk_init htk rfl hlift hQ_neg' hc1
                dsimp only
                rw [hmiss]
                dsimp only
                rw [hcand2]
                dsimp only [labelPt']
                rw [hser_lbl]
                dsimp only
                rw [hlookup_lbl]
                simp [hnot_ge_n]
          refine ⟨out32, shared, tk, chgTweak, rfl, rfl, htk, ?_⟩
          unfold SilentPaymentsReceiver.scan
          simp only [filterValidXOnlyOutputs, hlift, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
            hsk, hpk_init, hshared_r, Bind.bind, Option.bind, List.length_cons, List.length_nil,
            RECIPIENT_GROUP_LIMIT, show min 1 2323 = 1 from rfl]
          unfold scanLoop
          simp only [show (0 : Nat).toUInt32 = 0 from rfl, htk, hunlab_aff, Bind.bind, Option.bind]
          have hunlab_xonly' : serializeXOnlyPoint (.affine ux uy) = some unlab32 := rfl
          rw [hunlab_xonly']
          dsimp only [normalized] at hscan_k
          simp only [hscan_k, scanLoop, List.reverse_cons, List.reverse_nil, List.nil_append]

private theorem scanOutputsForK_no_label_coll_mem
    (labels : List (SilentPaymentsLabel × List UInt8))
    (unlabeledXOnly : List UInt8) (unlabeledNeg : Secp256k1.Point) (tk : Nat)
    (validOutputs : List (List UInt8 × Secp256k1.Point))
    (hmem : ∃ Q, (unlabeledXOnly, Q) ∈ validOutputs)
    (hno_coll : ∀ ox opt, (ox, opt) ∈ validOutputs → ox ≠ unlabeledXOnly →
      (∀ bs, serializeCompressedPoint (Secp256k1.pointAdd opt unlabeledNeg) = some bs →
        labelMapLookup labels bs = none) ∧
      (∀ bs, serializeCompressedPoint (Secp256k1.pointAdd (pointNeg opt) unlabeledNeg) = some bs →
        labelMapLookup labels bs = none)) :
    scanOutputsForK labels unlabeledXOnly unlabeledNeg tk validOutputs =
    some (some ⟨unlabeledXOnly, Secp256k1.natToBe32 tk, none⟩) := by
  induction validOutputs with
  | nil => rcases hmem with ⟨_, hm⟩; nomatch hm
  | cons p rest ih =>
    rcases p with ⟨ox, opt⟩
    unfold scanOutputsForK
    by_cases heq : ox = unlabeledXOnly
    · subst heq; simp
    · have hbf : (ox == unlabeledXOnly) = false := by simp [heq]
      simp only [hbf, Bool.false_eq_true, ↓reduceIte]
      have hmem_rest : ∃ Q, (unlabeledXOnly, Q) ∈ rest := by
        rcases hmem with ⟨Q, hm⟩
        cases hm with
        | head => exact absurd rfl heq
        | tail _ hm' => exact ⟨Q, hm'⟩
      have hno_rest : ∀ ox' opt', (ox', opt') ∈ rest → ox' ≠ unlabeledXOnly →
          (∀ bs, serializeCompressedPoint (Secp256k1.pointAdd opt' unlabeledNeg) = some bs →
            labelMapLookup labels bs = none) ∧
          (∀ bs, serializeCompressedPoint (Secp256k1.pointAdd (pointNeg opt') unlabeledNeg) = some bs →
            labelMapLookup labels bs = none) :=
        fun ox' opt' hm' hne' => hno_coll ox' opt' (List.Mem.tail _ hm') hne'
      have ⟨hnc1, hnc2⟩ := hno_coll ox opt (List.Mem.head _) heq
      cases hc1 : serializeCompressedPoint (Secp256k1.pointAdd opt unlabeledNeg) with
      | none => exact ih hmem_rest hno_rest
      | some bs1 =>
        dsimp only
        rw [hnc1 bs1 hc1]
        dsimp only
        cases hc2 : serializeCompressedPoint (Secp256k1.pointAdd (pointNeg opt) unlabeledNeg) with
        | none => exact ih hmem_rest hno_rest
        | some bs2 =>
          dsimp only
          rw [hnc2 bs2 hc2]
          exact ih hmem_rest hno_rest

private theorem filterValidXOnlyOutputs_all_valid (outs : List (List UInt8))
    (hall : ∀ o ∈ outs, ∃ Q, Secp256k1.liftX o = some Q) :
    (filterValidXOnlyOutputs outs).length = outs.length ∧
    (∀ o ∈ outs, ∃ Q, (o, Q) ∈ filterValidXOnlyOutputs outs) ∧
    (∀ ox Q, (ox, Q) ∈ filterValidXOnlyOutputs outs → ox ∈ outs ∧ Secp256k1.liftX ox = some Q) := by
  induction outs with
  | nil => exact ⟨rfl, (fun _ h => nomatch h), (fun _ _ h => nomatch h)⟩
  | cons x rest ih =>
    rcases hall x (List.Mem.head _) with ⟨Qx, hQx⟩
    obtain ⟨hlen, hmem, hback⟩ := ih (fun o ho => hall o (List.Mem.tail _ ho))
    refine ⟨by simp [filterValidXOnlyOutputs, hQx, hlen], ?_, ?_⟩
    · intro o ho
      simp only [filterValidXOnlyOutputs, hQx]
      cases ho with
      | head => exact ⟨Qx, List.Mem.head _⟩
      | tail _ hm =>
        rcases hmem o hm with ⟨Qo, hQo⟩
        exact ⟨Qo, List.Mem.tail _ hQo⟩
    · intro ox Q hox
      simp only [filterValidXOnlyOutputs, hQx, List.mem_cons, Prod.mk.injEq] at hox
      rcases hox with ⟨rfl, rfl⟩ | htail
      · exact ⟨List.Mem.head _, hQx⟩
      · rcases hback ox Q htail with ⟨hmo, hlo⟩
        exact ⟨List.Mem.tail _ hmo, hlo⟩

theorem createOutputs_scan_multi_unlabeled_recovery
    (laws : Secp256k1ECGroupLaws)
    (r : SilentPaymentsReceiver)
    (dest : SilentPaymentsDestination)
    (m : Nat) (hm_pos : 0 < m)
    (plainKeys taprootKeys : List (List UInt8))
    (smallestOp : OutPoint)
    (summary : PrevoutsSummary)
    (outs : List (List UInt8))
    (hscan_dest : seckeyToPubKey r.scanKey = some dest.scanPubKey)
    (hspend_dest : dest.spendPubKey = r.spendPubKey)
    (hcreate : createOutputs (List.replicate m dest) plainKeys taprootKeys smallestOp = some outs)
    (hsum_match : ∀ sum1 seckeySum pubkeySum33 ihScalar,
      sumPlainSeckeys 0 plainKeys = some sum1 →
      sumTaprootSeckeys sum1 taprootKeys = some seckeySum →
      serializeCompressedPoint (Secp256k1.scalarMul seckeySum Secp256k1.G) = some pubkeySum33 →
      hashToValidScalar (taggedHashInputs smallestOp.serialize pubkeySum33) = some ihScalar →
      summary.pubkeySum = Secp256k1.scalarMul seckeySum Secp256k1.G ∧
      summary.inputHash = ihScalar ∧
      ∀ bScan, seckeyToScalar r.scanKey = some bScan → (bScan * ihScalar) % Secp256k1.n ≠ 0)
    (hno_lbl_coll : ∀ bScan spendPt shared (k : Nat), k < m →
      ∀ tk out_j Q_j,
        seckeyToScalar r.scanKey = some bScan →
        createSharedSecret summary.pubkeySum ((bScan * summary.inputHash) % Secp256k1.n) = some shared →
        parseCompressedPubKey r.spendPubKey = some spendPt →
        createOutputTweak shared k.toUInt32 = some tk →
        out_j ∈ outs →
        Secp256k1.liftX out_j = some Q_j →
        serializeXOnlyPoint (Secp256k1.pointAdd spendPt (Secp256k1.scalarMul tk Secp256k1.G)) ≠ some out_j →
        (∀ bs, serializeCompressedPoint (Secp256k1.pointAdd Q_j
          (pointNeg (Secp256k1.pointAdd spendPt (Secp256k1.scalarMul tk Secp256k1.G)))) = some bs →
          labelMapLookup r.labels bs = none) ∧
        (∀ bs, serializeCompressedPoint (Secp256k1.pointAdd (pointNeg Q_j)
          (pointNeg (Secp256k1.pointAdd spendPt (Secp256k1.scalarMul tk Secp256k1.G)))) = some bs →
          labelMapLookup r.labels bs = none)) :
    ∃ (shared : List UInt8) (recovered : List SilentPaymentsOutput)
      (hlen_out : outs.length = m) (hrec_len : recovered.length = m),
      r.scan summary outs = some recovered ∧
      ∀ (k : Nat) (hk : k < m),
        ∃ tk,
          createOutputTweak shared k.toUInt32 = some tk ∧
          recovered[k]'(hrec_len.symm ▸ hk) = ⟨outs[k]'(hlen_out.symm ▸ hk), Secp256k1.natToBe32 tk, none⟩ := by
  have hsame : ∀ d ∈ List.replicate m dest, d.scanPubKey = dest.scanPubKey := by
    intro d hd; rw [List.mem_replicate] at hd; rw [hd.2]
  obtain ⟨hlen_out, hlim_m, sum1, seckeySum, pubkeySum33, ihScalar, scanPt, shared,
    hs1, hs2, _, hser_sum, hih, hscan_pt, hshared, houts_spec⟩ :=
    createOutputs_same_scan_group_spec dest.scanPubKey (List.replicate m dest)
      plainKeys taprootKeys smallestOp outs hsame hcreate
  rw [List.length_replicate] at hlen_out hlim_m
  rcases hsum_match sum1 seckeySum pubkeySum33 ihScalar hs1 hs2 hser_sum hih with ⟨hsum_pt, hsum_ih, hnz⟩
  unfold seckeyToPubKey at hscan_dest
  cases hsk : seckeyToScalar r.scanKey with
  | none => simp [hsk, Bind.bind, Option.bind] at hscan_dest
  | some bScan =>
    simp only [hsk, Bind.bind, Option.bind] at hscan_dest
    have hnz_b : (bScan * ihScalar) % Secp256k1.n ≠ 0 := hnz bScan hsk
    have hscan_eq : scanPt = Secp256k1.scalarMul bScan Secp256k1.G := by
      have hp := laws.parseCompressedPubKey_serializeCompressedPoint _ _ (laws.onCurve_scalarMul_G bScan) hscan_dest
      rw [hscan_pt] at hp
      exact Option.some.inj hp
    subst scanPt
    have hshared_r : createSharedSecret summary.pubkeySum ((bScan * summary.inputHash) % Secp256k1.n) = some shared := by
      rw [hsum_pt, hsum_ih]
      unfold createSharedSecret at hshared ⊢
      have hmod1 : (seckeySum * ihScalar) % Secp256k1.n % Secp256k1.n = (seckeySum * ihScalar) % Secp256k1.n :=
        Nat.mod_mod _ _
      have hmod2 : (bScan * ihScalar) % Secp256k1.n % Secp256k1.n = (bScan * ihScalar) % Secp256k1.n :=
        Nat.mod_mod _ _
      rw [hmod1] at hshared
      rw [hmod2]
      have hnzb : ((bScan * ihScalar) % Secp256k1.n == 0) = false := by simp [hnz_b]
      simp only [hnzb, Bool.false_eq_true, ↓reduceIte]
      by_cases ha0 : (seckeySum * ihScalar) % Secp256k1.n = 0
      · simp [ha0] at hshared
      · have hab : ((seckeySum * ihScalar) % Secp256k1.n == 0) = false := by simp [ha0]
        simp only [hab, Bool.false_eq_true, ↓reduceIte] at hshared
        have hpt_eq : Secp256k1.scalarMul ((bScan * ihScalar) % Secp256k1.n) (Secp256k1.scalarMul seckeySum Secp256k1.G) =
            Secp256k1.scalarMul ((seckeySum * ihScalar) % Secp256k1.n) (Secp256k1.scalarMul bScan Secp256k1.G) := by
          rw [← hmod2, ← laws.scalarMul_comm_gen ((bScan * ihScalar) % Secp256k1.n) seckeySum,
              ← hmod1, ← laws.scalarMul_comm_gen ((seckeySum * ihScalar) % Secp256k1.n) bScan]
          congr 1
          rw [Nat.mod_mul_mod, Nat.mod_mul_mod]
          congr 1
          rw [Nat.mul_assoc, Nat.mul_comm ihScalar seckeySum, ← Nat.mul_assoc,
              Nat.mul_comm bScan seckeySum, Nat.mul_assoc, Nat.mul_comm bScan ihScalar, ← Nat.mul_assoc]
        rw [hpt_eq]
        exact hshared
    have hsp_ex : ∃ spendPt, parseCompressedPubKey r.spendPubKey = some spendPt := by
      have h0 := houts_spec 0 (by rw [List.length_replicate]; exact hm_pos)
      have h0u : (0 : Nat).toUInt32 = 0 := rfl
      simp only [List.getElem_replicate, hspend_dest, h0u] at h0
      unfold createOutputPubKey at h0
      cases htk0 : createOutputTweak shared 0 with
      | none => simp [htk0, Bind.bind, Option.bind] at h0
      | some _ =>
        cases hsp : parseCompressedPubKey r.spendPubKey with
        | none => simp [htk0, hsp, Bind.bind, Option.bind] at h0
        | some spendPt => exact ⟨spendPt, rfl⟩
    rcases hsp_ex with ⟨spendPt, hsp_r⟩
    have hper_k : ∀ (k : Nat) (hk : k < m),
        ∃ tk ox oy,
          createOutputTweak shared k.toUInt32 = some tk ∧
          Secp256k1.pointAdd spendPt (Secp256k1.scalarMul tk Secp256k1.G) = .affine ox oy ∧
          serializeXOnlyPoint (.affine ox oy) = some (outs[k]'(by omega)) := by
      intro k hk
      have hk' := houts_spec k (by rw [List.length_replicate]; exact hk)
      simp only [List.getElem_replicate, hspend_dest] at hk'
      unfold createOutputPubKey at hk'
      cases htk : createOutputTweak shared k.toUInt32 with
      | none => simp [htk, Bind.bind, Option.bind] at hk'
      | some tk =>
        simp only [htk, hsp_r, Bind.bind, Option.bind] at hk'
        cases hpt : Secp256k1.pointAdd spendPt (Secp256k1.scalarMul tk Secp256k1.G) with
        | inf => rw [hpt] at hk'; simp [serializeXOnlyPoint] at hk'
        | affine ox oy =>
          rw [hpt] at hk'
          exact ⟨tk, ox, oy, rfl, hpt, hk'⟩
    have hall_lift : ∀ o ∈ outs, ∃ Q, Secp256k1.liftX o = some Q := by
      intro o ho
      rw [List.mem_iff_getElem] at ho
      rcases ho with ⟨k, hk, rfl⟩
      rcases hper_k k (by omega) with ⟨tk, ox, oy, _, haff, hser⟩
      have hsp_oc : OnCurve spendPt := onCurve_parseCompressedPubKey r.spendPubKey spendPt hsp_r
      have hoc : OnCurve (.affine ox oy) :=
        haff ▸ laws.onCurve_pointAdd _ _ hsp_oc (laws.onCurve_scalarMul_G tk)
      rcases laws.liftX_serializeXOnlyPoint (.affine ox oy) outs[k] hoc hser with ⟨Q, hQ, _, _⟩
      exact ⟨Q, hQ⟩
    obtain ⟨hfilt_len, hfilt_mem, hfilt_back⟩ := filterValidXOnlyOutputs_all_valid outs hall_lift
    have hfilt_ne : (filterValidXOnlyOutputs outs).isEmpty = false := by
      cases hf : filterValidXOnlyOutputs outs with
      | nil => rw [hf] at hfilt_len; simp at hfilt_len; omega
      | cons _ _ => rfl
    have hloop : ∀ (rem k : Nat) (acc : List SilentPaymentsOutput) (hsum : k + rem = m),
        ∃ (tail : List SilentPaymentsOutput) (htl : tail.length = rem),
          scanLoop r.labels spendPt shared (filterValidXOnlyOutputs outs) k rem acc = some (acc.reverse ++ tail) ∧
          ∀ (j : Nat) (hj : j < rem),
            ∃ tk,
              createOutputTweak shared (k + j).toUInt32 = some tk ∧
              tail[j]'(htl.symm ▸ hj) = ⟨outs[k + j]'(by omega), Secp256k1.natToBe32 tk, none⟩ := by
      intro rem
      induction rem with
      | zero =>
        intro k acc _
        exact ⟨[], rfl, by simp [scanLoop], fun _ hj => absurd hj (Nat.not_lt_zero _)⟩
      | succ rem' ih =>
        intro k acc hsum
        rcases hper_k k (by omega) with ⟨tk, ox, oy, htk, haff, hser⟩
        have hmem_k : ∃ Q, (outs[k]'(by omega), Q) ∈ filterValidXOnlyOutputs outs :=
          hfilt_mem (outs[k]'(by omega)) (List.getElem_mem (by omega))
        have hno_c : ∀ ox' opt', (ox', opt') ∈ filterValidXOnlyOutputs outs →
            ox' ≠ outs[k]'(by omega) →
            (∀ bs, serializeCompressedPoint (Secp256k1.pointAdd opt' (pointNeg (.affine ox oy))) = some bs →
              labelMapLookup r.labels bs = none) ∧
            (∀ bs, serializeCompressedPoint (Secp256k1.pointAdd (pointNeg opt') (pointNeg (.affine ox oy))) = some bs →
              labelMapLookup r.labels bs = none) := by
          intro ox' opt' hmem' hne'
          obtain ⟨hmo', hlo'⟩ := hfilt_back ox' opt' hmem'
          have hser_ne : serializeXOnlyPoint (Secp256k1.pointAdd spendPt (Secp256k1.scalarMul tk Secp256k1.G)) ≠ some ox' := by
            rw [haff, hser]
            intro heq
            exact hne' (Option.some.inj heq).symm
          have hnc := hno_lbl_coll bScan spendPt shared k (by omega) tk ox' opt'
            hsk hshared_r hsp_r htk hmo' hlo' hser_ne
          rw [haff] at hnc
          exact hnc
        have hfound := scanOutputsForK_no_label_coll_mem r.labels (outs[k]'(by omega))
          (pointNeg (.affine ox oy)) tk (filterValidXOnlyOutputs outs) hmem_k hno_c
        let out_k : SilentPaymentsOutput := ⟨outs[k]'(by omega), Secp256k1.natToBe32 tk, none⟩
        obtain ⟨tail_rest, htail_len, hrec, htail_spec⟩ := ih (k + 1) (out_k :: acc) (by omega)
        refine ⟨out_k :: tail_rest, by simp [htail_len], ?_, ?_⟩
        · unfold scanLoop
          simp only [htk, haff, hser, hfound, Bind.bind, Option.bind]
          rw [hrec, List.reverse_cons, List.append_assoc]
          rfl
        · intro j hj
          cases j with
          | zero =>
            simp only [Nat.add_zero, List.getElem_cons_zero]
            exact ⟨tk, htk, rfl⟩
          | succ j' =>
            have hj' : j' < rem' := Nat.lt_of_succ_lt_succ hj
            have hs := htail_spec j' hj'
            simp only [List.getElem_cons_succ, show k + (j' + 1) = k + 1 + j' by omega]
            exact hs
    obtain ⟨recovered, hrec_len, hscan_loop, hrec_spec⟩ := hloop m 0 [] (by omega)
    refine ⟨shared, recovered, hlen_out, hrec_len, ?_, ?_⟩
    · unfold SilentPaymentsReceiver.scan
      have hkmax : min (filterValidXOnlyOutputs outs).length RECIPIENT_GROUP_LIMIT = m := by
        rw [hfilt_len, hlen_out]
        exact Nat.min_eq_left hlim_m
      simp only [hfilt_ne, Bool.false_eq_true, ↓reduceIte, hsk, hsp_r, hshared_r,
        hkmax, Bind.bind, Option.bind]
      simpa using hscan_loop
    · intro k hk
      have hs := hrec_spec k hk
      simpa only [Nat.zero_add] using hs

theorem createOutputs_scan_init_multi_unlabeled_recovery
    (laws : Secp256k1ECGroupLaws)
    (scanKey spendPubKey : List UInt8)
    (initLabels : List (SilentPaymentsLabel × List UInt8))
    (r : SilentPaymentsReceiver)
    (dest : SilentPaymentsDestination)
    (m : Nat) (hm_pos : 0 < m)
    (plainKeys taprootKeys : List (List UInt8))
    (smallestOp : OutPoint)
    (summary : PrevoutsSummary)
    (outs : List (List UInt8))
    (hinit : SilentPaymentsReceiver.init scanKey spendPubKey initLabels = some r)
    (hscan_dest : seckeyToPubKey scanKey = some dest.scanPubKey)
    (hspend_dest : dest.spendPubKey = spendPubKey)
    (hcreate : createOutputs (List.replicate m dest) plainKeys taprootKeys smallestOp = some outs)
    (hsum_match : ∀ sum1 seckeySum pubkeySum33 ihScalar,
      sumPlainSeckeys 0 plainKeys = some sum1 →
      sumTaprootSeckeys sum1 taprootKeys = some seckeySum →
      serializeCompressedPoint (Secp256k1.scalarMul seckeySum Secp256k1.G) = some pubkeySum33 →
      hashToValidScalar (taggedHashInputs smallestOp.serialize pubkeySum33) = some ihScalar →
      summary.pubkeySum = Secp256k1.scalarMul seckeySum Secp256k1.G ∧
      summary.inputHash = ihScalar ∧
      ∀ bScan, seckeyToScalar scanKey = some bScan → (bScan * ihScalar) % Secp256k1.n ≠ 0)
    (hno_lbl_coll : ∀ bScan spendPt shared (k : Nat), k < m →
      ∀ tk out_j Q_j,
        seckeyToScalar scanKey = some bScan →
        createSharedSecret summary.pubkeySum ((bScan * summary.inputHash) % Secp256k1.n) = some shared →
        parseCompressedPubKey spendPubKey = some spendPt →
        createOutputTweak shared k.toUInt32 = some tk →
        out_j ∈ outs →
        Secp256k1.liftX out_j = some Q_j →
        serializeXOnlyPoint (Secp256k1.pointAdd spendPt (Secp256k1.scalarMul tk Secp256k1.G)) ≠ some out_j →
        (∀ bs, serializeCompressedPoint (Secp256k1.pointAdd Q_j
          (pointNeg (Secp256k1.pointAdd spendPt (Secp256k1.scalarMul tk Secp256k1.G)))) = some bs →
          labelMapLookup r.labels bs = none) ∧
        (∀ bs, serializeCompressedPoint (Secp256k1.pointAdd (pointNeg Q_j)
          (pointNeg (Secp256k1.pointAdd spendPt (Secp256k1.scalarMul tk Secp256k1.G)))) = some bs →
          labelMapLookup r.labels bs = none)) :
    ∃ (shared : List UInt8) (recovered : List SilentPaymentsOutput)
      (hlen_out : outs.length = m) (hrec_len : recovered.length = m),
      r.scan summary outs = some recovered ∧
      ∀ (k : Nat) (hk : k < m),
        ∃ tk,
          createOutputTweak shared k.toUInt32 = some tk ∧
          recovered[k]'(hrec_len.symm ▸ hk) = ⟨outs[k]'(hlen_out.symm ▸ hk), Secp256k1.natToBe32 tk, none⟩ := by
  have hkeys : r.scanKey = scanKey ∧ r.spendPubKey = spendPubKey := by
    unfold SilentPaymentsReceiver.init at hinit
    cases hpk : parseCompressedPubKey spendPubKey with
    | none => simp [hpk, Bind.bind, Option.bind] at hinit
    | some _ =>
      cases hcl : createLabel scanKey 0 with
      | none => simp [hpk, hcl, Bind.bind, Option.bind] at hinit
      | some cl =>
        simp only [hpk, hcl, Bind.bind, Option.bind, Option.some.injEq] at hinit
        subst hinit
        exact ⟨rfl, rfl⟩
  rw [← hkeys.1] at hscan_dest hsum_match hno_lbl_coll
  rw [← hkeys.2] at hspend_dest hno_lbl_coll
  exact createOutputs_scan_multi_unlabeled_recovery laws r dest m hm_pos plainKeys taprootKeys
    smallestOp summary outs hscan_dest hspend_dest hcreate hsum_match hno_lbl_coll

theorem SilentPaymentsReceiver.scan_empty_outputs
    (r : SilentPaymentsReceiver) (summary : PrevoutsSummary) :
    r.scan summary [] = some [] := by
  simp [SilentPaymentsReceiver.scan, filterValidXOnlyOutputs]

theorem SilentPaymentsReceiver.scan_all_invalid_outputs
    (r : SilentPaymentsReceiver) (summary : PrevoutsSummary) (outs : List (List UInt8))
    (hall : ∀ o ∈ outs, Secp256k1.liftX o = none) :
    r.scan summary outs = some [] := by
  have hf : filterValidXOnlyOutputs outs = [] := by
    induction outs with
    | nil => rfl
    | cons o rest ih =>
      simp only [filterValidXOnlyOutputs, hall o (by simp)]
      exact ih (fun x hx => hall x (by simp [hx]))
  simp [SilentPaymentsReceiver.scan, hf]

theorem outpoint_isNull_true :
    (OutPoint.mk (List.replicate 32 0) 0xffffffff).isNull = true := by
  decide

theorem constants_match_bip352 :
    RECIPIENT_GROUP_LIMIT = 2323 ∧
    SILENT_PAYMENTS_V0_DATA_SIZE = 66 ∧
    COMPRESSED_PUBKEY_SIZE = 33 ∧
    XONLY_PUBKEY_SIZE = 32 ∧
    MAX_SILENT_PAYMENTS_VERSION = 30 ∧
    NUMS_H.length = 32 := by
  decide

theorem zmodNGroup_ecdh_witness (inputHash aSum bScan : Nat) :
    SecpGroup.zmodNGroup.smul ((aSum * inputHash) % Secp256k1.n)
      (SecpGroup.zmodNGroup.smul bScan SecpGroup.zmodNGroup.gen) =
    SecpGroup.zmodNGroup.smul ((bScan * inputHash) % Secp256k1.n)
      (SecpGroup.zmodNGroup.smul aSum SecpGroup.zmodNGroup.gen) :=
  SecpGroup.ecdh_shared_secret_symmetry SecpGroup.zmodNGroup inputHash aSum bScan

end Bip352
