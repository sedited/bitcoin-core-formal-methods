import Ser.Der
import Sign.SigSign
import Top.Parse

namespace Ser

open Field Scalar Top Spec Group Sign WeierstrassCurve.Affine

def ser33 : Pt 7 → List UInt8
  | .some x y _ => (if y.val % 2 = 0 then 2 else 3) :: be32 x.val
  | .zero => []

def ser65 : Pt 7 → List UInt8
  | .some x y _ => 4 :: (be32 x.val ++ be32 y.val)
  | .zero => []

def evenPt : Pt 7 → Pt 7
  | .some x y h => if y.val % 2 = 0 then .some x y h else -(.some x y h)
  | .zero => 0

def yPar : Pt 7 → ℕ
  | .some _ y _ => y.val % 2
  | .zero => 0

theorem liftXo_pt (x y : F) (h : (Eb 7).toAffine.Nonsingular x y) (b : Bool) (hy : y.val % 2 = b.toNat) :
    liftXo x.val b = some (.some x y h) := by
  have hc : y ^ 2 = x ^ 3 + 7 := (equation_iff 7 x y).mp h.1
  have hy0 := y_ne_zero x y hc
  unfold liftXo
  rw [ite_eq_left (ZMod.val_lt x)]
  simp only [ZMod.natCast_zmod_val]
  have hroot : (((x ^ 3 + 7) ^ ((p + 1) / 4)) ^ 2 = x ^ 3 + 7) := by
    rw [← hc]; exact sqrt_pow y hy0
  rw [dite_eq_left_of_eq_true (eq_true hroot)]
  have hcases := sq_eq_cases ((x ^ 3 + 7) ^ ((p + 1) / 4)) y (by rw [hroot, hc])
  have hb : b.toNat < 2 := by cases b <;> decide
  have hy' : (if ((x ^ 3 + 7) ^ ((p + 1) / 4)).val % 2 = b.toNat then (x ^ 3 + 7) ^ ((p + 1) / 4)
      else -(x ^ 3 + 7) ^ ((p + 1) / 4)) = y := by
    rcases hcases with e | e
    · rw [e, ite_eq_left hy]
    · rw [e, ite_eq_right (by rw [Sign.neg_val_parity y hy0]; omega), neg_neg]
  simp only [hy']
  rw [ite_eq_left hy]
  rfl

theorem parse33_roundtrip (P : Pt 7) (hP : P ≠ 0) : pubkeyParse (ser33 P) = some P := by
  match P, hP with
  | .zero, h => exact absurd rfl h
  | .some x y h, _ =>
    have hl : (be32 x.val).length = 32 := be32_len _
    simp only [ser33]
    by_cases hy : y.val % 2 = 0
    · rw [ite_eq_left hy]
      simp only [pubkeyParse, hl, beNat_be32 _ (F_lt x)]
      exact liftXo_pt x y h _ (by simpa using hy)
    · rw [ite_eq_right hy]
      simp only [pubkeyParse, hl, beNat_be32 _ (F_lt x)]
      exact liftXo_pt x y h _ (by simp; omega)

theorem parse65_roundtrip (P : Pt 7) (hP : P ≠ 0) : pubkeyParse (ser65 P) = some P := by
  match P, hP with
  | .zero, h => exact absurd rfl h
  | .some x y h, _ =>
    have hl : (be32 x.val ++ be32 y.val).length = 64 := by simp [be32_len]
    have hc : y ^ 2 = x ^ 3 + 7 := (equation_iff 7 x y).mp h.1
    simp only [ser65, pubkeyParse, hl, List.take_left' (be32_len _), List.drop_left' (be32_len _),
      beNat_be32 _ (F_lt x), beNat_be32 _ (F_lt y), ZMod.val_lt, ZMod.natCast_zmod_val]
    rw [dite_eq_left_of_eq_true (eq_true hc)]
    rfl

theorem norm_coords (chk : Bool) (g : Ge) (hg : GeOK g) (hon : GeOn 7 g) (x y : F)
    (h : (Eb 7).toAffine.Nonsingular x y) (e : toPt 7 g = .some x y h) :
    ∃ gx gy, fe_normalize_var chk g.x = some gx ∧ fe_normalize_var chk g.y = some gy ∧ Valid gx ∧ Valid gy ∧
      gx.magnitude = 1 ∧ gy.magnitude = 1 ∧ gx.normalized = 1 ∧ gy.normalized = 1 ∧ toF gx = x ∧ toF gy = y ∧
      g.infinity = 0 := by
  obtain ⟨gi, hx, hy⟩ := pt_coords g hon x y h e
  obtain ⟨gx, e1, v1, m1, n1, f1, -⟩ := fe_normalize_var_F chk g.x hg.x
  obtain ⟨gy, e2, v2, m2, n2, f2, -⟩ := fe_normalize_var_F chk g.y hg.y
  exact ⟨gx, gy, e1, e2, v1, v2, m1, m2, n1, n2, f1.trans hx, f2.trans hy, gi⟩

theorem ge_serialize33_spec (chk : Bool) (g : Ge) (hg : GeOK g) (hon : GeOn 7 g) (P : Pt 7) (hP : P ≠ 0)
    (e : toPt 7 g = P) : ge_serialize33 chk g = some (ser33 P) := by
  match P, hP, e with
  | .zero, h, _ => exact absurd rfl h
  | .some x y h, _, e =>
    obtain ⟨gx, gy, e1, e2, v1, v2, m1, m2, n1, n2, f1, f2, gi⟩ := norm_coords chk g hg hon x y h e
    obtain ⟨o, eo, vo⟩ := fe_is_odd_F chk gy v2 n2
    obtain ⟨b, eb, bl, bv⟩ := fe_get_b32_F chk gx v1 n1
    have hok : GeOK ⟨gx, gy, g.infinity⟩ := ⟨v1, v2, by rw [m1]; decide, by rw [m2]; decide, Or.inl gi⟩
    unfold ge_serialize33
    rw [ge_verify_ok chk g hg, obind, vbind _ (by simp [gi]), e1, obind, e2, obind, eo, obind, eb, obind,
      ge_verify_ok chk _ hok, obind, ← be32_bval b bl, bv, f1]
    rw [f2] at vo
    simp only [ser33]
    by_cases hy : y.val % 2 = 0
    · have : (o != 0) = false := by
        have : o = 0 := UInt64.toNat_inj.mp (by rw [vo, hy]; rfl)
        simp [this]
      rw [this, ite_eq_left hy]
      rfl
    · have : (o != 0) = true := by
        have : o ≠ 0 := fun h0 => hy (by rw [← vo, h0]; rfl)
        simpa using this
      rw [this, ite_eq_right hy]
      rfl

theorem ge_serialize65_spec (chk : Bool) (g : Ge) (hg : GeOK g) (hon : GeOn 7 g) (P : Pt 7) (hP : P ≠ 0)
    (e : toPt 7 g = P) : ge_serialize65 chk g = some (ser65 P) := by
  match P, hP, e with
  | .zero, h, _ => exact absurd rfl h
  | .some x y h, _, e =>
    obtain ⟨gx, gy, e1, e2, v1, v2, m1, m2, n1, n2, f1, f2, gi⟩ := norm_coords chk g hg hon x y h e
    obtain ⟨bx, ebx, bxl, bxv⟩ := fe_get_b32_F chk gx v1 n1
    obtain ⟨by_, eby, byl, byv⟩ := fe_get_b32_F chk gy v2 n2
    have hok : GeOK ⟨gx, gy, g.infinity⟩ := ⟨v1, v2, by rw [m1]; decide, by rw [m2]; decide, Or.inl gi⟩
    unfold ge_serialize65
    rw [ge_verify_ok chk g hg, obind, vbind _ (by simp [gi]), e1, obind, e2, obind, ebx, obind, eby, obind,
      ge_verify_ok chk _ hok, obind, ← be32_bval bx bxl, ← be32_bval by_ byl, bxv, byv, f1, f2]
    rfl

theorem ec_pubkey_serialize_spec (chk : Bool) (P : Pt 7) (hP : P ≠ 0) (compressed : Bool) (outlen : ℕ)
    (ho : (if compressed then 33 else 65) ≤ outlen) :
    ec_pubkey_serialize chk outlen (ptBytes P) compressed =
      some (if compressed then (1, 33, ser33 P) else (1, 65, ser65 P)) := by
  obtain ⟨g, eg, hg, gi, gon, gp, -, -⟩ := pubkey_load_spec chk P hP
  unfold ec_pubkey_serialize
  rw [ite_eq_right (by omega), eg, obind]
  cases compressed
  · simp only [Bool.false_eq_true, ite_false]
    rw [ge_serialize65_spec chk g hg gon P hP gp]
    rfl
  · simp only [ite_true]
    rw [ge_serialize33_spec chk g hg gon P hP gp]
    rfl

theorem memcmp_self : ∀ a : List UInt8, memcmp_var a a = 0
  | [] => rfl
  | x :: xs => by
    simp only [memcmp_var, sub_self, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    exact memcmp_self xs

theorem ser33_len (P : Pt 7) (hP : P ≠ 0) : (ser33 P).length = 33 := by
  match P, hP with
  | .zero, h => exact absurd rfl h
  | .some x y _, _ => simp [ser33, be32_len]

theorem ser33_inj {P Q : Pt 7} (hP : P ≠ 0) (hQ : Q ≠ 0) (h : ser33 P = ser33 Q) : P = Q := by
  have hp := congrArg pubkeyParse h
  rw [parse33_roundtrip P hP, parse33_roundtrip Q hQ] at hp
  exact Option.some.inj hp

theorem memcmp_var_antisymm : ∀ a b : List UInt8, a.length = b.length →
    memcmp_var a b = -memcmp_var b a
  | [], [], _ => rfl
  | x :: xs, y :: ys, hlen => by
    have htl : xs.length = ys.length := Nat.succ.inj hlen
    simp only [memcmp_var]
    by_cases hxy : (x.toNat : Int) - y.toNat = 0
    · have hyx : (y.toNat : Int) - x.toNat = 0 := by omega
      simp only [hxy, hyx, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      exact memcmp_var_antisymm xs ys htl
    · have hyx : (y.toNat : Int) - x.toNat ≠ 0 := by omega
      have h1 : (((x.toNat : Int) - y.toNat) != 0) = true := by simp [hxy]
      have h2 : (((y.toNat : Int) - x.toNat) != 0) = true := by simp [hyx]
      simp only [h1, h2, ↓reduceIte]
      omega
  | [], _ :: _, hlen => by simp at hlen
  | _ :: _, [], hlen => by simp at hlen

theorem memcmp_var_eq_zero_iff : ∀ a b : List UInt8, a.length = b.length →
    (memcmp_var a b = 0 ↔ a = b)
  | [], [], _ => by simp [memcmp_var]
  | x :: xs, y :: ys, hlen => by
    have htl : xs.length = ys.length := Nat.succ.inj hlen
    simp only [memcmp_var]
    by_cases hxy : x = y
    · subst hxy
      simp only [sub_self, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, List.cons.injEq, true_and]
      exact memcmp_var_eq_zero_iff xs ys htl
    · have hne : (x.toNat : Int) - y.toNat ≠ 0 := by
        intro h0
        apply hxy
        exact UInt8.toNat_inj.mp (by omega)
      have hb : (((x.toNat : Int) - y.toNat) != 0) = true := by simp [hne]
      simp only [hb, ↓reduceIte]
      constructor
      · intro h0; exact absurd h0 hne
      · intro heq; exact absurd (List.cons.inj heq).1 hxy
  | [], _ :: _, hlen => by simp at hlen
  | _ :: _, [], hlen => by simp at hlen

theorem memcmp_var_lt_iff_lex : ∀ a b : List UInt8, a.length = b.length →
    (memcmp_var a b < 0 ↔ List.Lex (· < ·) a b)
  | [], [], _ => by
    simp only [memcmp_var]
    constructor
    · intro h; omega
    · intro h; cases h
  | x :: xs, y :: ys, hlen => by
    have htl : xs.length = ys.length := Nat.succ.inj hlen
    simp only [memcmp_var]
    by_cases hxy : x = y
    · subst hxy
      simp only [sub_self, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      rw [memcmp_var_lt_iff_lex xs ys htl]
      constructor
      · exact List.Lex.cons
      · intro h
        cases h with
        | rel hlt => exact absurd (UInt8.lt_iff_toNat_lt.mp hlt) (Nat.lt_irrefl x.toNat)
        | cons hrest => exact hrest
    · have hne : (x.toNat : Int) - y.toNat ≠ 0 := by
        intro h0
        apply hxy
        exact UInt8.toNat_inj.mp (by omega)
      have hb : (((x.toNat : Int) - y.toNat) != 0) = true := by simp [hne]
      simp only [hb, ↓reduceIte]
      constructor
      · intro hlt
        apply List.Lex.rel
        exact UInt8.lt_iff_toNat_lt.mpr (by omega)
      · intro hlex
        cases hlex with
        | rel hlt =>
          have := UInt8.lt_iff_toNat_lt.mp hlt
          omega
        | cons _ => exact absurd rfl hxy
  | [], _ :: _, hlen => by simp at hlen
  | _ :: _, [], hlen => by simp at hlen

theorem memcmp_var_gt_iff_lex (a b : List UInt8) (hlen : a.length = b.length) :
    0 < memcmp_var a b ↔ List.Lex (· < ·) b a := by
  rw [← memcmp_var_lt_iff_lex b a hlen.symm, memcmp_var_antisymm b a hlen.symm]
  omega

theorem memcmp_var_trans_lt : ∀ a b c : List UInt8,
    a.length = b.length → b.length = c.length →
    memcmp_var a b < 0 → memcmp_var b c < 0 → memcmp_var a c < 0
  | [], [], [], _, _, h1, _ => by simp [memcmp_var] at h1
  | x :: xs, y :: ys, z :: zs, h1, h2, hlt1, hlt2 => by
    have ht1 : xs.length = ys.length := Nat.succ.inj h1
    have ht2 : ys.length = zs.length := Nat.succ.inj h2
    simp only [memcmp_var] at hlt1 hlt2 ⊢
    by_cases hxy : (x.toNat : Int) - y.toNat = 0
    · have hx_eq_y : x.toNat = y.toNat := by omega
      simp only [hxy, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hlt1
      by_cases hyz : (y.toNat : Int) - z.toNat = 0
      · have hxz : (x.toNat : Int) - z.toNat = 0 := by omega
        simp only [hyz, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hlt2
        simp only [hxz, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
        exact memcmp_var_trans_lt xs ys zs ht1 ht2 hlt1 hlt2
      · have hbyz : (((y.toNat : Int) - z.toNat) != 0) = true := by simp [hyz]
        simp only [hbyz, ↓reduceIte] at hlt2
        have hxz : (x.toNat : Int) - z.toNat ≠ 0 := by omega
        have hbxz : (((x.toNat : Int) - z.toNat) != 0) = true := by simp [hxz]
        simp only [hbxz, ↓reduceIte]
        omega
    · have hbxy : (((x.toNat : Int) - y.toNat) != 0) = true := by simp [hxy]
      simp only [hbxy, ↓reduceIte] at hlt1
      by_cases hyz : (y.toNat : Int) - z.toNat = 0
      · have hxz : (x.toNat : Int) - z.toNat ≠ 0 := by omega
        have hbxz : (((x.toNat : Int) - z.toNat) != 0) = true := by simp [hxz]
        simp only [hbxz, ↓reduceIte]
        omega
      · have hbyz : (((y.toNat : Int) - z.toNat) != 0) = true := by simp [hyz]
        simp only [hbyz, ↓reduceIte] at hlt2
        have hxz : (x.toNat : Int) - z.toNat ≠ 0 := by omega
        have hbxz : (((x.toNat : Int) - z.toNat) != 0) = true := by simp [hxz]
        simp only [hbxz, ↓reduceIte]
        omega
  | [], _ :: _, _, h1, _, _, _ => by simp at h1
  | _ :: _, [], _, h1, _, _, _ => by simp at h1
  | _ :: _, _ :: _, [], _, h2, _, _ => by simp at h2

private theorem beNat_foldl_shift (l : List UInt8) :
    ∀ acc : ℕ, l.foldl (fun a x => 256 * a + x.toNat) acc = acc * 256 ^ l.length + beNat l := by
  induction l with
  | nil => intro acc; simp [beNat]
  | cons x xs ih =>
    intro acc
    simp only [List.foldl_cons, beNat, List.length_cons, mul_zero, zero_add]
    rw [ih (256 * acc + x.toNat), ih x.toNat]
    have hpow : 256 ^ (xs.length + 1) = 256 * 256 ^ xs.length := by rw [pow_succ, mul_comm]
    rw [hpow]
    ring

private theorem beNat_cons (x : UInt8) (xs : List UInt8) :
    beNat (x :: xs) = x.toNat * 256 ^ xs.length + beNat xs := by
  unfold beNat
  simp only [List.foldl_cons, mul_zero, zero_add]
  exact beNat_foldl_shift xs x.toNat

private theorem beNat_lt_pow : ∀ l : List UInt8, beNat l < 256 ^ l.length
  | [] => by simp [beNat]
  | x :: xs => by
    rw [beNat_cons, List.length_cons, pow_succ]
    have hx : x.toNat < 256 := x.toNat_lt
    have hxs : beNat xs < 256 ^ xs.length := beNat_lt_pow xs
    have hp : 0 < 256 ^ xs.length := Nat.pos_of_ne_zero (by positivity)
    nlinarith

theorem memcmp_var_lt_iff_beNat : ∀ a b : List UInt8, a.length = b.length →
    (memcmp_var a b < 0 ↔ beNat a < beNat b)
  | [], [], _ => by simp [memcmp_var, beNat]
  | x :: xs, y :: ys, hlen => by
    have htl : xs.length = ys.length := Nat.succ.inj hlen
    simp only [memcmp_var]
    rw [beNat_cons, beNat_cons, htl]
    have hxs := beNat_lt_pow xs
    have hys := beNat_lt_pow ys
    rw [htl] at hxs
    by_cases hxy : (x.toNat : Int) - y.toNat = 0
    · have hx_eq_y : x.toNat = y.toNat := by omega
      simp only [hx_eq_y, sub_self, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      rw [memcmp_var_lt_iff_beNat xs ys htl]
      omega
    · have hb : (((x.toNat : Int) - y.toNat) != 0) = true := by simp [hxy]
      simp only [hb, ↓reduceIte]
      have hp : 0 < 256 ^ ys.length := Nat.pos_of_ne_zero (by positivity)
      constructor
      · intro hlt
        have hlt' : x.toNat + 1 ≤ y.toNat := by omega
        have hmul : (x.toNat + 1) * 256 ^ ys.length ≤ y.toNat * 256 ^ ys.length :=
          Nat.mul_le_mul_right _ hlt'
        nlinarith
      · intro hlt
        by_contra hge
        have hgt' : y.toNat + 1 ≤ x.toNat := by omega
        have hmul : (y.toNat + 1) * 256 ^ ys.length ≤ x.toNat * 256 ^ ys.length :=
          Nat.mul_le_mul_right _ hgt'
        nlinarith
  | [], _ :: _, hlen => by simp at hlen
  | _ :: _, [], hlen => by simp at hlen

theorem ec_pubkey_cmp_spec (chk : Bool) (P Q : Pt 7) (hP : P ≠ 0) (hQ : Q ≠ 0) :
    ec_pubkey_cmp chk (ptBytes P) (ptBytes Q) = some (memcmp_var (ser33 P) (ser33 Q)) := by
  unfold ec_pubkey_cmp
  rw [ec_pubkey_serialize_spec chk P hP true 33 (le_refl _), obind]
  simp only [ite_true]
  rw [ec_pubkey_serialize_spec chk Q hQ true 33 (le_refl _), obind]
  rfl

theorem ec_pubkey_cmp_self (chk : Bool) (P : Pt 7) (hP : P ≠ 0) :
    ec_pubkey_cmp chk (ptBytes P) (ptBytes P) = some 0 := by
  rw [ec_pubkey_cmp_spec chk P P hP hP, memcmp_self]

theorem ec_pubkey_cmp_eq_zero_iff (chk : Bool) (P Q : Pt 7) (hP : P ≠ 0) (hQ : Q ≠ 0) :
    ec_pubkey_cmp chk (ptBytes P) (ptBytes Q) = some 0 ↔ P = Q := by
  rw [ec_pubkey_cmp_spec chk P Q hP hQ, Option.some.injEq,
    memcmp_var_eq_zero_iff (ser33 P) (ser33 Q) ((ser33_len P hP).trans (ser33_len Q hQ).symm)]
  exact ⟨ser33_inj hP hQ, fun h => by rw [h]⟩

theorem ec_pubkey_cmp_ne_zero (chk : Bool) (P Q : Pt 7) (hP : P ≠ 0) (hQ : Q ≠ 0) (hne : P ≠ Q) :
    ∃ c, ec_pubkey_cmp chk (ptBytes P) (ptBytes Q) = some c ∧ c ≠ 0 := by
  refine ⟨memcmp_var (ser33 P) (ser33 Q), ec_pubkey_cmp_spec chk P Q hP hQ, ?_⟩
  intro h0
  exact hne ((ec_pubkey_cmp_eq_zero_iff chk P Q hP hQ).mp (by rw [ec_pubkey_cmp_spec chk P Q hP hQ, h0]))

theorem ec_pubkey_cmp_antisymm (chk : Bool) (P Q : Pt 7) (hP : P ≠ 0) (hQ : Q ≠ 0) :
    ∃ c, ec_pubkey_cmp chk (ptBytes P) (ptBytes Q) = some c ∧
      ec_pubkey_cmp chk (ptBytes Q) (ptBytes P) = some (-c) := by
  refine ⟨memcmp_var (ser33 P) (ser33 Q), ec_pubkey_cmp_spec chk P Q hP hQ, ?_⟩
  rw [ec_pubkey_cmp_spec chk Q P hQ hP,
    memcmp_var_antisymm (ser33 Q) (ser33 P) ((ser33_len Q hQ).trans (ser33_len P hP).symm)]

theorem ec_pubkey_cmp_trans (chk : Bool) (P Q R : Pt 7) (hP : P ≠ 0) (hQ : Q ≠ 0) (hR : R ≠ 0)
    (c1 c2 : Int)
    (h1 : ec_pubkey_cmp chk (ptBytes P) (ptBytes Q) = some c1) (hc1 : c1 < 0)
    (h2 : ec_pubkey_cmp chk (ptBytes Q) (ptBytes R) = some c2) (hc2 : c2 < 0) :
    ∃ c3, ec_pubkey_cmp chk (ptBytes P) (ptBytes R) = some c3 ∧ c3 < 0 := by
  rw [ec_pubkey_cmp_spec chk P Q hP hQ, Option.some.injEq] at h1
  rw [ec_pubkey_cmp_spec chk Q R hQ hR, Option.some.injEq] at h2
  subst h1; subst h2
  exact ⟨memcmp_var (ser33 P) (ser33 R), ec_pubkey_cmp_spec chk P R hP hR,
    memcmp_var_trans_lt (ser33 P) (ser33 Q) (ser33 R)
      ((ser33_len P hP).trans (ser33_len Q hQ).symm)
      ((ser33_len Q hQ).trans (ser33_len R hR).symm) hc1 hc2⟩

theorem ec_pubkey_cmp_trichotomy (chk : Bool) (P Q : Pt 7) (hP : P ≠ 0) (hQ : Q ≠ 0) :
    ∃ c, ec_pubkey_cmp chk (ptBytes P) (ptBytes Q) = some c ∧
      (c < 0 ↔ List.Lex (· < ·) (ser33 P) (ser33 Q)) ∧
      (c = 0 ↔ P = Q) ∧
      (0 < c ↔ List.Lex (· < ·) (ser33 Q) (ser33 P)) := by
  have hlen : (ser33 P).length = (ser33 Q).length := (ser33_len P hP).trans (ser33_len Q hQ).symm
  refine ⟨memcmp_var (ser33 P) (ser33 Q), ec_pubkey_cmp_spec chk P Q hP hQ,
    memcmp_var_lt_iff_lex (ser33 P) (ser33 Q) hlen, ?_,
    memcmp_var_gt_iff_lex (ser33 P) (ser33 Q) hlen⟩
  rw [memcmp_var_eq_zero_iff (ser33 P) (ser33 Q) hlen]
  exact ⟨ser33_inj hP hQ, fun h => by rw [h]⟩

theorem ec_pubkey_cmp_lt_iff_coords (chk : Bool) (x1 y1 x2 y2 : F)
    (h1 : (Eb 7).toAffine.Nonsingular x1 y1) (h2 : (Eb 7).toAffine.Nonsingular x2 y2) :
    (∃ c, ec_pubkey_cmp chk (ptBytes (.some x1 y1 h1)) (ptBytes (.some x2 y2 h2)) = some c ∧ c < 0) ↔
      (y1.val % 2 < y2.val % 2 ∨ (y1.val % 2 = y2.val % 2 ∧ x1.val < x2.val)) := by
  have hP : (WeierstrassCurve.Affine.Point.some x1 y1 h1 : Pt 7) ≠ 0 :=
    WeierstrassCurve.Affine.Point.some_ne_zero h1
  have hQ : (WeierstrassCurve.Affine.Point.some x2 y2 h2 : Pt 7) ≠ 0 :=
    WeierstrassCurve.Affine.Point.some_ne_zero h2
  rw [ec_pubkey_cmp_spec chk _ _ hP hQ]
  simp only [Option.some.injEq, exists_eq_left']
  simp only [ser33, memcmp_var]
  have hlen : (be32 x1.val).length = (be32 x2.val).length := by simp [be32_len]
  have hbe : memcmp_var (be32 x1.val) (be32 x2.val) < 0 ↔ x1.val < x2.val := by
    rw [memcmp_var_lt_iff_beNat _ _ hlen, beNat_be32 _ (F_lt x1), beNat_be32 _ (F_lt x2)]
  by_cases hy1 : y1.val % 2 = 0 <;> by_cases hy2 : y2.val % 2 = 0
  · simp only [hy1, hy2, ↓reduceIte, sub_self, bne_self_eq_false, Bool.false_eq_true, lt_irrefl, false_or, true_and]
    exact hbe
  · have hy2' : y2.val % 2 = 1 := by omega
    simp only [hy1, hy2', show (1 : ℕ) ≠ 0 by decide, ↓reduceIte]
    have h23 : (((2 : UInt8).toNat : Int) - (3 : UInt8).toNat != 0) = true := by decide
    simp only [h23, ↓reduceIte]
    simp
  · have hy1' : y1.val % 2 = 1 := by omega
    simp only [hy2, hy1', show (1 : ℕ) ≠ 0 by decide, ↓reduceIte]
    have h32 : (((3 : UInt8).toNat : Int) - (2 : UInt8).toNat != 0) = true := by decide
    simp only [h32, ↓reduceIte]
    simp
  · have hy1' : y1.val % 2 = 1 := by omega
    have hy2' : y2.val % 2 = 1 := by omega
    simp only [hy1', hy2', show (1 : ℕ) ≠ 0 by decide, ↓reduceIte, sub_self, bne_self_eq_false,
      Bool.false_eq_true, lt_irrefl, false_or, true_and]
    exact hbe

theorem ec_pubkey_serialize_invalid (chk : Bool) (outlen : Nat) (pk : List UInt8) (comp : Bool)
    (h : pubkey_load chk pk = none) :
    ec_pubkey_serialize chk outlen pk comp = none := by
  unfold ec_pubkey_serialize
  by_cases hlt : outlen < (if comp then 33 else 65)
  · simp [hlt]
  · simp [hlt, h]

theorem ec_pubkey_cmp_invalid_left (chk : Bool) (pk0 pk1 : List UInt8)
    (h : pubkey_load chk pk0 = none) :
    ec_pubkey_cmp chk pk0 pk1 = none := by
  unfold ec_pubkey_cmp
  rw [ec_pubkey_serialize_invalid chk 33 pk0 true h]
  rfl

theorem ec_pubkey_cmp_invalid_right (chk : Bool) (pk0 pk1 : List UInt8)
    (h : pubkey_load chk pk1 = none) :
    ec_pubkey_cmp chk pk0 pk1 = none := by
  unfold ec_pubkey_cmp
  rw [ec_pubkey_serialize_invalid chk 33 pk1 true h]
  cases ec_pubkey_serialize chk 33 pk0 true <;> rfl

theorem ec_pubkey_cmp_zeros_left (chk : Bool) (pk : List UInt8) :
    ec_pubkey_cmp chk zeros64 pk = none :=
  ec_pubkey_cmp_invalid_left chk zeros64 pk (pubkey_load_zeros chk)

theorem ec_pubkey_cmp_zeros_right (chk : Bool) (pk : List UInt8) :
    ec_pubkey_cmp chk pk zeros64 = none :=
  ec_pubkey_cmp_invalid_right chk pk zeros64 (pubkey_load_zeros chk)

theorem ec_pubkey_cmp_zero_pt_left (chk : Bool) (pk : List UInt8) :
    ec_pubkey_cmp chk (ptBytes 0) pk = none :=
  ec_pubkey_cmp_zeros_left chk pk

theorem ec_pubkey_cmp_zero_pt_right (chk : Bool) (pk : List UInt8) :
    ec_pubkey_cmp chk pk (ptBytes 0) = none :=
  ec_pubkey_cmp_zeros_right chk pk

private theorem rd64_eq_zero_of_getD (pk : List UInt8) (o : Nat)
    (h : ∀ j < 8, pk.getD (o + j) 0 = 0) : rd64 pk o = 0 := by
  apply UInt64.toNat_inj.mp
  rw [rd64_toNat]
  have h0 : pk.getD o 0 = 0 := h 0 (by decide)
  have h1 := h 1 (by decide)
  have h2 := h 2 (by decide)
  have h3 := h 3 (by decide)
  have h4 := h 4 (by decide)
  have h5 := h 5 (by decide)
  have h6 := h 6 (by decide)
  have h7 := h 7 (by decide)
  rw [h0, h1, h2, h3, h4, h5, h6, h7]
  rfl

private theorem stOf_eq_zero_of_getD (pk : List UInt8) (o : Nat)
    (h : ∀ j < 32, pk.getD (o + j) 0 = 0) : stOf pk o = ⟨0, 0, 0, 0⟩ := by
  have r0 : rd64 pk o = 0 := rd64_eq_zero_of_getD pk o (fun j hj => h j (by omega))
  have r1 : rd64 pk (o + 8) = 0 :=
    rd64_eq_zero_of_getD pk (o + 8) (fun j hj => by rw [Nat.add_assoc]; exact h (8 + j) (by omega))
  have r2 : rd64 pk (o + 16) = 0 :=
    rd64_eq_zero_of_getD pk (o + 16) (fun j hj => by rw [Nat.add_assoc]; exact h (16 + j) (by omega))
  have r3 : rd64 pk (o + 24) = 0 :=
    rd64_eq_zero_of_getD pk (o + 24) (fun j hj => by rw [Nat.add_assoc]; exact h (24 + j) (by omega))
  simp only [stOf, r0, r1, r2, r3]

theorem pubkey_load_zero_x (chk : Bool) (pk : List UInt8)
    (h0 : ∀ i < 32, pk.getD i 0 = 0) (hy : stv (stOf pk 32) < Field.P) :
    pubkey_load chk pk = none := by
  have s0 : stOf pk 0 = ⟨0, 0, 0, 0⟩ := stOf_eq_zero_of_getD pk 0 (fun j hj => by simpa using h0 j hj)
  obtain ⟨g, eg, hg, -, gxn, -, fx, -⟩ := ge_from_storage_spec chk ⟨⟨0, 0, 0, 0⟩, stOf pk 32⟩
    (show stv ⟨0, 0, 0, 0⟩ < Field.P by decide) hy
  have tx : toF g.x = 0 := toF_of_val (by rw [fx]; rfl)
  simp only [pubkey_load, ge_from_bytes]
  rw [s0, eg, obind, ge_verify_ok chk _ hg, obind, pure_bind, fe_is_zero_F chk _ hg.x gxn, obind, tx]
  rfl

theorem pubkey_load_replicate_zero (chk : Bool) (n : Nat) :
    pubkey_load chk (List.replicate n 0) = none := by
  have hget : ∀ k, (List.replicate n (0 : UInt8)).getD k 0 = 0 := by
    intro k
    simp only [List.getD_eq_getElem?_getD]
    by_cases hk : k < n
    · simp [hk]
    · simp [hk]
  have s1 : stOf (List.replicate n 0) 32 = ⟨0, 0, 0, 0⟩ :=
    stOf_eq_zero_of_getD (List.replicate n 0) 32 (fun j _ => hget (32 + j))
  exact pubkey_load_zero_x chk (List.replicate n 0) (fun i _ => hget i) (by rw [s1]; decide)

theorem ec_pubkey_cmp_replicate_zero_left (chk : Bool) (n : Nat) (pk : List UInt8) :
    ec_pubkey_cmp chk (List.replicate n 0) pk = none :=
  ec_pubkey_cmp_invalid_left chk (List.replicate n 0) pk (pubkey_load_replicate_zero chk n)

theorem ec_pubkey_cmp_replicate_zero_right (chk : Bool) (pk : List UInt8) (n : Nat) :
    ec_pubkey_cmp chk pk (List.replicate n 0) = none :=
  ec_pubkey_cmp_invalid_right chk pk (List.replicate n 0) (pubkey_load_replicate_zero chk n)

theorem ec_pubkey_cmp_empty_left (chk : Bool) (pk : List UInt8) :
    ec_pubkey_cmp chk [] pk = none :=
  ec_pubkey_cmp_replicate_zero_left chk 0 pk

theorem ec_pubkey_cmp_empty_right (chk : Bool) (pk : List UInt8) :
    ec_pubkey_cmp chk pk [] = none :=
  ec_pubkey_cmp_replicate_zero_right chk pk 0

end Ser
