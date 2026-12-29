import Top.Impl
import Field.Bytes
import Field.Small
import Scalar.Inv

namespace Top

open Field

def le32 (v : Nat) : List UInt8 := (List.range 32).map fun i => (v / 256 ^ i % 256).toUInt8

def stOfNat (v : Nat) : St :=
  ⟨UInt64.ofNat v, UInt64.ofNat (v / 2 ^ 64), UInt64.ofNat (v / 2 ^ 128), UInt64.ofNat (v / 2 ^ 192)⟩

theorem le64_length (x : UInt64) : (le64 x).length = 8 := rfl

theorem stBytes_length (s : St) : (stBytes s).length = 32 := rfl

theorem scBytes_length (a : Scalar.Sc) : (scBytes a).length = 32 := rfl

theorem le32_length (v : Nat) : (le32 v).length = 32 := by simp [le32]

theorem getD_mid (A M B : List UInt8) (i : Nat) (h : i < M.length) :
    (A ++ M ++ B).getD (A.length + i) 0 = M.getD i 0 := by
  simp only [List.getD_eq_getElem?_getD, List.append_assoc]
  rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left, List.getElem?_append_left h]

theorem rd64_toNat (l : List UInt8) (o : Nat) :
    (rd64 l o).toNat = (l.getD o 0).toNat + (l.getD (o + 1) 0).toNat * 2 ^ 8 + (l.getD (o + 2) 0).toNat * 2 ^ 16 +
      (l.getD (o + 3) 0).toNat * 2 ^ 24 + (l.getD (o + 4) 0).toNat * 2 ^ 32 + (l.getD (o + 5) 0).toNat * 2 ^ 40 +
      (l.getD (o + 6) 0).toNat * 2 ^ 48 + (l.getD (o + 7) 0).toNat * 2 ^ 56 := by
  have := u8_lt (l.getD o 0); have := u8_lt (l.getD (o + 1) 0); have := u8_lt (l.getD (o + 2) 0)
  have := u8_lt (l.getD (o + 3) 0); have := u8_lt (l.getD (o + 4) 0); have := u8_lt (l.getD (o + 5) 0)
  have := u8_lt (l.getD (o + 6) 0); have := u8_lt (l.getD (o + 7) 0)
  simp only [rd64]
  bsimp
  simp (disch := omega) only [Nat.mod_eq_of_lt]
  simp (disch := omega) only [or_low 8, or_low 16, or_low 24, or_low 32, or_low 40, or_low 48, or_low 56]

theorem rd64_le64 (A B : List UInt8) (x : UInt64) : rd64 (A ++ le64 x ++ B) A.length = x := by
  apply UInt64.toNat_inj.mp
  rw [rd64_toNat]
  have g : ∀ i, i < 8 → (A ++ le64 x ++ B).getD (A.length + i) 0 = (le64 x).getD i 0 :=
    fun i h => getD_mid A (le64 x) B i h
  rw [show A.length = A.length + 0 from rfl, g 0 (by decide), Nat.add_assoc, g 1 (by decide), Nat.add_assoc,
    g 2 (by decide), Nat.add_assoc, g 3 (by decide), Nat.add_assoc, g 4 (by decide), Nat.add_assoc, g 5 (by decide),
    Nat.add_assoc, g 6 (by decide), Nat.add_assoc, g 7 (by decide)]
  have := x.toNat_lt
  simp only [le64, List.getD_cons_zero, List.getD_cons_succ, UInt64.toNat_toUInt8, UInt64.toNat_shiftRight,
    UInt64.toNat_ofNat, Nat.reduceMod, Nat.shiftRight_eq_div_pow, Nat.reducePow]
  omega

theorem stOf_stBytes (A B : List UInt8) (s : St) : stOf (A ++ stBytes s ++ B) A.length = s := by
  have e1 : A ++ stBytes s ++ B = A ++ le64 s.s0 ++ (le64 s.s1 ++ le64 s.s2 ++ le64 s.s3 ++ B) := by
    simp [stBytes]
  have e2 : A ++ stBytes s ++ B = (A ++ le64 s.s0) ++ le64 s.s1 ++ (le64 s.s2 ++ le64 s.s3 ++ B) := by
    simp [stBytes]
  have e3 : A ++ stBytes s ++ B = (A ++ le64 s.s0 ++ le64 s.s1) ++ le64 s.s2 ++ (le64 s.s3 ++ B) := by
    simp [stBytes]
  have e4 : A ++ stBytes s ++ B = (A ++ le64 s.s0 ++ le64 s.s1 ++ le64 s.s2) ++ le64 s.s3 ++ B := by
    simp [stBytes]
  have l1 : (A ++ le64 s.s0).length = A.length + 8 := by simp [le64_length]
  have l2 : (A ++ le64 s.s0 ++ le64 s.s1).length = A.length + 16 := by simp [le64_length]
  have l3 : (A ++ le64 s.s0 ++ le64 s.s1 ++ le64 s.s2).length = A.length + 24 := by simp [le64_length]
  have h0 : rd64 (A ++ stBytes s ++ B) A.length = s.s0 := by rw [e1]; exact rd64_le64 _ _ _
  have h1 : rd64 (A ++ stBytes s ++ B) (A.length + 8) = s.s1 := by rw [e2, ← l1]; exact rd64_le64 _ _ _
  have h2 : rd64 (A ++ stBytes s ++ B) (A.length + 16) = s.s2 := by rw [e3, ← l2]; exact rd64_le64 _ _ _
  have h3 : rd64 (A ++ stBytes s ++ B) (A.length + 24) = s.s3 := by rw [e4, ← l3]; exact rd64_le64 _ _ _
  simp only [stOf, h0, h1, h2, h3]

theorem scOf_scBytes (A B : List UInt8) (a : Scalar.Sc) : scOf (A ++ scBytes a ++ B) A.length = a := by
  have h := stOf_stBytes A B ⟨a.d0, a.d1, a.d2, a.d3⟩
  simp only [stOf, stBytes] at h
  simp only [scOf, scBytes]
  simp only [St.mk.injEq] at h
  rw [h.1, h.2.1, h.2.2.1, h.2.2.2]

theorem u8_eq (a : UInt64) (k : Nat) (hk : k < 64) (v : Nat) (h : a.toNat / 2 ^ k % 256 = v % 256) :
    (a >>> UInt64.ofNat k).toUInt8 = v.toUInt8 := by
  apply UInt8.toNat_inj.mp
  rw [UInt64.toNat_toUInt8, UInt64.toNat_shiftRight, UInt64.toNat_ofNat', Nat.toUInt8_eq, UInt8.toNat_ofNat',
    Nat.mod_eq_of_lt (show k < 2 ^ 64 by omega), Nat.mod_eq_of_lt hk, Nat.shiftRight_eq_div_pow]
  exact h

theorem le4 (a b c d : UInt64) :
    le64 a ++ le64 b ++ le64 c ++ le64 d =
      le32 (a.toNat + 2 ^ 64 * b.toNat + 2 ^ 128 * c.toNat + 2 ^ 192 * d.toNat) := by
  have ha := a.toNat_lt; have hb := b.toNat_lt; have hc := c.toNat_lt; have hd := d.toNat_lt
  simp only [le32, List.range_succ, List.range_zero, List.nil_append, List.map_cons, List.map_nil,
    List.cons_append, le64]
  simp only [List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_⟩ <;>
  first
    | (apply UInt8.toNat_inj.mp
       simp only [UInt64.toNat_toUInt8, Nat.toUInt8_eq, UInt8.toNat_ofNat', Nat.reducePow]
       omega)
    | (apply u8_eq _ _ (by decide)
       simp only [Nat.reducePow]
       omega)

theorem stBytes_eq (s : St) : stBytes s = le32 (stv s) := le4 _ _ _ _

theorem scBytes_eq (a : Scalar.Sc) : scBytes a = le32 (Scalar.sval a) := le4 _ _ _ _

theorem stv_inj (s t : St) (h : stv s = stv t) : s = t := by
  have := s.s0.toNat_lt; have := s.s1.toNat_lt; have := s.s2.toNat_lt; have := s.s3.toNat_lt
  have := t.s0.toNat_lt; have := t.s1.toNat_lt; have := t.s2.toNat_lt; have := t.s3.toNat_lt
  simp only [stv] at h
  have e0 : s.s0 = t.s0 := UInt64.toNat_inj.mp (by omega)
  have e1 : s.s1 = t.s1 := UInt64.toNat_inj.mp (by omega)
  have e2 : s.s2 = t.s2 := UInt64.toNat_inj.mp (by omega)
  have e3 : s.s3 = t.s3 := UInt64.toNat_inj.mp (by omega)
  cases s; cases t; simp_all

theorem stv_stOfNat (v : Nat) (h : v < 2 ^ 256) : stv (stOfNat v) = v := by
  simp only [stv, stOfNat, UInt64.toNat_ofNat']
  omega

end Top
