import Sha256.Spec
import Spec.Sha256

namespace Top

theorem getD_app_left {α : Type} (l1 l2 : List α) (i : Nat) (d : α) (h : i < l1.length) :
    (l1 ++ l2).getD i d = l1.getD i d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem getD_app_right {α : Type} (l1 l2 : List α) (i : Nat) (d : α) (h : l1.length ≤ i) :
    (l1 ++ l2).getD i d = l2.getD (i - l1.length) d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right h]

def toL (s : Sha256.St) : List Nat :=
  [s.a.toNat, s.b.toNat, s.c.toNat, s.d.toNat, s.e.toNat, s.f.toNat, s.g.toNat, s.h.toNat]

theorem rotr_eq (x n : UInt32) (h1 : 0 < n.toNat) (h2 : n.toNat < 32) :
    Spec.rotr x.toNat n.toNat = (Sha256.rotr n x).toNat := by
  have hx := x.toNat_lt
  have hs : (32 - n).toNat = 32 - n.toNat := by
    rw [UInt32.toNat_sub_of_le _ _ (by rw [UInt32.le_iff_toNat_le]; simp; omega)]; rfl
  simp only [Spec.rotr, Spec.w32, Sha256.rotr, UInt32.toNat_or, UInt32.toNat_shiftRight, UInt32.toNat_shiftLeft, hs]
  rw [Nat.mod_eq_of_lt h2, Nat.mod_eq_of_lt (show 32 - n.toNat < 32 by omega), Nat.or_mod_two_pow,
    Nat.mod_eq_of_lt (show x.toNat >>> n.toNat < 2 ^ 32 by
      rw [Nat.shiftRight_eq_div_pow]; exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hx)]

theorem bsig0_eq (x : UInt32) : Spec.bsig0 x.toNat = (Sha256.Sigma0 x).toNat := by
  simp only [Spec.bsig0, Sha256.Sigma0, UInt32.toNat_xor]
  rw [show (2 : Nat) = (2 : UInt32).toNat from rfl, rotr_eq _ _ (by decide) (by decide),
    show (13 : Nat) = (13 : UInt32).toNat from rfl, rotr_eq _ _ (by decide) (by decide),
    show (22 : Nat) = (22 : UInt32).toNat from rfl, rotr_eq _ _ (by decide) (by decide)]

theorem bsig1_eq (x : UInt32) : Spec.bsig1 x.toNat = (Sha256.Sigma1 x).toNat := by
  simp only [Spec.bsig1, Sha256.Sigma1, UInt32.toNat_xor]
  rw [show (6 : Nat) = (6 : UInt32).toNat from rfl, rotr_eq _ _ (by decide) (by decide),
    show (11 : Nat) = (11 : UInt32).toNat from rfl, rotr_eq _ _ (by decide) (by decide),
    show (25 : Nat) = (25 : UInt32).toNat from rfl, rotr_eq _ _ (by decide) (by decide)]

theorem ssig0_eq (x : UInt32) : Spec.ssig0 x.toNat = (Sha256.sigma0 x).toNat := by
  simp only [Spec.ssig0, Sha256.sigma0, Sha256.shr, UInt32.toNat_xor, UInt32.toNat_shiftRight]
  rw [show (7 : Nat) = (7 : UInt32).toNat from rfl, rotr_eq _ _ (by decide) (by decide),
    show (18 : Nat) = (18 : UInt32).toNat from rfl, rotr_eq _ _ (by decide) (by decide)]
  rfl

theorem ssig1_eq (x : UInt32) : Spec.ssig1 x.toNat = (Sha256.sigma1 x).toNat := by
  simp only [Spec.ssig1, Sha256.sigma1, Sha256.shr, UInt32.toNat_xor, UInt32.toNat_shiftRight]
  rw [show (17 : Nat) = (17 : UInt32).toNat from rfl, rotr_eq _ _ (by decide) (by decide),
    show (19 : Nat) = (19 : UInt32).toNat from rfl, rotr_eq _ _ (by decide) (by decide)]
  rfl

theorem ch_eq (x y z : UInt32) : Spec.ch x.toNat y.toNat z.toNat = (Sha256.Ch x y z).toNat := by
  simp only [Spec.ch, Sha256.Ch, UInt32.toNat_xor, UInt32.toNat_and, UInt32.toNat_not]

theorem maj_eq (x y z : UInt32) : Spec.maj x.toNat y.toNat z.toNat = (Sha256.Maj x y z).toNat := by
  simp only [Spec.maj, Sha256.Maj, UInt32.toNat_xor, UInt32.toNat_and]

theorem round_eq (s : Sha256.St) (k w : UInt32) :
    Spec.round (toL s) (k.toNat, w.toNat) = toL (Sha256.shaRound s (k, w)) := by
  simp only [toL, Spec.round, Sha256.shaRound, Spec.w32, bsig0_eq, bsig1_eq, ch_eq, maj_eq, UInt32.toNat_add,
    List.cons.injEq, and_true, true_and]
  refine ⟨?_, ?_⟩ <;> omega

theorem foldl_round (kws : List (UInt32 × UInt32)) (s : Sha256.St) :
    (kws.map (Prod.map UInt32.toNat UInt32.toNat)).foldl Spec.round (toL s) =
      toL (kws.foldl Sha256.shaRound s) := by
  induction kws generalizing s with
  | nil => rfl
  | cons kw t ih =>
    obtain ⟨k, w⟩ := kw
    simp only [List.map_cons, List.foldl_cons, Prod.map_apply]
    rw [round_eq, ih]

theorem K_eq : Spec.K256 = Sha256.K.map UInt32.toNat := by decide

theorem H_eq : Spec.H256 = toL Sha256.IV := by decide

end Top
