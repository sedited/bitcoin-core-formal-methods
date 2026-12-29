import Sha256.Spec

namespace Sha256

theorem ite_t {α : Type} {c : Prop} [Decidable c] {a b : α} (h : c) : (if c then a else b) = a :=
  ite_eq_left_of_eq_true a b (eq_true h)

theorem ite_f {α : Type} {c : Prop} [Decidable c] {a b : α} (h : ¬c) : (if c then a else b) = b :=
  ite_eq_right_of_eq_false a b (eq_false h)

theorem blocks_app (q : List UInt8) (c : Nat) :
    ∀ (a : Nat) (p : List UInt8), p.length = 64 * a → blocks (a + c) (p ++ q) = blocks a p ++ blocks c q
  | 0, p, h => by
    have : p = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this; simp [blocks]
  | a + 1, p, h => by
    rw [show a + 1 + c = (a + c) + 1 by omega, blocks, blocks,
      List.take_append_of_le_length (by omega), List.drop_append_of_le_length (by omega),
      blocks_app q c a (p.drop 64) (by simp; omega)]
    rfl

theorem hb_app (H : St) (p q : List UInt8) (h : p.length % 64 = 0) :
    hashBlocks H (p ++ q) = hashBlocks (hashBlocks H p) q := by
  have hb := blocks_app q (q.length / 64) (p.length / 64) p (by omega)
  simp only [hashBlocks, List.length_append]
  rw [show (p.length + q.length) / 64 = p.length / 64 + q.length / 64 by omega, hb, List.foldl_append]

theorem hb_nil (H : St) : hashBlocks H [] = H := rfl

theorem hb_one (H : St) (b : List UInt8) (h : b.length = 64) : hashBlocks H b = compress H b := by
  simp only [hashBlocks, h, show 64 / 64 = 1 from rfl, blocks, List.foldl_cons, List.foldl_nil,
    List.take_of_length_le (show b.length ≤ 64 by omega)]

theorem hb_step (H : St) (p : List UInt8) (n : Nat) (h : 64 * (n + 1) ≤ p.length) :
    hashBlocks H (p.take (64 * (n + 1))) = hashBlocks (compress H (p.take 64)) ((p.drop 64).take (64 * n)) := by
  have e : p.take (64 * (n + 1)) = p.take 64 ++ (p.drop 64).take (64 * n) := by
    rw [show 64 * (n + 1) = 64 + 64 * n by omega, List.take_add]
  rw [e, hb_app _ _ _ (by simp; omega), hb_one H (p.take 64) (by simp; omega)]

def full (M : List UInt8) : List UInt8 := M.take (64 * (M.length / 64))

def rest (M : List UInt8) : List UInt8 := M.drop (64 * (M.length / 64))

theorem full_rest (M : List UInt8) : full M ++ rest M = M := List.take_append_drop _ _

theorem full_length (M : List UInt8) : (full M).length = 64 * (M.length / 64) := by
  simp only [full, List.length_take]; omega

theorem rest_length (M : List UInt8) : (rest M).length = M.length % 64 := by
  simp only [rest, List.length_drop]; omega

def BufRel (s : St) (buf : List UInt8) (n : Nat) (M : List UInt8) : Prop :=
  n = M.length ∧ buf.length = 64 ∧ s = hashBlocks IV (full M) ∧ buf.take (n % 64) = rest M

end Sha256

namespace Sha256

theorem full_of_mod (M : List UInt8) (h : M.length % 64 = 0) : full M = M :=
  List.take_of_length_le (by omega)

theorem rest_of_mod (M : List UInt8) (h : M.length % 64 = 0) : rest M = [] :=
  List.drop_eq_nil_of_le (by omega)

theorem rel_fill (s : St) (buf : List UInt8) (L : Nat) (M d : List UInt8) (hr : BufRel s buf L M)
    (hd : 64 - L % 64 ≤ d.length) :
    BufRel (compress s (buf.take (L % 64) ++ d.take (64 - L % 64) ++ buf.drop (L % 64 + (64 - L % 64))))
      (buf.take (L % 64) ++ d.take (64 - L % 64) ++ buf.drop (L % 64 + (64 - L % 64)))
      (L + (64 - L % 64)) (M ++ d.take (64 - L % 64)) := by
  obtain ⟨hL, hb, hs, hp⟩ := hr
  have he : (d.take (64 - L % 64)).length = 64 - L % 64 := by simp; omega
  have hd0 : buf.drop (L % 64 + (64 - L % 64)) = [] := List.drop_eq_nil_of_le (by omega)
  have hM : (M ++ d.take (64 - L % 64)).length % 64 = 0 := by simp only [List.length_append, he]; omega
  rw [hd0, List.append_nil, hp]
  refine ⟨by simp only [List.length_append, he]; omega, ?_, ?_, ?_⟩
  · simp only [List.length_append, he, rest_length]; omega
  · have hx : M ++ d.take (64 - L % 64) = full M ++ (rest M ++ d.take (64 - L % 64)) := by
      rw [← List.append_assoc, full_rest]
    rw [full_of_mod _ hM, hx, hb_app _ _ _ (by rw [full_length]; omega), ← hs,
      hb_one _ _ (by simp only [List.length_append, he, rest_length]; omega)]
  · rw [rest_of_mod _ hM, show (L + (64 - L % 64)) % 64 = 0 by omega, List.take_zero]

theorem rel_blocks (s : St) (buf : List UInt8) (L : Nat) (M d : List UInt8) (k : Nat) (hr : BufRel s buf L M)
    (h0 : L % 64 = 0) (hd : 64 * k ≤ d.length) :
    BufRel (hashBlocks s (d.take (64 * k))) buf (L + 64 * k) (M ++ d.take (64 * k)) := by
  obtain ⟨hL, hb, hs, hp⟩ := hr
  have he : (d.take (64 * k)).length = 64 * k := by simp; omega
  have hM : (M ++ d.take (64 * k)).length % 64 = 0 := by simp only [List.length_append, he]; omega
  refine ⟨by simp only [List.length_append, he]; omega, hb, ?_, ?_⟩
  · rw [full_of_mod _ hM, hb_app _ _ _ (by omega), hs, full_of_mod _ (by omega)]
  · rw [rest_of_mod _ hM, show (L + 64 * k) % 64 = 0 by omega, List.take_zero]

theorem rel_tail (s : St) (buf : List UInt8) (L : Nat) (M d : List UInt8) (hr : BufRel s buf L M)
    (hd : L % 64 + d.length < 64) :
    BufRel s (buf.take (L % 64) ++ d ++ buf.drop (L % 64 + d.length)) (L + d.length) (M ++ d) := by
  obtain ⟨hL, hb, hs, hp⟩ := hr
  have hq : (L + d.length) / 64 = L / 64 := by omega
  have hk : 64 * (L / 64) ≤ M.length := by omega
  refine ⟨by simp only [List.length_append]; omega, ?_, ?_, ?_⟩
  · simp only [List.length_append, List.length_take, List.length_drop]; omega
  · rw [hs, full, full, List.length_append, ← hL, hq, List.take_append_of_le_length hk]
  · have hx : (buf.take (L % 64) ++ d).length = (L + d.length) % 64 := by simp; omega
    rw [List.take_left' hx, hp]
    simp only [rest, List.length_append, ← hL, hq]
    rw [List.drop_append_of_le_length hk]

theorem sha256_len (m : List UInt8) : (sha256 m).length = 32 := by simp [sha256, digest, out32]

end Sha256
