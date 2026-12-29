import Bip340.Impl

namespace Bip340

open Sha256

theorem blocks_append (q : List UInt8) (c : Nat) :
    ∀ (a : Nat) (p : List UInt8), p.length = 64 * a → blocks (a + c) (p ++ q) = blocks a p ++ blocks c q
  | 0, p, h => by
    have : p = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this; simp [blocks]
  | a + 1, p, h => by
    rw [show a + 1 + c = (a + c) + 1 by omega, blocks, blocks,
      List.take_append_of_le_length (by omega), List.drop_append_of_le_length (by omega),
      blocks_append q c a (p.drop 64) (by simp; omega)]
    rfl

theorem hashBlocks_append (H : St) (p q : List UInt8) (h : p.length % 64 = 0) :
    hashBlocks H (p ++ q) = hashBlocks (hashBlocks H p) q := by
  have hb := blocks_append q (q.length / 64) (p.length / 64) p (by omega)
  simp only [hashBlocks, List.length_append]
  rw [show (p.length + q.length) / 64 = p.length / 64 + q.length / 64 by omega, hb, List.foldl_append]

theorem foldl_write (s : St) (n : Nat) (acc : List UInt8) :
    ∀ ws : List (List UInt8), ws.foldl specImpl.write (s, n, acc) = (s, n, acc ++ ws.flatten)
  | [] => by simp only [List.flatten_nil, List.append_nil]; rfl
  | w :: ws => by
    simp only [List.foldl, List.flatten_cons]
    rw [show specImpl.write (s, n, acc) w = (s, n, acc ++ w) from rfl, foldl_write s n (acc ++ w) ws,
      List.append_assoc]

theorem specImpl_H3 : H3 specImpl := by
  intro p ws hp hl
  rw [show specImpl.initialize_midstate (UInt64.ofNat p.length) (hashBlocks IV p) =
      (hashBlocks IV p, (UInt64.ofNat p.length).toNat, []) from rfl, foldl_write]
  have hn : (UInt64.ofNat p.length).toNat = p.length := by
    rw [UInt64.toNat_ofNat']; simp only [List.length_append] at hl; omega
  rw [show ∀ x : St × Nat × List UInt8, specImpl.finalize x =
      some (digest (hashBlocks x.1 (x.2.2 ++ padTail (x.2.1 + x.2.2.length)))) from fun _ => rfl]
  simp only [List.nil_append, hn]
  rw [← hashBlocks_append _ _ _ hp, sha256, pad, List.length_append, List.append_assoc]

end Bip340
