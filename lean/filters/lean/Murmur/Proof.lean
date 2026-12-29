import Murmur.Spec
import Murmur.Core

namespace MurmurProof

open Bytes MurmurSpec
open MurmurCore (rotl ReadLE32 getD blockStep)

def stepF (d : List UInt8) : UInt32 → Nat → UInt32 := fun h1 i => mixH h1 (ReadLE32 d (i * 4))

theorem le32_eq_getblock (b0 b1 b2 b3 : UInt8) : le32 [b0, b1, b2, b3] = getblock32 b0 b1 b2 b3 := by
  apply UInt32.toNat_inj.mp
  have h0 := b0.toNat_lt
  have h1 := b1.toNat_lt
  have h2 := b2.toNat_lt
  have h3 := b3.toNat_lt
  simp only [le32, getblock32, UInt32.toNat_or, UInt32.toNat_shiftLeft, UInt8.toNat_toUInt32,
    UInt32.toNat_ofNat', leNat, Nat.shiftLeft_eq]
  simp only [show (8 : UInt32).toNat % 32 = 8 from rfl, show (16 : UInt32).toNat % 32 = 16 from rfl,
    show (24 : UInt32).toNat % 32 = 24 from rfl]
  rw [Nat.mod_eq_of_lt (show b1.toNat * 2 ^ 8 < 2 ^ 32 by omega),
    Nat.mod_eq_of_lt (show b2.toNat * 2 ^ 16 < 2 ^ 32 by omega),
    Nat.mod_eq_of_lt (show b3.toNat * 2 ^ 24 < 2 ^ 32 by omega),
    or_shift_eq_add _ _ 8 (by omega), or_shift_eq_add _ _ 16 (by omega), or_shift_eq_add _ _ 24 (by omega)]
  omega

theorem read_shift (b0 b1 b2 b3 : UInt8) (r : List UInt8) (i : Nat) :
    ReadLE32 (b0 :: b1 :: b2 :: b3 :: r) ((i + 1) * 4) = ReadLE32 r (i * 4) := by
  unfold ReadLE32
  rw [show (i + 1) * 4 = i * 4 + 4 by omega]
  rfl

theorem read_zero (b0 b1 b2 b3 : UInt8) (r : List UInt8) :
    ReadLE32 (b0 :: b1 :: b2 :: b3 :: r) (0 * 4) = getblock32 b0 b1 b2 b3 := by
  unfold ReadLE32
  rw [Nat.zero_mul, List.drop_zero]
  exact le32_eq_getblock b0 b1 b2 b3

theorem fold_cons4 (n : Nat) (b0 b1 b2 b3 : UInt8) (r : List UInt8) (h : UInt32) :
    (List.range (n + 1)).foldl (stepF (b0 :: b1 :: b2 :: b3 :: r)) h =
      (List.range n).foldl (stepF r) (mixH h (getblock32 b0 b1 b2 b3)) := by
  rw [List.range_succ_eq_map, List.foldl_cons, List.foldl_map]
  simp only [stepF, read_zero, read_shift]
  rfl

theorem body_eq_n : ∀ (n : Nat) (d : List UInt8) (h : UInt32), d.length ≤ n →
    (List.range (d.length / 4)).foldl (stepF d) h = (blocks d).1.foldl mixH h ∧
      d.drop (d.length / 4 * 4) = (blocks d).2 ∧ (blocks d).2.length = d.length % 4
  | 0, [], h, _ => by simp [blocks]
  | n + 1, d, h, hn => by
    match d with
    | b0 :: b1 :: b2 :: b3 :: r =>
      have ih := body_eq_n n r (mixH h (getblock32 b0 b1 b2 b3)) (by simp at hn; omega)
      have e : (b0 :: b1 :: b2 :: b3 :: r).length / 4 = r.length / 4 + 1 := by simp; omega
      rw [e, fold_cons4, blocks, Nat.succ_mul]
      rw [List.foldl_cons]
      refine ⟨ih.1, ih.2.1, ?_⟩
      rw [ih.2.2]
      simp
      omega
    | [] => simp [blocks]
    | [_] => simp [blocks]
    | [_, _] => simp [blocks]
    | [_, _, _] => simp [blocks]

theorem MurmurHash3_eq_spec (nHashSeed : UInt32) (vDataToHash : List UInt8) :
    MurmurCore.MurmurHash3 nHashSeed vDataToHash = MurmurHash3_x86_32 vDataToHash nHashSeed := by
  have hb := body_eq_n vDataToHash.length vDataToHash nHashSeed (Nat.le_refl _)
  obtain ⟨hf, hd, hl⟩ := hb
  have hs : blockStep vDataToHash = stepF vDataToHash := by
    funext h1 i
    simp only [blockStep, stepF, mixH, mixK, ROTL32, rotl, MurmurCore.c1, MurmurCore.c2, MurmurSpec.c1, MurmurSpec.c2]
  unfold MurmurCore.MurmurHash3 MurmurHash3_x86_32
  simp only [hs, hf, hd, MurmurCore.c1, MurmurCore.c2, rotl]
  generalize List.foldl _ nHashSeed (blocks vDataToHash).1 = h
  generalize (blocks vDataToHash).2 = tail at hl ⊢
  rw [← hl]
  match tail with
  | [] => rfl
  | [_] => rfl
  | [_, _] => rfl
  | [_, _, _] => rfl
  | _ :: _ :: _ :: _ :: r => simp at hl; omega

end MurmurProof
