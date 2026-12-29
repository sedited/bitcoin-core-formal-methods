import Top.ShaSched
import Field.Bits

namespace Top

theorem u8_lt' (x : UInt8) : x.toNat < 256 := x.toNat_lt

theorem be32_toNat (a b c d : UInt8) :
    (Sha256.be32 a b c d).toNat = a.toNat * 2 ^ 24 + b.toNat * 2 ^ 16 + c.toNat * 2 ^ 8 + d.toNat := by
  have := u8_lt' a; have := u8_lt' b; have := u8_lt' c; have := u8_lt' d
  simp only [Sha256.be32, UInt32.toNat_or, UInt32.toNat_shiftLeft, UInt8.toNat_toUInt32, UInt32.toNat_ofNat,
    Nat.reducePow, Nat.reduceMod, Nat.shiftLeft_eq]
  simp (disch := omega) only [Nat.mod_eq_of_lt]
  simp (disch := omega) only [Field.or_disj 8, Field.or_disj 16, Field.or_disj 24]

theorem words_eq : ∀ l : List UInt8, Spec.words (l.map UInt8.toNat) = (Sha256.words l).map UInt32.toNat
  | a :: b :: c :: d :: t => by
    simp only [List.map_cons, Spec.words, Sha256.words, be32_toNat, words_eq t]
  | [] => rfl
  | [_] => rfl
  | [_, _] => rfl
  | [_, _, _] => rfl

theorem words_length : ∀ l : List UInt8, (Sha256.words l).length = l.length / 4
  | _ :: _ :: _ :: _ :: t => by simp only [Sha256.words, List.length_cons, words_length t]; omega
  | [] => rfl
  | [_] => by simp [Sha256.words]
  | [_, _] => by simp [Sha256.words]
  | [_, _, _] => by simp [Sha256.words]

theorem words_take_drop : ∀ (k : Nat) (l : List UInt8),
    Sha256.words (l.take (4 * k)) = (Sha256.words l).take k ∧ Sha256.words (l.drop (4 * k)) = (Sha256.words l).drop k
  | 0, l => by simp [Sha256.words]
  | k + 1, a :: b :: c :: d :: t => by
    obtain ⟨h1, h2⟩ := words_take_drop k t
    rw [show 4 * (k + 1) = 4 * k + 1 + 1 + 1 + 1 by omega]
    simp only [List.take_succ_cons, List.drop_succ_cons, Sha256.words, List.take_succ_cons, List.drop_succ_cons]
    exact ⟨by rw [h1], h2⟩
  | k + 1, [] => by simp [Sha256.words]
  | k + 1, [a] => by
    rw [show 4 * (k + 1) = 4 * k + 3 + 1 by omega]; simp [Sha256.words]
  | k + 1, [a, b] => by
    rw [show 4 * (k + 1) = 4 * k + 2 + 1 + 1 by omega]; simp [Sha256.words]
  | k + 1, [a, b, c] => by
    rw [show 4 * (k + 1) = 4 * k + 1 + 1 + 1 + 1 by omega]; simp [Sha256.words]

theorem spec_blocks_cons (l : List Nat) (h : 16 ≤ l.length) :
    Spec.blocks l = l.take 16 :: Spec.blocks (l.drop 16) := by
  simp only [Spec.blocks, List.length_drop]
  rw [show l.length / 16 = (l.length - 16) / 16 + 1 by omega, List.range_succ_eq_map, List.map_cons, List.map_map]
  simp only [Nat.mul_zero, List.drop_zero, List.cons.injEq, true_and]
  apply List.map_congr_left
  intro i _
  simp only [Function.comp, List.drop_drop]
  congr 2
  omega

theorem spec_blocks_nil (l : List Nat) (h : l.length < 16) : Spec.blocks l = [] := by
  simp [Spec.blocks, Nat.div_eq_of_lt h]

theorem blocks_eq : ∀ (k : Nat) (P : List UInt8), P.length = 64 * k →
    Spec.blocks ((Sha256.words P).map UInt32.toNat) =
      (Sha256.blocks k P).map fun b => (Sha256.words b).map UInt32.toNat
  | 0, P, h => by
    rw [spec_blocks_nil _ (by simp [words_length, h])]; rfl
  | k + 1, P, h => by
    have hw : ((Sha256.words P).map UInt32.toNat).length = 16 * (k + 1) := by simp [words_length, h]; omega
    rw [spec_blocks_cons _ (by omega), Sha256.blocks, List.map_cons]
    obtain ⟨t1, t2⟩ := words_take_drop 16 P
    rw [← List.map_drop, ← List.map_take, ← t1, ← t2, blocks_eq k (P.drop 64) (by simp [h]; omega)]

theorem compress_eq (s : Sha256.St) (blk : List UInt8) (hb : blk.length = 64) :
    Spec.compress (toL s) ((Sha256.words blk).map UInt32.toNat) = toL (Sha256.compress s blk) := by
  have hw : (Sha256.words blk).length = 16 := by rw [words_length, hb]
  simp only [Spec.compress, Sha256.compress]
  rw [schedule_eq _ hw, K_eq, List.zip_map, foldl_round]
  generalize List.foldl Sha256.shaRound s (Sha256.K.zip (Sha256.schedule (Sha256.words blk))) = r
  simp only [toL, List.zip_cons_cons, List.zip_nil_right, List.map_cons, List.map_nil, Spec.w32, UInt32.toNat_add,
    List.cons.injEq, and_true]
  omega

theorem pad_mod (m : List UInt8) : (Sha256.pad m).length % 64 = 0 := by
  simp only [Sha256.pad, Sha256.padTail, Sha256.be64, List.length_append, List.length_cons, List.length_replicate,
    List.length_nil]
  omega

theorem padded_eq (m : List UInt8) : Spec.padded m = (Sha256.pad m).map UInt8.toNat := by
  have hk : (55 + 64 - m.length % 64) % 64 = (64 + 55 - m.length % 64) % 64 := by omega
  have hb : (List.range 8).map (fun i => 8 * m.length / 256 ^ (7 - i) % 256) =
      (Sha256.be64 (8 * m.length)).map UInt8.toNat := by
    simp only [Sha256.be64, List.range_succ, List.range_zero, List.map_cons, List.map_nil, List.nil_append,
      List.cons_append, UInt8.toNat_ofNat', Nat.reducePow, Nat.reduceSub, Nat.div_one]
    all_goals omega
  simp only [Spec.padded, Sha256.pad, Sha256.padTail, List.map_append, List.map_cons, List.map_replicate, hk, hb,
    List.append_assoc, List.cons_append]
  rfl

theorem foldl_compress (bs : List (List UInt8)) (hb : ∀ b ∈ bs, b.length = 64) (s : Sha256.St) :
    (bs.map fun b => (Sha256.words b).map UInt32.toNat).foldl Spec.compress (toL s) = toL (bs.foldl Sha256.compress s) := by
  induction bs generalizing s with
  | nil => rfl
  | cons b t ih =>
    simp only [List.map_cons, List.foldl_cons]
    rw [compress_eq _ _ (hb b (by simp)), ih (fun b' h => hb b' (by simp [h]))]

theorem blocks_length : ∀ (k : Nat) (P : List UInt8), P.length = 64 * k → ∀ b ∈ Sha256.blocks k P, b.length = 64
  | 0, _, _ => by simp [Sha256.blocks]
  | k + 1, P, h => by
    intro b hb
    simp only [Sha256.blocks, List.mem_cons] at hb
    rcases hb with rfl | hb
    · simp only [List.length_take, h]; omega
    · exact blocks_length k (P.drop 64) (by simp [h]; omega) b hb

theorem out_eq (s : Sha256.St) :
    (toL s).flatMap (fun x => (List.range 4).map fun i => (x / 256 ^ (3 - i) % 256).toUInt8) = Sha256.digest s := by
  simp only [toL, Sha256.digest, Sha256.out32, List.flatMap_cons, List.flatMap_nil, List.range_succ, List.range_zero,
    List.map_cons, List.map_nil, List.nil_append, List.cons_append,
    List.append_nil]
  simp only [List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_⟩ <;>
  (apply UInt8.toNat_inj.mp
   simp only [UInt32.toNat_toUInt8, UInt32.toNat_shiftRight, Nat.toUInt8_eq, UInt8.toNat_ofNat', UInt32.toNat_ofNat,
     Nat.shiftRight_eq_div_pow, Nat.reducePow, Nat.reduceSub, Nat.reduceMod]
   omega)

theorem sha256_eq (m : List UInt8) : Spec.sha256 m = Sha256.sha256 m := by
  have hp := pad_mod m
  have hk : (Sha256.pad m).length = 64 * ((Sha256.pad m).length / 64) := by omega
  simp only [Spec.sha256, Sha256.sha256, Sha256.hashBlocks]
  rw [padded_eq, words_eq, blocks_eq _ _ hk, H_eq, foldl_compress _ (blocks_length _ _ hk), out_eq]

theorem taggedHash_eq (tag : String) (m : List UInt8) :
    Spec.taggedHash tag m = Sha256.sha256 (Sha256.sha256 tag.toUTF8.toList ++ Sha256.sha256 tag.toUTF8.toList ++ m) := by
  simp only [Spec.taggedHash, sha256_eq]

end Top
