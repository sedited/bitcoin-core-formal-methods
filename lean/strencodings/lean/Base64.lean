import ConvertBits

namespace StrEncodings

def encodeBase64Char (v : Nat) : UInt8 :=
  if v < 26 then UInt8.ofNat (65 + v)
  else if v < 52 then UInt8.ofNat (97 + (v - 26))
  else if v < 62 then UInt8.ofNat (48 + (v - 52))
  else if v = 62 then 43
  else if v = 63 then 47
  else 0

def decodeBase64Char (c : UInt8) : Option Nat :=
  let n := c.toNat
  if 65 ≤ n && n ≤ 90 then some (n - 65)
  else if 97 ≤ n && n ≤ 122 then some (n - 97 + 26)
  else if 48 ≤ n && n ≤ 57 then some (n - 48 + 52)
  else if n == 43 then some 62
  else if n == 47 then some 63
  else none

def padBase64 (s : List UInt8) : List UInt8 :=
  let rem := s.length % 4
  if rem == 0 then s else s ++ List.replicate (4 - rem) 0x3d

def encodeBase64 (input : List UInt8) : List UInt8 :=
  match convertBits 8 6 true (input.map UInt8.toNat) with
  | none => []
  | some vs => padBase64 (vs.map encodeBase64Char)

def stripOneEq (s : List UInt8) : List UInt8 :=
  match s.getLast? with
  | some 0x3d => s.dropLast
  | _ => s

def decodeBase64 (input : List UInt8) : Option (List UInt8) :=
  if input.length % 4 != 0 then none
  else
    let s1 := stripOneEq input
    let s2 := stripOneEq s1
    match convertBitsWith 6 8 false decodeBase64Char s2 with
    | none => none
    | some ns => some (ns.map UInt8.ofNat)

theorem decodeBase64Char_encodeBase64Char (v : Nat) (hv : v < 64) :
    decodeBase64Char (encodeBase64Char v) = some v := by
  have : ∀ k : Fin 64, decodeBase64Char (encodeBase64Char k.val) = some k.val := by decide
  exact this ⟨v, hv⟩

theorem encodeBase64Char_ne_eq (v : Nat) (hv : v < 64) :
    encodeBase64Char v ≠ 0x3d := by
  have : ∀ k : Fin 64, encodeBase64Char k.val ≠ 0x3d := by decide
  exact this ⟨v, hv⟩

theorem decodeBase64Char_eq_none_for_pad : decodeBase64Char 0x3d = none := by decide

theorem stripOneEq_no_pad (s : List UInt8) (h : ∀ c ∈ s, c ≠ 0x3d) :
    stripOneEq s = s := by
  unfold stripOneEq
  cases hlast : s.getLast? with
  | none => rfl
  | some c =>
    have hmem : c ∈ s := List.mem_of_getLast? hlast
    have hne : c ≠ 0x3d := h c hmem
    cases c with
    | ofBitVec bv =>
      by_cases heq : UInt8.ofBitVec bv = 0x3d
      · exact absurd heq hne
      · simp [heq]

theorem stripOneEq_append_eq (s : List UInt8) :
    stripOneEq (s ++ [0x3d]) = s := by
  simp [stripOneEq]

theorem stripTwoEq_padBase64 (s : List UInt8) (h : ∀ c ∈ s, c ≠ 0x3d) (hne1 : s.length % 4 ≠ 1) :
    stripOneEq (stripOneEq (padBase64 s)) = s := by
  unfold padBase64
  have hmod : s.length % 4 = 0 ∨ s.length % 4 = 2 ∨ s.length % 4 = 3 := by omega
  rcases hmod with hm | hm | hm
  · simp [hm, stripOneEq_no_pad s h]
  · simp only [hm, show (2 == 0) = false by decide, Bool.false_eq_true, ite_false]
    have hr : List.replicate (4 - 2) (0x3d : UInt8) = [0x3d, 0x3d] := rfl
    rw [hr, show s ++ [0x3d, 0x3d] = (s ++ [0x3d]) ++ [0x3d] by simp]
    rw [stripOneEq_append_eq, stripOneEq_append_eq]
  · simp only [hm, show (3 == 0) = false by decide, Bool.false_eq_true, ite_false]
    have hr : List.replicate (4 - 3) (0x3d : UInt8) = [0x3d] := rfl
    rw [hr, stripOneEq_append_eq, stripOneEq_no_pad s h]

theorem padBase64_length (s : List UInt8) :
    (padBase64 s).length = ((s.length + 3) / 4) * 4 := by
  unfold padBase64
  by_cases h : s.length % 4 = 0
  · simp [h]; omega
  · simp [h]; omega

theorem encodeBase64_length (bs : List UInt8) :
    (encodeBase64 bs).length = ((bs.length + 2) / 3) * 4 := by
  unfold encodeBase64
  obtain ⟨ys, hys⟩ := convertBits_pad_some 8 6 (by decide) (by decide) (bs.map UInt8.toNat)
  rw [hys, padBase64_length, List.length_map]
  have hlen := convertBits_pad_length 8 6 (by decide) (by decide) (bs.map UInt8.toNat) ys hys
  rw [List.length_map] at hlen
  rw [hlen]
  omega

theorem encodeBase64_length_mod4 (bs : List UInt8) :
    (encodeBase64 bs).length % 4 = 0 := by
  rw [encodeBase64_length]
  omega

theorem decodeBase64_encodeBase64 (bs : List UInt8) :
    decodeBase64 (encodeBase64 bs) = some bs := by
  obtain ⟨ys, hys, hrt⟩ := convertBits_8_6_roundtrip bs
  have hys_range := convertBits_range 8 6 true (bs.map UInt8.toNat) ys hys
  have hys_len := convertBits_pad_length 8 6 (by decide) (by decide) (bs.map UInt8.toNat) ys hys
  rw [List.length_map] at hys_len
  unfold encodeBase64 decodeBase64
  rw [hys]
  have hmod4 : (padBase64 (ys.map encodeBase64Char)).length % 4 = 0 := by
    rw [padBase64_length]; omega
  simp only [hmod4, bne_self_eq_false, Bool.false_eq_true, ite_false]
  have hnoeq : ∀ c ∈ ys.map encodeBase64Char, c ≠ 0x3d := by
    intro c hc
    simp only [List.mem_map] at hc
    rcases hc with ⟨y, hy, rfl⟩
    exact encodeBase64Char_ne_eq y (hys_range y hy)
  have hne1 : (ys.map encodeBase64Char).length % 4 ≠ 1 := by
    rw [List.length_map, hys_len]
    omega
  rw [stripTwoEq_padBase64 _ hnoeq hne1]
  rw [convertBitsWith_map_some 6 8 false decodeBase64Char encodeBase64Char ys (fun y hy =>
    decodeBase64Char_encodeBase64Char y (hys_range y hy))]
  rw [hrt]
  simp only [Option.some.injEq, List.map_map]
  have hid : (UInt8.ofNat ∘ UInt8.toNat) = id := by
    funext b
    simp [Function.comp]
  rw [hid, List.map_id]

theorem encodeBase64_injective (a b : List UInt8) (h : encodeBase64 a = encodeBase64 b) :
    a = b := by
  have h1 := congrArg decodeBase64 h
  rw [decodeBase64_encodeBase64, decodeBase64_encodeBase64] at h1
  exact Option.some.inj h1

theorem decodeBase64_bad_length (s : List UInt8) (h : s.length % 4 ≠ 0) :
    decodeBase64 s = none := by
  unfold decodeBase64
  have hne : (s.length % 4 != 0) = true := by simp [bne, h]
  simp [hne]

private theorem mapM_none_of_mem {α β : Type} (f : α → Option β) (xs : List α)
    (h : ∃ x ∈ xs, f x = none) : xs.mapM f = none := by
  induction xs with
  | nil => rcases h with ⟨x, hx, _⟩; simp at hx
  | cons a rest ih =>
    simp only [List.mapM_cons]
    rcases h with ⟨x, hx, hfx⟩
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hmem
    · rw [hfx]; rfl
    · cases fa : f a with
      | none => rfl
      | some v =>
        rw [ih ⟨x, hmem, hfx⟩]
        rfl

theorem decodeBase64_three_pads (prefixBytes : List UInt8) :
    decodeBase64 (prefixBytes ++ [0x3d, 0x3d, 0x3d]) = none := by
  unfold decodeBase64
  by_cases hmod : (prefixBytes ++ [0x3d, 0x3d, 0x3d]).length % 4 = 0
  · simp only [hmod, bne_self_eq_false, Bool.false_eq_true, ite_false]
    have heq : prefixBytes ++ [0x3d, 0x3d, 0x3d] = ((prefixBytes ++ [0x3d]) ++ [0x3d]) ++ [0x3d] := by simp
    rw [heq, stripOneEq_append_eq, stripOneEq_append_eq]
    unfold convertBitsWith
    have hnone : (prefixBytes ++ [0x3d]).mapM decodeBase64Char = none :=
      mapM_none_of_mem decodeBase64Char _ ⟨0x3d, by simp, decodeBase64Char_eq_none_for_pad⟩
    rw [hnone]
  · have hne : ((prefixBytes ++ [0x3d, 0x3d, 0x3d]).length % 4 != 0) = true := by
      simp only [bne_iff_ne, ne_eq]
      exact hmod
    rw [hne]
    rfl

theorem decodeBase64_invalid_char (s : List UInt8)
    (h : ∃ c ∈ stripOneEq (stripOneEq s), decodeBase64Char c = none) :
    decodeBase64 s = none := by
  unfold decodeBase64
  split
  · rfl
  · dsimp only
    unfold convertBitsWith
    rw [mapM_none_of_mem decodeBase64Char _ h]

theorem decodeBase64_nonzero_pad_rejected :
    decodeBase64 [0x41, 0x42, 0x3d, 0x3d] = none := by
  unfold decodeBase64
  have h1 : ([0x41, 0x42, 0x3d, 0x3d] : List UInt8).length % 4 = 0 := rfl
  have h2 : stripOneEq (stripOneEq ([0x41, 0x42, 0x3d, 0x3d] : List UInt8)) = [0x41, 0x42] := rfl
  simp only [h1, bne_self_eq_false, Bool.false_eq_true, ite_false, h2]
  unfold convertBitsWith
  have h3 : ([0x41, 0x42] : List UInt8).mapM decodeBase64Char = some [0, 1] := by decide
  rw [h3]
  dsimp only
  have h4 : convertBits 6 8 false [0, 1] = none := by
    apply convertBits_nopad_rejects_nonzero_pad 6 8 (by decide) (by decide) [0, 1] (by decide)
    refine ⟨[0], 4, by decide, ?_, by decide⟩
    decide
  rw [h4]

end StrEncodings
