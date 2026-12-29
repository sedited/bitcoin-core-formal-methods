import ConvertBits

namespace StrEncodings

def encodeBase32Char (v : Nat) : UInt8 :=
  if v < 26 then UInt8.ofNat (97 + v)
  else if v < 32 then UInt8.ofNat (50 + (v - 26))
  else 0

def decodeBase32Char (c : UInt8) : Option Nat :=
  let n := c.toNat
  if 97 ≤ n && n ≤ 122 then some (n - 97)
  else if 65 ≤ n && n ≤ 90 then some (n - 65)
  else if 50 ≤ n && n ≤ 55 then some (n - 50 + 26)
  else none

def padBase32 (s : List UInt8) : List UInt8 :=
  let rem := s.length % 8
  if rem == 0 then s else s ++ List.replicate (8 - rem) 0x3d

def encodeBase32 (input : List UInt8) (pad : Bool := true) : List UInt8 :=
  match convertBits 8 5 true (input.map UInt8.toNat) with
  | none => []
  | some vs =>
    let raw := vs.map encodeBase32Char
    if pad then padBase32 raw else raw

def stripOneEq32 (s : List UInt8) : List UInt8 :=
  match s.getLast? with
  | some 0x3d => s.dropLast
  | _ => s

def stripTwoEq32 (s : List UInt8) : List UInt8 :=
  if s.length ≥ 2 && s.getD (s.length - 2) 0 == 0x3d && s.getD (s.length - 1) 0 == 0x3d then
    s.take (s.length - 2)
  else
    s

def stripBase32Padding (s : List UInt8) : List UInt8 :=
  let s1 := stripOneEq32 s
  let s2 := stripTwoEq32 s1
  let s3 := stripOneEq32 s2
  stripTwoEq32 s3

def decodeBase32 (input : List UInt8) : Option (List UInt8) :=
  if input.length % 8 != 0 then none
  else
    let stripped := stripBase32Padding input
    match convertBitsWith 5 8 false decodeBase32Char stripped with
    | none => none
    | some ns => some (ns.map UInt8.ofNat)

theorem decodeBase32Char_encodeBase32Char (v : Nat) (hv : v < 32) :
    decodeBase32Char (encodeBase32Char v) = some v := by
  have : ∀ k : Fin 32, decodeBase32Char (encodeBase32Char k.val) = some k.val := by decide
  exact this ⟨v, hv⟩

theorem encodeBase32Char_ne_eq (v : Nat) (hv : v < 32) :
    encodeBase32Char v ≠ 0x3d := by
  have : ∀ k : Fin 32, encodeBase32Char k.val ≠ 0x3d := by decide
  exact this ⟨v, hv⟩

theorem decodeBase32Char_case_insensitive (c : UInt8) (h : 65 ≤ c.toNat ∧ c.toNat ≤ 90) :
    decodeBase32Char c = decodeBase32Char (UInt8.ofNat (c.toNat + 32)) := by
  have : ∀ b : UInt8, (65 ≤ b.toNat ∧ b.toNat ≤ 90) →
      decodeBase32Char b = decodeBase32Char (UInt8.ofNat (b.toNat + 32)) := by decide
  exact this c h

theorem padBase32_length (s : List UInt8) :
    (padBase32 s).length = ((s.length + 7) / 8) * 8 := by
  unfold padBase32
  by_cases h : s.length % 8 = 0
  · simp [h]; omega
  · simp [h]; omega

theorem encodeBase32_length_pad (bs : List UInt8) :
    (encodeBase32 bs true).length = ((bs.length + 4) / 5) * 8 := by
  unfold encodeBase32
  obtain ⟨ys, hys⟩ := convertBits_pad_some 8 5 (by decide) (by decide) (bs.map UInt8.toNat)
  rw [hys]
  simp only [ite_true, padBase32_length, List.length_map]
  have hlen := convertBits_pad_length 8 5 (by decide) (by decide) (bs.map UInt8.toNat) ys hys
  rw [List.length_map] at hlen
  rw [hlen]
  omega

theorem encodeBase32_length_nopad (bs : List UInt8) :
    (encodeBase32 bs false).length = (bs.length * 8 + 4) / 5 := by
  unfold encodeBase32
  obtain ⟨ys, hys⟩ := convertBits_pad_some 8 5 (by decide) (by decide) (bs.map UInt8.toNat)
  rw [hys]
  simp only [Bool.false_eq_true, ite_false, List.length_map]
  have hlen := convertBits_pad_length 8 5 (by decide) (by decide) (bs.map UInt8.toNat) ys hys
  rw [List.length_map] at hlen
  exact hlen

private theorem stripOneEq32_no_pad (s : List UInt8) (h : ∀ c ∈ s, c ≠ 0x3d) :
    stripOneEq32 s = s := by
  unfold stripOneEq32
  cases hlast : s.getLast? with
  | none => rfl
  | some c =>
    have hne : c ≠ 0x3d := h c (List.mem_of_getLast? hlast)
    cases c with
    | ofBitVec bv =>
      by_cases heq : UInt8.ofBitVec bv = 0x3d
      · exact absurd heq hne
      · simp [heq]

private theorem stripOneEq32_append_eq (s : List UInt8) :
    stripOneEq32 (s ++ [0x3d]) = s := by
  simp [stripOneEq32]

private theorem getD_append_right_eq (s t : List UInt8) (i : Nat) (hi : s.length ≤ i) :
    (s ++ t).getD i 0 = t.getD (i - s.length) 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right hi]

private theorem stripTwoEq32_no_pad (s : List UInt8) (h : ∀ c ∈ s, c ≠ 0x3d) :
    stripTwoEq32 s = s := by
  unfold stripTwoEq32
  by_cases hge : s.length ≥ 2
  · have hlt : s.length - 1 < s.length := by omega
    have hmem : s[s.length - 1]'hlt ∈ s := List.getElem_mem hlt
    have hne : s[s.length - 1]'hlt ≠ 0x3d := h _ hmem
    have hget : s.getD (s.length - 1) 0 = s[s.length - 1]'hlt := by
      simp [List.getD_eq_getElem?_getD, hlt]
    rw [hget]
    simp [hne]
  · simp [hge]

private theorem stripTwoEq32_append_eq2 (s : List UInt8) :
    stripTwoEq32 (s ++ [0x3d, 0x3d]) = s := by
  unfold stripTwoEq32
  have hlen : (s ++ [0x3d, 0x3d]).length = s.length + 2 := by simp
  rw [hlen]
  have h1 : (s ++ [0x3d, 0x3d]).getD (s.length + 2 - 2) 0 = 0x3d := by
    rw [show s.length + 2 - 2 = s.length by omega, getD_append_right_eq s _ _ (Nat.le_refl _)]
    simp
  have h2 : (s ++ [0x3d, 0x3d]).getD (s.length + 2 - 1) 0 = 0x3d := by
    rw [show s.length + 2 - 1 = s.length + 1 by omega, getD_append_right_eq s _ _ (by omega)]
    simp
  simp only [Nat.le_add_left, decide_true, h1, h2, beq_self_eq_true, Bool.and_self, ite_true]
  simp

theorem stripBase32Padding_valid (s : List UInt8) (h : ∀ c ∈ s, c ≠ 0x3d)
    (hrem : s.length % 8 = 0 ∨ s.length % 8 = 2 ∨ s.length % 8 = 4 ∨ s.length % 8 = 5 ∨ s.length % 8 = 7) :
    stripBase32Padding (padBase32 s) = s := by
  unfold padBase32 stripBase32Padding
  rcases hrem with hm | hm | hm | hm | hm
  · simp only [hm, beq_self_eq_true, ite_true]
    rw [stripOneEq32_no_pad s h, stripTwoEq32_no_pad s h, stripOneEq32_no_pad s h, stripTwoEq32_no_pad s h]
  · simp only [hm, show (2 == 0) = false by decide, Bool.false_eq_true, ite_false]
    have hr : List.replicate (8 - 2) (0x3d : UInt8) = [0x3d, 0x3d, 0x3d, 0x3d, 0x3d, 0x3d] := rfl
    rw [hr]
    have ha : s ++ [0x3d, 0x3d, 0x3d, 0x3d, 0x3d, 0x3d] =
        ((((s ++ [0x3d, 0x3d]) ++ [0x3d]) ++ [0x3d, 0x3d]) ++ [0x3d]) := by simp
    rw [ha, stripOneEq32_append_eq, stripTwoEq32_append_eq2, stripOneEq32_append_eq, stripTwoEq32_append_eq2]
  · simp only [hm, show (4 == 0) = false by decide, Bool.false_eq_true, ite_false]
    have hr : List.replicate (8 - 4) (0x3d : UInt8) = [0x3d, 0x3d, 0x3d, 0x3d] := rfl
    rw [hr]
    have ha : s ++ [0x3d, 0x3d, 0x3d, 0x3d] = (((s ++ [0x3d]) ++ [0x3d, 0x3d]) ++ [0x3d]) := by simp
    rw [ha, stripOneEq32_append_eq, stripTwoEq32_append_eq2, stripOneEq32_append_eq, stripTwoEq32_no_pad s h]
  · simp only [hm, show (5 == 0) = false by decide, Bool.false_eq_true, ite_false]
    have hr : List.replicate (8 - 5) (0x3d : UInt8) = [0x3d, 0x3d, 0x3d] := rfl
    rw [hr]
    have ha : s ++ [0x3d, 0x3d, 0x3d] = ((s ++ [0x3d, 0x3d]) ++ [0x3d]) := by simp
    rw [ha, stripOneEq32_append_eq, stripTwoEq32_append_eq2, stripOneEq32_no_pad s h, stripTwoEq32_no_pad s h]
  · simp only [hm, show (7 == 0) = false by decide, Bool.false_eq_true, ite_false]
    have hr : List.replicate (8 - 7) (0x3d : UInt8) = [0x3d] := rfl
    rw [hr, stripOneEq32_append_eq, stripTwoEq32_no_pad s h, stripOneEq32_no_pad s h, stripTwoEq32_no_pad s h]

theorem decodeBase32_encodeBase32_pad (bs : List UInt8) :
    decodeBase32 (encodeBase32 bs true) = some bs := by
  obtain ⟨ys, hys, hrt⟩ := convertBits_8_5_roundtrip bs
  have hys_range := convertBits_range 8 5 true (bs.map UInt8.toNat) ys hys
  have hys_len := convertBits_pad_length 8 5 (by decide) (by decide) (bs.map UInt8.toNat) ys hys
  rw [List.length_map] at hys_len
  unfold encodeBase32 decodeBase32
  rw [hys]
  simp only [ite_true]
  have hmod8 : (padBase32 (ys.map encodeBase32Char)).length % 8 = 0 := by
    rw [padBase32_length]; omega
  simp only [hmod8, bne_self_eq_false, Bool.false_eq_true, ite_false]
  have hnoeq : ∀ c ∈ ys.map encodeBase32Char, c ≠ 0x3d := by
    intro c hc
    simp only [List.mem_map] at hc
    rcases hc with ⟨y, hy, rfl⟩
    exact encodeBase32Char_ne_eq y (hys_range y hy)
  have hrem : (ys.map encodeBase32Char).length % 8 = 0 ∨
      (ys.map encodeBase32Char).length % 8 = 2 ∨
      (ys.map encodeBase32Char).length % 8 = 4 ∨
      (ys.map encodeBase32Char).length % 8 = 5 ∨
      (ys.map encodeBase32Char).length % 8 = 7 := by
    rw [List.length_map, hys_len]
    omega
  rw [stripBase32Padding_valid _ hnoeq hrem]
  rw [convertBitsWith_map_some 5 8 false decodeBase32Char encodeBase32Char ys (fun y hy =>
    decodeBase32Char_encodeBase32Char y (hys_range y hy))]
  rw [hrt]
  simp only [Option.some.injEq, List.map_map]
  have hid : (UInt8.ofNat ∘ UInt8.toNat) = id := by
    funext b
    simp [Function.comp]
  rw [hid, List.map_id]

theorem decodeBase32_encodeBase32_nopad_mod5 (bs : List UInt8) (h : bs.length % 5 = 0) :
    decodeBase32 (encodeBase32 bs false) = some bs := by
  have heq : encodeBase32 bs false = encodeBase32 bs true := by
    unfold encodeBase32
    obtain ⟨ys, hys⟩ := convertBits_pad_some 8 5 (by decide) (by decide) (bs.map UInt8.toNat)
    rw [hys]
    simp only [Bool.false_eq_true, ite_false, ite_true]
    have hlen := convertBits_pad_length 8 5 (by decide) (by decide) (bs.map UInt8.toNat) ys hys
    rw [List.length_map] at hlen
    unfold padBase32
    have hm : (ys.map encodeBase32Char).length % 8 = 0 := by
      rw [List.length_map, hlen]; omega
    simp only [hm, beq_self_eq_true, ite_true]
  rw [heq]
  exact decodeBase32_encodeBase32_pad bs

theorem decodeBase32_encodeBase32_nopad_not_mod5 (bs : List UInt8) (h : bs.length % 5 ≠ 0) :
    decodeBase32 (encodeBase32 bs false) = none := by
  unfold decodeBase32
  have hlen := encodeBase32_length_nopad bs
  have hne : (encodeBase32 bs false).length % 8 ≠ 0 := by omega
  have hbne : ((encodeBase32 bs false).length % 8 != 0) = true := by simp [bne, hne]
  simp [hbne]

theorem encodeBase32_pad_injective (a b : List UInt8)
    (h : encodeBase32 a true = encodeBase32 b true) : a = b := by
  have h1 := congrArg decodeBase32 h
  rw [decodeBase32_encodeBase32_pad, decodeBase32_encodeBase32_pad] at h1
  exact Option.some.inj h1

theorem decodeBase32_bad_length (s : List UInt8) (h : s.length % 8 ≠ 0) :
    decodeBase32 s = none := by
  unfold decodeBase32
  have hne : (s.length % 8 != 0) = true := by simp [bne, h]
  simp [hne]

theorem decodeBase32_two_pads_rejected :
    decodeBase32 [0x61, 0x61, 0x61, 0x61, 0x61, 0x61, 0x3d, 0x3d] = none := by
  unfold decodeBase32
  have h1 : ([0x61, 0x61, 0x61, 0x61, 0x61, 0x61, 0x3d, 0x3d] : List UInt8).length % 8 = 0 := rfl
  have h2 : stripBase32Padding ([0x61, 0x61, 0x61, 0x61, 0x61, 0x61, 0x3d, 0x3d] : List UInt8) =
      [0x61, 0x61, 0x61, 0x61, 0x61, 0x61] := rfl
  simp only [h1, bne_self_eq_false, Bool.false_eq_true, ite_false, h2]
  unfold convertBitsWith
  have h3 : ([0x61, 0x61, 0x61, 0x61, 0x61, 0x61] : List UInt8).mapM decodeBase32Char = some [0, 0, 0, 0, 0, 0] := by decide
  rw [h3]
  dsimp only
  have h4 := convertBits_nopad_rejects_excess_bits 5 8 (by decide) (by decide) [0, 0, 0, 0, 0, 0] (by decide)
  rw [h4]

theorem decodeBase32_five_pads_rejected :
    decodeBase32 [0x61, 0x61, 0x61, 0x3d, 0x3d, 0x3d, 0x3d, 0x3d] = none := by
  unfold decodeBase32
  have h1 : ([0x61, 0x61, 0x61, 0x3d, 0x3d, 0x3d, 0x3d, 0x3d] : List UInt8).length % 8 = 0 := rfl
  have h2 : stripBase32Padding ([0x61, 0x61, 0x61, 0x3d, 0x3d, 0x3d, 0x3d, 0x3d] : List UInt8) =
      [0x61, 0x61, 0x61, 0x3d] := rfl
  simp only [h1, bne_self_eq_false, Bool.false_eq_true, ite_false, h2]
  unfold convertBitsWith
  have h3 : ([0x61, 0x61, 0x61, 0x3d] : List UInt8).mapM decodeBase32Char = none := by decide
  rw [h3]

end StrEncodings
