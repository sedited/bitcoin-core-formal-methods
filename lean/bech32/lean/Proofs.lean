import Bech32

namespace Bech32

private theorem ui8_upper_lower_toNat (c : UInt8) (h1 : 65 ≤ c) (h2 : c ≤ 90) :
    (c - 65 + 97).toNat = c.toNat + 32 := by
  have hc1 : 65 ≤ c.toNat := h1
  have hc2 : c.toNat ≤ 90 := h2
  have hsub : (c - 65).toNat = c.toNat - 65 := UInt8.toNat_sub_of_le c 65 h1
  have h97 : (97 : UInt8).toNat = 97 := rfl
  rw [UInt8.toNat_add, hsub, h97]
  omega

theorem lowerCase_idempotent (c : UInt8) : lowerCase (lowerCase c) = lowerCase c := by
  unfold lowerCase
  by_cases h : (65 ≤ c && c ≤ 90) = true
  · simp only [h, ↓reduceIte]
    have hpair : 65 ≤ c ∧ c ≤ 90 := by simpa [Bool.and_eq_true] using h
    have hval := ui8_upper_lower_toNat c hpair.1 hpair.2
    have hc1 : 65 ≤ c.toNat := hpair.1
    have hnot : (65 ≤ c - 65 + 97 && c - 65 + 97 ≤ 90) = false := by
      simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
      right
      intro hle
      have : (c - 65 + 97).toNat ≤ 90 := hle
      omega
    simp [hnot]
  · simp [h]

theorem lowerCase_of_not_upper (c : UInt8) (h : ¬(65 ≤ c ∧ c ≤ 90)) : lowerCase c = c := by
  unfold lowerCase
  have h' : (65 ≤ c && c ≤ 90) = false := by
    simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
    by_cases h1 : 65 ≤ c
    · right; intro h2; exact h ⟨h1, h2⟩
    · left; exact h1
  simp [h']

theorem lowerCase_not_upper (c : UInt8) : ¬(65 ≤ lowerCase c ∧ lowerCase c ≤ 90) := by
  unfold lowerCase
  by_cases h : (65 ≤ c && c ≤ 90) = true
  · simp only [h, ↓reduceIte]
    have hpair : 65 ≤ c ∧ c ≤ 90 := by simpa [Bool.and_eq_true] using h
    have hval := ui8_upper_lower_toNat c hpair.1 hpair.2
    have hc1 : 65 ≤ c.toNat := hpair.1
    intro ⟨_, hhi⟩
    have : (c - 65 + 97).toNat ≤ 90 := hhi
    omega
  · simp only [h]
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact h

theorem charset_size : charset.size = 32 := by decide

theorem charsetRev_lowerCase (c : UInt8) : charsetRev (lowerCase c) = charsetRev c := by
  unfold charsetRev
  rw [lowerCase_idempotent]

private theorem charsetRev_charsetByte_fin : ∀ i : Fin 32,
    charsetRev (charsetByte (UInt8.ofNat i.val)) = some (UInt8.ofNat i.val) := by
  decide

theorem charsetRev_charsetByte (v : UInt8) (hv : v.toNat < 32) :
    charsetRev (charsetByte v) = some v := by
  have h := charsetRev_charsetByte_fin ⟨v.toNat, hv⟩
  simpa [UInt8.ofNat_toNat] using h

private theorem charsetByte_props_fin : ∀ i : Fin 32,
    let b := charsetByte (UInt8.ofNat i.val)
    33 ≤ b ∧ b ≤ 126 ∧ ¬(65 ≤ b ∧ b ≤ 90) ∧ b ≠ separator := by
  decide

theorem charsetByte_valid_lower (v : UInt8) (hv : v.toNat < 32) :
    33 ≤ charsetByte v ∧ charsetByte v ≤ 126 ∧
    ¬(65 ≤ charsetByte v ∧ charsetByte v ≤ 90) ∧ charsetByte v ≠ separator := by
  have h := charsetByte_props_fin ⟨v.toNat, hv⟩
  simpa [UInt8.ofNat_toNat] using h

theorem charsetRev_lt_32 (c v : UInt8) (h : charsetRev c = some v) : v.toNat < 32 := by
  unfold charsetRev charsetRevLower at h
  split at h <;> cases h <;> decide

theorem checkCharactersAux_append_errs (s : List UInt8) (idx : Nat) (lo hi : Bool) (errs : List Nat) :
    (checkCharactersAux s idx lo hi errs).length ≥ errs.length := by
  induction s generalizing idx lo hi errs with
  | nil => simp [checkCharactersAux]
  | cons c cs ih =>
    unfold checkCharactersAux
    split
    · split
      · have := ih (idx + 1) lo hi (idx :: errs); simp at this; omega
      · exact ih (idx + 1) true hi errs
    · split
      · split
        · have := ih (idx + 1) lo hi (idx :: errs); simp at this; omega
        · exact ih (idx + 1) lo true errs
      · split
        · have := ih (idx + 1) lo hi (idx :: errs); simp at this; omega
        · exact ih (idx + 1) lo hi errs

theorem checkCharactersAux_valid_lower (s : List UInt8) (idx : Nat) (lo : Bool)
    (hvalid : ∀ c ∈ s, 33 ≤ c ∧ c ≤ 126 ∧ ¬(65 ≤ c ∧ c ≤ 90)) :
    checkCharactersAux s idx lo false [] = [] := by
  induction s generalizing idx lo with
  | nil => rfl
  | cons c cs ih =>
    have hc := hvalid c (List.mem_cons_self ..)
    have hcs : ∀ x ∈ cs, 33 ≤ x ∧ x ≤ 126 ∧ ¬(65 ≤ x ∧ x ≤ 90) :=
      fun x hx => hvalid x (List.mem_cons_of_mem c hx)
    unfold checkCharactersAux
    by_cases hlo : 97 ≤ c && c ≤ 122
    · simp [hlo, ih (idx + 1) true hcs]
    · have hhi : (65 ≤ c && c ≤ 90) = false := by
        simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
        by_cases h1 : 65 ≤ c
        · right; intro h2; exact hc.2.2 ⟨h1, h2⟩
        · left; exact h1
      have hrange : (c < 33 || c > 126) = false := by
        simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]
        exact ⟨UInt8.not_lt.mpr hc.1, UInt8.not_lt.mpr hc.2.1⟩
      simp [hlo, hhi, hrange, ih (idx + 1) lo hcs]

theorem checkCharacters_valid_lower (s : List UInt8)
    (hvalid : ∀ c ∈ s, 33 ≤ c ∧ c ≤ 126 ∧ ¬(65 ≤ c ∧ c ≤ 90)) :
    checkCharacters s = (true, []) := by
  unfold checkCharacters
  rw [checkCharactersAux_valid_lower s 0 false hvalid]
  rfl

theorem checkCharactersAux_nonempty_of_out_of_range (s : List UInt8) (idx : Nat) (lo hi : Bool) (errs : List Nat)
    (h : ∃ c ∈ s, c < 33 ∨ c > 126) :
    (checkCharactersAux s idx lo hi errs).length ≥ 1 := by
  induction s generalizing idx lo hi errs with
  | nil => rcases h with ⟨_, hmem, _⟩; simp at hmem
  | cons c cs ih =>
    rcases h with ⟨x, hmem, hx⟩
    rcases List.mem_cons.mp hmem with rfl | hmem'
    · have hnotlo : (97 ≤ x && x ≤ 122) = false := by
        simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
        rcases hx with hlt | hgt
        · left; intro hle; have : x.toNat < 33 := hlt; have : 97 ≤ x.toNat := hle; omega
        · right; intro hle; have : 126 < x.toNat := hgt; have : x.toNat ≤ 122 := hle; omega
      have hnothi : (65 ≤ x && x ≤ 90) = false := by
        simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
        rcases hx with hlt | hgt
        · left; intro hle; have : x.toNat < 33 := hlt; have : 65 ≤ x.toNat := hle; omega
        · right; intro hle; have : 126 < x.toNat := hgt; have : x.toNat ≤ 90 := hle; omega
      have hoor : (x < 33 || x > 126) = true := by
        simp only [Bool.or_eq_true, decide_eq_true_eq]; exact hx
      unfold checkCharactersAux
      simp only [hnotlo, Bool.false_eq_true, ↓reduceIte, hnothi, hoor]
      have hlen := checkCharactersAux_append_errs cs (idx + 1) lo hi (idx :: errs)
      simp only [List.length_cons] at hlen
      omega
    · unfold checkCharactersAux
      split
      · split
        · exact ih (idx + 1) lo hi (idx :: errs) ⟨x, hmem', hx⟩
        · exact ih (idx + 1) true hi errs ⟨x, hmem', hx⟩
      · split
        · split
          · exact ih (idx + 1) lo hi (idx :: errs) ⟨x, hmem', hx⟩
          · exact ih (idx + 1) lo true errs ⟨x, hmem', hx⟩
        · split
          · exact ih (idx + 1) lo hi (idx :: errs) ⟨x, hmem', hx⟩
          · exact ih (idx + 1) lo hi errs ⟨x, hmem', hx⟩

theorem checkCharacters_rejects_out_of_range (s : List UInt8)
    (h : ∃ c ∈ s, c < 33 ∨ c > 126) : (checkCharacters s).1 = false := by
  unfold checkCharacters
  have hlen := checkCharactersAux_nonempty_of_out_of_range s 0 false false [] h
  cases heq : checkCharactersAux s 0 false false [] with
  | nil => rw [heq] at hlen; simp at hlen
  | cons _ _ => rfl

theorem checkCharactersAux_nonempty_of_lower_when_upper (s : List UInt8) (idx : Nat) (lo : Bool) (errs : List Nat)
    (h : ∃ c ∈ s, 97 ≤ c ∧ c ≤ 122) :
    (checkCharactersAux s idx lo true errs).length ≥ 1 := by
  induction s generalizing idx lo errs with
  | nil => rcases h with ⟨_, hmem, _⟩; simp at hmem
  | cons c cs ih =>
    rcases h with ⟨x, hmem, hx⟩
    rcases List.mem_cons.mp hmem with rfl | hmem'
    · have hlo : (97 ≤ x && x ≤ 122) = true := by
        simp only [Bool.and_eq_true, decide_eq_true_eq]; exact hx
      unfold checkCharactersAux
      simp only [hlo, ↓reduceIte]
      have hlen := checkCharactersAux_append_errs cs (idx + 1) lo true (idx :: errs)
      simp only [List.length_cons] at hlen
      omega
    · unfold checkCharactersAux
      split
      · simp only [↓reduceIte]
        have hlen := checkCharactersAux_append_errs cs (idx + 1) lo true (idx :: errs)
        simp only [List.length_cons] at hlen
        omega
      · split
        · split
          · exact ih (idx + 1) lo (idx :: errs) ⟨x, hmem', hx⟩
          · exact ih (idx + 1) lo errs ⟨x, hmem', hx⟩
        · split
          · exact ih (idx + 1) lo (idx :: errs) ⟨x, hmem', hx⟩
          · exact ih (idx + 1) lo errs ⟨x, hmem', hx⟩

theorem checkCharactersAux_nonempty_of_upper_when_lower (s : List UInt8) (idx : Nat) (hi : Bool) (errs : List Nat)
    (h : ∃ c ∈ s, 65 ≤ c ∧ c ≤ 90) :
    (checkCharactersAux s idx true hi errs).length ≥ 1 := by
  induction s generalizing idx hi errs with
  | nil => rcases h with ⟨_, hmem, _⟩; simp at hmem
  | cons c cs ih =>
    rcases h with ⟨x, hmem, hx⟩
    rcases List.mem_cons.mp hmem with rfl | hmem'
    · have hnotlo : (97 ≤ x && x ≤ 122) = false := by
        simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
        left; intro hle; have : x.toNat ≤ 90 := hx.2; have : 97 ≤ x.toNat := hle; omega
      have hhi : (65 ≤ x && x ≤ 90) = true := by
        simp only [Bool.and_eq_true, decide_eq_true_eq]; exact hx
      unfold checkCharactersAux
      simp only [hnotlo, Bool.false_eq_true, ↓reduceIte, hhi]
      have hlen := checkCharactersAux_append_errs cs (idx + 1) true hi (idx :: errs)
      simp only [List.length_cons] at hlen
      omega
    · unfold checkCharactersAux
      split
      · split
        · exact ih (idx + 1) hi (idx :: errs) ⟨x, hmem', hx⟩
        · exact ih (idx + 1) hi errs ⟨x, hmem', hx⟩
      · split
        · simp only [↓reduceIte]
          have hlen := checkCharactersAux_append_errs cs (idx + 1) true hi (idx :: errs)
          simp only [List.length_cons] at hlen
          omega
        · split
          · exact ih (idx + 1) hi (idx :: errs) ⟨x, hmem', hx⟩
          · exact ih (idx + 1) hi errs ⟨x, hmem', hx⟩

theorem checkCharactersAux_nonempty_of_mixed_case (s : List UInt8) (idx : Nat) (lo hi : Bool) (errs : List Nat)
    (hlo : ∃ c ∈ s, 97 ≤ c ∧ c ≤ 122)
    (hhi : ∃ c ∈ s, 65 ≤ c ∧ c ≤ 90) :
    (checkCharactersAux s idx lo hi errs).length ≥ 1 := by
  induction s generalizing idx lo hi errs with
  | nil => rcases hlo with ⟨_, hmem, _⟩; simp at hmem
  | cons c cs ih =>
    rcases hlo with ⟨x, hxmem, hx⟩
    rcases hhi with ⟨y, hymem, hy⟩
    unfold checkCharactersAux
    by_cases hclo : 97 ≤ c && c ≤ 122
    · simp only [hclo, ↓reduceIte]
      split
      · have hlen := checkCharactersAux_append_errs cs (idx + 1) lo hi (idx :: errs)
        simp only [List.length_cons] at hlen; omega
      · have hycs : y ∈ cs := by
          rcases List.mem_cons.mp hymem with rfl | hm
          · simp only [Bool.and_eq_true, decide_eq_true_eq] at hclo
            have : 97 ≤ y.toNat := hclo.1; have : y.toNat ≤ 90 := hy.2; omega
          · exact hm
        exact checkCharactersAux_nonempty_of_upper_when_lower cs (idx + 1) hi errs ⟨y, hycs, hy⟩
    · by_cases hchi : 65 ≤ c && c ≤ 90
      · simp only [hclo, Bool.false_eq_true, ↓reduceIte, hchi]
        split
        · have hlen := checkCharactersAux_append_errs cs (idx + 1) lo hi (idx :: errs)
          simp only [List.length_cons] at hlen; omega
        · have hxcs : x ∈ cs := by
            rcases List.mem_cons.mp hxmem with rfl | hm
            · simp only [Bool.and_eq_true, decide_eq_true_eq] at hchi
              have : 97 ≤ x.toNat := hx.1; have : x.toNat ≤ 90 := hchi.2; omega
            · exact hm
          exact checkCharactersAux_nonempty_of_lower_when_upper cs (idx + 1) lo errs ⟨x, hxcs, hx⟩
      · have hxcs : x ∈ cs := by
          rcases List.mem_cons.mp hxmem with rfl | hm
          · exfalso; apply hclo; simp only [Bool.and_eq_true, decide_eq_true_eq]; exact hx
          · exact hm
        have hycs : y ∈ cs := by
          rcases List.mem_cons.mp hymem with rfl | hm
          · exfalso; apply hchi; simp only [Bool.and_eq_true, decide_eq_true_eq]; exact hy
          · exact hm
        simp only [hclo, Bool.false_eq_true, ↓reduceIte, hchi]
        split
        · exact ih (idx + 1) lo hi (idx :: errs) ⟨x, hxcs, hx⟩ ⟨y, hycs, hy⟩
        · exact ih (idx + 1) lo hi errs ⟨x, hxcs, hx⟩ ⟨y, hycs, hy⟩

theorem checkCharacters_rejects_mixed_case (s : List UInt8)
    (hlo : ∃ c ∈ s, 97 ≤ c ∧ c ≤ 122)
    (hhi : ∃ c ∈ s, 65 ≤ c ∧ c ≤ 90) :
    (checkCharacters s).1 = false := by
  unfold checkCharacters
  have hlen := checkCharactersAux_nonempty_of_mixed_case s 0 false false [] hlo hhi
  cases heq : checkCharactersAux s 0 false false [] with
  | nil => rw [heq] at hlen; simp at hlen
  | cons _ _ => rfl

private theorem ui32_ext_bits (a b : UInt32)
    (h : ∀ i : Nat, i < 32 → a.toBitVec.getLsbD i = b.toBitVec.getLsbD i) : a = b := by
  apply UInt32.eq_of_toBitVec_eq
  exact BitVec.eq_of_getLsbD_eq h

private theorem ui32_shl_bits (a b : UInt32) (i : Nat) :
    (a <<< b).toBitVec.getLsbD i =
    (decide (i < 32) && !decide (i < b.toNat % 32) && a.toBitVec.getLsbD (i - b.toNat % 32)) := by
  rw [UInt32.toBitVec_shiftLeft, BitVec.shiftLeft_eq', BitVec.getLsbD_shiftLeft, BitVec.toNat_umod]
  rfl

private theorem ui32_shr_bits (a b : UInt32) (i : Nat) :
    (a >>> b).toBitVec.getLsbD i = a.toBitVec.getLsbD (b.toNat % 32 + i) := by
  rw [UInt32.toBitVec_shiftRight, BitVec.ushiftRight_eq', BitVec.getLsbD_ushiftRight, BitVec.toNat_umod]
  rfl

private theorem ui32_zero_bits (i : Nat) : (0 : UInt32).toBitVec.getLsbD i = false := by
  exact BitVec.getLsbD_zero

private theorem xor_interleave2 (a1 b1 a2 b2 : UInt32) :
    (a1 ^^^ b1) ^^^ (a2 ^^^ b2) = (a1 ^^^ a2) ^^^ (b1 ^^^ b2) := by
  rw [UInt32.xor_assoc, ← UInt32.xor_assoc b1 a2 b2, UInt32.xor_comm b1 a2,
      UInt32.xor_assoc a2 b1 b2, ← UInt32.xor_assoc]

private theorem ui32_and_xor_right (a b m : UInt32) : (a ^^^ b) &&& m = (a &&& m) ^^^ (b &&& m) := by
  apply ui32_ext_bits; intro i hi
  simp only [UInt32.toBitVec_and, UInt32.toBitVec_xor, BitVec.getLsbD_and, BitVec.getLsbD_xor]
  cases a.toBitVec.getLsbD i <;> cases b.toBitVec.getLsbD i <;> cases m.toBitVec.getLsbD i <;> rfl

private theorem ui32_shl_xor (a b k : UInt32) : (a ^^^ b) <<< k = (a <<< k) ^^^ (b <<< k) := by
  apply UInt32.eq_of_toBitVec_eq
  rw [UInt32.toBitVec_shiftLeft, UInt32.toBitVec_xor, UInt32.toBitVec_xor,
      UInt32.toBitVec_shiftLeft, UInt32.toBitVec_shiftLeft,
      BitVec.shiftLeft_eq', BitVec.shiftLeft_eq', BitVec.shiftLeft_eq',
      BitVec.shiftLeft_xor_distrib]

private theorem ui32_shr_xor (a b k : UInt32) : (a ^^^ b) >>> k = (a >>> k) ^^^ (b >>> k) := by
  apply UInt32.eq_of_toBitVec_eq
  rw [UInt32.toBitVec_shiftRight, UInt32.toBitVec_xor, UInt32.toBitVec_xor,
      UInt32.toBitVec_shiftRight, UInt32.toBitVec_shiftRight,
      BitVec.ushiftRight_eq', BitVec.ushiftRight_eq', BitVec.ushiftRight_eq',
      BitVec.ushiftRight_xor_distrib]

private theorem bit_ite_xor (a b g : UInt32) (s : Nat) (hs : s < 32) :
    (if ((a ^^^ b) &&& (1 <<< s.toUInt32)) != 0 then g else 0) =
    (if (a &&& (1 <<< s.toUInt32)) != 0 then g else 0) ^^^
    (if (b &&& (1 <<< s.toUInt32)) != 0 then g else 0) := by
  have hs_nat : s.toUInt32.toNat % 32 = s := by
    simp [Nat.mod_eq_of_lt (by omega : s < 2 ^ 32), Nat.mod_eq_of_lt hs]
  have hmask : ∀ x : UInt32, ((x &&& (1 <<< s.toUInt32)) != 0) = x.toBitVec.getLsbD s := by
    intro x
    have h1 : (x &&& (1 <<< s.toUInt32)) = 0 ↔ x.toBitVec.getLsbD s = false := by
      constructor
      · intro h0
        have := congrArg (fun u : UInt32 => u.toBitVec.getLsbD s) h0
        rw [UInt32.toBitVec_and, BitVec.getLsbD_and, ui32_shl_bits, hs_nat, ui32_zero_bits] at this
        simpa [hs] using this
      · intro hfalse
        apply ui32_ext_bits; intro i hi
        rw [UInt32.toBitVec_and, BitVec.getLsbD_and, ui32_shl_bits, hs_nat, ui32_zero_bits]
        by_cases heq : i = s
        · subst heq; simp [hfalse]
        · by_cases hlt : i < s
          · simp [hlt]
          · have hpos : i - s ≠ 0 := by omega
            have h1b : (1 : UInt32).toBitVec.getLsbD (i - s) = false := by
              change (1#32).getLsbD (i - s) = false
              simp [BitVec.getLsbD_one, hpos]
            rw [h1b]
            simp
    cases hx : x.toBitVec.getLsbD s
    · simp [h1.mpr hx]
    · have hne : (x &&& (1 <<< s.toUInt32)) ≠ 0 := by
        intro h0; have := h1.mp h0; rw [hx] at this; exact Bool.noConfusion this
      simp [hne]
  rw [hmask (a ^^^ b), hmask a, hmask b]
  simp only [UInt32.toBitVec_xor, BitVec.getLsbD_xor]
  cases a.toBitVec.getLsbD s <;> cases b.toBitVec.getLsbD s <;> simp

theorem polyModGen_xor (a b : UInt32) : polyModGen (a ^^^ b) = polyModGen a ^^^ polyModGen b := by
  unfold polyModGen
  have h0 : (if ((a ^^^ b) &&& 1) != 0 then (0x3b6a57b2 : UInt32) else 0) =
      (if (a &&& 1) != 0 then 0x3b6a57b2 else 0) ^^^ (if (b &&& 1) != 0 then 0x3b6a57b2 else 0) :=
    bit_ite_xor a b 0x3b6a57b2 0 (by omega)
  have h1 : (if ((a ^^^ b) &&& 2) != 0 then (0x26508e6d : UInt32) else 0) =
      (if (a &&& 2) != 0 then 0x26508e6d else 0) ^^^ (if (b &&& 2) != 0 then 0x26508e6d else 0) :=
    bit_ite_xor a b 0x26508e6d 1 (by omega)
  have h2 : (if ((a ^^^ b) &&& 4) != 0 then (0x1ea119fa : UInt32) else 0) =
      (if (a &&& 4) != 0 then 0x1ea119fa else 0) ^^^ (if (b &&& 4) != 0 then 0x1ea119fa else 0) :=
    bit_ite_xor a b 0x1ea119fa 2 (by omega)
  have h3 : (if ((a ^^^ b) &&& 8) != 0 then (0x3d4233dd : UInt32) else 0) =
      (if (a &&& 8) != 0 then 0x3d4233dd else 0) ^^^ (if (b &&& 8) != 0 then 0x3d4233dd else 0) :=
    bit_ite_xor a b 0x3d4233dd 3 (by omega)
  have h4 : (if ((a ^^^ b) &&& 16) != 0 then (0x2a1462b3 : UInt32) else 0) =
      (if (a &&& 16) != 0 then 0x2a1462b3 else 0) ^^^ (if (b &&& 16) != 0 then 0x2a1462b3 else 0) :=
    bit_ite_xor a b 0x2a1462b3 4 (by omega)
  rw [h0, h1, h2, h3, h4]
  let a0 := if (a &&& 1) != 0 then (0x3b6a57b2 : UInt32) else 0
  let b0 := if (b &&& 1) != 0 then (0x3b6a57b2 : UInt32) else 0
  let a1 := if (a &&& 2) != 0 then (0x26508e6d : UInt32) else 0
  let b1 := if (b &&& 2) != 0 then (0x26508e6d : UInt32) else 0
  let a2 := if (a &&& 4) != 0 then (0x1ea119fa : UInt32) else 0
  let b2 := if (b &&& 4) != 0 then (0x1ea119fa : UInt32) else 0
  let a3 := if (a &&& 8) != 0 then (0x3d4233dd : UInt32) else 0
  let b3 := if (b &&& 8) != 0 then (0x3d4233dd : UInt32) else 0
  let a4 := if (a &&& 16) != 0 then (0x2a1462b3 : UInt32) else 0
  let b4 := if (b &&& 16) != 0 then (0x2a1462b3 : UInt32) else 0
  change (a0 ^^^ b0) ^^^ (a1 ^^^ b1) ^^^ (a2 ^^^ b2) ^^^ (a3 ^^^ b3) ^^^ (a4 ^^^ b4) =
    (a0 ^^^ a1 ^^^ a2 ^^^ a3 ^^^ a4) ^^^ (b0 ^^^ b1 ^^^ b2 ^^^ b3 ^^^ b4)
  rw [xor_interleave2 a0 b0 a1 b1, xor_interleave2 _ _ a2 b2,
      xor_interleave2 _ _ a3 b3, xor_interleave2 _ _ a4 b4]

theorem polyModStep_xor (c1 c2 : UInt32) (v1 v2 : UInt8) :
    polyModStep (c1 ^^^ c2) (v1 ^^^ v2) = polyModStep c1 v1 ^^^ polyModStep c2 v2 := by
  unfold polyModStep
  rw [ui32_shr_xor, polyModGen_xor, ui32_and_xor_right, ui32_shl_xor, UInt8.toUInt32_xor]
  rw [xor_interleave2 ((c1 &&& 0x1ffffff) <<< 5) ((c2 &&& 0x1ffffff) <<< 5) v1.toUInt32 v2.toUInt32]
  exact xor_interleave2 _ _ (polyModGen (c1 >>> 25)) (polyModGen (c2 >>> 25))

theorem polyModFrom_append (c : UInt32) (xs ys : List UInt8) :
    polyModFrom c (xs ++ ys) = polyModFrom (polyModFrom c xs) ys := by
  simp [polyModFrom, List.foldl_append]

theorem polyModFrom_xor (c1 c2 : UInt32) (xs ys : List UInt8) (hlen : xs.length = ys.length) :
    polyModFrom (c1 ^^^ c2) (List.zipWith (· ^^^ ·) xs ys) =
    polyModFrom c1 xs ^^^ polyModFrom c2 ys := by
  induction xs generalizing c1 c2 ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons _ _ => simp at hlen
  | cons x xs ih =>
    cases ys with
    | nil => simp at hlen
    | cons y ys =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      simp only [List.zipWith_cons_cons, polyModFrom, List.foldl_cons]
      rw [polyModStep_xor]
      exact ih (polyModStep c1 x) (polyModStep c2 y) ys hlen

theorem polyMod_xor_diff (xs ys : List UInt8) (hlen : xs.length = ys.length) :
    polyMod xs ^^^ polyMod ys = polyModFrom 0 (List.zipWith (· ^^^ ·) xs ys) := by
  unfold polyMod
  have h := polyModFrom_xor 1 1 xs ys hlen
  rw [UInt32.xor_self] at h
  exact h.symm

private theorem ui32_shr30_xor (a b : UInt32) (ha : a >>> 30 = 0) (hb : b >>> 30 = 0) :
    (a ^^^ b) >>> 30 = 0 := by
  rw [ui32_shr_xor, ha, hb, UInt32.xor_zero]

private theorem ui32_shr30_ite (p : Bool) (g : UInt32) (hg : g >>> 30 = 0) :
    (if p then g else 0) >>> 30 = 0 := by
  cases p <;> simp [hg]

private theorem nat_testBit_false_of_lt (n k : Nat) (h : n < 2 ^ k) : Nat.testBit n k = false := by
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt h]
  rfl

private theorem mask25_shl5_shr30 (c : UInt32) : ((c &&& 0x1ffffff) <<< 5) >>> 30 = 0 := by
  apply ui32_ext_bits; intro i hi
  rw [ui32_shr_bits, ui32_shl_bits, ui32_zero_bits]
  have h30 : (30 : UInt32).toNat % 32 = 30 := rfl
  have h5 : (5 : UInt32).toNat % 32 = 5 := rfl
  rw [h30, h5, UInt32.toBitVec_and, BitVec.getLsbD_and]
  have hmask : (0x1ffffff : UInt32).toBitVec.getLsbD (30 + i - 5) = false := by
    change Nat.testBit 0x1ffffff (30 + i - 5) = false
    apply nat_testBit_false_of_lt
    have : 2 ^ 25 ≤ 2 ^ (30 + i - 5) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  rw [hmask, Bool.and_false, Bool.and_false]

private theorem ui8_toUInt32_shr30 (v : UInt8) : v.toUInt32 >>> 30 = 0 := by
  apply ui32_ext_bits; intro i hi
  rw [ui32_shr_bits, ui32_zero_bits]
  have h30 : (30 : UInt32).toNat % 32 = 30 := rfl
  rw [h30]
  have hlt : v.toUInt32.toNat < 256 := v.toBitVec.isLt
  change Nat.testBit v.toUInt32.toNat (30 + i) = false
  apply nat_testBit_false_of_lt
  have : 2 ^ 8 ≤ 2 ^ (30 + i) := Nat.pow_le_pow_right (by omega) (by omega)
  omega

theorem polyModStep_shr30 (c : UInt32) (v : UInt8) : polyModStep c v >>> 30 = 0 := by
  unfold polyModStep polyModGen
  apply ui32_shr30_xor
  · exact ui32_shr30_xor _ _ (mask25_shl5_shr30 c) (ui8_toUInt32_shr30 v)
  · apply ui32_shr30_xor
    · apply ui32_shr30_xor
      · apply ui32_shr30_xor
        · apply ui32_shr30_xor
          · exact ui32_shr30_ite _ _ (by decide)
          · exact ui32_shr30_ite _ _ (by decide)
        · exact ui32_shr30_ite _ _ (by decide)
      · exact ui32_shr30_ite _ _ (by decide)
    · exact ui32_shr30_ite _ _ (by decide)

theorem polyModFrom_shr30 (c : UInt32) (vs : List UInt8) (hc : c >>> 30 = 0) :
    polyModFrom c vs >>> 30 = 0 := by
  induction vs generalizing c with
  | nil => exact hc
  | cons v vs ih =>
    simp only [polyModFrom, List.foldl_cons]
    exact ih (polyModStep c v) (polyModStep_shr30 c v)

theorem polyMod_shr30 (vs : List UInt8) : polyMod vs >>> 30 = 0 :=
  polyModFrom_shr30 1 vs (by decide)

theorem encodingConstant_shr30 (enc : Encoding) : encodingConstant enc >>> 30 = 0 := by
  cases enc <;> decide

theorem encodingConstant_bech32_ne_bech32m :
    encodingConstant .bech32 ≠ encodingConstant .bech32m := by decide

private theorem mask31_toUInt8_toUInt32 (x : UInt32) :
    ((x &&& 31).toUInt8).toUInt32 = x &&& 31 := by
  have hle : (x &&& 31).toNat < 256 := by
    have h31 : (x &&& 31).toNat ≤ 31 := UInt32.and_le_right
    omega
  apply UInt32.eq_of_toBitVec_eq
  apply BitVec.eq_of_toNat_eq
  have h1 : (x &&& 31).toUInt8.toUInt32.toNat = (x &&& 31).toUInt8.toNat := rfl
  have h2 : (x &&& 31).toUInt8.toNat = (x &&& 31).toNat % 256 := rfl
  change (x &&& 31).toUInt8.toUInt32.toNat = (x &&& 31).toNat
  rw [h1, h2, Nat.mod_eq_of_lt hle]

private theorem ui32_getLsbD_mask31_ge5 (k : Nat) (hk : 5 ≤ k) :
    (31 : UInt32).toBitVec.getLsbD k = false := by
  change Nat.testBit 31 k = false
  apply nat_testBit_false_of_lt
  have : 2 ^ 5 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk
  omega

private theorem ui32_getLsbD_mask25_lt25 (i : Nat) (hi : i < 25) :
    (0x1ffffff : UInt32).toBitVec.getLsbD i = true := by
  change Nat.testBit (2 ^ 25 - 1) i = true
  rw [Nat.testBit_two_pow_sub_one]
  exact decide_eq_true hi

private theorem ui32_getLsbD_mask31_lt5 (i : Nat) (hi : i < 5) :
    (31 : UInt32).toBitVec.getLsbD i = true := by
  change Nat.testBit (2 ^ 5 - 1) i = true
  rw [Nat.testBit_two_pow_sub_one]
  exact decide_eq_true hi

private theorem polyModStep_of_shr25 (c : UInt32) (v : UInt8) (hc : c >>> 25 = 0) :
    polyModStep c v = (c <<< 5) ^^^ v.toUInt32 := by
  unfold polyModStep
  rw [hc]
  have hgen0 : polyModGen 0 = 0 := by decide
  rw [hgen0, UInt32.xor_zero]
  have hmask : c &&& 0x1ffffff = c := by
    apply ui32_ext_bits; intro i hi
    rw [UInt32.toBitVec_and, BitVec.getLsbD_and]
    by_cases hlt : i < 25
    · rw [ui32_getLsbD_mask25_lt25 i hlt, Bool.and_true]
    · have h0 : c.toBitVec.getLsbD i = false := by
        have := congrArg (fun u : UInt32 => u.toBitVec.getLsbD (i - 25)) hc
        rw [ui32_shr_bits, ui32_zero_bits] at this
        have h25 : (25 : UInt32).toNat % 32 = 25 := rfl
        rw [h25, show 25 + (i - 25) = i by omega] at this
        exact this
      simp [h0]
  rw [hmask]

private theorem ui32_shr25_of_lt (c : UInt32)
    (h : ∀ i : Nat, 25 ≤ i → i < 32 → c.toBitVec.getLsbD i = false) :
    c >>> 25 = 0 := by
  apply ui32_ext_bits; intro i hi
  rw [ui32_shr_bits, ui32_zero_bits]
  have h25 : (25 : UInt32).toNat % 32 = 25 := rfl
  rw [h25]
  by_cases hlt : 25 + i < 32
  · exact h (25 + i) (by omega) hlt
  · exact BitVec.getLsbD_of_ge c.toBitVec (25 + i) (by omega)

private theorem ui32_chunk_bits (x : UInt32) (k : UInt32) (hk : k.toNat < 32) (i : Nat) :
    ((x >>> k) &&& 31).toBitVec.getLsbD i =
    (if i < 5 then x.toBitVec.getLsbD (k.toNat + i) else false) := by
  rw [UInt32.toBitVec_and, BitVec.getLsbD_and, ui32_shr_bits, Nat.mod_eq_of_lt hk]
  by_cases h5 : i < 5
  · rw [ui32_getLsbD_mask31_lt5 i h5]; simp [h5]
  · rw [ui32_getLsbD_mask31_ge5 i (by omega)]; simp [h5]

private theorem pack_step_bits (acc : UInt32) (m : UInt32) (k : UInt32) (hk : k.toNat < 32)
    (w : Nat) (hw : w ≤ 25)
    (hacc : ∀ i : Nat, i < 32 → acc.toBitVec.getLsbD i =
      if i < w then m.toBitVec.getLsbD (k.toNat + 5 + i) else false) :
    ∀ i : Nat, i < 32 → (((acc <<< 5) ^^^ ((m >>> k) &&& 31)).toBitVec.getLsbD i =
      if i < w + 5 then m.toBitVec.getLsbD (k.toNat + i) else false) := by
  intro i hi
  rw [UInt32.toBitVec_xor, BitVec.getLsbD_xor, ui32_shl_bits, ui32_chunk_bits m k hk i]
  have h5 : (5 : UInt32).toNat % 32 = 5 := rfl
  rw [h5]
  by_cases hi5 : i < 5
  · have hiw : i < w + 5 := by omega
    simp [hi, hi5, hiw]
  · rw [hacc (i - 5) (by omega)]
    have hadd : k.toNat + 5 + (i - 5) = k.toNat + i := by omega
    by_cases hiw : i < w + 5
    · have hi5w : i - 5 < w := by omega
      simp [hi, hi5, hiw, hi5w, hadd]
    · have hi5w : ¬(i - 5 < w) := by omega
      simp [hi, hi5, hiw, hi5w]

theorem polyModFrom_zero_unpack30 (m : UInt32) (hm : m >>> 30 = 0) :
    polyModFrom 0 (unpack30 m) = m := by
  unfold unpack30 polyModFrom
  simp only [List.foldl_cons, List.foldl_nil]
  have b5 : polyModStep 0 ((m >>> 25 &&& 31).toUInt8) = (m >>> 25) &&& 31 := by
    rw [polyModStep_of_shr25 0 _ (by decide), mask31_toUInt8_toUInt32]
    have h0 : (0 : UInt32) <<< 5 = 0 := by decide
    rw [h0, UInt32.zero_xor]
  rw [b5]
  have h1 : ∀ i : Nat, i < 32 → (((m >>> 25) &&& 31).toBitVec.getLsbD i =
      if i < 5 then m.toBitVec.getLsbD (20 + 5 + i) else false) := by
    intro i hi; exact ui32_chunk_bits m 25 (by decide) i
  have h1_shr : ((m >>> 25) &&& 31) >>> 25 = 0 :=
    ui32_shr25_of_lt _ (fun i h25 hi => by rw [h1 i hi]; simp [show ¬(i < 5) by omega])
  rw [polyModStep_of_shr25 _ _ h1_shr, mask31_toUInt8_toUInt32]
  have h2 := pack_step_bits _ m 20 (by decide) 5 (by omega) h1
  have h2_shr := ui32_shr25_of_lt _ (fun i h25 hi => by rw [h2 i hi]; simp [show ¬(i < 10) by omega])
  rw [polyModStep_of_shr25 _ _ h2_shr, mask31_toUInt8_toUInt32]
  have h3 := pack_step_bits _ m 15 (by decide) 10 (by omega) h2
  have h3_shr := ui32_shr25_of_lt _ (fun i h25 hi => by rw [h3 i hi]; simp [show ¬(i < 15) by omega])
  rw [polyModStep_of_shr25 _ _ h3_shr, mask31_toUInt8_toUInt32]
  have h4 := pack_step_bits _ m 10 (by decide) 15 (by omega) h3
  have h4_shr := ui32_shr25_of_lt _ (fun i h25 hi => by rw [h4 i hi]; simp [show ¬(i < 20) by omega])
  rw [polyModStep_of_shr25 _ _ h4_shr, mask31_toUInt8_toUInt32]
  have h5 := pack_step_bits _ m 5 (by decide) 20 (by omega) h4
  have h5_shr := ui32_shr25_of_lt _ (fun i h25 hi => by rw [h5 i hi]; simp [show ¬(i < 25) by omega])
  rw [polyModStep_of_shr25 _ _ h5_shr, mask31_toUInt8_toUInt32]
  have h6 := pack_step_bits _ m 0 (by decide) 25 (by omega) h5
  have hm0 : m >>> 0 = m := by
    apply ui32_ext_bits; intro i hi
    rw [ui32_shr_bits]
    have h0n : (0 : UInt32).toNat % 32 = 0 := rfl
    rw [h0n, Nat.zero_add]
  apply ui32_ext_bits; intro i hi
  have h6' := h6 i hi
  rw [hm0] at h6'
  rw [h6']
  have h0nat : (0 : UInt32).toNat = 0 := rfl
  rw [h0nat, Nat.zero_add]
  by_cases h30 : i < 30
  · simp [h30]
  · simp only [h30, ↓reduceIte]
    have := congrArg (fun u : UInt32 => u.toBitVec.getLsbD (i - 30)) hm
    rw [ui32_shr_bits, ui32_zero_bits] at this
    have h30n : (30 : UInt32).toNat % 32 = 30 := rfl
    rw [h30n, show 30 + (i - 30) = i by omega] at this
    exact this.symm

theorem unpack30_length (m : UInt32) : (unpack30 m).length = 6 := rfl

theorem unpack30_lt_32 (m : UInt32) : ∀ v ∈ unpack30 m, v.toNat < 32 := by
  intro v hv
  have h1 : ∀ x : UInt32, ((x &&& 31).toUInt8).toNat < 32 := by
    intro x
    have hle : (x &&& 31).toNat ≤ 31 := UInt32.and_le_right
    change (x &&& 31).toNat % 256 < 32
    omega
  unfold unpack30 at hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> exact h1 _

theorem createChecksum_length (enc : Encoding) (hrp vals : List UInt8) :
    (createChecksum enc hrp vals).length = 6 :=
  unpack30_length _

theorem createChecksum_lt_32 (enc : Encoding) (hrp vals : List UInt8) :
    ∀ v ∈ createChecksum enc hrp vals, v.toNat < 32 :=
  unpack30_lt_32 _

theorem polyMod_prepare_createChecksum (enc : Encoding) (hrp vals : List UInt8) :
    polyMod (preparePolynomialCoefficients hrp (vals ++ createChecksum enc hrp vals)) =
    encodingConstant enc := by
  unfold preparePolynomialCoefficients createChecksum polyMod
  rw [← List.append_assoc, polyModFrom_append]
  let p := expandHRP hrp ++ vals
  let c := polyModFrom 1 p
  let zeros : List UInt8 := [0, 0, 0, 0, 0, 0]
  let mod : UInt32 := polyModFrom 1 (p ++ zeros) ^^^ encodingConstant enc
  change polyModFrom c (unpack30 mod) = encodingConstant enc
  have hmod_shr : mod >>> 30 = 0 :=
    ui32_shr30_xor _ _ (polyMod_shr30 (p ++ zeros)) (encodingConstant_shr30 enc)
  have hcs_len : (unpack30 mod).length = zeros.length := rfl
  have hzip : List.zipWith (· ^^^ ·) zeros (unpack30 mod) = unpack30 mod := by
    simp [zeros, unpack30]
  have hxor := polyModFrom_xor c 0 zeros (unpack30 mod) hcs_len.symm
  rw [hzip, UInt32.xor_zero] at hxor
  rw [hxor, polyModFrom_zero_unpack30 mod hmod_shr]
  have hcz : polyModFrom c zeros = polyModFrom 1 (p ++ zeros) := by
    rw [polyModFrom_append]
  rw [hcz]
  change polyModFrom 1 (p ++ zeros) ^^^ (polyModFrom 1 (p ++ zeros) ^^^ encodingConstant enc) =
    encodingConstant enc
  rw [← UInt32.xor_assoc, UInt32.xor_self, UInt32.zero_xor]

theorem verifyChecksum_iff_bech32 (hrp vals : List UInt8) :
    verifyChecksum hrp vals = .bech32 ↔
    polyMod (preparePolynomialCoefficients hrp vals) = encodingConstant .bech32 := by
  unfold verifyChecksum
  by_cases h1 : polyMod (preparePolynomialCoefficients hrp vals) = encodingConstant .bech32
  · simp [h1]
  · by_cases h2 : polyMod (preparePolynomialCoefficients hrp vals) = encodingConstant .bech32m
    · have hne : encodingConstant .bech32m ≠ encodingConstant .bech32 :=
        Ne.symm encodingConstant_bech32_ne_bech32m
      simp [h2, hne]
    · simp [h1, h2]

theorem verifyChecksum_iff_bech32m (hrp vals : List UInt8) :
    verifyChecksum hrp vals = .bech32m ↔
    polyMod (preparePolynomialCoefficients hrp vals) = encodingConstant .bech32m := by
  unfold verifyChecksum
  by_cases h1 : polyMod (preparePolynomialCoefficients hrp vals) = encodingConstant .bech32
  · have hne : encodingConstant .bech32 ≠ encodingConstant .bech32m := encodingConstant_bech32_ne_bech32m
    simp [h1, hne]
  · by_cases h2 : polyMod (preparePolynomialCoefficients hrp vals) = encodingConstant .bech32m
    · have hne : encodingConstant .bech32m ≠ encodingConstant .bech32 :=
        Ne.symm encodingConstant_bech32_ne_bech32m
      simp [h2, hne]
    · simp [h1, h2]

theorem verifyChecksum_createChecksum (enc : Encoding) (henc : enc = .bech32 ∨ enc = .bech32m)
    (hrp vals : List UInt8) :
    verifyChecksum hrp (vals ++ createChecksum enc hrp vals) = enc := by
  have hpm := polyMod_prepare_createChecksum enc hrp vals
  rcases henc with rfl | rfl
  · exact (verifyChecksum_iff_bech32 _ _).mpr hpm
  · exact (verifyChecksum_iff_bech32m _ _).mpr hpm

theorem bech32_bech32m_disjoint (hrp vals : List UInt8) :
    ¬(polyMod (preparePolynomialCoefficients hrp vals) = encodingConstant .bech32 ∧
      polyMod (preparePolynomialCoefficients hrp vals) = encodingConstant .bech32m) := by
  intro ⟨h1, h2⟩
  exact encodingConstant_bech32_ne_bech32m (h1.symm.trans h2)

theorem createChecksum_bech32_ne_bech32m (hrp vals : List UInt8) :
    createChecksum .bech32 hrp vals ≠ createChecksum .bech32m hrp vals := by
  intro heq
  have h1 := verifyChecksum_createChecksum .bech32 (Or.inl rfl) hrp vals
  have h2 := verifyChecksum_createChecksum .bech32m (Or.inr rfl) hrp vals
  rw [heq] at h1
  rw [h1] at h2
  exact Encoding.noConfusion h2

theorem encode_length (enc : Encoding) (hrp vals : List UInt8) :
    (encode enc hrp vals).length = hrp.length + 1 + vals.length + 6 := by
  simp [encode, createChecksum_length]
  omega

theorem lastIndexOfAux_append (t : UInt8) (xs ys : List UInt8) (idx : Nat) (acc : Option Nat) :
    lastIndexOfAux t (xs ++ ys) idx acc =
    lastIndexOfAux t ys (idx + xs.length) (lastIndexOfAux t xs idx acc) := by
  induction xs generalizing idx acc with
  | nil => simp [lastIndexOfAux]
  | cons c cs ih =>
    simp only [List.cons_append, lastIndexOfAux, List.length_cons]
    rw [ih]
    congr 1; omega

theorem lastIndexOfAux_not_mem (t : UInt8) (ys : List UInt8) (idx : Nat) (acc : Option Nat)
    (h : t ∉ ys) : lastIndexOfAux t ys idx acc = acc := by
  induction ys generalizing idx acc with
  | nil => rfl
  | cons c cs ih =>
    have hne : c ≠ t := fun heq => h (heq ▸ List.mem_cons_self ..)
    have hcs : t ∉ cs := fun hm => h (List.mem_cons_of_mem c hm)
    simp only [lastIndexOfAux, beq_iff_eq, hne, ↓reduceIte]
    exact ih (idx + 1) acc hcs

theorem lastIndexOf_sep_append (hrp rest : List UInt8) (hrest : separator ∉ rest) :
    lastIndexOf separator (hrp ++ [separator] ++ rest) = some hrp.length := by
  unfold lastIndexOf
  rw [lastIndexOfAux_append, lastIndexOfAux_append]
  simp only [lastIndexOfAux, beq_self_eq_true, ↓reduceIte, Nat.zero_add, List.length_append,
    List.length_singleton]
  exact lastIndexOfAux_not_mem separator rest (hrp.length + 1) (some hrp.length) hrest

theorem decodeDataAux_map_charsetByte (vals : List UInt8) (idx : Nat) (acc : List UInt8)
    (hvals : ∀ v ∈ vals, v.toNat < 32) :
    decodeDataAux (vals.map charsetByte) idx acc = .ok (acc.reverse ++ vals) := by
  induction vals generalizing idx acc with
  | nil => simp [decodeDataAux]
  | cons v vs ih =>
    have hv := hvals v (List.mem_cons_self ..)
    have hvs : ∀ x ∈ vs, x.toNat < 32 := fun x hx => hvals x (List.mem_cons_of_mem v hx)
    simp only [List.map_cons, decodeDataAux, charsetRev_charsetByte v hv]
    rw [ih (idx + 1) (v :: acc) hvs]
    simp [List.reverse_cons, List.append_assoc]

private theorem list_map_eq_self {α : Type} (f : α → α) (xs : List α) (h : ∀ x ∈ xs, f x = x) :
    xs.map f = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp [h x (List.mem_cons_self ..), ih (fun y hy => h y (List.mem_cons_of_mem x hy))]

theorem decode_encode_roundtrip (enc : Encoding) (henc : enc = .bech32 ∨ enc = .bech32m)
    (hrp vals : List UInt8) (limit : CharLimit)
    (hhrp_ne : hrp.length ≥ 1)
    (hhrp : ∀ c ∈ hrp, 33 ≤ c ∧ c ≤ 126 ∧ ¬(65 ≤ c ∧ c ≤ 90))
    (hvals : ∀ v ∈ vals, v.toNat < 32)
    (hlen : hrp.length + 1 + vals.length + 6 ≤ limit.toNat) :
    decode (encode enc hrp vals) limit = { encoding := enc, hrp := hrp, data := vals } := by
  let cs := createChecksum enc hrp vals
  have hcs_len : cs.length = 6 := createChecksum_length enc hrp vals
  have hcs_lt : ∀ v ∈ cs, v.toNat < 32 := createChecksum_lt_32 enc hrp vals
  let s := encode enc hrp vals
  have hs_eq : s = hrp ++ [separator] ++ (vals ++ cs).map charsetByte := by
    simp [s, encode, cs, List.map_append, List.append_assoc]
  have hs_len : s.length = hrp.length + 1 + vals.length + 6 := encode_length enc hrp vals
  have hvc : ∀ v ∈ vals ++ cs, v.toNat < 32 := by
    intro v hv; rcases List.mem_append.mp hv with h | h
    · exact hvals v h
    · exact hcs_lt v h
  have hs_valid : ∀ c ∈ s, 33 ≤ c ∧ c ≤ 126 ∧ ¬(65 ≤ c ∧ c ≤ 90) := by
    intro c hc
    rw [hs_eq] at hc
    rcases List.mem_append.mp hc with h1 | h2
    · rcases List.mem_append.mp h1 with hhr | hsep
      · exact hhrp c hhr
      · simp only [List.mem_singleton] at hsep; subst hsep; decide
    · rcases List.mem_map.mp h2 with ⟨v, hv, rfl⟩
      have hp := charsetByte_valid_lower v (hvc v hv)
      exact ⟨hp.1, hp.2.1, hp.2.2.1⟩
  have hchk : (checkCharacters s).1 = true := by
    rw [checkCharacters_valid_lower s hs_valid]
  have hno_sep : separator ∉ (vals ++ cs).map charsetByte := by
    intro hm
    rcases List.mem_map.mp hm with ⟨v, hv, heq⟩
    exact (charsetByte_valid_lower v (hvc v hv)).2.2.2 heq
  have hpos : lastIndexOf separator s = some hrp.length := by
    rw [hs_eq]
    exact lastIndexOf_sep_append hrp ((vals ++ cs).map charsetByte) hno_sep
  have hdrop : s.drop (hrp.length + 1) = (vals ++ cs).map charsetByte := by
    rw [hs_eq, List.append_assoc]
    have hpre : (hrp ++ [separator]).length = hrp.length + 1 := by simp
    rw [← List.append_assoc, List.drop_left' hpre]
  have htake : s.take hrp.length = hrp := by
    rw [hs_eq, List.append_assoc]
    exact List.take_left' rfl
  have hhrp_low : hrp.map lowerCase = hrp :=
    list_map_eq_self lowerCase hrp (fun c hc => lowerCase_of_not_upper c (hhrp c hc).2.2)
  have hdec_data : decodeDataAux (s.drop (hrp.length + 1)) (hrp.length + 1) [] = .ok (vals ++ cs) := by
    rw [hdrop, decodeDataAux_map_charsetByte (vals ++ cs) (hrp.length + 1) [] hvc]
    simp
  have hver : verifyChecksum hrp (vals ++ cs) = enc := verifyChecksum_createChecksum enc henc hrp vals
  have henc_beq : (enc == .invalid) = false := by rcases henc with rfl | rfl <;> rfl
  have hnot_gt : ¬(s.length > limit.toNat) := by omega
  have hpos_ok : (hrp.length == 0 || decide (hrp.length + checksumSize ≥ s.length)) = false := by
    have h1 : (hrp.length == 0) = false := beq_false_of_ne (by omega)
    have h2 : decide (hrp.length + checksumSize ≥ s.length) = false :=
      decide_eq_false (show ¬(hrp.length + checksumSize ≥ s.length) by unfold checksumSize; omega)
    rw [h1, h2]; rfl
  have htake_data : (vals ++ cs).take ((vals ++ cs).length - checksumSize) = vals := by
    have : (vals ++ cs).length - checksumSize = vals.length := by simp [checksumSize, hcs_len]
    rw [this]
    exact List.take_left' rfl
  change decode s limit = { encoding := enc, hrp := hrp, data := vals }
  unfold decode
  rw [hchk]
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hnot_gt, hpos, hpos_ok,
    hdec_data, htake, hhrp_low, hver, henc_beq, htake_data]

theorem decode_rejects_too_long (str : List UInt8) (limit : CharLimit)
    (h : str.length > limit.toNat) : (decode str limit).encoding = .invalid := by
  unfold decode
  cases hc : (checkCharacters str).1
  · rfl
  · simp [h, DecodeResult.invalid]

theorem decode_rejects_too_short (str : List UInt8) (limit : CharLimit)
    (h : str.length < 8) : (decode str limit).encoding = .invalid := by
  unfold decode
  cases hc : (checkCharacters str).1
  · rfl
  · by_cases hl : str.length > limit.toNat
    · simp [hl, DecodeResult.invalid]
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hl]
      cases hpos : lastIndexOf separator str with
      | none => rfl
      | some pos =>
        have hbad : (pos == 0 || decide (pos + checksumSize ≥ str.length)) = true := by
          by_cases hp0 : pos = 0
          · subst hp0; rfl
          · have hge : decide (pos + checksumSize ≥ str.length) = true :=
              decide_eq_true (show pos + checksumSize ≥ str.length by unfold checksumSize; omega)
            rw [hge]; simp
        simp [hbad, DecodeResult.invalid]

theorem decode_rejects_mixed_case (str : List UInt8) (limit : CharLimit)
    (hlo : ∃ c ∈ str, 97 ≤ c ∧ c ≤ 122)
    (hhi : ∃ c ∈ str, 65 ≤ c ∧ c ≤ 90) :
    (decode str limit).encoding = .invalid := by
  unfold decode
  rw [checkCharacters_rejects_mixed_case str hlo hhi]
  rfl

theorem decode_rejects_out_of_range (str : List UInt8) (limit : CharLimit)
    (h : ∃ c ∈ str, c < 33 ∨ c > 126) :
    (decode str limit).encoding = .invalid := by
  unfold decode
  rw [checkCharacters_rejects_out_of_range str h]
  rfl

theorem decode_hrp_no_upper (str : List UInt8) (limit : CharLimit) :
    ∀ c ∈ (decode str limit).hrp, ¬(65 ≤ c ∧ c ≤ 90) := by
  unfold decode
  cases hc : (checkCharacters str).1
  · simp [DecodeResult.invalid]
  · by_cases hl : str.length > limit.toNat
    · simp [hl, DecodeResult.invalid]
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hl]
      cases lastIndexOf separator str with
      | none => simp [DecodeResult.invalid]
      | some pos =>
        cases hp : (pos == 0 || decide (pos + checksumSize ≥ str.length))
        · dsimp only
          rw [hp]
          simp only [Bool.false_eq_true, ↓reduceIte]
          cases decodeDataAux (str.drop (pos + 1)) (pos + 1) [] with
          | error _ => simp [DecodeResult.invalid]
          | ok values =>
            cases hv : (verifyChecksum ((str.take pos).map lowerCase) values == .invalid)
            · simp only [hv, Bool.false_eq_true, ↓reduceIte]
              intro c hcmem
              rcases List.mem_map.mp hcmem with ⟨x, _, rfl⟩
              exact lowerCase_not_upper x
            · simp only [hv, ↓reduceIte, DecodeResult.invalid]; simp
        · simp only [hp, ↓reduceIte, DecodeResult.invalid]; simp

theorem decode_valid_data_lt_32_aux (cs acc : List UInt8) (idx : Nat) (vals : List UInt8)
    (hacc : ∀ v ∈ acc, v.toNat < 32)
    (h : decodeDataAux cs idx acc = .ok vals) :
    ∀ v ∈ vals, v.toNat < 32 := by
  induction cs generalizing acc idx with
  | nil =>
    simp only [decodeDataAux, Except.ok.injEq] at h
    subst h
    intro v hv
    exact hacc v (List.mem_reverse.mp hv)
  | cons c cs ih =>
    unfold decodeDataAux at h
    cases hrev : charsetRev c with
    | none =>
      rw [hrev] at h
      simp at h
    | some v =>
      rw [hrev] at h
      simp only at h
      apply ih (v :: acc) (idx + 1) _ h
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hm
      · exact charsetRev_lt_32 c x hrev
      · exact hacc x hm

theorem decode_valid_bounds (str : List UInt8) (limit : CharLimit)
    (h : (decode str limit).encoding ≠ .invalid) :
    8 ≤ str.length ∧ str.length ≤ limit.toNat ∧ (checkCharacters str).1 = true ∧
    (∀ v ∈ (decode str limit).data, v.toNat < 32) := by
  unfold decode at h ⊢
  cases hc : (checkCharacters str).1
  · simp [hc, DecodeResult.invalid] at h
  · simp only [hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h ⊢
    by_cases hl : str.length > limit.toNat
    · simp [hl, DecodeResult.invalid] at h
    · simp only [hl, ↓reduceIte] at h ⊢
      cases hpos : lastIndexOf separator str with
      | none => simp [hpos, DecodeResult.invalid] at h
      | some pos =>
        simp only [hpos] at h ⊢
        cases hp : (pos == 0 || decide (pos + checksumSize ≥ str.length))
        · simp only [hp, Bool.false_eq_true, ↓reduceIte] at h ⊢
          have hp' : pos ≠ 0 ∧ ¬(pos + checksumSize ≥ str.length) := by
            simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not] at hp
            exact hp
          have hcs6 : checksumSize = 6 := rfl
          cases hdd : decodeDataAux (str.drop (pos + 1)) (pos + 1) [] with
          | error _ => simp [hdd, DecodeResult.invalid] at h
          | ok values =>
            simp only [hdd] at h ⊢
            cases hres : (verifyChecksum ((str.take pos).map lowerCase) values == .invalid)
            · simp only [hres, Bool.false_eq_true, ↓reduceIte] at h ⊢
              refine ⟨by omega, by omega, True.intro, ?_⟩
              have hall := decode_valid_data_lt_32_aux _ [] (pos + 1) values (by simp) hdd
              intro v hv
              exact hall v (List.mem_of_mem_take hv)
            · simp only [hres, ↓reduceIte, DecodeResult.invalid] at h
              exact False.elim (h rfl)
        · simp [hp, DecodeResult.invalid] at h

private theorem gf1024Loop_sizes (g32e : Array Nat) (g32l : Array Int)
    (rem i v : Nat) (exp : Array Nat) (log : Array Int) :
    (gf1024Loop g32e g32l rem i v exp log).1.size = exp.size ∧
    (gf1024Loop g32e g32l rem i v exp log).2.size = log.size := by
  induction rem generalizing i v exp log with
  | zero => exact ⟨rfl, rfl⟩
  | succ k ih =>
    unfold gf1024Loop
    dsimp only
    constructor
    · rw [(ih (i + 1) _ _ _).1, Array.size_setIfInBounds]
    · rw [(ih (i + 1) _ _ _).2, Array.size_setIfInBounds]

theorem generateGFTables_sizes :
    generateGFTables.1.size = 1023 ∧ generateGFTables.2.size = 1024 := by
  unfold generateGFTables
  dsimp only
  simpa only [Array.size_setIfInBounds, Array.size_replicate] using
    gf1024Loop_sizes
      (gf32Loop 30 1 1 ((Array.replicate 31 0).setIfInBounds 0 1)
        (((Array.replicate 32 0).setIfInBounds 0 (-1)).setIfInBounds 1 0)).1
      (gf32Loop 30 1 1 ((Array.replicate 31 0).setIfInBounds 0 1)
        (((Array.replicate 32 0).setIfInBounds 0 (-1)).setIfInBounds 1 0)).2
      1022 1 1
      ((Array.replicate 1023 0).setIfInBounds 0 1)
      (((Array.replicate 1024 0).setIfInBounds 0 (-1)).setIfInBounds 1 0)

theorem generateSyndromeConstants_size :
    generateSyndromeConstants.size = 25 := by
  simp [generateSyndromeConstants]

theorem syndromeAux_zero (n : Nat) : syndromeAux 0 n 0 = 0 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    unfold syndromeAux
    rw [ih]
    have h0 : ((0 : UInt32) >>> (5 + k).toUInt32) &&& 1 = 0 := by
      apply ui32_ext_bits; intro i hi
      rw [UInt32.toBitVec_and, BitVec.getLsbD_and, ui32_shr_bits, ui32_zero_bits]
      simp
    simp only [h0, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]

theorem syndrome_zero : syndrome 0 = 0 := by
  unfold syndrome
  dsimp only
  have h0 : ((0 : UInt32) &&& (0x1f : UInt32)) ^^^ (((0 : UInt32) &&& (0x1f : UInt32)) <<< 10) ^^^
      (((0 : UInt32) &&& (0x1f : UInt32)) <<< 20) = 0 := by decide
  rw [h0]
  exact syndromeAux_zero 25

theorem syndromeAux_xor (a b init1 init2 : UInt32) (n : Nat) (hn : n ≤ 25) :
    syndromeAux (a ^^^ b) n (init1 ^^^ init2) =
    syndromeAux a n init1 ^^^ syndromeAux b n init2 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    unfold syndromeAux
    rw [ih (by omega)]
    let s := (5 + k).toUInt32
    have hs_nat : s.toNat % 32 = 5 + k := by
      simp [s, UInt32.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 5 + k < 2 ^ 32),
        Nat.mod_eq_of_lt (by omega : 5 + k < 32)]
    have hbit : (((a ^^^ b) >>> s) &&& 1 != 0) =
        (((a >>> s) &&& 1 != 0) ^^ ((b >>> s) &&& 1 != 0)) := by
      have hm : ∀ x : UInt32, (((x >>> s) &&& 1) != 0) = x.toBitVec.getLsbD (5 + k) := by
        intro x
        have h1 : ((x >>> s) &&& 1) = 0 ↔ x.toBitVec.getLsbD (5 + k) = false := by
          constructor
          · intro h0
            have := congrArg (fun u : UInt32 => u.toBitVec.getLsbD 0) h0
            rw [UInt32.toBitVec_and, BitVec.getLsbD_and, ui32_shr_bits, hs_nat, ui32_zero_bits] at this
            simpa using this
          · intro hfalse
            apply ui32_ext_bits; intro i hi
            rw [UInt32.toBitVec_and, BitVec.getLsbD_and, ui32_shr_bits, hs_nat, ui32_zero_bits]
            by_cases hi0 : i = 0
            · subst hi0; simp [hfalse]
            · have h1b : (1 : UInt32).toBitVec.getLsbD i = false := by
                change (1#32).getLsbD i = false
                simp [BitVec.getLsbD_one, hi0]
              rw [h1b]; simp
        cases hx : x.toBitVec.getLsbD (5 + k)
        · simp [h1.mpr hx]
        · have hne : ((x >>> s) &&& 1) ≠ 0 := by
            intro h0; have := h1.mp h0; rw [hx] at this; exact Bool.noConfusion this
          simp [hne]
      rw [hm (a ^^^ b), hm a, hm b]
      simp [UInt32.toBitVec_xor]
    change (if (((a ^^^ b) >>> s) &&& 1 != 0) = true then _ else _) =
           (if ((a >>> s) &&& 1 != 0) = true then _ else _) ^^^
           (if ((b >>> s) &&& 1 != 0) = true then _ else _)
    rw [hbit]
    let x := syndromeAux a k init1
    let y := syndromeAux b k init2
    let c := syndromeConsts.getD k 0
    cases ((a >>> s) &&& 1 != 0) <;> cases ((b >>> s) &&& 1 != 0)
    · rfl
    · simp only [Bool.false_xor, Bool.false_eq_true, ↓reduceIte]
      exact UInt32.xor_assoc x y c
    · simp only [Bool.true_xor, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
      change (x ^^^ y) ^^^ c = (x ^^^ c) ^^^ y
      rw [UInt32.xor_assoc x y c, UInt32.xor_comm y c, ← UInt32.xor_assoc]
    · simp only [Bool.true_xor, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      change x ^^^ y = (x ^^^ c) ^^^ (y ^^^ c)
      rw [xor_interleave2 x c y c, UInt32.xor_self, UInt32.xor_zero]

theorem syndrome_xor (a b : UInt32) : syndrome (a ^^^ b) = syndrome a ^^^ syndrome b := by
  unfold syndrome
  dsimp only
  let ma : UInt32 := a &&& 0x1f
  let mb : UInt32 := b &&& 0x1f
  have h1 : (a ^^^ b) &&& (0x1f : UInt32) = ma ^^^ mb := ui32_and_xor_right a b 0x1f
  have hinit :
      (((a ^^^ b) &&& (0x1f : UInt32)) ^^^ (((a ^^^ b) &&& (0x1f : UInt32)) <<< 10) ^^^
       (((a ^^^ b) &&& (0x1f : UInt32)) <<< 20)) =
      ((ma ^^^ (ma <<< 10) ^^^ (ma <<< 20)) ^^^ (mb ^^^ (mb <<< 10) ^^^ (mb <<< 20))) := by
    rw [h1, ui32_shl_xor ma mb 10, ui32_shl_xor ma mb 20]
    rw [xor_interleave2 ma mb (ma <<< 10) (mb <<< 10)]
    exact xor_interleave2 _ _ (ma <<< 20) (mb <<< 20)
  rw [hinit]
  exact syndromeAux_xor a b _ _ 25 (by omega)

theorem locateErrorsData_bech32 (length strLen : Nat) :
    locateErrorsData (encodingConstant .bech32) length strLen = ("", []) := rfl

theorem locateErrorsData_bech32m (length strLen : Nat) :
    locateErrorsData (encodingConstant .bech32m) length strLen = ("", []) := rfl

theorem locateErrors_valid_empty (str : List UInt8) (limit : CharLimit)
    (h : (decode str limit).encoding ≠ .invalid) :
    locateErrors str limit = ("", []) := by
  unfold decode at h
  unfold locateErrors
  cases hchk : checkCharacters str with
  | mk ok errs =>
    cases ok
    · simp [hchk, DecodeResult.invalid] at h
    · simp only [hchk, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h ⊢
      by_cases hl : str.length > limit.toNat
      · simp [hl, DecodeResult.invalid] at h
      · simp only [hl, ↓reduceIte] at h ⊢
        cases hpos : lastIndexOf separator str with
        | none => simp [hpos, DecodeResult.invalid] at h
        | some pos =>
          simp only [hpos] at h ⊢
          cases hp : (pos == 0 || decide (pos + checksumSize ≥ str.length))
          · simp only [hp, Bool.false_eq_true, ↓reduceIte] at h ⊢
            cases hdd : decodeDataAux (str.drop (pos + 1)) (pos + 1) [] with
            | error _ => simp [hdd, DecodeResult.invalid] at h
            | ok values =>
              simp only [hdd] at h ⊢
              unfold verifyChecksum at h
              by_cases h1 : polyMod (preparePolynomialCoefficients ((str.take pos).map lowerCase) values) = encodingConstant .bech32
              · rw [h1]; exact locateErrorsData_bech32 _ _
              · by_cases h2 : polyMod (preparePolynomialCoefficients ((str.take pos).map lowerCase) values) = encodingConstant .bech32m
                · rw [h2]; exact locateErrorsData_bech32m _ _
                · have hb1 : (polyMod (preparePolynomialCoefficients ((str.take pos).map lowerCase) values) == encodingConstant .bech32) = false :=
                    beq_false_of_ne h1
                  have hb2 : (polyMod (preparePolynomialCoefficients ((str.take pos).map lowerCase) values) == encodingConstant .bech32m) = false :=
                    beq_false_of_ne h2
                  simp only [hb1, hb2, Bool.false_eq_true, ↓reduceIte, DecodeResult.invalid] at h
                  exact False.elim (h rfl)
          · simp [hp, DecodeResult.invalid] at h

theorem locateErrors_encode_empty (enc : Encoding) (henc : enc = .bech32 ∨ enc = .bech32m)
    (hrp vals : List UInt8) (limit : CharLimit)
    (hhrp_ne : hrp.length ≥ 1)
    (hhrp : ∀ c ∈ hrp, 33 ≤ c ∧ c ≤ 126 ∧ ¬(65 ≤ c ∧ c ≤ 90))
    (hvals : ∀ v ∈ vals, v.toNat < 32)
    (hlen : hrp.length + 1 + vals.length + 6 ≤ limit.toNat) :
    locateErrors (encode enc hrp vals) limit = ("", []) := by
  apply locateErrors_valid_empty
  rw [decode_encode_roundtrip enc henc hrp vals limit hhrp_ne hhrp hvals hlen]
  rcases henc with rfl | rfl <;> exact Encoding.noConfusion

theorem locateErrors_too_long (str : List UInt8) (limit : CharLimit)
    (h : str.length > limit.toNat) :
    locateErrors str limit = ("Bech32 string too long", [limit.toNat]) := by
  unfold locateErrors
  simp [h]

theorem locateErrors_missing_separator (str : List UInt8) (limit : CharLimit)
    (hlen : str.length ≤ limit.toNat)
    (hchars : (checkCharacters str).1 = true)
    (hsep : separator ∉ str) :
    locateErrors str limit = ("Missing separator", []) := by
  unfold locateErrors
  have hnotgt : ¬(str.length > limit.toNat) := by omega
  have hlast : lastIndexOf separator str = none :=
    lastIndexOfAux_not_mem separator str 0 none hsep
  cases hchk : checkCharacters str with
  | mk ok errs =>
    rw [hchk] at hchars
    have hok : ok = true := hchars
    simp [hnotgt, hok, hlast]

private theorem polyModGen_low5_zero_fin : ∀ i : Fin 32,
    (polyModGen (UInt32.ofNat i.val) &&& 31 = 0) → i.val = 0 := by
  decide

theorem polyModStep_zero_injective (c : UInt32) (hc : c >>> 30 = 0)
    (hstep : polyModStep c 0 = 0) : c = 0 := by
  have hc0_lt : (c >>> 25).toNat < 32 := by
    have hshr5 : (c >>> 25) >>> 5 = 0 := by
      apply ui32_ext_bits; intro i hi
      rw [ui32_shr_bits, ui32_shr_bits, ui32_zero_bits]
      have h5 : (5 : UInt32).toNat % 32 = 5 := rfl
      have h25 : (25 : UInt32).toNat % 32 = 25 := rfl
      rw [h5, h25]
      have := congrArg (fun u : UInt32 => u.toBitVec.getLsbD i) hc
      rw [ui32_shr_bits, ui32_zero_bits] at this
      have h30 : (30 : UInt32).toNat % 32 = 30 := rfl
      rw [h30] at this
      rwa [show 25 + (5 + i) = 30 + i by omega]
    have hdiv : (c >>> 25).toNat / 32 = 0 := by
      have := congrArg UInt32.toNat hshr5
      rw [UInt32.toNat_shiftRight] at this
      have h5 : (5 : UInt32).toNat % 32 = 5 := rfl
      rw [h5, Nat.shiftRight_eq_div_pow] at this
      exact this
    omega
  have hlow5 : polyModGen (c >>> 25) &&& 31 = 0 := by
    have h0 := congrArg (fun u : UInt32 => u &&& 31) hstep
    unfold polyModStep at h0
    have hz0 : (0 : UInt8).toUInt32 = 0 := rfl
    rw [hz0, UInt32.xor_zero, ui32_and_xor_right] at h0
    have hshl_low5 : ((c &&& 0x1ffffff) <<< 5) &&& 31 = 0 := by
      apply ui32_ext_bits; intro i hi
      rw [UInt32.toBitVec_and, BitVec.getLsbD_and, ui32_shl_bits, ui32_zero_bits]
      have h5 : (5 : UInt32).toNat % 32 = 5 := rfl
      rw [h5]
      by_cases hi5 : i < 5
      · simp [hi5]
      · rw [ui32_getLsbD_mask31_ge5 i (by omega), Bool.and_false]
    have h0r : (0 : UInt32) &&& 31 = 0 := rfl
    rw [hshl_low5, UInt32.zero_xor, h0r] at h0
    exact h0
  have hc0_zero_nat : (c >>> 25).toNat = 0 := by
    have hfin := polyModGen_low5_zero_fin ⟨(c >>> 25).toNat, hc0_lt⟩
    rw [UInt32.ofNat_toNat] at hfin
    exact hfin hlow5
  have hc0_zero : c >>> 25 = 0 := by
    apply UInt32.eq_of_toBitVec_eq
    apply BitVec.eq_of_toNat_eq
    exact hc0_zero_nat
  rw [polyModStep_of_shr25 c 0 hc0_zero] at hstep
  have hz0 : (0 : UInt8).toUInt32 = 0 := rfl
  rw [hz0, UInt32.xor_zero] at hstep
  apply ui32_ext_bits; intro i hi
  rw [ui32_zero_bits]
  by_cases h25 : i < 25
  · have := congrArg (fun u : UInt32 => u.toBitVec.getLsbD (i + 5)) hstep
    rw [ui32_shl_bits, ui32_zero_bits] at this
    have h5 : (5 : UInt32).toNat % 32 = 5 := rfl
    rw [h5] at this
    have hlt32 : i + 5 < 32 := by omega
    have hge5 : ¬(i + 5 < 5) := by omega
    have hsub : i + 5 - 5 = i := by omega
    simpa [hlt32, hge5, hsub] using this
  · have := congrArg (fun u : UInt32 => u.toBitVec.getLsbD (i - 25)) hc0_zero
    rw [ui32_shr_bits, ui32_zero_bits] at this
    have h25n : (25 : UInt32).toNat % 32 = 25 := rfl
    rw [h25n, show 25 + (i - 25) = i by omega] at this
    exact this

theorem polyModFrom_replicate_zero_ne_zero (c : UInt32) (hc : c >>> 30 = 0) (hne : c ≠ 0) (p : Nat) :
    polyModFrom c (List.replicate p 0) ≠ 0 := by
  induction p generalizing c with
  | zero => exact hne
  | succ k ih =>
    simp only [List.replicate_succ, polyModFrom, List.foldl_cons]
    have hstep_ne : polyModStep c 0 ≠ 0 := fun h0 => hne (polyModStep_zero_injective c hc h0)
    exact ih (polyModStep c 0) (polyModStep_shr30 c 0) hstep_ne

private theorem polyModFrom_zero_replicate_zero (n : Nat) :
    polyModFrom 0 (List.replicate n 0) = 0 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [List.replicate_succ, polyModFrom, List.foldl_cons]
    have h00 : polyModStep 0 0 = 0 := by decide
    rw [h00]
    exact ih

private theorem zipWith_xor_self (xs : List UInt8) :
    List.zipWith (· ^^^ ·) xs xs = List.replicate xs.length 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.zipWith_cons_cons, List.length_cons, List.replicate_succ, ih]
    have hx : x ^^^ x = 0 := UInt8.xor_self
    rw [hx]

private theorem zipWith_xor_set (vals : List UInt8) (j : Nat) (hj : j < vals.length) (e : UInt8) :
    List.zipWith (· ^^^ ·) vals (vals.set j (vals[j] ^^^ e)) =
    List.replicate j 0 ++ [e] ++ List.replicate (vals.length - 1 - j) 0 := by
  induction vals generalizing j with
  | nil => simp at hj
  | cons v vs ih =>
    cases j with
    | zero =>
      simp only [List.getElem_cons_zero, List.set_cons_zero, List.zipWith_cons_cons,
        List.replicate_zero, List.nil_append, List.singleton_append, List.length_cons]
      have hv : v ^^^ (v ^^^ e) = e := by
        rw [← UInt8.xor_assoc, UInt8.xor_self, UInt8.zero_xor]
      rw [hv, zipWith_xor_self]
      have hlen : vs.length + 1 - 1 - 0 = vs.length := by omega
      rw [hlen]
    | succ k =>
      simp only [List.length_cons] at hj
      simp only [List.getElem_cons_succ, List.set_cons_succ, List.zipWith_cons_cons,
        List.replicate_succ, List.cons_append, List.length_cons]
      have hv : v ^^^ v = 0 := UInt8.xor_self
      rw [hv, ih k (by omega)]
      congr 3
      omega

theorem polyMod_single_error_residue (hrp vals : List UInt8) (j : Nat) (hj : j < vals.length) (e : UInt8) :
    polyMod (preparePolynomialCoefficients hrp vals) ^^^
    polyMod (preparePolynomialCoefficients hrp (vals.set j (vals[j] ^^^ e))) =
    polyModFrom e.toUInt32 (List.replicate (vals.length - 1 - j) 0) := by
  unfold preparePolynomialCoefficients
  have hlen : (expandHRP hrp ++ vals).length = (expandHRP hrp ++ vals.set j (vals[j] ^^^ e)).length := by
    simp
  rw [polyMod_xor_diff _ _ hlen]
  have hzip_app : List.zipWith (· ^^^ ·) (expandHRP hrp ++ vals) (expandHRP hrp ++ vals.set j (vals[j] ^^^ e)) =
      List.zipWith (· ^^^ ·) (expandHRP hrp) (expandHRP hrp) ++
      List.zipWith (· ^^^ ·) vals (vals.set j (vals[j] ^^^ e)) := by
    exact List.zipWith_append (f := (· ^^^ ·)) (by rfl)
  rw [hzip_app, zipWith_xor_self, zipWith_xor_set vals j hj e]
  rw [polyModFrom_append, polyModFrom_zero_replicate_zero]
  rw [polyModFrom_append, polyModFrom_append, polyModFrom_zero_replicate_zero]
  have hstep : polyModFrom 0 [e] = e.toUInt32 := by
    simp only [polyModFrom, List.foldl_cons, List.foldl_nil]
    rw [polyModStep_of_shr25 0 e (by decide)]
    have h05 : (0 : UInt32) <<< 5 = 0 := by decide
    rw [h05, UInt32.zero_xor]
  rw [hstep]

theorem verifyChecksum_single_error_detect (enc : Encoding) (henc : enc = .bech32 ∨ enc = .bech32m)
    (hrp vals : List UInt8) (hvalid : verifyChecksum hrp vals = enc)
    (j : Nat) (hj : j < vals.length) (e : UInt8) (he : e ≠ 0) :
    verifyChecksum hrp (vals.set j (vals[j] ^^^ e)) ≠ enc := by
  intro hsame
  have hpm1 : polyMod (preparePolynomialCoefficients hrp vals) = encodingConstant enc := by
    rcases henc with rfl | rfl
    · exact (verifyChecksum_iff_bech32 hrp vals).mp hvalid
    · exact (verifyChecksum_iff_bech32m hrp vals).mp hvalid
  have hpm2 : polyMod (preparePolynomialCoefficients hrp (vals.set j (vals[j] ^^^ e))) = encodingConstant enc := by
    rcases henc with rfl | rfl
    · exact (verifyChecksum_iff_bech32 hrp _).mp hsame
    · exact (verifyChecksum_iff_bech32m hrp _).mp hsame
  have hres := polyMod_single_error_residue hrp vals j hj e
  rw [hpm1, hpm2, UInt32.xor_self] at hres
  have he32 : e.toUInt32 ≠ 0 := by
    intro h0
    apply he
    apply UInt8.eq_of_toBitVec_eq
    apply BitVec.eq_of_toNat_eq
    have := congrArg UInt32.toNat h0
    exact this
  exact polyModFrom_replicate_zero_ne_zero e.toUInt32 (ui8_toUInt32_shr30 e) he32 (vals.length - 1 - j) hres.symm

theorem locateForResidue_single_branch_exact (residue : UInt32) (length strLen : Nat)
    (hlen : length ≤ strLen) :
    let syn := syndrome residue
    let s0 := (syn &&& 0x3FF).toNat
    let s1 := ((syn >>> 10) &&& 0x3FF).toNat
    let s2 := (syn >>> 20).toNat
    let l_s0 := gf1024Log.getD s0 (-1)
    let l_s1 := gf1024Log.getD s1 (-1)
    let l_s2 := gf1024Log.getD s2 (-1)
    let p1 := ((l_s1 - l_s0 + 1023) % 1023).toNat
    let l_e1 := l_s0 + 26 * Int.ofNat p1
    l_s0 ≠ -1 → l_s1 ≠ -1 → l_s2 ≠ -1 →
    (2 * l_s1 - l_s2 - l_s0 + 2046) % 1023 = 0 →
    p1 < length → l_e1 % 33 = 0 →
    locateForResidue residue length strLen = [strLen - p1 - 1] ∧
    strLen - length ≤ strLen - p1 - 1 ∧ strLen - p1 - 1 < strLen := by
  dsimp only
  intro h0 h1 h2 hsyn hp1 he1
  unfold locateForResidue
  dsimp only
  have hc1 : (gf1024Log.getD (syndrome residue &&& 0x3FF).toNat (-1) != -1 &&
      gf1024Log.getD (syndrome residue >>> 10 &&& 0x3FF).toNat (-1) != -1 &&
      gf1024Log.getD (syndrome residue >>> 20).toNat (-1) != -1 &&
      (((2 : Int) * gf1024Log.getD (syndrome residue >>> 10 &&& 0x3FF).toNat (-1) -
        gf1024Log.getD (syndrome residue >>> 20).toNat (-1) -
        gf1024Log.getD (syndrome residue &&& 0x3FF).toNat (-1) + 2046) % 1023 == 0)) = true := by
    simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq]
    exact ⟨⟨⟨h0, h1⟩, h2⟩, hsyn⟩
  have hc2 : (decide (((gf1024Log.getD (syndrome residue >>> 10 &&& 0x3FF).toNat (-1) -
        gf1024Log.getD (syndrome residue &&& 0x3FF).toNat (-1) + 1023) % 1023).toNat < length) &&
      ((gf1024Log.getD (syndrome residue &&& 0x3FF).toNat (-1) +
        (26 : Int) * Int.ofNat ((gf1024Log.getD (syndrome residue >>> 10 &&& 0x3FF).toNat (-1) -
          gf1024Log.getD (syndrome residue &&& 0x3FF).toNat (-1) + 1023) % 1023).toNat) % 33 == 0)) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
    exact ⟨hp1, he1⟩
  rw [hc1, hc2]
  simp only [↓reduceIte]
  generalize ((gf1024Log.getD (syndrome residue >>> 10 &&& 0x3FF).toNat (-1) -
    gf1024Log.getD (syndrome residue &&& 0x3FF).toNat (-1) + 1023) % 1023).toNat = p1 at hp1 ⊢
  exact ⟨True.intro, by omega, by omega⟩

private theorem option_if_bounds {p : Prop} [Decidable p] {a b : Option (List Nat)}
    (P : List Nat → Prop)
    (ha : ∀ x, a = some x → P x) (hb : ∀ x, b = some x → P x) :
    ∀ x, (if p then a else b) = some x → P x := by
  by_cases hp : p
  · simp only [hp, ↓reduceIte]; exact ha
  · simp only [hp, ↓reduceIte]; exact hb

private theorem searchTwoErrors_bounds (s0 s1 s2 : Nat) (l_s0 l_s1 : Int) (length strLen rem : Nat)
    (hrem : rem ≤ length) (hlen : length ≤ strLen) :
    (searchTwoErrors s0 s1 s2 l_s0 l_s1 length strLen rem).length ≤ 2 ∧
    ∀ idx ∈ searchTwoErrors s0 s1 s2 l_s0 l_s1 length strLen rem,
      strLen - length ≤ idx ∧ idx < strLen := by
  induction rem with
  | zero => simp [searchTwoErrors]
  | succ k ih =>
    unfold searchTwoErrors
    dsimp only
    have hp1 : length - (k + 1) < length := by omega
    let P : List Nat → Prop := fun locs =>
      locs.length ≤ 2 ∧ ∀ idx ∈ locs, strLen - length ≤ idx ∧ idx < strLen
    have hstep : ∀ locs,
        (if (s2 ^^^ (if s1 == 0 then 0 else gf1024Exp.getD ((l_s1.toNat + (length - (k + 1))) % 1023) 0) == 0) then
          (none : Option (List Nat))
        else
          let s2_s1p1 := s2 ^^^ (if s1 == 0 then 0 else gf1024Exp.getD ((l_s1.toNat + (length - (k + 1))) % 1023) 0)
          let l_s2_s1p1 := gf1024Log.getD s2_s1p1 (-1)
          let s1_s0p1 := s1 ^^^ (if s0 == 0 then 0 else gf1024Exp.getD ((l_s0.toNat + (length - (k + 1))) % 1023) 0)
          if s1_s0p1 == 0 then none
          else
            let l_s1_s0p1 := gf1024Log.getD s1_s0p1 (-1)
            let p2 := ((l_s2_s1p1 - l_s1_s0p1 + 1023) % 1023).toNat
            if p2 ≥ length || length - (k + 1) == p2 then none
            else
              let s1_s0p2 := s1 ^^^ (if s0 == 0 then 0 else gf1024Exp.getD ((l_s0.toNat + p2) % 1023) 0)
              if s1_s0p2 == 0 then none
              else
                let l_s1_s0p2 := gf1024Log.getD s1_s0p2 (-1)
                let diffExp := (gf1024Exp.getD (length - (k + 1)) 0) ^^^ (gf1024Exp.getD p2 0)
                let inv_p1_p2 := 1023 - gf1024Log.getD diffExp (-1)
                let l_e2 := l_s1_s0p1 + inv_p1_p2 + 26 * Int.ofNat p2
                if l_e2 % 33 != 0 then none
                else
                  let l_e1 := l_s1_s0p2 + inv_p1_p2 + 26 * Int.ofNat (length - (k + 1))
                  if l_e1 % 33 != 0 then none
                  else if length - (k + 1) > p2 then some [strLen - (length - (k + 1)) - 1, strLen - p2 - 1]
                  else some [strLen - p2 - 1, strLen - (length - (k + 1)) - 1]) = some locs → P locs := by
      apply option_if_bounds P (fun _ h => by cases h)
      apply option_if_bounds P (fun _ h => by cases h)
      intro locs h
      dsimp only at h
      cases hp2bad : (decide (((gf1024Log.getD (s2 ^^^ if (s1 == 0) = true then 0 else gf1024Exp.getD ((l_s1.toNat + (length - (k + 1))) % 1023) 0) (-1) -
          gf1024Log.getD (s1 ^^^ if (s0 == 0) = true then 0 else gf1024Exp.getD ((l_s0.toNat + (length - (k + 1))) % 1023) 0) (-1) + 1023) % 1023).toNat ≥ length) ||
          length - (k + 1) == ((gf1024Log.getD (s2 ^^^ if (s1 == 0) = true then 0 else gf1024Exp.getD ((l_s1.toNat + (length - (k + 1))) % 1023) 0) (-1) -
          gf1024Log.getD (s1 ^^^ if (s0 == 0) = true then 0 else gf1024Exp.getD ((l_s0.toNat + (length - (k + 1))) % 1023) 0) (-1) + 1023) % 1023).toNat)
      · rw [hp2bad] at h
        simp only [Bool.false_eq_true, ↓reduceIte] at h
        have hp2 : ((gf1024Log.getD (s2 ^^^ if (s1 == 0) = true then 0 else gf1024Exp.getD ((l_s1.toNat + (length - (k + 1))) % 1023) 0) (-1) -
            gf1024Log.getD (s1 ^^^ if (s0 == 0) = true then 0 else gf1024Exp.getD ((l_s0.toNat + (length - (k + 1))) % 1023) 0) (-1) + 1023) % 1023).toNat < length := by
          simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, beq_eq_false_iff_ne] at hp2bad
          exact Nat.lt_of_not_le hp2bad.1
        revert h
        apply option_if_bounds P (fun _ h => by cases h)
        apply option_if_bounds P (fun _ h => by cases h)
        apply option_if_bounds P (fun _ h => by cases h)
        apply option_if_bounds P
        · intro x hx
          injection hx with hxeq; subst hxeq
          refine ⟨by simp, fun idx hidx => ?_⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hidx
          generalize ((gf1024Log.getD (s2 ^^^ if (s1 == 0) = true then 0 else gf1024Exp.getD ((l_s1.toNat + (length - (k + 1))) % 1023) 0) (-1) -
            gf1024Log.getD (s1 ^^^ if (s0 == 0) = true then 0 else gf1024Exp.getD ((l_s0.toNat + (length - (k + 1))) % 1023) 0) (-1) + 1023) % 1023).toNat = p2 at hp2 hidx
          rcases hidx with rfl | rfl <;> omega
        · intro x hx
          injection hx with hxeq; subst hxeq
          refine ⟨by simp, fun idx hidx => ?_⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hidx
          generalize ((gf1024Log.getD (s2 ^^^ if (s1 == 0) = true then 0 else gf1024Exp.getD ((l_s1.toNat + (length - (k + 1))) % 1023) 0) (-1) -
            gf1024Log.getD (s1 ^^^ if (s0 == 0) = true then 0 else gf1024Exp.getD ((l_s0.toNat + (length - (k + 1))) % 1023) 0) (-1) + 1023) % 1023).toNat = p2 at hp2 hidx
          rcases hidx with rfl | rfl <;> omega
      · rw [hp2bad] at h
        simp only [↓reduceIte] at h
        cases h
    split
    · rename_i locs hfound
      exact hstep locs hfound
    · exact ih (by omega)

theorem locateForResidue_bounds (residue : UInt32) (length strLen : Nat) (hlen : length ≤ strLen) :
    (locateForResidue residue length strLen).length ≤ 2 ∧
    ∀ idx ∈ locateForResidue residue length strLen, strLen - length ≤ idx ∧ idx < strLen := by
  unfold locateForResidue
  dsimp only
  split
  · split
    · rename_i hc
      have hp1 : ((gf1024Log.getD (syndrome residue >>> 10 &&& 0x3FF).toNat (-1) -
          gf1024Log.getD (syndrome residue &&& 0x3FF).toNat (-1) + 1023) % 1023).toNat < length := by
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        exact hc.1
      refine ⟨by simp, fun idx hidx => ?_⟩
      simp only [List.mem_singleton] at hidx
      generalize ((gf1024Log.getD (syndrome residue >>> 10 &&& 0x3FF).toNat (-1) -
        gf1024Log.getD (syndrome residue &&& 0x3FF).toNat (-1) + 1023) % 1023).toNat = p1 at hp1 hidx
      subst hidx
      omega
    · simp
  · exact searchTwoErrors_bounds _ _ _ _ _ length strLen length (Nat.le_refl _) hlen

private theorem checkCharactersAux_indices_lt (s : List UInt8) (idx : Nat) (lo hi : Bool) (errs : List Nat)
    (herrs : ∀ e ∈ errs, e < idx) :
    ∀ e ∈ checkCharactersAux s idx lo hi errs, e < idx + s.length := by
  induction s generalizing idx lo hi errs with
  | nil =>
    intro e he
    simp only [checkCharactersAux, List.mem_reverse] at he
    have := herrs e he
    simp; omega
  | cons c cs ih =>
    have hcons : ∀ e ∈ idx :: errs, e < idx + 1 := by
      intro e he
      rcases List.mem_cons.mp he with rfl | hm
      · omega
      · have := herrs e hm; omega
    have hkeep : ∀ e ∈ errs, e < idx + 1 := fun e he => by have := herrs e he; omega
    have hgoal : ∀ k, k < idx + 1 + cs.length → k < idx + (c :: cs).length := by
      intro k hk; simp only [List.length_cons]; omega
    unfold checkCharactersAux
    split
    · split
      · exact fun e he => hgoal e (ih (idx + 1) lo hi (idx :: errs) hcons e he)
      · exact fun e he => hgoal e (ih (idx + 1) true hi errs hkeep e he)
    · split
      · split
        · exact fun e he => hgoal e (ih (idx + 1) lo hi (idx :: errs) hcons e he)
        · exact fun e he => hgoal e (ih (idx + 1) lo true errs hkeep e he)
      · split
        · exact fun e he => hgoal e (ih (idx + 1) lo hi (idx :: errs) hcons e he)
        · exact fun e he => hgoal e (ih (idx + 1) lo hi errs hkeep e he)

private theorem lastIndexOfAux_lt (t : UInt8) (xs : List UInt8) (idx : Nat) (acc : Option Nat)
    (hacc : ∀ p, acc = some p → p < idx) (pos : Nat)
    (h : lastIndexOfAux t xs idx acc = some pos) : pos < idx + xs.length := by
  induction xs generalizing idx acc with
  | nil =>
    simp only [lastIndexOfAux] at h
    have := hacc pos h
    simp; omega
  | cons c cs ih =>
    simp only [lastIndexOfAux] at h
    have hgoal : ∀ p, p < idx + 1 + cs.length → p < idx + (c :: cs).length := by
      intro p hp; simp only [List.length_cons]; omega
    split at h
    · exact hgoal pos (ih (idx + 1) (some idx) (fun p hp => by cases hp; omega) h)
    · exact hgoal pos (ih (idx + 1) acc (fun p hp => by have := hacc p hp; omega) h)

private theorem decodeDataAux_error_lt (cs acc : List UInt8) (idx errIdx : Nat)
    (h : decodeDataAux cs idx acc = .error errIdx) : errIdx < idx + cs.length := by
  induction cs generalizing acc idx with
  | nil => simp [decodeDataAux] at h
  | cons c cs ih =>
    unfold decodeDataAux at h
    cases hrev : charsetRev c with
    | none =>
      rw [hrev] at h
      simp only [Except.error.injEq] at h
      subst h
      simp
    | some v =>
      rw [hrev] at h
      have := ih (v :: acc) (idx + 1) h
      simp only [List.length_cons]; omega

private theorem locateErrorsCombine_mem (e1 e2 : List Nat) (idx : Nat)
    (h : idx ∈ (locateErrorsCombine e1 e2).2) : idx ∈ e1 ∨ idx ∈ e2 := by
  unfold locateErrorsCombine at h
  dsimp only at h
  cases he1 : e1.isEmpty <;> cases he2 : e2.isEmpty
  · simp only [he1, he2, Bool.not_false, Bool.true_and, Bool.false_eq_true, ↓reduceIte] at h
    by_cases hlt : e2.length < e1.length
    · simp only [hlt, decide_true, ↓reduceIte] at h; exact Or.inr h
    · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte] at h; exact Or.inl h
  · simp only [he1, he2, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at h
    exact Or.inl h
  · simp only [he1, he2, Bool.false_eq_true, ↓reduceIte] at h
    exact Or.inr h
  · simp only [he1, he2, ↓reduceIte] at h
    simp at h

private theorem locateErrorsCombine_ne_empty (e1 e2 : List Nat) :
    locateErrorsCombine e1 e2 ≠ ("", []) := by
  unfold locateErrorsCombine
  dsimp only
  cases e1.isEmpty <;> cases e2.isEmpty
  · by_cases hlt : e2.length < e1.length <;> simp [hlt]
  · simp
  · simp
  · simp

theorem locateErrors_indices_in_bounds (str : List UInt8) (limit : CharLimit)
    (hlen : str.length ≤ limit.toNat) :
    ∀ idx ∈ (locateErrors str limit).2, idx < str.length := by
  unfold locateErrors
  have hnotgt : ¬(str.length > limit.toNat) := by omega
  simp only [hnotgt, ↓reduceIte]
  cases hchk : checkCharacters str with
  | mk ok errs =>
    cases ok
    · simp only [Bool.not_false, ↓reduceIte]
      have herr : errs = checkCharactersAux str 0 false false [] := by
        unfold checkCharacters at hchk
        exact congrArg Prod.snd hchk.symm
      rw [herr]
      intro idx hidx
      have := checkCharactersAux_indices_lt str 0 false false [] (by simp) idx hidx
      simpa using this
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      cases hpos : lastIndexOf separator str with
      | none => simp
      | some pos =>
        have hpos_lt : pos < str.length := by
          have := lastIndexOfAux_lt separator str 0 none (by simp) pos hpos
          simpa using this
        dsimp only
        cases hp : (pos == 0 || decide (pos + checksumSize ≥ str.length))
        · simp only [Bool.false_eq_true, ↓reduceIte]
          cases hdd : decodeDataAux (str.drop (pos + 1)) (pos + 1) [] with
          | error errIdx =>
            intro idx hidx
            simp only [List.mem_singleton] at hidx
            have hlt := decodeDataAux_error_lt (str.drop (pos + 1)) [] (pos + 1) errIdx hdd
            rw [List.length_drop] at hlt
            omega
          | ok values =>
            unfold locateErrorsData
            dsimp only
            split
            · simp
            · split
              · simp
              · intro idx hidx
                have hlen_sub : str.length - 1 - pos ≤ str.length := by omega
                rcases locateErrorsCombine_mem _ _ idx hidx with hm1 | hm2
                · exact ((locateForResidue_bounds _ (str.length - 1 - pos) str.length hlen_sub).2 idx hm1).2
                · exact ((locateForResidue_bounds _ (str.length - 1 - pos) str.length hlen_sub).2 idx hm2).2
        · intro idx hidx
          simp only [↓reduceIte, List.mem_singleton] at hidx
          subst hidx; exact hpos_lt

private theorem locateErrorsData_ne_empty (pm : UInt32) (length strLen : Nat)
    (h1 : pm ≠ encodingConstant .bech32) (h2 : pm ≠ encodingConstant .bech32m) :
    locateErrorsData pm length strLen ≠ ("", []) := by
  unfold locateErrorsData
  dsimp only
  have hres1 : (pm ^^^ encodingConstant .bech32 == 0) = false := by
    apply beq_false_of_ne
    intro hz
    apply h1
    have := congrArg (fun u : UInt32 => u ^^^ encodingConstant .bech32) hz
    rw [UInt32.xor_assoc, UInt32.xor_self, UInt32.xor_zero, UInt32.zero_xor] at this
    exact this
  have hres2 : (pm ^^^ encodingConstant .bech32m == 0) = false := by
    apply beq_false_of_ne
    intro hz
    apply h2
    have := congrArg (fun u : UInt32 => u ^^^ encodingConstant .bech32m) hz
    rw [UInt32.xor_assoc, UInt32.xor_self, UInt32.xor_zero, UInt32.zero_xor] at this
    exact this
  rw [hres1, hres2]
  simp only [Bool.false_eq_true, ↓reduceIte]
  exact locateErrorsCombine_ne_empty _ _

theorem locateErrors_empty_iff_decode_valid (str : List UInt8) (limit : CharLimit) :
    locateErrors str limit = ("", []) ↔ (decode str limit).encoding ≠ .invalid := by
  constructor
  · intro hloc hinv
    unfold locateErrors at hloc
    by_cases hl : str.length > limit.toNat
    · simp [hl] at hloc
    · simp only [hl, ↓reduceIte] at hloc
      cases hchk : checkCharacters str with
      | mk ok errs =>
        rw [hchk] at hloc
        cases ok
        · simp at hloc
        · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hloc
          cases hpos : lastIndexOf separator str with
          | none =>
            rw [hpos] at hloc
            simp at hloc
          | some pos =>
            rw [hpos] at hloc
            dsimp only at hloc
            cases hp : (pos == 0 || decide (pos + checksumSize ≥ str.length))
            · rw [hp] at hloc
              simp only [Bool.false_eq_true, ↓reduceIte] at hloc
              cases hdd : decodeDataAux (str.drop (pos + 1)) (pos + 1) [] with
              | error idx =>
                rw [hdd] at hloc
                simp at hloc
              | ok values =>
                rw [hdd] at hloc
                dsimp only at hloc
                unfold decode at hinv
                have hchk1 : (checkCharacters str).1 = true := by rw [hchk]
                simp only [hchk1, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hl, hpos, hp, hdd] at hinv
                unfold verifyChecksum at hinv
                by_cases h1 : polyMod (preparePolynomialCoefficients ((str.take pos).map lowerCase) values) = encodingConstant .bech32
                · simp only [h1, beq_self_eq_true, ↓reduceIte] at hinv
                  exact Encoding.noConfusion hinv
                · by_cases h2 : polyMod (preparePolynomialCoefficients ((str.take pos).map lowerCase) values) = encodingConstant .bech32m
                  · have hne : (encodingConstant .bech32m == encodingConstant .bech32) = false := by decide
                    simp only [h2, hne, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true] at hinv
                    exact Encoding.noConfusion hinv
                  · exact locateErrorsData_ne_empty _ _ _ h1 h2 hloc
            · rw [hp] at hloc
              simp at hloc
  · exact locateErrors_valid_empty str limit

theorem locateErrors_invalid_separator_pos (str : List UInt8) (limit : CharLimit) (pos : Nat)
    (hlen : str.length ≤ limit.toNat)
    (hchars : (checkCharacters str).1 = true)
    (hpos : lastIndexOf separator str = some pos)
    (hbad : pos = 0 ∨ pos + checksumSize ≥ str.length) :
    locateErrors str limit = ("Invalid separator position", [pos]) := by
  unfold locateErrors
  have hnotgt : ¬(str.length > limit.toNat) := by omega
  cases hchk : checkCharacters str with
  | mk ok errs =>
    rw [hchk] at hchars
    have hok : ok = true := hchars
    have hp : (pos == 0 || decide (pos + checksumSize ≥ str.length)) = true := by
      rcases hbad with rfl | hge
      · rfl
      · simp [hge]
    simp only [hnotgt, ↓reduceIte, hok, Bool.not_true, Bool.false_eq_true, hpos, hp]

theorem locateErrors_invalid_or_mixed_case (str : List UInt8) (limit : CharLimit)
    (hlen : str.length ≤ limit.toNat)
    (hbad : (checkCharacters str).1 = false) :
    (locateErrors str limit).1 = "Invalid character or mixed case" ∧
    (locateErrors str limit).2 ≠ [] := by
  unfold locateErrors
  have hnotgt : ¬(str.length > limit.toNat) := by omega
  cases hchk : checkCharacters str with
  | mk ok errs =>
    rw [hchk] at hbad
    have hok : ok = false := hbad
    simp only [hnotgt, ↓reduceIte, hok, Bool.not_false]
    refine ⟨True.intro, ?_⟩
    intro heq
    unfold checkCharacters at hchk
    have h1 := congrArg Prod.fst hchk
    have h2 := congrArg Prod.snd hchk
    dsimp only at h1 h2
    rw [heq] at h2
    rw [h2] at h1
    rw [hok] at h1
    exact Bool.noConfusion h1

theorem locateErrors_invalid_base32_char (str : List UInt8) (limit : CharLimit) (pos idx : Nat)
    (hlen : str.length ≤ limit.toNat)
    (hchars : (checkCharacters str).1 = true)
    (hpos : lastIndexOf separator str = some pos)
    (hp_ok : pos ≠ 0 ∧ pos + checksumSize < str.length)
    (herr : decodeDataAux (str.drop (pos + 1)) (pos + 1) [] = .error idx) :
    locateErrors str limit = ("Invalid Base 32 character", [idx]) := by
  unfold locateErrors
  have hnotgt : ¬(str.length > limit.toNat) := by omega
  cases hchk : checkCharacters str with
  | mk ok errs =>
    rw [hchk] at hchars
    have hok : ok = true := hchars
    have hp : (pos == 0 || decide (pos + checksumSize ≥ str.length)) = false := by
      have h1 : (pos == 0) = false := beq_false_of_ne hp_ok.1
      have h2 : decide (pos + checksumSize ≥ str.length) = false := decide_eq_false (by omega)
      rw [h1, h2]; rfl
    simp only [hnotgt, ↓reduceIte, hok, Bool.not_true, Bool.false_eq_true, hpos, hp, herr]

def gf32MulAux : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, acc => acc
  | rem + 1, a, b, acc =>
    let acc' := if (b &&& 1) != 0 then acc ^^^ a else acc
    let a1 := a <<< 1
    let a2 := if (a1 &&& 32) != 0 then a1 ^^^ 41 else a1
    gf32MulAux rem a2 (b >>> 1) acc'

def gf32Mul (a b : Nat) : Nat :=
  gf32MulAux 5 (a &&& 31) (b &&& 31) 0

def gf1024MulGen (v : Nat) : Nat :=
  let v0 := v &&& 31
  let v1 := v >>> 5
  ((gf32Mul v1 9 ^^^ v0) <<< 5) ||| gf32Mul v1 23

def gf1024Mul (a b : Nat) : Nat :=
  let a0 := a &&& 31
  let a1 := a >>> 5
  let b0 := b &&& 31
  let b1 := b >>> 5
  let p11 := gf32Mul a1 b1
  let c0 := gf32Mul a0 b0 ^^^ gf32Mul p11 23
  let c1 := gf32Mul a1 b0 ^^^ gf32Mul a0 b1 ^^^ gf32Mul p11 9
  (c1 <<< 5) ||| c0

def gf1024Pow : Nat → Nat
  | 0 => 1
  | n + 1 => gf1024MulGen (gf1024Pow n)

def gf1024PowFastAux : Nat → Nat → Nat
  | 0, _ => 1
  | fuel + 1, n =>
    if n == 0 then 1
    else
      let half := gf1024PowFastAux fuel (n / 2)
      let sq := gf1024Mul half half
      if n % 2 == 0 then sq else gf1024MulGen sq

def gf1024PowFast (n : Nat) : Nat :=
  gf1024PowFastAux 11 n

def packSyndrome (s0 s1 s2 : Nat) : UInt32 :=
  ((s2 <<< 20) ||| (s1 <<< 10) ||| s0).toUInt32

def syndromeMulRoot (syn : UInt32) : UInt32 :=
  let s0 := (syn &&& 0x3FF).toNat
  let s1 := ((syn >>> 10) &&& 0x3FF).toNat
  let s2 := (syn >>> 20).toNat
  packSyndrome
    (gf1024Mul s0 (gf1024Exp.getD 997 0))
    (gf1024Mul s1 (gf1024Exp.getD 998 0))
    (gf1024Mul s2 (gf1024Exp.getD 999 0))

private theorem nat_and_31_lt (a : Nat) : a &&& 31 < 32 := by
  rw [show (31 : Nat) = 2 ^ 5 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_lt a (by decide)

private theorem nat_shr5_lt (a : Nat) (ha : a < 1024) : a >>> 5 < 32 := by
  rw [Nat.shiftRight_eq_div_pow]
  omega

private theorem nat_and_31_of_lt (a : Nat) (ha : a < 32) : a &&& 31 = a := by
  rw [show (31 : Nat) = 2 ^ 5 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_eq_of_lt ha

private theorem gf32Mul_lt_32_fin : ∀ a b : Fin 32, gf32Mul a.val b.val < 32 := by
  decide +kernel

private theorem gf32Mul_lt_32 (a b : Nat) : gf32Mul a b < 32 := by
  unfold gf32Mul
  have ha := nat_and_31_lt a
  have hb := nat_and_31_lt b
  have h := gf32Mul_lt_32_fin ⟨a &&& 31, ha⟩ ⟨b &&& 31, hb⟩
  unfold gf32Mul at h
  rwa [nat_and_31_of_lt _ ha, nat_and_31_of_lt _ hb] at h

private theorem gf32Mul_comm_fin : ∀ a b : Fin 32, gf32Mul a.val b.val = gf32Mul b.val a.val := by
  decide +kernel

private theorem gf32Mul_comm (a b : Nat) : gf32Mul a b = gf32Mul b a := by
  unfold gf32Mul
  have ha := nat_and_31_lt a
  have hb := nat_and_31_lt b
  have h := gf32Mul_comm_fin ⟨a &&& 31, ha⟩ ⟨b &&& 31, hb⟩
  unfold gf32Mul at h
  rwa [nat_and_31_of_lt _ ha, nat_and_31_of_lt _ hb] at h

private theorem gf32Mul_one_fin : ∀ a : Fin 32, gf32Mul a.val 1 = a.val := by
  decide +kernel

private theorem gf32Mul_zero_fin : ∀ a : Fin 32, gf32Mul a.val 0 = 0 := by
  decide +kernel

private theorem gf32Mul_assoc_9_fin : ∀ a b : Fin 32,
    gf32Mul (gf32Mul a.val b.val) 9 = gf32Mul a.val (gf32Mul b.val 9) := by
  decide +kernel

private theorem gf32Mul_assoc_23_fin : ∀ a b : Fin 32,
    gf32Mul (gf32Mul a.val b.val) 23 = gf32Mul a.val (gf32Mul b.val 23) := by
  decide +kernel

private theorem gf32Mul_xor_left_fin : ∀ a b c : Fin 32,
    gf32Mul (a.val ^^^ b.val) c.val = gf32Mul a.val c.val ^^^ gf32Mul b.val c.val := by
  decide +kernel

private theorem nat_xor_lt_32 (a b : Nat) (ha : a < 32) (hb : b < 32) : a ^^^ b < 32 := by
  have := Nat.xor_lt_two_pow (n := 5) ha hb
  simpa using this

private theorem gf32Mul_xor_left (a b c : Nat) (ha : a < 32) (hb : b < 32) (hc : c < 32) :
    gf32Mul (a ^^^ b) c = gf32Mul a c ^^^ gf32Mul b c :=
  gf32Mul_xor_left_fin ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩

private theorem gf32Mul_xor_right (a b c : Nat) (ha : a < 32) (hb : b < 32) (hc : c < 32) :
    gf32Mul a (b ^^^ c) = gf32Mul a b ^^^ gf32Mul a c := by
  rw [gf32Mul_comm a (b ^^^ c), gf32Mul_xor_left b c a hb hc ha, gf32Mul_comm b a, gf32Mul_comm c a]

private theorem gf32Mul_assoc_9 (a b : Nat) (ha : a < 32) (hb : b < 32) :
    gf32Mul (gf32Mul a b) 9 = gf32Mul a (gf32Mul b 9) :=
  gf32Mul_assoc_9_fin ⟨a, ha⟩ ⟨b, hb⟩

private theorem gf32Mul_assoc_23 (a b : Nat) (ha : a < 32) (hb : b < 32) :
    gf32Mul (gf32Mul a b) 23 = gf32Mul a (gf32Mul b 23) :=
  gf32Mul_assoc_23_fin ⟨a, ha⟩ ⟨b, hb⟩

private theorem nat_pack5_and31 (hi lo : Nat) (hlo : lo < 32) :
    ((hi <<< 5) ||| lo) &&& 31 = lo := by
  apply Nat.eq_of_testBit_eq; intro k
  simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_shiftLeft]
  by_cases hk : k < 5
  · have h31 : Nat.testBit 31 k = true := by
      rw [show (31 : Nat) = 2 ^ 5 - 1 from rfl, Nat.testBit_two_pow_sub_one]; exact decide_eq_true hk
    have hge : ¬(5 ≤ k) := by omega
    simp [h31, hge]
  · have h31 : Nat.testBit 31 k = false :=
      nat_testBit_false_of_lt 31 k (by have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : 5 ≤ k); omega)
    have hlo0 : Nat.testBit lo k = false :=
      nat_testBit_false_of_lt lo k (by have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : 5 ≤ k); omega)
    simp [h31, hlo0]

private theorem nat_pack5_shr5 (hi lo : Nat) (hlo : lo < 32) :
    ((hi <<< 5) ||| lo) >>> 5 = hi := by
  apply Nat.eq_of_testBit_eq; intro k
  simp only [Nat.testBit_shiftRight, Nat.testBit_or, Nat.testBit_shiftLeft]
  have hlo0 : Nat.testBit lo (5 + k) = false :=
    nat_testBit_false_of_lt lo (5 + k) (by have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : 5 ≤ 5 + k); omega)
  simp [hlo0]

private theorem nat_pack5_eq (a : Nat) : ((a >>> 5) <<< 5) ||| (a &&& 31) = a := by
  apply Nat.eq_of_testBit_eq; intro k
  simp only [Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_shiftRight, Nat.testBit_and]
  by_cases hk : k < 5
  · have h31 : Nat.testBit 31 k = true := by
      rw [show (31 : Nat) = 2 ^ 5 - 1 from rfl, Nat.testBit_two_pow_sub_one]; exact decide_eq_true hk
    have hge : ¬(5 ≤ k) := by omega
    simp [h31, hge]
  · have h31 : Nat.testBit 31 k = false :=
      nat_testBit_false_of_lt 31 k (by have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : 5 ≤ k); omega)
    have hge : 5 ≤ k := by omega
    simp [h31, hge, show 5 + (k - 5) = k by omega]

private theorem gf1024MulGen_lt_1024 (v : Nat) : gf1024MulGen v < 1024 := by
  unfold gf1024MulGen
  dsimp only
  have h0 : gf32Mul (v >>> 5) 23 < 32 := gf32Mul_lt_32 _ _
  have h1 : gf32Mul (v >>> 5) 9 ^^^ (v &&& 31) < 32 :=
    nat_xor_lt_32 _ _ (gf32Mul_lt_32 _ _) (nat_and_31_lt v)
  have hsh : ((gf32Mul (v >>> 5) 9 ^^^ (v &&& 31)) <<< 5) < 2 ^ 10 := by
    rw [Nat.shiftLeft_eq]; omega
  exact Nat.or_lt_two_pow hsh (by omega)

private theorem gf1024Pow_lt_1024 (n : Nat) : gf1024Pow n < 1024 := by
  cases n with
  | zero => decide
  | succ k => exact gf1024MulGen_lt_1024 _

theorem gf1024Mul_one_right (a : Nat) (ha : a < 1024) : gf1024Mul a 1 = a := by
  unfold gf1024Mul
  dsimp only
  have ha0 : a &&& 31 < 32 := nat_and_31_lt a
  have ha1 : a >>> 5 < 32 := nat_shr5_lt a ha
  have h10 : (1 : Nat) &&& 31 = 1 := rfl
  have h11 : (1 : Nat) >>> 5 = 0 := rfl
  rw [h10, h11]
  have hz1 : gf32Mul (a >>> 5) 0 = 0 := gf32Mul_zero_fin ⟨a >>> 5, ha1⟩
  have hz2 : gf32Mul (a &&& 31) 0 = 0 := gf32Mul_zero_fin ⟨a &&& 31, ha0⟩
  have hz3 : gf32Mul 0 23 = 0 := by decide
  have hz4 : gf32Mul 0 9 = 0 := by decide
  have ho1 : gf32Mul (a &&& 31) 1 = a &&& 31 := gf32Mul_one_fin ⟨a &&& 31, ha0⟩
  have ho2 : gf32Mul (a >>> 5) 1 = a >>> 5 := gf32Mul_one_fin ⟨a >>> 5, ha1⟩
  rw [hz1, hz2, hz3, hz4, ho1, ho2]
  simp only [Nat.xor_zero]
  exact nat_pack5_eq a

private theorem gf1024Mul_zero_left (b : Nat) : gf1024Mul 0 b = 0 := by
  unfold gf1024Mul
  dsimp only
  have h00 : (0 : Nat) &&& 31 = 0 := rfl
  have h01 : (0 : Nat) >>> 5 = 0 := rfl
  rw [h00, h01]
  have hz : ∀ y, gf32Mul 0 y = 0 := fun y => by
    rw [gf32Mul_comm]
    unfold gf32Mul
    have hy := nat_and_31_lt y
    have h := gf32Mul_zero_fin ⟨y &&& 31, hy⟩
    unfold gf32Mul at h
    rwa [nat_and_31_of_lt _ hy] at h
  rw [hz, hz, hz, hz]
  rfl

theorem gf1024Mul_mulGen_right (a b : Nat) (ha : a < 1024) (hb : b < 1024) :
    gf1024Mul a (gf1024MulGen b) = gf1024MulGen (gf1024Mul a b) := by
  unfold gf1024Mul gf1024MulGen
  dsimp only
  have ha0 : a &&& 31 < 32 := nat_and_31_lt a
  have ha1 : a >>> 5 < 32 := nat_shr5_lt a ha
  have hb0 : b &&& 31 < 32 := nat_and_31_lt b
  have hb1 : b >>> 5 < 32 := nat_shr5_lt b hb
  have hlo1 : gf32Mul (b >>> 5) 23 < 32 := gf32Mul_lt_32 _ _
  have hlo2 : gf32Mul (a &&& 31) (b &&& 31) ^^^ gf32Mul (gf32Mul (a >>> 5) (b >>> 5)) 23 < 32 :=
    nat_xor_lt_32 _ _ (gf32Mul_lt_32 _ _) (gf32Mul_lt_32 _ _)
  rw [nat_pack5_and31 _ _ hlo1, nat_pack5_shr5 _ _ hlo1,
      nat_pack5_and31 _ _ hlo2, nat_pack5_shr5 _ _ hlo2]
  have h9b1 : gf32Mul (b >>> 5) 9 < 32 := gf32Mul_lt_32 _ _
  have ha1b0 : gf32Mul (a >>> 5) (b &&& 31) < 32 := gf32Mul_lt_32 _ _
  have ha0b1 : gf32Mul (a &&& 31) (b >>> 5) < 32 := gf32Mul_lt_32 _ _
  congr 1
  · congr 1
    rw [gf32Mul_xor_right _ _ _ ha1 h9b1 hb0,
        gf32Mul_xor_right _ _ _ ha0 h9b1 hb0,
        gf32Mul_xor_left _ _ _ (gf32Mul_lt_32 _ _) ha1b0 (by decide),
        gf32Mul_xor_left _ _ _ (nat_xor_lt_32 _ _ ha1b0 ha0b1) (gf32Mul_lt_32 _ _) (by decide),
        gf32Mul_xor_left _ _ _ ha1b0 ha0b1 (by decide),
        ← gf32Mul_assoc_23 _ _ ha1 hb1,
        ← gf32Mul_assoc_9 _ _ ha0 hb1,
        ← gf32Mul_assoc_9 _ _ ha1 hb1]
    let t1 := gf32Mul (gf32Mul (a >>> 5) (b >>> 5)) 23
    let t2 := gf32Mul (gf32Mul (a &&& 31) (b >>> 5)) 9
    let t3 := gf32Mul (a &&& 31) (b &&& 31)
    let t4 := gf32Mul (gf32Mul (gf32Mul (a >>> 5) (b >>> 5)) 9) 9
    let t5 := gf32Mul (gf32Mul (a >>> 5) (b &&& 31)) 9
    change (t1 ^^^ (t2 ^^^ t3)) ^^^ (t4 ^^^ t5) = ((t5 ^^^ t2) ^^^ t4) ^^^ (t3 ^^^ t1)
    apply Nat.eq_of_testBit_eq; intro k
    simp only [Nat.testBit_xor]
    cases Nat.testBit t1 k <;> cases Nat.testBit t2 k <;> cases Nat.testBit t3 k <;>
      cases Nat.testBit t4 k <;> cases Nat.testBit t5 k <;> rfl
  · rw [gf32Mul_xor_right _ _ _ ha1 h9b1 hb0,
        gf32Mul_xor_left _ _ _ (gf32Mul_lt_32 _ _) ha1b0 (by decide),
        gf32Mul_xor_left _ _ _ (nat_xor_lt_32 _ _ ha1b0 ha0b1) (gf32Mul_lt_32 _ _) (by decide),
        gf32Mul_xor_left _ _ _ ha1b0 ha0b1 (by decide),
        ← gf32Mul_assoc_23 _ _ ha0 hb1,
        ← gf32Mul_assoc_9 _ _ ha1 hb1]
    let u1 := gf32Mul (gf32Mul (a &&& 31) (b >>> 5)) 23
    let u2 := gf32Mul (gf32Mul (gf32Mul (a >>> 5) (b >>> 5)) 9) 23
    let u3 := gf32Mul (gf32Mul (a >>> 5) (b &&& 31)) 23
    change u1 ^^^ (u2 ^^^ u3) = (u3 ^^^ u1) ^^^ u2
    apply Nat.eq_of_testBit_eq; intro k
    simp only [Nat.testBit_xor]
    cases Nat.testBit u1 k <;> cases Nat.testBit u2 k <;> cases Nat.testBit u3 k <;> rfl

theorem gf1024Pow_add (a b : Nat) :
    gf1024Pow (a + b) = gf1024Mul (gf1024Pow a) (gf1024Pow b) := by
  induction b with
  | zero =>
    rw [Nat.add_zero, gf1024Pow, gf1024Mul_one_right _ (gf1024Pow_lt_1024 a)]
  | succ k ih =>
    rw [Nat.add_succ, gf1024Pow, gf1024Pow, ih,
        gf1024Mul_mulGen_right _ _ (gf1024Pow_lt_1024 a) (gf1024Pow_lt_1024 k)]

theorem gf1024PowFastAux_eq (fuel n : Nat) (h : n < 2 ^ fuel) :
    gf1024PowFastAux fuel n = gf1024Pow n := by
  induction fuel generalizing n with
  | zero =>
    have h0 : n = 0 := by omega
    subst h0; rfl
  | succ f ih =>
    unfold gf1024PowFastAux
    by_cases hn0 : n = 0
    · subst hn0; rfl
    · have hne : (n == 0) = false := beq_false_of_ne hn0
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
      have hhalf : n / 2 < 2 ^ f := by
        have : 2 ^ (f + 1) = 2 * 2 ^ f := by rw [Nat.pow_succ, Nat.mul_comm]
        omega
      rw [ih (n / 2) hhalf, ← gf1024Pow_add]
      by_cases hmod : n % 2 = 0
      · simp only [hmod, beq_self_eq_true, ↓reduceIte]
        congr 1; omega
      · have hb : (n % 2 == 0) = false := beq_false_of_ne hmod
        simp only [hb, Bool.false_eq_true, ↓reduceIte]
        conv => rhs; rw [show n = (n / 2 + n / 2) + 1 by omega]
        rfl

theorem gf1024PowFast_eq (n : Nat) (h : n < 2048) : gf1024PowFast n = gf1024Pow n :=
  gf1024PowFastAux_eq 11 n h

private theorem gf1024Pow_1023 : gf1024Pow 1023 = 1 := by
  rw [← gf1024PowFast_eq 1023 (by decide)]; decide +kernel

private theorem gf1024Pow_341_ne_one : gf1024Pow 341 ≠ 1 := by
  rw [← gf1024PowFast_eq 341 (by decide)]; decide +kernel

private theorem gf1024Pow_93_ne_one : gf1024Pow 93 ≠ 1 := by
  rw [← gf1024PowFast_eq 93 (by decide)]; decide +kernel

private theorem gf1024Pow_33_ne_one : gf1024Pow 33 ≠ 1 := by
  rw [← gf1024PowFast_eq 33 (by decide)]; decide +kernel

private theorem gf1024Pow_mul_eq_one (d m : Nat) (hd : gf1024Pow d = 1) :
    gf1024Pow (m * d) = 1 := by
  induction m with
  | zero => simp [gf1024Pow]
  | succ k ih =>
    rw [Nat.succ_mul, gf1024Pow_add, ih, hd]
    decide

private theorem gf1024Pow_sub_eq_one (a b : Nat) (hle : a ≤ b)
    (ha : gf1024Pow a = 1) (hb : gf1024Pow b = 1) : gf1024Pow (b - a) = 1 := by
  have h1 : gf1024Pow b = gf1024Pow (b - a + a) := by congr 1; omega
  rw [h1, gf1024Pow_add, ha, gf1024Mul_one_right _ (gf1024Pow_lt_1024 _)] at hb
  exact hb

private theorem gf1024Pow_mod_eq_one (a b : Nat)
    (ha : gf1024Pow a = 1) (hb : gf1024Pow b = 1) : gf1024Pow (a % b) = 1 := by
  have hdiv : a = (a / b) * b + a % b := by
    rw [Nat.mul_comm]; exact (Nat.div_add_mod a b).symm
  have hmul : gf1024Pow ((a / b) * b) = 1 := gf1024Pow_mul_eq_one b (a / b) hb
  have hsub := gf1024Pow_sub_eq_one ((a / b) * b) a (by omega) hmul ha
  rwa [show a - a / b * b = a % b by omega] at hsub

private theorem gf1024Pow_gcd_eq_one (a b : Nat)
    (ha : gf1024Pow a = 1) (hb : gf1024Pow b = 1) : gf1024Pow (Nat.gcd a b) = 1 := by
  by_cases ha0 : a = 0
  · subst ha0; simpa using hb
  · rw [Nat.gcd_rec]
    exact gf1024Pow_gcd_eq_one (b % a) a (gf1024Pow_mod_eq_one b a hb ha) ha
termination_by a
decreasing_by exact Nat.mod_lt b (Nat.pos_of_ne_zero ha0)

private theorem gf1024Pow_mod_1023 (n : Nat) : gf1024Pow (n % 1023) = gf1024Pow n := by
  have hdiv : n = (n / 1023) * 1023 + n % 1023 := by
    rw [Nat.mul_comm]; exact (Nat.div_add_mod n 1023).symm
  have h1 := gf1024Pow_mul_eq_one 1023 (n / 1023) gf1024Pow_1023
  conv => rhs; rw [hdiv, Nat.add_comm, gf1024Pow_add, h1, gf1024Mul_one_right _ (gf1024Pow_lt_1024 _)]

private theorem dvd_1023_prime_factor : ∀ q : Fin 1024,
    (1 < q.val && 1023 % q.val == 0) = true →
    (q.val % 3 == 0 || q.val % 11 == 0 || q.val % 31 == 0) = true := by
  decide +kernel

theorem gf1024Pow_ne_one (k : Nat) (hk0 : 0 < k) (hk1 : k < 1023) : gf1024Pow k ≠ 1 := by
  intro hk
  let d := Nat.gcd k 1023
  have hd_one : gf1024Pow d = 1 := gf1024Pow_gcd_eq_one k 1023 hk gf1024Pow_1023
  have hd_dvd : d ∣ 1023 := Nat.gcd_dvd_right k 1023
  have hd_le : d ≤ k := Nat.le_of_dvd hk0 (Nat.gcd_dvd_left k 1023)
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left 1023 hk0
  have hd_lt : d < 1023 := by omega
  rcases hd_dvd with ⟨q, hq⟩
  have hq_gt1 : 1 < q := by
    cases q with
    | zero => simp at hq
    | succ q' =>
      cases q' with
      | zero => simp at hq; omega
      | succ _ => omega
  have hq_le : q ≤ 1023 := Nat.le_of_dvd (by decide) ⟨d, by rw [Nat.mul_comm]; exact hq⟩
  have hq_mod : 1023 % q = 0 := by rw [hq, Nat.mul_mod_left]
  have hpf := dvd_1023_prime_factor ⟨q, by omega⟩ (by simp [hq_gt1, hq_mod])
  simp only [Bool.or_eq_true, beq_iff_eq] at hpf
  rcases hpf with (h3 | h11) | h31
  · have hr : d * (q / 3) = 341 := by
      have : 3 * (d * (q / 3)) = 3 * 341 := by
        have hq3 : 3 * (q / 3) = q := by omega
        calc 3 * (d * (q / 3)) = d * (3 * (q / 3)) := by rw [← Nat.mul_assoc, Nat.mul_comm 3 d, Nat.mul_assoc]
          _ = d * q := by rw [hq3]
          _ = 1023 := hq.symm
          _ = 3 * 341 := by decide
      exact Nat.mul_left_cancel (by decide : 0 < 3) this
    have := gf1024Pow_mul_eq_one d (q / 3) hd_one
    rw [Nat.mul_comm, hr] at this
    exact gf1024Pow_341_ne_one this
  · have hr : d * (q / 11) = 93 := by
      have : 11 * (d * (q / 11)) = 11 * 93 := by
        have hq11 : 11 * (q / 11) = q := by omega
        calc 11 * (d * (q / 11)) = d * (11 * (q / 11)) := by rw [← Nat.mul_assoc, Nat.mul_comm 11 d, Nat.mul_assoc]
          _ = d * q := by rw [hq11]
          _ = 1023 := hq.symm
          _ = 11 * 93 := by decide
      exact Nat.mul_left_cancel (by decide : 0 < 11) this
    have := gf1024Pow_mul_eq_one d (q / 11) hd_one
    rw [Nat.mul_comm, hr] at this
    exact gf1024Pow_93_ne_one this
  · have hr : d * (q / 31) = 33 := by
      have : 31 * (d * (q / 31)) = 31 * 33 := by
        have hq31 : 31 * (q / 31) = q := by omega
        calc 31 * (d * (q / 31)) = d * (31 * (q / 31)) := by rw [← Nat.mul_assoc, Nat.mul_comm 31 d, Nat.mul_assoc]
          _ = d * q := by rw [hq31]
          _ = 1023 := hq.symm
          _ = 31 * 33 := by decide
      exact Nat.mul_left_cancel (by decide : 0 < 31) this
    have := gf1024Pow_mul_eq_one d (q / 31) hd_one
    rw [Nat.mul_comm, hr] at this
    exact gf1024Pow_33_ne_one this

theorem gf1024Pow_pos (n : Nat) : 1 ≤ gf1024Pow n ∧ gf1024Pow n < 1024 := by
  refine ⟨?_, gf1024Pow_lt_1024 n⟩
  by_cases hz : gf1024Pow n = 0
  · exfalso
    have h1 := gf1024Pow_mod_1023 n
    rw [hz] at h1
    have hm_lt : n % 1023 < 1023 := Nat.mod_lt n (by decide)
    have hprod := gf1024Pow_add (n % 1023) (1023 - n % 1023)
    rw [Nat.add_sub_of_le (Nat.le_of_lt hm_lt), gf1024Pow_1023, h1, gf1024Mul_zero_left] at hprod
    exact Nat.one_ne_zero hprod
  · omega

theorem gf1024Pow_inj (i j : Nat) (hi : i < 1023) (hj : j < 1023)
    (heq : gf1024Pow i = gf1024Pow j) : i = j := by
  have hstep : ∀ a b, a < b → b < 1023 → gf1024Pow a = gf1024Pow b → False := by
    intro a b hab hb heq'
    have h1 := gf1024Pow_add (1023 - a) b
    rw [← heq', ← gf1024Pow_add, Nat.sub_add_cancel (by omega), gf1024Pow_1023] at h1
    rw [show 1023 - a + b = (b - a) + 1023 by omega, gf1024Pow_add, gf1024Pow_1023,
        gf1024Mul_one_right _ (gf1024Pow_lt_1024 _)] at h1
    exact gf1024Pow_ne_one (b - a) (by omega) (by omega) h1
  by_cases hlt : i < j
  · exact False.elim (hstep i j hlt hj heq)
  · by_cases hgt : j < i
    · exact False.elim (hstep j i hgt hi heq.symm)
    · omega

private theorem not_mem_erase_self_of_nodup : ∀ (xs : List Nat) (a : Nat),
    xs.Nodup → a ∉ xs.erase a
  | [], _, _ => by simp
  | x :: xs, a, hnd => by
    rw [List.nodup_cons] at hnd
    unfold List.erase
    by_cases hxa : x = a
    · subst hxa; simp [hnd.1]
    · have hb : (x == a) = false := beq_false_of_ne hxa
      simp only [hb, List.mem_cons, not_or]
      exact ⟨Ne.symm hxa, not_mem_erase_self_of_nodup xs a hnd.2⟩

private theorem nodup_map_on (f : Nat → Nat) : ∀ (xs : List Nat),
    xs.Nodup → (∀ a ∈ xs, ∀ b ∈ xs, f a = f b → a = b) → (xs.map f).Nodup
  | [], _, _ => by simp
  | x :: xs, hnd, hinj => by
    rw [List.nodup_cons] at hnd
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, nodup_map_on f xs hnd.2 (fun a ha b hb => hinj a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb))⟩
    intro hm
    rcases List.mem_map.mp hm with ⟨y, hy, hfy⟩
    have hxy := hinj y (List.mem_cons_of_mem _ hy) x (List.mem_cons_self ..) hfy
    subst hxy
    exact hnd.1 hy

private theorem nodup_list_lt_length_le : ∀ (n : Nat) (xs : List Nat),
    xs.Nodup → (∀ y ∈ xs, y < n) → xs.length ≤ n
  | 0, [], _, _ => Nat.le_refl 0
  | 0, x :: _, _, hlt => by have := hlt x (List.mem_cons_self ..); omega
  | n + 1, xs, hnd, hlt => by
    by_cases hmem : n ∈ xs
    · have hnd' : (xs.erase n).Nodup := hnd.erase n
      have hlt' : ∀ y ∈ xs.erase n, y < n := by
        intro y hy
        have hne : y ≠ n := fun heq => not_mem_erase_self_of_nodup xs n hnd (heq ▸ hy)
        have hmem_xs : y ∈ xs := List.mem_of_mem_erase hy
        have := hlt y hmem_xs
        omega
      have hle := nodup_list_lt_length_le n (xs.erase n) hnd' hlt'
      have hlen : (xs.erase n).length = xs.length - 1 := List.length_erase_of_mem hmem
      have hpos : 1 ≤ xs.length := by
        cases xs with | nil => simp at hmem | cons _ _ => simp
      omega
    · have hlt' : ∀ y ∈ xs, y < n := by
        intro y hy
        have hne : y ≠ n := fun heq => hmem (heq ▸ hy)
        have := hlt y hy
        omega
      have hle := nodup_list_lt_length_le n xs hnd hlt'
      omega

theorem gf1024Pow_surj (x : Nat) (hx1 : 1 ≤ x) (hx2 : x < 1024) :
    ∃ i, i < 1023 ∧ gf1024Pow i = x := by
  let xs := (List.range 1023).map (fun i => gf1024Pow i - 1)
  have hlen : xs.length = 1023 := by simp [xs]
  have hlt : ∀ y ∈ xs, y < 1023 := by
    intro y hy
    rcases List.mem_map.mp hy with ⟨i, _, rfl⟩
    have := gf1024Pow_pos i
    omega
  have hnd : xs.Nodup := by
    apply nodup_map_on (fun i => gf1024Pow i - 1) (List.range 1023) List.nodup_range
    intro a ha b hb heq
    have ha' : a < 1023 := List.mem_range.mp ha
    have hb' : b < 1023 := List.mem_range.mp hb
    have hpa := (gf1024Pow_pos a).1
    have hpb := (gf1024Pow_pos b).1
    exact gf1024Pow_inj a b ha' hb' (by omega)
  by_cases hmem : x - 1 ∈ xs
  · rcases List.mem_map.mp hmem with ⟨i, hi, heq⟩
    have hi' : i < 1023 := List.mem_range.mp hi
    have hpi := (gf1024Pow_pos i).1
    exact ⟨i, hi', by omega⟩
  · exfalso
    have hnd2 : ((x - 1) :: xs).Nodup := List.nodup_cons.mpr ⟨hmem, hnd⟩
    have hlt2 : ∀ y ∈ (x - 1) :: xs, y < 1023 := by
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hm
      · omega
      · exact hlt y hm
    have hle := nodup_list_lt_length_le 1023 ((x - 1) :: xs) hnd2 hlt2
    simp only [List.length_cons, hlen] at hle
    omega

private def gf32Tables : Array Nat × Array Int :=
  gf32Loop 30 1 1 ((Array.replicate 31 0).setIfInBounds 0 1)
    (((Array.replicate 32 0).setIfInBounds 0 (-1)).setIfInBounds 1 0)

private theorem gf32Tables_mul23 : ∀ v1 : Fin 32,
    (if v1.val != 0 then
      let l1 := (gf32Tables.2.getD v1.val 0).toNat
      let l23 := (gf32Tables.2.getD 23 0).toNat
      gf32Tables.1.getD ((l1 + l23) % 31) 0
    else 0) = gf32Mul v1.val 23 := by
  decide +kernel

private theorem gf32Tables_mul9 : ∀ v1 : Fin 32,
    (if v1.val != 0 then
      let l1 := (gf32Tables.2.getD v1.val 0).toNat
      let l9 := (gf32Tables.2.getD 9 0).toNat
      gf32Tables.1.getD ((l1 + l9) % 31) 0
    else 0) = gf32Mul v1.val 9 := by
  decide +kernel

private theorem array_getD_setIfInBounds {α : Type} (arr : Array α) (idx j : Nat) (val d : α)
    (hidx : idx < arr.size) :
    (arr.setIfInBounds idx val).getD j d = if j = idx then val else arr.getD j d := by
  by_cases hjeq : j = idx
  · subst hjeq
    simp [Array.getD, hidx]
  · simp only [hjeq, ↓reduceIte, Array.getD, Array.size_setIfInBounds]
    by_cases hjlt : j < arr.size
    · simp only [hjlt, ↓reduceDIte]
      exact Array.getElem_setIfInBounds_ne (xs := arr) (i := idx) (a := val) (j := j) (hj := hjlt) (Ne.symm hjeq)
    · simp [hjlt]

private theorem gf1024Loop_spec (rem i v : Nat) (exp : Array Nat) (log : Array Int)
    (hi : 1 ≤ i) (hbound : i + rem ≤ 1023)
    (hexp_sz : exp.size = 1023) (hlog_sz : log.size = 1024)
    (hv : v = gf1024Pow (i - 1))
    (hexp : ∀ k, k < i → exp.getD k 0 = gf1024Pow k)
    (hlog : ∀ k, k < i → log.getD (gf1024Pow k) (-1) = Int.ofNat k)
    (hlog0 : log.getD 0 0 = -1) :
    let res := gf1024Loop gf32Tables.1 gf32Tables.2 rem i v exp log
    (∀ k, k < i + rem → res.1.getD k 0 = gf1024Pow k) ∧
    (∀ k, k < i + rem → res.2.getD (gf1024Pow k) (-1) = Int.ofNat k) ∧
    res.2.getD 0 0 = -1 := by
  induction rem generalizing i v exp log with
  | zero =>
    dsimp only [gf1024Loop]
    rw [Nat.add_zero]
    exact ⟨hexp, hlog, hlog0⟩
  | succ r ih =>
    unfold gf1024Loop
    dsimp only
    have hv_lt : v < 1024 := hv ▸ gf1024Pow_lt_1024 (i - 1)
    have hv1_lt : v >>> 5 < 32 := nat_shr5_lt v hv_lt
    have hm23 := gf32Tables_mul23 ⟨v >>> 5, hv1_lt⟩
    have hm9 := gf32Tables_mul9 ⟨v >>> 5, hv1_lt⟩
    dsimp only at hm23 hm9
    rw [hm23, hm9]
    have hvn : ((gf32Mul (v >>> 5) 9 ^^^ (v &&& 31)) <<< 5 ||| gf32Mul (v >>> 5) 23) = gf1024Pow i := by
      change gf1024MulGen v = gf1024Pow i
      rw [hv, show i = (i - 1) + 1 by omega]
      rfl
    rw [hvn]
    have hpow_pos := gf1024Pow_pos i
    have hexp' : ∀ k, k < i + 1 → (exp.setIfInBounds i (gf1024Pow i)).getD k 0 = gf1024Pow k := by
      intro k hk
      rw [array_getD_setIfInBounds exp i k (gf1024Pow i) 0 (by omega)]
      by_cases hki : k = i
      · subst hki; simp
      · simp [hki, hexp k (by omega)]
    have hlog' : ∀ k, k < i + 1 →
        (log.setIfInBounds (gf1024Pow i) (Int.ofNat i)).getD (gf1024Pow k) (-1) = Int.ofNat k := by
      intro k hk
      rw [array_getD_setIfInBounds log (gf1024Pow i) (gf1024Pow k) (Int.ofNat i) (-1) (by omega)]
      by_cases hki : k = i
      · subst hki; simp
      · have hne : gf1024Pow k ≠ gf1024Pow i := fun heq =>
          hki (gf1024Pow_inj k i (by omega) (by omega) heq)
        simp [hne, hlog k (by omega)]
    have hlog0' : (log.setIfInBounds (gf1024Pow i) (Int.ofNat i)).getD 0 0 = -1 := by
      rw [array_getD_setIfInBounds log (gf1024Pow i) 0 (Int.ofNat i) 0 (by omega)]
      have hne : (0 : Nat) ≠ gf1024Pow i := by omega
      simp [hne, hlog0]
    have hres := ih (i + 1) (gf1024Pow i) (exp.setIfInBounds i (gf1024Pow i))
      (log.setIfInBounds (gf1024Pow i) (Int.ofNat i)) (by omega) (by omega)
      (by simp only [Array.size_setIfInBounds, hexp_sz])
      (by simp only [Array.size_setIfInBounds, hlog_sz])
      (by simp) hexp' hlog' hlog0'
    rw [show i + 1 + r = i + (r + 1) by omega] at hres
    exact hres

private theorem generateGFTables_core :
    (∀ i, i < 1023 → generateGFTables.1.getD i 0 = gf1024Pow i) ∧
    (∀ i, i < 1023 → generateGFTables.2.getD (gf1024Pow i) (-1) = Int.ofNat i) ∧
    generateGFTables.2.getD 0 0 = -1 := by
  have hsze : ((Array.replicate 1023 0).setIfInBounds 0 1).size = 1023 := by
    simp only [Array.size_setIfInBounds, Array.size_replicate]
  have hszl0 : (Array.replicate 1024 (0 : Int)).size = 1024 := Array.size_replicate
  have hszl1 : ((Array.replicate 1024 (0 : Int)).setIfInBounds 0 (-1)).size = 1024 := by
    simp only [Array.size_setIfInBounds, Array.size_replicate]
  have hszl2 : (((Array.replicate 1024 (0 : Int)).setIfInBounds 0 (-1)).setIfInBounds 1 0).size = 1024 := by
    simp only [Array.size_setIfInBounds, Array.size_replicate]
  have hres := gf1024Loop_spec 1022 1 1
    ((Array.replicate 1023 0).setIfInBounds 0 1)
    (((Array.replicate 1024 0).setIfInBounds 0 (-1)).setIfInBounds 1 0)
    (by omega) (by omega) hsze hszl2 rfl
    (fun k hk => by
      have hk0 : k = 0 := by omega
      subst hk0
      rw [array_getD_setIfInBounds _ 0 0 1 0 (by rw [Array.size_replicate]; decide)]
      rfl)
    (fun k hk => by
      have hk0 : k = 0 := by omega
      subst hk0
      change (((Array.replicate 1024 0).setIfInBounds 0 (-1)).setIfInBounds 1 0).getD 1 (-1) = 0
      rw [array_getD_setIfInBounds _ 1 1 0 (-1) (by rw [hszl1]; decide)]
      rfl)
    (by
      rw [array_getD_setIfInBounds _ 1 0 0 0 (by rw [hszl1]; decide)]
      simp only [show (0 : Nat) ≠ 1 by decide, ↓reduceIte]
      rw [array_getD_setIfInBounds _ 0 0 (-1) 0 (by rw [hszl0]; decide)]
      rfl)
  unfold generateGFTables
  dsimp only
  exact hres

theorem generateGFTables_exp_eq_pow (i : Nat) (hi : i < 1023) :
    generateGFTables.1.getD i 0 = gf1024Pow i :=
  generateGFTables_core.1 i hi

theorem generateGFTables_exp_zero : generateGFTables.1.getD 0 0 = 1 :=
  generateGFTables_exp_eq_pow 0 (by decide)

theorem generateGFTables_log_zero : generateGFTables.2.getD 0 0 = -1 :=
  generateGFTables_core.2.2

theorem generateGFTables_log_one : generateGFTables.2.getD 1 (-1) = 0 :=
  generateGFTables_core.2.1 0 (by decide)

theorem generateGFTables_exp_props (i : Nat) (hi : i < 1023) :
    1 ≤ generateGFTables.1.getD i 0 ∧
    generateGFTables.1.getD i 0 < 1024 ∧
    generateGFTables.2.getD (generateGFTables.1.getD i 0) (-1) = Int.ofNat i ∧
    generateGFTables.1.getD ((i + 1) % 1023) 0 = gf1024MulGen (generateGFTables.1.getD i 0) := by
  rw [generateGFTables_exp_eq_pow i hi, generateGFTables_exp_eq_pow ((i + 1) % 1023) (Nat.mod_lt _ (by decide)),
      gf1024Pow_mod_1023]
  exact ⟨(gf1024Pow_pos i).1, (gf1024Pow_pos i).2, generateGFTables_core.2.1 i hi, rfl⟩

theorem generateGFTables_log_props (x : Nat) (hx1 : 1 ≤ x) (hx2 : x < 1024) :
    0 ≤ generateGFTables.2.getD x (-1) ∧
    generateGFTables.2.getD x (-1) < 1023 ∧
    generateGFTables.1.getD (generateGFTables.2.getD x (-1)).toNat 0 = x := by
  rcases gf1024Pow_surj x hx1 hx2 with ⟨i, hi, rfl⟩
  rw [generateGFTables_core.2.1 i hi]
  refine ⟨Int.natCast_nonneg i, Int.ofNat_lt.mpr hi, ?_⟩
  exact generateGFTables_exp_eq_pow i hi

theorem generateGFTables_exp_log_inv (x : Nat) (hx1 : 1 ≤ x) (hx2 : x < 1024) :
    generateGFTables.1.getD (generateGFTables.2.getD x (-1)).toNat 0 = x :=
  (generateGFTables_log_props x hx1 hx2).2.2

theorem generateGFTables_log_exp_inv (i : Nat) (hi : i < 1023) :
    generateGFTables.2.getD (generateGFTables.1.getD i 0) (-1) = Int.ofNat i :=
  (generateGFTables_exp_props i hi).2.2.1

theorem generateGFTables_exp_step (i : Nat) (hi : i < 1023) :
    generateGFTables.1.getD ((i + 1) % 1023) 0 = gf1024MulGen (generateGFTables.1.getD i 0) :=
  (generateGFTables_exp_props i hi).2.2.2

theorem generateGFTables_exp_injective (i j : Nat) (hi : i < 1023) (hj : j < 1023)
    (heq : generateGFTables.1.getD i 0 = generateGFTables.1.getD j 0) : i = j := by
  rw [generateGFTables_exp_eq_pow i hi, generateGFTables_exp_eq_pow j hj] at heq
  exact gf1024Pow_inj i j hi hj heq

theorem generateGFTables_log_injective (x y : Nat) (hx1 : 1 ≤ x) (hx2 : x < 1024)
    (hy1 : 1 ≤ y) (hy2 : y < 1024)
    (heq : generateGFTables.2.getD x (-1) = generateGFTables.2.getD y (-1)) : x = y := by
  have h1 := generateGFTables_exp_log_inv x hx1 hx2
  have h2 := generateGFTables_exp_log_inv y hy1 hy2
  rw [heq] at h1
  exact h1.symm.trans h2

theorem generateGFTables_exp_mul (i j : Nat) (hi : i < 1023) (hj : j < 1023) :
    gf1024Mul (generateGFTables.1.getD i 0) (generateGFTables.1.getD j 0) =
    generateGFTables.1.getD ((i + j) % 1023) 0 := by
  rw [generateGFTables_exp_eq_pow i hi, generateGFTables_exp_eq_pow j hj,
      generateGFTables_exp_eq_pow ((i + j) % 1023) (Nat.mod_lt _ (by decide)),
      gf1024Pow_mod_1023, gf1024Pow_add]

theorem generateSyndromeConstants_getD (idx : Nat) (h : idx < 25) :
    generateSyndromeConstants.getD idx 0 = syndromeConstAt idx := by
  unfold generateSyndromeConstants Array.getD
  simp [h]

private theorem gf1024Pow_pow2_shift : ∀ s : Fin 5,
    gf1024PowFast (99 * s.val) = 1 <<< s.val := by
  decide +kernel

private theorem generateGFTables_log_pow2 (s : Nat) (hs : s < 5) :
    generateGFTables.2.getD (1 <<< s) 0 = Int.ofNat (99 * s) := by
  have hpow : gf1024Pow (99 * s) = 1 <<< s := by
    rw [← gf1024PowFast_eq (99 * s) (by omega)]
    exact gf1024Pow_pow2_shift ⟨s, hs⟩
  have hlt : 1 <<< s < 1024 := by
    rw [← hpow]; exact gf1024Pow_lt_1024 _
  have hsz : generateGFTables.2.size = 1024 := generateGFTables_sizes.2
  have hget : generateGFTables.2.getD (1 <<< s) 0 = generateGFTables.2.getD (1 <<< s) (-1) := by
    simp [Array.getD, hsz, hlt]
  rw [hget, ← hpow]
  exact generateGFTables_core.2.1 (99 * s) (by omega)

private def syndromeConstFast (idx : Nat) : UInt32 :=
  let k := idx / 5 + 1
  let b := 99 * (idx % 5)
  packSyndrome
    (gf1024PowFast ((997 * k + b) % 1023))
    (gf1024PowFast ((998 * k + b) % 1023))
    (gf1024PowFast ((999 * k + b) % 1023))

private theorem syndromeConstAt_eq_fast (idx : Nat) :
    syndromeConstAt idx = syndromeConstFast idx := by
  unfold syndromeConstAt syndromeConstFast packSyndrome
  dsimp only
  have hlog : gf1024Log.getD (1 <<< (idx % 5)) 0 = Int.ofNat (99 * (idx % 5)) :=
    generateGFTables_log_pow2 (idx % 5) (Nat.mod_lt idx (by decide))
  rw [hlog]
  have htonat : (Int.ofNat (99 * (idx % 5))).toNat = 99 * (idx % 5) := rfl
  rw [htonat]
  change (((generateGFTables.1.getD _ 0 <<< 20) ||| (generateGFTables.1.getD _ 0 <<< 10) |||
    generateGFTables.1.getD _ 0)).toUInt32 = _
  rw [generateGFTables_exp_eq_pow _ (Nat.mod_lt _ (by decide)),
      generateGFTables_exp_eq_pow _ (Nat.mod_lt _ (by decide)),
      generateGFTables_exp_eq_pow _ (Nat.mod_lt _ (by decide)),
      ← gf1024PowFast_eq _ (Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide)),
      ← gf1024PowFast_eq _ (Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide)),
      ← gf1024PowFast_eq _ (Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide))]

private def syndromeAuxFast (residue : UInt32) : Nat → UInt32 → UInt32
  | 0, acc => acc
  | n + 1, acc =>
    let acc' := syndromeAuxFast residue n acc
    if ((residue >>> (5 + n).toUInt32) &&& 1) != 0 then
      acc' ^^^ syndromeConstFast n
    else acc'

private def syndromeFast (residue : UInt32) : UInt32 :=
  let low := residue &&& 0x1f
  let init := low ^^^ (low <<< 10) ^^^ (low <<< 20)
  syndromeAuxFast residue 25 init

private def syndromeMulRootFast (syn : UInt32) : UInt32 :=
  let s0 := (syn &&& 0x3FF).toNat
  let s1 := ((syn >>> 10) &&& 0x3FF).toNat
  let s2 := (syn >>> 20).toNat
  packSyndrome
    (gf1024Mul s0 (gf1024PowFast 997))
    (gf1024Mul s1 (gf1024PowFast 998))
    (gf1024Mul s2 (gf1024PowFast 999))

private theorem syndromeAuxFast_eq (r : UInt32) (n : Nat) (hn : n ≤ 25) (acc : UInt32) :
    syndromeAuxFast r n acc = syndromeAux r n acc := by
  induction n with
  | zero => rfl
  | succ k ih =>
    unfold syndromeAuxFast syndromeAux
    rw [ih (by omega)]
    have hsc : syndromeConsts.getD k 0 = generateSyndromeConstants.getD k 0 := rfl
    rw [hsc, generateSyndromeConstants_getD k (by omega), syndromeConstAt_eq_fast k]

private theorem syndromeFast_eq (r : UInt32) : syndromeFast r = syndrome r :=
  syndromeAuxFast_eq r 25 (by omega) _

private theorem syndromeMulRootFast_eq (syn : UInt32) :
    syndromeMulRootFast syn = syndromeMulRoot syn := by
  unfold syndromeMulRootFast syndromeMulRoot
  dsimp only
  have hexp : gf1024Exp = generateGFTables.1 := rfl
  rw [hexp,
      generateGFTables_exp_eq_pow 997 (by decide),
      generateGFTables_exp_eq_pow 998 (by decide),
      generateGFTables_exp_eq_pow 999 (by decide),
      ← gf1024PowFast_eq 997 (by decide),
      ← gf1024PowFast_eq 998 (by decide),
      ← gf1024PowFast_eq 999 (by decide)]

private theorem gf1024Mul_xor_left (a b c : Nat) (ha : a < 1024) (hb : b < 1024) (hc : c < 1024) :
    gf1024Mul (a ^^^ b) c = gf1024Mul a c ^^^ gf1024Mul b c := by
  unfold gf1024Mul
  dsimp only
  have ha0 : a &&& 31 < 32 := nat_and_31_lt a
  have hb0 : b &&& 31 < 32 := nat_and_31_lt b
  have hc0 : c &&& 31 < 32 := nat_and_31_lt c
  have ha1 : a >>> 5 < 32 := nat_shr5_lt a ha
  have hb1 : b >>> 5 < 32 := nat_shr5_lt b hb
  have hc1 : c >>> 5 < 32 := nat_shr5_lt c hc
  have hand : (a ^^^ b) &&& 31 = (a &&& 31) ^^^ (b &&& 31) := by
    apply Nat.eq_of_testBit_eq; intro k
    simp only [Nat.testBit_and, Nat.testBit_xor]
    cases Nat.testBit a k <;> cases Nat.testBit b k <;> cases Nat.testBit 31 k <;> rfl
  have hshr : (a ^^^ b) >>> 5 = (a >>> 5) ^^^ (b >>> 5) := by
    apply Nat.eq_of_testBit_eq; intro k
    simp only [Nat.testBit_shiftRight, Nat.testBit_xor]
  rw [hand, hshr,
      gf32Mul_xor_left _ _ _ ha1 hb1 hc1,
      gf32Mul_xor_left _ _ _ ha0 hb0 hc0,
      gf32Mul_xor_left _ _ _ (gf32Mul_lt_32 _ _) (gf32Mul_lt_32 _ _) (by decide),
      gf32Mul_xor_left _ _ _ ha1 hb1 hc0,
      gf32Mul_xor_left _ _ _ ha0 hb0 hc1,
      gf32Mul_xor_left _ _ _ (gf32Mul_lt_32 _ _) (gf32Mul_lt_32 _ _) (by decide)]
  apply Nat.eq_of_testBit_eq; intro k
  simp only [Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_xor]
  by_cases hk : k < 5
  · have hge : ¬(5 ≤ k) := by omega
    simp only [hge, decide_false, Bool.false_and, Bool.false_or]
    cases Nat.testBit (gf32Mul (a &&& 31) (c &&& 31)) k <;>
      cases Nat.testBit (gf32Mul (b &&& 31) (c &&& 31)) k <;>
      cases Nat.testBit (gf32Mul (gf32Mul (a >>> 5) (c >>> 5)) 23) k <;>
      cases Nat.testBit (gf32Mul (gf32Mul (b >>> 5) (c >>> 5)) 23) k <;> rfl
  · have hge : 5 ≤ k := by omega
    have hlt5 : ∀ x, x < 32 → Nat.testBit x k = false := fun x hx =>
      nat_testBit_false_of_lt x k (by have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) hge; omega)
    simp only [hge, decide_true, Bool.true_and,
      hlt5 _ (gf32Mul_lt_32 _ _), Bool.xor_false, Bool.or_false]
    cases Nat.testBit (gf32Mul (a >>> 5) (c &&& 31)) (k - 5) <;>
      cases Nat.testBit (gf32Mul (b >>> 5) (c &&& 31)) (k - 5) <;>
      cases Nat.testBit (gf32Mul (a &&& 31) (c >>> 5)) (k - 5) <;>
      cases Nat.testBit (gf32Mul (b &&& 31) (c >>> 5)) (k - 5) <;>
      cases Nat.testBit (gf32Mul (gf32Mul (a >>> 5) (c >>> 5)) 9) (k - 5) <;>
      cases Nat.testBit (gf32Mul (gf32Mul (b >>> 5) (c >>> 5)) 9) (k - 5) <;> rfl

private theorem gf1024Mul_lt_1024 (a b : Nat) : gf1024Mul a b < 1024 := by
  unfold gf1024Mul
  dsimp only
  have h0 : gf32Mul (a &&& 31) (b &&& 31) ^^^ gf32Mul (gf32Mul (a >>> 5) (b >>> 5)) 23 < 32 :=
    nat_xor_lt_32 _ _ (gf32Mul_lt_32 _ _) (gf32Mul_lt_32 _ _)
  have h1 : gf32Mul (a >>> 5) (b &&& 31) ^^^ gf32Mul (a &&& 31) (b >>> 5) ^^^
      gf32Mul (gf32Mul (a >>> 5) (b >>> 5)) 9 < 32 :=
    nat_xor_lt_32 _ _ (nat_xor_lt_32 _ _ (gf32Mul_lt_32 _ _) (gf32Mul_lt_32 _ _)) (gf32Mul_lt_32 _ _)
  have hsh : ((gf32Mul (a >>> 5) (b &&& 31) ^^^ gf32Mul (a &&& 31) (b >>> 5) ^^^
      gf32Mul (gf32Mul (a >>> 5) (b >>> 5)) 9) <<< 5) < 2 ^ 10 := by
    rw [Nat.shiftLeft_eq]; omega
  exact Nat.or_lt_two_pow hsh (by omega)

private theorem nat_toUInt32_getLsbD (n i : Nat) (hi : i < 32) :
    n.toUInt32.toBitVec.getLsbD i = Nat.testBit n i := by
  change (BitVec.ofNat 32 n).getLsbD i = Nat.testBit n i
  rw [BitVec.getLsbD_ofNat]
  simp [hi]

private theorem packSyndrome_getLsbD (s0 s1 s2 i : Nat) (hi : i < 32)
    (h0 : s0 < 1024) (h1 : s1 < 1024) :
    (packSyndrome s0 s1 s2).toBitVec.getLsbD i =
      if i < 10 then Nat.testBit s0 i
      else if i < 20 then Nat.testBit s1 (i - 10)
      else Nat.testBit s2 (i - 20) := by
  unfold packSyndrome
  rw [nat_toUInt32_getLsbD _ i hi]
  simp only [Nat.testBit_or, Nat.testBit_shiftLeft]
  have hlt10 : ∀ x, x < 1024 → ∀ k, 10 ≤ k → Nat.testBit x k = false := fun x hx k hk =>
    nat_testBit_false_of_lt x k (by have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) hk; omega)
  by_cases hi10 : i < 10
  · simp [hi10, show ¬(10 ≤ i) by omega, show ¬(20 ≤ i) by omega]
  · by_cases hi20 : i < 20
    · simp [hi10, hi20, show 10 ≤ i by omega, show ¬(20 ≤ i) by omega, hlt10 s0 h0 i (by omega)]
    · simp [hi10, hi20, show 10 ≤ i by omega, show 20 ≤ i by omega,
        hlt10 s0 h0 i (by omega), hlt10 s1 h1 (i - 10) (by omega)]

private theorem packSyndrome_lanes (s0 s1 s2 : Nat)
    (h0 : s0 < 1024) (h1 : s1 < 1024) (h2 : s2 < 1024) :
    (packSyndrome s0 s1 s2 &&& 0x3FF).toNat = s0 ∧
    ((packSyndrome s0 s1 s2 >>> 10) &&& 0x3FF).toNat = s1 ∧
    (packSyndrome s0 s1 s2 >>> 20).toNat = s2 := by
  have hlt10 : ∀ x, x < 1024 → ∀ k, 10 ≤ k → Nat.testBit x k = false := fun x hx k hk =>
    nat_testBit_false_of_lt x k (by have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) hk; omega)
  have hm10 : ∀ k, k < 10 → (0x3FF : UInt32).toBitVec.getLsbD k = true := fun k hk => by
    change Nat.testBit (2 ^ 10 - 1) k = true
    rw [Nat.testBit_two_pow_sub_one]; exact decide_eq_true hk
  have hm10ge : ∀ k, 10 ≤ k → (0x3FF : UInt32).toBitVec.getLsbD k = false := fun k hk => by
    change Nat.testBit 1023 k = false
    exact hlt10 1023 (by decide) k hk
  refine ⟨?_, ?_, ?_⟩
  · apply Nat.eq_of_testBit_eq; intro k
    have : Nat.testBit (packSyndrome s0 s1 s2 &&& 0x3FF).toNat k =
        (packSyndrome s0 s1 s2 &&& 0x3FF).toBitVec.getLsbD k := rfl
    rw [this, UInt32.toBitVec_and, BitVec.getLsbD_and]
    by_cases hk : k < 10
    · rw [hm10 k hk, Bool.and_true, packSyndrome_getLsbD s0 s1 s2 k (by omega) h0 h1]
      simp [hk]
    · rw [hm10ge k (by omega), Bool.and_false, hlt10 s0 h0 k (by omega)]
  · apply Nat.eq_of_testBit_eq; intro k
    have : Nat.testBit ((packSyndrome s0 s1 s2 >>> 10) &&& 0x3FF).toNat k =
        ((packSyndrome s0 s1 s2 >>> 10) &&& 0x3FF).toBitVec.getLsbD k := rfl
    rw [this, UInt32.toBitVec_and, BitVec.getLsbD_and, ui32_shr_bits]
    have h10n : (10 : UInt32).toNat % 32 = 10 := rfl
    rw [h10n]
    by_cases hk : k < 10
    · rw [hm10 k hk, Bool.and_true, packSyndrome_getLsbD s0 s1 s2 (10 + k) (by omega) h0 h1]
      simp [show ¬(10 + k < 10) by omega, show 10 + k < 20 by omega]
    · rw [hm10ge k (by omega), Bool.and_false, hlt10 s1 h1 k (by omega)]
  · apply Nat.eq_of_testBit_eq; intro k
    have : Nat.testBit (packSyndrome s0 s1 s2 >>> 20).toNat k =
        (packSyndrome s0 s1 s2 >>> 20).toBitVec.getLsbD k := rfl
    rw [this, ui32_shr_bits]
    have h20n : (20 : UInt32).toNat % 32 = 20 := rfl
    rw [h20n]
    by_cases hk : k < 10
    · rw [packSyndrome_getLsbD s0 s1 s2 (20 + k) (by omega) h0 h1]
      simp [show ¬(20 + k < 10) by omega, show ¬(20 + k < 20) by omega]
    · by_cases hk12 : 20 + k < 32
      · rw [packSyndrome_getLsbD s0 s1 s2 (20 + k) hk12 h0 h1]
        simp only [show ¬(20 + k < 10) by omega, show ¬(20 + k < 20) by omega, ↓reduceIte,
          show 20 + k - 20 = k by omega]
      · rw [BitVec.getLsbD_of_ge _ _ (by omega), hlt10 s2 h2 k (by omega)]

theorem generateSyndromeConstants_lanes (idx : Nat) (h : idx < 25) :
    let k := idx / 5 + 1
    let shift := idx % 5
    let b := (generateGFTables.2.getD (1 <<< shift) 0).toNat
    let entry := generateSyndromeConstants.getD idx 0
    (entry &&& 0x3FF).toNat = generateGFTables.1.getD ((997 * k + b) % 1023) 0 ∧
    ((entry >>> 10) &&& 0x3FF).toNat = generateGFTables.1.getD ((998 * k + b) % 1023) 0 ∧
    (entry >>> 20).toNat = generateGFTables.1.getD ((999 * k + b) % 1023) 0 ∧
    ((entry >>> 10) &&& 0x3FF).toNat =
      gf1024Mul (entry &&& 0x3FF).toNat (generateGFTables.1.getD k 0) ∧
    (entry >>> 20).toNat =
      gf1024Mul ((entry >>> 10) &&& 0x3FF).toNat (generateGFTables.1.getD k 0) := by
  dsimp only
  have hentry : generateSyndromeConstants.getD idx 0 =
      packSyndrome
        (generateGFTables.1.getD ((997 * (idx / 5 + 1) + (generateGFTables.2.getD (1 <<< (idx % 5)) 0).toNat) % 1023) 0)
        (generateGFTables.1.getD ((998 * (idx / 5 + 1) + (generateGFTables.2.getD (1 <<< (idx % 5)) 0).toNat) % 1023) 0)
        (generateGFTables.1.getD ((999 * (idx / 5 + 1) + (generateGFTables.2.getD (1 <<< (idx % 5)) 0).toNat) % 1023) 0) := by
    rw [generateSyndromeConstants_getD idx h]
    rfl
  let k := idx / 5 + 1
  let b := (generateGFTables.2.getD (1 <<< (idx % 5)) 0).toNat
  have hlanes := packSyndrome_lanes
    (generateGFTables.1.getD ((997 * k + b) % 1023) 0)
    (generateGFTables.1.getD ((998 * k + b) % 1023) 0)
    (generateGFTables.1.getD ((999 * k + b) % 1023) 0)
    (generateGFTables_exp_props ((997 * k + b) % 1023) (Nat.mod_lt _ (by decide))).2.1
    (generateGFTables_exp_props ((998 * k + b) % 1023) (Nat.mod_lt _ (by decide))).2.1
    (generateGFTables_exp_props ((999 * k + b) % 1023) (Nat.mod_lt _ (by decide))).2.1
  rw [hentry, hlanes.1, hlanes.2.1, hlanes.2.2]
  refine ⟨rfl, rfl, rfl, ?_, ?_⟩
  · rw [generateGFTables_exp_mul ((997 * k + b) % 1023) k (Nat.mod_lt _ (by decide)) (by omega)]
    have hidx : ((997 * k + b) % 1023 + k) % 1023 = (998 * k + b) % 1023 := by
      rw [Nat.mod_add_mod]
      have : 997 * k + b + k = 998 * k + b := by omega
      rw [this]
    rw [hidx]
  · rw [generateGFTables_exp_mul ((998 * k + b) % 1023) k (Nat.mod_lt _ (by decide)) (by omega)]
    have hidx : ((998 * k + b) % 1023 + k) % 1023 = (999 * k + b) % 1023 := by
      rw [Nat.mod_add_mod]
      have : 998 * k + b + k = 999 * k + b := by omega
      rw [this]
    rw [hidx]

private theorem ui32_unit_bit_test (m n : Nat) (hm : m < 32) (hn : n < 32) :
    ((((1 : UInt32) <<< m.toUInt32) >>> n.toUInt32) &&& 1 != 0) = decide (m = n) := by
  have hmn : m.toUInt32.toNat % 32 = m := by
    simp [Nat.mod_eq_of_lt (by omega : m < 2 ^ 32), Nat.mod_eq_of_lt hm]
  have hnn : n.toUInt32.toNat % 32 = n := by
    simp [Nat.mod_eq_of_lt (by omega : n < 2 ^ 32), Nat.mod_eq_of_lt hn]
  have hbit0 : ((((1 : UInt32) <<< m.toUInt32) >>> n.toUInt32) &&& 1).toBitVec.getLsbD 0 = decide (m = n) := by
    rw [UInt32.toBitVec_and, BitVec.getLsbD_and, ui32_shr_bits, hnn, Nat.add_zero, ui32_shl_bits, hmn]
    have h10 : (1 : UInt32).toBitVec.getLsbD 0 = true := rfl
    rw [h10, Bool.and_true]
    by_cases hmeq : m = n
    · subst hmeq
      simp [hn, Nat.sub_self]
    · by_cases hlt : n < m
      · simp [hn, hlt, hmeq]
      · have hne : n - m ≠ 0 := by omega
        have h1f : (1 : UInt32).toBitVec.getLsbD (n - m) = false := by
          change (1#32).getLsbD (n - m) = false
          simp [BitVec.getLsbD_one, hne]
        rw [h1f]
        simp [hn, hlt, hmeq]
  have hgt0 : ∀ i, 0 < i → i < 32 →
      ((((1 : UInt32) <<< m.toUInt32) >>> n.toUInt32) &&& 1).toBitVec.getLsbD i = false := by
    intro i hi0 hi32
    rw [UInt32.toBitVec_and, BitVec.getLsbD_and]
    have h1f : (1 : UInt32).toBitVec.getLsbD i = false := by
      change (1#32).getLsbD i = false
      simp [BitVec.getLsbD_one, show i ≠ 0 by omega]
    rw [h1f, Bool.and_false]
  by_cases hmeq : m = n
  · simp only [hmeq, decide_true] at hbit0 ⊢
    have hne : ((((1 : UInt32) <<< n.toUInt32) >>> n.toUInt32) &&& 1) ≠ 0 := by
      intro hz
      have := congrArg (fun u : UInt32 => u.toBitVec.getLsbD 0) hz
      rw [hbit0, ui32_zero_bits] at this
      exact Bool.noConfusion this
    exact bne_iff_ne.mpr hne
  · simp only [hmeq, decide_false] at hbit0 ⊢
    have hz : ((((1 : UInt32) <<< m.toUInt32) >>> n.toUInt32) &&& 1) = 0 := by
      apply ui32_ext_bits; intro i hi
      rw [ui32_zero_bits]
      by_cases hi0 : i = 0
      · subst hi0; exact hbit0
      · exact hgt0 i (by omega) hi
    simp [hz]

private theorem syndromeAux_unit_bit (idx n : Nat) (hidx : idx < 25) (hn : n ≤ 25) :
    syndromeAux ((1 : UInt32) <<< (5 + idx).toUInt32) n 0 =
      if idx < n then generateSyndromeConstants.getD idx 0 else 0 := by
  induction n with
  | zero => simp [syndromeAux]
  | succ k ih =>
    unfold syndromeAux
    rw [ih (by omega), ui32_unit_bit_test (5 + idx) (5 + k) (by omega) (by omega)]
    by_cases heq : idx = k
    · subst heq
      simp only [decide_true, ↓reduceIte,
        Nat.lt_irrefl, show idx < idx + 1 by omega, UInt32.zero_xor]
      rfl
    · have hne : ¬(5 + idx = 5 + k) := by omega
      simp only [hne, decide_false, Bool.false_eq_true, ↓reduceIte]
      have hiff : (idx < k) ↔ (idx < k + 1) := by omega
      by_cases hlt : idx < k
      · simp [hlt, hiff.mp hlt]
      · simp [hlt, show ¬(idx < k + 1) by omega]

theorem syndrome_unit_bit (idx : Nat) (h : idx < 25) :
    syndrome ((1 : UInt32) <<< (5 + idx).toUInt32) = generateSyndromeConstants.getD idx 0 := by
  unfold syndrome
  have hlow : ((1 : UInt32) <<< (5 + idx).toUInt32) &&& 0x1f = 0 := by
    apply ui32_ext_bits; intro i hi
    rw [UInt32.toBitVec_and, BitVec.getLsbD_and, ui32_shl_bits, ui32_zero_bits]
    have hsn : (5 + idx).toUInt32.toNat % 32 = 5 + idx := by
      simp [Nat.mod_eq_of_lt (by omega : 5 + idx < 2 ^ 32), Nat.mod_eq_of_lt (by omega : 5 + idx < 32)]
    rw [hsn]
    by_cases hi5 : i < 5
    · simp [show i < 5 + idx by omega]
    · rw [ui32_getLsbD_mask31_ge5 i (by omega), Bool.and_false]
  dsimp only
  rw [hlow]
  have hz : ((0 : UInt32) ^^^ ((0 : UInt32) <<< 10) ^^^ ((0 : UInt32) <<< 20)) = 0 := by decide
  rw [hz, syndromeAux_unit_bit idx 25 h (by omega)]
  simp [h]

private theorem packSyndrome_xor (a0 a1 a2 b0 b1 b2 : Nat)
    (ha0 : a0 < 1024) (ha1 : a1 < 1024)
    (hb0 : b0 < 1024) (hb1 : b1 < 1024) :
    packSyndrome (a0 ^^^ b0) (a1 ^^^ b1) (a2 ^^^ b2) =
    packSyndrome a0 a1 a2 ^^^ packSyndrome b0 b1 b2 := by
  apply ui32_ext_bits; intro i hi
  have hx0 : a0 ^^^ b0 < 1024 := Nat.xor_lt_two_pow (n := 10) ha0 hb0
  have hx1 : a1 ^^^ b1 < 1024 := Nat.xor_lt_two_pow (n := 10) ha1 hb1
  rw [UInt32.toBitVec_xor, BitVec.getLsbD_xor,
      packSyndrome_getLsbD _ _ _ i hi hx0 hx1,
      packSyndrome_getLsbD _ _ _ i hi ha0 ha1,
      packSyndrome_getLsbD _ _ _ i hi hb0 hb1]
  by_cases hi10 : i < 10
  · simp [hi10, Nat.testBit_xor]
  · by_cases hi20 : i < 20
    · simp [hi10, hi20, Nat.testBit_xor]
    · simp [hi10, hi20, Nat.testBit_xor]

private theorem ui32_shr20_lt_1024 (x : UInt32) (hx : x >>> 30 = 0) : (x >>> 20).toNat < 1024 := by
  have hdiv : (x >>> 20).toNat / 1024 = 0 := by
    have h10 : (x >>> 20) >>> 10 = 0 := by
      apply ui32_ext_bits; intro i hi
      rw [ui32_shr_bits, ui32_shr_bits, ui32_zero_bits]
      have h10n : (10 : UInt32).toNat % 32 = 10 := rfl
      have h20n : (20 : UInt32).toNat % 32 = 20 := rfl
      have h30n : (30 : UInt32).toNat % 32 = 30 := rfl
      rw [h10n, h20n]
      have := congrArg (fun u : UInt32 => u.toBitVec.getLsbD i) hx
      rw [ui32_shr_bits, h30n, ui32_zero_bits] at this
      rwa [show 20 + (10 + i) = 30 + i by omega]
    have := congrArg UInt32.toNat h10
    rw [UInt32.toNat_shiftRight] at this
    have h10n : (10 : UInt32).toNat % 32 = 10 := rfl
    rw [h10n, Nat.shiftRight_eq_div_pow] at this
    exact this
  omega

private theorem syndromeAux_shr30 (r : UInt32) (n : Nat) (init : UInt32)
    (hinit : init >>> 30 = 0) (hn : n ≤ 25) :
    syndromeAux r n init >>> 30 = 0 := by
  induction n with
  | zero => exact hinit
  | succ k ih =>
    unfold syndromeAux
    split
    · apply ui32_shr30_xor _ _ (ih (by omega))
      have hlt : k < 25 := by omega
      have hsc : syndromeConsts.getD k 0 = generateSyndromeConstants.getD k 0 := rfl
      rw [hsc, generateSyndromeConstants_getD k hlt]
      let kk := k / 5 + 1
      let bb := (generateGFTables.2.getD (1 <<< (k % 5)) 0).toNat
      have hsc_eq : syndromeConstAt k = packSyndrome
          (generateGFTables.1.getD ((997 * kk + bb) % 1023) 0)
          (generateGFTables.1.getD ((998 * kk + bb) % 1023) 0)
          (generateGFTables.1.getD ((999 * kk + bb) % 1023) 0) := rfl
      rw [hsc_eq]
      apply ui32_ext_bits; intro i hi
      rw [ui32_shr_bits, ui32_zero_bits]
      have h30n : (30 : UInt32).toNat % 32 = 30 := rfl
      rw [h30n]
      by_cases hlt32 : 30 + i < 32
      · have h0 := (generateGFTables_exp_props ((997 * kk + bb) % 1023) (Nat.mod_lt _ (by decide))).2.1
        have h1 := (generateGFTables_exp_props ((998 * kk + bb) % 1023) (Nat.mod_lt _ (by decide))).2.1
        have h2 := (generateGFTables_exp_props ((999 * kk + bb) % 1023) (Nat.mod_lt _ (by decide))).2.1
        rw [packSyndrome_getLsbD _ _ _ (30 + i) hlt32 h0 h1]
        simp only [show ¬(30 + i < 10) by omega, show ¬(30 + i < 20) by omega, ↓reduceIte]
        exact nat_testBit_false_of_lt _ (30 + i - 20)
          (by have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : 10 ≤ 30 + i - 20); omega)
      · exact BitVec.getLsbD_of_ge _ _ (by omega)
    · exact ih (by omega)

theorem syndrome_shr30 (r : UInt32) : syndrome r >>> 30 = 0 := by
  unfold syndrome
  apply syndromeAux_shr30 r 25 _ _ (by omega)
  apply ui32_ext_bits; intro i hi
  rw [ui32_shr_bits, ui32_zero_bits]
  have h30n : (30 : UInt32).toNat % 32 = 30 := rfl
  rw [h30n]
  by_cases hlt32 : 30 + i < 32
  · simp only [UInt32.toBitVec_xor, BitVec.getLsbD_xor, ui32_shl_bits, UInt32.toBitVec_and,
      BitVec.getLsbD_and]
    have h10n : (10 : UInt32).toNat % 32 = 10 := rfl
    have h20n : (20 : UInt32).toNat % 32 = 20 := rfl
    rw [h10n, h20n]
    have h31 : ∀ k, 5 ≤ k → (0x1f : UInt32).toBitVec.getLsbD k = false := ui32_getLsbD_mask31_ge5
    rw [h31 (30 + i) (by omega), h31 (30 + i - 10) (by omega), h31 (30 + i - 20) (by omega)]
    simp
  · exact BitVec.getLsbD_of_ge _ _ (by omega)

private theorem syndromeMulRoot_xor (a b : UInt32) (ha : a >>> 30 = 0) (hb : b >>> 30 = 0) :
    syndromeMulRoot (a ^^^ b) = syndromeMulRoot a ^^^ syndromeMulRoot b := by
  unfold syndromeMulRoot
  dsimp only
  have h1 : ((a ^^^ b) &&& 0x3FF).toNat = (a &&& 0x3FF).toNat ^^^ (b &&& 0x3FF).toNat := by
    rw [ui32_and_xor_right, UInt32.toNat_xor]
  have h2 : (((a ^^^ b) >>> 10) &&& 0x3FF).toNat = ((a >>> 10) &&& 0x3FF).toNat ^^^ ((b >>> 10) &&& 0x3FF).toNat := by
    rw [ui32_shr_xor, ui32_and_xor_right, UInt32.toNat_xor]
  have h3 : ((a ^^^ b) >>> 20).toNat = (a >>> 20).toNat ^^^ (b >>> 20).toNat := by
    rw [ui32_shr_xor, UInt32.toNat_xor]
  rw [h1, h2, h3]
  have hm0 : ∀ x : UInt32, (x &&& 0x3FF).toNat < 1024 := fun x => by
    have : (x &&& 0x3FF).toNat ≤ (0x3FF : UInt32).toNat := UInt32.and_le_right
    have : (0x3FF : UInt32).toNat = 1023 := rfl
    omega
  have he997 : gf1024Exp.getD 997 0 < 1024 := (generateGFTables_exp_props 997 (by decide)).2.1
  have he998 : gf1024Exp.getD 998 0 < 1024 := (generateGFTables_exp_props 998 (by decide)).2.1
  have he999 : gf1024Exp.getD 999 0 < 1024 := (generateGFTables_exp_props 999 (by decide)).2.1
  rw [gf1024Mul_xor_left _ _ _ (hm0 a) (hm0 b) he997,
      gf1024Mul_xor_left _ _ _ (hm0 _) (hm0 _) he998,
      gf1024Mul_xor_left _ _ _ (ui32_shr20_lt_1024 a ha) (ui32_shr20_lt_1024 b hb) he999]
  exact packSyndrome_xor _ _ _ _ _ _
    (gf1024Mul_lt_1024 _ _) (gf1024Mul_lt_1024 _ _)
    (gf1024Mul_lt_1024 _ _) (gf1024Mul_lt_1024 _ _)

private theorem syndromeMulRoot_zero : syndromeMulRoot 0 = 0 := by
  unfold syndromeMulRoot
  dsimp only
  have h0 : ((0 : UInt32) &&& 0x3FF).toNat = 0 := rfl
  have h1 : (((0 : UInt32) >>> 10) &&& 0x3FF).toNat = 0 := rfl
  have h2 : ((0 : UInt32) >>> 20).toNat = 0 := rfl
  rw [h0, h1, h2, gf1024Mul_zero_left, gf1024Mul_zero_left, gf1024Mul_zero_left]
  rfl

private theorem bchBasisFast_ok : ∀ b : Fin 30,
    syndromeFast (polyModStep ((1 : UInt32) <<< b.val.toUInt32) 0) =
    syndromeMulRootFast (syndromeFast ((1 : UInt32) <<< b.val.toUInt32)) := by
  decide +kernel

private theorem bchBasis_ok (b : Nat) (hb : b < 30) :
    syndrome (polyModStep ((1 : UInt32) <<< b.toUInt32) 0) =
    syndromeMulRoot (syndrome ((1 : UInt32) <<< b.toUInt32)) := by
  rw [← syndromeFast_eq, ← syndromeFast_eq, ← syndromeMulRootFast_eq]
  exact bchBasisFast_ok ⟨b, hb⟩

private def bitPrefix (c : UInt32) : Nat → UInt32
  | 0 => 0
  | n + 1 =>
    bitPrefix c n ^^^ (if c.toBitVec.getLsbD n then ((1 : UInt32) <<< n.toUInt32) else 0)

private theorem bitPrefix_bits (c : UInt32) (n : Nat) (hn : n ≤ 32) (i : Nat) (hi : i < 32) :
    (bitPrefix c n).toBitVec.getLsbD i = if i < n then c.toBitVec.getLsbD i else false := by
  induction n with
  | zero => simp [bitPrefix]
  | succ k ih =>
    unfold bitPrefix
    rw [UInt32.toBitVec_xor, BitVec.getLsbD_xor, ih (by omega)]
    have hkn : k.toUInt32.toNat % 32 = k := by
      simp [Nat.mod_eq_of_lt (by omega : k < 2 ^ 32), Nat.mod_eq_of_lt (by omega : k < 32)]
    by_cases hik : i = k
    · subst hik
      have hlt : ¬(i < i) := Nat.lt_irrefl i
      have hlt' : i < i + 1 := by omega
      simp only [hlt, ↓reduceIte, hlt', Bool.false_xor]
      cases hbit : c.toBitVec.getLsbD i
      · simp
      · simp only [↓reduceIte, ui32_shl_bits, hkn, hi, decide_true, hlt, decide_false, Bool.not_false,
          Bool.and_true, Nat.sub_self]
        rfl
    · have hunit0 : ((1 : UInt32) <<< k.toUInt32).toBitVec.getLsbD i = false := by
        rw [ui32_shl_bits, hkn]
        by_cases hlt : i < k
        · simp [hlt]
        · have hne : i - k ≠ 0 := by omega
          have h1b : (1 : UInt32).toBitVec.getLsbD (i - k) = false := by
            change (1#32).getLsbD (i - k) = false
            simp [BitVec.getLsbD_one, hne]
          rw [h1b]; simp
      have hterm0 : (if c.toBitVec.getLsbD k then (1 : UInt32) <<< k.toUInt32 else 0).toBitVec.getLsbD i = false := by
        cases c.toBitVec.getLsbD k
        · exact ui32_zero_bits i
        · exact hunit0
      rw [hterm0, Bool.xor_false]
      have heq : (i < k) ↔ (i < k + 1) := by omega
      by_cases hlt : i < k
      · simp [hlt, heq.mp hlt]
      · simp [hlt, show ¬(i < k + 1) by omega]

private theorem bitPrefix_30_eq (c : UInt32) (hc : c >>> 30 = 0) : bitPrefix c 30 = c := by
  apply ui32_ext_bits; intro i hi
  rw [bitPrefix_bits c 30 (by omega) i hi]
  by_cases h30 : i < 30
  · simp [h30]
  · simp only [h30, ↓reduceIte]
    have := congrArg (fun u : UInt32 => u.toBitVec.getLsbD (i - 30)) hc
    rw [ui32_shr_bits, ui32_zero_bits] at this
    have h30n : (30 : UInt32).toNat % 32 = 30 := rfl
    rw [h30n, show 30 + (i - 30) = i by omega] at this
    exact this.symm

private theorem syndrome_polyModStep_bitPrefix (c : UInt32) (n : Nat) (hn : n ≤ 30) :
    syndrome (polyModStep (bitPrefix c n) 0) = syndromeMulRoot (syndrome (bitPrefix c n)) := by
  induction n with
  | zero =>
    have h0 : polyModStep 0 0 = 0 := by decide
    simp only [bitPrefix, h0, syndrome_zero, syndromeMulRoot_zero]
  | succ k ih =>
    unfold bitPrefix
    have hz : (0 : UInt8) = 0 ^^^ 0 := rfl
    conv => lhs; rw [hz, polyModStep_xor, syndrome_xor]
    rw [syndrome_xor, syndromeMulRoot_xor _ _ (syndrome_shr30 _) (syndrome_shr30 _), ih (by omega)]
    congr 1
    cases c.toBitVec.getLsbD k
    · have h0 : polyModStep 0 0 = 0 := by decide
      simp only [Bool.false_eq_true, ↓reduceIte, h0, syndrome_zero, syndromeMulRoot_zero]
    · simp only [↓reduceIte]
      exact bchBasis_ok k (by omega)

theorem syndrome_polyModStep_zero (c : UInt32) (hc : c >>> 30 = 0) :
    syndrome (polyModStep c 0) = syndromeMulRoot (syndrome c) := by
  rw [← bitPrefix_30_eq c hc]
  exact syndrome_polyModStep_bitPrefix c 30 (by omega)

theorem syndrome_polyModFrom_replicate_zero (c : UInt32) (hc : c >>> 30 = 0) (p : Nat) :
    syndrome (polyModFrom c (List.replicate p 0)) =
    Nat.repeat syndromeMulRoot p (syndrome c) := by
  induction p with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ', polyModFrom_append]
    simp only [polyModFrom, List.foldl_cons, List.foldl_nil]
    have hshr : polyModFrom c (List.replicate k 0) >>> 30 = 0 :=
      polyModFrom_shr30 c (List.replicate k 0) hc
    change syndrome (polyModStep (polyModFrom c (List.replicate k 0)) 0) = _
    rw [syndrome_polyModStep_zero _ hshr, ih]
    rfl

private theorem syndromeAux_low5 (e : UInt32) (he : e.toNat < 32) (n : Nat) (hn : n ≤ 25) (acc : UInt32) :
    syndromeAux e n acc = acc := by
  induction n with
  | zero => rfl
  | succ k ih =>
    unfold syndromeAux
    rw [ih (by omega)]
    have h0 : (e >>> (5 + k).toUInt32) &&& 1 = 0 := by
      apply ui32_ext_bits; intro i hi
      rw [UInt32.toBitVec_and, BitVec.getLsbD_and, ui32_shr_bits, ui32_zero_bits]
      have hsn : (5 + k).toUInt32.toNat % 32 = 5 + k := by
        simp [Nat.mod_eq_of_lt (by omega : 5 + k < 2 ^ 32), Nat.mod_eq_of_lt (by omega : 5 + k < 32)]
      rw [hsn]
      have ht : e.toBitVec.getLsbD (5 + k + i) = false :=
        nat_testBit_false_of_lt e.toNat (5 + k + i)
          (by have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : 5 ≤ 5 + k + i); omega)
      rw [ht, Bool.false_and]
    rw [h0]
    rfl

private theorem syndrome_low5_eq (e : UInt32) (he : e.toNat < 32) :
    syndrome e = packSyndrome e.toNat e.toNat e.toNat := by
  unfold syndrome
  dsimp only
  rw [syndromeAux_low5 e he 25 (by omega)]
  have hmask : e &&& 0x1f = e := by
    apply ui32_ext_bits; intro i hi
    rw [UInt32.toBitVec_and, BitVec.getLsbD_and]
    by_cases hi5 : i < 5
    · rw [ui32_getLsbD_mask31_lt5 i hi5, Bool.and_true]
    · rw [ui32_getLsbD_mask31_ge5 i (by omega), Bool.and_false]
      symm
      exact nat_testBit_false_of_lt e.toNat i
        (by have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : 5 ≤ i); omega)
  rw [hmask]
  apply ui32_ext_bits; intro i hi
  rw [packSyndrome_getLsbD e.toNat e.toNat e.toNat i hi (by omega) (by omega)]
  simp only [UInt32.toBitVec_xor, BitVec.getLsbD_xor, ui32_shl_bits]
  have h10n : (10 : UInt32).toNat % 32 = 10 := rfl
  have h20n : (20 : UInt32).toNat % 32 = 20 := rfl
  rw [h10n, h20n]
  have htb : ∀ k, e.toBitVec.getLsbD k = Nat.testBit e.toNat k := fun _ => rfl
  have hge5 : ∀ k, 5 ≤ k → Nat.testBit e.toNat k = false := fun k hk =>
    nat_testBit_false_of_lt e.toNat k (by have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) hk; omega)
  have hd32 : decide (i < 32) = true := decide_eq_true hi
  rw [hd32]
  by_cases hi10 : i < 10
  · simp only [hi10, show i < 20 by omega, decide_true, Bool.not_true, Bool.and_false,
      Bool.false_and, Bool.xor_false, ↓reduceIte]
    rfl
  · by_cases hi20 : i < 20
    · simp only [hi10, hi20, decide_true, decide_false, Bool.not_false, Bool.not_true,
        Bool.and_true, Bool.and_false, Bool.false_and, Bool.xor_false, Bool.true_and, ↓reduceIte]
      rw [htb i, htb (i - 10), hge5 i (by omega), Bool.false_xor]
    · simp only [hi10, hi20, decide_false, Bool.not_false, Bool.and_true,
        Bool.true_and, ↓reduceIte]
      rw [htb i, htb (i - 10), htb (i - 20), hge5 i (by omega), hge5 (i - 10) (by omega),
          Bool.false_xor, Bool.false_xor]

private theorem syndrome_single_error_pow (e : UInt8) (he2 : e.toNat < 32)
    (b : Nat) (hb_lt : b < 1023) (hb_inv : gf1024Pow b = e.toNat) (p : Nat) :
    syndrome (polyModFrom e.toUInt32 (List.replicate p 0)) =
    packSyndrome
      (gf1024Pow ((b + 997 * p) % 1023))
      (gf1024Pow ((b + 998 * p) % 1023))
      (gf1024Pow ((b + 999 * p) % 1023)) := by
  rw [syndrome_polyModFrom_replicate_zero e.toUInt32 (ui8_toUInt32_shr30 e) p]
  have he_lt : e.toUInt32.toNat < 32 := he2
  induction p with
  | zero =>
    simp only [Nat.repeat, Nat.mul_zero, Nat.add_zero, Nat.mod_eq_of_lt hb_lt, hb_inv]
    exact syndrome_low5_eq e.toUInt32 he_lt
  | succ k ih =>
    simp only [Nat.repeat, ih]
    rw [← syndromeMulRootFast_eq]
    unfold syndromeMulRootFast
    dsimp only
    have hlanes := packSyndrome_lanes
      (gf1024Pow ((b + 997 * k) % 1023))
      (gf1024Pow ((b + 998 * k) % 1023))
      (gf1024Pow ((b + 999 * k) % 1023))
      (gf1024Pow_lt_1024 _) (gf1024Pow_lt_1024 _) (gf1024Pow_lt_1024 _)
    rw [hlanes.1, hlanes.2.1, hlanes.2.2,
        gf1024PowFast_eq 997 (by decide),
        gf1024PowFast_eq 998 (by decide),
        gf1024PowFast_eq 999 (by decide),
        ← gf1024Pow_add, ← gf1024Pow_add, ← gf1024Pow_add,
        ← gf1024Pow_mod_1023 (((b + 997 * k) % 1023) + 997),
        ← gf1024Pow_mod_1023 (((b + 998 * k) % 1023) + 998),
        ← gf1024Pow_mod_1023 (((b + 999 * k) % 1023) + 999)]
    have h0 : ((b + 997 * k) % 1023 + 997) % 1023 = (b + 997 * (k + 1)) % 1023 := by
      rw [Nat.mod_add_mod]; exact congrArg (· % 1023) (by omega)
    have h1 : ((b + 998 * k) % 1023 + 998) % 1023 = (b + 998 * (k + 1)) % 1023 := by
      rw [Nat.mod_add_mod]; exact congrArg (· % 1023) (by omega)
    have h2 : ((b + 999 * k) % 1023 + 999) % 1023 = (b + 999 * (k + 1)) % 1023 := by
      rw [Nat.mod_add_mod]; exact congrArg (· % 1023) (by omega)
    rw [h0, h1, h2]

theorem syndrome_single_error_exact (e : UInt8) (he1 : 1 ≤ e.toNat) (he2 : e.toNat < 32) (p : Nat) :
    let b := (generateGFTables.2.getD e.toNat (-1)).toNat
    syndrome (polyModFrom e.toUInt32 (List.replicate p 0)) =
    packSyndrome
      (generateGFTables.1.getD ((b + 997 * p) % 1023) 0)
      (generateGFTables.1.getD ((b + 998 * p) % 1023) 0)
      (generateGFTables.1.getD ((b + 999 * p) % 1023) 0) := by
  dsimp only
  have hb_props := generateGFTables_log_props e.toNat he1 (by omega)
  have hb_lt : (generateGFTables.2.getD e.toNat (-1)).toNat < 1023 := by omega
  have hb_inv : gf1024Pow (generateGFTables.2.getD e.toNat (-1)).toNat = e.toNat := by
    rw [← generateGFTables_exp_eq_pow _ hb_lt]
    exact hb_props.2.2
  rw [syndrome_single_error_pow e he2 _ hb_lt hb_inv p,
      ← generateGFTables_exp_eq_pow _ (Nat.mod_lt _ (by decide)),
      ← generateGFTables_exp_eq_pow _ (Nat.mod_lt _ (by decide)),
      ← generateGFTables_exp_eq_pow _ (Nat.mod_lt _ (by decide))]

private theorem gf1024PowFast_mul33_surj_gf32 :
    ∀ e : Fin 31, ∃ k : Fin 31, gf1024PowFast (33 * k.val) = e.val + 1 := by
  decide +kernel

theorem generateGFTables_log_gf32_dvd_33 (e : Nat) (he1 : 1 ≤ e) (he2 : e < 32) :
    ∃ k : Nat, k < 31 ∧ generateGFTables.2.getD e (-1) = Int.ofNat (33 * k) := by
  rcases gf1024PowFast_mul33_surj_gf32 ⟨e - 1, by omega⟩ with ⟨k, hk⟩
  dsimp only at hk
  have hpow : gf1024Pow (33 * k.val) = e := by
    rw [← gf1024PowFast_eq (33 * k.val) (by omega), hk]
    omega
  refine ⟨k.val, k.isLt, ?_⟩
  rw [← hpow]
  exact generateGFTables_core.2.1 (33 * k.val) (by omega)

private theorem single_branch_arith (k p : Nat) (hp : p < 1023) :
    let b := 33 * k
    ((Int.ofNat ((b + 998 * p) % 1023) - Int.ofNat ((b + 997 * p) % 1023) + 1023) % 1023).toNat = p ∧
    (2 * Int.ofNat ((b + 998 * p) % 1023) - Int.ofNat ((b + 999 * p) % 1023) -
      Int.ofNat ((b + 997 * p) % 1023) + 2046) % 1023 = 0 ∧
    (Int.ofNat ((b + 997 * p) % 1023) + 26 * Int.ofNat p) % 33 = 0 := by
  dsimp only
  simp only [Int.ofNat_eq_natCast]
  refine ⟨by omega, by omega, by omega⟩

theorem locateForResidue_single_error_pow (e : UInt8) (he1 : 1 ≤ e.toNat) (he2 : e.toNat < 32)
    (p length strLen : Nat) (hp : p < length) (hlim : length ≤ 1023) (hlen : length ≤ strLen) :
    locateForResidue (polyModFrom e.toUInt32 (List.replicate p 0)) length strLen = [strLen - p - 1] := by
  rcases generateGFTables_log_gf32_dvd_33 e.toNat he1 he2 with ⟨k, _, hlog_e⟩
  have hb_eq : (generateGFTables.2.getD e.toNat (-1)).toNat = 33 * k := by
    rw [hlog_e]; rfl
  let b := 33 * k
  have hsyn := syndrome_single_error_exact e he1 he2 p
  dsimp only at hsyn
  rw [hb_eq] at hsyn
  have h0lt := (generateGFTables_exp_props ((b + 997 * p) % 1023) (Nat.mod_lt _ (by decide))).2.1
  have h1lt := (generateGFTables_exp_props ((b + 998 * p) % 1023) (Nat.mod_lt _ (by decide))).2.1
  have h2lt := (generateGFTables_exp_props ((b + 999 * p) % 1023) (Nat.mod_lt _ (by decide))).2.1
  have hlanes := packSyndrome_lanes _ _ _ h0lt h1lt h2lt
  have hs0 : (syndrome (polyModFrom e.toUInt32 (List.replicate p 0)) &&& 0x3FF).toNat =
      generateGFTables.1.getD ((b + 997 * p) % 1023) 0 := by
    rw [hsyn]; exact hlanes.1
  have hs1 : ((syndrome (polyModFrom e.toUInt32 (List.replicate p 0)) >>> 10) &&& 0x3FF).toNat =
      generateGFTables.1.getD ((b + 998 * p) % 1023) 0 := by
    rw [hsyn]; exact hlanes.2.1
  have hs2 : (syndrome (polyModFrom e.toUInt32 (List.replicate p 0)) >>> 20).toNat =
      generateGFTables.1.getD ((b + 999 * p) % 1023) 0 := by
    rw [hsyn]; exact hlanes.2.2
  have hl0 : gf1024Log.getD (syndrome (polyModFrom e.toUInt32 (List.replicate p 0)) &&& 0x3FF).toNat (-1) =
      Int.ofNat ((b + 997 * p) % 1023) := by
    rw [hs0]; exact generateGFTables_log_exp_inv _ (Nat.mod_lt _ (by decide))
  have hl1 : gf1024Log.getD ((syndrome (polyModFrom e.toUInt32 (List.replicate p 0)) >>> 10) &&& 0x3FF).toNat (-1) =
      Int.ofNat ((b + 998 * p) % 1023) := by
    rw [hs1]; exact generateGFTables_log_exp_inv _ (Nat.mod_lt _ (by decide))
  have hl2 : gf1024Log.getD (syndrome (polyModFrom e.toUInt32 (List.replicate p 0)) >>> 20).toNat (-1) =
      Int.ofNat ((b + 999 * p) % 1023) := by
    rw [hs2]; exact generateGFTables_log_exp_inv _ (Nat.mod_lt _ (by decide))
  have hmain := locateForResidue_single_branch_exact
    (polyModFrom e.toUInt32 (List.replicate p 0)) length strLen hlen
  dsimp only at hmain
  rw [hl0, hl1, hl2] at hmain
  obtain ⟨hp1_eq, hcol, hdvd33⟩ := single_branch_arith k p (by omega)
  rw [hp1_eq] at hmain
  exact (hmain (fun h => Int.noConfusion h) (fun h => Int.noConfusion h)
    (fun h => Int.noConfusion h) hcol hp hdvd33).1

theorem locateForResidue_single_error_exact (enc : Encoding) (henc : enc = .bech32 ∨ enc = .bech32m)
    (hrp vals : List UInt8) (hvalid : verifyChecksum hrp vals = enc)
    (j : Nat) (hj : j < vals.length) (hlim : vals.length ≤ 1023)
    (strLen : Nat) (hlen : vals.length ≤ strLen)
    (e : UInt8) (he1 : 1 ≤ e.toNat) (he2 : e.toNat < 32) :
    locateForResidue
      (polyMod (preparePolynomialCoefficients hrp (vals.set j (vals[j] ^^^ e))) ^^^ encodingConstant enc)
      vals.length strLen = [strLen - vals.length + j] := by
  have hpm : polyMod (preparePolynomialCoefficients hrp vals) = encodingConstant enc := by
    rcases henc with rfl | rfl
    · exact (verifyChecksum_iff_bech32 hrp vals).mp hvalid
    · exact (verifyChecksum_iff_bech32m hrp vals).mp hvalid
  have hres := polyMod_single_error_residue hrp vals j hj e
  rw [hpm, UInt32.xor_comm] at hres
  rw [hres]
  have hp : vals.length - 1 - j < vals.length := by omega
  rw [locateForResidue_single_error_pow e he1 he2 (vals.length - 1 - j) vals.length strLen hp hlim hlen]
  congr 1
  omega

private theorem locateErrorsCombine_singleton_left (idx : Nat) (errs2 : List Nat) :
    locateErrorsCombine [idx] errs2 = ("Invalid Bech32 checksum", [idx]) := by
  unfold locateErrorsCombine
  cases errs2 with
  | nil => rfl
  | cons _ _ => simp

private theorem locateErrorsCombine_singleton_right (errs1 : List Nat) (idx : Nat)
    (h1 : errs1.length ≠ 1) :
    locateErrorsCombine errs1 [idx] = ("Invalid Bech32m checksum", [idx]) := by
  unfold locateErrorsCombine
  cases errs1 with
  | nil => rfl
  | cons a rest =>
    cases rest with
    | nil => exact absurd rfl h1
    | cons b rest' => simp

theorem locateErrorsData_bech32_single_error_exact
    (hrp vals : List UInt8) (hvalid : verifyChecksum hrp vals = .bech32)
    (j : Nat) (hj : j < vals.length) (hlim : vals.length ≤ 1023)
    (strLen : Nat) (hlen : vals.length ≤ strLen)
    (e : UInt8) (he1 : 1 ≤ e.toNat) (he2 : e.toNat < 32)
    (hne_m : polyMod (preparePolynomialCoefficients hrp (vals.set j (vals[j] ^^^ e))) ≠ encodingConstant .bech32m) :
    locateErrorsData (polyMod (preparePolynomialCoefficients hrp (vals.set j (vals[j] ^^^ e)))) vals.length strLen =
    ("Invalid Bech32 checksum", [strLen - vals.length + j]) := by
  have hne_b : polyMod (preparePolynomialCoefficients hrp (vals.set j (vals[j] ^^^ e))) ≠ encodingConstant .bech32 := by
    intro hsame
    exact verifyChecksum_single_error_detect .bech32 (Or.inl rfl) hrp vals hvalid j hj e
      (by intro h0; subst h0; simp at he1)
      ((verifyChecksum_iff_bech32 _ _).mpr hsame)
  have hres1_ne : polyMod (preparePolynomialCoefficients hrp (vals.set j (vals[j] ^^^ e))) ^^^ encodingConstant .bech32 ≠ 0 := by
    intro h0
    apply hne_b
    have h1 := congrArg (· ^^^ encodingConstant .bech32) h0
    rw [UInt32.xor_assoc, UInt32.xor_self, UInt32.xor_zero, UInt32.zero_xor] at h1
    exact h1
  have hres2_ne : polyMod (preparePolynomialCoefficients hrp (vals.set j (vals[j] ^^^ e))) ^^^ encodingConstant .bech32m ≠ 0 := by
    intro h0
    apply hne_m
    have h1 := congrArg (· ^^^ encodingConstant .bech32m) h0
    rw [UInt32.xor_assoc, UInt32.xor_self, UInt32.xor_zero, UInt32.zero_xor] at h1
    exact h1
  have hb1 : (polyMod (preparePolynomialCoefficients hrp (vals.set j (vals[j] ^^^ e))) ^^^ encodingConstant .bech32 == 0) = false :=
    beq_false_of_ne hres1_ne
  have hb2 : (polyMod (preparePolynomialCoefficients hrp (vals.set j (vals[j] ^^^ e))) ^^^ encodingConstant .bech32m == 0) = false :=
    beq_false_of_ne hres2_ne
  unfold locateErrorsData
  dsimp only
  rw [hb1, hb2]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [locateForResidue_single_error_exact .bech32 (Or.inl rfl) hrp vals hvalid j hj hlim strLen hlen e he1 he2]
  exact locateErrorsCombine_singleton_left _ _

theorem locateErrorsData_bech32m_single_error_exact
    (hrp vals : List UInt8) (hvalid : verifyChecksum hrp vals = .bech32m)
    (j : Nat) (hj : j < vals.length) (hlim : vals.length ≤ 1023)
    (strLen : Nat) (hlen : vals.length ≤ strLen)
    (e : UInt8) (he1 : 1 ≤ e.toNat) (he2 : e.toNat < 32)
    (hne_b : polyMod (preparePolynomialCoefficients hrp (vals.set j (vals[j] ^^^ e))) ≠ encodingConstant .bech32)
    (hother : (locateForResidue (polyMod (preparePolynomialCoefficients hrp (vals.set j (vals[j] ^^^ e))) ^^^ encodingConstant .bech32) vals.length strLen).length ≠ 1) :
    locateErrorsData (polyMod (preparePolynomialCoefficients hrp (vals.set j (vals[j] ^^^ e)))) vals.length strLen =
    ("Invalid Bech32m checksum", [strLen - vals.length + j]) := by
  have hne_m : polyMod (preparePolynomialCoefficients hrp (vals.set j (vals[j] ^^^ e))) ≠ encodingConstant .bech32m := by
    intro hsame
    exact verifyChecksum_single_error_detect .bech32m (Or.inr rfl) hrp vals hvalid j hj e
      (by intro h0; subst h0; simp at he1)
      ((verifyChecksum_iff_bech32m _ _).mpr hsame)
  have hres1_ne : polyMod (preparePolynomialCoefficients hrp (vals.set j (vals[j] ^^^ e))) ^^^ encodingConstant .bech32 ≠ 0 := by
    intro h0
    apply hne_b
    have h1 := congrArg (· ^^^ encodingConstant .bech32) h0
    rw [UInt32.xor_assoc, UInt32.xor_self, UInt32.xor_zero, UInt32.zero_xor] at h1
    exact h1
  have hres2_ne : polyMod (preparePolynomialCoefficients hrp (vals.set j (vals[j] ^^^ e))) ^^^ encodingConstant .bech32m ≠ 0 := by
    intro h0
    apply hne_m
    have h1 := congrArg (· ^^^ encodingConstant .bech32m) h0
    rw [UInt32.xor_assoc, UInt32.xor_self, UInt32.xor_zero, UInt32.zero_xor] at h1
    exact h1
  have hb1 : (polyMod (preparePolynomialCoefficients hrp (vals.set j (vals[j] ^^^ e))) ^^^ encodingConstant .bech32 == 0) = false :=
    beq_false_of_ne hres1_ne
  have hb2 : (polyMod (preparePolynomialCoefficients hrp (vals.set j (vals[j] ^^^ e))) ^^^ encodingConstant .bech32m == 0) = false :=
    beq_false_of_ne hres2_ne
  unfold locateErrorsData
  dsimp only
  rw [hb1, hb2]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [locateForResidue_single_error_exact .bech32m (Or.inr rfl) hrp vals hvalid j hj hlim strLen hlen e he1 he2]
  exact locateErrorsCombine_singleton_right _ _ hother

private theorem decodeDataAux_ok_length (xs : List UInt8) (idx : Nat) (acc vals : List UInt8)
    (h : decodeDataAux xs idx acc = .ok vals) :
    vals.length = acc.length + xs.length := by
  induction xs generalizing idx acc with
  | nil =>
    simp only [decodeDataAux, Except.ok.injEq] at h
    subst h
    simp
  | cons c cs ih =>
    unfold decodeDataAux at h
    cases hc : charsetRev c with
    | none => simp [hc] at h
    | some v =>
      simp only [hc] at h
      have hrec := ih (idx + 1) (v :: acc) h
      simp only [List.length_cons] at hrec ⊢
      omega

theorem locateErrors_bech32_single_error_exact
    (str' : List UInt8) (limit : CharLimit) (pos : Nat) (vals : List UInt8)
    (j : Nat) (hj : j < vals.length) (e : UInt8)
    (hlim_len : str'.length ≤ limit.toNat)
    (hchars : (checkCharacters str').1 = true)
    (hsep : lastIndexOf separator str' = some pos)
    (hpos_pos : 0 < pos)
    (hpos_cs : pos + checksumSize < str'.length)
    (hdec : decodeDataAux (str'.drop (pos + 1)) (pos + 1) [] = .ok (vals.set j (vals[j]'(hj) ^^^ e)))
    (hvals_lim : vals.length ≤ 1023)
    (he1 : 1 ≤ e.toNat) (he2 : e.toNat < 32)
    (hvalid : verifyChecksum ((str'.take pos).map lowerCase) vals = .bech32)
    (hne_m : polyMod (preparePolynomialCoefficients ((str'.take pos).map lowerCase) (vals.set j (vals[j] ^^^ e))) ≠
      encodingConstant .bech32m) :
    locateErrors str' limit = ("Invalid Bech32 checksum", [pos + 1 + j]) := by
  have hdec_len := decodeDataAux_ok_length _ _ _ _ hdec
  simp only [List.length_set, List.length_nil, Nat.zero_add, List.length_drop] at hdec_len
  have hlen_eq : str'.length - 1 - pos = vals.length := by omega
  have hgt : ¬(str'.length > limit.toNat) := by omega
  have hbad_pos : (pos == 0 || decide (pos + checksumSize ≥ str'.length)) = false := by
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not]
    exact ⟨by omega, by omega⟩
  unfold locateErrors
  simp only [hgt, ↓reduceIte]
  rw [show (!((checkCharacters str').1)) = false by rw [hchars]; rfl]
  simp only [Bool.false_eq_true, ↓reduceIte, hsep, hbad_pos, hdec, hlen_eq]
  rw [locateErrorsData_bech32_single_error_exact ((str'.take pos).map lowerCase) vals hvalid
    j hj hvals_lim str'.length (by omega) e he1 he2 hne_m]
  congr 2
  omega

end Bech32
