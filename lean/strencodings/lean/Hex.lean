namespace StrEncodings

def isSpace (c : UInt8) : Bool :=
  c == 0x20 || c == 0x0c || c == 0x0a || c == 0x0d || c == 0x09 || c == 0x0b

def hexDigit (c : UInt8) : Int :=
  let n := c.toNat
  if 48 ≤ n && n ≤ 57 then Int.ofNat (n - 48)
  else if 97 ≤ n && n ≤ 102 then Int.ofNat (n - 97 + 10)
  else if 65 ≤ n && n ≤ 70 then Int.ofNat (n - 65 + 10)
  else -1

def hexChar (v : Nat) : UInt8 :=
  if v < 10 then UInt8.ofNat (48 + v)
  else UInt8.ofNat (97 + (v - 10))

def hexStr : List UInt8 → List UInt8
  | [] => []
  | b :: rest => hexChar (b.toNat / 16) :: hexChar (b.toNat % 16) :: hexStr rest

def isHex (s : List UInt8) : Bool :=
  !s.isEmpty && s.length % 2 == 0 && s.all (fun c => decide (hexDigit c ≥ 0))

def tryParseHexAux (acc : List UInt8) : List UInt8 → Option (List UInt8)
  | [] => some acc.reverse
  | c1 :: rest =>
    if isSpace c1 then
      tryParseHexAux acc rest
    else
      match rest with
      | [] => none
      | c2 :: rest2 =>
        let d1 := hexDigit c1
        let d2 := hexDigit c2
        if d1 < 0 || d2 < 0 then none
        else
          let byte := UInt8.ofNat (d1.toNat * 16 + d2.toNat)
          tryParseHexAux (byte :: acc) rest2

def tryParseHex (s : List UInt8) : Option (List UInt8) :=
  tryParseHexAux [] s

def parseHex (s : List UInt8) : List UInt8 :=
  (tryParseHex s).getD []

theorem hexDigit_hexChar (v : Nat) (hv : v < 16) :
    hexDigit (hexChar v) = Int.ofNat v := by
  have : ∀ k : Fin 16, hexDigit (hexChar k.val) = Int.ofNat k.val := by decide
  exact this ⟨v, hv⟩

theorem hexChar_not_space (v : Nat) (hv : v < 16) :
    isSpace (hexChar v) = false := by
  have : ∀ k : Fin 16, isSpace (hexChar k.val) = false := by decide
  exact this ⟨v, hv⟩

theorem hexDigit_nonneg_not_space (c : UInt8) (h : hexDigit c ≥ 0) :
    isSpace c = false := by
  have : ∀ b : UInt8, hexDigit b ≥ 0 → isSpace b = false := by decide
  exact this c h

theorem hexStr_length (bs : List UInt8) :
    (hexStr bs).length = 2 * bs.length := by
  induction bs with
  | nil => rfl
  | cons b rest ih =>
    simp [hexStr, ih]
    omega

private theorem tryParseHexAux_hexStr (acc bs : List UInt8) :
    tryParseHexAux acc (hexStr bs) = some (acc.reverse ++ bs) := by
  induction bs generalizing acc with
  | nil => simp [hexStr, tryParseHexAux]
  | cons b rest ih =>
    have hhi : b.toNat / 16 < 16 := by have := b.toNat_lt; omega
    have hlo : b.toNat % 16 < 16 := Nat.mod_lt _ (by decide)
    simp only [hexStr, tryParseHexAux, hexChar_not_space _ hhi, Bool.false_eq_true, ite_false,
      hexDigit_hexChar _ hhi, hexDigit_hexChar _ hlo]
    have hlt1 : ¬ (Int.ofNat (b.toNat / 16) < 0) :=
      Int.not_lt.mpr (Int.natCast_nonneg _)
    have hlt2 : ¬ (Int.ofNat (b.toNat % 16) < 0) :=
      Int.not_lt.mpr (Int.natCast_nonneg _)
    simp only [decide_eq_false hlt1, decide_eq_false hlt2, Bool.or_false, Bool.false_eq_true, ite_false]
    have htn1 : (Int.ofNat (b.toNat / 16)).toNat = b.toNat / 16 := rfl
    have htn2 : (Int.ofNat (b.toNat % 16)).toNat = b.toNat % 16 := rfl
    have hb : UInt8.ofNat ((Int.ofNat (b.toNat / 16)).toNat * 16 + (Int.ofNat (b.toNat % 16)).toNat) = b := by
      rw [htn1, htn2]
      apply UInt8.toNat_inj.mp
      simp only [UInt8.toNat_ofNat']
      have := b.toNat_lt
      omega
    rw [hb, ih (b :: acc)]
    simp

theorem tryParseHex_hexStr (bs : List UInt8) :
    tryParseHex (hexStr bs) = some bs := by
  unfold tryParseHex
  simpa using tryParseHexAux_hexStr [] bs

theorem parseHex_hexStr (bs : List UInt8) :
    parseHex (hexStr bs) = bs := by
  simp [parseHex, tryParseHex_hexStr]

theorem hexStr_injective (a b : List UInt8) (h : hexStr a = hexStr b) : a = b := by
  have h1 := congrArg tryParseHex h
  rw [tryParseHex_hexStr, tryParseHex_hexStr] at h1
  exact Option.some.inj h1

theorem hexStr_all_hexDigit (bs : List UInt8) :
    (hexStr bs).all (fun c => decide (hexDigit c ≥ 0)) = true := by
  induction bs with
  | nil => rfl
  | cons b rest ih =>
    have hhi : b.toNat / 16 < 16 := by have := b.toNat_lt; omega
    have hlo : b.toNat % 16 < 16 := Nat.mod_lt _ (by decide)
    simp only [hexStr, List.all_cons, hexDigit_hexChar _ hhi, hexDigit_hexChar _ hlo, ih]
    have h1 : decide (Int.ofNat (b.toNat / 16) ≥ 0) = true :=
      decide_eq_true (Int.natCast_nonneg _)
    have h2 : decide (Int.ofNat (b.toNat % 16) ≥ 0) = true :=
      decide_eq_true (Int.natCast_nonneg _)
    simp only [h1, h2, Bool.and_self]

theorem isHex_hexStr (bs : List UInt8) :
    isHex (hexStr bs) = decide (bs.length > 0) := by
  unfold isHex
  rw [hexStr_all_hexDigit, hexStr_length]
  cases bs with
  | nil => simp [hexStr]
  | cons b rest => simp [hexStr]

theorem isHex_hexStr_nonempty (bs : List UInt8) (h : bs ≠ []) :
    isHex (hexStr bs) = true := by
  rw [isHex_hexStr]
  cases bs with
  | nil => exact absurd rfl h
  | cons _ _ => rfl

theorem isHex_empty : isHex [] = false := by decide

theorem isHex_odd_length (s : List UInt8) (h : s.length % 2 = 1) :
    isHex s = false := by
  unfold isHex
  have hne : (s.length % 2 == 0) = false := by simp [h]
  simp [hne]

theorem isHex_non_hex (s : List UInt8) (h : ∃ c ∈ s, hexDigit c < 0) :
    isHex s = false := by
  unfold isHex
  rcases h with ⟨c, hmem, hlt⟩
  have hall : s.all (fun x => decide (hexDigit x ≥ 0)) = false := by
    rw [List.all_eq_false]
    exact ⟨c, hmem, by simp; omega⟩
  simp [hall]

private theorem tryParseHexAux_odd_no_space (acc s : List UInt8)
    (hns : ∀ c ∈ s, isSpace c = false) (hodd : s.length % 2 = 1) :
    tryParseHexAux acc s = none := by
  match s with
  | [] => simp at hodd
  | [c1] =>
    simp [tryParseHexAux, hns c1 (by simp)]
  | c1 :: c2 :: rest =>
    simp only [tryParseHexAux, hns c1 (by simp), Bool.false_eq_true, ite_false]
    split
    · rfl
    · exact tryParseHexAux_odd_no_space _ rest (fun c hc => hns c (by simp [hc])) (by simp at hodd; omega)

theorem tryParseHex_odd_no_space (s : List UInt8)
    (hns : ∀ c ∈ s, isSpace c = false) (hodd : s.length % 2 = 1) :
    tryParseHex s = none :=
  tryParseHexAux_odd_no_space [] s hns hodd

private theorem tryParseHexAux_of_all_hex (acc s : List UInt8)
    (heven : s.length % 2 = 0) (hall : ∀ c ∈ s, hexDigit c ≥ 0) :
    ∃ bs, tryParseHexAux acc s = some (acc.reverse ++ bs) ∧ 2 * bs.length = s.length := by
  match s with
  | [] => exact ⟨[], by simp [tryParseHexAux], rfl⟩
  | [_] => simp at heven
  | c1 :: c2 :: rest =>
    have h1 : hexDigit c1 ≥ 0 := hall c1 (by simp)
    have h2 : hexDigit c2 ≥ 0 := hall c2 (by simp)
    have hns1 : isSpace c1 = false := hexDigit_nonneg_not_space c1 h1
    simp only [tryParseHexAux, hns1, Bool.false_eq_true, ite_false]
    have hlt1 : ¬ (hexDigit c1 < 0) := by omega
    have hlt2 : ¬ (hexDigit c2 < 0) := by omega
    simp only [decide_eq_false hlt1, decide_eq_false hlt2, Bool.or_false, Bool.false_eq_true, ite_false]
    let byte := UInt8.ofNat ((hexDigit c1).toNat * 16 + (hexDigit c2).toNat)
    obtain ⟨bs, hbs, hlen⟩ := tryParseHexAux_of_all_hex (byte :: acc) rest
      (by simp at heven; omega) (fun c hc => hall c (by simp [hc]))
    refine ⟨byte :: bs, ?_, ?_⟩
    · rw [hbs]; simp
    · simp; omega

theorem tryParseHex_of_isHex (s : List UInt8) (h : isHex s = true) :
    ∃ bs, tryParseHex s = some bs ∧ 2 * bs.length = s.length := by
  unfold isHex at h
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨_, heven⟩, hall⟩
  obtain ⟨bs, hbs, hlen⟩ := tryParseHexAux_of_all_hex [] s heven hall
  exact ⟨bs, by simpa [tryParseHex] using hbs, hlen⟩

end StrEncodings
