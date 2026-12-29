import Hex

namespace StrEncodings

def digitVal (c : UInt8) (base : Nat) : Option Nat :=
  let n := c.toNat
  let d : Option Nat :=
    if 48 ≤ n && n ≤ 57 then some (n - 48)
    else if 97 ≤ n && n ≤ 122 then some (n - 97 + 10)
    else if 65 ≤ n && n ≤ 90 then some (n - 65 + 10)
    else none
  match d with
  | some v => if v < base then some v else none
  | none => none

def parseUnsignedLoop (base maxVal acc : Nat) : List UInt8 → Option Nat
  | [] => some acc
  | c :: rest =>
    match digitVal c base with
    | none => none
    | some d =>
      let next := acc * base + d
      if next > maxVal then none
      else parseUnsignedLoop base maxVal next rest

def toIntegralUnsigned (maxVal base : Nat) (s : List UInt8) : Option Nat :=
  if base < 2 || base > 36 then none
  else
    match s with
    | [] => none
    | _ => parseUnsignedLoop base maxVal 0 s

def toIntegralSigned (minNegAbs maxPos base : Nat) (s : List UInt8) : Option Int :=
  if base < 2 || base > 36 then none
  else
    match s with
    | [] => none
    | 0x2d :: rest =>
      match rest with
      | [] => none
      | _ =>
        match parseUnsignedLoop base minNegAbs 0 rest with
        | none => none
        | some v => some (-(Int.ofNat v))
    | _ =>
      match parseUnsignedLoop base maxPos 0 s with
      | none => none
      | some v => some (Int.ofNat v)

def toIntegral (signed : Bool) (bits : Nat) (base : Nat := 10) (s : List UInt8) : Option Int :=
  if bits == 0 then none
  else if signed then
    toIntegralSigned (2 ^ (bits - 1)) (2 ^ (bits - 1) - 1) base s
  else
    (toIntegralUnsigned (2 ^ bits - 1) base s).map Int.ofNat

def toIntegralU16 (s : List UInt8) (base : Nat := 10) : Option UInt16 :=
  (toIntegralUnsigned 65535 base s).map UInt16.ofNat

def toIntegralU64 (s : List UInt8) (base : Nat := 10) : Option UInt64 :=
  (toIntegralUnsigned (2 ^ 64 - 1) base s).map UInt64.ofNat

def toIntegralI64 (s : List UInt8) (base : Nat := 10) : Option Int64 :=
  (toIntegralSigned (2 ^ 63) (2 ^ 63 - 1) base s).map Int64.ofInt

def formatNatDecAux (n : Nat) : List UInt8 :=
  if h : n < 10 then [UInt8.ofNat (48 + n)]
  else formatNatDecAux (n / 10) ++ [UInt8.ofNat (48 + n % 10)]
termination_by n
decreasing_by omega

def formatNatDec (n : Nat) : List UInt8 :=
  formatNatDecAux n

def findLastByteAux (target : UInt8) (idx : Nat) (best : Option Nat) : List UInt8 → Option Nat
  | [] => best
  | b :: rest =>
    let best' := if b == target then some idx else best
    findLastByteAux target (idx + 1) best' rest

def findLastByte (target : UInt8) (s : List UInt8) : Option Nat :=
  findLastByteAux target 0 none s

def stripOuterBrackets (s : List UInt8) : List UInt8 :=
  if s.length > 0 && s.getD 0 0 == 0x5b && s.getD (s.length - 1) 0 == 0x5d then
    (s.drop 1).take (s.length - 2)
  else
    s

def splitHostPort (inp : List UInt8) (initPort : UInt16) : Bool × UInt16 × List UInt8 :=
  match findLastByte 0x3a inp with
  | none =>
    (true, initPort, stripOuterBrackets inp)
  | some colon =>
    let fBracketed := inp.getD 0 0 == 0x5b && inp.getD (colon - 1) 0 == 0x5d
    let fMultiColon := colon != 0 && (findLastByte 0x3a (inp.take colon)).isSome
    if colon == 0 || fBracketed || !fMultiColon then
      match toIntegralU16 (inp.drop (colon + 1)) 10 with
      | some n =>
        (n != 0, n, stripOuterBrackets (inp.take colon))
      | none =>
        (false, initPort, stripOuterBrackets inp)
    else
      (true, initPort, stripOuterBrackets inp)

inductive ByteUnit where
  | NOOP
  | k
  | K
  | m
  | M
  | g
  | G
  | t
  | T
  deriving DecidableEq, Repr

def ByteUnit.multiplier : ByteUnit → UInt64
  | .NOOP => 1
  | .k => 1000
  | .K => 1024
  | .m => 1000000
  | .M => 1048576
  | .g => 1000000000
  | .G => 1073741824
  | .t => 1000000000000
  | .T => 1099511627776

def byteUnitOfSuffix (c : UInt8) : Option ByteUnit :=
  if c == 0x6b then some .k
  else if c == 0x4b then some .K
  else if c == 0x6d then some .m
  else if c == 0x4d then some .M
  else if c == 0x67 then some .g
  else if c == 0x47 then some .G
  else if c == 0x74 then some .t
  else if c == 0x54 then some .T
  else none

def parseByteUnits (s : List UInt8) (defaultMult : ByteUnit) : Option UInt64 :=
  match s.getLast? with
  | none => none
  | some last =>
    let (mult, numStr) :=
      match byteUnitOfSuffix last with
      | some u => (u, s.dropLast)
      | none => (defaultMult, s)
    let unitAmount := mult.multiplier
    match toIntegralU64 numStr 10 with
    | none => none
    | some parsed =>
      if parsed.toNat > (2 ^ 64 - 1) / unitAmount.toNat then none
      else some (UInt64.ofNat (parsed.toNat * unitAmount.toNat))

theorem digitVal_space_none (c : UInt8) (base : Nat) (h : isSpace c = true) :
    digitVal c base = none := by
  have : ∀ b : UInt8, isSpace b = true →
      ¬ (48 ≤ b.toNat ∧ b.toNat ≤ 57) ∧ ¬ (97 ≤ b.toNat ∧ b.toNat ≤ 122) ∧ ¬ (65 ≤ b.toNat ∧ b.toNat ≤ 90) := by
    decide
  rcases this c h with ⟨h1, h2, h3⟩
  unfold digitVal
  have c1 : (48 ≤ c.toNat && c.toNat ≤ 57) = false := by
    simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
  have c2 : (97 ≤ c.toNat && c.toNat ≤ 122) = false := by
    simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
  have c3 : (65 ≤ c.toNat && c.toNat ≤ 90) = false := by
    simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
  simp [c1, c2, c3]

theorem digitVal_plus_none (base : Nat) : digitVal 0x2b base = none := by
  unfold digitVal; rfl

theorem digitVal_minus_none (base : Nat) : digitVal 0x2d base = none := by
  unfold digitVal; rfl

theorem digitVal_dec_digit (d : Nat) (hd : d < 10) :
    digitVal (UInt8.ofNat (48 + d)) 10 = some d := by
  have : ∀ k : Fin 10, digitVal (UInt8.ofNat (48 + k.val)) 10 = some k.val := by decide
  exact this ⟨d, hd⟩

theorem parseUnsignedLoop_bounds (base maxVal acc v : Nat) (s : List UInt8)
    (hacc : acc ≤ maxVal) (h : parseUnsignedLoop base maxVal acc s = some v) :
    v ≤ maxVal := by
  induction s generalizing acc with
  | nil =>
    simp only [parseUnsignedLoop, Option.some.injEq] at h
    omega
  | cons c rest ih =>
    unfold parseUnsignedLoop at h
    cases hd : digitVal c base with
    | none => rw [hd] at h; cases h
    | some d =>
      rw [hd] at h
      dsimp only at h
      split at h
      · cases h
      · rename_i hle
        exact ih (acc * base + d) (by omega) h

theorem toIntegralUnsigned_bounds (maxVal base v : Nat) (s : List UInt8)
    (h : toIntegralUnsigned maxVal base s = some v) : v ≤ maxVal := by
  unfold toIntegralUnsigned at h
  split at h
  · cases h
  · cases s with
    | nil => cases h
    | cons c rest =>
      exact parseUnsignedLoop_bounds base maxVal 0 v (c :: rest) (Nat.zero_le _) h

theorem toIntegralSigned_bounds (minNegAbs maxPos base : Nat) (v : Int) (s : List UInt8)
    (h : toIntegralSigned minNegAbs maxPos base s = some v) :
    -(Int.ofNat minNegAbs) ≤ v ∧ v ≤ Int.ofNat maxPos := by
  unfold toIntegralSigned at h
  split at h
  · cases h
  · cases s with
    | nil => cases h
    | cons c rest =>
      by_cases hneg : c = 0x2d
      · subst hneg
        cases rest with
        | nil => cases h
        | cons c2 r2 =>
          simp only at h
          cases hp : parseUnsignedLoop base minNegAbs 0 (c2 :: r2) with
          | none => rw [hp] at h; cases h
          | some u =>
            rw [hp] at h
            cases h
            have hb := parseUnsignedLoop_bounds base minNegAbs 0 u (c2 :: r2) (Nat.zero_le _) hp
            change -(minNegAbs : Int) ≤ -(u : Int) ∧ -(u : Int) ≤ (maxPos : Int)
            omega
      · have hne : (c == 0x2d) = false := by simp [hneg]
        cases c with
        | ofBitVec bv =>
          have hcase : ∀ x : List UInt8,
              (match (UInt8.ofBitVec bv :: x) with
              | [] => none
              | 0x2d :: rest =>
                match rest with
                | [] => none
                | _ => match parseUnsignedLoop base minNegAbs 0 rest with | none => none | some v => some (-(Int.ofNat v))
              | _ => match parseUnsignedLoop base maxPos 0 (UInt8.ofBitVec bv :: x) with | none => none | some v => some (Int.ofNat v))
              = match parseUnsignedLoop base maxPos 0 (UInt8.ofBitVec bv :: x) with | none => none | some v => some (Int.ofNat v) := by
            intro x
            split
            · cases ‹_›
            · rename_i r heq
              cases heq
              exact absurd rfl hneg
            · rfl
          rw [hcase rest] at h
          cases hp : parseUnsignedLoop base maxPos 0 (UInt8.ofBitVec bv :: rest) with
          | none => rw [hp] at h; cases h
          | some u =>
            rw [hp] at h
            cases h
            have hb := parseUnsignedLoop_bounds base maxPos 0 u _ (Nat.zero_le _) hp
            change -(minNegAbs : Int) ≤ (u : Int) ∧ (u : Int) ≤ (maxPos : Int)
            omega

theorem toIntegral_empty (signed : Bool) (bits base : Nat) :
    toIntegral signed bits base [] = none := by
  unfold toIntegral toIntegralSigned toIntegralUnsigned
  cases signed <;> split <;> simp

theorem toIntegral_rejects_leading_space (signed : Bool) (bits base : Nat) (c : UInt8) (rest : List UInt8)
    (h : isSpace c = true) : toIntegral signed bits base (c :: rest) = none := by
  have hne : c ≠ 0x2d := by
    intro heq; subst heq; simp [isSpace] at h
  have hd : digitVal c base = none := digitVal_space_none c base h
  unfold toIntegral toIntegralSigned toIntegralUnsigned
  cases signed
  · split
    · rfl
    · simp only [Bool.false_eq_true, ite_false]
      split
      · rfl
      · simp [parseUnsignedLoop, hd]
  · split
    · rfl
    · simp only [ite_true]
      split
      · rfl
      · split
        · cases ‹_›
        · rename_i heq; cases heq; exact absurd rfl hne
        · simp [parseUnsignedLoop, hd]

theorem toIntegral_rejects_leading_plus (signed : Bool) (bits base : Nat) (rest : List UInt8) :
    toIntegral signed bits base (0x2b :: rest) = none := by
  have hd : digitVal 0x2b base = none := digitVal_plus_none base
  unfold toIntegral toIntegralSigned toIntegralUnsigned
  cases signed
  · split
    · rfl
    · simp only [Bool.false_eq_true, ite_false]
      split
      · rfl
      · simp [parseUnsignedLoop, hd]
  · split
    · rfl
    · simp only [ite_true]
      split
      · rfl
      · simp [parseUnsignedLoop, hd]

private theorem parseUnsignedLoop_append_none (base maxVal acc : Nat) (xs : List UInt8) (c : UInt8)
    (hc : digitVal c base = none) :
    parseUnsignedLoop base maxVal acc (xs ++ [c]) = none := by
  induction xs generalizing acc with
  | nil => simp [parseUnsignedLoop, hc]
  | cons a rest ih =>
    simp only [List.cons_append, parseUnsignedLoop]
    cases digitVal a base with
    | none => rfl
    | some d =>
      dsimp only
      split
      · rfl
      · exact ih _

theorem toIntegral_rejects_trailing_space (signed : Bool) (bits base : Nat) (xs : List UInt8) (c : UInt8)
    (h : isSpace c = true) : toIntegral signed bits base (xs ++ [c]) = none := by
  have hd : digitVal c base = none := digitVal_space_none c base h
  unfold toIntegral toIntegralSigned toIntegralUnsigned
  cases signed
  · split
    · rfl
    · simp only [Bool.false_eq_true, ite_false]
      split
      · rfl
      · cases hxs : xs ++ [c] with
        | nil =>
          have := congrArg List.length hxs
          simp at this
        | cons a r =>
          dsimp only
          rw [← hxs, parseUnsignedLoop_append_none base _ 0 xs c hd]
          rfl
  · split
    · rfl
    · simp only [ite_true]
      split
      · rfl
      · cases xs with
        | nil =>
          have hne : c ≠ 0x2d := by intro heq; subst heq; simp [isSpace] at h
          simp only [List.nil_append]
          split
          · cases ‹_›
          · rename_i heq; cases heq; exact absurd rfl hne
          · simp [parseUnsignedLoop, hd]
        | cons a rest =>
          simp only [List.cons_append]
          split
          · cases ‹_›
          · rename_i r heq
            cases heq
            cases hr : rest ++ [c] with
            | nil =>
              have := congrArg List.length hr
              simp at this
            | cons a2 r2 =>
              dsimp only
              rw [← hr, parseUnsignedLoop_append_none base _ 0 rest c hd]
          · rw [← List.cons_append, parseUnsignedLoop_append_none base _ 0 (a :: rest) c hd]

theorem formatNatDecAux_nonempty (n : Nat) : formatNatDecAux n ≠ [] := by
  unfold formatNatDecAux
  split
  · simp
  · simp

private theorem parseUnsignedLoop_append (base maxVal acc : Nat) (xs ys : List UInt8) (mid : Nat)
    (h1 : parseUnsignedLoop base maxVal acc xs = some mid) :
    parseUnsignedLoop base maxVal acc (xs ++ ys) = parseUnsignedLoop base maxVal mid ys := by
  induction xs generalizing acc with
  | nil =>
    simp only [parseUnsignedLoop, Option.some.injEq] at h1
    subst h1
    rfl
  | cons a rest ih =>
    simp only [List.cons_append, parseUnsignedLoop] at h1 ⊢
    cases hd : digitVal a base with
    | none => rw [hd] at h1; cases h1
    | some d =>
      rw [hd] at h1
      dsimp only at h1 ⊢
      split at h1
      · cases h1
      · rename_i hle
        rw [ite_eq_right hle]
        exact ih _ h1

theorem parseUnsignedLoop_formatNatDecAux (maxVal n : Nat) (hn : n ≤ maxVal) :
    parseUnsignedLoop 10 maxVal 0 (formatNatDecAux n) = some n := by
  unfold formatNatDecAux
  split
  · rename_i hlt
    simp only [parseUnsignedLoop, digitVal_dec_digit n hlt, Nat.zero_mul, Nat.zero_add]
    have hng : ¬ (n > maxVal) := by omega
    simp [hng]
  · rename_i hge
    have hdiv_le : n / 10 ≤ maxVal := by omega
    have ih := parseUnsignedLoop_formatNatDecAux maxVal (n / 10) hdiv_le
    rw [parseUnsignedLoop_append 10 maxVal 0 (formatNatDecAux (n / 10)) _ (n / 10) ih]
    have hmod : n % 10 < 10 := Nat.mod_lt n (by decide)
    simp only [parseUnsignedLoop, digitVal_dec_digit (n % 10) hmod]
    have heq : n / 10 * 10 + n % 10 = n := by omega
    rw [heq]
    have hng : ¬ (n > maxVal) := by omega
    simp [hng]
termination_by n
decreasing_by omega

theorem toIntegralUnsigned_formatNatDec (maxVal n : Nat) (hn : n ≤ maxVal) :
    toIntegralUnsigned maxVal 10 (formatNatDec n) = some n := by
  unfold toIntegralUnsigned formatNatDec
  simp only [show (10 < 2 || 10 > 36) = false by decide, Bool.false_eq_true, ite_false]
  cases hf : formatNatDecAux n with
  | nil => exact absurd hf (formatNatDecAux_nonempty n)
  | cons a r =>
    dsimp only
    rw [← hf]
    exact parseUnsignedLoop_formatNatDecAux maxVal n hn

theorem toIntegralU16_formatNatDec (n : UInt16) :
    toIntegralU16 (formatNatDec n.toNat) 10 = some n := by
  unfold toIntegralU16
  have hn : n.toNat ≤ 65535 := by have := n.toNat_lt; omega
  rw [toIntegralUnsigned_formatNatDec 65535 n.toNat hn]
  simp

theorem toIntegralU64_formatNatDec (n : UInt64) :
    toIntegralU64 (formatNatDec n.toNat) 10 = some n := by
  unfold toIntegralU64
  have hn : n.toNat ≤ 2 ^ 64 - 1 := by have := n.toNat_lt; omega
  rw [toIntegralUnsigned_formatNatDec (2 ^ 64 - 1) n.toNat hn]
  simp

theorem formatNatDecAux_all_digits (n : Nat) :
    ∀ c ∈ formatNatDecAux n, 48 ≤ c.toNat ∧ c.toNat ≤ 57 := by
  unfold formatNatDecAux
  split
  · rename_i hlt
    intro c hc
    simp only [List.mem_singleton] at hc
    subst hc
    simp [UInt8.toNat_ofNat']; omega
  · rename_i hge
    intro c hc
    simp only [List.mem_append, List.mem_singleton] at hc
    rcases hc with hc | rfl
    · exact formatNatDecAux_all_digits (n / 10) c hc
    · have := Nat.mod_lt n (by decide : 0 < 10)
      simp [UInt8.toNat_ofNat']; omega
termination_by n
decreasing_by omega

theorem formatNatDec_no_colon (n : Nat) : ∀ c ∈ formatNatDec n, c ≠ 0x3a := by
  intro c hc heq
  have h := formatNatDecAux_all_digits n c hc
  subst heq
  simp at h

private theorem findLastByteAux_none_of_not_mem (target : UInt8) (idx : Nat) (best : Option Nat)
    (s : List UInt8) (h : ∀ c ∈ s, c ≠ target) :
    findLastByteAux target idx best s = best := by
  induction s generalizing idx best with
  | nil => rfl
  | cons a rest ih =>
    have hne : (a == target) = false := by simp [h a (by simp)]
    simp only [findLastByteAux, hne, Bool.false_eq_true, ite_false]
    exact ih (idx + 1) best (fun c hc => h c (by simp [hc]))

private theorem findLastByteAux_append (target : UInt8) (idx : Nat) (best : Option Nat)
    (xs ys : List UInt8) :
    findLastByteAux target idx best (xs ++ ys) =
      findLastByteAux target (idx + xs.length) (findLastByteAux target idx best xs) ys := by
  induction xs generalizing idx best with
  | nil => simp [findLastByteAux]
  | cons a rest ih =>
    simp only [List.cons_append, findLastByteAux, List.length_cons]
    rw [ih (idx + 1) _]
    congr 1
    omega

theorem findLastByte_of_split (target : UInt8) (xs ys : List UInt8)
    (hy : ∀ c ∈ ys, c ≠ target) :
    findLastByte target (xs ++ target :: ys) = some xs.length := by
  unfold findLastByte
  rw [findLastByteAux_append]
  simp only [Nat.zero_add, findLastByteAux, beq_self_eq_true, ite_true]
  exact findLastByteAux_none_of_not_mem target (xs.length + 1) (some xs.length) ys hy

theorem splitHostPort_ipv4_roundtrip (host : List UInt8) (port initPort : UInt16)
    (hno_colon : ∀ c ∈ host, c ≠ 0x3a)
    (hno_bracket : ¬ (host.length > 0 && host.getD 0 0 == 0x5b && host.getD (host.length - 1) 0 == 0x5d))
    (hport : port ≠ 0) :
    splitHostPort (host ++ [0x3a] ++ formatNatDec port.toNat) initPort = (true, port, host) := by
  unfold splitHostPort
  have hrew : host ++ [0x3a] ++ formatNatDec port.toNat = host ++ 0x3a :: formatNatDec port.toNat := by simp
  rw [hrew, findLastByte_of_split 0x3a host (formatNatDec port.toNat) (formatNatDec_no_colon port.toNat)]
  dsimp only
  have htake : (host ++ 0x3a :: formatNatDec port.toNat).take host.length = host := by simp
  have hdrop : (host ++ 0x3a :: formatNatDec port.toNat).drop (host.length + 1) = formatNatDec port.toNat := by
    have : host ++ 0x3a :: formatNatDec port.toNat = (host ++ [0x3a]) ++ formatNatDec port.toNat := by simp
    rw [this, show host.length + 1 = (host ++ [0x3a]).length by simp, List.drop_left]
  have hmulti : findLastByte 0x3a host = none :=
    findLastByteAux_none_of_not_mem 0x3a 0 none host hno_colon
  rw [htake, hmulti, hdrop]
  simp only [Option.isSome_none, Bool.and_false, Bool.not_false, Bool.or_true, ite_true]
  rw [toIntegralU16_formatNatDec port]
  have hpne : (port != 0) = true := by simp [bne, hport]
  have hstrip : stripOuterBrackets host = host := by
    unfold stripOuterBrackets
    rw [ite_eq_right hno_bracket]
  simp [hpne, hstrip]

theorem splitHostPort_bracketed_ipv6_roundtrip (host : List UInt8) (port initPort : UInt16)
    (hport : port ≠ 0) :
    splitHostPort ([0x5b] ++ host ++ [0x5d, 0x3a] ++ formatNatDec port.toNat) initPort = (true, port, host) := by
  unfold splitHostPort
  let pfx := [0x5b] ++ host ++ [0x5d]
  have hrew : [0x5b] ++ host ++ [0x5d, 0x3a] ++ formatNatDec port.toNat =
      pfx ++ 0x3a :: formatNatDec port.toNat := by simp [pfx]
  rw [hrew, findLastByte_of_split 0x3a pfx (formatNatDec port.toNat) (formatNatDec_no_colon port.toNat)]
  dsimp only
  have htake : (pfx ++ 0x3a :: formatNatDec port.toNat).take pfx.length = pfx := by simp
  have hdrop : (pfx ++ 0x3a :: formatNatDec port.toNat).drop (pfx.length + 1) = formatNatDec port.toNat := by
    have : pfx ++ 0x3a :: formatNatDec port.toNat = (pfx ++ [0x3a]) ++ formatNatDec port.toNat := by simp
    rw [this, show pfx.length + 1 = (pfx ++ [0x3a]).length by simp, List.drop_left]
  have hp0 : (pfx ++ 0x3a :: formatNatDec port.toNat).getD 0 0 = 0x5b := by
    simp [pfx]
  have hpend : (pfx ++ 0x3a :: formatNatDec port.toNat).getD (pfx.length - 1) 0 = 0x5d := by
    have hlt : pfx.length - 1 < pfx.length := by simp [pfx]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]
    have hpfx : pfx = (0x5b :: host) ++ [0x5d] := by simp [pfx]
    rw [hpfx]
    have hl : ((0x5b :: host) ++ [0x5d]).length - 1 = (0x5b :: host).length := by simp
    rw [hl, List.getElem?_append_right (Nat.le_refl _)]
    simp
  rw [hp0, hpend, htake, hdrop]
  simp only [beq_self_eq_true, Bool.and_self, Bool.or_true, Bool.true_or, ite_true]
  rw [toIntegralU16_formatNatDec port]
  have hpne : (port != 0) = true := by simp [bne, hport]
  have hstrip : stripOuterBrackets pfx = host := by
    unfold stripOuterBrackets
    have hlen : pfx.length = host.length + 2 := by simp [pfx]
    have h0 : pfx.getD 0 0 = 0x5b := by simp [pfx]
    have hlast : pfx.getD (pfx.length - 1) 0 = 0x5d := by
      have hpfx : pfx = (0x5b :: host) ++ [0x5d] := by simp [pfx]
      rw [hpfx]
      have hl : ((0x5b :: host) ++ [0x5d]).length - 1 = (0x5b :: host).length := by simp
      simp only [List.getD_eq_getElem?_getD, hl, List.getElem?_append_right (Nat.le_refl _)]
      simp
    rw [h0, hlast, hlen]
    simp [pfx]
  simp [hpne, hstrip]

theorem splitHostPort_port0_invalid (host : List UInt8) (initPort : UInt16)
    (hno_colon : ∀ c ∈ host, c ≠ 0x3a) :
    (splitHostPort (host ++ [0x3a, 0x30]) initPort).1 = false := by
  unfold splitHostPort
  have hrew : host ++ [0x3a, 0x30] = host ++ 0x3a :: [0x30] := by simp
  rw [hrew, findLastByte_of_split 0x3a host [0x30] (by decide)]
  dsimp only
  have htake : (host ++ 0x3a :: [0x30]).take host.length = host := by simp
  have hdrop : (host ++ 0x3a :: [0x30]).drop (host.length + 1) = [0x30] := by
    have : host ++ 0x3a :: [0x30] = (host ++ [0x3a]) ++ [0x30] := by simp
    rw [this, show host.length + 1 = (host ++ [0x3a]).length by simp, List.drop_left]
  have hmulti : findLastByte 0x3a host = none :=
    findLastByteAux_none_of_not_mem 0x3a 0 none host hno_colon
  rw [htake, hmulti, hdrop]
  have h0 : toIntegralU16 [0x30] 10 = some 0 := by decide
  simp [h0]

theorem splitHostPort_bracketed_port0_invalid (host : List UInt8) (initPort : UInt16) :
    (splitHostPort ([0x5b] ++ host ++ [0x5d, 0x3a, 0x30]) initPort).1 = false := by
  unfold splitHostPort
  let pfx := [0x5b] ++ host ++ [0x5d]
  have hrew : [0x5b] ++ host ++ [0x5d, 0x3a, 0x30] = pfx ++ 0x3a :: [0x30] := by simp [pfx]
  rw [hrew, findLastByte_of_split 0x3a pfx [0x30] (by decide)]
  dsimp only
  have hdrop : (pfx ++ 0x3a :: [0x30]).drop (pfx.length + 1) = [0x30] := by
    have : pfx ++ 0x3a :: [0x30] = (pfx ++ [0x3a]) ++ [0x30] := by simp
    rw [this, show pfx.length + 1 = (pfx ++ [0x3a]).length by simp, List.drop_left]
  have hp0 : (pfx ++ 0x3a :: [0x30]).getD 0 0 = 0x5b := by simp [pfx]
  have hpend : (pfx ++ 0x3a :: [0x30]).getD (pfx.length - 1) 0 = 0x5d := by
    have hlt : pfx.length - 1 < pfx.length := by simp [pfx]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]
    have hpfx : pfx = (0x5b :: host) ++ [0x5d] := by simp [pfx]
    rw [hpfx]
    have hl : ((0x5b :: host) ++ [0x5d]).length - 1 = (0x5b :: host).length := by simp
    rw [hl, List.getElem?_append_right (Nat.le_refl _)]
    simp
  rw [hp0, hpend, hdrop]
  have h0 : toIntegralU16 [0x30] 10 = some 0 := by decide
  simp [h0]

theorem parseByteUnits_empty (d : ByteUnit) : parseByteUnits [] d = none := rfl

theorem parseByteUnits_unit_only (c : UInt8) (u : ByteUnit) (d : ByteUnit)
    (h : byteUnitOfSuffix c = some u) : parseByteUnits [c] d = none := by
  simp [parseByteUnits, h, toIntegralU64, toIntegralUnsigned]

private theorem getLast?_append_singleton (xs : List UInt8) (c : UInt8) :
    (xs ++ [c]).getLast? = some c := by
  simp

private theorem dropLast_append_singleton (xs : List UInt8) (c : UInt8) :
    (xs ++ [c]).dropLast = xs := by
  simp

theorem parseByteUnits_exact_scaling (n : Nat) (c : UInt8) (u d : ByteUnit)
    (hsuf : byteUnitOfSuffix c = some u)
    (hbound : n * u.multiplier.toNat ≤ 2 ^ 64 - 1) :
    parseByteUnits (formatNatDec n ++ [c]) d = some (UInt64.ofNat (n * u.multiplier.toNat)) := by
  have hpos : 1 ≤ u.multiplier.toNat := by cases u <;> decide
  have hn_le : n ≤ 2 ^ 64 - 1 := by
    have : n * 1 ≤ n * u.multiplier.toNat := Nat.mul_le_mul_left n hpos
    omega
  unfold parseByteUnits
  rw [getLast?_append_singleton, dropLast_append_singleton]
  simp only [hsuf]
  unfold toIntegralU64
  rw [toIntegralUnsigned_formatNatDec (2 ^ 64 - 1) n hn_le]
  simp only [Option.map_some, UInt64.toNat_ofNat']
  have hmod : n % UInt64.size = n := Nat.mod_eq_of_lt (by show n < 2 ^ 64; omega)
  rw [hmod]
  have hle_div : n ≤ (2 ^ 64 - 1) / u.multiplier.toNat :=
    (Nat.le_div_iff_mul_le (by omega)).mpr hbound
  have hng : ¬ (n > (2 ^ 64 - 1) / u.multiplier.toNat) := by omega
  simp [hng]

theorem parseByteUnits_overflow_rejected (n : Nat) (c : UInt8) (u d : ByteUnit)
    (hsuf : byteUnitOfSuffix c = some u)
    (hov : n * u.multiplier.toNat > 2 ^ 64 - 1) :
    parseByteUnits (formatNatDec n ++ [c]) d = none := by
  have hpos : 0 < u.multiplier.toNat := by cases u <;> decide
  unfold parseByteUnits
  rw [getLast?_append_singleton, dropLast_append_singleton]
  simp only [hsuf]
  cases hp : toIntegralU64 (formatNatDec n) 10 with
  | none => rfl
  | some parsed =>
    dsimp only
    have hn_le : n ≤ 2 ^ 64 - 1 := by
      by_cases hle : n ≤ 2 ^ 64 - 1
      · exact hle
      · exfalso
        have hgt' : n > 2 ^ 64 - 1 := by omega
        unfold toIntegralU64 at hp
        cases hu : toIntegralUnsigned (2 ^ 64 - 1) 10 (formatNatDec n) with
        | none => rw [hu] at hp; cases hp
        | some v =>
          have hv_le := toIntegralUnsigned_bounds (2 ^ 64 - 1) 10 v (formatNatDec n) hu
          have hfull := toIntegralUnsigned_formatNatDec n n (Nat.le_refl n)
          have hmono : ∀ (acc : Nat) (s : List UInt8) (r : Nat),
              parseUnsignedLoop 10 (2 ^ 64 - 1) acc s = some r →
              parseUnsignedLoop 10 n acc s = some r := by
            intro acc s
            induction s generalizing acc with
            | nil => intro r hr; exact hr
            | cons a rest ih =>
              intro r hr
              unfold parseUnsignedLoop at hr ⊢
              cases hd : digitVal a 10 with
              | none => rw [hd] at hr; cases hr
              | some d0 =>
                rw [hd] at hr
                dsimp only at hr ⊢
                split at hr
                · cases hr
                · rename_i hle0
                  have hle1 : ¬ (acc * 10 + d0 > n) := by omega
                  rw [ite_eq_right hle1]
                  exact ih _ r hr
          unfold toIntegralUnsigned at hu hfull
          simp only [show (10 < 2 || 10 > 36) = false by decide, Bool.false_eq_true, ite_false] at hu hfull
          cases hf : formatNatDec n with
          | nil => rw [hf] at hu; cases hu
          | cons a r =>
            rw [hf] at hu hfull
            dsimp only at hu hfull
            have hsame := hmono 0 (a :: r) v hu
            rw [hfull] at hsame
            cases hsame
            omega
    unfold toIntegralU64 at hp
    rw [toIntegralUnsigned_formatNatDec (2 ^ 64 - 1) n hn_le] at hp
    cases hp
    simp only [UInt64.toNat_ofNat']
    have hmod : n % UInt64.size = n := Nat.mod_eq_of_lt (by show n < 2 ^ 64; omega)
    rw [hmod]
    have hgt_div : n > (2 ^ 64 - 1) / u.multiplier.toNat := by
      by_cases hle : n ≤ (2 ^ 64 - 1) / u.multiplier.toNat
      · have h1 := (Nat.le_div_iff_mul_le hpos).mp hle
        omega
      · omega
    simp [hgt_div]

theorem parseByteUnits_divisible (s : List UInt8) (d : ByteUnit) (v : UInt64)
    (h : parseByteUnits s d = some v) :
    let u := match s.getLast?.bind byteUnitOfSuffix with | some u => u | none => d
    v.toNat % u.multiplier.toNat = 0 := by
  unfold parseByteUnits at h
  cases hl : s.getLast? with
  | none => rw [hl] at h; cases h
  | some last =>
    rw [hl] at h
    dsimp only at h
    cases hsuf : byteUnitOfSuffix last with
    | some u =>
      rw [hsuf] at h
      dsimp only at h
      cases hp : toIntegralU64 s.dropLast 10 with
      | none => rw [hp] at h; cases h
      | some parsed =>
        rw [hp] at h
        dsimp only at h
        by_cases hov : parsed.toNat > (2 ^ 64 - 1) / u.multiplier.toNat
        · rw [ite_eq_left hov] at h; cases h
        · rw [ite_eq_right hov] at h; cases h
          simp only [hl, Option.bind_some, hsuf]
          have hpos : 0 < u.multiplier.toNat := by cases u <;> decide
          have hprod_le : parsed.toNat * u.multiplier.toNat ≤ 2 ^ 64 - 1 :=
            (Nat.le_div_iff_mul_le hpos).mp (by omega)
          simp only [UInt64.toNat_ofNat']
          have hmod : (parsed.toNat * u.multiplier.toNat) % UInt64.size =
              parsed.toNat * u.multiplier.toNat :=
            Nat.mod_eq_of_lt (by show parsed.toNat * u.multiplier.toNat < 2 ^ 64; omega)
          rw [hmod, Nat.mul_mod_left]
    | none =>
      rw [hsuf] at h
      dsimp only at h
      cases hp : toIntegralU64 s 10 with
      | none => rw [hp] at h; cases h
      | some parsed =>
        rw [hp] at h
        dsimp only at h
        by_cases hov : parsed.toNat > (2 ^ 64 - 1) / d.multiplier.toNat
        · rw [ite_eq_left hov] at h; cases h
        · rw [ite_eq_right hov] at h; cases h
          simp only [hl, Option.bind_some, hsuf]
          have hpos : 0 < d.multiplier.toNat := by cases d <;> decide
          have hprod_le : parsed.toNat * d.multiplier.toNat ≤ 2 ^ 64 - 1 :=
            (Nat.le_div_iff_mul_le hpos).mp (by omega)
          simp only [UInt64.toNat_ofNat']
          have hmod : (parsed.toNat * d.multiplier.toNat) % UInt64.size =
              parsed.toNat * d.multiplier.toNat :=
            Nat.mod_eq_of_lt (by show parsed.toNat * d.multiplier.toNat < 2 ^ 64; omega)
          rw [hmod, Nat.mul_mod_left]

end StrEncodings
