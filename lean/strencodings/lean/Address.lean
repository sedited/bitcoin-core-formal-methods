import Common.Sha256
import ConvertBits
import Hex

namespace StrEncodings

def base58Alphabet : Array UInt8 :=
  "123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz".toUTF8.data

def encodeBase58Digit (d : Nat) : UInt8 :=
  base58Alphabet.getD d 0x31

def decodeBase58Char (c : UInt8) : Option Nat :=
  let n := c.toNat
  if 49 ≤ n && n ≤ 57 then some (n - 49)
  else if 65 ≤ n && n ≤ 72 then some (n - 65 + 9)
  else if 74 ≤ n && n ≤ 78 then some (n - 74 + 17)
  else if 80 ≤ n && n ≤ 90 then some (n - 80 + 22)
  else if 97 ≤ n && n ≤ 107 then some (n - 97 + 33)
  else if 109 ≤ n && n ≤ 122 then some (n - 109 + 44)
  else none

def toBase58Digits (n : Nat) : List Nat :=
  if _h : n = 0 then []
  else toBase58Digits (n / 58) ++ [n % 58]
termination_by n
decreasing_by omega

def toBase256Bytes (n : Nat) : List UInt8 :=
  if _h : n = 0 then []
  else toBase256Bytes (n / 256) ++ [UInt8.ofNat (n % 256)]
termination_by n
decreasing_by omega

def fromBase256Bytes (acc : Nat) : List UInt8 → Nat
  | [] => acc
  | b :: rest => fromBase256Bytes (acc * 256 + b.toNat) rest

def countLeading (target : UInt8) : List UInt8 → Nat × List UInt8
  | [] => (0, [])
  | b :: rest =>
    if b == target then
      let (k, r) := countLeading target rest
      (k + 1, r)
    else
      (0, b :: rest)

def encodeBase58 (input : List UInt8) : List UInt8 :=
  let (zeros, rest) := countLeading 0x00 input
  let val := fromBase256Bytes 0 rest
  let digits := toBase58Digits val
  List.replicate zeros 0x31 ++ digits.map encodeBase58Digit

def decodeBase58DigitsBounded (limit acc : Nat) : List UInt8 → Option Nat
  | [] => some acc
  | c :: rest =>
    match decodeBase58Char c with
    | none => none
    | some d =>
      let next := acc * 58 + d
      if next ≥ limit then none
      else decodeBase58DigitsBounded limit next rest

def decodeBase58 (s : List UInt8) (maxRetLen : Nat) : Option (List UInt8) :=
  if s.contains 0x00 then none
  else
    let s1 := s.dropWhile isSpace
    let (zeros, s2) := countLeading 0x31 s1
    if zeros > maxRetLen then none
    else
      let digits := s2.takeWhile (fun c => !isSpace c)
      let tail := s2.dropWhile (fun c => !isSpace c)
      if !tail.all isSpace then none
      else
        let cap := 256 ^ (maxRetLen - zeros)
        match decodeBase58DigitsBounded cap 0 digits with
        | none => none
        | some val =>
          let bytes := toBase256Bytes val
          if zeros + bytes.length > maxRetLen then none
          else some (List.replicate zeros 0x00 ++ bytes)

def encodeBase58Check (payload : List UInt8) : List UInt8 :=
  let chk := (Sha256.hash256 payload).take 4
  encodeBase58 (payload ++ chk)

def decodeBase58Check (s : List UInt8) (maxRetLen : Nat) : Option (List UInt8) :=
  match decodeBase58 s (maxRetLen + 4) with
  | none => none
  | some raw =>
    if raw.length < 4 then none
    else
      let payload := raw.take (raw.length - 4)
      let chk := raw.drop (raw.length - 4)
      if (Sha256.hash256 payload).take 4 == chk then some payload
      else none

def encodeP2PKH (hash20 : List UInt8) : List UInt8 :=
  encodeBase58Check (0x00 :: hash20)

def toLowerByte (c : UInt8) : UInt8 :=
  if 65 ≤ c.toNat && c.toNat ≤ 90 then UInt8.ofNat (c.toNat + 32) else c

def bech32Rev (c : UInt8) : Option Nat :=
  let n := c.toNat
  if n == 48 then some 15
  else if n == 50 then some 10
  else if n == 51 then some 17
  else if n == 52 then some 21
  else if n == 53 then some 20
  else if n == 54 then some 26
  else if n == 55 then some 30
  else if n == 56 then some 7
  else if n == 57 then some 5
  else if n == 65 || n == 97 then some 29
  else if n == 67 || n == 99 then some 24
  else if n == 68 || n == 100 then some 13
  else if n == 69 || n == 101 then some 25
  else if n == 70 || n == 102 then some 9
  else if n == 71 || n == 103 then some 8
  else if n == 72 || n == 104 then some 23
  else if n == 74 || n == 106 then some 18
  else if n == 75 || n == 107 then some 22
  else if n == 76 || n == 108 then some 31
  else if n == 77 || n == 109 then some 27
  else if n == 78 || n == 110 then some 19
  else if n == 80 || n == 112 then some 1
  else if n == 81 || n == 113 then some 0
  else if n == 82 || n == 114 then some 3
  else if n == 83 || n == 115 then some 16
  else if n == 84 || n == 116 then some 11
  else if n == 85 || n == 117 then some 28
  else if n == 86 || n == 118 then some 12
  else if n == 87 || n == 119 then some 14
  else if n == 88 || n == 120 then some 6
  else if n == 89 || n == 121 then some 4
  else if n == 90 || n == 122 then some 2
  else none

def bech32PolyModStep (c : UInt32) (v : Nat) : UInt32 :=
  let c0 := c >>> 25
  let c1 := ((c &&& 0x1ffffff) <<< 5) ^^^ UInt32.ofNat v
  let c2 := if (c0 &&& 1) != 0 then c1 ^^^ 0x3b6a57b2 else c1
  let c3 := if (c0 &&& 2) != 0 then c2 ^^^ 0x26508e6d else c2
  let c4 := if (c0 &&& 4) != 0 then c3 ^^^ 0x1ea119fa else c3
  let c5 := if (c0 &&& 8) != 0 then c4 ^^^ 0x3d4233dd else c4
  if (c0 &&& 16) != 0 then c5 ^^^ 0x2a1462b3 else c5

def bech32PolyMod (vs : List Nat) : UInt32 :=
  vs.foldl bech32PolyModStep 1

def bech32CheckChars (s : List UInt8) : Bool :=
  let rec go (hasLower hasUpper : Bool) : List UInt8 → Bool
    | [] => true
    | b :: rest =>
      let n := b.toNat
      if 97 ≤ n && n ≤ 122 then
        if hasUpper then false else go true hasUpper rest
      else if 65 ≤ n && n ≤ 90 then
        if hasLower then false else go hasLower true rest
      else if n < 33 || n > 126 then false
      else go hasLower hasUpper rest
  go false false s

inductive Bech32Encoding where
  | invalid
  | bech32
  | bech32m
  deriving DecidableEq, Repr

def findLastOne (s : List UInt8) : Option Nat :=
  let rec go (idx : Nat) (best : Option Nat) : List UInt8 → Option Nat
    | [] => best
    | b :: rest => go (idx + 1) (if b == 0x31 then some idx else best) rest
  go 0 none s

def bech32Decode (s : List UInt8) : Bech32Encoding × List UInt8 × List Nat :=
  if !bech32CheckChars s || s.length > 90 then (.invalid, [], [])
  else
    match findLastOne s with
    | none => (.invalid, [], [])
    | some pos =>
      if pos == 0 || pos + 6 ≥ s.length then (.invalid, [], [])
      else
        let dataBytes := s.drop (pos + 1)
        match dataBytes.mapM bech32Rev with
        | none => (.invalid, [], [])
        | some vals =>
          let hrp := (s.take pos).map toLowerByte
          let expanded := (hrp.map (fun b => b.toNat / 32)) ++ [0] ++ (hrp.map (fun b => b.toNat % 32)) ++ vals
          let chk := bech32PolyMod expanded
          let enc :=
            if chk == 1 then Bech32Encoding.bech32
            else if chk == 0x2bc830a3 then Bech32Encoding.bech32m
            else Bech32Encoding.invalid
          if enc == .invalid then (.invalid, [], [])
          else (enc, hrp, vals.take (vals.length - 6))

inductive TxDest where
  | invalid
  | nonKey
  | pkHash (h : List UInt8)
  deriving DecidableEq, Repr

def decodeDestination (s : List UInt8) : TxDest :=
  let isBech32 := (s.take 2).map toLowerByte == [0x62, 0x63]
  if !isBech32 then
    match decodeBase58Check s 21 with
    | none => .invalid
    | some data =>
      if data.length == 21 && data.getD 0 0 == 0x00 then
        .pkHash (data.drop 1)
      else if data.length == 21 && data.getD 0 0 == 0x05 then
        .nonKey
      else
        .invalid
  else
    let (enc, hrp, data) := bech32Decode s
    if enc == .invalid || data.isEmpty || hrp != [0x62, 0x63] then
      .invalid
    else
      let ver := data.getD 0 0
      if ver == 0 && enc != .bech32 then .invalid
      else if ver != 0 && enc != .bech32m then .invalid
      else
        match convertBits 5 8 false (data.drop 1) with
        | none => .invalid
        | some prog =>
          if ver == 0 then
            if prog.length == 20 || prog.length == 32 then .nonKey else .invalid
          else if ver == 1 && prog.length == 32 then
            .nonKey
          else if ver == 1 && prog == [0x4e, 0x73] then
            .nonKey
          else if ver > 16 then
            .invalid
          else if prog.length < 2 || prog.length > 40 then
            .invalid
          else
            .nonKey

theorem decodeBase58Char_encodeBase58Digit (d : Nat) (hd : d < 58) :
    decodeBase58Char (encodeBase58Digit d) = some d := by
  have : ∀ k : Fin 58, decodeBase58Char (encodeBase58Digit k.val) = some k.val := by decide
  exact this ⟨d, hd⟩

theorem encodeBase58Digit_not_space (d : Nat) (hd : d < 58) :
    isSpace (encodeBase58Digit d) = false := by
  have : ∀ k : Fin 58, isSpace (encodeBase58Digit k.val) = false := by decide
  exact this ⟨d, hd⟩

theorem encodeBase58Digit_ne_nul (d : Nat) (hd : d < 58) :
    encodeBase58Digit d ≠ 0x00 := by
  have : ∀ k : Fin 58, encodeBase58Digit k.val ≠ 0x00 := by decide
  exact this ⟨d, hd⟩

theorem encodeBase58Digit_ne_one (d : Nat) (hd1 : 0 < d) (hd2 : d < 58) :
    encodeBase58Digit d ≠ 0x31 := by
  have : ∀ k : Fin 58, 0 < k.val → encodeBase58Digit k.val ≠ 0x31 := by decide
  exact this ⟨d, hd2⟩ hd1

theorem decodeBase58_rejects_nul (s : List UInt8) (maxLen : Nat) (h : 0x00 ∈ s) :
    decodeBase58 s maxLen = none := by
  unfold decodeBase58
  have hcon : s.contains 0x00 = true := List.contains_iff_mem.mpr h
  rw [hcon]
  rfl

private theorem toBase58Digits_lt (n : Nat) : ∀ d ∈ toBase58Digits n, d < 58 := by
  unfold toBase58Digits
  split
  · simp
  · intro d hd
    simp only [List.mem_append, List.mem_singleton] at hd
    rcases hd with hd | rfl
    · exact toBase58Digits_lt (n / 58) d hd
    · exact Nat.mod_lt n (by decide)
termination_by n
decreasing_by omega

private theorem toBase58Digits_head_pos (n : Nat) (hn : n > 0) :
    ∃ d rest, toBase58Digits n = d :: rest ∧ 0 < d ∧ d < 58 := by
  unfold toBase58Digits
  have hne : n ≠ 0 := by omega
  rw [dite_eq_right hne]
  by_cases hdiv : n / 58 = 0
  · refine ⟨n % 58, [], ?_, by omega, Nat.mod_lt n (by decide)⟩
    rw [hdiv]
    simp [toBase58Digits]
  · obtain ⟨d, rest, heq, hd1, hd2⟩ := toBase58Digits_head_pos (n / 58) (by omega)
    refine ⟨d, rest ++ [n % 58], ?_, hd1, hd2⟩
    rw [heq]; simp
termination_by n
decreasing_by omega

private theorem decodeBase58DigitsBounded_append (limit acc : Nat) (xs ys : List UInt8) (mid : Nat)
    (h1 : decodeBase58DigitsBounded limit acc xs = some mid) :
    decodeBase58DigitsBounded limit acc (xs ++ ys) = decodeBase58DigitsBounded limit mid ys := by
  induction xs generalizing acc with
  | nil =>
    simp only [decodeBase58DigitsBounded, Option.some.injEq] at h1
    subst h1; rfl
  | cons a rest ih =>
    simp only [List.cons_append, decodeBase58DigitsBounded] at h1 ⊢
    cases hd : decodeBase58Char a with
    | none => rw [hd] at h1; cases h1
    | some d =>
      rw [hd] at h1
      dsimp only at h1 ⊢
      split at h1
      · cases h1
      · rename_i hlt
        rw [ite_eq_right hlt]
        exact ih _ h1

private theorem decodeBase58DigitsBounded_toBase58 (limit n : Nat) (hn : n < limit) :
    decodeBase58DigitsBounded limit 0 ((toBase58Digits n).map encodeBase58Digit) = some n := by
  unfold toBase58Digits
  split
  · rename_i h0; subst h0; rfl
  · rename_i hne
    have hdiv_lt : n / 58 < limit := by omega
    have ih := decodeBase58DigitsBounded_toBase58 limit (n / 58) hdiv_lt
    simp only [List.map_append, List.map_cons, List.map_nil]
    rw [decodeBase58DigitsBounded_append limit 0 _ _ (n / 58) ih]
    have hmod_lt : n % 58 < 58 := Nat.mod_lt n (by decide)
    simp only [decodeBase58DigitsBounded, decodeBase58Char_encodeBase58Digit (n % 58) hmod_lt]
    have heq : n / 58 * 58 + n % 58 = n := by omega
    rw [heq]
    have hng : ¬ (n ≥ limit) := by omega
    simp [hng]
termination_by n
decreasing_by omega

private theorem fromBase256Bytes_lt (acc : Nat) (bs : List UInt8) :
    fromBase256Bytes acc bs < (acc + 1) * 256 ^ bs.length := by
  induction bs generalizing acc with
  | nil => simp [fromBase256Bytes]
  | cons b rest ih =>
    simp only [fromBase256Bytes, List.length_cons, Nat.pow_succ']
    have h1 := ih (acc * 256 + b.toNat)
    have hb : b.toNat < 256 := b.toNat_lt
    have h2 : acc * 256 + b.toNat + 1 ≤ (acc + 1) * 256 := by omega
    have h3 : (acc * 256 + b.toNat + 1) * 256 ^ rest.length ≤ (acc + 1) * 256 * 256 ^ rest.length :=
      Nat.mul_le_mul_right _ h2
    rw [Nat.mul_assoc] at h3
    exact Nat.lt_of_lt_of_le h1 h3

private theorem fromBase256Bytes_append (acc : Nat) (xs ys : List UInt8) :
    fromBase256Bytes acc (xs ++ ys) = fromBase256Bytes (fromBase256Bytes acc xs) ys := by
  induction xs generalizing acc with
  | nil => rfl
  | cons a rest ih => exact ih (acc * 256 + a.toNat)

private theorem split_last_of_ne_nil : ∀ (bs : List UInt8), bs ≠ [] →
    ∃ init last, bs = init ++ [last] ∧ init.length + 1 = bs.length
  | [], h => absurd rfl h
  | [x], _ => ⟨[], x, rfl, rfl⟩
  | x :: y :: rest, _ => by
    obtain ⟨init, last, heq, hlen⟩ := split_last_of_ne_nil (y :: rest) (by simp)
    exact ⟨x :: init, last, by rw [heq]; rfl, by simp [hlen]⟩

private theorem toBase256Bytes_fromBase256_aux (k : Nat) (bs : List UInt8) (hk : bs.length = k)
    (hhead : ∀ b r, bs = b :: r → b ≠ 0x00) :
    toBase256Bytes (fromBase256Bytes 0 bs) = bs := by
  induction k generalizing bs with
  | zero =>
    cases bs with
    | nil => simp [fromBase256Bytes, toBase256Bytes]
    | cons _ _ => simp at hk
  | succ k ih =>
    have hne_bs : bs ≠ [] := by intro h; subst h; simp at hk
    obtain ⟨init, last, hsplit, hlen_init⟩ := split_last_of_ne_nil bs hne_bs
    rw [hsplit, fromBase256Bytes_append]
    simp only [fromBase256Bytes]
    cases init with
    | nil =>
      simp only [List.nil_append, fromBase256Bytes, Nat.zero_mul, Nat.zero_add] at hsplit ⊢
      have hpos : last.toNat ≠ 0 := by
        intro h0
        exact hhead last [] hsplit (UInt8.toNat_inj.mp h0)
      unfold toBase256Bytes
      rw [dite_eq_right hpos]
      have hdiv : last.toNat / 256 = 0 := Nat.div_eq_of_lt last.toNat_lt
      have hmod : UInt8.ofNat (last.toNat % 256) = last := by
        apply UInt8.toNat_inj.mp
        simp
      rw [hdiv, hmod]
      simp [toBase256Bytes]
    | cons a rest =>
      have ha : a ≠ 0x00 := hhead a (rest ++ [last]) (by simpa using hsplit)
      have hih := ih (a :: rest) (by omega) (fun b r h => by cases h; exact ha)
      have hval_pos : fromBase256Bytes 0 (a :: rest) > 0 := by
        have hstep : ∀ (x : Nat) (l : List UInt8), x > 0 → fromBase256Bytes x l > 0 := by
          intro x l
          induction l generalizing x with
          | nil => intro hx; exact hx
          | cons c cs ihc => intro hx; exact ihc (x * 256 + c.toNat) (by omega)
        have ha_pos : a.toNat > 0 := by
          have : a.toNat ≠ 0 := fun h0 => ha (UInt8.toNat_inj.mp h0)
          omega
        simpa [fromBase256Bytes] using hstep a.toNat rest ha_pos
      have hne : fromBase256Bytes 0 (a :: rest) * 256 + last.toNat ≠ 0 := by omega
      unfold toBase256Bytes
      rw [dite_eq_right hne]
      have hdiv : (fromBase256Bytes 0 (a :: rest) * 256 + last.toNat) / 256 = fromBase256Bytes 0 (a :: rest) := by
        rw [Nat.mul_comm _ 256, Nat.mul_add_div (by decide), Nat.div_eq_of_lt last.toNat_lt, Nat.add_zero]
      have hmod : UInt8.ofNat ((fromBase256Bytes 0 (a :: rest) * 256 + last.toNat) % 256) = last := by
        apply UInt8.toNat_inj.mp
        rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt last.toNat_lt]
        simp
      rw [hdiv, hmod, hih]

private theorem toBase256Bytes_fromBase256 (bs : List UInt8)
    (hhead : match bs with | [] => True | b :: _ => b ≠ 0x00) :
    toBase256Bytes (fromBase256Bytes 0 bs) = bs :=
  toBase256Bytes_fromBase256_aux bs.length bs rfl (fun b r h => by subst h; exact hhead)

private theorem countLeading_spec (target : UInt8) (s : List UInt8) :
    let (k, r) := countLeading target s
    s = List.replicate k target ++ r ∧ (match r with | [] => True | b :: _ => b ≠ target) := by
  induction s with
  | nil => simp [countLeading]
  | cons a rest ih =>
    unfold countLeading
    by_cases h : a = target
    · subst h
      simp only [beq_self_eq_true, ite_true]
      rcases hcl : countLeading a rest with ⟨k, r⟩
      rw [hcl] at ih
      dsimp only at ih ⊢
      exact ⟨by rw [ih.1]; simp [List.replicate_succ], ih.2⟩
    · have hne : (a == target) = false := by simp [h]
      simp only [hne, Bool.false_eq_true, ite_false]
      exact ⟨rfl, h⟩

private theorem countLeading_replicate_append (target : UInt8) (k : Nat) (r : List UInt8)
    (hr : match r with | [] => True | b :: _ => b ≠ target) :
    countLeading target (List.replicate k target ++ r) = (k, r) := by
  induction k with
  | zero =>
    cases r with
    | nil => rfl
    | cons a rest =>
      have hne : (a == target) = false := by simp [hr]
      simp [countLeading, hne]
  | succ k ih =>
    simp [List.replicate_succ, countLeading, ih]

theorem decodeBase58_encodeBase58 (bs : List UInt8) (maxLen : Nat) (hlen : bs.length ≤ maxLen) :
    decodeBase58 (encodeBase58 bs) maxLen = some bs := by
  unfold encodeBase58
  have hcl := countLeading_spec 0x00 bs
  rcases hpair : countLeading 0x00 bs with ⟨zeros, rest⟩
  rw [hpair] at hcl
  dsimp only at hcl ⊢
  rcases hcl with ⟨hbs_eq, hrest_head⟩
  let val := fromBase256Bytes 0 rest
  let digits := toBase58Digits val
  let enc := List.replicate zeros 0x31 ++ digits.map encodeBase58Digit
  have hdigits_lt : ∀ d ∈ digits, d < 58 := toBase58Digits_lt val
  have hno_nul : enc.contains 0x00 = false := by
    cases hc : enc.contains 0x00 with
    | false => rfl
    | true =>
      exfalso
      have hmem : (0x00 : UInt8) ∈ enc := List.contains_iff_mem.mp hc
      simp only [enc, List.mem_append, List.mem_replicate, List.mem_map] at hmem
      rcases hmem with ⟨_, h1⟩ | ⟨d, hd, h2⟩
      · revert h1; decide
      · exact encodeBase58Digit_ne_nul d (hdigits_lt d hd) h2
  have hno_space : ∀ c ∈ enc, isSpace c = false := by
    intro c hc
    simp only [enc, List.mem_append, List.mem_replicate, List.mem_map] at hc
    rcases hc with ⟨_, rfl⟩ | ⟨d, hd, rfl⟩
    · decide
    · exact encodeBase58Digit_not_space d (hdigits_lt d hd)
  have hdrop_space : enc.dropWhile isSpace = enc := by
    cases henc : enc with
    | nil => rfl
    | cons a r =>
      have ha : isSpace a = false := hno_space a (by rw [henc]; simp)
      simp [List.dropWhile, ha]
  have hdigits_head_ne_one : match digits.map encodeBase58Digit with | [] => True | c :: _ => c ≠ 0x31 := by
    by_cases hv : val = 0
    · simp [digits, hv, toBase58Digits]
    · obtain ⟨d, ds, hdeq, hd1, hd2⟩ := toBase58Digits_head_pos val (by omega)
      simp only [digits, hdeq, List.map_cons]
      exact encodeBase58Digit_ne_one d hd1 hd2
  have hcl_enc : countLeading 0x31 enc = (zeros, digits.map encodeBase58Digit) :=
    countLeading_replicate_append 0x31 zeros (digits.map encodeBase58Digit) hdigits_head_ne_one
  have hlen_sum : zeros + rest.length = bs.length := by
    have := congrArg List.length hbs_eq
    simp at this
    omega
  have hz_le : zeros ≤ maxLen := by omega
  have hdigits_no_space : ∀ c ∈ digits.map encodeBase58Digit, (!isSpace c) = true := by
    intro c hc
    have hns := hno_space c (by simp [enc, hc])
    simp [hns]
  have htake_all : ∀ (l : List UInt8), (∀ c ∈ l, (!isSpace c) = true) →
      l.takeWhile (fun c => !isSpace c) = l ∧ l.dropWhile (fun c => !isSpace c) = [] := by
    intro l
    induction l with
    | nil => intro _; exact ⟨rfl, rfl⟩
    | cons a r ih =>
      intro ha
      have h1 : (!isSpace a) = true := ha a (by simp)
      have h2 := ih (fun c hc => ha c (by simp [hc]))
      simp only [List.takeWhile, List.dropWhile, h1, h2.1, h2.2, and_self]
  have htd := htake_all (digits.map encodeBase58Digit) hdigits_no_space
  have hval_lt : val < 256 ^ (maxLen - zeros) := by
    have h1 := fromBase256Bytes_lt 0 rest
    simp only [Nat.zero_add, Nat.one_mul] at h1
    have h2 : 256 ^ rest.length ≤ 256 ^ (maxLen - zeros) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hdec := decodeBase58DigitsBounded_toBase58 (256 ^ (maxLen - zeros)) val hval_lt
  have hrt_bytes : toBase256Bytes val = rest := toBase256Bytes_fromBase256 rest hrest_head
  unfold decodeBase58
  show (if enc.contains 0x00 then none else _) = some bs
  rw [hno_nul]
  simp only [Bool.false_eq_true, ite_false]
  rw [hdrop_space, hcl_enc]
  dsimp only
  have hngz : ¬ (zeros > maxLen) := by omega
  rw [ite_eq_right hngz, htd.1, htd.2]
  simp only [List.all_nil, Bool.not_true, Bool.false_eq_true, ite_false]
  rw [hdec]
  dsimp only
  rw [hrt_bytes]
  have hngl : ¬ (zeros + rest.length > maxLen) := by omega
  rw [ite_eq_right hngl, ← hbs_eq]

theorem decodeBase58Check_encodeBase58Check (payload : List UInt8) (maxLen : Nat)
    (hlen : payload.length ≤ maxLen) :
    decodeBase58Check (encodeBase58Check payload) maxLen = some payload := by
  unfold encodeBase58Check decodeBase58Check
  have hchk_len : ((Sha256.hash256 payload).take 4).length = 4 := by
    rw [List.length_take]
    have hh : (Sha256.hash256 payload).length = 32 := by
      unfold Sha256.hash256 Sha256.sha256 Sha256.digest Bytes.be32bytes
      simp
    omega
  have htot_len : (payload ++ (Sha256.hash256 payload).take 4).length ≤ maxLen + 4 := by
    rw [List.length_append, hchk_len]; omega
  rw [decodeBase58_encodeBase58 _ (maxLen + 4) htot_len]
  have hge4 : ¬ ((payload ++ (Sha256.hash256 payload).take 4).length < 4) := by
    rw [List.length_append, hchk_len]; omega
  simp only [hge4, ite_false]
  have hsub : (payload ++ (Sha256.hash256 payload).take 4).length - 4 = payload.length := by
    rw [List.length_append, hchk_len]; omega
  rw [hsub, List.take_left, List.drop_left]
  simp

theorem encodeP2PKH_starts_with_one (h : List UInt8) :
    ∃ rest, encodeP2PKH h = 0x31 :: rest := by
  unfold encodeP2PKH encodeBase58Check encodeBase58
  simp only [List.cons_append, countLeading, beq_self_eq_true, ite_true]
  rcases countLeading 0x00 (h ++ (Sha256.hash256 (0x00 :: h)).take 4) with ⟨k, r⟩
  simp [List.replicate_succ]

theorem decodeDestination_encodeP2PKH (hash20 : List UInt8) (hlen : hash20.length = 20) :
    decodeDestination (encodeP2PKH hash20) = .pkHash hash20 := by
  obtain ⟨rest, h1⟩ := encodeP2PKH_starts_with_one hash20
  unfold decodeDestination
  have hnot_bech32 : ((encodeP2PKH hash20).take 2).map toLowerByte ≠ [0x62, 0x63] := by
    rw [h1]
    intro heq
    cases rest with
    | nil => simp [toLowerByte] at heq
    | cons b bs =>
      simp only [List.take_succ_cons, List.take_zero, List.map_cons, List.cons.injEq] at heq
      have h0 := heq.1
      revert h0; decide
  have hb : (((encodeP2PKH hash20).take 2).map toLowerByte == [0x62, 0x63]) = false := by
    rw [beq_eq_false_iff_ne]
    exact hnot_bech32
  simp only [hb, Bool.not_false, ite_true]
  unfold encodeP2PKH
  rw [decodeBase58Check_encodeBase58Check (0x00 :: hash20) 21 (by simp [hlen])]
  simp [hlen]

end StrEncodings
