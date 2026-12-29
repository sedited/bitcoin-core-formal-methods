namespace Bytes

def leNat : List UInt8 → Nat
  | [] => 0
  | b :: r => b.toNat + 256 * leNat r

def le64 (bs : List UInt8) : UInt64 := UInt64.ofNat (leNat bs)

def le32 (bs : List UInt8) : UInt32 := UInt32.ofNat (leNat bs)

def le16bytes (x : UInt16) : List UInt8 :=
  [x.toUInt8, (x >>> 8).toUInt8]

def le32bytes (x : UInt32) : List UInt8 :=
  [x.toUInt8, (x >>> 8).toUInt8, (x >>> 16).toUInt8, (x >>> 24).toUInt8]

def le64bytes (x : UInt64) : List UInt8 :=
  [x.toUInt8, (x >>> 8).toUInt8, (x >>> 16).toUInt8, (x >>> 24).toUInt8,
   (x >>> 32).toUInt8, (x >>> 40).toUInt8, (x >>> 48).toUInt8, (x >>> 56).toUInt8]

def be32bytes (x : UInt32) : List UInt8 :=
  [(x >>> 24).toUInt8, (x >>> 16).toUInt8, (x >>> 8).toUInt8, x.toUInt8]

def be64bytes (n : Nat) : List UInt8 :=
  [UInt8.ofNat (n / 2 ^ 56), UInt8.ofNat (n / 2 ^ 48), UInt8.ofNat (n / 2 ^ 40), UInt8.ofNat (n / 2 ^ 32),
   UInt8.ofNat (n / 2 ^ 24), UInt8.ofNat (n / 2 ^ 16), UInt8.ofNat (n / 2 ^ 8), UInt8.ofNat n]

def iota : Nat → List UInt8
  | 0 => []
  | n + 1 => iota n ++ [UInt8.ofNat n]

def compactSize (n : Nat) : List UInt8 :=
  if n < 253 then [UInt8.ofNat n]
  else if n ≤ 0xffff then 253 :: le16bytes (UInt16.ofNat n)
  else if n ≤ 0xffffffff then 254 :: le32bytes (UInt32.ofNat n)
  else 255 :: le64bytes (UInt64.ofNat n)

def compactSizeLen (n : Nat) : Nat :=
  if n < 253 then 1
  else if n ≤ 0xffff then 3
  else if n ≤ 0xffffffff then 5
  else 9

def serBytes (bs : List UInt8) : List UInt8 :=
  compactSize bs.length ++ bs

def witnessSerializeSize (w : List (List UInt8)) : Nat :=
  compactSizeLen w.length + w.foldl (fun acc elem => acc + compactSizeLen elem.length + elem.length) 0

def scriptPush (data : List UInt8) : List UInt8 :=
  let n := data.length
  if n < 0x4c then UInt8.ofNat n :: data
  else if n ≤ 0xff then 0x4c :: UInt8.ofNat n :: data
  else if n ≤ 0xffff then 0x4d :: le16bytes (UInt16.ofNat n) ++ data
  else 0x4e :: le32bytes (UInt32.ofNat n) ++ data

def castToBool : List UInt8 → Bool
  | [] => false
  | [b] => b != 0 && b != 0x80
  | b :: rest => if b != 0 then true else castToBool rest

theorem castToBool_eq_false_iff (xs : List UInt8) :
    castToBool xs = false ↔
      ∃ n : Nat, xs = List.replicate n (0x00 : UInt8) ∨ xs = List.replicate n (0x00 : UInt8) ++ [0x80] := by
  constructor
  · intro h
    induction xs with
    | nil => exact ⟨0, Or.inl rfl⟩
    | cons b rest ih =>
      cases rest with
      | nil =>
        simp only [castToBool, Bool.and_eq_false_iff, bne_eq_false_iff_eq] at h
        rcases h with rfl | rfl
        · exact ⟨1, Or.inl rfl⟩
        · exact ⟨0, Or.inr rfl⟩
      | cons c cs =>
        simp only [castToBool] at h
        by_cases hb : b = 0
        · subst hb
          simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at h
          rcases ih h with ⟨n, heq | heq⟩
          · exact ⟨n + 1, Or.inl (by rw [heq]; rfl)⟩
          · exact ⟨n + 1, Or.inr (by rw [heq]; rfl)⟩
        · have hbne : (b != 0) = true := bne_iff_ne.mpr hb
          simp only [hbne, ↓reduceIte] at h
          cases h
  · rintro ⟨n, rfl | rfl⟩
    · induction n with
      | zero => rfl
      | succ k ih =>
        cases k with
        | zero => decide
        | succ m =>
          simp only [List.replicate_succ, castToBool, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
          exact ih
    · induction n with
      | zero => decide
      | succ k ih =>
        simp only [List.replicate_succ, List.cons_append]
        cases h : List.replicate k (0x00 : UInt8) ++ [0x80] with
        | nil => simp at h
        | cons x xs =>
          rw [h] at ih
          simp only [castToBool, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
          exact ih

theorem castToBool_eq_true_iff (xs : List UInt8) :
    castToBool xs = true ↔
      ∃ (i : Nat) (hi : i < xs.length), xs[i] ≠ 0x00 ∧ (i + 1 < xs.length ∨ xs[i] ≠ 0x80) := by
  induction xs with
  | nil =>
    simp [castToBool]
  | cons b rest ih =>
    cases rest with
    | nil =>
      constructor
      · intro h
        simp only [castToBool, Bool.and_eq_true, bne_iff_ne] at h
        exact ⟨0, Nat.zero_lt_one, h.1, Or.inr h.2⟩
      · rintro ⟨i, hi, h0, hrest⟩
        have hi0 : i = 0 := by simp at hi; omega
        subst hi0
        simp only [List.length_singleton, List.getElem_cons_zero] at h0 hrest
        rcases hrest with hlt | h80
        · omega
        · simp [castToBool, h0, h80]
    | cons c cs =>
      constructor
      · intro h
        simp only [castToBool] at h
        by_cases hb : b = 0
        · subst hb
          simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at h
          rcases ih.mp h with ⟨i, hi, h0, hrest⟩
          refine ⟨i + 1, Nat.succ_lt_succ hi, by simpa using h0, ?_⟩
          rcases hrest with hlt | h80
          · exact Or.inl (Nat.succ_lt_succ hlt)
          · exact Or.inr (by simpa using h80)
        · exact ⟨0, Nat.zero_lt_succ _, hb, Or.inl (by simp)⟩
      · rintro ⟨i, hi, h0, hrest⟩
        simp only [castToBool]
        by_cases hb : b = 0
        · subst hb
          simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
          cases i with
          | zero => exact absurd rfl h0
          | succ k =>
            apply ih.mpr
            refine ⟨k, Nat.lt_of_succ_lt_succ hi, by simpa using h0, ?_⟩
            rcases hrest with hlt | h80
            · exact Or.inl (Nat.lt_of_succ_lt_succ hlt)
            · exact Or.inr (by simpa using h80)
        · have hbne : (b != 0) = true := bne_iff_ne.mpr hb
          simp [hbne]

inductive GetOpRes where
  | ok (op : UInt8) (data : List UInt8) (rest : List UInt8)
  | err (rest : List UInt8)
  deriving DecidableEq, Repr

def getScriptOp : List UInt8 → GetOpRes
  | [] => .err []
  | b :: r =>
    if b ≤ 0x4e then
      if b < 0x4c then
        let n := b.toNat
        if r.length < n then .err r
        else .ok b (r.take n) (r.drop n)
      else if b == 0x4c then
        match r with
        | [] => .err []
        | len :: r' =>
          let n := len.toNat
          if r'.length < n then .err r'
          else .ok b (r'.take n) (r'.drop n)
      else if b == 0x4d then
        match r with
        | b0 :: b1 :: r' =>
          let n := b0.toNat + 256 * b1.toNat
          if r'.length < n then .err r'
          else .ok b (r'.take n) (r'.drop n)
        | _ => .err r
      else
        match r with
        | b0 :: b1 :: b2 :: b3 :: r' =>
          let n := b0.toNat + 256 * b1.toNat + 65536 * b2.toNat + 16777216 * b3.toNat
          if r'.length < n then .err r'
          else .ok b (r'.take n) (r'.drop n)
        | _ => .err r
    else
      .ok b [] r

theorem getScriptOp_rest_lt {s : List UInt8} {op : UInt8} {data rest : List UInt8}
    (h : getScriptOp s = .ok op data rest) : rest.length < s.length := by
  cases s with
  | nil => simp [getScriptOp] at h
  | cons b r =>
    simp only [getScriptOp] at h
    split at h
    · split at h
      · split at h
        · cases h
        · cases h; simp; omega
      · split at h
        · cases r with
          | nil => cases h
          | cons len r' =>
            simp only at h
            split at h
            · cases h
            · cases h; simp; omega
        · split at h
          · cases r with
            | nil => cases h
            | cons b0 r1 =>
              cases r1 with
              | nil => cases h
              | cons b1 r' =>
                simp only at h
                split at h
                · cases h
                · cases h; simp; omega
          · cases r with
            | nil => cases h
            | cons b0 r1 =>
              cases r1 with
              | nil => cases h
              | cons b1 r2 =>
                cases r2 with
                | nil => cases h
                | cons b2 r3 =>
                  cases r3 with
                  | nil => cases h
                  | cons b3 r' =>
                    simp only at h
                    split at h
                    · cases h
                    · cases h; simp; omega
    · cases h; simp

def isOpSuccess (op : UInt8) : Bool :=
  let n := op.toNat
  n == 80 || n == 98 ||
  (126 ≤ n && n ≤ 129) ||
  (131 ≤ n && n ≤ 134) ||
  (137 ≤ n && n ≤ 138) ||
  (141 ≤ n && n ≤ 142) ||
  (149 ≤ n && n ≤ 153) ||
  (187 ≤ n && n ≤ 254)

def checkMinimalPush (data : List UInt8) (op : UInt8) : Bool :=
  match data with
  | [] => op == 0x00
  | [b] =>
    if 1 ≤ b.toNat && b.toNat ≤ 16 then false
    else if b == 0x81 then false
    else op == 0x01
  | _ =>
    let n := data.length
    if n ≤ 75 then op.toNat == n
    else if n ≤ 255 then op == 0x4c
    else if n ≤ 65535 then op == 0x4d
    else true

def isPushOnlyAux (s : List UInt8) : Bool :=
  if s.isEmpty then true
  else
    match h : getScriptOp s with
    | .err _ => false
    | .ok op _ rest =>
      if op > 0x60 then false
      else
        have _ := getScriptOp_rest_lt h
        isPushOnlyAux rest
termination_by s.length

def isPushOnly (s : List UInt8) : Bool := isPushOnlyAux s

def isPayToScriptHash (s : List UInt8) : Bool :=
  s.length == 23 && s.getD 0 0 == 0xa9 && s.getD 1 0 == 0x14 && s.getD 22 0 == 0x87

def isWitnessProgram (s : List UInt8) : Option (Nat × List UInt8) :=
  if s.length < 4 || s.length > 42 then none
  else
    let b0 := s.getD 0 0
    let b1 := s.getD 1 0
    if b0 != 0x00 && (b0 < 0x51 || b0 > 0x60) then none
    else if b1.toNat + 2 != s.length then none
    else
      let ver := if b0 == 0x00 then 0 else b0.toNat - 0x50
      some (ver, s.drop 2)

def isPayToAnchor (ver : Nat) (prog : List UInt8) : Bool :=
  ver == 1 && prog == [0x4e, 0x73]

def stripPrefixLoop (b : List UInt8) (hb : b.length > 0) (s : List UInt8) (acc : Nat) : Nat × List UInt8 :=
  if h : b.length ≤ s.length ∧ s.take b.length == b then
    stripPrefixLoop b hb (s.drop b.length) (acc + 1)
  else
    (acc, s)
termination_by s.length
decreasing_by rw [List.length_drop]; omega

theorem stripPrefixLoop_le (b : List UInt8) (hb : b.length > 0) (s : List UInt8) (acc : Nat) :
    (stripPrefixLoop b hb s acc).2.length ≤ s.length := by
  induction hn : s.length using Nat.strongRecOn generalizing s acc with
  | ind n ih =>
    unfold stripPrefixLoop
    split
    · next h =>
      have hlt : (s.drop b.length).length < n := by rw [List.length_drop]; omega
      have hrec := ih (s.drop b.length).length hlt (s.drop b.length) (acc + 1) rfl
      omega
    · simp [hn]

def findAndDeleteAux (b : List UInt8) (hb : b.length > 0) (s : List UInt8) (nFound : Nat) (out : List UInt8) :
    Nat × List UInt8 :=
  let p := stripPrefixLoop b hb s nFound
  match h : getScriptOp p.2 with
  | .err _ => (p.1, out ++ p.2)
  | .ok _ _ rest =>
    have _ := Nat.lt_of_lt_of_le (getScriptOp_rest_lt h) (stripPrefixLoop_le b hb s nFound)
    let consumed := p.2.take (p.2.length - rest.length)
    findAndDeleteAux b hb rest p.1 (out ++ consumed)
termination_by s.length

def findAndDelete (script : List UInt8) (b : List UInt8) : Nat × List UInt8 :=
  if h : b.length > 0 then
    let (n, res) := findAndDeleteAux b h script 0 []
    if n > 0 then (n, res) else (0, script)
  else
    (0, script)

def lexLt : List UInt8 → List UInt8 → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => if a < b then true else if a > b then false else lexLt as bs

theorem pow8_succ (n : Nat) : 2 ^ (8 * (n + 1)) = 256 * 2 ^ (8 * n) := by
  rw [show 8 * (n + 1) = 8 * n + 8 by omega, Nat.pow_add]
  exact Nat.mul_comm _ _

theorem leNat_append (a b : List UInt8) : leNat (a ++ b) = leNat a + 2 ^ (8 * a.length) * leNat b := by
  induction a with
  | nil => simp [leNat]
  | cons x r ih =>
    simp only [List.cons_append, leNat, ih, List.length_cons, pow8_succ]
    rw [Nat.mul_add, Nat.mul_assoc, Nat.add_assoc]

theorem leNat_lt (a : List UInt8) : leNat a < 2 ^ (8 * a.length) := by
  induction a with
  | nil => simp [leNat]
  | cons x r ih =>
    simp only [leNat, List.length_cons, pow8_succ]
    have := x.toNat_lt
    omega

theorem leNat_replicate_zero (n : Nat) : leNat (List.replicate n 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, leNat, ih]

theorem le64bytes_leNat (x : UInt64) : leNat (le64bytes x) = x.toNat := by
  have h := x.toNat_lt
  simp only [le64bytes, leNat, UInt64.toNat_toUInt8, UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
  simp only [show (8 : UInt64).toNat % 64 = 8 from rfl, show (16 : UInt64).toNat % 64 = 16 from rfl,
    show (24 : UInt64).toNat % 64 = 24 from rfl, show (32 : UInt64).toNat % 64 = 32 from rfl,
    show (40 : UInt64).toNat % 64 = 40 from rfl, show (48 : UInt64).toNat % 64 = 48 from rfl,
    show (56 : UInt64).toNat % 64 = 56 from rfl]
  simp only [Nat.reducePow] at h ⊢
  omega

theorem le64_le64bytes (x : UInt64) : le64 (le64bytes x) = x := by
  unfold le64
  rw [le64bytes_leNat]
  exact UInt64.ofNat_toNat

theorem le32bytes_leNat (x : UInt32) : leNat (le32bytes x) = x.toNat := by
  have h := x.toNat_lt
  simp only [le32bytes, leNat, UInt32.toNat_toUInt8, UInt32.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
  simp only [show (8 : UInt32).toNat % 32 = 8 from rfl, show (16 : UInt32).toNat % 32 = 16 from rfl,
    show (24 : UInt32).toNat % 32 = 24 from rfl]
  simp only [Nat.reducePow] at h ⊢
  omega

theorem toNat_le64 (bs : List UInt8) (h : bs.length ≤ 8) : (le64 bs).toNat = leNat bs := by
  unfold le64
  rw [UInt64.toNat_ofNat']
  apply Nat.mod_eq_of_lt
  have := leNat_lt bs
  have : 2 ^ (8 * bs.length) ≤ 2 ^ 64 := Nat.pow_le_pow_right (by omega) (by omega)
  omega

theorem or_shift_eq_add (a b k : Nat) (h : a < 2 ^ k) : a ||| (b * 2 ^ k) = a + 2 ^ k * b := by
  rw [Nat.or_comm, Nat.mul_comm, ← Nat.two_pow_add_eq_or_of_lt h, Nat.add_comm]

def zero32 : List UInt8 := List.replicate 32 0

theorem zero32_length : zero32.length = 32 := rfl

theorem compactSize_length (n : Nat) : (compactSize n).length = compactSizeLen n := by
  unfold compactSize compactSizeLen
  split
  · rfl
  · split
    · rfl
    · split
      · rfl
      · rfl

theorem serBytes_length (bs : List UInt8) :
    (serBytes bs).length = compactSizeLen bs.length + bs.length := by
  simp [serBytes, compactSize_length]

theorem le16bytes_le64 (b0 b1 : UInt8) :
    le16bytes (le64 [b0, b1]).toUInt16 = [b0, b1] := by
  have h0 := b0.toNat_lt
  have h1 := b1.toNat_lt
  have hle : (le64 [b0, b1]).toNat = b0.toNat + 256 * b1.toNat := by
    rw [toNat_le64 _ (by simp)]; simp [leNat]
  simp only [le16bytes, List.cons.injEq, and_true]
  constructor <;> apply UInt8.toNat_inj.mp <;>
    simp only [UInt16.toNat_toUInt8, UInt16.toNat_shiftRight, UInt64.toNat_toUInt16,
      hle, Nat.shiftRight_eq_div_pow, show (8 : UInt16).toNat % 16 = 8 from rfl] <;>
    omega

theorem le32bytes_le64 (b0 b1 b2 b3 : UInt8) :
    le32bytes (le64 [b0, b1, b2, b3]).toUInt32 = [b0, b1, b2, b3] := by
  have h0 := b0.toNat_lt
  have h1 := b1.toNat_lt
  have h2 := b2.toNat_lt
  have h3 := b3.toNat_lt
  have hle : (le64 [b0, b1, b2, b3]).toNat =
      b0.toNat + 256 * (b1.toNat + 256 * (b2.toNat + 256 * b3.toNat)) := by
    rw [toNat_le64 _ (by simp)]; simp [leNat]
  simp only [le32bytes, List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> apply UInt8.toNat_inj.mp <;>
    simp only [UInt32.toNat_toUInt8, UInt32.toNat_shiftRight, UInt64.toNat_toUInt32,
      hle, Nat.shiftRight_eq_div_pow,
      show (8 : UInt32).toNat % 32 = 8 from rfl,
      show (16 : UInt32).toNat % 32 = 16 from rfl,
      show (24 : UInt32).toNat % 32 = 24 from rfl] <;>
    omega

theorem le64bytes_le64 (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) :
    le64bytes (le64 [b0, b1, b2, b3, b4, b5, b6, b7]) =
      [b0, b1, b2, b3, b4, b5, b6, b7] := by
  have h0 := b0.toNat_lt
  have h1 := b1.toNat_lt
  have h2 := b2.toNat_lt
  have h3 := b3.toNat_lt
  have h4 := b4.toNat_lt
  have h5 := b5.toNat_lt
  have h6 := b6.toNat_lt
  have h7 := b7.toNat_lt
  have hle : (le64 [b0, b1, b2, b3, b4, b5, b6, b7]).toNat =
      b0.toNat + 256 * (b1.toNat + 256 * (b2.toNat + 256 * (b3.toNat +
      256 * (b4.toNat + 256 * (b5.toNat + 256 * (b6.toNat + 256 * b7.toNat)))))) := by
    rw [toNat_le64 _ (by simp)]; simp [leNat]
  simp only [le64bytes, List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> apply UInt8.toNat_inj.mp <;>
    simp only [UInt64.toNat_toUInt8, UInt64.toNat_shiftRight, hle, Nat.shiftRight_eq_div_pow,
      show (8 : UInt64).toNat % 64 = 8 from rfl,
      show (16 : UInt64).toNat % 64 = 16 from rfl,
      show (24 : UInt64).toNat % 64 = 24 from rfl,
      show (32 : UInt64).toNat % 64 = 32 from rfl,
      show (40 : UInt64).toNat % 64 = 40 from rfl,
      show (48 : UInt64).toNat % 64 = 48 from rfl,
      show (56 : UInt64).toNat % 64 = 56 from rfl] <;>
    omega

theorem le64bytes_le64_list (bs : List UInt8) (h : bs.length = 8) :
    le64bytes (le64 bs) = bs := by
  match bs, h with
  | [b0, b1, b2, b3, b4, b5, b6, b7], _ =>
    exact le64bytes_le64 b0 b1 b2 b3 b4 b5 b6 b7

theorem int64_roundtrip (n : Int) (hlo : -(2 ^ 63 : Int) ≤ n) (hhi : n < (2 ^ 63 : Int)) :
    (Int64.ofInt n).toUInt64.toInt64.toInt = n := by
  rw [Int64.toInt64_toUInt64, Int64.toInt_ofInt]
  change n.bmod (2 ^ 64 : Nat) = n
  simp only [Int.bmod]
  split <;> omega

end Bytes

namespace Common

def ceilLog2Aux : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, n =>
    if n ≤ 1 then 0
    else 1 + ceilLog2Aux fuel ((n + 1) / 2)

def ceilLog2 (n : Nat) : Nat :=
  ceilLog2Aux n n

theorem ceilLog2Aux_eq : ∀ fuel1 fuel2 n, n ≤ fuel1 → n ≤ fuel2 →
    ceilLog2Aux fuel1 n = ceilLog2Aux fuel2 n
  | 0, fuel2, n, h1, _ => by
    have hn : n = 0 := by omega
    subst hn
    cases fuel2 <;> simp [ceilLog2Aux]
  | fuel1 + 1, 0, n, _, h2 => by
    have hn : n = 0 := by omega
    subst hn
    simp [ceilLog2Aux]
  | fuel1 + 1, fuel2 + 1, n, h1, h2 => by
    unfold ceilLog2Aux
    by_cases hle : n ≤ 1
    · simp [hle]
    · simp only [hle, ↓reduceIte]
      have hrec := ceilLog2Aux_eq fuel1 fuel2 ((n + 1) / 2) (by omega) (by omega)
      omega

theorem ceilLog2_le_one {n : Nat} (h : n ≤ 1) : ceilLog2 n = 0 := by
  unfold ceilLog2
  cases n with
  | zero => rfl
  | succ k =>
    have hk : k = 0 := by omega
    subst hk; rfl

theorem ceilLog2_gt_one {n : Nat} (h : 2 ≤ n) :
    ceilLog2 n = 1 + ceilLog2 ((n + 1) / 2) := by
  unfold ceilLog2
  cases n with
  | zero => omega
  | succ k =>
    have hnot : ¬ (k + 1 ≤ 1) := by omega
    have hstep : ceilLog2Aux (k + 1) (k + 1) = 1 + ceilLog2Aux k ((k + 1 + 1) / 2) := by
      rw [ceilLog2Aux]; simp [hnot]
    have heq := ceilLog2Aux_eq k ((k + 1 + 1) / 2) ((k + 1 + 1) / 2) (by omega) (Nat.le_refl _)
    omega

theorem ceilLog2_mono : ∀ {m n : Nat}, m ≤ n → ceilLog2 m ≤ ceilLog2 n := by
  intro m n
  refine Nat.strongRecOn (motive := fun k => ∀ m, m ≤ k → ceilLog2 m ≤ ceilLog2 k) n ?_ m
  intro k ih m hle
  by_cases hm : m ≤ 1
  · rw [ceilLog2_le_one hm]; exact Nat.zero_le _
  · have hm2 : 2 ≤ m := by omega
    have hk2 : 2 ≤ k := by omega
    rw [ceilLog2_gt_one hm2, ceilLog2_gt_one hk2]
    have hstep := ih ((k + 1) / 2) (by omega) ((m + 1) / 2) (by omega)
    omega

end Common
