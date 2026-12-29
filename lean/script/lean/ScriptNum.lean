import Common.Bytes

namespace ScriptNum

def encodePos (n : Nat) : List UInt8 :=
  if h : n = 0 then []
  else
    have : n / 256 < n := Nat.div_lt_self (Nat.pos_of_ne_zero h) (by omega)
    UInt8.ofNat (n % 256) :: encodePos (n / 256)
termination_by n

def appendSign : List UInt8 → Bool → List UInt8
  | [], _ => []
  | [b], neg =>
    if (b &&& 0x80) != 0 then [b, if neg then 0x80 else 0x00]
    else [if neg then b ||| 0x80 else b]
  | b :: c :: r, neg => b :: appendSign (c :: r) neg

def serialize (v : Int) : List UInt8 :=
  if v == 0 then []
  else if v < 0 then appendSign (encodePos v.natAbs) true
  else appendSign (encodePos v.natAbs) false

def setVchPos : List UInt8 → Nat × Bool
  | [] => (0, false)
  | [b] => ((b &&& 0x7f).toNat, (b &&& 0x80) != 0)
  | b :: c :: r =>
    let (m, neg) := setVchPos (c :: r)
    (b.toNat + 256 * m, neg)

def setVch (vch : List UInt8) : Int :=
  let (m, neg) := setVchPos vch
  if neg then -(m : Int) else (m : Int)

def isMinimal : List UInt8 → Bool
  | [] => true
  | [b] => (b &&& 0x7f) != 0
  | [b1, b2] => (b2 &&& 0x7f) != 0 || (b1 &&& 0x80) != 0
  | _ :: b2 :: b3 :: r => isMinimal (b2 :: b3 :: r)

def decode (vch : List UInt8) (fRequireMinimal : Bool) (maxNumSize : Nat := 4) : Option Int :=
  if vch.length > maxNumSize then none
  else if fRequireMinimal && !isMinimal vch then none
  else some (setVch vch)

def int32Min : Int := -2147483648
def int32Max : Int := 2147483647

def getInt (v : Int) : Int :=
  if v > int32Max then int32Max
  else if v < int32Min then int32Min
  else v

def op1Add (vch : List UInt8) (reqMin : Bool) : Option (List UInt8) :=
  (decode vch reqMin 4).map fun n => serialize (n + 1)

def op1Sub (vch : List UInt8) (reqMin : Bool) : Option (List UInt8) :=
  (decode vch reqMin 4).map fun n => serialize (n - 1)

def opNegate (vch : List UInt8) (reqMin : Bool) : Option (List UInt8) :=
  (decode vch reqMin 4).map fun n => serialize (-n)

def opAbs (vch : List UInt8) (reqMin : Bool) : Option (List UInt8) :=
  (decode vch reqMin 4).map fun n => serialize (if n < 0 then -n else n)

def opAdd (vch1 vch2 : List UInt8) (reqMin : Bool) : Option (List UInt8) := do
  let n1 ← decode vch1 reqMin 4
  let n2 ← decode vch2 reqMin 4
  return serialize (n1 + n2)

def opSub (vch1 vch2 : List UInt8) (reqMin : Bool) : Option (List UInt8) := do
  let n1 ← decode vch1 reqMin 4
  let n2 ← decode vch2 reqMin 4
  return serialize (n1 - n2)

theorem encodePos_zero : encodePos 0 = [] := by
  unfold encodePos; simp

theorem encodePos_pos {n : Nat} (hn : n > 0) :
    encodePos n = UInt8.ofNat (n % 256) :: encodePos (n / 256) := by
  conv => lhs; unfold encodePos
  have hne : n ≠ 0 := by omega
  simp [hne]

theorem encodePos_nonempty {n : Nat} (hn : n > 0) : encodePos n ≠ [] := by
  rw [encodePos_pos hn]; simp

theorem leNat_encodePos (n : Nat) : Bytes.leNat (encodePos n) = n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h0 : n = 0
    · subst h0; simp [encodePos_zero, Bytes.leNat]
    · have hn : n > 0 := Nat.pos_of_ne_zero h0
      rw [encodePos_pos hn, Bytes.leNat]
      have hlt : n / 256 < n := Nat.div_lt_self hn (by omega)
      rw [ih (n / 256) hlt]
      have hmod : (UInt8.ofNat (n % 256)).toNat = n % 256 := by
        rw [UInt8.toNat_ofNat']; exact Nat.mod_eq_of_lt (Nat.mod_lt n (by omega))
      rw [hmod]; omega

theorem encodePos_last_ne_zero {n : Nat} (hn : n > 0) :
    ∃ (pfx : List UInt8) (b : UInt8), encodePos n = pfx ++ [b] ∧ b ≠ 0 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [encodePos_pos hn]
    by_cases hd : n / 256 = 0
    · refine ⟨[], UInt8.ofNat (n % 256), ?_, ?_⟩
      · simp [hd, encodePos_zero]
      · intro hzero
        have h1 : (UInt8.ofNat (n % 256)).toNat = 0 := by rw [hzero]; rfl
        rw [UInt8.toNat_ofNat'] at h1
        have h2 : n % 256 < 256 := Nat.mod_lt n (by omega)
        rw [Nat.mod_eq_of_lt h2] at h1
        omega
    · have hdpos : n / 256 > 0 := Nat.pos_of_ne_zero hd
      have hlt : n / 256 < n := Nat.div_lt_self hn (by omega)
      rcases ih (n / 256) hlt hdpos with ⟨pfx, b, heq, hne⟩
      refine ⟨UInt8.ofNat (n % 256) :: pfx, b, ?_, hne⟩
      simp [heq]

theorem uint8_and_7f_toNat (b : UInt8) : (b &&& 0x7f).toNat = b.toNat % 128 := by
  revert b; decide

theorem uint8_and_80_eq_zero (b : UInt8) : ((b &&& 0x80) == 0) = decide (b.toNat < 128) := by
  revert b; decide

theorem uint8_and_80_ne_zero (b : UInt8) : ((b &&& 0x80) != 0) = decide (b.toNat ≥ 128) := by
  revert b; decide

theorem uint8_or_80_and_7f (b : UInt8) (h : b.toNat < 128) :
    ((b ||| 0x80) &&& 0x7f) = b := by
  revert b h; decide

theorem uint8_or_80_and_80 (b : UInt8) :
    ((b ||| 0x80) &&& 0x80) = 0x80 := by
  revert b; decide

theorem uint8_and_7f_and_80 (b : UInt8) : (((b &&& 0x7f) &&& 0x80) != 0) = false := by
  revert b; decide

theorem uint8_reconstruct (b : UInt8) :
    (if (b &&& 0x80) != 0 then (b &&& 0x7f) ||| 0x80 else (b &&& 0x7f)) = b := by
  revert b; decide

theorem appendSign_nonempty {bs : List UInt8} (hne : bs ≠ []) (neg : Bool) :
    appendSign bs neg ≠ [] := by
  cases bs with
  | nil => contradiction
  | cons b r =>
    cases r with
    | nil =>
      simp only [appendSign]
      split <;> simp
    | cons c r' => simp [appendSign]

theorem setVchPos_appendSign (bs : List UInt8) (hne : bs ≠ []) (neg : Bool) :
    setVchPos (appendSign bs neg) = (Bytes.leNat bs, neg) := by
  induction bs with
  | nil => contradiction
  | cons b r ih =>
    cases r with
    | nil =>
      simp only [appendSign, Bytes.leNat, Nat.mul_zero, Nat.add_zero]
      split
      · cases neg <;> simp [setVchPos]
      · next h80 =>
        have hlt : b.toNat < 128 := by
          have := uint8_and_80_ne_zero b
          rw [this] at h80
          simp at h80; omega
        cases neg
        · simp only [Bool.false_eq_true, ↓reduceIte, setVchPos]
          have h1 : (b &&& 0x7f).toNat = b.toNat := by
            rw [uint8_and_7f_toNat]; exact Nat.mod_eq_of_lt hlt
          have h2 : ((b &&& 0x80) != 0) = false := by
            rw [uint8_and_80_ne_zero]; simp; omega
          simp [h1, h2]
        · simp only [↓reduceIte, setVchPos]
          rw [uint8_or_80_and_7f b hlt, uint8_or_80_and_80 b]
          simp
    | cons c r' =>
      have hne' : c :: r' ≠ [] := by simp
      have hne_as : appendSign (c :: r') neg ≠ [] := appendSign_nonempty hne' neg
      obtain ⟨x, xs, hx⟩ := List.exists_cons_of_ne_nil hne_as
      simp only [appendSign, hx, setVchPos]
      have hrec := ih hne'
      rw [hx] at hrec
      rw [hrec]
      simp [Bytes.leNat]

theorem setVch_serialize (v : Int) : setVch (serialize v) = v := by
  by_cases hv : v = 0
  · subst hv; simp [serialize, setVch, setVchPos]
  · have hpos : v.natAbs > 0 := Int.natAbs_pos.mpr hv
    have hne_enc : encodePos v.natAbs ≠ [] := encodePos_nonempty hpos
    unfold serialize setVch
    have hbeq : (v == 0) = false := by simp [hv]
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
    split
    · next hlt =>
      rw [setVchPos_appendSign (encodePos v.natAbs) hne_enc true]
      simp only [↓reduceIte, leNat_encodePos]
      omega
    · next hge =>
      rw [setVchPos_appendSign (encodePos v.natAbs) hne_enc false]
      simp only [Bool.false_eq_true, ↓reduceIte, leNat_encodePos]
      omega

theorem isMinimal_appendSign (bs : List UInt8) (pfx : List UInt8) (last : UInt8)
    (heq : bs = pfx ++ [last]) (hlast : last ≠ 0) (neg : Bool) :
    isMinimal (appendSign bs neg) = true := by
  induction pfx generalizing bs with
  | nil =>
    subst heq
    simp only [List.nil_append, appendSign]
    split
    · next h80 =>
      cases neg <;> simp [isMinimal, h80]
    · next h80 =>
      have hlt : last.toNat < 128 := by
        have := uint8_and_80_ne_zero last
        rw [this] at h80; simp at h80; omega
      have hpos : last.toNat > 0 := by
        have : last.toNat ≠ 0 := fun hz => hlast (UInt8.toNat_inj.mp hz)
        omega
      cases neg
      · simp only [Bool.false_eq_true, ↓reduceIte, isMinimal]
        have h1 : (last &&& 0x7f).toNat = last.toNat := by
          rw [uint8_and_7f_toNat]; exact Nat.mod_eq_of_lt hlt
        have hne : (last &&& 0x7f) ≠ 0 := fun hz => by
          have : (last &&& 0x7f).toNat = 0 := by rw [hz]; rfl
          omega
        simp [bne, hne]
      · simp only [↓reduceIte, isMinimal]
        rw [uint8_or_80_and_7f last hlt]
        simp [bne, hlast]
  | cons a r ih =>
    subst heq
    cases r with
    | nil =>
      simp only [List.cons_append, List.nil_append, appendSign]
      split
      · next h80 =>
        cases neg <;> simp [isMinimal, h80]
      · next h80 =>
        have hlt : last.toNat < 128 := by
          have := uint8_and_80_ne_zero last
          rw [this] at h80; simp at h80; omega
        have hpos : last.toNat > 0 := by
          have : last.toNat ≠ 0 := fun hz => hlast (UInt8.toNat_inj.mp hz)
          omega
        cases neg
        · simp only [Bool.false_eq_true, ↓reduceIte, isMinimal]
          have h1 : (last &&& 0x7f).toNat = last.toNat := by
            rw [uint8_and_7f_toNat]; exact Nat.mod_eq_of_lt hlt
          have hne : (last &&& 0x7f) ≠ 0 := fun hz => by
            have : (last &&& 0x7f).toNat = 0 := by rw [hz]; rfl
            omega
          simp [bne, hne]
        · simp only [↓reduceIte, isMinimal]
          rw [uint8_or_80_and_7f last hlt]
          simp [bne, hlast]
    | cons a2 r' =>
      have hne_tail : a2 :: (r' ++ [last]) ≠ [] := by simp
      have hne_as : appendSign (a2 :: (r' ++ [last])) neg ≠ [] := appendSign_nonempty hne_tail neg
      obtain ⟨x, xs, hx⟩ := List.exists_cons_of_ne_nil hne_as
      cases xs with
      | nil =>
        exfalso
        cases r' with
        | nil =>
          simp only [List.nil_append, appendSign] at hx
          split at hx <;> simp at hx
        | cons a3 r'' =>
          have hne2 : appendSign (a3 :: (r'' ++ [last])) neg ≠ [] := appendSign_nonempty (by simp) neg
          simp only [List.cons_append, appendSign] at hx
          injection hx with _ htail
          exact hne2 htail
      | cons y ys =>
        simp only [List.cons_append, appendSign] at hx ⊢
        rw [hx, isMinimal]
        have hrec := ih (a2 :: r' ++ [last]) rfl
        rw [List.cons_append] at hrec
        rw [hx] at hrec
        exact hrec

theorem serialize_isMinimal (v : Int) : isMinimal (serialize v) = true := by
  unfold serialize
  split
  · simp [isMinimal]
  · next hne =>
    have hvne : v ≠ 0 := by simpa using hne
    have hpos : v.natAbs > 0 := Int.natAbs_pos.mpr hvne
    rcases encodePos_last_ne_zero hpos with ⟨pfx, last, heq, hlast⟩
    split
    · exact isMinimal_appendSign (encodePos v.natAbs) pfx last heq hlast true
    · exact isMinimal_appendSign (encodePos v.natAbs) pfx last heq hlast false

theorem encodePos_length_le (n k : Nat) (h : n < 256 ^ k) : (encodePos n).length ≤ k := by
  induction k generalizing n with
  | zero =>
    have hn : n = 0 := by simpa using h
    subst hn; simp [encodePos_zero]
  | succ k ih =>
    by_cases h0 : n = 0
    · subst h0; simp [encodePos_zero]
    · have hn : n > 0 := Nat.pos_of_ne_zero h0
      rw [encodePos_pos hn, List.length_cons]
      have hdiv : n / 256 < 256 ^ k := by
        rw [Nat.pow_succ] at h
        exact Nat.div_lt_of_lt_mul (by omega)
      have := ih (n / 256) hdiv
      omega

theorem appendSign_length_add1 (bs : List UInt8) (neg : Bool) :
    (appendSign bs neg).length ≤ bs.length + 1 := by
  induction bs with
  | nil => simp [appendSign]
  | cons b r ih =>
    cases r with
    | nil => simp only [appendSign]; split <;> simp
    | cons c r' => simp only [appendSign, List.length_cons] at ih ⊢; omega

theorem appendSign_length_le (n k : Nat) (hk : k ≥ 1) (hn : n > 0) (hlt : n < 2 ^ (8 * k - 1)) (neg : Bool) :
    (appendSign (encodePos n) neg).length ≤ k := by
  have hpow : 2 ^ (8 * k - 1) = 128 * 256 ^ (k - 1) := by
    have h1 : 8 * k - 1 = 7 + 8 * (k - 1) := by omega
    rw [h1, Nat.pow_add, show 2 ^ 7 = 128 from rfl, show 256 = 2 ^ 8 from rfl, ← Nat.pow_mul]
  rw [hpow] at hlt
  by_cases hsmall : n < 256 ^ (k - 1)
  · have hlen := encodePos_length_le n (k - 1) hsmall
    have := appendSign_length_add1 (encodePos n) neg
    omega
  · have hlen_k : (encodePos n).length ≤ k := encodePos_length_le n k (by
      have : 256 ^ k = 256 * 256 ^ (k - 1) := by
        cases k with
        | zero => omega
        | succ k' => simp [Nat.pow_succ, Nat.mul_comm]
      omega)
    have hlen_gt : (encodePos n).length ≥ k := by
      have hle := Bytes.leNat_lt (encodePos n)
      rw [leNat_encodePos] at hle
      exact Classical.byContradiction fun hlt_k => by
        have hle1 : (encodePos n).length ≤ k - 1 := by omega
        have hp : 2 ^ (8 * (encodePos n).length) ≤ 256 ^ (k - 1) := by
          rw [show 256 = 2 ^ 8 from rfl, ← Nat.pow_mul]
          exact Nat.pow_le_pow_right (by omega) (by omega)
        omega
    have hlen_eq : (encodePos n).length = k := by omega
    rcases encodePos_last_ne_zero hn with ⟨pfx, last, heq, _⟩
    have hlast_lt : last.toNat < 128 := by
      have hle := leNat_encodePos n
      rw [heq, Bytes.leNat_append] at hle
      simp only [Bytes.leNat, Nat.mul_zero, Nat.add_zero] at hle
      have hpfx_len : pfx.length = k - 1 := by
        have := congrArg List.length heq
        simp [hlen_eq] at this
        omega
      rw [hpfx_len, show 2 ^ (8 * (k - 1)) = 256 ^ (k - 1) by
        rw [show 256 = 2 ^ 8 from rfl, ← Nat.pow_mul]] at hle
      have hmul : 256 ^ (k - 1) * last.toNat < 256 ^ (k - 1) * 128 := by omega
      exact Nat.lt_of_mul_lt_mul_left hmul
    have h80 : ((last &&& 0x80) != 0) = false := by
      rw [uint8_and_80_ne_zero]; simp; omega
    have hsame : ∀ (p : List UInt8), (appendSign (p ++ [last]) neg).length = (p ++ [last]).length := by
      intro p
      induction p with
      | nil => simp [appendSign, h80]
      | cons a r ih =>
        cases r with
        | nil => simp [appendSign, h80]
        | cons a2 r' =>
          simp only [List.cons_append, appendSign, List.length_cons]
          have := ih
          simp only [List.cons_append, List.length_cons] at this
          omega
    rw [heq, hsame pfx, ← heq, hlen_eq]
    exact Nat.le_refl k

theorem serialize_length_le (v : Int) (k : Nat) (hk : k ≥ 1)
    (hlo : -(2 ^ (8 * k - 1) - 1 : Int) ≤ v) (hhi : v ≤ (2 ^ (8 * k - 1) - 1 : Int)) :
    (serialize v).length ≤ k := by
  unfold serialize
  split
  · simp
  · next hne =>
    have hvne : v ≠ 0 := by simpa using hne
    have hpos : v.natAbs > 0 := Int.natAbs_pos.mpr hvne
    have hcast : ((2 ^ (8 * k - 1) : Nat) : Int) = (2 ^ (8 * k - 1) : Int) := by simp
    have hlt : v.natAbs < 2 ^ (8 * k - 1) := by omega
    split
    · exact appendSign_length_le v.natAbs k hk hpos hlt true
    · exact appendSign_length_le v.natAbs k hk hpos hlt false

theorem serialize_length_4 (v : Int) (hlo : -(2 ^ 31 - 1 : Int) ≤ v) (hhi : v ≤ 2 ^ 31 - 1) :
    (serialize v).length ≤ 4 :=
  serialize_length_le v 4 (by omega) hlo hhi

theorem serialize_length_5 (v : Int) (hlo : -(2 ^ 39 - 1 : Int) ≤ v) (hhi : v ≤ 2 ^ 39 - 1) :
    (serialize v).length ≤ 5 :=
  serialize_length_le v 5 (by omega) hlo hhi

theorem decode_serialize (v : Int) (reqMin : Bool) (k : Nat) (hk : k ≥ 1)
    (hlo : -(2 ^ (8 * k - 1) - 1 : Int) ≤ v) (hhi : v ≤ (2 ^ (8 * k - 1) - 1 : Int)) :
    decode (serialize v) reqMin k = some v := by
  unfold decode
  have hlen := serialize_length_le v k hk hlo hhi
  have hmin := serialize_isMinimal v
  have hset := setVch_serialize v
  simp [Nat.not_lt.mpr hlen, hmin, hset]

theorem decode_serialize_4 (v : Int) (reqMin : Bool)
    (hlo : -(2 ^ 31 - 1 : Int) ≤ v) (hhi : v ≤ 2 ^ 31 - 1) :
    decode (serialize v) reqMin 4 = some v :=
  decode_serialize v reqMin 4 (by omega) hlo hhi

theorem decode_serialize_5 (v : Int) (reqMin : Bool)
    (hlo : -(2 ^ 39 - 1 : Int) ≤ v) (hhi : v ≤ 2 ^ 39 - 1) :
    decode (serialize v) reqMin 5 = some v :=
  decode_serialize v reqMin 5 (by omega) hlo hhi

theorem setVchPos_pos_of_minimal {vch : List UInt8} (hne : vch ≠ []) (hmin : isMinimal vch = true) :
    (setVchPos vch).1 > 0 := by
  induction vch with
  | nil => contradiction
  | cons b1 r ih =>
    cases r with
    | nil =>
      simp only [isMinimal] at hmin
      simp only [setVchPos]
      have hne0 : (b1 &&& 0x7f) ≠ 0 := by simpa [bne] using hmin
      have : (b1 &&& 0x7f).toNat ≠ 0 := fun hz => hne0 (UInt8.toNat_inj.mp hz)
      omega
    | cons b2 r' =>
      cases r' with
      | nil =>
        simp only [isMinimal, Bool.or_eq_true] at hmin
        simp only [setVchPos]
        rcases hmin with h2 | h1
        · have hne0 : (b2 &&& 0x7f) ≠ 0 := by simpa [bne] using h2
          have : (b2 &&& 0x7f).toNat ≠ 0 := fun hz => hne0 (UInt8.toNat_inj.mp hz)
          omega
        · rw [uint8_and_80_ne_zero] at h1
          have : b1.toNat ≥ 128 := by simpa using h1
          omega
      | cons b3 r'' =>
        simp only [isMinimal] at hmin
        have hpos := ih (by simp) hmin
        simp only [setVchPos] at hpos ⊢
        omega

theorem appendSign_encodePos_setVchPos (vch : List UInt8) (hne : vch ≠ []) (hmin : isMinimal vch = true) :
    appendSign (encodePos (setVchPos vch).1) (setVchPos vch).2 = vch := by
  induction vch with
  | nil => contradiction
  | cons b1 r ih =>
    cases r with
    | nil =>
      simp only [isMinimal] at hmin
      simp only [setVchPos]
      let m := (b1 &&& 0x7f).toNat
      have hm_lt : m < 128 := by simp only [m, uint8_and_7f_toNat]; exact Nat.mod_lt _ (by omega)
      have hm_pos : m > 0 := by
        have hne0 : (b1 &&& 0x7f) ≠ 0 := by simpa [bne] using hmin
        have : m ≠ 0 := fun hz => hne0 (UInt8.toNat_inj.mp hz)
        omega
      rw [encodePos_pos hm_pos, show m / 256 = 0 by omega, encodePos_zero]
      have hu : UInt8.ofNat (m % 256) = (b1 &&& 0x7f) := by
        apply UInt8.toNat_inj.mp
        rw [UInt8.toNat_ofNat', Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [hu]
      simp only [appendSign]
      simp only [uint8_and_7f_and_80 b1, Bool.false_eq_true, ↓reduceIte]
      rw [uint8_reconstruct b1]
    | cons b2 r' =>
      cases r' with
      | nil =>
        simp only [isMinimal, Bool.or_eq_true] at hmin
        simp only [setVchPos]
        let m2 := (b2 &&& 0x7f).toNat
        have hm2_lt : m2 < 128 := by simp only [m2, uint8_and_7f_toNat]; exact Nat.mod_lt _ (by omega)
        have hb1_lt := b1.toNat_lt
        by_cases hm2_zero : m2 = 0
        · have hb1_ge : b1.toNat ≥ 128 := by
            rcases hmin with h2 | h1
            · exfalso
              have hne0 : (b2 &&& 0x7f) ≠ 0 := by simpa [bne] using h2
              exact hne0 (UInt8.toNat_inj.mp hm2_zero)
            · rw [uint8_and_80_ne_zero] at h1; simpa using h1
          have hm_pos : b1.toNat + 256 * m2 > 0 := by omega
          change appendSign (encodePos (b1.toNat + 256 * m2)) ((b2 &&& 0x80) != 0) = [b1, b2]
          rw [hm2_zero, Nat.mul_zero, Nat.add_zero]
          rw [encodePos_pos (by omega), show b1.toNat / 256 = 0 by omega, encodePos_zero]
          have hu : UInt8.ofNat (b1.toNat % 256) = b1 := by
            apply UInt8.toNat_inj.mp
            rw [UInt8.toNat_ofNat', Nat.mod_eq_of_lt hb1_lt, Nat.mod_eq_of_lt hb1_lt]
          rw [hu, appendSign]
          have hb1_80 : ((b1 &&& 0x80) != 0) = true := by
            rw [uint8_and_80_ne_zero]; simp; omega
          simp only [hb1_80, ↓reduceIte]
          have hb2_eq : (if (b2 &&& 0x80) != 0 then (0x80 : UInt8) else 0x00) = b2 := by
            have h0 : (b2 &&& 0x7f) = 0 := UInt8.toNat_inj.mp hm2_zero
            have hr := uint8_reconstruct b2
            rw [h0] at hr
            simpa using hr
          rw [hb2_eq]
        · have hm2_pos : m2 > 0 := Nat.pos_of_ne_zero hm2_zero
          have hm_pos : b1.toNat + 256 * m2 > 0 := by omega
          change appendSign (encodePos (b1.toNat + 256 * m2)) ((b2 &&& 0x80) != 0) = [b1, b2]
          rw [encodePos_pos hm_pos]
          have hmod1 : (b1.toNat + 256 * m2) % 256 = b1.toNat := by omega
          have hdiv1 : (b1.toNat + 256 * m2) / 256 = m2 := by omega
          rw [hmod1, hdiv1, encodePos_pos hm2_pos, show m2 / 256 = 0 by omega, encodePos_zero]
          have hu1 : UInt8.ofNat b1.toNat = b1 := UInt8.ofNat_toNat
          have hu2 : UInt8.ofNat (m2 % 256) = (b2 &&& 0x7f) := by
            apply UInt8.toNat_inj.mp
            rw [UInt8.toNat_ofNat', Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
          rw [hu1, hu2, appendSign, appendSign]
          simp only [uint8_and_7f_and_80 b2, Bool.false_eq_true, ↓reduceIte]
          rw [uint8_reconstruct b2]
      | cons b3 r'' =>
        simp only [isMinimal] at hmin
        have hpos_tail := setVchPos_pos_of_minimal (by simp) hmin
        have hih := ih (by simp) hmin
        have hb1_lt := b1.toNat_lt
        have hstep : setVchPos (b1 :: b2 :: b3 :: r'') =
            (b1.toNat + 256 * (setVchPos (b2 :: b3 :: r'')).1, (setVchPos (b2 :: b3 :: r'')).2) := rfl
        rw [hstep]
        generalize hp : setVchPos (b2 :: b3 :: r'') = p at hpos_tail hih ⊢
        have hm_pos : b1.toNat + 256 * p.1 > 0 := by omega
        rw [encodePos_pos hm_pos]
        have hmod1 : (b1.toNat + 256 * p.1) % 256 = b1.toNat := by omega
        have hdiv1 : (b1.toNat + 256 * p.1) / 256 = p.1 := by omega
        rw [hmod1, hdiv1, UInt8.ofNat_toNat]
        have hne_enc : encodePos p.1 ≠ [] := encodePos_nonempty hpos_tail
        obtain ⟨x, xs, hx⟩ := List.exists_cons_of_ne_nil hne_enc
        rw [hx, appendSign]
        rw [hx] at hih
        rw [hih]

theorem serialize_setVch_of_minimal (vch : List UInt8) (hmin : isMinimal vch = true) :
    serialize (setVch vch) = vch := by
  cases vch with
  | nil => simp [setVch, setVchPos, serialize]
  | cons b r =>
    have hpos := setVchPos_pos_of_minimal (by simp) hmin
    have hrec := appendSign_encodePos_setVchPos (b :: r) (by simp) hmin
    unfold setVch serialize
    generalize hp : setVchPos (b :: r) = p at hpos hrec ⊢
    cases hp2 : p.2
    · simp only [hp2, Bool.false_eq_true, ↓reduceIte]
      have hne0 : ((p.1 : Int) == 0) = false := by simp; omega
      have hnlt : ¬ ((p.1 : Int) < 0) := by omega
      simp only [hne0, Bool.false_eq_true, ↓reduceIte, hnlt, Int.natAbs_natCast]
      simpa [hp2] using hrec
    · simp only [hp2, ↓reduceIte]
      have hne0 : ((-(p.1 : Int)) == 0) = false := by simp; omega
      have hlt : (-(p.1 : Int)) < 0 := by omega
      simp only [hne0, Bool.false_eq_true, ↓reduceIte, hlt, Int.natAbs_neg, Int.natAbs_natCast]
      simpa [hp2] using hrec

theorem serialize_decode_minimal {vch : List UInt8} {maxN : Nat} {v : Int}
    (h : decode vch true maxN = some v) : serialize v = vch := by
  unfold decode at h
  split at h
  · cases h
  · split at h
    · cases h
    · next hmin =>
      cases h
      have hm : isMinimal vch = true := by simpa using hmin
      exact serialize_setVch_of_minimal vch hm

theorem decode_nonminimal_rejected (vch : List UInt8) (maxN : Nat)
    (h : isMinimal vch = false) : decode vch true maxN = none := by
  unfold decode
  split
  · rfl
  · simp [h]

theorem decode_minimal_mono (vch : List UInt8) (maxN : Nat) (v : Int)
    (h : decode vch true maxN = some v) : decode vch false maxN = some v := by
  unfold decode at h ⊢
  split at h
  · cases h
  · split at h
    · cases h
    · simp [*] at h ⊢

theorem int32Min_serialize : serialize int32Min = [0x00, 0x00, 0x00, 0x80, 0x80] := by
  unfold serialize int32Min
  simp only [show ((-2147483648 : Int) == 0) = false by decide,
    show ((-2147483648 : Int) < 0) by decide,
    show (-2147483648 : Int).natAbs = 2147483648 by decide,
    Bool.false_eq_true, ↓reduceIte]
  rw [encodePos_pos (by omega), encodePos_pos (by omega), encodePos_pos (by omega),
    encodePos_pos (by omega), encodePos_zero]
  rfl

theorem int32Min_decode_4_none : decode (serialize int32Min) false 4 = none := by
  rw [int32Min_serialize]; decide

theorem int32Min_decode_5_some : decode (serialize int32Min) true 5 = some int32Min := by
  rw [int32Min_serialize]; decide

theorem int32Max_serialize : serialize int32Max = [0xff, 0xff, 0xff, 0x7f] := by
  unfold serialize int32Max
  simp only [show ((2147483647 : Int) == 0) = false by decide,
    show ¬ ((2147483647 : Int) < 0) by decide,
    show (2147483647 : Int).natAbs = 2147483647 by decide,
    Bool.false_eq_true, ↓reduceIte]
  rw [encodePos_pos (by omega), encodePos_pos (by omega), encodePos_pos (by omega),
    encodePos_pos (by omega), encodePos_zero]
  rfl

theorem int32Max_add1_overflow_4 :
    opAdd (serialize int32Max) (serialize 1) true = some [0x00, 0x00, 0x00, 0x80, 0x00] ∧
    decode [0x00, 0x00, 0x00, 0x80, 0x00] false 4 = none := by
  have h1 : serialize 1 = [0x01] := by
    unfold serialize; simp only [show ((1 : Int) == 0) = false by decide,
      show ¬ ((1 : Int) < 0) by decide, show (1 : Int).natAbs = 1 by decide,
      Bool.false_eq_true, ↓reduceIte]
    rw [encodePos_pos (by omega), encodePos_zero]; rfl
  have h2 : serialize 2147483648 = [0x00, 0x00, 0x00, 0x80, 0x00] := by
    unfold serialize; simp only [show ((2147483648 : Int) == 0) = false by decide,
      show ¬ ((2147483648 : Int) < 0) by decide, show (2147483648 : Int).natAbs = 2147483648 by decide,
      Bool.false_eq_true, ↓reduceIte]
    rw [encodePos_pos (by omega), encodePos_pos (by omega), encodePos_pos (by omega),
      encodePos_pos (by omega), encodePos_zero]; rfl
  refine ⟨?_, by decide⟩
  rw [int32Max_serialize, h1]
  unfold opAdd
  rw [show decode [0xff, 0xff, 0xff, 0x7f] true 4 = some 2147483647 by decide,
    show decode [0x01] true 4 = some 1 by decide]
  simpa using congrArg some h2

theorem opNegate_spec {vch : List UInt8} {reqMin : Bool} {n : Int}
    (h : decode vch reqMin 4 = some n) : opNegate vch reqMin = some (serialize (-n)) := by
  simp [opNegate, h]

theorem opAbs_nonneg {vch out : List UInt8} {reqMin : Bool}
    (h : opAbs vch reqMin = some out) : 0 ≤ setVch out := by
  unfold opAbs at h
  cases hd : decode vch reqMin 4 with
  | none => simp [hd] at h
  | some n =>
    simp [hd] at h
    subst h
    rw [setVch_serialize]
    split <;> omega

theorem opAdd_spec {v1 v2 : List UInt8} {reqMin : Bool} {n1 n2 : Int}
    (h1 : decode v1 reqMin 4 = some n1) (h2 : decode v2 reqMin 4 = some n2) :
    opAdd v1 v2 reqMin = some (serialize (n1 + n2)) := by
  simp [opAdd, h1, h2]

theorem opSub_spec {v1 v2 : List UInt8} {reqMin : Bool} {n1 n2 : Int}
    (h1 : decode v1 reqMin 4 = some n1) (h2 : decode v2 reqMin 4 = some n2) :
    opSub v1 v2 reqMin = some (serialize (n1 - n2)) := by
  simp [opSub, h1, h2]

theorem opNegate_involutive_4 (n : Int) (hlo : -(2 ^ 31 - 1 : Int) ≤ n) (hhi : n ≤ 2 ^ 31 - 1) :
    (opNegate (serialize n) true >>= fun s => opNegate s true) = some (serialize n) := by
  rw [opNegate_spec (decode_serialize_4 n true hlo hhi)]
  simp only [Bind.bind, Option.bind]
  rw [opNegate_spec (decode_serialize_4 (-n) true (by omega) (by omega))]
  rw [Int.neg_neg]

end ScriptNum
