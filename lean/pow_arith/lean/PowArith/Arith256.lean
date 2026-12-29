namespace Arith256

def MOD256 : Nat := 2 ^ 256
def MAX256 : Nat := MOD256 - 1

def norm256 (a : Nat) : Nat := a % MOD256

def add256 (a b : Nat) : Nat := (a + b) % MOD256

def sub256 (a b : Nat) : Nat := (a % MOD256 + MOD256 - b % MOD256) % MOD256

def mul256 (a b : Nat) : Nat := (a * b) % MOD256

def div256 (a b : Nat) : Nat :=
  if b % MOD256 == 0 then 0 else (a % MOD256) / (b % MOD256)

def not256 (a : Nat) : Nat := MAX256 - (a % MOD256)

def shl256 (a s : Nat) : Nat :=
  if s ≥ 256 then 0 else ((a % MOD256) <<< s) % MOD256

def shr256 (a s : Nat) : Nat :=
  if s ≥ 256 then 0 else (a % MOD256) >>> s

def bits256 (a : Nat) : Nat :=
  let v := a % MOD256
  if v == 0 then 0 else Nat.log2 v + 1

def ofBytesLE (bs : List UInt8) : Nat :=
  let rec go (l : List UInt8) (shift : Nat) (acc : Nat) : Nat :=
    match l with
    | [] => acc
    | b :: rest =>
      if shift ≥ 256 then acc
      else go rest (shift + 8) (acc + (b.toNat <<< shift))
  go bs 0 0

def toBytesLE (a : Nat) : List UInt8 :=
  let v := a % MOD256
  (List.range 32).map fun i => UInt8.ofNat ((v >>> (8 * i)) % 256)

structure CompactResult where
  val : Nat
  negative : Bool
  overflow : Bool
  deriving Repr, DecidableEq

def setCompact (nCompact : UInt32) : CompactResult :=
  let nSize : Nat := (nCompact >>> 24).toNat
  let nWord0 : Nat := (nCompact &&& 0x007fffff).toNat
  let (val, nWord) :=
    if nSize ≤ 3 then
      let w := nWord0 >>> (8 * (3 - nSize))
      (w, w)
    else
      (shl256 nWord0 (8 * (nSize - 3)), nWord0)
  let negative := (nWord != 0) && ((nCompact &&& 0x00800000) != 0)
  let overflow := (nWord != 0) &&
    ((nSize > 34) || (nWord > 0xff && nSize > 33) || (nWord > 0xffff && nSize > 32))
  { val := val, negative := negative, overflow := overflow }

def getCompact (a : Nat) (fNegative : Bool := false) : UInt32 :=
  let v := a % MOD256
  let nSize0 := (bits256 v + 7) / 8
  let nCompact0 : Nat :=
    if nSize0 ≤ 3 then
      (v % (2 ^ 64)) <<< (8 * (3 - nSize0))
    else
      (shr256 v (8 * (nSize0 - 3))) % (2 ^ 64)
  let (nCompact1, nSize1) :=
    if (nCompact0 &&& 0x00800000) != 0 then
      (nCompact0 >>> 8, nSize0 + 1)
    else
      (nCompact0, nSize0)
  let nCompact2 := nCompact1 ||| (nSize1 <<< 24)
  let nCompact3 :=
    if fNegative && ((nCompact2 &&& 0x007fffff) != 0) then
      nCompact2 ||| 0x00800000
    else
      nCompact2
  UInt32.ofNat nCompact3

def blockProofTarget (bnTarget : Nat) : Nat :=
  add256 (div256 (not256 bnTarget) (add256 bnTarget 1)) 1

def getBitsProof (bits : UInt32) : Nat :=
  let r := setCompact bits
  if r.negative || r.overflow || r.val == 0 then 0
  else blockProofTarget r.val

theorem mod256_pos : 0 < MOD256 := by
  unfold MOD256
  exact Nat.pow_pos (by decide)

theorem pow2_23_lt_max256 : 2 ^ 23 < MAX256 := by
  unfold MAX256 MOD256
  have h1 : 2 ^ 23 + 1 < 2 ^ 24 := by decide
  have h2 : 2 ^ 24 ≤ 2 ^ 256 := Nat.pow_le_pow_right (by decide) (by decide)
  omega

theorem pow2_23_lt_mod256 : 2 ^ 23 < MOD256 := by
  have := pow2_23_lt_max256
  unfold MAX256 at this
  omega

theorem norm256_lt (a : Nat) : norm256 a < MOD256 :=
  Nat.mod_lt a mod256_pos

theorem add256_lt (a b : Nat) : add256 a b < MOD256 :=
  Nat.mod_lt (a + b) mod256_pos

theorem sub256_lt (a b : Nat) : sub256 a b < MOD256 :=
  Nat.mod_lt _ mod256_pos

theorem mul256_lt (a b : Nat) : mul256 a b < MOD256 :=
  Nat.mod_lt (a * b) mod256_pos

theorem div256_lt (a b : Nat) : div256 a b < MOD256 := by
  unfold div256
  split
  · exact mod256_pos
  · exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (Nat.mod_lt a mod256_pos)

theorem not256_lt (a : Nat) : not256 a < MOD256 := by
  unfold not256 MAX256
  have h := mod256_pos
  omega

theorem shl256_lt (a s : Nat) : shl256 a s < MOD256 := by
  unfold shl256
  split
  · exact mod256_pos
  · exact Nat.mod_lt _ mod256_pos

theorem shr256_lt (a s : Nat) : shr256 a s < MOD256 := by
  unfold shr256
  split
  · exact mod256_pos
  · rw [Nat.shiftRight_eq_div_pow]
    exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (Nat.mod_lt a mod256_pos)

theorem add256_comm (a b : Nat) : add256 a b = add256 b a := by
  unfold add256
  rw [Nat.add_comm]

theorem mul256_comm (a b : Nat) : mul256 a b = mul256 b a := by
  unfold mul256
  rw [Nat.mul_comm]

theorem add256_zero (a : Nat) : add256 a 0 = norm256 a := by
  unfold add256 norm256
  simp

theorem mul256_one (a : Nat) : mul256 a 1 = norm256 a := by
  unfold mul256 norm256
  simp

theorem mul256_zero (a : Nat) : mul256 a 0 = 0 := by
  unfold mul256
  simp

theorem not256_involutive (a : Nat) : not256 (not256 a) = norm256 a := by
  unfold not256 norm256 MAX256
  have h1 : a % MOD256 < MOD256 := Nat.mod_lt a mod256_pos
  have h2 : MOD256 - 1 - a % MOD256 < MOD256 := by omega
  rw [Nat.mod_eq_of_lt h2]
  omega

theorem toBytesLE_length (a : Nat) : (toBytesLE a).length = 32 := by
  unfold toBytesLE
  simp

theorem mask_word_le (c : UInt32) : (c &&& 0x007fffff).toNat ≤ 0x007fffff := by
  rw [UInt32.toNat_and]
  exact Nat.and_le_right

theorem setCompact_val_lt (c : UInt32) : (setCompact c).val < MOD256 := by
  unfold setCompact
  dsimp only
  split
  · have h1 := mask_word_le c
    have h2 : (c &&& 0x007fffff).toNat >>> (8 * (3 - (c >>> 24).toNat)) ≤ (c &&& 0x007fffff).toNat := by
      rw [Nat.shiftRight_eq_div_pow]
      exact Nat.div_le_self _ _
    have h3 := pow2_23_lt_mod256
    omega
  · exact shl256_lt _ _

theorem bound_34 : 0xff * 2 ^ 248 < MAX256 := by
  unfold MAX256 MOD256
  have h1 : 2 ^ 256 = 256 * 2 ^ 248 := by
    have : (256 : Nat) = 2 ^ 8 := by decide
    rw [this, ← Nat.pow_add]
  have h2 : 2 ≤ 2 ^ 248 := by
    have : 2 ^ 1 ≤ 2 ^ 248 := Nat.pow_le_pow_right (by decide) (by decide)
    exact this
  omega

theorem bound_33 : 0xffff * 2 ^ 240 < MAX256 := by
  unfold MAX256 MOD256
  have h1 : 2 ^ 256 = 65536 * 2 ^ 240 := by
    have : (65536 : Nat) = 2 ^ 16 := by decide
    rw [this, ← Nat.pow_add]
  have h2 : 2 ≤ 2 ^ 240 := by
    have : 2 ^ 1 ≤ 2 ^ 240 := Nat.pow_le_pow_right (by decide) (by decide)
    exact this
  omega

theorem bound_32 : 0x7fffff * 2 ^ 232 < MAX256 := by
  unfold MAX256 MOD256
  have h1 : 2 ^ 256 = 16777216 * 2 ^ 232 := by
    have : (16777216 : Nat) = 2 ^ 24 := by decide
    rw [this, ← Nat.pow_add]
  have h2 : 2 ≤ 2 ^ 232 := by
    have : 2 ^ 1 ≤ 2 ^ 232 := Nat.pow_le_pow_right (by decide) (by decide)
    exact this
  omega

theorem setCompact_not_overflow_lt_max (c : UInt32) (h : (setCompact c).overflow = false) :
    (setCompact c).val < MAX256 := by
  unfold setCompact at h ⊢
  dsimp only at h ⊢
  have hword := mask_word_le c
  split
  · have hshr : (c &&& 0x007fffff).toNat >>> (8 * (3 - (c >>> 24).toNat)) ≤ (c &&& 0x007fffff).toNat := by
      rw [Nat.shiftRight_eq_div_pow]
      exact Nat.div_le_self _ _
    have hbig := pow2_23_lt_max256
    omega
  · rename_i hgt
    simp only [hgt, ↓reduceIte] at h
    by_cases hw0 : (c &&& 0x007fffff).toNat = 0
    · simp only [hw0, shl256]
      have h0lt : 0 < MAX256 := by have := pow2_23_lt_max256; omega
      split
      · exact h0lt
      · simpa using h0lt
    · have hne : ((c &&& 0x007fffff).toNat != 0) = true := bne_iff_ne.mpr hw0
      rw [hne, Bool.true_and] at h
      simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff,
        decide_eq_false_iff_not, Nat.not_lt] at h
      have hsz34 : (c >>> 24).toNat ≤ 34 := h.1.1
      have h33 : (c &&& 0x007fffff).toNat ≤ 0xff ∨ (c >>> 24).toNat ≤ 33 := h.1.2
      have h32 : (c &&& 0x007fffff).toNat ≤ 0xffff ∨ (c >>> 24).toNat ≤ 32 := h.2
      unfold shl256
      have hshift : ¬(8 * ((c >>> 24).toNat - 3) ≥ 256) := by omega
      simp only [hshift, ↓reduceIte]
      have hwmod : (c &&& 0x007fffff).toNat % MOD256 = (c &&& 0x007fffff).toNat := by
        apply Nat.mod_eq_of_lt
        have := pow2_23_lt_mod256
        omega
      rw [hwmod, Nat.shiftLeft_eq]
      have hbound : (c &&& 0x007fffff).toNat * 2 ^ (8 * ((c >>> 24).toNat - 3)) < MAX256 := by
        by_cases hs34 : (c >>> 24).toNat = 34
        · have hwff : (c &&& 0x007fffff).toNat ≤ 0xff := by omega
          rw [hs34]
          exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right (2 ^ 248) hwff) bound_34
        · by_cases hs33 : (c >>> 24).toNat = 33
          · have hwffff : (c &&& 0x007fffff).toNat ≤ 0xffff := by omega
            rw [hs33]
            exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right (2 ^ 240) hwffff) bound_33
          · have hs32 : (c >>> 24).toNat ≤ 32 := by omega
            have hpow : 2 ^ (8 * ((c >>> 24).toNat - 3)) ≤ 2 ^ 232 :=
              Nat.pow_le_pow_right (by decide) (by omega)
            exact Nat.lt_of_le_of_lt (Nat.mul_le_mul hword hpow) bound_32
      have hltmod : (c &&& 0x007fffff).toNat * 2 ^ (8 * ((c >>> 24).toNat - 3)) < MOD256 := by
        unfold MAX256 at hbound
        omega
      rw [Nat.mod_eq_of_lt hltmod]
      exact hbound

theorem setCompact_zero : setCompact 0 = { val := 0, negative := false, overflow := false } := by
  decide

theorem getCompact_zero (fNeg : Bool) : getCompact 0 fNeg = 0 := by
  cases fNeg <;> decide

theorem blockProofTarget_eq_div_pos (t : Nat) (hpos : 0 < t) (ht : t < MAX256) :
    blockProofTarget t = MOD256 / (t + 1) := by
  unfold blockProofTarget add256 div256 not256
  have htmod : t < MOD256 := by unfold MAX256 at ht; omega
  have ht1 : t + 1 < MOD256 := by unfold MAX256 at ht; omega
  have ht1pos : 0 < t + 1 := Nat.succ_pos t
  simp only [Nat.mod_eq_of_lt htmod, Nat.mod_eq_of_lt ht1]
  have hne : (t + 1 == 0) = false := by simp
  rw [hne]
  simp only [Bool.false_eq_true, ↓reduceIte]
  have hnotlt : MAX256 - t < MOD256 := by unfold MAX256; omega
  rw [Nat.mod_eq_of_lt hnotlt]
  have hdiv : (MAX256 - t) / (t + 1) + 1 = MOD256 / (t + 1) := by
    have hsplit : MOD256 = (MAX256 - t) + (t + 1) := by unfold MAX256 at ht ⊢; omega
    rw [hsplit, Nat.add_div_right _ ht1pos]
  rw [hdiv]
  have hdivlt : MOD256 / (t + 1) < MOD256 := Nat.div_lt_self mod256_pos (by omega)
  exact Nat.mod_eq_of_lt hdivlt

theorem blockProofTarget_pos (t : Nat) (hpos : 0 < t) (ht : t < MAX256) :
    0 < blockProofTarget t := by
  rw [blockProofTarget_eq_div_pos t hpos ht]
  have hle : t + 1 ≤ MOD256 := by unfold MAX256 at ht; omega
  exact Nat.div_pos hle (Nat.succ_pos t)

theorem blockProofTarget_antitone (t1 t2 : Nat)
    (h1 : 0 < t1) (hle : t1 ≤ t2) (h2 : t2 < MAX256) :
    blockProofTarget t2 ≤ blockProofTarget t1 := by
  rw [blockProofTarget_eq_div_pos t1 h1 (by omega),
      blockProofTarget_eq_div_pos t2 (by omega) h2]
  exact Nat.div_le_div_left (by omega) (Nat.succ_pos t1)

theorem getBitsProof_pos (bits : UInt32)
    (hneg : (setCompact bits).negative = false)
    (hovf : (setCompact bits).overflow = false)
    (hnz : (setCompact bits).val ≠ 0) :
    0 < getBitsProof bits := by
  unfold getBitsProof
  have hval : ((setCompact bits).val == 0) = false := by simp [hnz]
  simp only [hneg, hovf, hval, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
  exact blockProofTarget_pos _ (Nat.pos_of_ne_zero hnz) (setCompact_not_overflow_lt_max bits hovf)

theorem getBitsProof_zero_of_invalid (bits : UInt32)
    (h : (setCompact bits).negative = true ∨ (setCompact bits).overflow = true ∨ (setCompact bits).val = 0) :
    getBitsProof bits = 0 := by
  unfold getBitsProof
  rcases h with hneg | hovf | hzero
  · simp [hneg]
  · simp [hovf]
  · simp [hzero]

end Arith256
