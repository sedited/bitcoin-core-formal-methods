namespace Num3072

def POW256 : Nat := 2 ^ 256
def MOD3072 : Nat := POW256 ^ 12
def MAX_PRIME_DIFF : Nat := 1103717
def P : Nat := MOD3072 - MAX_PRIME_DIFF

def isOverflow (a : Nat) : Bool :=
  a % MOD3072 ≥ P

def fullReduce (a : Nat) : Nat :=
  (a % MOD3072 + MAX_PRIME_DIFF) % MOD3072

def setToOne : Nat := 1

def fromBytes (bs : List UInt8) : Nat :=
  let rec go (l : List UInt8) (shift : Nat) (acc : Nat) : Nat :=
    match l with
    | [] => acc
    | b :: rest =>
      if shift ≥ 3072 then acc
      else go rest (shift + 8) (acc + (b.toNat <<< shift))
  go bs 0 0

def toBytes (a : Nat) : List UInt8 :=
  let v := a % MOD3072
  (List.range 384).map fun i => UInt8.ofNat ((v >>> (8 * i)) % 256)

def multiply (a b : Nat) : Nat :=
  ((a % MOD3072) * (b % MOD3072)) % P

def square (a : Nat) : Nat :=
  multiply a a

def extGcd (a b : Nat) : Nat × Int × Int :=
  if h : b = 0 then (a, 1, 0)
  else
    have _ : a % b < b := Nat.mod_lt a (Nat.pos_of_ne_zero h)
    let (g, x, y) := extGcd b (a % b)
    (g, y, x - ((a / b : Nat) : Int) * y)
termination_by b

def modInv (a : Nat) : Nat :=
  let r := a % P
  if r == 0 then 0
  else
    let (g, x, _) := extGcd r P
    if g == 1 then
      let m := x % (P : Int)
      let pos := if m < 0 then m + (P : Int) else m
      pos.toNat % P
    else 0

def divide (a b : Nat) : Nat :=
  multiply (a % P) (modInv b)

theorem pow2_le_pow_mul (a b s : Nat) (h : s ≤ a * b) : 2 ^ s ≤ (2 ^ a) ^ b := by
  rw [← Nat.pow_mul]
  exact Nat.pow_le_pow_right Nat.zero_lt_two h

theorem pow2_mul_eq (a b c d : Nat) (h : a * b = c * d) : 2 ^ (a * b) = (2 ^ c) ^ d := by
  rw [← Nat.pow_mul, h]

theorem pow2_22_le_mod3072 : 2 ^ 22 ≤ MOD3072 :=
  pow2_le_pow_mul 256 12 22 (by decide)

theorem mod3072_gt_diff : MAX_PRIME_DIFF + 1 < MOD3072 := by
  unfold MAX_PRIME_DIFF
  have h1 : 1103718 < 2 ^ 22 := by decide
  have h2 := pow2_22_le_mod3072
  omega

theorem P_pos : 0 < P := by
  unfold P
  have := mod3072_gt_diff
  omega

theorem one_lt_P : 1 < P := by
  unfold P
  have := mod3072_gt_diff
  omega

theorem P_lt_mod3072 : P < MOD3072 := by
  unfold P MAX_PRIME_DIFF
  have := mod3072_gt_diff
  unfold MAX_PRIME_DIFF at this
  omega

theorem mod3072_pos : 0 < MOD3072 := by
  have := P_pos
  have := P_lt_mod3072
  omega

theorem mod_mod3072_mod_P (a : Nat) (h : a < P) : a % MOD3072 = a :=
  Nat.mod_eq_of_lt (Nat.lt_trans h P_lt_mod3072)

theorem fullReduce_of_overflow (a : Nat) (hge : P ≤ a) (hlt : a < MOD3072) :
    fullReduce a = a - P := by
  unfold fullReduce
  rw [Nat.mod_eq_of_lt hlt]
  have heq : a + MAX_PRIME_DIFF = MOD3072 + (a - P) := by
    unfold P at hge ⊢
    have := mod3072_gt_diff
    omega
  rw [heq, Nat.add_mod_left]
  have hsub : a - P < MOD3072 := by omega
  exact Nat.mod_eq_of_lt hsub

theorem fullReduce_of_overflow_lt_P (a : Nat) (hge : P ≤ a) (hlt : a < MOD3072) :
    fullReduce a < P := by
  rw [fullReduce_of_overflow a hge hlt]
  unfold P MAX_PRIME_DIFF at hge ⊢
  have h1 : 1103717 * 2 < 2 ^ 22 := by decide
  have h2 := pow2_22_le_mod3072
  omega

theorem multiply_lt_P (a b : Nat) : multiply a b < P :=
  Nat.mod_lt _ P_pos

theorem square_lt_P (a : Nat) : square a < P :=
  multiply_lt_P a a

theorem modInv_lt_P (a : Nat) : modInv a < P := by
  unfold modInv
  dsimp only
  split
  · exact P_pos
  · split
    · exact Nat.mod_lt _ P_pos
    · exact P_pos

theorem divide_lt_P (a b : Nat) : divide a b < P :=
  multiply_lt_P _ _

theorem multiply_comm (a b : Nat) : multiply a b = multiply b a := by
  unfold multiply
  rw [Nat.mul_comm]

theorem multiply_mod_left (a b : Nat) (ha : a < MOD3072) (hb : b < MOD3072) :
    multiply a b = (a * b) % P := by
  unfold multiply
  rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

theorem multiply_assoc (a b c : Nat) : multiply (multiply a b) c = multiply a (multiply b c) := by
  unfold multiply
  have h1 : ((a % MOD3072) * (b % MOD3072)) % P < MOD3072 :=
    Nat.lt_trans (Nat.mod_lt _ P_pos) P_lt_mod3072
  have h2 : ((b % MOD3072) * (c % MOD3072)) % P < MOD3072 :=
    Nat.lt_trans (Nat.mod_lt _ P_pos) P_lt_mod3072
  rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2]
  rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
  rw [Nat.mul_mod (a % MOD3072), Nat.mod_mod, ← Nat.mul_mod]
  rw [Nat.mul_assoc]

theorem multiply_one_right (a : Nat) (ha : a < P) : multiply a setToOne = a := by
  unfold multiply setToOne
  rw [Nat.mod_eq_of_lt (Nat.lt_trans ha P_lt_mod3072),
      Nat.mod_eq_of_lt (Nat.lt_trans one_lt_P P_lt_mod3072),
      Nat.mul_one, Nat.mod_eq_of_lt ha]

theorem multiply_one_left (a : Nat) (ha : a < P) : multiply setToOne a = a := by
  rw [multiply_comm]
  exact multiply_one_right a ha

theorem multiply_zero_right (a : Nat) : multiply a 0 = 0 := by
  unfold multiply
  simp

theorem multiply_zero_left (a : Nat) : multiply 0 a = 0 := by
  unfold multiply
  simp

theorem extGcd_spec (a b : Nat) :
    (extGcd a b).1 = Nat.gcd a b ∧
    (extGcd a b).2.1 * (a : Int) + (extGcd a b).2.2 * (b : Int) = ((extGcd a b).1 : Int) := by
  induction b using Nat.strongRecOn generalizing a with
  | ind b ih =>
    unfold extGcd
    by_cases hb : b = 0
    · simp [hb]
    · simp only [hb, ↓reduceDIte]
      have hlt : a % b < b := Nat.mod_lt a (Nat.pos_of_ne_zero hb)
      have hrec := ih (a % b) hlt b
      have hgcd : Nat.gcd a b = Nat.gcd b (a % b) := by
        rw [Nat.gcd_comm, Nat.gcd_rec, Nat.gcd_comm]
      refine ⟨?_, ?_⟩
      · rw [hgcd]
        exact hrec.1
      · have hbez := hrec.2
        have hdivmod : ((a % b : Nat) : Int) = (a : Int) - ((a / b : Nat) : Int) * (b : Int) := by
          have hdm := Nat.div_add_mod a b
          have h1 : ((b * (a / b) + a % b : Nat) : Int) = (a : Int) := congrArg (fun n : Nat => (n : Int)) hdm
          rw [Int.natCast_add, Int.natCast_mul, Int.mul_comm (b : Int)] at h1
          omega
        have hcalc :
            (extGcd b (a % b)).2.2 * (a : Int) +
              ((extGcd b (a % b)).2.1 - ((a / b : Nat) : Int) * (extGcd b (a % b)).2.2) * (b : Int) =
            (extGcd b (a % b)).2.1 * (b : Int) + (extGcd b (a % b)).2.2 * ((a % b : Nat) : Int) := by
          rw [hdivmod, Int.sub_mul, Int.mul_sub]
          have hcomm : ((a / b : Nat) : Int) * (extGcd b (a % b)).2.2 * (b : Int) =
              (extGcd b (a % b)).2.2 * (((a / b : Nat) : Int) * (b : Int)) := by
            rw [Int.mul_comm ((a / b : Nat) : Int) (extGcd b (a % b)).2.2, Int.mul_assoc]
          rw [hcomm]
          omega
        rw [hcalc]
        exact hbez

theorem modInv_zero : modInv 0 = 0 := by
  unfold modInv
  simp

theorem divide_zero_right (a : Nat) : divide a 0 = 0 := by
  unfold divide
  rw [modInv_zero, multiply_zero_right]

theorem mul_modInv_eq_one (a : Nat) (hgcd : Nat.gcd (a % P) P = 1) :
    (a * modInv a) % P = 1 := by
  have hr_ne : a % P ≠ 0 := by
    intro h0
    rw [h0, Nat.gcd_zero_left] at hgcd
    have := one_lt_P
    omega
  unfold modInv
  dsimp only
  have hbeq : (a % P == 0) = false := by simp [hr_ne]
  rw [hbeq]
  simp only [Bool.false_eq_true, ↓reduceIte]
  have hspec := extGcd_spec (a % P) P
  have hg1 : (extGcd (a % P) P).1 = 1 := by rw [hspec.1, hgcd]
  rw [hg1]
  simp only [beq_self_eq_true, ↓reduceIte]
  let x := (extGcd (a % P) P).2.1
  let y := (extGcd (a % P) P).2.2
  have hbez : x * ((a % P : Nat) : Int) + y * (P : Int) = 1 := by
    have := hspec.2
    rw [hg1] at this
    exact this
  let m := x % (P : Int)
  let pos := if m < 0 then m + (P : Int) else m
  have hPpos : (0 : Int) < (P : Int) := Int.natCast_pos.mpr P_pos
  have hmod_ge : 0 ≤ x % (P : Int) := Int.emod_nonneg x (Int.ne_of_gt hPpos)
  have hmod_lt : x % (P : Int) < (P : Int) := Int.emod_lt_of_pos x hPpos
  have hpos_eq : pos = x % (P : Int) := by
    dsimp [pos, m]
    split
    · omega
    · rfl
  have htoNat : ((pos.toNat % P : Nat) : Int) = pos := by
    rw [hpos_eq]
    have hltNat : (x % (P : Int)).toNat < P := by omega
    rw [Nat.mod_eq_of_lt hltNat]
    omega
  have hint : (((a % P : Nat) : Int) * ((pos.toNat % P : Nat) : Int)) % (P : Int) = 1 := by
    rw [htoNat, hpos_eq]
    rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod, Int.mul_comm]
    have hbez2 : x * ((a % P : Nat) : Int) = 1 + (-y) * (P : Int) := by
      have hneg : (-y) * (P : Int) = -(y * (P : Int)) := Int.neg_mul y (P : Int)
      omega
    rw [hbez2, Int.add_mul_emod_self_right]
    have h1lt : (1 : Int) < (P : Int) := by
      have := one_lt_P
      omega
    exact Int.emod_eq_of_lt (by omega) h1lt
  have hnat : ((a % P) * (pos.toNat % P)) % P = 1 := by
    have hcast : ((((a % P) * (pos.toNat % P)) % P : Nat) : Int) = 1 := by
      rw [Int.natCast_emod, Int.natCast_mul]
      exact hint
    omega
  change (a * (pos.toNat % P)) % P = 1
  rw [Nat.mul_mod, ← hnat, Nat.mul_mod]
  simp

theorem divide_multiply_cancel (a b : Nat) (hb_lt : b < MOD3072) (hb : Nat.gcd (b % P) P = 1) :
    divide (multiply a b) b = (a % MOD3072) % P := by
  unfold divide multiply
  rw [Nat.mod_eq_of_lt hb_lt]
  have h1 : (a % MOD3072 * b) % P % P = (a % MOD3072 * b) % P := Nat.mod_mod _ _
  rw [h1]
  have hlt1 : (a % MOD3072 * b) % P < MOD3072 :=
    Nat.lt_trans (Nat.mod_lt _ P_pos) P_lt_mod3072
  have hlt2 : modInv b < MOD3072 :=
    Nat.lt_trans (modInv_lt_P b) P_lt_mod3072
  rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2]
  rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.mul_assoc]
  rw [Nat.mul_mod (a % MOD3072), mul_modInv_eq_one b hb, Nat.mul_one, Nat.mod_mod]

theorem divide_self_eq_one (a : Nat) (ha : Nat.gcd (a % P) P = 1) :
    divide a a = setToOne := by
  unfold divide multiply setToOne
  have hlt1 : a % P < MOD3072 := Nat.lt_trans (Nat.mod_lt _ P_pos) P_lt_mod3072
  have hlt2 : modInv a < MOD3072 := Nat.lt_trans (modInv_lt_P a) P_lt_mod3072
  rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2]
  rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
  exact mul_modInv_eq_one a ha

theorem gcd_one_mod (m : Nat) (h : 1 < m) : Nat.gcd (1 % m) m = 1 := by
  rw [Nat.mod_eq_of_lt h]
  exact Nat.gcd_one_left m

theorem divide_one_right (a : Nat) : divide a setToOne = a % P := by
  unfold divide setToOne multiply
  have hinv1 : modInv 1 = 1 := by
    have hgcd : Nat.gcd (1 % P) P = 1 := gcd_one_mod P one_lt_P
    have h := mul_modInv_eq_one 1 hgcd
    rw [Nat.one_mul, Nat.mod_eq_of_lt (modInv_lt_P 1)] at h
    exact h
  rw [hinv1]
  have hlt1 : a % P < MOD3072 := Nat.lt_trans (Nat.mod_lt _ P_pos) P_lt_mod3072
  have hlt2 : 1 < MOD3072 := Nat.lt_trans one_lt_P P_lt_mod3072
  rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2, Nat.mul_one, Nat.mod_mod]

theorem toBytes_length (a : Nat) : (toBytes a).length = 384 := by
  unfold toBytes
  simp

theorem pow2_le_mod3072 (s : Nat) (hs : s ≤ 3072) : 2 ^ s ≤ MOD3072 :=
  pow2_le_pow_mul 256 12 s hs

theorem fromBytes_go_le (l : List UInt8) (shift acc : Nat)
    (hacc : acc < 2 ^ shift) (hs : shift ≤ 3072) (hdiv : shift % 8 = 0) :
    fromBytes.go l shift acc < MOD3072 := by
  induction l generalizing shift acc with
  | nil =>
    unfold fromBytes.go
    exact Nat.lt_of_lt_of_le hacc (pow2_le_mod3072 shift hs)
  | cons b rest ih =>
    unfold fromBytes.go
    split
    · exact Nat.lt_of_lt_of_le hacc (pow2_le_mod3072 shift hs)
    · rename_i hlt
      have hs8 : shift + 8 ≤ 3072 := by omega
      have hdiv8 : (shift + 8) % 8 = 0 := by omega
      have hb : b.toNat < 256 := b.toNat_lt
      have hacc' : acc + (b.toNat <<< shift) < 2 ^ (shift + 8) := by
        rw [Nat.shiftLeft_eq, Nat.pow_add]
        have h28 : 2 ^ 8 = 256 := by decide
        rw [h28]
        have hm : b.toNat * 2 ^ shift + 2 ^ shift ≤ 256 * 2 ^ shift := by
          have : (b.toNat + 1) * 2 ^ shift ≤ 256 * 2 ^ shift :=
            Nat.mul_le_mul_right _ (by omega)
          rw [Nat.add_mul, Nat.one_mul] at this
          exact this
        omega
      exact ih (shift + 8) (acc + (b.toNat <<< shift)) hacc' hs8 hdiv8

theorem fromBytes_lt_mod3072 (bs : List UInt8) : fromBytes bs < MOD3072 := by
  unfold fromBytes
  exact fromBytes_go_le bs 0 0 (by omega) (by omega) (by omega)

theorem fromBytes_go_toBytes (v : Nat) (n : Nat) (hn : n ≤ 384) :
    fromBytes.go ((List.range n).map fun i => UInt8.ofNat ((v >>> (8 * i)) % 256)) 0 0 =
    v % 2 ^ (8 * n) := by
  have hgen : ∀ (k start acc : Nat),
      start + k ≤ 384 →
      acc = v % 2 ^ (8 * start) →
      fromBytes.go ((List.range' start k).map fun i => UInt8.ofNat ((v >>> (8 * i)) % 256)) (8 * start) acc =
      v % 2 ^ (8 * (start + k)) := by
    intro k
    induction k with
    | zero =>
      intro start acc _ hacc
      simp [List.range', fromBytes.go, hacc]
    | succ k ih =>
      intro start acc hle hacc
      rw [List.range'_succ, List.map_cons]
      unfold fromBytes.go
      have hnotge : ¬(8 * start ≥ 3072) := by omega
      simp only [hnotge, ↓reduceIte]
      have hstep : 8 * start + 8 = 8 * (start + 1) := by omega
      rw [hstep]
      have hbyte : (UInt8.ofNat ((v >>> (8 * start)) % 256)).toNat = (v / 2 ^ (8 * start)) % 256 := by
        rw [UInt8.toNat_ofNat', Nat.shiftRight_eq_div_pow, Nat.mod_mod]
      have hacc' : acc + ((UInt8.ofNat ((v >>> (8 * start)) % 256)).toNat <<< (8 * start)) =
          v % 2 ^ (8 * (start + 1)) := by
        rw [hacc, hbyte, Nat.shiftLeft_eq]
        have hpow : 2 ^ (8 * (start + 1)) = 2 ^ (8 * start) * 256 := by
          have : 8 * (start + 1) = 8 * start + 8 := by omega
          rw [this, Nat.pow_add]
        rw [hpow, Nat.mod_mul, Nat.mul_comm (v / 2 ^ (8 * start) % 256)]
      have hfin := ih (start + 1) _ (by omega) hacc'
      have hsum : start + 1 + k = start + (k + 1) := by omega
      rw [hsum] at hfin
      exact hfin
  have h0 := hgen n 0 0 (by omega) (by simp [Nat.mod_one])
  rw [List.range_eq_range']
  simpa using h0

theorem fromBytes_toBytes (a : Nat) : fromBytes (toBytes a) = a % MOD3072 := by
  unfold fromBytes toBytes
  rw [fromBytes_go_toBytes (a % MOD3072) 384 (Nat.le_refl 384)]
  have h3072 : 2 ^ (8 * 384) = MOD3072 := pow2_mul_eq 8 384 256 12 (by decide)
  rw [h3072, Nat.mod_mod]

theorem fullReduce_if_overflow_eq_mod (a : Nat) (h : a < MOD3072) :
    (if isOverflow a then fullReduce a else a) = a % P ∧
    (if isOverflow a then fullReduce a else a) < P := by
  unfold isOverflow
  rw [Nat.mod_eq_of_lt h]
  by_cases hge : P ≤ a
  · simp only [hge, decide_true, ↓reduceIte]
    have hsub : fullReduce a = a - P := fullReduce_of_overflow a hge h
    have hltP : fullReduce a < P := fullReduce_of_overflow_lt_P a hge h
    rw [hsub] at hltP ⊢
    refine ⟨?_, hltP⟩
    have hmod : a % P = (a - P) % P := by
      have ha : a = (a - P) + P := by omega
      conv => lhs; rw [ha, Nat.add_mod_right]
    rw [hmod, Nat.mod_eq_of_lt hltP]
  · simp only [hge, decide_false, Bool.false_eq_true, ↓reduceIte]
    have hltP : a < P := by omega
    exact ⟨(Nat.mod_eq_of_lt hltP).symm, hltP⟩

end Num3072
