import Poly1305

/-!
# Poly1305 Algebraic Specification & Tamper-Sensitivity Proofs

This module establishes the exact algebraic specification of Poly1305 over
$\mathbb{Z} / (2^{130} - 5)\mathbb{Z}$ for `V2Transport.poly1305`:

1. **Exact polynomial evaluation** (`poly1305_eq_polyEval`): proves that the
   iterative Horner loop `poly1305Loop` in `Poly1305.poly1305` computes the exact
   polynomial sum $\sum_{i=0}^{k-1} c_i \cdot r^{k-i} \bmod (2^{130} - 5)$ over
   16-byte chunks with high-bit $2^{8 \cdot \text{len}}$ appended.
2. **Block bounds & padding bit** (`poly1305_block_bound`): proves every block
   $c \in \text{polyBlocks}(\text{msg})$ satisfies $1 \le c < 2^{129} < 2^{130}-5$,
   ruling out zero blocks and trailing-zero length-extension collisions.
3. **Clamped key `r` properties** (`poly1305Clamp_lt_p`, `poly1305Clamp_zero_bits`):
   proves $r < 2^{124} < 2^{130} - 5$ and that RFC 8439 §2.5 clears the top 4 bits
   of bytes 3, 7, 11, 15 and the bottom 2 bits of bytes 4, 8, 12.
4. **Primality of $P = 2^{130} - 5$** (`poly1305P_prime`): proves $P = 2^{130} - 5$
   is prime from scratch via Fermat's Little Theorem and Pocklington's criterion
   using kernel-checked tail-recursive modular exponentiation and Bézout
   certificates (zero `sorry`, zero `native_decide`).
5. **Single-block tamper sensitivity** (`polyEval_single_block_diff`): proves the
   exact modular difference $(c_1 - c_2) \cdot r^{k - i} \pmod P$ when two
   equal-length block lists differ at a single index $i$, and proves strict
   distinctness of the accumulator modulo $P$ for every $r \not\equiv 0 \pmod P$
   (in particular every non-zero clamped key).
-/

namespace V2Transport

/-! ## Section 1: Exact Little-Endian Decoding Specification -/

/-- Recursive specification of little-endian unsigned decoding of `len` bytes
    starting at offset `off` in `b`. -/
def ofBytesLESpec (b : ByteArray) (off : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => ofBytesLESpec b off n + (b.get! (off + n)).toNat * 2 ^ (8 * n)

private theorem forIn_list_yield_add (f : Nat → Nat) :
    ∀ (xs : List Nat) (init : Nat),
      Id.run (forIn xs init fun i acc => pure (ForInStep.yield (acc + f i))) =
        xs.foldl (fun acc i => acc + f i) init
  | [], _ => rfl
  | x :: xs, init => by
    simp only [List.forIn_cons, List.foldl_cons]
    exact forIn_list_yield_add f xs (init + f x)

private theorem foldl_range'_ofBytesLE (b : ByteArray) (off : Nat) :
    ∀ (len : Nat),
      (List.range' 0 len 1).foldl
          (fun acc i => acc + ((b.get! (off + i)).toNat <<< (8 * i))) 0 =
        ofBytesLESpec b off len
  | 0 => rfl
  | n + 1 => by
    rw [List.range'_concat, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [foldl_range'_ofBytesLE b off n]
    simp only [Nat.one_mul, Nat.zero_add, ofBytesLESpec, Nat.shiftLeft_eq]

theorem ofBytesLE_eq_spec (b : ByteArray) (off len : Nat) :
    ofBytesLE b off len = ofBytesLESpec b off len := by
  unfold ofBytesLE
  change Id.run (forIn [:len] 0 fun i acc =>
    pure (ForInStep.yield (acc + ((b.get! (off + i)).toNat <<< (8 * i))))) =
    ofBytesLESpec b off len
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  have hsize : ([:len] : Std.Legacy.Range).size = len := by
    simp [Std.Legacy.Range.size]
  have hstart : ([:len] : Std.Legacy.Range).start = 0 := rfl
  have hstep : ([:len] : Std.Legacy.Range).step = 1 := rfl
  rw [hstart, hsize, hstep, forIn_list_yield_add, foldl_range'_ofBytesLE]

theorem ofBytesLESpec_lt (b : ByteArray) (off : Nat) :
    ∀ len : Nat, ofBytesLESpec b off len < 2 ^ (8 * len)
  | 0 => by simp [ofBytesLESpec]
  | n + 1 => by
    have ih := ofBytesLESpec_lt b off n
    have hbyte : (b.get! (off + n)).toNat < 256 := (b.get! (off + n)).toNat_lt
    have hpow : 2 ^ (8 * (n + 1)) = 256 * 2 ^ (8 * n) := by
      rw [Nat.mul_add, Nat.mul_one, Nat.pow_add, Nat.mul_comm]
    simp only [ofBytesLESpec]
    rw [hpow]
    have hle : (b.get! (off + n)).toNat ≤ 255 := by omega
    have hmul : (b.get! (off + n)).toNat * 2 ^ (8 * n) ≤ 255 * 2 ^ (8 * n) :=
      Nat.mul_le_mul_right _ hle
    omega

theorem ofBytesLE_lt (b : ByteArray) (off len : Nat) :
    ofBytesLE b off len < 2 ^ (8 * len) := by
  rw [ofBytesLE_eq_spec]
  exact ofBytesLESpec_lt b off len

/-! ## Section 2: Exact Polynomial Block List & Algebraic Evaluation -/

/-- Auxiliary chunking function splitting `msg` from offset `off` into 16-byte
    little-endian blocks with high-bit `2 ^ (8 * take)` appended. -/
def polyBlocksAux (msg : ByteArray) (off : Nat) : List Nat :=
  if off < msg.size then
    let take := min 16 (msg.size - off)
    let block := ofBytesLE msg off take + 2 ^ (8 * take)
    block :: polyBlocksAux msg (off + take)
  else
    []
termination_by msg.size - off

/-- Mathematical Poly1305 block list for `msg`: 16-byte chunks (last chunk may
    be shorter) decoded little-endian with `2 ^ (8 * chunk.size)` added. -/
def polyBlocks (msg : ByteArray) : List Nat :=
  polyBlocksAux msg 0

/-- Exact unreduced polynomial sum $\sum_{i=0}^{k-1} c_i \cdot r^{k-i}$ for a
    block list `[c₀, c₁, ..., c_{k-1}]`. -/
def polySum (r : Nat) : List Nat → Nat
  | [] => 0
  | c :: rest => c * r ^ (rest.length + 1) + polySum r rest

/-- Exact Poly1305 polynomial evaluation modulo $P = 2^{130} - 5$:
    $\left(\sum_{i=0}^{k-1} c_i \cdot r^{k-i}\right) \bmod (2^{130} - 5)$. -/
def polyEval (r : Nat) (blocks : List Nat) : Nat :=
  polySum r blocks % poly1305P

theorem polyBlocks_empty : polyBlocks ByteArray.empty = [] := by
  unfold polyBlocks polyBlocksAux
  simp

theorem polyEval_nil (r : Nat) : polyEval r [] = 0 := by
  simp [polyEval, polySum]

theorem polyEval_lt_p (r : Nat) (blocks : List Nat) :
    polyEval r blocks < poly1305P :=
  Nat.mod_lt _ poly1305P_pos

theorem polySum_append (r : Nat) (xs ys : List Nat) :
    polySum r (xs ++ ys) = polySum r xs * r ^ ys.length + polySum r ys := by
  induction xs with
  | nil => simp [polySum]
  | cons x xs ih =>
    simp only [List.cons_append, polySum, List.length_append, ih]
    have hpow : r ^ (xs.length + ys.length + 1) = r ^ (xs.length + 1) * r ^ ys.length := by
      rw [← Nat.pow_add]
      congr 1
      omega
    rw [hpow, Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]

private theorem foldl_add_init (xs : List Nat) (init : Nat) :
    xs.foldl (· + ·) init = init + xs.foldl (· + ·) 0 := by
  induction xs generalizing init with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, Nat.zero_add]
    rw [ih (init + x), ih x, Nat.add_assoc]

private theorem map_range_succ (n : Nat) (f : Nat → Nat) :
    (List.range (n + 1)).map f = f 0 :: (List.range n).map (fun i => f (i + 1)) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [List.range_succ, List.map_append, ih, List.range_succ, List.map_append]
    simp

/-- Bridges `polySum` to the explicit indexed sum
    $\sum_{i=0}^{k-1} \text{blocks}[i] \cdot r^{k - i}$. -/
theorem polySum_eq_indexed (r : Nat) (blocks : List Nat) :
    polySum r blocks =
      ((List.range blocks.length).map (fun i => blocks[i]! * r ^ (blocks.length - i))).foldl
        (· + ·) 0 := by
  induction blocks with
  | nil => rfl
  | cons c rest ih =>
    simp only [polySum, List.length_cons]
    rw [map_range_succ, List.foldl_cons, Nat.zero_add, foldl_add_init]
    have h0 : (c :: rest)[0]! = c := rfl
    have hsub0 : rest.length + 1 - 0 = rest.length + 1 := Nat.sub_zero _
    rw [h0, hsub0]
    congr 1
    rw [ih]
    congr 1
    apply List.map_congr_left
    intro i _
    have hi : (c :: rest)[i + 1]! = rest[i]! := rfl
    have hsub : rest.length + 1 - (i + 1) = rest.length - i := by omega
    rw [hi, hsub]

theorem polyBlocksAux_length (msg : ByteArray) (off : Nat) :
    (polyBlocksAux msg off).length = (msg.size - off + 15) / 16 := by
  unfold polyBlocksAux
  split
  · next hlt =>
    simp only [List.length_cons]
    have ih := polyBlocksAux_length msg (off + min 16 (msg.size - off))
    rw [ih]
    omega
  · next hge =>
    simp only [List.length_nil]
    omega
termination_by msg.size - off

theorem polyBlocks_length (msg : ByteArray) :
    (polyBlocks msg).length = (msg.size + 15) / 16 := by
  simpa [polyBlocks] using polyBlocksAux_length msg 0

/-- Core Horner equivalence: starting from any reduced accumulator `acc < poly1305P`,
    `poly1305Loop` evaluates `(acc * r^k + polySum r blocks) % poly1305P`. -/
theorem poly1305Loop_eq_polyEval (r : Nat) (msg : ByteArray) (off acc : Nat)
    (hacc : acc < poly1305P) :
    poly1305Loop r msg off acc =
      (acc * r ^ (polyBlocksAux msg off).length + polySum r (polyBlocksAux msg off)) %
        poly1305P := by
  unfold poly1305Loop polyBlocksAux
  split
  · next hlt =>
    dsimp only
    have hshift : (1 <<< (8 * min 16 (msg.size - off))) = 2 ^ (8 * min 16 (msg.size - off)) := by
      rw [Nat.shiftLeft_eq, Nat.one_mul]
    rw [hshift]
    let take := min 16 (msg.size - off)
    let block := ofBytesLE msg off take + 2 ^ (8 * take)
    let acc' := ((acc + block) * r) % poly1305P
    have hacc' : acc' < poly1305P := Nat.mod_lt _ poly1305P_pos
    have ih := poly1305Loop_eq_polyEval r msg (off + take) acc' hacc'
    change poly1305Loop r msg (off + take) acc' =
      (acc * r ^ (block :: polyBlocksAux msg (off + take)).length +
        polySum r (block :: polyBlocksAux msg (off + take))) % poly1305P
    rw [ih]
    let rest := polyBlocksAux msg (off + take)
    change (acc' * r ^ rest.length + polySum r rest) % poly1305P =
      (acc * r ^ (rest.length + 1) + (block * r ^ (rest.length + 1) + polySum r rest)) %
        poly1305P
    calc
      (acc' * r ^ rest.length + polySum r rest) % poly1305P
          = ((((acc + block) * r) % poly1305P * r ^ rest.length) % poly1305P +
              polySum r rest % poly1305P) % poly1305P := by
            rw [Nat.add_mod]
      _ = ((((acc + block) * r) * r ^ rest.length) % poly1305P +
            polySum r rest % poly1305P) % poly1305P := by
            rw [Nat.mod_mul_mod]
      _ = (((acc + block) * r) * r ^ rest.length + polySum r rest) % poly1305P := by
            rw [← Nat.add_mod]
      _ = (acc * r ^ (rest.length + 1) + (block * r ^ (rest.length + 1) + polySum r rest)) %
            poly1305P := by
            have hpow : r * r ^ rest.length = r ^ (rest.length + 1) := by
              rw [Nat.pow_succ, Nat.mul_comm]
            rw [Nat.mul_assoc, hpow, Nat.add_mul, Nat.add_assoc]
  · next hge =>
    simp only [List.length_nil, Nat.pow_zero, Nat.mul_one, polySum, Nat.add_zero]
    exact (Nat.mod_eq_of_lt hacc).symm
termination_by msg.size - off

theorem poly1305Loop_zero_eq_polyEval (r : Nat) (msg : ByteArray) :
    poly1305Loop r msg 0 0 = polyEval r (polyBlocks msg) := by
  have h := poly1305Loop_eq_polyEval r msg 0 0 poly1305P_pos
  simpa [polyBlocks, polyEval] using h

/-- **Headline Theorem 1:** `Poly1305.poly1305 key msg` computes the exact
    algebraic polynomial evaluation `polyEval r (polyBlocks msg)` added to `s`
    modulo $2^{128}$ and encoded in 16 little-endian bytes. -/
theorem poly1305_eq_polyEval (key msg : ByteArray) :
    poly1305 key msg =
      toBytesLE16
        ((polyEval (poly1305Clamp (ofBytesLE key 0 16)) (polyBlocks msg) +
          ofBytesLE key 16 16) % 2 ^ 128) := by
  unfold poly1305
  dsimp only
  rw [poly1305Loop_zero_eq_polyEval]
  have h128 : (1 <<< 128) = 2 ^ 128 := by decide
  rw [h128]

/-! ## Section 3: Block Bounds & High-Bit Padding Guarantees -/

private theorem polyBlocksAux_bound (msg : ByteArray) (off : Nat) :
    ∀ c ∈ polyBlocksAux msg off, 256 ≤ c ∧ c < 2 ^ 129 := by
  unfold polyBlocksAux
  split
  · next hlt =>
    intro c hc
    simp only [List.mem_cons] at hc
    rcases hc with rfl | hmem
    · have htake_pos : 1 ≤ min 16 (msg.size - off) := by omega
      have htake_le : min 16 (msg.size - off) ≤ 16 := Nat.min_le_left _ _
      have hdec : ofBytesLE msg off (min 16 (msg.size - off)) <
          2 ^ (8 * min 16 (msg.size - off)) :=
        ofBytesLE_lt msg off (min 16 (msg.size - off))
      have hlo : 256 ≤ 2 ^ (8 * min 16 (msg.size - off)) := by
        have h8 : 8 ≤ 8 * min 16 (msg.size - off) := by omega
        calc
          256 = 2 ^ 8 := by decide
          _ ≤ 2 ^ (8 * min 16 (msg.size - off)) := Nat.pow_le_pow_right (by omega) h8
      have hhi : 2 ^ (8 * min 16 (msg.size - off)) + 2 ^ (8 * min 16 (msg.size - off)) ≤
          2 ^ 129 := by
        have h128 : 8 * min 16 (msg.size - off) + 1 ≤ 129 := by omega
        calc
          2 ^ (8 * min 16 (msg.size - off)) + 2 ^ (8 * min 16 (msg.size - off))
              = 2 ^ (8 * min 16 (msg.size - off)) * 2 := by omega
          _ = 2 ^ (8 * min 16 (msg.size - off) + 1) := (Nat.pow_succ _ _).symm
          _ ≤ 2 ^ 129 := Nat.pow_le_pow_right (by omega) h128
      omega
    · exact polyBlocksAux_bound msg (off + min 16 (msg.size - off)) c hmem
  · next hge =>
    intro c hc
    cases hc
termination_by msg.size - off

theorem poly1305_block_ge_256 (msg : ByteArray) :
    ∀ c ∈ polyBlocks msg, 256 ≤ c := fun c hc =>
  (polyBlocksAux_bound msg 0 c hc).1

theorem two_pow_129_lt_poly1305P : 2 ^ 129 < poly1305P := by
  decide

/-- **Headline Theorem 2:** Every block $c \in \text{polyBlocks}(\text{msg})$
    satisfies $1 \le c < 2^{129} < P$, guaranteeing every block is non-zero
    (preventing trailing-zero length-extension collisions) and strictly reduced
    modulo $P$. -/
theorem poly1305_block_bound (msg : ByteArray) :
    ∀ c ∈ polyBlocks msg, 1 ≤ c ∧ c < 2 ^ 129 ∧ 2 ^ 129 < poly1305P := by
  intro c hc
  have ⟨hlo, hhi⟩ := polyBlocksAux_bound msg 0 c hc
  exact ⟨by omega, hhi, two_pow_129_lt_poly1305P⟩

theorem poly1305_block_lt_p (msg : ByteArray) :
    ∀ c ∈ polyBlocks msg, c < poly1305P := by
  intro c hc
  have ⟨_, hhi, hp⟩ := poly1305_block_bound msg c hc
  exact Nat.lt_trans hhi hp

theorem poly1305_block_ne_zero (msg : ByteArray) :
    ∀ c ∈ polyBlocks msg, c ≠ 0 := by
  intro c hc
  have ⟨hlo, _, _⟩ := poly1305_block_bound msg c hc
  omega

/-! ## Section 4: Clamped Key `r` Properties (RFC 8439 §2.5) -/

theorem poly1305Clamp_lt_2_124 (rRaw : Nat) : poly1305Clamp rRaw < 2 ^ 124 := by
  have hle : poly1305Clamp rRaw ≤ poly1305ClampMask := poly1305Clamp_le rRaw
  have hmask : poly1305ClampMask < 2 ^ 124 := by decide
  exact Nat.lt_of_le_of_lt hle hmask

/-- **Headline Theorem 3:** Any clamped key `r = poly1305Clamp rRaw` is strictly
    less than $P = 2^{130} - 5$. -/
theorem poly1305Clamp_lt_p (rRaw : Nat) : poly1305Clamp rRaw < poly1305P := by
  have hle : poly1305Clamp rRaw ≤ poly1305ClampMask := poly1305Clamp_le rRaw
  have hmask : poly1305ClampMask < poly1305P := by decide
  exact Nat.lt_of_le_of_lt hle hmask

theorem poly1305Clamp_idempotent (rRaw : Nat) :
    poly1305Clamp (poly1305Clamp rRaw) = poly1305Clamp rRaw := by
  unfold poly1305Clamp
  rw [Nat.and_assoc, Nat.and_self]

private theorem clamp_byte_mask_zero (rRaw byteIdx bitMask : Nat)
    (h : ((poly1305ClampMask >>> (8 * byteIdx)) &&& 0xff) &&& bitMask = 0) :
    (((poly1305Clamp rRaw >>> (8 * byteIdx)) &&& 0xff) &&& bitMask) = 0 := by
  unfold poly1305Clamp
  apply Nat.eq_of_testBit_eq
  intro k
  simp only [Nat.testBit_and, Nat.testBit_shiftRight, Nat.zero_testBit]
  have hk := congrArg (fun n => n.testBit k) h
  simp only [Nat.testBit_and, Nat.testBit_shiftRight, Nat.zero_testBit] at hk
  cases h1 : poly1305ClampMask.testBit (8 * byteIdx + k) <;>
    cases h2 : (0xff : Nat).testBit k <;>
    cases h3 : bitMask.testBit k <;>
    simp_all

/-- **Headline Theorem 4:** RFC 8439 §2.5 key clamping clears the top 4 bits of
    bytes 3, 7, 11, 15 and the bottom 2 bits of bytes 4, 8, 12. -/
theorem poly1305Clamp_zero_bits (rRaw : Nat) :
    let r := poly1305Clamp rRaw
    (((r >>> (8 * 3)) &&& 0xff) &&& 0xf0 = 0) ∧
    (((r >>> (8 * 7)) &&& 0xff) &&& 0xf0 = 0) ∧
    (((r >>> (8 * 11)) &&& 0xff) &&& 0xf0 = 0) ∧
    (((r >>> (8 * 15)) &&& 0xff) &&& 0xf0 = 0) ∧
    (((r >>> (8 * 4)) &&& 0xff) &&& 0x03 = 0) ∧
    (((r >>> (8 * 8)) &&& 0xff) &&& 0x03 = 0) ∧
    (((r >>> (8 * 12)) &&& 0xff) &&& 0x03 = 0) :=
  ⟨clamp_byte_mask_zero rRaw 3 0xf0 (by decide),
   clamp_byte_mask_zero rRaw 7 0xf0 (by decide),
   clamp_byte_mask_zero rRaw 11 0xf0 (by decide),
   clamp_byte_mask_zero rRaw 15 0xf0 (by decide),
   clamp_byte_mask_zero rRaw 4 0x03 (by decide),
   clamp_byte_mask_zero rRaw 8 0x03 (by decide),
   clamp_byte_mask_zero rRaw 12 0x03 (by decide)⟩

/-- Bit-level form of RFC 8439 §2.5 clamping: each of the 22 cleared bit
    positions in `[0, 128)` (top 4 bits of bytes 3, 7, 11, 15 and bottom 2 bits
    of bytes 4, 8, 12) has `testBit = false`. -/
theorem poly1305Clamp_testBit_zero (rRaw : Nat) :
    ∀ k ∈ [28, 29, 30, 31, 60, 61, 62, 63, 92, 93, 94, 95, 124, 125, 126, 127,
           32, 33, 64, 65, 96, 97],
      (poly1305Clamp rRaw).testBit k = false := by
  intro k hk
  unfold poly1305Clamp
  rw [Nat.testBit_and]
  have hmask : poly1305ClampMask.testBit k = false := by
    revert k hk
    decide
  rw [hmask, Bool.and_false]

/-! ## Section 5: Primality of $P = 2^{130} - 5$ via Pocklington's Criterion -/

/-- Elementary primality predicate on `Nat`. -/
def IsPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d, d ∣ p → d = 1 ∨ d = p

private theorem isPrime_coprime_of_not_dvd {p a : Nat} (hp : IsPrime p) (hndvd : ¬ p ∣ a) :
    Nat.Coprime p a := by
  unfold Nat.Coprime
  have hdvd : Nat.gcd p a ∣ p := Nat.gcd_dvd_left p a
  rcases hp.2 _ hdvd with h1 | heq
  · exact h1
  · exfalso
    apply hndvd
    rw [← heq]
    exact Nat.gcd_dvd_right p a

private theorem isPrime_coprime_of_pos_lt {p a : Nat} (hp : IsPrime p)
    (hpos : 0 < a) (hlt : a < p) : Nat.Coprime a p := by
  have hndvd : ¬ p ∣ a := fun h => by
    have hle := Nat.le_of_dvd hpos h
    omega
  exact (isPrime_coprime_of_not_dvd hp hndvd).symm

/-- Binomial coefficients, used for Freshman's Dream / Fermat's Little Theorem. -/
private def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binom n k + binom n (k + 1)

private theorem binom_gt_eq_zero : ∀ {n k : Nat}, n < k → binom n k = 0
  | 0, k + 1, _ => rfl
  | n + 1, k + 1, h => by
    simp only [binom]
    rw [binom_gt_eq_zero (by omega), binom_gt_eq_zero (by omega)]

private theorem binom_self (n : Nat) : binom n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [binom, ih, binom_gt_eq_zero (by omega : n < n + 1)]

private theorem mul_binom_eq : ∀ (n k : Nat),
    (k + 1) * binom (n + 1) (k + 1) = (n + 1) * binom n k
  | 0, 0 => by decide
  | 0, k + 1 => by simp [binom]
  | n + 1, 0 => by
    simp only [binom]
    have h1 : ∀ m, binom m 1 = m := by
      intro m
      induction m with
      | zero => rfl
      | succ m ihm => simp [binom, ihm]; omega
    rw [h1]
    omega
  | n + 1, k + 1 => by
    have ih1 := mul_binom_eq n k
    have ih2 := mul_binom_eq n (k + 1)
    have hdef : binom (n + 2) (k + 2) = binom (n + 1) (k + 1) + binom (n + 1) (k + 2) := rfl
    have hdef2 : binom (n + 1) (k + 1) = binom n k + binom n (k + 1) := rfl
    rw [hdef, Nat.mul_add, ih2]
    have hstep1 : (k + 2) * binom (n + 1) (k + 1) =
        (k + 1) * binom (n + 1) (k + 1) + binom (n + 1) (k + 1) := by
      have : k + 2 = (k + 1) + 1 := rfl
      rw [this, Nat.add_mul, Nat.one_mul]
    have hstep2 : (n + 2) * binom (n + 1) (k + 1) =
        (n + 1) * binom (n + 1) (k + 1) + binom (n + 1) (k + 1) := by
      have : n + 2 = (n + 1) + 1 := rfl
      rw [this, Nat.add_mul, Nat.one_mul]
    rw [hstep1, ih1, hstep2, hdef2, Nat.mul_add]
    omega

private theorem isPrime_dvd_binom {p k : Nat} (hp : IsPrime p) (hpos : 0 < k) (hlt : k < p) :
    p ∣ binom p k := by
  obtain ⟨p', rfl⟩ : ∃ p', p = p' + 1 := ⟨p - 1, by omega⟩
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  have hmul : (k' + 1) * binom (p' + 1) (k' + 1) = (p' + 1) * binom p' k' :=
    mul_binom_eq p' k'
  have hdvd : (p' + 1) ∣ (k' + 1) * binom (p' + 1) (k' + 1) := by
    rw [hmul]
    exact Nat.dvd_mul_right _ _
  have hcop : Nat.Coprime (p' + 1) (k' + 1) :=
    (isPrime_coprime_of_pos_lt hp hpos hlt).symm
  exact hcop.dvd_of_dvd_mul_left hdvd

private def sumRange (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => sumRange f n + f n

private theorem sumRange_add (f g : Nat → Nat) (n : Nat) :
    sumRange (fun i => f i + g i) n = sumRange f n + sumRange g n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumRange, ih]; omega

private theorem sumRange_mul_left (c : Nat) (f : Nat → Nat) (n : Nat) :
    c * sumRange f n = sumRange (fun i => c * f i) n := by
  induction n with
  | zero => simp [sumRange]
  | succ n ih => simp only [sumRange, Nat.mul_add, ih]

private theorem sumRange_shift (f : Nat → Nat) (n : Nat) :
    sumRange f (n + 1) = f 0 + sumRange (fun i => f (i + 1)) n := by
  induction n with
  | zero => simp [sumRange]
  | succ n ih =>
    change sumRange f (n + 1) + f (n + 1) = f 0 + (sumRange (fun i => f (i + 1)) n + f (n + 1))
    rw [ih, Nat.add_assoc]

private theorem dvd_sumRange {p : Nat} {f : Nat → Nat} {n : Nat}
    (h : ∀ i, i < n → p ∣ f i) : p ∣ sumRange f n := by
  induction n with
  | zero => exact Nat.dvd_zero p
  | succ n ih =>
    simp only [sumRange]
    exact Nat.dvd_add (ih fun i hi => h i (by omega)) (h n (by omega))

private theorem binomial_expansion (a n : Nat) :
    (a + 1) ^ n = sumRange (fun k => binom n k * a ^ k) (n + 1) := by
  induction n with
  | zero => simp [sumRange, binom]
  | succ n ih =>
    calc
      (a + 1) ^ (n + 1)
          = (a + 1) ^ n * a + (a + 1) ^ n := by
            rw [Nat.pow_succ, Nat.mul_add, Nat.mul_one]
      _ = a * sumRange (fun k => binom n k * a ^ k) (n + 1) +
            sumRange (fun k => binom n k * a ^ k) (n + 1) := by
            rw [ih, Nat.mul_comm]
      _ = sumRange (fun k => binom n k * a ^ (k + 1)) (n + 1) +
            (1 + sumRange (fun k => binom n (k + 1) * a ^ (k + 1)) n) := by
            rw [sumRange_mul_left]
            have h1 : sumRange (fun k => a * (binom n k * a ^ k)) (n + 1) =
                sumRange (fun k => binom n k * a ^ (k + 1)) (n + 1) := by
              congr 1
              funext k
              rw [Nat.pow_succ]
              rw [← Nat.mul_assoc, Nat.mul_comm a (binom n k), Nat.mul_assoc, Nat.mul_comm a (a ^ k)]
            have h2 : sumRange (fun k => binom n k * a ^ k) (n + 1) =
                1 + sumRange (fun k => binom n (k + 1) * a ^ (k + 1)) n := by
              rw [sumRange_shift]
              simp [binom]
            rw [h1, h2]
      _ = (sumRange (fun k => binom n k * a ^ (k + 1)) n + binom n n * a ^ (n + 1)) +
            (1 + sumRange (fun k => binom n (k + 1) * a ^ (k + 1)) n) := rfl
      _ = 1 + (sumRange (fun k => binom n k * a ^ (k + 1) + binom n (k + 1) * a ^ (k + 1)) n +
            binom n n * a ^ (n + 1)) := by
            rw [sumRange_add]
            omega
      _ = 1 + (sumRange (fun k => binom (n + 1) (k + 1) * a ^ (k + 1)) n +
            binom (n + 1) (n + 1) * a ^ (n + 1)) := by
            rw [binom_self n, binom_self (n + 1)]
            congr 2
            congr 1
            funext k
            rw [← Nat.add_mul]
            rfl
      _ = sumRange (fun k => binom (n + 1) k * a ^ k) (n + 2) := by
            rw [sumRange_shift]
            simp [sumRange, binom]

private theorem freshmans_dream {p : Nat} (hp : IsPrime p) (a : Nat) :
    (a + 1) ^ p % p = (a ^ p + 1) % p := by
  have hp1 : 1 ≤ p := by have := hp.1; omega
  obtain ⟨p', rfl⟩ : ∃ p', p = p' + 1 := ⟨p - 1, by omega⟩
  rw [binomial_expansion a (p' + 1), sumRange_shift]
  have hsplit : sumRange (fun i => binom (p' + 1) (i + 1) * a ^ (i + 1)) (p' + 1) =
      sumRange (fun i => binom (p' + 1) (i + 1) * a ^ (i + 1)) p' +
        binom (p' + 1) (p' + 1) * a ^ (p' + 1) := rfl
  rw [hsplit, binom_self, Nat.one_mul]
  have h0 : binom (p' + 1) 0 * a ^ 0 = 1 := by simp [binom]
  rw [h0]
  have hdvd : (p' + 1) ∣ sumRange (fun i => binom (p' + 1) (i + 1) * a ^ (i + 1)) p' := by
    apply dvd_sumRange
    intro i hi
    exact Nat.dvd_trans (isPrime_dvd_binom hp (by omega) (by omega)) (Nat.dvd_mul_right _ _)
  obtain ⟨m, hm⟩ := hdvd
  rw [hm]
  have heq : 1 + ((p' + 1) * m + a ^ (p' + 1)) = (a ^ (p' + 1) + 1) + (p' + 1) * m := by omega
  rw [heq, Nat.add_mul_mod_self_left]

/-- Fermat's Little Theorem (additive form): $a^p \equiv a \pmod p$ for prime $p$. -/
private theorem fermat_pow_mod {p : Nat} (hp : IsPrime p) (a : Nat) :
    a ^ p % p = a % p := by
  induction a with
  | zero =>
    have hp0 : 0 < p := by have := hp.1; omega
    rw [Nat.zero_pow hp0]
  | succ a ih =>
    rw [freshmans_dream hp a, Nat.add_mod, ih, ← Nat.add_mod]

/-- Fermat's Little Theorem (multiplicative form): $a^{p-1} \equiv 1 \pmod p$
    whenever $p$ is prime and $p \nmid a$. -/
private theorem fermat_little {p a : Nat} (hp : IsPrime p) (hndvd : ¬ p ∣ a) :
    a ^ (p - 1) % p = 1 := by
  have hp2 : 2 ≤ p := hp.1
  have h1 : (a * a ^ (p - 1)) % p = a % p := by
    have hpow : a * a ^ (p - 1) = a ^ p := by
      have hp_eq : p = (p - 1) + 1 := by omega
      calc
        a * a ^ (p - 1) = a ^ (p - 1) * a := Nat.mul_comm _ _
        _ = a ^ ((p - 1) + 1) := (Nat.pow_succ a (p - 1)).symm
        _ = a ^ p := by rw [← hp_eq]
    rw [hpow]
    exact fermat_pow_mod hp a
  have hpos : 1 ≤ a ^ (p - 1) := by
    have ha0 : a ≠ 0 := fun h => hndvd (h ▸ Nat.dvd_zero p)
    exact Nat.one_le_pow _ _ (Nat.pos_of_ne_zero ha0)
  have hdiff : p ∣ a * (a ^ (p - 1) - 1) := by
    have hle : a ≤ a * a ^ (p - 1) := Nat.le_mul_of_pos_right a (by omega)
    have hsub : a * a ^ (p - 1) - a = a * (a ^ (p - 1) - 1) := by
      rw [Nat.mul_sub_left_distrib, Nat.mul_one]
    rw [← hsub]
    apply Nat.dvd_of_mod_eq_zero
    have hq : a * a ^ (p - 1) = p * (a * a ^ (p - 1) / p) + (a * a ^ (p - 1)) % p :=
      (Nat.div_add_mod _ _).symm
    have haq : a = p * (a / p) + a % p := (Nat.div_add_mod _ _).symm
    have hdiv_le : a / p ≤ a * a ^ (p - 1) / p := Nat.div_le_div_right hle
    have hmul_sub : a * a ^ (p - 1) - a = p * (a * a ^ (p - 1) / p - a / p) := by
      rw [Nat.mul_sub_left_distrib]
      omega
    rw [hmul_sub, Nat.mul_mod_right]
  have hdvd : p ∣ a ^ (p - 1) - 1 :=
    (isPrime_coprime_of_not_dvd hp hndvd).dvd_of_dvd_mul_left hdiff
  obtain ⟨k, hk⟩ := hdvd
  have heq : a ^ (p - 1) = p * k + 1 := by omega
  rw [heq, Nat.mul_add_mod]
  exact Nat.mod_eq_of_lt (by omega)

/-- Least positive multiplicative order of `a` modulo `p`. -/
private theorem exists_min_order {p a m : Nat} (hm : 0 < m) (hmod : a ^ m % p = 1) :
    ∃ d, 0 < d ∧ a ^ d % p = 1 ∧ ∀ k, 0 < k → a ^ k % p = 1 → d ≤ k := by
  suffices ∀ n, (∃ k, k ≤ n ∧ 0 < k ∧ a ^ k % p = 1) →
      ∃ d, 0 < d ∧ a ^ d % p = 1 ∧ ∀ k, 0 < k → a ^ k % p = 1 → d ≤ k by
    exact this m ⟨m, Nat.le_refl m, hm, hmod⟩
  intro n
  induction n with
  | zero =>
    rintro ⟨k, hle, hpos, _⟩
    omega
  | succ n ih =>
    rintro ⟨k, hle, hpos, hk⟩
    by_cases hex : ∃ j, j ≤ n ∧ 0 < j ∧ a ^ j % p = 1
    · exact ih hex
    · refine ⟨k, hpos, hk, ?_⟩
      intro j hjpos hjmod
      by_cases hjn : j ≤ n
      · exfalso; exact hex ⟨j, hjn, hjpos, hjmod⟩
      · omega

private theorem pow_mod_eq_one_of_dvd {p a d k : Nat} (hp : 1 < p)
    (hd : a ^ d % p = 1) (hdvd : d ∣ k) : a ^ k % p = 1 := by
  obtain ⟨q, rfl⟩ := hdvd
  rw [Nat.pow_mul]
  induction q with
  | zero => simp [Nat.mod_eq_of_lt hp]
  | succ q ih =>
    rw [Nat.pow_succ, Nat.mul_mod, ih, hd]
    simp [Nat.mod_eq_of_lt hp]

private theorem order_dvd_of_pow_mod_one {p a d k : Nat} (hp : 1 < p)
    (hd_pos : 0 < d) (hd_mod : a ^ d % p = 1)
    (hd_min : ∀ j, 0 < j → a ^ j % p = 1 → d ≤ j)
    (hk : a ^ k % p = 1) : d ∣ k := by
  have hdiv : k = d * (k / d) + k % d := (Nat.div_add_mod k d).symm
  have hrem_mod : a ^ (k % d) % p = 1 := by
    have hmul : a ^ k = a ^ (d * (k / d)) * a ^ (k % d) := by
      rw [← Nat.pow_add, ← hdiv]
    have h1 : a ^ (d * (k / d)) % p = 1 :=
      pow_mod_eq_one_of_dvd hp hd_mod (Nat.dvd_mul_right d _)
    calc
      a ^ (k % d) % p = (1 * (a ^ (k % d) % p)) % p := by simp
      _ = ((a ^ (d * (k / d)) % p) * (a ^ (k % d) % p)) % p := by rw [h1]
      _ = (a ^ (d * (k / d)) * a ^ (k % d)) % p := (Nat.mul_mod _ _ _).symm
      _ = a ^ k % p := by rw [← hmul]
      _ = 1 := hk
  have hrem_zero : k % d = 0 := by
    by_cases h0 : k % d = 0
    · exact h0
    · have hle := hd_min (k % d) (Nat.pos_of_ne_zero h0) hrem_mod
      have hlt := Nat.mod_lt k hd_pos
      omega
  exact Nat.dvd_of_mod_eq_zero hrem_zero

/-- Core Pocklington divisor lemma: if `p` is prime dividing `n`, `q` is prime
    dividing `n - 1`, $a^{n-1} \equiv 1 \pmod n$, and
    $\gcd(a^{(n-1)/q} - 1, n) = 1$, then $q \mid p - 1$. -/
private theorem pocklington_dvd_pred {n p q a : Nat}
    (hn : 2 ≤ n) (hp : IsPrime p) (hpn : p ∣ n)
    (hq : IsPrime q) (hqn : q ∣ n - 1)
    (ha1 : a ^ (n - 1) % n = 1)
    (hcop : Nat.Coprime (a ^ ((n - 1) / q) % n - 1) n) :
    q ∣ p - 1 := by
  have hp1 : 1 < p := by have := hp.1; omega
  have ha1_p : a ^ (n - 1) % p = 1 := by
    obtain ⟨m, rfl⟩ := hpn
    have h := Nat.mod_mod_of_dvd (a ^ (p * m - 1)) (Nat.dvd_mul_right p m)
    rw [ha1] at h
    rw [← h, Nat.mod_eq_of_lt hp1]
  have hndvd_a : ¬ p ∣ a := by
    intro hpa
    have hdvd_pow : p ∣ a ^ (n - 1) := by
      have hn1 : n - 1 = (n - 2) + 1 := by omega
      rw [hn1, Nat.pow_succ]
      exact Nat.dvd_trans hpa (Nat.dvd_mul_left a _)
    have h0 : a ^ (n - 1) % p = 0 := Nat.mod_eq_zero_of_dvd hdvd_pow
    omega
  obtain ⟨d, hd_pos, hd_mod, hd_min⟩ := exists_min_order (by omega : 0 < n - 1) ha1_p
  have hd_dvd_n1 : d ∣ n - 1 := order_dvd_of_pow_mod_one hp1 hd_pos hd_mod hd_min ha1_p
  have hd_dvd_p1 : d ∣ p - 1 :=
    order_dvd_of_pow_mod_one hp1 hd_pos hd_mod hd_min (fermat_little hp hndvd_a)
  have hnot_dvd : ¬ d ∣ (n - 1) / q := by
    intro hdd
    have heq1 : a ^ ((n - 1) / q) % p = 1 := pow_mod_eq_one_of_dvd hp1 hd_mod hdd
    let r := a ^ ((n - 1) / q) % n
    have hrp : r % p = 1 := by
      change (a ^ ((n - 1) / q) % n) % p = 1
      rw [Nat.mod_mod_of_dvd _ hpn, heq1]
    have hr_pos : 1 ≤ r := by
      by_cases h0 : r = 0
      · rw [h0, Nat.zero_mod] at hrp; omega
      · omega
    have hp_dvd_r1 : p ∣ r - 1 := by
      have hdiv : r = p * (r / p) + r % p := (Nat.div_add_mod r p).symm
      rw [hrp] at hdiv
      exact ⟨r / p, by omega⟩
    have hp_dvd_gcd : p ∣ Nat.gcd (r - 1) n := Nat.dvd_gcd hp_dvd_r1 hpn
    have hcop' : Nat.gcd (r - 1) n = 1 := hcop
    rw [hcop'] at hp_dvd_gcd
    have hle := Nat.le_of_dvd (by omega) hp_dvd_gcd
    omega
  have hq_dvd_d : q ∣ d := by
    by_cases hqd : q ∣ d
    · exact hqd
    · exfalso
      apply hnot_dvd
      have hcop_qd : Nat.Coprime q d := isPrime_coprime_of_not_dvd hq hqd
      have hmul : d ∣ q * ((n - 1) / q) := by
        rw [Nat.mul_div_cancel' hqn]
        exact hd_dvd_n1
      exact hcop_qd.symm.dvd_of_dvd_mul_left hmul
  exact Nat.dvd_trans hq_dvd_d hd_dvd_p1

/-- Every composite number `n ≥ 2` has a prime divisor `p` with `p * p ≤ n`. -/
private theorem exists_prime_factor_le_sqrt {n : Nat} (hn : 2 ≤ n) (hnot : ¬ IsPrime n) :
    ∃ p, IsPrime p ∧ p ∣ n ∧ p * p ≤ n := by
  have hex : ∃ d, d ∣ n ∧ d ≠ 1 ∧ d ≠ n := by
    unfold IsPrime at hnot
    by_cases h : ∀ d, d ∣ n → d = 1 ∨ d = n
    · exact absurd ⟨hn, h⟩ hnot
    · have hsearch : ∀ k, (∃ d, d ≤ k ∧ d ∣ n ∧ d ≠ 1 ∧ d ≠ n) ∨
          (∀ d, d ≤ k → d ∣ n → d = 1 ∨ d = n) := by
        intro k
        induction k with
        | zero =>
          right; intro d hd hdvd
          have h0 : d = 0 := Nat.le_zero.mp hd
          subst h0
          have := Nat.zero_dvd.mp hdvd
          omega
        | succ k ih =>
          rcases ih with ⟨d, hle, hdvd, h1, hn'⟩ | hall
          · exact Or.inl ⟨d, by omega, hdvd, h1, hn'⟩
          · by_cases hkd : (k + 1) ∣ n
            · by_cases h1 : k + 1 = 1
              · right; intro d hd hdvd
                by_cases hdk : d ≤ k
                · exact hall d hdk hdvd
                · left; omega
              · by_cases hn' : k + 1 = n
                · right; intro d hd hdvd
                  by_cases hdk : d ≤ k
                  · exact hall d hdk hdvd
                  · right; omega
                · exact Or.inl ⟨k + 1, Nat.le_refl _, hkd, h1, hn'⟩
            · right; intro d hd hdvd
              by_cases hdk : d ≤ k
              · exact hall d hdk hdvd
              · have heq : d = k + 1 := by omega
                subst heq; exact absurd hdvd hkd
      rcases hsearch n with ⟨d, _, hdvd, h1, hn'⟩ | hall
      · exact ⟨d, hdvd, h1, hn'⟩
      · exfalso
        apply h
        intro d hdvd
        exact hall d (Nat.le_of_dvd (by omega) hdvd) hdvd
  have hmin : ∀ m, (∃ d, d ≤ m ∧ 2 ≤ d ∧ d ∣ n) →
      ∃ p, 2 ≤ p ∧ p ∣ n ∧ ∀ d, 2 ≤ d → d ∣ n → p ≤ d := by
    intro m
    induction m with
    | zero => rintro ⟨d, hle, h2, _⟩; omega
    | succ m ih =>
      rintro ⟨d, hle, h2, hdvd⟩
      by_cases hex' : ∃ j, j ≤ m ∧ 2 ≤ j ∧ j ∣ n
      · exact ih hex'
      · refine ⟨d, h2, hdvd, ?_⟩
        intro j hj2 hjdvd
        by_cases hjm : j ≤ m
        · exfalso; exact hex' ⟨j, hjm, hj2, hjdvd⟩
        · omega
  obtain ⟨d0, hd0_dvd, hd0_ne1, hd0_nen⟩ := hex
  have hd0_ge2 : 2 ≤ d0 := by
    have hpos : 0 < d0 := Nat.pos_of_dvd_of_pos hd0_dvd (by omega)
    omega
  obtain ⟨p, hp2, hpn, hpmin⟩ := hmin n ⟨d0, Nat.le_of_dvd (by omega) hd0_dvd, hd0_ge2, hd0_dvd⟩
  have hp_prime : IsPrime p := by
    refine ⟨hp2, ?_⟩
    intro d hdp
    by_cases hd1 : d = 1
    · exact Or.inl hd1
    · right
      have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hdp (by omega)
      have hd_le : d ≤ p := Nat.le_of_dvd (by omega) hdp
      have hp_le : p ≤ d := hpmin d (by omega) (Nat.dvd_trans hdp hpn)
      omega
  have hp_ne_n : p ≠ n := by
    have hle : p ≤ d0 := hpmin d0 hd0_ge2 hd0_dvd
    have hd0_lt : d0 < n := Nat.lt_of_le_of_ne (Nat.le_of_dvd (by omega) hd0_dvd) hd0_nen
    omega
  obtain ⟨q, hq_eq⟩ := hpn
  have hq2 : 2 ≤ q := by
    by_cases hq0 : q = 0
    · rw [hq0, Nat.mul_zero] at hq_eq; omega
    · by_cases hq1 : q = 1
      · rw [hq1, Nat.mul_one] at hq_eq; exact absurd hq_eq.symm hp_ne_n
      · omega
  have hp_le_q : p ≤ q := hpmin q hq2 ⟨p, by rw [Nat.mul_comm]; exact hq_eq⟩
  refine ⟨p, hp_prime, ⟨q, hq_eq⟩, ?_⟩
  calc
    p * p ≤ p * q := Nat.mul_le_mul_left p hp_le_q
    _ = n := hq_eq.symm

/-- Tail-recursive fuel-based binary modular exponentiation (`O(1)` kernel
    stack depth, zero `native_decide`). -/
private def powModAcc : Nat → Nat → Nat → Nat → Nat → Nat
  | 0, acc, _, _, m => acc % m
  | fuel + 1, acc, base, exp, m =>
    if exp == 0 then acc % m
    else
      let acc' := if exp % 2 == 1 then (acc * base) % m else acc
      powModAcc fuel acc' ((base * base) % m) (exp / 2) m

private theorem powModAcc_eq : ∀ (fuel acc base exp m : Nat), exp < 2 ^ fuel →
    powModAcc fuel acc base exp m = (acc * base ^ exp) % m
  | 0, acc, _, exp, m, h => by
    have h0 : exp = 0 := by omega
    subst h0
    simp [powModAcc]
  | fuel + 1, acc, base, exp, m, h => by
    unfold powModAcc
    by_cases h0 : exp = 0
    · subst h0
      simp
    · have h0b : (exp == 0) = false := beq_false_of_ne h0
      simp only [h0b, Bool.false_eq_true, ↓reduceIte]
      have hhalf_lt : exp / 2 < 2 ^ fuel := by
        have : 2 ^ (fuel + 1) = 2 ^ fuel * 2 := Nat.pow_succ 2 fuel
        omega
      rw [powModAcc_eq fuel _ ((base * base) % m) (exp / 2) m hhalf_lt]
      have hsq : ((base * base) % m) ^ (exp / 2) % m = base ^ (2 * (exp / 2)) % m := by
        have h1 : ∀ k, ((base * base) % m) ^ k % m = (base * base) ^ k % m := by
          intro k
          induction k with
          | zero => rfl
          | succ k ih =>
            rw [Nat.pow_succ, Nat.pow_succ, Nat.mul_mod, ih, Nat.mod_mod, ← Nat.mul_mod]
        rw [h1, ← Nat.pow_two, ← Nat.pow_mul]
      by_cases hodd : exp % 2 = 1
      · have hoddb : (exp % 2 == 1) = true := beq_iff_eq.mpr hodd
        simp only [hoddb, ↓reduceIte]
        rw [Nat.mul_mod, Nat.mod_mod, hsq, ← Nat.mul_mod, Nat.mul_assoc]
        have hpow : base * base ^ (2 * (exp / 2)) = base ^ exp := by
          have hexp : 2 * (exp / 2) + 1 = exp := by omega
          calc
            base * base ^ (2 * (exp / 2)) = base ^ (2 * (exp / 2)) * base := Nat.mul_comm _ _
            _ = base ^ (2 * (exp / 2) + 1) := (Nat.pow_succ base _).symm
            _ = base ^ exp := by rw [hexp]
        rw [hpow]
      · have hoddb : (exp % 2 == 1) = false := beq_false_of_ne hodd
        simp only [hoddb, Bool.false_eq_true, ↓reduceIte]
        rw [Nat.mul_mod, hsq, ← Nat.mul_mod]
        have hexp : 2 * (exp / 2) = exp := by omega
        rw [hexp]

private theorem powModAcc_one_eq {fuel base exp m : Nat} (h : exp < 2 ^ fuel) :
    powModAcc fuel 1 base exp m = base ^ exp % m := by
  rw [powModAcc_eq fuel 1 base exp m h, Nat.one_mul]

/-- One-multiplication Bézout certificate for `Nat.Coprime x y`. -/
private theorem coprime_of_bezout {x y u v : Nat} (h : u * x = v * y + 1) :
    Nat.Coprime x y := by
  unfold Nat.Coprime
  have hgx : Nat.gcd x y ∣ x := Nat.gcd_dvd_left x y
  have hgy : Nat.gcd x y ∣ y := Nat.gcd_dvd_right x y
  have hux : Nat.gcd x y ∣ u * x := Nat.dvd_trans hgx (Nat.dvd_mul_left x u)
  have hvy : Nat.gcd x y ∣ v * y := Nat.dvd_trans hgy (Nat.dvd_mul_left y v)
  rw [h] at hux
  have h1 : Nat.gcd x y ∣ 1 := (Nat.dvd_add_right hvy).mp hux
  exact Nat.eq_one_of_dvd_one h1

/-- Opaque wrapper around `a ^ e % m` so concrete certificate lemmas never pass
    large numeral exponents directly to Lean's `Nat.pow` constant-folding linter. -/
private def powModSpec (a e m : Nat) : Nat :=
  a ^ e % m

/-- Base modular-exponentiation certificate for exponents `< 2^23`. -/
private theorem powModEq_small {a e m v : Nat} (hfuel : e < 2 ^ 23)
    (hval : powModAcc 23 1 a e m = v) : powModSpec a e m = v := by
  unfold powModSpec
  rw [← powModAcc_one_eq hfuel]
  exact hval

/-- Base-$2^{22}$ radix step for modular exponentiation: combines
    `powModSpec a e1 m = v1` with a 22-bit digit `d` to prove
    `powModSpec a (e1 * 2^22 + d) m = vnew` using only fuel 23. -/
private theorem powModEq_step {a e1 m v1 enew vnew : Nat} (d vshift vd : Nat)
    (he : e1 * 4194304 + d = enew)
    (h1 : powModSpec a e1 m = v1)
    (hshift : powModAcc 23 1 v1 4194304 m = vshift)
    (hd_lt : d < 2 ^ 23)
    (hd : powModAcc 23 1 a d m = vd)
    (hmul : (vshift * vd) % m = vnew) :
    powModSpec a enew m = vnew := by
  unfold powModSpec at h1 ⊢
  have hpow_mod : ∀ (x y k : Nat), x % m = y → x ^ k % m = y ^ k % m := by
    intro x y k hxy
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Nat.pow_succ, Nat.pow_succ, Nat.mul_mod, ih, hxy, Nat.mod_mul_mod]
  let B : Nat := 4194304
  have h4m : B < 2 ^ 23 := by decide
  have hshift' : v1 ^ B % m = vshift := by
    rw [← powModAcc_one_eq h4m]; exact hshift
  have hd' : a ^ d % m = vd := by
    rw [← powModAcc_one_eq hd_lt]; exact hd
  have he' : e1 * B + d = enew := he
  rw [← he', Nat.pow_add, Nat.pow_mul, Nat.mul_mod]
  rw [hpow_mod (a ^ e1) v1 B h1, hshift', hd', hmul]

/-- Single-factor Pocklington primality criterion taking explicit modular
    exponentiation proofs and a Bézout certificate. -/
private theorem pocklington_single_mod {n q a e r u v : Nat}
    (hn : 2 ≤ n) (hq : IsPrime q) (hqn : q ∣ n - 1) (hsq : n < q * q)
    (he : (n - 1) / q = e)
    (ha1 : powModSpec a (n - 1) n = 1)
    (hr : powModSpec a e n = r)
    (hbez : u * (r - 1) = v * n + 1) :
    IsPrime n := by
  unfold powModSpec at ha1 hr
  have hcop : Nat.Coprime (a ^ ((n - 1) / q) % n - 1) n := by
    rw [he, hr]
    exact coprime_of_bezout hbez
  by_cases h : IsPrime n
  · exact h
  · exfalso
    obtain ⟨p, hp, hpn, hpsq⟩ := exists_prime_factor_le_sqrt hn h
    have hqp : q ∣ p - 1 := pocklington_dvd_pred hn hp hpn hq hqn ha1 hcop
    have hp1_pos : 0 < p - 1 := by have := hp.1; omega
    have hq_lt_p : q < p := by
      have hle := Nat.le_of_dvd hp1_pos hqp
      omega
    have hqsq : q * q < p * p := Nat.mul_lt_mul_of_lt_of_lt hq_lt_p hq_lt_p
    omega

/-- Two-factor Pocklington primality criterion taking explicit modular
    exponentiation proofs and Bézout certificates. -/
private theorem pocklington_double_mod {n q1 q2 a1 a2 e1 r1 u1 v1 e2 r2 u2 v2 : Nat}
    (hn : 2 ≤ n) (hq1 : IsPrime q1) (hq2 : IsPrime q2) (hne : q1 ≠ q2)
    (hq1n : q1 ∣ n - 1) (hq2n : q2 ∣ n - 1)
    (hsq : n < (q1 * q2) * (q1 * q2))
    (he1 : (n - 1) / q1 = e1) (he2 : (n - 1) / q2 = e2)
    (ha1 : powModSpec a1 (n - 1) n = 1) (hr1 : powModSpec a1 e1 n = r1)
    (hbez1 : u1 * (r1 - 1) = v1 * n + 1)
    (ha2 : powModSpec a2 (n - 1) n = 1) (hr2 : powModSpec a2 e2 n = r2)
    (hbez2 : u2 * (r2 - 1) = v2 * n + 1) :
    IsPrime n := by
  unfold powModSpec at ha1 hr1 ha2 hr2
  have hcop1 : Nat.Coprime (a1 ^ ((n - 1) / q1) % n - 1) n := by
    rw [he1, hr1]; exact coprime_of_bezout hbez1
  have hcop2 : Nat.Coprime (a2 ^ ((n - 1) / q2) % n - 1) n := by
    rw [he2, hr2]; exact coprime_of_bezout hbez2
  by_cases h : IsPrime n
  · exact h
  · exfalso
    obtain ⟨p, hp, hpn, hpsq⟩ := exists_prime_factor_le_sqrt hn h
    have h1 : q1 ∣ p - 1 := pocklington_dvd_pred hn hp hpn hq1 hq1n ha1 hcop1
    have h2 : q2 ∣ p - 1 := pocklington_dvd_pred hn hp hpn hq2 hq2n ha2 hcop2
    have hcop_q : Nat.Coprime q1 q2 := by
      apply isPrime_coprime_of_not_dvd hq1
      intro hdvd
      rcases hq2.2 q1 hdvd with hq1_1 | heq
      · have := hq1.1; omega
      · exact hne heq
    have hprod : q1 * q2 ∣ p - 1 := hcop_q.mul_dvd_of_dvd_of_dvd h1 h2
    have hp1_pos : 0 < p - 1 := by have := hp.1; omega
    have hlt : q1 * q2 < p := by
      have hle := Nat.le_of_dvd hp1_pos hprod
      omega
    have hqsq : (q1 * q2) * (q1 * q2) < p * p := Nat.mul_lt_mul_of_lt_of_lt hlt hlt
    omega

/-- Trial division primality checker for small base primes (`n < 1000`). -/
private def noDivisorBelow (n : Nat) : Nat → Bool
  | 0 => true
  | 1 => true
  | 2 => true
  | k + 1 => (n % k != 0) && noDivisorBelow n k

private theorem noDivisorBelow_sound {n : Nat} :
    ∀ k, noDivisorBelow n k = true → ∀ d, 2 ≤ d → d < k → ¬ d ∣ n
  | 0, _, _, _, h => by omega
  | 1, _, _, _, h => by omega
  | 2, _, _, h2, h => by omega
  | k + 1, h, d, hd2, hdk => by
    unfold noDivisorBelow at h
    cases hk : k with
    | zero => omega
    | succ k' =>
      cases hk' : k' with
      | zero => omega
      | succ k'' =>
        subst hk hk'
        simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at h
        by_cases hdeq : d = k'' + 2
        · subst hdeq
          intro hdvd
          exact h.1 (Nat.mod_eq_zero_of_dvd hdvd)
        · exact noDivisorBelow_sound (k'' + 2) h.2 d hd2 (by omega)

private theorem isPrime_of_trial_div {n k : Nat} (hn : 2 ≤ n) (hsq : n < k * k)
    (hcheck : noDivisorBelow n k = true) : IsPrime n := by
  by_cases h : IsPrime n
  · exact h
  · exfalso
    obtain ⟨p, hp, hpn, hpsq⟩ := exists_prime_factor_le_sqrt hn h
    have hpk : p < k := by
      by_cases hge : k ≤ p
      · have := Nat.mul_le_mul hge hge; omega
      · omega
    exact noDivisorBelow_sound k hcheck p hp.1 hpk hpn

private theorem isPrime_11 : IsPrime 11 :=
  isPrime_of_trial_div (k := 4) (by decide) (by decide) (by decide)

private theorem isPrime_67 : IsPrime 67 :=
  isPrime_of_trial_div (k := 9) (by decide) (by decide) (by decide)

private theorem isPrime_881 : IsPrime 881 :=
  isPrime_of_trial_div (k := 30) (by decide) (by decide) (by decide)

private theorem isPrime_37003 : IsPrime 37003 :=
  pocklington_single_mod (q := 881) (a := 2) (e := 42) (r := 33652) (u := 4802) (v := 4367)
    (by decide) isPrime_881 ⟨42, by decide⟩ (by decide) (by decide)
    (powModEq_small (by decide) rfl)
    (powModEq_small (by decide) rfl)
    (by decide)

private theorem isPrime_221101 : IsPrime 221101 :=
  pocklington_double_mod (q1 := 67) (q2 := 11) (a1 := 2) (a2 := 2)
    (e1 := 3300) (r1 := 64893) (u1 := 135154) (v1 := 39667)
    (e2 := 20100) (r2 := 17469) (u2 := 97450) (v2 := 7699)
    (by decide) isPrime_67 isPrime_11 (by decide)
    ⟨3300, by decide⟩ ⟨20100, by decide⟩ (by decide)
    (by decide) (by decide)
    (powModEq_small (by decide) rfl) (powModEq_small (by decide) rfl) (by decide)
    (powModEq_small (by decide) rfl) (powModEq_small (by decide) rfl) (by decide)

private theorem isPrime_q2 : IsPrime 4024685905107147541 := by
  have hfull : powModSpec 2 4024685905107147540 4024685905107147541 = 1 := by
    have s0 : powModSpec 2 228776 4024685905107147541 = 1286871082371944245 :=
      powModEq_small (by decide) rfl
    have s1 : powModSpec 2 959559894825 4024685905107147541 = 2789486565333763669 :=
      powModEq_step 3802921 3753206899228493191 1313930487429593400
        (by decide) s0 rfl (by decide) rfl (by decide)
    exact powModEq_step 3070740 1270474535099497925 2230735056302431334
      (by decide) s1 rfl (by decide) rfl (by decide)
  have hr1 : powModSpec 2 18202929453540 4024685905107147541 = 2149990177795890953 := by
    have s0 : powModSpec 2 1 4024685905107147541 = 2 := powModEq_small (by decide) rfl
    have s1 : powModSpec 2 4339916 4024685905107147541 = 973176980009434467 :=
      powModEq_step 145612 2076122329786584588 2907710109829918394
        (by decide) s0 rfl (by decide) rfl (by decide)
    exact powModEq_step 2415076 1685178394156886943 3205908691913645029
      (by decide) s1 rfl (by decide) rfl (by decide)
  have hr2 : powModSpec 2 108766475829180 4024685905107147541 = 1883632063024075130 := by
    have s0 : powModSpec 2 6 4024685905107147541 = 64 := powModEq_small (by decide) rfl
    have s1 : powModSpec 2 25931948 4024685905107147541 = 889078498717525305 :=
      powModEq_step 766124 457585991218495962 125941190187125926
        (by decide) s0 rfl (by decide) rfl (by decide)
    exact powModEq_step 2604988 676396743027350248 1664411872616038585
      (by decide) s1 rfl (by decide) rfl (by decide)
  exact pocklington_double_mod (q1 := 221101) (q2 := 37003) (a1 := 2) (a2 := 2)
    (e1 := 18202929453540) (r1 := 2149990177795890953)
    (u1 := 1467464467400074184) (v1 := 783920600405373187)
    (e2 := 108766475829180) (r2 := 1883632063024075130)
    (u2 := 1096848965921730071) (v2 := 513346862144753638)
    (by decide) isPrime_221101 isPrime_37003 (by decide)
    ⟨18202929453540, by decide⟩ ⟨108766475829180, by decide⟩ (by decide)
    (by decide) (by decide) hfull hr1 (by decide) hfull hr2 (by decide)

private theorem isPrime_q1 : IsPrime 897064739519922787230182993783 := by
  have hfull : powModSpec 2 897064739519922787230182993782 897064739519922787230182993783 = 1 := by
    have s0 : powModSpec 2 2898 897064739519922787230182993783 = 36179898460565433063397392384 :=
      powModEq_small (by decide) rfl
    have s1 : powModSpec 2 12157494243 897064739519922787230182993783 =
        254016110807031931598853218507 :=
      powModEq_step 2401251 166368109061866252929679391886 751038038273778281264969951505
        (by decide) s0 rfl (by decide) rfl (by decide)
    have s2 : powModSpec 2 50992226733792607 897064739519922787230182993783 =
        734140310095031267320470256407 :=
      powModEq_step 400735 543790072111746497437455745802 685425828184015349773546993550
        (by decide) s1 rfl (by decide) rfl (by decide)
    have s3 : powModSpec 2 213876900558453270728631 897064739519922787230182993783 =
        118246914981168742518704864067 :=
      powModEq_step 4018103 90990542258349532065737654186 138618548465116034438620463158
        (by decide) s2 rfl (by decide) rfl (by decide)
    exact powModEq_step 3075958 751599077258808784127159792295 298953441332411934214720188183
      (by decide) s3 rfl (by decide) rfl (by decide)
  have hr : powModSpec 2 222890620702 897064739519922787230182993783 =
      126414936993793177392508618240 := by
    have s0 : powModSpec 2 53141 897064739519922787230182993783 =
        785046219569597604214011401562 :=
      powModEq_small (by decide) rfl
    exact powModEq_step 1111838 187120809748632999199341800246 625257250822762588200457354537
      (by decide) s0 rfl (by decide) rfl (by decide)
  exact pocklington_single_mod (q := 4024685905107147541) (a := 2)
    (e := 222890620702) (r := 126414936993793177392508618240)
    (u := 779171088784275230984760184720) (v := 109801288309205509110354138313)
    (by decide) isPrime_q2 ⟨222890620702, by decide⟩ (by decide) (by decide) hfull hr (by decide)

/-- **Primality Theorem:** The Poly1305 modulus $P = 2^{130} - 5$ is prime. -/
theorem poly1305P_prime : IsPrime poly1305P := by
  have hP : poly1305P = 1361129467683753853853498429727072845819 := by decide
  rw [hP]
  have hfull : powModSpec 2 1361129467683753853853498429727072845818
      1361129467683753853853498429727072845819 = 1 := by
    have s0 : powModSpec 2 1048575 1361129467683753853853498429727072845819 =
        1081866192081428582169604004292602032357 :=
      powModEq_small (by decide) rfl
    have s1 : powModSpec 2 4398046511103 1361129467683753853853498429727072845819 =
        1262361003977517792604621610579036793466 :=
      powModEq_step 4194303 682552479606283931387410301433369833185
        1101571693790063862126732489627814583536
        (by decide) s0 rfl (by decide) rfl (by decide)
    have s2 : powModSpec 2 18446744073709551615 1361129467683753853853498429727072845819 =
        932094936445578389690132110430847956723 :=
      powModEq_step 4194303 1227526466277333941435397149877882503929
        1101571693790063862126732489627814583536
        (by decide) s1 rfl (by decide) rfl (by decide)
    have s3 : powModSpec 2 77371252455336267181195263 1361129467683753853853498429727072845819 =
        338183184198208220158110440028342222481 :=
      powModEq_step 4194303 227872615452331310790746563037251486957
        1101571693790063862126732489627814583536
        (by decide) s2 rfl (by decide) rfl (by decide)
    have s4 : powModSpec 2 324518553658426726783156020576255
        1361129467683753853853498429727072845819 =
        197139378893331206371208822574756720983 :=
      powModEq_step 4194303 190295057867197196178849812988071560157
        1101571693790063862126732489627814583536
        (by decide) s3 rfl (by decide) rfl (by decide)
    exact powModEq_step 4194298 665017773768141953493139670590874502177
      714988849272816422618209605164405628645
      (by decide) s4 rfl (by decide) rfl (by decide)
  have hr : powModSpec 2 1517314646 1361129467683753853853498429727072845819 =
      1319879086664424325515259710359424050403 := by
    have s0 : powModSpec 2 361 1361129467683753853853498429727072845819 =
        63382530011411470074835160268800 :=
      powModEq_small (by decide) rfl
    exact powModEq_step 3170902 1220447426173590372216667043963662436331
      315146810059691929589447479420500898737
      (by decide) s0 rfl (by decide) rfl (by decide)
  exact pocklington_single_mod (q := 897064739519922787230182993783) (a := 2)
    (e := 1517314646) (r := 1319879086664424325515259710359424050403)
    (u := 15340630709746432533628977078564628162)
    (v := 14875717652702181638006664070687273817)
    (by decide) isPrime_q1 ⟨1517314646, by decide⟩ (by decide) (by decide) hfull hr (by decide)

theorem coprime_poly1305P_of_pos_lt {r : Nat} (hpos : 0 < r) (hlt : r < poly1305P) :
    Nat.Coprime r poly1305P :=
  isPrime_coprime_of_pos_lt poly1305P_prime hpos hlt

theorem coprime_poly1305P_of_mod_ne_zero {r : Nat} (h : r % poly1305P ≠ 0) :
    Nat.Coprime r poly1305P := by
  have hndvd : ¬ poly1305P ∣ r := fun hdvd => h (Nat.mod_eq_zero_of_dvd hdvd)
  exact (isPrime_coprime_of_not_dvd poly1305P_prime hndvd).symm

theorem poly1305Clamp_coprime_p {rRaw : Nat} (hne : poly1305Clamp rRaw ≠ 0) :
    Nat.Coprime (poly1305Clamp rRaw) poly1305P :=
  coprime_poly1305P_of_pos_lt (Nat.pos_of_ne_zero hne) (poly1305Clamp_lt_p rRaw)

/-! ## Section 6: Single-Block Tamper Sensitivity & Non-Collision Theorems -/

/-- Decomposition of two equal-length lists differing at most at index `i` into
    `pre ++ c₁ :: post` and `pre ++ c₂ :: post`. -/
private theorem list_split_single_diff :
    ∀ (bs₁ bs₂ : List Nat) (i : Nat)
      (hlen : bs₁.length = bs₂.length) (hi : i < bs₁.length),
      (∀ j (hj : j < bs₁.length), j ≠ i → bs₁[j] = bs₂[j]'(hlen ▸ hj)) →
      ∃ (pre post : List Nat),
        pre.length = i ∧
        bs₁ = pre ++ bs₁[i] :: post ∧
        bs₂ = pre ++ (bs₂[i]'(hlen ▸ hi)) :: post
  | [], _, _, _, hi, _ => by simp at hi
  | _ :: _, [], _, hlen, _, _ => by simp at hlen
  | a :: as, b :: bs, 0, hlen, _, hagree => by
    have htail : as = bs := by
      apply List.ext_getElem (by simpa using hlen)
      intro j hj1 hj2
      have h := hagree (j + 1) (by simpa using hj1) (by omega)
      simpa using h
    subst htail
    exact ⟨[], as, rfl, rfl, rfl⟩
  | a :: as, b :: bs, i + 1, hlen, hi, hagree => by
    have hab : a = b := by
      have h := hagree 0 (by simp) (by omega)
      simpa using h
    subst hab
    have hlen' : as.length = bs.length := by simpa using hlen
    have hi' : i < as.length := by simpa using hi
    have hagree' : ∀ j (hj : j < as.length), j ≠ i → as[j] = bs[j]'(hlen' ▸ hj) := by
      intro j hj hne
      have h := hagree (j + 1) (by simpa using hj) (by omega)
      simpa using h
    obtain ⟨pre, post, hpre, hbs1, hbs2⟩ := list_split_single_diff as bs i hlen' hi' hagree'
    refine ⟨a :: pre, post, by simp [hpre], ?_, ?_⟩
    · simp only [List.cons_append, List.getElem_cons_succ]
      congr 1
    · simp only [List.cons_append, List.getElem_cons_succ]
      congr 1

/-- Exact unreduced polynomial difference for two equal-length block lists
    agreeing everywhere except at index `i`:
    `polySum r bs₁ + c₂ * r^(k - i) = polySum r bs₂ + c₁ * r^(k - i)`. -/
theorem polySum_single_block_diff (r : Nat) (bs₁ bs₂ : List Nat) (i : Nat)
    (hlen : bs₁.length = bs₂.length) (hi : i < bs₁.length)
    (hagree : ∀ j (hj : j < bs₁.length), j ≠ i → bs₁[j] = bs₂[j]'(hlen ▸ hj)) :
    polySum r bs₁ + (bs₂[i]'(hlen ▸ hi)) * r ^ (bs₁.length - i) =
      polySum r bs₂ + bs₁[i] * r ^ (bs₁.length - i) := by
  obtain ⟨pre, post, hpre, hbs1, hbs2⟩ := list_split_single_diff bs₁ bs₂ i hlen hi hagree
  have hk : bs₁.length - i = post.length + 1 := by
    rw [hbs1, List.length_append, List.length_cons, hpre]
    omega
  have hs1 := congrArg (polySum r) hbs1
  rw [polySum_append] at hs1
  simp only [List.length_cons, polySum] at hs1
  have hs2 := congrArg (polySum r) hbs2
  rw [polySum_append] at hs2
  simp only [List.length_cons, polySum] at hs2
  rw [hk, hs1, hs2]
  omega

/-- Exact modular algebraic congruence when two equal-length block lists differ
    at a single index `i`:
    `(polyEval r bs₁ + c₂ * r^(k - i)) % P = (polyEval r bs₂ + c₁ * r^(k - i)) % P`. -/
theorem polyEval_single_block_diff_mod (r : Nat) (bs₁ bs₂ : List Nat) (i : Nat)
    (hlen : bs₁.length = bs₂.length) (hi : i < bs₁.length)
    (hagree : ∀ j (hj : j < bs₁.length), j ≠ i → bs₁[j] = bs₂[j]'(hlen ▸ hj)) :
    (polyEval r bs₁ + (bs₂[i]'(hlen ▸ hi)) * r ^ (bs₁.length - i)) % poly1305P =
      (polyEval r bs₂ + bs₁[i] * r ^ (bs₁.length - i)) % poly1305P := by
  unfold polyEval
  rw [Nat.mod_add_mod, Nat.mod_add_mod]
  rw [polySum_single_block_diff r bs₁ bs₂ i hlen hi hagree]

/-- Exact subtraction form in $\mathbb{Z}/P\mathbb{Z}$ when `bs₂[i] ≤ bs₁[i]`:
    `(polyEval r bs₁ + P - polyEval r bs₂) % P = ((c₁ - c₂) * r^(k - i)) % P`. -/
theorem polyEval_single_block_sub_mod (r : Nat) (bs₁ bs₂ : List Nat) (i : Nat)
    (hlen : bs₁.length = bs₂.length) (hi : i < bs₁.length)
    (hagree : ∀ j (hj : j < bs₁.length), j ≠ i → bs₁[j] = bs₂[j]'(hlen ▸ hj))
    (hle : bs₂[i]'(hlen ▸ hi) ≤ bs₁[i]) :
    (polyEval r bs₁ + poly1305P - polyEval r bs₂) % poly1305P =
      ((bs₁[i] - bs₂[i]'(hlen ▸ hi)) * r ^ (bs₁.length - i)) % poly1305P := by
  have hsum := polySum_single_block_diff r bs₁ bs₂ i hlen hi hagree
  have hstep : polySum r bs₁ =
      polySum r bs₂ + (bs₁[i] - bs₂[i]'(hlen ▸ hi)) * r ^ (bs₁.length - i) := by
    rw [Nat.sub_mul]
    have hmul_le :
        (bs₂[i]'(hlen ▸ hi)) * r ^ (bs₁.length - i) ≤ bs₁[i] * r ^ (bs₁.length - i) :=
      Nat.mul_le_mul_right _ hle
    omega
  have heval : polyEval r bs₁ =
      (polyEval r bs₂ + (bs₁[i] - bs₂[i]'(hlen ▸ hi)) * r ^ (bs₁.length - i)) % poly1305P := by
    unfold polyEval
    rw [hstep, Nat.mod_add_mod]
  have hlt2 : polyEval r bs₂ < poly1305P := polyEval_lt_p r bs₂
  have h2 : (polyEval r bs₁ + poly1305P - polyEval r bs₂) % poly1305P =
      ((polyEval r bs₂ + (bs₁[i] - bs₂[i]'(hlen ▸ hi)) * r ^ (bs₁.length - i)) % poly1305P +
        (poly1305P - polyEval r bs₂)) % poly1305P := by
    rw [heval]
    congr 1
    omega
  rw [h2, Nat.mod_add_mod]
  have h3 : polyEval r bs₂ + (bs₁[i] - bs₂[i]'(hlen ▸ hi)) * r ^ (bs₁.length - i) +
      (poly1305P - polyEval r bs₂) =
      (bs₁[i] - bs₂[i]'(hlen ▸ hi)) * r ^ (bs₁.length - i) + poly1305P := by omega
  rw [h3, Nat.add_mod_right]

/-- Coprime-key single-block tamper sensitivity: modifying a single block at index
    `i` (with both block values `< P`) produces a strictly distinct accumulator
    value modulo $P$ whenever `Nat.Coprime r poly1305P`. -/
theorem polyEval_single_block_diff_coprime (r : Nat) (bs₁ bs₂ : List Nat) (i : Nat)
    (hlen : bs₁.length = bs₂.length) (hi : i < bs₁.length)
    (hagree : ∀ j (hj : j < bs₁.length), j ≠ i → bs₁[j] = bs₂[j]'(hlen ▸ hj))
    (hne : bs₁[i] ≠ bs₂[i]'(hlen ▸ hi))
    (hb₁ : bs₁[i] < poly1305P) (hb₂ : bs₂[i]'(hlen ▸ hi) < poly1305P)
    (hcop : Nat.Coprime r poly1305P) :
    polyEval r bs₁ ≠ polyEval r bs₂ := by
  intro heq
  have hcop_pow : Nat.Coprime (r ^ (bs₁.length - i)) poly1305P :=
    hcop.pow_left (bs₁.length - i)
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · have hsub := polyEval_single_block_sub_mod r bs₂ bs₁ i hlen.symm (hlen ▸ hi)
      (fun j hj hne' => (hagree j (hlen.symm ▸ hj) hne').symm) (Nat.le_of_lt hlt)
    rw [← heq] at hsub
    have hlt1 : polyEval r bs₁ < poly1305P := polyEval_lt_p r bs₁
    have hzero : (polyEval r bs₁ + poly1305P - polyEval r bs₁) % poly1305P = 0 := by
      have : polyEval r bs₁ + poly1305P - polyEval r bs₁ = poly1305P := by omega
      rw [this, Nat.mod_self]
    rw [hzero] at hsub
    have hlen_eq : bs₂.length - i = bs₁.length - i := by omega
    rw [hlen_eq] at hsub
    have hdvd : poly1305P ∣ (bs₂[i]'(hlen ▸ hi) - bs₁[i]) * r ^ (bs₁.length - i) :=
      Nat.dvd_of_mod_eq_zero hsub.symm
    have hdvd_diff : poly1305P ∣ (bs₂[i]'(hlen ▸ hi) - bs₁[i]) :=
      hcop_pow.symm.dvd_of_dvd_mul_right hdvd
    have hle := Nat.le_of_dvd (by omega) hdvd_diff
    omega
  · have hsub := polyEval_single_block_sub_mod r bs₁ bs₂ i hlen hi hagree (Nat.le_of_lt hgt)
    rw [heq] at hsub
    have hzero : (polyEval r bs₂ + poly1305P - polyEval r bs₂) % poly1305P = 0 := by
      have : polyEval r bs₂ + poly1305P - polyEval r bs₂ = poly1305P := by omega
      rw [this, Nat.mod_self]
    rw [hzero] at hsub
    have hdvd : poly1305P ∣ (bs₁[i] - bs₂[i]'(hlen ▸ hi)) * r ^ (bs₁.length - i) :=
      Nat.dvd_of_mod_eq_zero hsub.symm
    have hdvd_diff : poly1305P ∣ (bs₁[i] - bs₂[i]'(hlen ▸ hi)) :=
      hcop_pow.symm.dvd_of_dvd_mul_right hdvd
    have hle := Nat.le_of_dvd (by omega) hdvd_diff
    omega

/-- **Headline Theorem 5:** Single-block tamper sensitivity over
    $\mathbb{Z} / (2^{130} - 5)\mathbb{Z}$.
    If two equal-length block lists `bs₁, bs₂` agree at every index `j ≠ i` and
    differ at index `i` (with both blocks `< 2^129`), then:
    1. `(polyEval r bs₁ + c₂ * r^(k - i)) % P = (polyEval r bs₂ + c₁ * r^(k - i)) % P`, and
    2. for every key `r` with `r % poly1305P ≠ 0` (using primality of $P$),
       `polyEval r bs₁ ≠ polyEval r bs₂`. -/
theorem polyEval_single_block_diff (r : Nat) (bs₁ bs₂ : List Nat) (i : Nat)
    (hlen : bs₁.length = bs₂.length) (hi : i < bs₁.length)
    (hagree : ∀ j (hj : j < bs₁.length), j ≠ i → bs₁[j] = bs₂[j]'(hlen ▸ hj))
    (hne : bs₁[i] ≠ bs₂[i]'(hlen ▸ hi))
    (hb₁ : bs₁[i] < 2 ^ 129) (hb₂ : bs₂[i]'(hlen ▸ hi) < 2 ^ 129)
    (hr : r % poly1305P ≠ 0) :
    ((polyEval r bs₁ + (bs₂[i]'(hlen ▸ hi)) * r ^ (bs₁.length - i)) % poly1305P =
      (polyEval r bs₂ + bs₁[i] * r ^ (bs₁.length - i)) % poly1305P) ∧
    polyEval r bs₁ ≠ polyEval r bs₂ := by
  refine ⟨polyEval_single_block_diff_mod r bs₁ bs₂ i hlen hi hagree, ?_⟩
  exact polyEval_single_block_diff_coprime r bs₁ bs₂ i hlen hi hagree hne
    (Nat.lt_trans hb₁ two_pow_129_lt_poly1305P)
    (Nat.lt_trans hb₂ two_pow_129_lt_poly1305P)
    (coprime_poly1305P_of_mod_ne_zero hr)

/-- Clamped-key specialization of single-block tamper sensitivity: for any
    non-zero clamped key `r = poly1305Clamp rRaw ≠ 0`, modifying a single block
    strictly changes `polyEval r`. -/
theorem polyEval_single_block_diff_clamped (rRaw : Nat) (bs₁ bs₂ : List Nat) (i : Nat)
    (hlen : bs₁.length = bs₂.length) (hi : i < bs₁.length)
    (hagree : ∀ j (hj : j < bs₁.length), j ≠ i → bs₁[j] = bs₂[j]'(hlen ▸ hj))
    (hne : bs₁[i] ≠ bs₂[i]'(hlen ▸ hi))
    (hb₁ : bs₁[i] < 2 ^ 129) (hb₂ : bs₂[i]'(hlen ▸ hi) < 2 ^ 129)
    (hr : poly1305Clamp rRaw ≠ 0) :
    polyEval (poly1305Clamp rRaw) bs₁ ≠ polyEval (poly1305Clamp rRaw) bs₂ :=
  polyEval_single_block_diff_coprime (poly1305Clamp rRaw) bs₁ bs₂ i hlen hi hagree hne
    (Nat.lt_trans hb₁ two_pow_129_lt_poly1305P)
    (Nat.lt_trans hb₂ two_pow_129_lt_poly1305P)
    (poly1305Clamp_coprime_p hr)

/-- Padding-bit non-collision corollary: any non-empty single-block message
    (even consisting solely of zero bytes) produces a strictly non-zero
    accumulator modulo $P$, distinguishing it from the empty message whenever
    `r % poly1305P ≠ 0`. -/
theorem polyEval_single_block_ne_empty (r : Nat) (msg : ByteArray)
    (hpos : 0 < msg.size) (hle : msg.size ≤ 16) (hr : r % poly1305P ≠ 0) :
    polyEval r (polyBlocks msg) ≠ polyEval r (polyBlocks ByteArray.empty) := by
  rw [polyBlocks_empty, polyEval_nil]
  have hlen : (polyBlocks msg).length = 1 := by
    rw [polyBlocks_length]
    omega
  cases hbs : polyBlocks msg with
  | nil => simp [hbs] at hlen
  | cons c rest =>
    have hrest : rest = [] := by
      simp only [hbs, List.length_cons] at hlen
      cases rest with
      | nil => rfl
      | cons _ _ => simp at hlen
    subst hrest
    have hmem : c ∈ polyBlocks msg := by simp [hbs]
    have ⟨hc1, hc2, hp⟩ := poly1305_block_bound msg c hmem
    have hcp : c < poly1305P := Nat.lt_trans hc2 hp
    simp only [polyEval, polySum, List.length_nil, Nat.zero_add, Nat.pow_one, Nat.add_zero]
    intro h0
    have hdvd : poly1305P ∣ c * r := Nat.dvd_of_mod_eq_zero h0
    have hcop : Nat.Coprime r poly1305P := coprime_poly1305P_of_mod_ne_zero hr
    have hdvd_c : poly1305P ∣ c := hcop.symm.dvd_of_dvd_mul_right hdvd
    have hle_c := Nat.le_of_dvd (by omega) hdvd_c
    omega

/-- Appending any valid Poly1305 block (`1 ≤ c < P`, e.g. a trailing block of
    all-zero bytes) to a block list with zero accumulator yields a strictly
    non-zero accumulator modulo $P$ whenever `r % poly1305P ≠ 0`. -/
theorem polyEval_append_valid_block_ne_zero (r : Nat) (bs : List Nat) (c : Nat)
    (hzero : polyEval r bs = 0) (hc_pos : 0 < c) (hc_lt : c < poly1305P)
    (hr : r % poly1305P ≠ 0) :
    polyEval r (bs ++ [c]) ≠ 0 := by
  unfold polyEval at hzero ⊢
  rw [polySum_append]
  simp only [List.length_singleton, Nat.pow_one, polySum, List.length_nil, Nat.zero_add,
    Nat.add_zero]
  rw [Nat.add_mod, Nat.mul_mod, hzero, Nat.zero_mul, Nat.zero_mod, Nat.zero_add, Nat.mod_mod]
  intro h0
  have hdvd : poly1305P ∣ c * r := Nat.dvd_of_mod_eq_zero h0
  have hcop : Nat.Coprime r poly1305P := coprime_poly1305P_of_mod_ne_zero hr
  have hdvd_c : poly1305P ∣ c := hcop.symm.dvd_of_dvd_mul_right hdvd
  have hle_c := Nat.le_of_dvd hc_pos hdvd_c
  omega

end V2Transport
