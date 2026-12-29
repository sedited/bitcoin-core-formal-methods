import UtxoSer.Types

namespace UtxoSer

/-! ### Amount compression (`CompressAmount` / `DecompressAmount` in `src/compressor.cpp:140-192`) -/

/-- Factor out up to `fuel` trailing decimal zeros from `n`, accumulating the exponent `e`.
    Structural recursion on `fuel` ensures clean induction for roundtrip and bijection proofs. -/
def stripTrailingZeros : Nat → Nat → Nat → Nat × Nat
  | 0, n, e => (n, e)
  | fuel + 1, n, e =>
    if n % 10 == 0 then
      stripTrailingZeros fuel (n / 10) (e + 1)
    else
      (n, e)

/-- Exact mathematical specification of Bitcoin Core's `CompressAmount` (`src/compressor.cpp:149-166`)
    on arbitrary natural numbers. -/
def compressAmount (n : Nat) : Nat :=
  if n == 0 then
    0
  else
    let (m, e) := stripTrailingZeros 9 n 0
    if e < 9 then
      let d := m % 10
      let q := m / 10
      1 + (q * 9 + d - 1) * 10 + e
    else
      1 + (m - 1) * 10 + 9

/-- Exact mathematical specification of Bitcoin Core's `DecompressAmount` (`src/compressor.cpp:168-192`)
    on arbitrary natural numbers. -/
def decompressAmount (x : Nat) : Nat :=
  if x == 0 then
    0
  else
    let x' := x - 1
    let e := x' % 10
    let x'' := x' / 10
    let n :=
      if e < 9 then
        let d := x'' % 9 + 1
        let q := x'' / 9
        q * 10 + d
      else
        x'' + 1
    n * 10 ^ e

/-- Bit-exact `UInt64` version of `CompressAmount` (`src/compressor.cpp:149-166`).
    Because all divisions/modulos precede the final ring operations, reducing mod `2^64` at the end
    matches C++ unsigned 64-bit wrapping arithmetic on all `2^64` inputs. -/
def compressAmountU64 (n : UInt64) : UInt64 :=
  UInt64.ofNat (compressAmount n.toNat)

/-- Bit-exact `UInt64` version of `DecompressAmount` (`src/compressor.cpp:168-192`).
    Matches C++ unsigned 64-bit wrapping arithmetic on all `2^64` inputs. -/
def decompressAmountU64 (x : UInt64) : UInt64 :=
  UInt64.ofNat (decompressAmount x.toNat)

/-! ### Basic structural invariants for `stripTrailingZeros` -/

theorem stripTrailingZeros_reconstruct (fuel n e : Nat) :
    let (m, e') := stripTrailingZeros fuel n e
    m * 10 ^ e' = n * 10 ^ e := by
  induction fuel generalizing n e with
  | zero =>
    simp [stripTrailingZeros]
  | succ fuel ih =>
    simp only [stripTrailingZeros]
    split
    · next hmod =>
      have hdiv : n % 10 = 0 := by simpa using hmod
      have hrec := ih (n / 10) (e + 1)
      dsimp only at hrec ⊢
      rw [hrec]
      have hmul : (n / 10) * 10 = n := by omega
      calc
        n / 10 * 10 ^ (e + 1) = (n / 10 * 10) * 10 ^ e := by
          rw [Nat.pow_succ', ← Nat.mul_assoc]
        _ = n * 10 ^ e := by rw [hmul]
    · rfl

theorem stripTrailingZeros_bound (fuel n e : Nat) :
    let (m, e') := stripTrailingZeros fuel n e
    e ≤ e' ∧ e' ≤ e + fuel ∧ (e' < e + fuel → m % 10 ≠ 0) := by
  induction fuel generalizing n e with
  | zero =>
    simp [stripTrailingZeros]
  | succ fuel ih =>
    simp only [stripTrailingZeros]
    split
    · have hrec := ih (n / 10) (e + 1)
      dsimp only at hrec ⊢
      refine ⟨by omega, by omega, fun hlt => hrec.2.2 (by omega)⟩
    · next hne =>
      have hnz : n % 10 ≠ 0 := by simpa using hne
      exact ⟨Nat.le_refl e, by omega, fun _ => hnz⟩

end UtxoSer
