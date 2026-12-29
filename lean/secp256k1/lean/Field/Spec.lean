import Field.Bits

namespace Field

macro "msimp" : tactic => `(tactic| simp only [UInt64.toNat_add, UInt64.toNat_and, UInt64.toNat_or, UInt64.toNat_mul,
  UInt64.toNat_shiftRight, UInt64.toNat_shiftLeft, UInt64.toNat_ofNat, to_u64_toNat, Nat.shiftRight_eq_div_pow,
  land_m52, land_m48, Nat.reduceMod, Nat.reducePow, Nat.reduceShiftLeft, Nat.reduceShiftRight, Nat.reduceAnd,
  Nat.reduceDiv, Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub])

macro "wsimp" : tactic => `(tactic| (try simp (disch := omega) only [Nat.mod_eq_of_lt]))

def P : Nat := 2 ^ 256 - 4294968273

def val (a : L5) : Nat :=
  a.n0.toNat + 2 ^ 52 * a.n1.toNat + 2 ^ 104 * a.n2.toNat + 2 ^ 156 * a.n3.toNat + 2 ^ 208 * a.n4.toNat

def MagOK (m : Nat) (a : L5) : Prop :=
  a.n0.toNat ≤ 2 * m * (2 ^ 52 - 1) ∧ a.n1.toNat ≤ 2 * m * (2 ^ 52 - 1) ∧ a.n2.toNat ≤ 2 * m * (2 ^ 52 - 1) ∧
    a.n3.toNat ≤ 2 * m * (2 ^ 52 - 1) ∧ a.n4.toNat ≤ 2 * m * (2 ^ 48 - 1)

def NormOK (a : L5) : Prop :=
  a.n0.toNat < 2 ^ 52 ∧ a.n1.toNat < 2 ^ 52 ∧ a.n2.toNat < 2 ^ 52 ∧ a.n3.toNat < 2 ^ 52 ∧ val a < P

structure Valid (a : Fe) : Prop where
  mag : 0 ≤ a.magnitude ∧ a.magnitude ≤ 32
  normb : a.normalized = 0 ∨ a.normalized = 1
  normmag : a.normalized = 1 → a.magnitude ≤ 1
  lim : MagOK a.magnitude.toNat a.n
  norm : a.normalized = 1 → NormOK a.n

end Field
