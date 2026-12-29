import Common.Bytes
import Ripemd160Sha1
import SigHash

namespace Secp256k1

open Bytes Sha256 SigHash

def p : Nat :=
  0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F

def n : Nat :=
  0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141

def halfN : Nat :=
  0x7FFFFFFFFFFFFFFFFFFFFFFFFFFFFFFF5D576E7357A4501DDFE92F46681B20A0

def Gx : Nat :=
  0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798

def Gy : Nat :=
  0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8

def beNat : List UInt8 → Nat :=
  List.foldl (fun acc b => acc * 256 + b.toNat) 0

def natToBe32 (x : Nat) : List UInt8 :=
  (List.range 32).map fun i => UInt8.ofNat ((x / 2 ^ (8 * (31 - i))) % 256)

def powModAux (base exp m acc : Nat) : Nat :=
  if h : exp = 0 then acc
  else
    let acc' := if exp % 2 == 1 then (acc * base) % m else acc
    powModAux ((base * base) % m) (exp / 2) m acc'
termination_by exp
decreasing_by omega

def powMod (base exp m : Nat) : Nat :=
  powModAux (base % m) exp m (1 % m)

def fSub (a b : Nat) : Nat :=
  (a % p + p - b % p) % p

def fInv (a : Nat) : Nat :=
  powMod a (p - 2) p

def fSqrt (a : Nat) : Option Nat :=
  let a' := a % p
  let y := powMod a' ((p + 1) / 4) p
  if (y * y) % p == a' then some y else none

def sInv (a : Nat) : Nat :=
  powMod a (n - 2) n

inductive Point where
  | inf
  | affine (x y : Nat)
  deriving DecidableEq, Repr

def G : Point := .affine Gx Gy

structure JPoint where
  x : Nat
  y : Nat
  z : Nat
  deriving DecidableEq, Repr

def jInf : JPoint := ⟨0, 1, 0⟩

def pointToJ : Point → JPoint
  | .inf => jInf
  | .affine x y => ⟨x % p, y % p, 1⟩

def jDouble (P : JPoint) : JPoint :=
  if P.z == 0 || P.y == 0 then jInf
  else
    let x := P.x % p
    let y := P.y % p
    let z := P.z % p
    let yy := (y * y) % p
    let s := (4 * x * yy) % p
    let m := (3 * x * x) % p
    let x' := fSub ((m * m) % p) ((2 * s) % p)
    let yyyy := (yy * yy) % p
    let y' := fSub ((m * fSub s x') % p) ((8 * yyyy) % p)
    let z' := (2 * y * z) % p
    ⟨x', y', z'⟩

def jAdd (P Q : JPoint) : JPoint :=
  if P.z == 0 then Q
  else if Q.z == 0 then P
  else
    let z1z1 := (P.z * P.z) % p
    let z2z2 := (Q.z * Q.z) % p
    let u1 := (P.x * z2z2) % p
    let u2 := (Q.x * z1z1) % p
    let s1 := (P.y * Q.z % p * z2z2) % p
    let s2 := (Q.y * P.z % p * z1z1) % p
    if u1 == u2 then
      if s1 == s2 then jDouble P else jInf
    else
      let h := fSub u2 u1
      let r := fSub s2 s1
      let hh := (h * h) % p
      let hhh := (h * hh) % p
      let u1hh := (u1 * hh) % p
      let x3 := fSub (fSub ((r * r) % p) hhh) ((2 * u1hh) % p)
      let y3 := fSub ((r * fSub u1hh x3) % p) ((s1 * hhh) % p)
      let z3 := (h * P.z % p * Q.z) % p
      ⟨x3, y3, z3⟩

def jToAffine (P : JPoint) : Point :=
  if P.z == 0 then .inf
  else
    let zi := fInv P.z
    let zi2 := (zi * zi) % p
    let zi3 := (zi2 * zi) % p
    .affine ((P.x * zi2) % p) ((P.y * zi3) % p)

def jScalarMulAux (k : Nat) (base acc : JPoint) : JPoint :=
  if h : k = 0 then acc
  else
    let acc' := if k % 2 == 1 then jAdd acc base else acc
    jScalarMulAux (k / 2) (jDouble base) acc'
termination_by k
decreasing_by omega

def scalarMul (k : Nat) (P : Point) : Point :=
  let km := k % n
  if km == 0 then .inf
  else
    match P with
    | .inf => .inf
    | .affine _ _ => jToAffine (jScalarMulAux km (pointToJ P) jInf)

def pointAdd (P Q : Point) : Point :=
  jToAffine (jAdd (pointToJ P) (pointToJ Q))

def parsePubKey (pk : List UInt8) : Option Point :=
  if pk.length == 33 then
    let b0 := pk.getD 0 0
    if b0 == 0x02 || b0 == 0x03 then
      let x := beNat (pk.drop 1)
      if x ≥ p then none
      else
        let rhs := ((x * x) % p * x % p + 7) % p
        match fSqrt rhs with
        | none => none
        | some y0 =>
          let y := if (y0 % 2 == 1) == (b0 == 0x03) then y0 else (p - y0) % p
          some (.affine x y)
    else none
  else if pk.length == 65 then
    let b0 := pk.getD 0 0
    if b0 == 0x04 || b0 == 0x06 || b0 == 0x07 then
      let x := beNat ((pk.drop 1).take 32)
      let y := beNat (pk.drop 33)
      if x ≥ p || y ≥ p then none
      else if (b0 == 0x06 && y % 2 != 0) || (b0 == 0x07 && y % 2 != 1) then none
      else if (y * y) % p != ((x * x) % p * x % p + 7) % p then none
      else some (.affine x y)
    else none
  else none

def liftX (pk : List UInt8) : Option Point :=
  if pk.length != 32 then none
  else
    let x := beNat pk
    if x ≥ p then none
    else
      let rhs := ((x * x) % p * x % p + 7) % p
      match fSqrt rhs with
      | none => none
      | some y0 =>
        let y := if y0 % 2 == 0 then y0 else (p - y0) % p
        some (.affine x y)

def parseDerIntLen (arr : Array UInt8) (pos : Nat) : Option (Nat × Nat) :=
  if pos ≥ arr.size then none
  else
    let lb := (arr.getD pos 0).toNat
    let pos1 := pos + 1
    if (lb &&& 0x80) != 0 then
      let nlen := lb - 0x80
      if nlen > arr.size - pos1 then none
      else Id.run do
        let mut p' := pos1
        let mut rem := nlen
        while rem > 0 && arr.getD p' 0 == 0 do
          p' := p' + 1
          rem := rem - 1
        if rem ≥ 4 then return none
        let mut v := 0
        while rem > 0 do
          v := v * 256 + (arr.getD p' 0).toNat
          p' := p' + 1
          rem := rem - 1
        return some (v, p')
    else
      some (lb, pos1)

def parseDerLax (sig : List UInt8) : Option (Nat × Nat) :=
  let arr := sig.toArray
  let sz := arr.size
  if sz == 0 || arr.getD 0 0 != 0x30 then none
  else if 1 ≥ sz then none
  else
    let lb0 := (arr.getD 1 0).toNat
    let pos1 : Option Nat :=
      if (lb0 &&& 0x80) != 0 then
        let nlen := lb0 - 0x80
        if nlen > sz - 2 then none else some (2 + nlen)
      else some 2
    match pos1 with
    | none => none
    | some p1 =>
      if p1 ≥ sz || arr.getD p1 0 != 0x02 then none
      else
        match parseDerIntLen arr (p1 + 1) with
        | none => none
        | some (rlen, rpos) =>
          if rlen > sz - rpos then none
          else
            let p2 := rpos + rlen
            if p2 ≥ sz || arr.getD p2 0 != 0x02 then none
            else
              match parseDerIntLen arr (p2 + 1) with
              | none => none
              | some (slen, spos) =>
                if slen > sz - spos then none
                else
                  let rBytes := ((sig.drop rpos).take rlen).dropWhile (· == 0)
                  let sBytes := ((sig.drop spos).take slen).dropWhile (· == 0)
                  if rBytes.length > 32 || sBytes.length > 32 then some (0, 0)
                  else
                    let r := beNat rBytes
                    let s := beNat sBytes
                    if r ≥ n || s ≥ n then some (0, 0)
                    else some (r, s)

def checkLowS (sigNoHashType : List UInt8) : Bool :=
  match parseDerLax sigNoHashType with
  | none => false
  | some (_, s) => s ≤ halfN

def verifyECDSA (sigNoHashType pk sighash : List UInt8) : Bool :=
  match parsePubKey pk, parseDerLax sigNoHashType with
  | some Q, some (r, s) =>
    let s' := if s > halfN then n - s else s
    if r == 0 || s' == 0 || r ≥ n || s' ≥ n then false
    else
      let z := beNat sighash % n
      let si := sInv s'
      let u1 := (z * si) % n
      let u2 := (r * si) % n
      match pointAdd (scalarMul u1 G) (scalarMul u2 Q) with
      | .inf => false
      | .affine rx _ => rx % n == r
  | _, _ => false

def verifySchnorr (sig64 xonlyPk msg32 : List UInt8) : Bool :=
  if sig64.length != 64 || xonlyPk.length != 32 || msg32.length != 32 then false
  else
    match liftX xonlyPk with
    | none => false
    | some P =>
      let rBytes := sig64.take 32
      let sBytes := sig64.drop 32
      let r := beNat rBytes
      let s := beNat sBytes
      if r ≥ p || s ≥ n then false
      else
        let e := beNat (taggedHash "BIP0340/challenge" (rBytes ++ xonlyPk ++ msg32)) % n
        let negE := if e == 0 then 0 else n - e
        match pointAdd (scalarMul s G) (scalarMul negE P) with
        | .inf => false
        | .affine rx ry => ry % 2 == 0 && rx == r

def computeTapTweakHash (internal : List UInt8) (merkleRoot : Option (List UInt8)) : List UInt8 :=
  taggedHash "TapTweak" (internal ++ merkleRoot.getD [])

def createTapTweak (internal : List UInt8) (merkleRoot : Option (List UInt8)) : Option (List UInt8 × Bool) :=
  match liftX internal with
  | none => none
  | some P =>
    let t := beNat (computeTapTweakHash internal merkleRoot)
    if t ≥ n then none
    else
      match pointAdd P (scalarMul t G) with
      | .inf => none
      | .affine qx qy => some (natToBe32 qx, qy % 2 == 1)

def checkTapTweak (output internal merkleRoot : List UInt8) (parity : Bool) : Bool :=
  if output.length != 32 then false
  else
    match createTapTweak internal (some merkleRoot) with
    | none => false
    | some (qx, qpar) => qx == output && qpar == parity

def verifyTaprootCommitment (control program tapleafHash : List UInt8) : Bool :=
  if control.length < 33 || program.length < 32 then false
  else
    let internal := (control.drop 1).take 32
    let output := program.take 32
    let merkleRoot := computeTaprootMerkleRoot control tapleafHash
    let parity := ((control.getD 0 0) &&& 1) != 0
    checkTapTweak output internal merkleRoot parity

theorem natToBe32_length (x : Nat) : (natToBe32 x).length = 32 := by
  simp [natToBe32]

theorem checkTapTweak_iff_createTapTweak (output internal merkleRoot : List UInt8) (parity : Bool) :
    checkTapTweak output internal merkleRoot parity = true ↔
      output.length = 32 ∧ createTapTweak internal (some merkleRoot) = some (output, parity) := by
  unfold checkTapTweak
  by_cases hlen : output.length = 32
  · simp only [hlen, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, true_and]
    cases hc : createTapTweak internal (some merkleRoot) with
    | none => simp
    | some qp =>
      rcases qp with ⟨qx, qpar⟩
      simp only [Bool.and_eq_true, beq_iff_eq, Option.some.injEq, Prod.mk.injEq]
  · have hne : (output.length != 32) = true := by simp [bne, hlen]
    simp [hne, hlen]

theorem verifyTaprootCommitment_iff_createTapTweak (control program tapleafHash : List UInt8) :
    verifyTaprootCommitment control program tapleafHash = true ↔
      control.length ≥ 33 ∧ program.length ≥ 32 ∧
      createTapTweak ((control.drop 1).take 32) (some (computeTaprootMerkleRoot control tapleafHash)) =
        some (program.take 32, ((control.getD 0 0) &&& 1) != 0) := by
  unfold verifyTaprootCommitment
  by_cases hcond : control.length ≥ 33 ∧ program.length ≥ 32
  · have hc1 : (control.length < 33 || program.length < 32) = false := by
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
    simp only [hc1, Bool.false_eq_true, ↓reduceIte, hcond.1, hcond.2, true_and]
    rw [checkTapTweak_iff_createTapTweak]
    have hplen : (program.take 32).length = 32 := by rw [List.length_take]; omega
    simp [hplen]
  · have hc1 : (control.length < 33 || program.length < 32) = true := by
      simp only [Bool.or_eq_true, decide_eq_true_eq]; omega
    simp only [hc1, ↓reduceIte, Bool.false_eq_true, false_iff]
    intro h
    exact hcond ⟨h.1, h.2.1⟩

theorem verifyTaprootCommitment_of_createTapTweak (control program tapleafHash : List UInt8) (parity : Bool)
    (hc : control.length ≥ 33) (hp : program.length = 32)
    (hpar : (((control.getD 0 0) &&& 1) != 0) = parity)
    (htweak : createTapTweak ((control.drop 1).take 32) (some (computeTaprootMerkleRoot control tapleafHash)) =
      some (program, parity)) :
    verifyTaprootCommitment control program tapleafHash = true := by
  rw [verifyTaprootCommitment_iff_createTapTweak]
  refine ⟨hc, by omega, ?_⟩
  rw [show program.take 32 = program from List.take_of_length_le (by omega), hpar]
  exact htweak

theorem verifyTaprootCommitment_wrong_parity (control1 control2 program tapleafHash : List UInt8)
    (hdrop : control1.drop 1 = control2.drop 1)
    (hlen : control1.length = control2.length)
    (hflip : (((control1.getD 0 0) &&& 1) != 0) = !(((control2.getD 0 0) &&& 1) != 0))
    (hok : verifyTaprootCommitment control1 program tapleafHash = true) :
    verifyTaprootCommitment control2 program tapleafHash = false := by
  rw [verifyTaprootCommitment_iff_createTapTweak] at hok
  cases h2 : verifyTaprootCommitment control2 program tapleafHash with
  | false => rfl
  | true =>
    rw [verifyTaprootCommitment_iff_createTapTweak] at h2
    have hroot : computeTaprootMerkleRoot control1 tapleafHash = computeTaprootMerkleRoot control2 tapleafHash := by
      unfold computeTaprootMerkleRoot
      rw [hlen]
      have hdrop_k : ∀ k, k ≥ 1 → control1.drop k = control2.drop k := by
        intro k hk
        have : k = 1 + (k - 1) := by omega
        rw [this, ← List.drop_drop, ← List.drop_drop, hdrop]
      have hnode : ∀ i, (control1.drop (33 + 32 * i)).take 32 = (control2.drop (33 + 32 * i)).take 32 := by
        intro i; rw [hdrop_k (33 + 32 * i) (by omega)]
      have hfold : ∀ (l : List Nat) (acc : List UInt8),
          l.foldl (fun k i => computeTapbranchHash k ((control1.drop (33 + 32 * i)).take 32)) acc =
          l.foldl (fun k i => computeTapbranchHash k ((control2.drop (33 + 32 * i)).take 32)) acc := by
        intro l
        induction l with
        | nil => intro acc; rfl
        | cons i rest ih => intro acc; simp only [List.foldl_cons, hnode i]; exact ih _
      exact hfold _ _
    have h2' : createTapTweak ((control1.drop 1).take 32) (some (computeTaprootMerkleRoot control1 tapleafHash)) =
        some (program.take 32, ((control2.getD 0 0) &&& 1) != 0) := by
      rw [hdrop, hroot]; exact h2.2.2
    have heq := hok.2.2.symm.trans h2'
    simp only [Option.some.injEq, Prod.mk.injEq] at heq
    have hpar := heq.2
    rw [hflip] at hpar
    cases (((control2.getD 0 0) &&& 1) != 0) <;> simp at hpar

theorem verifySchnorr_bad_size (sig pk msg : List UInt8)
    (h : sig.length ≠ 64 ∨ pk.length ≠ 32 ∨ msg.length ≠ 32) :
    verifySchnorr sig pk msg = false := by
  unfold verifySchnorr
  have hcond : (sig.length != 64 || pk.length != 32 || msg.length != 32) = true := by
    rcases h with h1 | h2 | h3
    · simp [bne, h1]
    · simp [bne, h2]
    · simp [bne, h3]
  simp [hcond]

theorem checkLowS_none (sig : List UInt8) (h : parseDerLax sig = none) :
    checkLowS sig = false := by
  simp [checkLowS, h]

theorem checkLowS_some (sig : List UInt8) (r s : Nat) (h : parseDerLax sig = some (r, s)) :
    checkLowS sig = decide (s ≤ halfN) := by
  simp [checkLowS, h]

end Secp256k1
