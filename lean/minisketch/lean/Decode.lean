import GF2
import Codec

namespace Minisketch

def polyTrimLoop : Nat → Array UInt64 → Array UInt64
  | 0, p => p
  | k + 1, p =>
    if h : p.size > 0 then
      if p[p.size - 1]'(Nat.sub_lt h Nat.zero_lt_one) == 0 then
        polyTrimLoop k p.pop
      else p
    else p

def polyTrim (p : Array UInt64) : Array UInt64 :=
  polyTrimLoop p.size p

def polyAdd (a b : Array UInt64) : Array UInt64 :=
  let n := max a.size b.size
  polyTrim (Array.ofFn fun (i : Fin n) => a.getD i.val 0 ^^^ b.getD i.val 0)

def polyEvalLoop (bits : Nat) (mod : UInt64) (p : Array UInt64) (x : UInt64) : Nat → UInt64 → UInt64
  | 0, acc => acc
  | k + 1, acc =>
    polyEvalLoop bits mod p x k (gfMul bits mod acc x ^^^ p.getD k 0)

def polyEval (bits : Nat) (mod : UInt64) (p : Array UInt64) (x : UInt64) : UInt64 :=
  polyEvalLoop bits mod p x p.size 0

def polyModStep (bits : Nat) (mod : UInt64) (divisor : Array UInt64) (val : Array UInt64) : Array UInt64 :=
  let modSize := divisor.size
  let term := val.getD (val.size - 1) 0
  let v := val.pop
  if term == 0 then v
  else
    let base := v.size + 1 - modSize
    Array.ofFn fun (i : Fin v.size) =>
      if i.val >= base then
        let j := i.val - base
        v[i.val]'i.isLt ^^^ gfMul bits mod term (divisor.getD j 0)
      else
        v[i.val]'i.isLt

def polyModLoop (bits : Nat) (mod : UInt64) (divisor : Array UInt64) : Nat → Array UInt64 → Array UInt64
  | 0, val => polyTrim val
  | k + 1, val =>
    if val.size < divisor.size then polyTrim val
    else polyModLoop bits mod divisor k (polyModStep bits mod divisor val)

def polyMod (bits : Nat) (mod : UInt64) (divisor val : Array UInt64) : Array UInt64 :=
  if divisor.size == 0 || val.size < divisor.size then polyTrim val
  else polyModLoop bits mod divisor (val.size - divisor.size + 1) val

def divModLoop (bits : Nat) (mod : UInt64) (divisor : Array UInt64) :
    Nat → Array UInt64 → Array UInt64 → Array UInt64 × Array UInt64
  | 0, val, q => (polyTrim q, polyTrim val)
  | k + 1, val, q =>
    if val.size < divisor.size then (polyTrim q, polyTrim val)
    else
      let term := val.getD (val.size - 1) 0
      let qIdx := val.size - divisor.size
      let q' := q.setIfInBounds qIdx term
      divModLoop bits mod divisor k (polyModStep bits mod divisor val) q'

def divMod (bits : Nat) (mod : UInt64) (divisor val : Array UInt64) : Array UInt64 × Array UInt64 :=
  if divisor.size == 0 || val.size < divisor.size then (#[], polyTrim val)
  else
    let qLen := val.size - divisor.size + 1
    divModLoop bits mod divisor qLen val (Array.replicate qLen 0)

def makeMonic (bits : Nat) (mod : UInt64) (a : Array UInt64) : Array UInt64 :=
  if h : a.size > 0 then
    let lead := a[a.size - 1]'(Nat.sub_lt h Nat.zero_lt_one)
    if lead == 0 || lead == 1 then a
    else
      let inv := gfInv bits mod lead
      Array.ofFn fun (i : Fin a.size) =>
        if i.val + 1 == a.size then 1
        else gfMul bits mod inv (a[i.val]'i.isLt)
  else a

def gcdLoop (bits : Nat) (mod : UInt64) : Nat → Array UInt64 → Array UInt64 → Array UInt64
  | 0, a, _ => a
  | k + 1, a, b =>
    if b.size == 0 then a
    else if b.size == 1 then #[1]
    else
      let b' := makeMonic bits mod b
      let r := polyMod bits mod b' a
      gcdLoop bits mod k b' r

def gcd (bits : Nat) (mod : UInt64) (a b : Array UInt64) : Array UInt64 :=
  let (x, y) := if a.size < b.size then (b, a) else (a, b)
  gcdLoop bits mod (x.size + y.size + 1) x y

def sqr (bits : Nat) (mod : UInt64) (p : Array UInt64) : Array UInt64 :=
  if p.size == 0 then #[]
  else
    let n := p.size * 2 - 1
    polyTrim (Array.ofFn fun (i : Fin n) =>
      if i.val % 2 == 1 then 0
      else gfSqr bits mod (p.getD (i.val / 2) 0))

def traceModLoop (bits : Nat) (mod : UInt64) (modulus : Array UInt64) (param : UInt64) :
    Nat → Array UInt64 → Array UInt64
  | 0, out => out
  | k + 1, out =>
    let sq := sqr bits mod out
    let sq' :=
      if sq.size < 2 then #[sq.getD 0 0, param]
      else sq.setIfInBounds 1 param
    traceModLoop bits mod modulus param k (polyMod bits mod modulus (polyTrim sq'))

def traceMod (bits : Nat) (mod : UInt64) (modulus : Array UInt64) (param : UInt64) : Array UInt64 :=
  if bits == 0 then #[]
  else
    let init := polyMod bits mod modulus (polyTrim #[0, param])
    traceModLoop bits mod modulus param (bits - 1) init

def findSplitLoop (bits : Nat) (mod : UInt64) (poly : Array UInt64) :
    Nat → Nat → UInt64 → Bool → Option (Array UInt64 × Nat × UInt64 × Bool)
  | 0, _, _, _ => none
  | rem + 1, iter, randv, fullyFact =>
    let tr := traceMod bits mod poly randv
    let checkOk :=
      if iter >= 1 && !fullyFact then
        let tr2 := polyAdd (sqr bits mod tr) tr
        (polyMod bits mod poly tr2).size == 0
      else true
    if !checkOk then none
    else
      let fullyFact' := if iter >= 1 && !fullyFact then true else fullyFact
      let randv' := lfsrStep bits mod randv
      let g := gcd bits mod tr poly
      if g.size != poly.size && g.size > 1 then
        some (g, rem, randv', fullyFact')
      else
        findSplitLoop bits mod poly rem (iter + 1) randv' fullyFact'

theorem findSplitLoop_lt (bits : Nat) (mod : UInt64) (poly : Array UInt64) :
    ∀ r i rv ff g r' rv' ff',
      findSplitLoop bits mod poly r i rv ff = some (g, r', rv', ff') → r' < r
  | 0, _, _, _, _, _, _, _, h => by simp [findSplitLoop] at h
  | m + 1, i, rv, ff, g, r', rv', ff', h => by
    simp [findSplitLoop] at h
    rcases h with ⟨_, h⟩
    split at h
    · cases h
      exact Nat.lt_succ_self m
    · exact Nat.lt_trans (findSplitLoop_lt bits mod poly m _ _ _ _ _ _ _ h) (Nat.lt_succ_self m)

def recFindRoots (bits : Nat) (mod : UInt64) (remDepth : Nat) (poly : Array UInt64)
    (fullyFact : Bool) (randv : UInt64) : Option (List UInt64) :=
  if poly.size <= 1 then none
  else if poly.size == 2 then
    some [poly.getD 0 0]
  else if poly.size == 3 then
    let c0 := poly.getD 0 0
    let c1 := poly.getD 1 0
    if c1 == 0 then none
    else
      let c1Inv := gfInv bits mod c1
      let input := gfMul bits mod c0 (gfSqr bits mod c1Inv)
      match gfQrt bits mod input with
      | none => none
      | some root =>
        let sol := gfMul bits mod root c1
        some [sol, sol ^^^ c1]
  else
    match remDepth with
    | 0 => none
    | rem + 1 =>
      match _hsplit : findSplitLoop bits mod poly (rem + 1) 0 randv fullyFact with
      | none => none
      | some (g, rem', randv', fullyFact') =>
        let gMonic := makeMonic bits mod g
        let (q, _) := divMod bits mod gMonic poly
        let qMonic := makeMonic bits mod q
        match recFindRoots bits mod rem' qMonic fullyFact' randv' with
        | none => none
        | some r1 =>
          match recFindRoots bits mod rem' gMonic true randv' with
          | none => none
          | some r2 => some (r1 ++ r2)
termination_by remDepth
decreasing_by
  all_goals exact findSplitLoop_lt bits mod poly (rem + 1) 0 randv fullyFact g rem' randv' fullyFact' _hsplit

def findRoots (bits : Nat) (mod : UInt64) (poly : Array UInt64) (basis : UInt64) : Option (List UInt64) :=
  if poly.size == 0 || basis == 0 then none
  else if poly.size == 1 then some []
  else
    match recFindRoots bits mod bits poly false basis with
    | none => none
    | some roots =>
      if roots.length + 1 == poly.size then some roots else none

def discrepancyLoop (bits : Nat) (mod : UInt64) (syndromes current : Array UInt64) (n : Nat) :
    Nat → UInt64 → UInt64
  | 0, acc => acc
  | k + 1, acc =>
    let i := k + 1
    let term := gfMul bits mod (syndromes.getD (n - i) 0) (current.getD i 0)
    discrepancyLoop bits mod syndromes current n k (acc ^^^ term)

def bmUpdatePoly (bits : Nat) (mod : UInt64) (current prev : Array UInt64) (x : Nat) (factor : UInt64) :
    Array UInt64 :=
  Array.ofFn fun (i : Fin current.size) =>
    if i.val >= x && i.val - x < prev.size then
      current[i.val]'i.isLt ^^^ gfMul bits mod factor (prev.getD (i.val - x) 0)
    else
      current[i.val]'i.isLt

def berlekampMasseyLoop (bits : Nat) (mod : UInt64) (syndromes : Array UInt64) (maxDegree : Nat) :
    Nat → Nat → Array UInt64 → Array UInt64 → UInt64 → Option (Array UInt64)
  | 0, _, current, _, _ =>
    if current.size > 0 && current.getD (current.size - 1) 0 != 0 then some current
    else none
  | rem + 1, n, current, prev, b =>
    let d0 := syndromes.getD n 0
    let disc := discrepancyLoop bits mod syndromes current n (current.size - 1) d0
    if disc == 0 then
      berlekampMasseyLoop bits mod syndromes maxDegree rem (n + 1) current prev b
    else
      let x := n + 1 - (current.size - 1) - (prev.size - 1)
      let bInv := gfInv bits mod b
      let doSwap := 2 * (current.size - 1) <= n
      if doSwap && prev.size + x - 1 > maxDegree then
        none
      else
        let factor := gfMul bits mod disc bInv
        let resized :=
          if doSwap then
            Array.ofFn fun (i : Fin (prev.size + x)) => current.getD i.val 0
          else current
        let current' := bmUpdatePoly bits mod resized prev x factor
        let (prev', b') := if doSwap then (current, disc) else (prev, b)
        berlekampMasseyLoop bits mod syndromes maxDegree rem (n + 1) current' prev' b'

def berlekampMassey (bits : Nat) (mod : UInt64) (syndromes : Array UInt64) (maxDegree : Nat) :
    Option (Array UInt64) :=
  berlekampMasseyLoop bits mod syndromes maxDegree syndromes.size 0 #[1] #[1] 1

def reconstructAllSyndromesLoop (bits : Nat) (mod : UInt64) (oddSyndromes : Array UInt64) :
    Nat → Nat → Array UInt64 → Array UInt64
  | 0, _, acc => acc
  | rem + 1, i, acc =>
    let oddVal := oddSyndromes.getD i 0
    let acc1 := acc.setIfInBounds (2 * i) oddVal
    let evenVal := gfSqr bits mod (acc1.getD i 0)
    let acc2 := acc1.setIfInBounds (2 * i + 1) evenVal
    reconstructAllSyndromesLoop bits mod oddSyndromes rem (i + 1) acc2

def reconstructAllSyndromes (bits : Nat) (mod : UInt64) (oddSyndromes : Array UInt64) : Array UInt64 :=
  let init := Array.replicate (oddSyndromes.size * 2) 0
  reconstructAllSyndromesLoop bits mod oddSyndromes oddSyndromes.size 0 init

def decode (s : Sketch) (maxCount : Nat) : Option (List UInt64) :=
  let allSyndromes := reconstructAllSyndromes s.bits s.mod s.syndromes
  match berlekampMassey s.bits s.mod allSyndromes maxCount with
  | none => none
  | some poly =>
    if poly.size == 0 then none
    else if poly.size == 1 then some []
    else if poly.size > 1 + maxCount then none
    else
      match findRoots s.bits s.mod poly.reverse 1 with
      | none => none
      | some roots =>
        if roots.isEmpty then none else some roots

end Minisketch
