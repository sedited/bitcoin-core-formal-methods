namespace Minisketch

def fieldMod (bits : Nat) : Option UInt64 :=
  match bits with
  | 2 => some 3
  | 3 => some 3
  | 4 => some 3
  | 5 => some 5
  | 6 => some 3
  | 7 => some 3
  | 8 => some 27
  | 9 => some 3
  | 10 => some 9
  | 11 => some 5
  | 12 => some 9
  | 13 => some 27
  | 14 => some 33
  | 15 => some 3
  | 16 => some 43
  | 17 => some 9
  | 18 => some 9
  | 19 => some 39
  | 20 => some 9
  | 21 => some 5
  | 22 => some 3
  | 23 => some 33
  | 24 => some 27
  | 25 => some 9
  | 26 => some 27
  | 27 => some 39
  | 28 => some 3
  | 29 => some 5
  | 30 => some 3
  | 31 => some 9
  | 32 => some 141
  | 33 => some 1025
  | 34 => some 129
  | 35 => some 5
  | 36 => some 513
  | 37 => some 83
  | 38 => some 99
  | 39 => some 17
  | 40 => some 57
  | 41 => some 9
  | 42 => some 129
  | 43 => some 89
  | 44 => some 33
  | 45 => some 27
  | 46 => some 3
  | 47 => some 33
  | 48 => some 45
  | 49 => some 513
  | 50 => some 29
  | 51 => some 75
  | 52 => some 9
  | 53 => some 71
  | 54 => some 513
  | 55 => some 129
  | 56 => some 149
  | 57 => some 17
  | 58 => some 524289
  | 59 => some 149
  | 60 => some 3
  | 61 => some 39
  | 62 => some 536870913
  | 63 => some 3
  | 64 => some 27
  | _ => none

def fieldMask (bits : Nat) : UInt64 :=
  if bits >= 64 then 0xffffffffffffffff
  else (1 <<< bits.toUInt64) - 1

def fromUint64 (bits : Nat) (x : UInt64) : UInt64 :=
  x &&& fieldMask bits

def lfsrStep (bits : Nat) (mod : UInt64) (a : UInt64) : UInt64 :=
  let shifted := (a <<< 1) &&& fieldMask bits
  let topBit := if bits == 0 then 0 else (a >>> (bits - 1).toUInt64) &&& 1
  if topBit != 0 then shifted ^^^ mod else shifted

def gfMulLoop (bits : Nat) (mod : UInt64) : Nat → UInt64 → UInt64 → UInt64 → UInt64
  | 0, _, _, acc => acc
  | k + 1, a, b, acc =>
    let acc' := if (b &&& 1) != 0 then acc ^^^ a else acc
    gfMulLoop bits mod k (lfsrStep bits mod a) (b >>> 1) acc'

def gfMul (bits : Nat) (mod : UInt64) (a b : UInt64) : UInt64 :=
  gfMulLoop bits mod bits (a &&& fieldMask bits) (b &&& fieldMask bits) 0

def gfSqr (bits : Nat) (mod : UInt64) (a : UInt64) : UInt64 :=
  gfMul bits mod a a

def gfInvLoop (bits : Nat) (mod : UInt64) : Nat → UInt64 → UInt64 → UInt64
  | 0, _, acc => acc
  | k + 1, sq, acc =>
    let sq' := gfSqr bits mod sq
    gfInvLoop bits mod k sq' (gfMul bits mod acc sq')

def gfInv (bits : Nat) (mod : UInt64) (a : UInt64) : UInt64 :=
  let x := a &&& fieldMask bits
  if x == 0 || bits < 2 then 0
  else
    let sq := gfSqr bits mod x
    gfInvLoop bits mod (bits - 2) sq sq

def gfTraceLoop (bits : Nat) (mod : UInt64) : Nat → UInt64 → UInt64 → UInt64
  | 0, _, acc => acc
  | k + 1, cur, acc =>
    let sq := gfSqr bits mod cur
    gfTraceLoop bits mod k sq (acc ^^^ sq)

def gfTrace (bits : Nat) (mod : UInt64) (a : UInt64) : UInt64 :=
  let x := a &&& fieldMask bits
  if bits == 0 then 0
  else gfTraceLoop bits mod (bits - 1) x x

def gfFindTraceOneLoop (bits : Nat) (mod : UInt64) : Nat → UInt64 → Option UInt64
  | 0, _ => none
  | k + 1, cur =>
    if gfTrace bits mod cur == 1 then some cur
    else gfFindTraceOneLoop bits mod k (cur <<< 1)

def gfFindTraceOne (bits : Nat) (mod : UInt64) : Option UInt64 :=
  gfFindTraceOneLoop bits mod bits 1

def gfQrtLoop (bits : Nat) (mod : UInt64) : Nat → UInt64 → UInt64 → UInt64 → UInt64 → UInt64
  | 0, _, _, _, y => y
  | k + 1, d, ap, s, y =>
    let d' := gfSqr bits mod d
    let y' := y ^^^ gfMul bits mod d' s
    let ap' := gfSqr bits mod ap
    let s' := s ^^^ ap'
    gfQrtLoop bits mod k d' ap' s' y'

def gfQrt (bits : Nat) (mod : UInt64) (a : UInt64) : Option UInt64 :=
  let x := a &&& fieldMask bits
  if bits < 2 then none
  else
    match gfFindTraceOne bits mod with
    | none => none
    | some delta =>
      let y := gfQrtLoop bits mod (bits - 1) delta x x 0
      if (gfSqr bits mod y ^^^ y) == x then some y else none

end Minisketch
