namespace Minisketch

def countBitsLoop : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, x =>
    if x == 0 then 0
    else 1 + countBitsLoop k (x >>> 1)

def countBits (x : Nat) : Nat :=
  countBitsLoop 32 (x % (1 <<< 32))

private def log2FactTable : Array Nat :=
  #[0, 4, 9, 13, 18, 22, 26, 30, 34, 37, 41, 45, 48, 52, 55, 58, 62, 65, 68,
    71, 74, 77, 80, 82, 85, 88, 90, 93, 96, 98, 101, 103]

def log2Factorial (x : Nat) : Nat :=
  let x32 := x % (1 <<< 32)
  let bits := countBits x32
  if bits == 0 then 0
  else
    let shifted := (x32 <<< (32 - bits)) % (1 <<< 32)
    let idx := (shifted >>> 26) &&& 31
    let l2_106 := 106 * (bits - 1) + log2FactTable.getD idx 0
    let pos := 418079 * (2 * x32 + 1) * l2_106 + 117504694 + (if x32 < 3 then 88632748 else 0)
    (pos - 127870026 * x32) / 88632748

private def add5Table : Array Nat :=
  #[1, 1, 1, 1, 2, 2, 2, 3, 4, 4, 5, 5, 6, 7, 8, 8, 9, 10, 10, 10, 11, 11, 11, 12, 12, 12, 12]

private def add6Table : Array Nat :=
  #[1, 0, 0, 0, 1, 1, 1, 2, 2, 2, 2, 3, 3, 4, 4, 4, 5, 6, 6, 6, 7, 8, 8, 10, 10, 11, 12, 12,
    13, 14, 15, 15, 16, 17, 18, 18, 19, 20, 20, 21, 21, 22, 22, 23, 23, 23, 24, 24, 24, 24]

private def add7Table : Array Nat :=
  #[1, 0, 0, 0, 0, 1, 0, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 4, 4, 4, 5, 5, 5, 6, 6, 7, 7,
    8, 7, 8, 9, 9, 9, 10, 11, 11, 12, 12, 13, 13, 15, 15, 15, 16, 17, 17, 18, 19, 20, 20]

private def add8Table : Array Nat :=
  #[1, 0, 1, 0, 0, 0, 0, 1, 1, 1, 1, 1, 2, 1, 1, 2, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 3, 4, 4, 5,
    4, 5, 5, 5, 6, 6, 6, 6, 7, 7, 7, 8, 8, 8, 8, 9, 9]

private def add9Table : Array Nat :=
  #[1, 0, 0, 0, 0, 0, 0, 1, 0, 1, 1, 1, 0, 1, 1, 1, 2, 1, 1, 1, 2, 2, 2, 2, 1, 2, 2, 2, 2, 2,
    3, 2, 3, 3, 3, 3, 4, 3, 3, 4, 4, 4, 4]

def baseFPBits (bits capacity : Nat) : Nat :=
  if capacity == 0 then 0
  else
    let (ret0, cap) :=
      if bits < 32 && capacity >= (1 <<< bits) then
        (bits * (capacity - (1 <<< bits) + 1), (1 <<< bits) - 1)
      else
        (0, capacity)
    let ret := ret0 + log2Factorial cap
    match bits with
    | 2 => ret + (if cap <= 2 then 0 else 1)
    | 3 => ret + (if cap <= 2 then 0 else (0x2a5 >>> (2 * (cap - 3))) &&& 3)
    | 4 => ret + (if cap <= 3 then 0 else (0xb6d91a449 >>> (3 * (cap - 4))) &&& 7)
    | 5 => ret + (if cap <= 4 then 0 else add5Table.getD (cap - 5) 0)
    | 6 => ret + (if cap <= 4 then 0 else if cap > 54 then 25 else add6Table.getD (cap - 5) 0)
    | 7 => ret + (if cap <= 4 then 0 else if cap > 57 then 21 else add7Table.getD (cap - 5) 0)
    | 8 => ret + (if cap <= 9 then 0 else if cap > 56 then 10 else add8Table.getD (cap - 10) 0)
    | 9 => ret + (if cap <= 11 then 0 else if cap > 54 then 5 else add9Table.getD (cap - 12) 0)
    | 10 => ret + (if cap <= 21 then 0 else if cap > 50 then 2 else (0x1a6665545555041 >>> (2 * (cap - 22))) &&& 3)
    | 11 => ret + (if cap <= 21 then 0 else if cap > 45 then 1 else (0x5b3dc1 >>> (cap - 22)) &&& 1)
    | 12 => ret + (if cap <= 21 then 0 else if cap > 57 then 0 else (0xe65522041 >>> (cap - 22)) &&& 1)
    | 13 => ret + (if cap <= 27 then 0 else if cap > 55 then 0 else (0x8904081 >>> (cap - 28)) &&& 1)
    | 14 => ret + (if cap <= 47 then 0 else if cap > 48 then 0 else 1)
    | _ => ret

def computeCapacity (bits maxElements fpbits : Nat) : Nat :=
  if bits == 0 then 0
  else if maxElements > 0xffffffff then maxElements
  else
    let base := baseFPBits bits maxElements
    if base >= fpbits then maxElements
    else maxElements + (fpbits - base + bits - 1) / bits

def computeMaxElementsLoop (bits capacity fpbits maxElements : Nat) : Nat :=
  let capFor := computeCapacity bits maxElements fpbits
  if capFor <= capacity then maxElements
  else
    let adjust := capFor - capacity
    if maxElements < adjust then 0
    else computeMaxElementsLoop bits capacity fpbits (maxElements - adjust)
termination_by maxElements
decreasing_by omega

def computeMaxElements (bits capacity fpbits : Nat) : Nat :=
  if bits == 0 then 0
  else if capacity > 0xffffffff then capacity
  else computeMaxElementsLoop bits capacity fpbits capacity

end Minisketch
