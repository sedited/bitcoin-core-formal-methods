namespace Core

def at? (s : List UInt8) (i : Nat) : Option UInt8 := s[i]?

def is_valid_sig_encoding (sig : List UInt8) : Option Bool := do
  let n := sig.length
  if n < 9 then return false
  if n > 73 then return false
  let b0 ← at? sig 0
  if b0 ≠ 0x30 then return false
  let b1 ← at? sig 1
  if b1.toNat ≠ n - 3 then return false
  let lenR := (← at? sig 3).toNat
  if 5 + lenR ≥ n then return false
  let lenS := (← at? sig (5 + lenR)).toNat
  if lenR + lenS + 7 ≠ n then return false
  let b2 ← at? sig 2
  if b2 ≠ 0x02 then return false
  if lenR = 0 then return false
  let b4 ← at? sig 4
  if b4 &&& 0x80 ≠ 0 then return false
  if lenR > 1 then
    let b5 ← at? sig 5
    if b4 = 0 ∧ b5 &&& 0x80 = 0 then return false
  let bS ← at? sig (lenR + 4)
  if bS ≠ 0x02 then return false
  if lenS = 0 then return false
  let s0 ← at? sig (lenR + 6)
  if s0 &&& 0x80 ≠ 0 then return false
  if lenS > 1 then
    let s1 ← at? sig (lenR + 7)
    if s0 = 0 ∧ s1 &&& 0x80 = 0 then return false
  return true

end Core
