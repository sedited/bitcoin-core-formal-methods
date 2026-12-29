namespace GTable

def P : Nat := 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F

def fsub (a b : Nat) : Nat := (a + P - b % P) % P
def fmul (a b : Nat) : Nat := a * b % P
def fadd (a b : Nat) : Nat := (a + b) % P

def onCurve (x y : Nat) : Bool := fmul y y == fadd (fmul (fmul x x) x) 7

def addOk (x1 y1 xd yd x3 y3 : Nat) : Bool :=
  let u := fsub xd x1
  let t := fsub yd y1
  x1 < P && y1 < P && x3 < P && y3 < P && u != 0 &&
  fmul (fadd (fadd x3 x1) xd) (fmul u u) == fmul t t &&
  fmul (fadd y3 y1) u == fmul t (fsub x1 x3)

def dblOk (x1 y1 x3 y3 : Nat) : Bool :=
  let l := fmul 3 (fmul x1 x1)
  let m := fmul 2 y1
  x1 < P && y1 < P && x3 < P && y3 < P && m != 0 &&
  fmul (fadd x3 (fmul 2 x1)) (fmul m m) == fmul l l &&
  fmul (fadd y3 y1) m == fmul l (fsub x1 x3)

def chainOk (d : Nat × Nat) : Nat × Nat → List (Nat × Nat) → Bool
  | _, [] => true
  | p, q :: rest => addOk p.1 p.2 d.1 d.2 q.1 q.2 && chainOk d q rest

structure J where
  X : Nat
  Y : Nat
  Z : Nat

def jdbl (a : J) : J :=
  let s := fmul a.Y a.Y
  let m := fmul 3 (fmul a.X a.X)
  let t := fmul 4 (fmul a.X s)
  let x3 := fsub (fmul m m) (fmul 2 t)
  let y3 := fsub (fmul m (fsub t x3)) (fmul 8 (fmul s s))
  ⟨x3, y3, fmul 2 (fmul a.Y a.Z)⟩

def jiter : Nat → J → J
  | 0, a => a
  | k + 1, a => jiter k (jdbl a)

def jeqAffine (a : J) (x y : Nat) : Bool :=
  let z2 := fmul a.Z a.Z
  a.Z % P != 0 && a.X % P == fmul x z2 && a.Y % P == fmul y (fmul z2 a.Z)

end GTable
