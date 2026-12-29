namespace Divsteps

structure St where
  zeta : Int64
  f : UInt64
  g : UInt64
  u : UInt64
  v : UInt64
  q : UInt64
  r : UInt64

def step (s : St) : St :=
  let c1 : UInt64 := (s.zeta >>> 63).toUInt64
  let mask1 := c1
  let c2 := s.g &&& 1
  let mask2 := -c2
  let x := (s.f ^^^ mask1) - mask1
  let y := (s.u ^^^ mask1) - mask1
  let z := (s.v ^^^ mask1) - mask1
  let g := s.g + (x &&& mask2)
  let q := s.q + (y &&& mask2)
  let r := s.r + (z &&& mask2)
  let mask1 := mask1 &&& mask2
  let zeta := ((s.zeta.toUInt64 ^^^ mask1) - 1).toInt64
  let f := s.f + (g &&& mask1)
  let u := s.u + (q &&& mask1)
  let v := s.v + (r &&& mask1)
  ⟨zeta, f, g >>> 1, u <<< 1, v <<< 1, q, r⟩

def init (zeta : Int64) (f0 g0 : UInt64) : St := ⟨zeta, f0, g0, 8, 0, 0, 8⟩

def loop (i : Nat) (s : St) : St :=
  if i < 62 then loop (i + 1) (step s) else s
termination_by 62 - i

structure Trans where
  u : Int64
  v : Int64
  q : Int64
  r : Int64

def divsteps_59 (zeta : Int64) (f0 g0 : UInt64) : Int64 × Trans :=
  let s := loop 3 (init zeta f0 g0)
  (s.zeta, ⟨s.u.toInt64, s.v.toInt64, s.q.toInt64, s.r.toInt64⟩)

end Divsteps
