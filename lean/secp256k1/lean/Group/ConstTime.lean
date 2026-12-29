import Group.Impl

namespace Group

open Field Modinv

def fe_one : Fe := feConst 1

def gej_add_ge_impl (chk : Bool) (a : Gej) (b : Ge) : Option Gej := do
  vcheck chk (b.infinity == 0)
  let zz ← fe_sqr chk a.z
  let u1 := a.x
  let u2 ← fe_mul chk b.x zz
  let s1 := a.y
  let s2 ← fe_mul chk b.y zz
  let s2 ← fe_mul chk s2 a.z
  let t ← fe_add chk u1 u2
  let m ← fe_add chk s1 s2
  let rr ← fe_sqr chk t
  let m_alt ← fe_negate_unchecked chk u2 1
  let tt ← fe_mul chk u1 m_alt
  let rr ← fe_add chk rr tt
  let degenerate ← fe_normalizes_to_zero chk m
  let rr_alt ← fe_mul_int_unchecked chk s1 2
  let m_alt ← fe_add chk m_alt u1
  let rr_alt ← fe_cmov chk rr_alt rr (if degenerate then 0 else 1)
  let m_alt ← fe_cmov chk m_alt m (if degenerate then 0 else 1)
  let n ← fe_sqr chk m_alt
  let q ← fe_negate_unchecked chk t (GEJ_X_MAX + 1)
  let q ← fe_mul chk q n
  let n ← fe_sqr chk n
  let n ← fe_cmov chk n m (if degenerate then 1 else 0)
  let t ← fe_sqr chk rr_alt
  let rz ← fe_mul chk a.z m_alt
  let t ← fe_add chk t q
  let rx := t
  let t ← fe_mul_int_unchecked chk t 2
  let t ← fe_add chk t q
  let t ← fe_mul chk t rr_alt
  let t ← fe_add chk t n
  let ry ← fe_negate_unchecked chk t (GEJ_Y_MAX + 2)
  let ry ← fe_half chk ry
  let rx ← fe_cmov chk rx b.x a.infinity
  let ry ← fe_cmov chk ry b.y a.infinity
  let rz ← fe_cmov chk rz fe_one a.infinity
  let inf ← fe_normalizes_to_zero chk rz
  pure ⟨rx, ry, rz, if inf then 1 else 0⟩

def gej_add_ge (chk : Bool) (a : Gej) (b : Ge) : Option Gej := do
  gej_verify chk a
  ge_verify chk b
  let r ← gej_add_ge_impl chk a b
  gej_verify chk r
  pure r

end Group
