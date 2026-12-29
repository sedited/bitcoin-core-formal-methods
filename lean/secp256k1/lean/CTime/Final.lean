import CTime.Schnorr

namespace CTime

open Field Group Scalar MagGen Top Sign

theorem fe_inv_ni (chk : Bool) (x1 x2 : Fe) (r1 r2 : Fe) (t1 t2 : List Ev)
    (h1 : fe_inv_L chk x1 = some (r1, t1)) (h2 : fe_inv_L chk x2 = some (r2, t2)) : t1 = t2 := by
  rw [tr_fe_inv chk x1 r1 t1 h1, tr_fe_inv chk x2 r2 t2 h2]

theorem scalar_inverse_ni (chk : Bool) (x1 x2 : Sc) (r1 r2 : Sc) (t1 t2 : List Ev)
    (h1 : scalar_inverse_L chk x1 = some (r1, t1)) (h2 : scalar_inverse_L chk x2 = some (r2, t2)) : t1 = t2 := by
  rw [tr_scalar_inverse chk x1 r1 t1 h1, tr_scalar_inverse chk x2 r2 t2 h2]

theorem ecmult_gen_ni (chk : Bool) (prec1 prec2 : List (List GeSt)) (ctx1 ctx2 : GenCtx) (n1 n2 : Sc) (r1 r2 : Gej)
    (t1 t2 : List Ev) (h1 : ecmult_gen_gej_L chk prec1 ctx1 n1 = some (r1, t1))
    (h2 : ecmult_gen_gej_L chk prec2 ctx2 n2 = some (r2, t2)) : t1 = t2 := by
  rw [tr_ecmult_gen_gej chk prec1 ctx1 n1 r1 t1 h1, tr_ecmult_gen_gej chk prec2 ctx2 n2 r2 t2 h2]

theorem ecmult_const_ni (chk : Bool) (a : Ge) (q1 q2 : Sc) (r1 r2 : Gej) (t1 t2 : List Ev)
    (h1 : ecmult_const_gej_L chk a q1 = some (r1, t1)) (h2 : ecmult_const_gej_L chk a q2 = some (r2, t2)) :
    t1 = t2 := by
  rw [tr_ecmult_const_gej chk a q1 r1 t1 h1, tr_ecmult_const_gej chk a q2 r2 t2 h2]

theorem nonce_rfc6979_ni (chk : Bool) (m1 m2 k1 k2 : List UInt8) (a1 a2 d1 d2 : Option (List UInt8)) (c : UInt32)
    (o1 o2 : Int × List UInt8) (t1 t2 : List Ev)
    (h1 : nonce_function_rfc6979_L chk m1 k1 a1 d1 c = some (o1, t1))
    (h2 : nonce_function_rfc6979_L chk m2 k2 a2 d2 c = some (o2, t2))
    (hk : keyLen k1 a1 d1 = keyLen k2 a2 d2) (ha : a1.isSome = a2.isSome) (hd : d1.isSome = d2.isSome) : t1 = t2 := by
  rw [(trq_nonce chk m1 k1 a1 d1 c o1 t1 h1).1, (trq_nonce chk m2 k2 a2 d2 c o2 t2 h2).1, nonceTrace, nonceTrace,
    hk, ha, hd]

theorem sig_sign_ni (chk : Bool) (ctx1 ctx2 : GenCtx) (s1 s2 m1 m2 n1 n2 : Sc) (hasRecid : Bool)
    (o1 o2 : Bool × Sc × Sc × Int) (t1 t2 : List Ev)
    (h1 : ecdsa_sig_sign_L chk ctx1 s1 m1 n1 hasRecid = some (o1, t1))
    (h2 : ecdsa_sig_sign_L chk ctx2 s2 m2 n2 hasRecid = some (o2, t2)) : t1 = t2 := by
  rw [tr_sig_sign chk ctx1 s1 m1 n1 hasRecid o1 t1 h1, tr_sig_sign chk ctx2 s2 m2 n2 hasRecid o2 t2 h2]

end CTime
