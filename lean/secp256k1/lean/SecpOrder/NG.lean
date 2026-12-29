import SecpOrder.Exec

namespace SecpOrder

open Spec (p n Gx Gy G Eb Pt p_prime n_prime seven_ne two_ne)

theorem mulN_n_G : mulN 256 n (some (Gx, Gy)) = none := by decide +kernel

end SecpOrder
