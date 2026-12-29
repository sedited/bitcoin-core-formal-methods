import SecpOrder.Curve

namespace SecpOrder

open Spec (p n Gx Gy G Eb Pt p_prime n_prime seven_ne two_ne)

theorem cube_char_ne_one : Prime.powMod (p - 7) ((p - 1) / 3) p ≠ 1 := by decide +kernel

end SecpOrder
