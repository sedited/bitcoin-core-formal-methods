import Modinv.NormA
import Modinv.NormB

namespace Modinv

open Divsteps

theorem normalize_62_spec (chk : Bool) (r : S62) (sign : Int64) (mi : ModInfo) (hmi : MI mi)
    (hr : Limbs r) (hrl : Low r) (h1 : -2 * val mi.modulus < val r) (h2 : val r < val mi.modulus) :
    ∃ r', normalize_62 chk r sign mi = some r' ∧
      val r' = (if sign.toInt < 0 then -val r else val r) % val mi.modulus ∧ Low r' ∧ N62 r'.v4 := by
  by_cases hA : r.v4.toInt < 0 <;> by_cases hB : sign.toInt < 0
  · exact norm_tt chk r sign mi hmi hr hrl h1 h2 hA hB
  · exact norm_tf chk r sign mi hmi hr hrl h1 h2 hA hB
  · exact norm_ft chk r sign mi hmi hr hrl h1 h2 hA hB
  · exact norm_ff chk r sign mi hmi hr hrl h1 h2 hA hB

end Modinv
