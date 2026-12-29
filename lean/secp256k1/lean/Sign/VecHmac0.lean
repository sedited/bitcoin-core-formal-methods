import Sign.Spec
import Spec.Vec

namespace Spec

theorem hmac_vec0 : hmacSha256 (hexv
    "0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b")
    (hexv "4869205468657265") =
    hexv "b0344c61d8db38535ca8afceaf0bf12b881dc200c9833da726e9376c2e32cff7" := by
  decide +kernel

theorem hmac_vec1 : hmacSha256 (hexv
    "4a656665")
    (hexv "7768617420646f2079612077616e7420666f72206e6f7468696e673f") =
    hexv "5bdcc146bf60754e6a042426089575c75a003f089d2739839dec58b964ec3843" := by
  decide +kernel

end Spec
