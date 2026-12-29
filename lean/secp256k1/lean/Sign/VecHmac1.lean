import Sign.Spec
import Spec.Vec

namespace Spec

theorem hmac_vec2 : hmacSha256 (hexv
    "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa")
    (hexv "dddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddd") =
    hexv "773ea91e36800e46854db8ebd09181a72959098b3ef8c122d9635514ced565fe" := by
  decide +kernel

theorem hmac_vec3 : hmacSha256 (hexv
    "0102030405060708090a0b0c0d0e0f10111213141516171819")
    (hexv "cdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcd") =
    hexv "82558a389a443c0ea4cc819899f2083a85f0faa3e578f8077a2e3ff46729665b" := by
  decide +kernel

end Spec
