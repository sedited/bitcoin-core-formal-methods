import Sign.VecEcdsa

namespace Spec

theorem core_detsig2_exec :
    ecdsaAttemptE 0xb524c28b61c9b2c49b2c7dd4c2d75887abb78768c054bd7c01af4029f6c0d117 (hexv coreMsg) [] 0 =
      some (0x52d8a32079c11e79db95af63bb9600c5b04f21a9ca33dc129c2bfa8ac9dc1cd5,
        0x61d8ae5e0f6c1a16bde3719c64c2fd70e404b6428ab9a69566962e8771b5944d, 1) := by
  decide +kernel

theorem core_detsig2 :
    ecdsaSign 0xb524c28b61c9b2c49b2c7dd4c2d75887abb78768c054bd7c01af4029f6c0d117 (hexv coreMsg) [] 1 =
      some (0x52d8a32079c11e79db95af63bb9600c5b04f21a9ca33dc129c2bfa8ac9dc1cd5,
        0x61d8ae5e0f6c1a16bde3719c64c2fd70e404b6428ab9a69566962e8771b5944d, 1) := by
  simp only [ecdsaSign, List.range_one, List.findSome?_cons, ecdsaAttempt_eq, core_detsig2_exec]

end Spec
