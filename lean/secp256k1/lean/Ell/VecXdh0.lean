import Ell.VecBase

namespace Spec

def xdh0_0 : List (String × String × String × Bool × String) := [
    ("61062ea5071d800bbfd59e2e8b53d47d194b095ae5a4df04936b49772ef0d4d7", "ec0adff257bbfe500c188c80b4fdd640f6b45a482bbc15fc7cef5931deff0aa186f6eb9bba7b85dc4dcc28b28722de1e3d9108b985e2967045668f66098e475b", "a4a94dfce69b4a2a0a099313d10f9f7e7d649d60501c9e1d274c300e0d89aafaffffffffffffffffffffffffffffffffffffffffffffffffffffffff8faf88d5", true, "c6992a117f5edbea70c3f511d32d26b9798be4b81a62eaee1a5acaa8459a3592")]

theorem xdh0_0_exec : xdhCheck xdh0_0 = true := by
  decide +kernel

theorem xdh0_0_spec : ∀ v ∈ xdh0_0,
    v2Ecdh (beNat (hexv v.1)) (hexv v.2.2.1) (hexv v.2.1) v.2.2.2.1 = some (hexv v.2.2.2.2) :=
  xdh_of_exec xdh0_0 xdh0_0_exec

def xdh0_1 : List (String × String × String × Bool × String) := [
    ("1f9c581b35231838f0f17cf0c979835baccb7f3abbbb96ffcc318ab71e6e126f", "a1855e10e94e00baa23041d916e259f7044e491da6171269694763f018c7e63693d29575dcb464ac816baa1be353ba12e3876cba7628bd0bd8e755e721eb0140", "fffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffc2f0000000000000000000000000000000000000000000000000000000000000000", false, "a0138f564f74d0ad70bc337dacc9d0bf1d2349364caf1188a1e6e8ddb3b7b184")]

theorem xdh0_1_exec : xdhCheck xdh0_1 = true := by
  decide +kernel

theorem xdh0_1_spec : ∀ v ∈ xdh0_1,
    v2Ecdh (beNat (hexv v.1)) (hexv v.2.2.1) (hexv v.2.1) v.2.2.2.1 = some (hexv v.2.2.2.2) :=
  xdh_of_exec xdh0_1 xdh0_1_exec

def xdh0_2 : List (String × String × String × Bool × String) := [
    ("0286c41cd30913db0fdff7a64ebda5c8e3e7cef10f2aebc00a7650443cf4c60d", "d1ee8a93a01130cbf299249a258f94feb5f469e7d0f2f28f69ee5e9aa8f9b54a60f2c3ff2d023634ec7f4127a96cc11662e402894cf1f694fb9a7eaa5f1d9244", "ffffffffffffffffffffffffffffffffffffffffffffffffffffffff22d5e441524d571a52b3def126189d3f416890a99d4da6ede2b0cde1760ce2c3f98457ae", true, "250b93570d411149105ab8cb0bc5079914906306368c23e9d77c2a33265b994c")]

theorem xdh0_2_exec : xdhCheck xdh0_2 = true := by
  decide +kernel

theorem xdh0_2_spec : ∀ v ∈ xdh0_2,
    v2Ecdh (beNat (hexv v.1)) (hexv v.2.2.1) (hexv v.2.1) v.2.2.2.1 = some (hexv v.2.2.2.2) :=
  xdh_of_exec xdh0_2 xdh0_2_exec

def xdh0_3 : List (String × String × String × Bool × String) := [
    ("6c77432d1fda31e9f942f8af44607e10f3ad38a65f8a4bddae823e5eff90dc38", "d2685070c1e6376e633e825296634fd461fa9e5bdf2109bcebd735e5a91f3e587c5cb782abb797fbf6bb5074fd1542a474f2a45b673763ec2db7fb99b737bbb9", "56bd0c06f10352c3a1a9f4b4c92f6fa2b26df124b57878353c1fc691c51abea77c8817daeeb9fa546b77c8daf79d89b22b0e1b87574ece42371f00237aa9d83a", false, "1918b741ef5f9d1d7670b050c152b4a4ead2c31be9aecb0681c0cd4324150853")]

theorem xdh0_3_exec : xdhCheck xdh0_3 = true := by
  decide +kernel

theorem xdh0_3_spec : ∀ v ∈ xdh0_3,
    v2Ecdh (beNat (hexv v.1)) (hexv v.2.2.1) (hexv v.2.1) v.2.2.2.1 = some (hexv v.2.2.2.2) :=
  xdh_of_exec xdh0_3 xdh0_3_exec

end Spec
