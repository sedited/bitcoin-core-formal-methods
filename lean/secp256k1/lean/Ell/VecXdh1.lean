import Ell.VecBase

namespace Spec

def xdh1_0 : List (String × String × String × Bool × String) := [
    ("a6ec25127ca1aa4cf16b20084ba1e6516baae4d32422288e9b36d8bddd2de35a", "ffffffffffffffffffffffffffffffffffffffffffffffffffffffff053d7ecca53e33e185a8b9be4e7699a97c6ff4c795522e5918ab7cd6b6884f67e683f3dc", "ffffffffffffffffffffffffffffffffffffffffffffffffffffffffa7730be30000000000000000000000000000000000000000000000000000000000000000", true, "dd210aa6629f20bb328e5d89daa6eb2ac3d1c658a725536ff154f31b536c23b2")]

theorem xdh1_0_exec : xdhCheck xdh1_0 = true := by
  decide +kernel

theorem xdh1_0_spec : ∀ v ∈ xdh1_0,
    v2Ecdh (beNat (hexv v.1)) (hexv v.2.2.1) (hexv v.2.1) v.2.2.2.1 = some (hexv v.2.2.2.2) :=
  xdh_of_exec xdh1_0 xdh1_0_exec

def xdh1_1 : List (String × String × String × Bool × String) := [
    ("0af952659ed76f80f585966b95ab6e6fd68654672827878684c8b547b1b94f5a", "ffffffffffffffffffffffffffffffffffffffffffffffffffffffffc81017fd92fd31637c26c906b42092e11cc0d3afae8d9019d2578af22735ce7bc469c72d", "9652d78baefc028cd37a6a92625b8b8f85fde1e4c944ad3f20e198bef8c02f19fffffffffffffffffffffffffffffffffffffffffffffffffffffffff2e91870", false, "3568f2aea2e14ef4ee4a3c2a8b8d31bc5e3187ba86db10739b4ff8ec92ff6655")]

theorem xdh1_1_exec : xdhCheck xdh1_1 = true := by
  decide +kernel

theorem xdh1_1_spec : ∀ v ∈ xdh1_1,
    v2Ecdh (beNat (hexv v.1)) (hexv v.2.2.1) (hexv v.2.1) v.2.2.2.1 = some (hexv v.2.2.2.2) :=
  xdh_of_exec xdh1_1 xdh1_1_exec

def xdh1_2 : List (String × String × String × Bool × String) := [
    ("f90e080c64b05824c5a24b2501d5aeaf08af3872ee860aa80bdcd430f7b63494", "ffffffffffffffffffffffffffffffffffffffffffffffffffffffff115173765dc202cf029ad3f15479735d57697af12b0131dd21430d5772e4ef11474d58b9", "12a50f3fafea7c1eeada4cf8d33777704b77361453afc83bda91eef349ae044d20126c6200547ea5a6911776c05dee2a7f1a9ba7dfbabbbd273c3ef29ef46e46", true, "e25461fb0e4c162e18123ecde88342d54d449631e9b75a266fd9260c2bb2f41d")]

theorem xdh1_2_exec : xdhCheck xdh1_2 = true := by
  decide +kernel

theorem xdh1_2_spec : ∀ v ∈ xdh1_2,
    v2Ecdh (beNat (hexv v.1)) (hexv v.2.2.1) (hexv v.2.1) v.2.2.2.1 = some (hexv v.2.2.2.2) :=
  xdh_of_exec xdh1_2 xdh1_2_exec

end Spec
