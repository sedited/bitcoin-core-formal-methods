import Ell.VecBase

namespace Spec

def dec0_0 : List (String × ℕ) := [
    ("00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000", 0xedd1fd3e327ce90cc7a3542614289aee9682003e9cf7dcc9cf2ca9743be5aa0c),
    ("000000000000000000000000000000000000000000000000000000000000000001d3475bf7655b0fb2d852921035b2ef607f49069b97454e6795251062741771", 0xb5da00b73cd6560520e7c364086e7cd23a34bf60d0e707be9fc34d4cd5fdfa2c),
    ("000000000000000000000000000000000000000000000000000000000000000082277c4a71f9d22e66ece523f8fa08741a7c0912c66a69ce68514bfd3515b49f", 0xf482f2e241753ad0fb89150d8491dc1e34ff0b8acfbb442cfe999e2e5e6fd1d2),
    ("00000000000000000000000000000000000000000000000000000000000000008421cc930e77c9f514b6915c3dbe2a94c6d8f690b5b739864ba6789fb8a55dd0", 0x9f59c40275f5085a006f05dae77eb98c6fd0db1ab4a72ac47eae90a4fc9e57e0)]

theorem dec0_0_exec : decCheck dec0_0 = true := by
  decide +kernel

theorem dec0_0_spec : ∀ v ∈ dec0_0,
    xswiftec (beNat ((hexv v.1).take 32) : F) (beNat ((hexv v.1).drop 32) : F) = (v.2 : F) :=
  dec_of_exec dec0_0 dec0_0_exec

def dec0_1 : List (String × ℕ) := [
    ("0000000000000000000000000000000000000000000000000000000000000000bde70df51939b94c9c24979fa7dd04ebd9b3572da7802290438af2a681895441", 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa9fffffd6b),
    ("0000000000000000000000000000000000000000000000000000000000000000d19c182d2759cd99824228d94799f8c6557c38a1c0d6779b9d4b729c6f1ccc42", 0x70720db7e238d04121f5b1afd8cc5ad9d18944c6bdc94881f502b7a3af3aecff),
    ("0000000000000000000000000000000000000000000000000000000000000000fffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffc2f", 0xedd1fd3e327ce90cc7a3542614289aee9682003e9cf7dcc9cf2ca9743be5aa0c),
    ("0000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffff2664bbd5", 0x50873db31badcc71890e4f67753a65757f97aaa7dd5f1e82b753ace32219064b)]

theorem dec0_1_exec : decCheck dec0_1 = true := by
  decide +kernel

theorem dec0_1_spec : ∀ v ∈ dec0_1,
    xswiftec (beNat ((hexv v.1).take 32) : F) (beNat ((hexv v.1).drop 32) : F) = (v.2 : F) :=
  dec_of_exec dec0_1 dec0_1_exec

def dec0_2 : List (String × ℕ) := [
    ("0000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffff7028de7d", 0x1eea9cc59cfcf2fa151ac6c274eea4110feb4f7b68c5965732e9992e976ef68e),
    ("0000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffcbcfb7e7", 0x12303941aedc208880735b1f1795c8e55be520ea93e103357b5d2adb7ed59b8e),
    ("0000000000000000000000000000000000000000000000000000000000000000fffffffffffffffffffffffffffffffffffffffffffffffffffffffff3113ad9", 0x7eed6b70e7b0767c7d7feac04e57aa2a12fef5e0f48f878fcbb88b3b6b5e0783),
    ("0a2d2ba93507f1df233770c2a797962cc61f6d15da14ecd47d8d27ae1cd5f8530000000000000000000000000000000000000000000000000000000000000000", 0x532167c11200b08c0e84a354e74dcc40f8b25f4fe686e30869526366278a0688)]

theorem dec0_2_exec : decCheck dec0_2 = true := by
  decide +kernel

theorem dec0_2_spec : ∀ v ∈ dec0_2,
    xswiftec (beNat ((hexv v.1).take 32) : F) (beNat ((hexv v.1).drop 32) : F) = (v.2 : F) :=
  dec_of_exec dec0_2 dec0_2_exec

def dec0_3 : List (String × ℕ) := [
    ("0a2d2ba93507f1df233770c2a797962cc61f6d15da14ecd47d8d27ae1cd5f853fffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffc2f", 0x532167c11200b08c0e84a354e74dcc40f8b25f4fe686e30869526366278a0688),
    ("0ffde9ca81d751e9cdaffc1a50779245320b28996dbaf32f822f20117c22fbd6c74d99efceaa550f1ad1c0f43f46e7ff1ee3bd0162b7bf55f2965da9c3450646", 0x74e880b3ffd18fe3cddf7902522551ddf97fa4a35a3cfda8197f947081a57b8f),
    ("0ffde9ca81d751e9cdaffc1a50779245320b28996dbaf32f822f20117c22fbd6ffffffffffffffffffffffffffffffffffffffffffffffffffffffff156ca896", 0x377b643fce2271f64e5c8101566107c1be4980745091783804f654781ac9217c),
    ("123658444f32be8f02ea2034afa7ef4bbe8adc918ceb49b12773b625f490b368ffffffffffffffffffffffffffffffffffffffffffffffffffffffff8dc5fe11", 0xed16d65cf3a9538fcb2c139f1ecbc143ee14827120cbc2659e667256800b8142)]

theorem dec0_3_exec : decCheck dec0_3 = true := by
  decide +kernel

theorem dec0_3_spec : ∀ v ∈ dec0_3,
    xswiftec (beNat ((hexv v.1).take 32) : F) (beNat ((hexv v.1).drop 32) : F) = (v.2 : F) :=
  dec_of_exec dec0_3 dec0_3_exec

def dec0_4 : List (String × ℕ) := [
    ("146f92464d15d36e35382bd3ca5b0f976c95cb08acdcf2d5b3570617990839d7ffffffffffffffffffffffffffffffffffffffffffffffffffffffff3145e93b", 0x0d5cd840427f941f65193079ab8e2e83024ef2ee7ca558d88879ffd879fb6657),
    ("15fdf5cf09c90759add2272d574d2bb5fe1429f9f3c14c65e3194bf61b82aa73ffffffffffffffffffffffffffffffffffffffffffffffffffffffff04cfd906", 0x16d0e43946aec93f62d57eb8cde68951af136cf4b307938dd1447411e07bffe1),
    ("1f67edf779a8a649d6def60035f2fa22d022dd359079a1a144073d84f19b92d50000000000000000000000000000000000000000000000000000000000000000", 0x025661f9aba9d15c3118456bbe980e3e1b8ba2e047c737a4eb48a040bb566f6c),
    ("1f67edf779a8a649d6def60035f2fa22d022dd359079a1a144073d84f19b92d5fffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffc2f", 0x025661f9aba9d15c3118456bbe980e3e1b8ba2e047c737a4eb48a040bb566f6c)]

theorem dec0_4_exec : decCheck dec0_4 = true := by
  decide +kernel

theorem dec0_4_spec : ∀ v ∈ dec0_4,
    xswiftec (beNat ((hexv v.1).take 32) : F) (beNat ((hexv v.1).drop 32) : F) = (v.2 : F) :=
  dec_of_exec dec0_4 dec0_4_exec

end Spec
