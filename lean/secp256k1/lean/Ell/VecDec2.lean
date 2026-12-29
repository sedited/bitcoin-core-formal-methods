import Ell.VecBase

namespace Spec

def dec2_0 : List (String × ℕ) := [
    ("e28bd8f5929b467eb70e04332374ffb7e7180218ad16eaa46b7161aa679eb426fffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffc2f", 0x66b8c980a75c72e598d383a35a62879f844242ad1e73ff12edaa59f4e58632b5),
    ("e7ee5814c1706bf8a89396a9b032bc014c2cac9c121127dbf6c99278f8bb53d1dfd04dbcda8e352466b6fcd5f2dea3e17d5e133115886eda20db8a12b54de71b", 0xe842c6e3529b234270a5e97744edc34a04d7ba94e44b6d2523c9cf0195730a50),
    ("f292e46825f9225ad23dc057c1d91c4f57fcb1386f29ef10481cb1d22518593fffffffffffffffffffffffffffffffffffffffffffffffffffffffff7011c989", 0x3cea2c53b8b0170166ac7da67194694adacc84d56389225e330134dab85a4d55),
    ("fffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffc2f0000000000000000000000000000000000000000000000000000000000000000", 0xedd1fd3e327ce90cc7a3542614289aee9682003e9cf7dcc9cf2ca9743be5aa0c)]

theorem dec2_0_exec : decCheck dec2_0 = true := by
  decide +kernel

theorem dec2_0_spec : ∀ v ∈ dec2_0,
    xswiftec (beNat ((hexv v.1).take 32) : F) (beNat ((hexv v.1).drop 32) : F) = (v.2 : F) :=
  dec_of_exec dec2_0 dec2_0_exec

def dec2_1 : List (String × ℕ) := [
    ("fffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffc2f01d3475bf7655b0fb2d852921035b2ef607f49069b97454e6795251062741771", 0xb5da00b73cd6560520e7c364086e7cd23a34bf60d0e707be9fc34d4cd5fdfa2c),
    ("fffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffc2f4218f20ae6c646b363db68605822fb14264ca8d2587fdd6fbc750d587e76a7ee", 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa9fffffd6b),
    ("fffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffc2f82277c4a71f9d22e66ece523f8fa08741a7c0912c66a69ce68514bfd3515b49f", 0xf482f2e241753ad0fb89150d8491dc1e34ff0b8acfbb442cfe999e2e5e6fd1d2),
    ("fffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffc2f8421cc930e77c9f514b6915c3dbe2a94c6d8f690b5b739864ba6789fb8a55dd0", 0x9f59c40275f5085a006f05dae77eb98c6fd0db1ab4a72ac47eae90a4fc9e57e0)]

theorem dec2_1_exec : decCheck dec2_1 = true := by
  decide +kernel

theorem dec2_1_spec : ∀ v ∈ dec2_1,
    xswiftec (beNat ((hexv v.1).take 32) : F) (beNat ((hexv v.1).drop 32) : F) = (v.2 : F) :=
  dec_of_exec dec2_1 dec2_1_exec

def dec2_2 : List (String × ℕ) := [
    ("fffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffc2fd19c182d2759cd99824228d94799f8c6557c38a1c0d6779b9d4b729c6f1ccc42", 0x70720db7e238d04121f5b1afd8cc5ad9d18944c6bdc94881f502b7a3af3aecff),
    ("fffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffc2ffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffc2f", 0xedd1fd3e327ce90cc7a3542614289aee9682003e9cf7dcc9cf2ca9743be5aa0c),
    ("fffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffc2fffffffffffffffffffffffffffffffffffffffffffffffffffffffff2664bbd5", 0x50873db31badcc71890e4f67753a65757f97aaa7dd5f1e82b753ace32219064b),
    ("fffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffc2fffffffffffffffffffffffffffffffffffffffffffffffffffffffff7028de7d", 0x1eea9cc59cfcf2fa151ac6c274eea4110feb4f7b68c5965732e9992e976ef68e)]

theorem dec2_2_exec : decCheck dec2_2 = true := by
  decide +kernel

theorem dec2_2_spec : ∀ v ∈ dec2_2,
    xswiftec (beNat ((hexv v.1).take 32) : F) (beNat ((hexv v.1).drop 32) : F) = (v.2 : F) :=
  dec_of_exec dec2_2 dec2_2_exec

def dec2_3 : List (String × ℕ) := [
    ("fffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffc2fffffffffffffffffffffffffffffffffffffffffffffffffffffffffcbcfb7e7", 0x12303941aedc208880735b1f1795c8e55be520ea93e103357b5d2adb7ed59b8e),
    ("fffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffc2ffffffffffffffffffffffffffffffffffffffffffffffffffffffffff3113ad9", 0x7eed6b70e7b0767c7d7feac04e57aa2a12fef5e0f48f878fcbb88b3b6b5e0783),
    ("ffffffffffffffffffffffffffffffffffffffffffffffffffffffff13cea4a70000000000000000000000000000000000000000000000000000000000000000", 0x649984435b62b4a25d40c6133e8d9ab8c53d4b059ee8a154a3be0fcf4e892edb),
    ("ffffffffffffffffffffffffffffffffffffffffffffffffffffffff13cea4a7fffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffc2f", 0x649984435b62b4a25d40c6133e8d9ab8c53d4b059ee8a154a3be0fcf4e892edb)]

theorem dec2_3_exec : decCheck dec2_3 = true := by
  decide +kernel

theorem dec2_3_spec : ∀ v ∈ dec2_3,
    xswiftec (beNat ((hexv v.1).take 32) : F) (beNat ((hexv v.1).drop 32) : F) = (v.2 : F) :=
  dec_of_exec dec2_3 dec2_3_exec

def dec2_4 : List (String × ℕ) := [
    ("ffffffffffffffffffffffffffffffffffffffffffffffffffffffff15028c590063f64d5a7f1c14915cd61eac886ab295bebd91992504cf77edb028bdd6267f", 0x3fde5713f8282eead7d39d4201f44a7c85a5ac8a0681f35e54085c6b69543374),
    ("ffffffffffffffffffffffffffffffffffffffffffffffffffffffff2715de860000000000000000000000000000000000000000000000000000000000000000", 0x3524f77fa3a6eb4389c3cb5d27f1f91462086429cd6c0cb0df43ea8f1e7b3fb4),
    ("ffffffffffffffffffffffffffffffffffffffffffffffffffffffff2715de86fffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffc2f", 0x3524f77fa3a6eb4389c3cb5d27f1f91462086429cd6c0cb0df43ea8f1e7b3fb4),
    ("ffffffffffffffffffffffffffffffffffffffffffffffffffffffff2c2c5709e7156c417717f2feab147141ec3da19fb759575cc6e37b2ea5ac9309f26f0f66", 0xd2469ab3e04acbb21c65a1809f39caafe7a77c13d10f9dd38f391c01dc499c52)]

theorem dec2_4_exec : decCheck dec2_4 = true := by
  decide +kernel

theorem dec2_4_spec : ∀ v ∈ dec2_4,
    xswiftec (beNat ((hexv v.1).take 32) : F) (beNat ((hexv v.1).drop 32) : F) = (v.2 : F) :=
  dec_of_exec dec2_4 dec2_4_exec

end Spec
