import Ell.VecBase

namespace Spec

def dec3_0 : List (String × ℕ) := [
    ("ffffffffffffffffffffffffffffffffffffffffffffffffffffffff3a08cc1efffffffffffffffffffffffffffffffffffffffffffffffffffffffff760e9f0", 0x38e2a5ce6a93e795e16d2c398bc99f0369202ce21e8f09d56777b40fc512bccc),
    ("ffffffffffffffffffffffffffffffffffffffffffffffffffffffff3e91257d932016cbf69c4471bd1f656c6a107f1973de4af7086db897277060e25677f19a", 0x864b3dc902c376709c10a93ad4bbe29fce0012f3dc8672c6286bba28d7d6d6fc),
    ("ffffffffffffffffffffffffffffffffffffffffffffffffffffffff795d6c1c322cadf599dbb86481522b3cc55f15a67932db2afa0111d9ed6981bcd124bf44", 0x766dfe4a700d9bee288b903ad58870e3d4fe2f0ef780bcac5c823f320d9a9bef),
    ("ffffffffffffffffffffffffffffffffffffffffffffffffffffffff8e426f0392389078c12b1a89e9542f0593bc96b6bfde8224f8654ef5d5cda935a3582194", 0xfaec7bc1987b63233fbc5f956edbf37d54404e7461c58ab8631bc68e451a0478)]

theorem dec3_0_exec : decCheck dec3_0 = true := by
  decide +kernel

theorem dec3_0_spec : ∀ v ∈ dec3_0,
    xswiftec (beNat ((hexv v.1).take 32) : F) (beNat ((hexv v.1).drop 32) : F) = (v.2 : F) :=
  dec_of_exec dec3_0 dec3_0_exec

def dec3_1 : List (String × ℕ) := [
    ("ffffffffffffffffffffffffffffffffffffffffffffffffffffffff91192139ffffffffffffffffffffffffffffffffffffffffffffffffffffffff45f0f1eb", 0xec29a50bae138dbf7d8e24825006bb5fc1a2cc1243ba335bc6116fb9e498ec1f),
    ("ffffffffffffffffffffffffffffffffffffffffffffffffffffffff98eb9ab76e84499c483b3bf06214abfe065dddf43b8601de596d63b9e45a166a580541fe", 0x1e0ff2dee9b09b136292a9e910f0d6ac3e552a644bba39e64e9dd3e3bbd3d4d4),
    ("ffffffffffffffffffffffffffffffffffffffffffffffffffffffff9b77b7f2c74d99efceaa550f1ad1c0f43f46e7ff1ee3bd0162b7bf55f2965da9c3450646", 0x8b7dd5c3edba9ee97b70eff438f22dca9849c8254a2f3345a0a572ffeaae0928),
    ("ffffffffffffffffffffffffffffffffffffffffffffffffffffffff9b77b7f2ffffffffffffffffffffffffffffffffffffffffffffffffffffffff156ca896", 0x0881950c8f51d6b9a6387465d5f12609ef1bb25412a08a74cb2dfb200c74bfbf)]

theorem dec3_1_exec : decCheck dec3_1 = true := by
  decide +kernel

theorem dec3_1_spec : ∀ v ∈ dec3_1,
    xswiftec (beNat ((hexv v.1).take 32) : F) (beNat ((hexv v.1).drop 32) : F) = (v.2 : F) :=
  dec_of_exec dec3_1 dec3_1_exec

def dec3_2 : List (String × ℕ) := [
    ("ffffffffffffffffffffffffffffffffffffffffffffffffffffffffa2f5cd838816c16c4fe8a1661d606fdb13cf9af04b979a2e159a09409ebc8645d58fde02", 0x2f083207b9fd9b550063c31cd62b8746bd543bdc5bbf10e3a35563e927f440c8),
    ("ffffffffffffffffffffffffffffffffffffffffffffffffffffffffb13f75c00000000000000000000000000000000000000000000000000000000000000000", 0x4f51e0be078e0cddab2742156adba7e7a148e73157072fd618cd60942b146bd0),
    ("ffffffffffffffffffffffffffffffffffffffffffffffffffffffffb13f75c0fffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffc2f", 0x4f51e0be078e0cddab2742156adba7e7a148e73157072fd618cd60942b146bd0),
    ("ffffffffffffffffffffffffffffffffffffffffffffffffffffffffe7bc1f8d0000000000000000000000000000000000000000000000000000000000000000", 0x16c2ccb54352ff4bd794f6efd613c72197ab7082da5b563bdf9cb3edaafe74c2)]

theorem dec3_2_exec : decCheck dec3_2 = true := by
  decide +kernel

theorem dec3_2_spec : ∀ v ∈ dec3_2,
    xswiftec (beNat ((hexv v.1).take 32) : F) (beNat ((hexv v.1).drop 32) : F) = (v.2 : F) :=
  dec_of_exec dec3_2 dec3_2_exec

def dec3_3 : List (String × ℕ) := [
    ("ffffffffffffffffffffffffffffffffffffffffffffffffffffffffe7bc1f8dfffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffc2f", 0x16c2ccb54352ff4bd794f6efd613c72197ab7082da5b563bdf9cb3edaafe74c2),
    ("ffffffffffffffffffffffffffffffffffffffffffffffffffffffffef64d162750546ce42b0431361e52d4f5242d8f24f33e6b1f99b591647cbc808f462af51", 0xd41244d11ca4f65240687759f95ca9efbab767ededb38fd18c36e18cd3b6f6a9),
    ("fffffffffffffffffffffffffffffffffffffffffffffffffffffffff0e5be52372dd6e894b2a326fc3605a6e8f3c69c710bf27d630dfe2004988b78eb6eab36", 0x64bf84dd5e03670fdb24c0f5d3c2c365736f51db6c92d95010716ad2d36134c8),
    ("fffffffffffffffffffffffffffffffffffffffffffffffffffffffffefbb982fffffffffffffffffffffffffffffffffffffffffffffffffffffffff6d6db1f", 0x1c92ccdfcf4ac550c28db57cff0c8515cb26936c786584a70114008d6c33a34b)]

theorem dec3_3_exec : decCheck dec3_3 = true := by
  decide +kernel

theorem dec3_3_spec : ∀ v ∈ dec3_3,
    xswiftec (beNat ((hexv v.1).take 32) : F) (beNat ((hexv v.1).drop 32) : F) = (v.2 : F) :=
  dec_of_exec dec3_3 dec3_3_exec

end Spec
