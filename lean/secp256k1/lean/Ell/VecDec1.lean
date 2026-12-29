import Ell.VecBase

namespace Spec

def dec1_0 : List (String × ℕ) := [
    ("1fe1e5ef3fceb5c135ab7741333ce5a6e80d68167653f6b2b24bcbcfaaaff507fffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffc2f", 0x98bec3b2a351fa96cfd191c1778351931b9e9ba9ad1149f6d9eadca80981b801),
    ("4056a34a210eec7892e8820675c860099f857b26aad85470ee6d3cf1304a9dcf375e70374271f20b13c9986ed7d3c17799698cfc435dbed3a9f34b38c823c2b4", 0x868aac2003b29dbcad1a3e803855e078a89d16543ac64392d122417298cec76e),
    ("4197ec3723c654cfdd32ab075506648b2ff5070362d01a4fff14b336b78f963fffffffffffffffffffffffffffffffffffffffffffffffffffffffffb3ab1e95", 0xba5a6314502a8952b8f456e085928105f665377a8ce27726a5b0eb7ec1ac0286),
    ("47eb3e208fedcdf8234c9421e9cd9a7ae873bfbdbc393723d1ba1e1e6a8e6b24ffffffffffffffffffffffffffffffffffffffffffffffffffffffff7cd12cb1", 0xd192d52007e541c9807006ed0468df77fd214af0a795fe119359666fdcf08f7c)]

theorem dec1_0_exec : decCheck dec1_0 = true := by
  decide +kernel

theorem dec1_0_spec : ∀ v ∈ dec1_0,
    xswiftec (beNat ((hexv v.1).take 32) : F) (beNat ((hexv v.1).drop 32) : F) = (v.2 : F) :=
  dec_of_exec dec1_0 dec1_0_exec

def dec1_1 : List (String × ℕ) := [
    ("5eb9696a2336fe2c3c666b02c755db4c0cfd62825c7b589a7b7bb442e141c1d693413f0052d49e64abec6d5831d66c43612830a17df1fe4383db896468100221", 0xef6e1da6d6c7627e80f7a7234cb08a022c1ee1cf29e4d0f9642ae924cef9eb38),
    ("7bf96b7b6da15d3476a2b195934b690a3a3de3e8ab8474856863b0de3af90b0e0000000000000000000000000000000000000000000000000000000000000000", 0x50851dfc9f418c314a437295b24feeea27af3d0cd2308348fda6e21c463e46ff),
    ("7bf96b7b6da15d3476a2b195934b690a3a3de3e8ab8474856863b0de3af90b0efffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffc2f", 0x50851dfc9f418c314a437295b24feeea27af3d0cd2308348fda6e21c463e46ff),
    ("851b1ca94549371c4f1f7187321d39bf51c6b7fb61f7cbf027c9da62021b7a65fc54c96837fb22b362eda63ec52ec83d81bedd160c11b22d965d9f4a6d64d251", 0x3e731051e12d33237eb324f2aa5b16bb868eb49a1aa1fadc19b6e8761b5a5f7b)]

theorem dec1_1_exec : decCheck dec1_1 = true := by
  decide +kernel

theorem dec1_1_spec : ∀ v ∈ dec1_1,
    xswiftec (beNat ((hexv v.1).take 32) : F) (beNat ((hexv v.1).drop 32) : F) = (v.2 : F) :=
  dec_of_exec dec1_1 dec1_1_exec

def dec1_2 : List (String × ℕ) := [
    ("943c2f775108b737fe65a9531e19f2fc2a197f5603e3a2881d1d83e4008f91250000000000000000000000000000000000000000000000000000000000000000", 0x311c61f0ab2f32b7b1f0223fa72f0a78752b8146e46107f8876dd9c4f92b2942),
    ("943c2f775108b737fe65a9531e19f2fc2a197f5603e3a2881d1d83e4008f9125fffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffc2f", 0x311c61f0ab2f32b7b1f0223fa72f0a78752b8146e46107f8876dd9c4f92b2942),
    ("a0f18492183e61e8063e573606591421b06bc3513631578a73a39c1c3306239f2f32904f0d2a33ecca8a5451705bb537d3bf44e071226025cdbfd249fe0f7ad6", 0x97a09cf1a2eae7c494df3c6f8a9445bfb8c09d60832f9b0b9d5eabe25fbd14b9),
    ("a1ed0a0bd79d8a23cfe4ec5fef5ba5cccfd844e4ff5cb4b0f2e71627341f1c5b17c499249e0ac08d5d11ea1c2c8ca7001616559a7994eadec9ca10fb4b8516dc", 0x65a89640744192cdac64b2d21ddf989cdac7500725b645bef8e2200ae39691f2)]

theorem dec1_2_exec : decCheck dec1_2 = true := by
  decide +kernel

theorem dec1_2_spec : ∀ v ∈ dec1_2,
    xswiftec (beNat ((hexv v.1).take 32) : F) (beNat ((hexv v.1).drop 32) : F) = (v.2 : F) :=
  dec_of_exec dec1_2 dec1_2_exec

def dec1_3 : List (String × ℕ) := [
    ("ba94594a432721aa3580b84c161d0d134bc354b690404d7cd4ec57c16d3fbe98ffffffffffffffffffffffffffffffffffffffffffffffffffffffffea507dd7", 0x5e0d76564aae92cb347e01a62afd389a9aa401c76c8dd227543dc9cd0efe685a),
    ("bcaf7219f2f6fbf55fe5e062dce0e48c18f68103f10b8198e974c184750e1be3932016cbf69c4471bd1f656c6a107f1973de4af7086db897277060e25677f19a", 0x2d97f96cac882dfe73dc44db6ce0f1d31d6241358dd5d74eb3d3b50003d24c2b),
    ("bcaf7219f2f6fbf55fe5e062dce0e48c18f68103f10b8198e974c184750e1be3ffffffffffffffffffffffffffffffffffffffffffffffffffffffff6507d09a", 0xe7008afe6e8cbd5055df120bd748757c686dadb41cce75e4addcc5e02ec02b44),
    ("c5981bae27fd84401c72a155e5707fbb811b2b620645d1028ea270cbe0ee225d4b62aa4dca6506c1acdbecc0552569b4b21436a5692e25d90d3bc2eb7ce24078", 0x948b40e7181713bc018ec1702d3d054d15746c59a7020730dd13ecf985a010d7)]

theorem dec1_3_exec : decCheck dec1_3 = true := by
  decide +kernel

theorem dec1_3_spec : ∀ v ∈ dec1_3,
    xswiftec (beNat ((hexv v.1).take 32) : F) (beNat ((hexv v.1).drop 32) : F) = (v.2 : F) :=
  dec_of_exec dec1_3 dec1_3_exec

def dec1_4 : List (String × ℕ) := [
    ("c894ce48bfec433014b931a6ad4226d7dbd8eaa7b6e3faa8d0ef94052bcf8cff336eeb3919e2b4efb746c7f71bbca7e9383230fbbc48ffafe77e8bcc69542471", 0xf1c91acdc2525330f9b53158434a4d43a1c547cff29f15506f5da4eb4fe8fa5a),
    ("cbb0deab125754f1fdb2038b0434ed9cb3fb53ab735391129994a535d925f6730000000000000000000000000000000000000000000000000000000000000000", 0x872d81ed8831d9998b67cb7105243edbf86c10edfebb786c110b02d07b2e67cd),
    ("d917b786dac35670c330c9c5ae5971dfb495c8ae523ed97ee2420117b171f41effffffffffffffffffffffffffffffffffffffffffffffffffffffff2001f6f6", 0xe45b71e110b831f2bdad8651994526e58393fde4328b1ec04d59897142584691),
    ("e28bd8f5929b467eb70e04332374ffb7e7180218ad16eaa46b7161aa679eb4260000000000000000000000000000000000000000000000000000000000000000", 0x66b8c980a75c72e598d383a35a62879f844242ad1e73ff12edaa59f4e58632b5)]

theorem dec1_4_exec : decCheck dec1_4 = true := by
  decide +kernel

theorem dec1_4_spec : ∀ v ∈ dec1_4,
    xswiftec (beNat ((hexv v.1).take 32) : F) (beNat ((hexv v.1).drop 32) : F) = (v.2 : F) :=
  dec_of_exec dec1_4 dec1_4_exec

end Spec
