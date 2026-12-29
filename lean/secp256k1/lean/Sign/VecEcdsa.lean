import Sign.SpecExec

namespace Spec

def coreMsg : String := "5255683da567900bfd3e786ed8836a4e7763c221bf1ac20ece2a5171b9199e8a"

theorem core_detsig1_exec :
    ecdsaAttemptE 0x12b004fff7f4b69ef8650e767f18f11ede158148b425660723b9f9a66e61f747 (hexv coreMsg) [] 0 =
      some (0x5dbbddda71772d95ce91cd2d14b592cfbc1dd0aabd6a394b6c2d377bbe59d31d,
        0x14ddda21494a4e221f0824f0b8b924c43fa43c0ad57dccdaa11f81a6bd4582f6, 1) := by
  decide +kernel

theorem core_detsig1 :
    ecdsaSign 0x12b004fff7f4b69ef8650e767f18f11ede158148b425660723b9f9a66e61f747 (hexv coreMsg) [] 1 =
      some (0x5dbbddda71772d95ce91cd2d14b592cfbc1dd0aabd6a394b6c2d377bbe59d31d,
        0x14ddda21494a4e221f0824f0b8b924c43fa43c0ad57dccdaa11f81a6bd4582f6, 1) := by
  simp only [ecdsaSign, List.range_one, List.findSome?_cons, ecdsaAttempt_eq, core_detsig1_exec]

end Spec
