import Sign.Spec
import Spec.Vec

namespace Spec

def drbgKey2 : String :=
  "ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"

theorem drbg_kat2_init : drbgInit (hexv drbgKey2) =
    ⟨hexv "c6eef969270b4eb1c75d5a2e3db179c18d5f23195c4d346bf10055dce70bc00e",
     hexv "5303bff72ee4a85e8ebf38067d8b4fb0e006bd5e5b554d03bc069f0a60426850"⟩ := by
  decide +kernel

theorem drbg_kat2_next0 : drbgNext ⟨hexv "c6eef969270b4eb1c75d5a2e3db179c18d5f23195c4d346bf10055dce70bc00e",
    hexv "5303bff72ee4a85e8ebf38067d8b4fb0e006bd5e5b554d03bc069f0a60426850"⟩ =
    ⟨hexv "c6eef969270b4eb1c75d5a2e3db179c18d5f23195c4d346bf10055dce70bc00e",
     hexv "9c236c165b82ae0cd590659e100b6bab3036e7ba8b06749baf6981e16f1a2b95"⟩ := by
  decide +kernel

theorem drbg_kat2_retry0 : drbgRetry ⟨hexv "c6eef969270b4eb1c75d5a2e3db179c18d5f23195c4d346bf10055dce70bc00e",
    hexv "9c236c165b82ae0cd590659e100b6bab3036e7ba8b06749baf6981e16f1a2b95"⟩ =
    ⟨hexv "e16921d6ed6be865b131750b46167041c1b8c477033f11a09953eefe36b0127f",
     hexv "c39682286c9eb78d9f85f709a27e271fe023bc331d94553c6f57c07e4f0416d1"⟩ := by
  decide +kernel

theorem drbg_kat2_next1 : drbgNext ⟨hexv "e16921d6ed6be865b131750b46167041c1b8c477033f11a09953eefe36b0127f",
    hexv "c39682286c9eb78d9f85f709a27e271fe023bc331d94553c6f57c07e4f0416d1"⟩ =
    ⟨hexv "e16921d6ed6be865b131750b46167041c1b8c477033f11a09953eefe36b0127f",
     hexv "df471061625bc0ea14b682feee2c9c02f235da04204c1d62a1536c6e17aed7a9"⟩ := by
  decide +kernel

theorem drbg_kat2_retry1 : drbgRetry ⟨hexv "e16921d6ed6be865b131750b46167041c1b8c477033f11a09953eefe36b0127f",
    hexv "df471061625bc0ea14b682feee2c9c02f235da04204c1d62a1536c6e17aed7a9"⟩ =
    ⟨hexv "a156eb36ba7097d3da89858030db4de156c27eaff61c4d6b9616438186e3f7e8",
     hexv "21d350eac603215030444da8a85b4dc3eb815be8ba67652675fd0f86d0427a88"⟩ := by
  decide +kernel

theorem drbg_kat2_next2 : drbgNext ⟨hexv "a156eb36ba7097d3da89858030db4de156c27eaff61c4d6b9616438186e3f7e8",
    hexv "21d350eac603215030444da8a85b4dc3eb815be8ba67652675fd0f86d0427a88"⟩ =
    ⟨hexv "a156eb36ba7097d3da89858030db4de156c27eaff61c4d6b9616438186e3f7e8",
     hexv "7597887cbd76321f32e30440679a22cf7f8d9d2eac390e581fea091ce202ba94"⟩ := by
  decide +kernel

theorem drbg_kat2_0 : drbgT (drbgInit (hexv drbgKey2)) 0 =
    hexv "9c236c165b82ae0cd590659e100b6bab3036e7ba8b06749baf6981e16f1a2b95" := by
  simp only [drbgT, drbg_kat2_init, drbg_kat2_next0]

theorem drbg_kat2_1 : drbgT (drbgInit (hexv drbgKey2)) 1 =
    hexv "df471061625bc0ea14b682feee2c9c02f235da04204c1d62a1536c6e17aed7a9" := by
  simp only [drbgT, drbg_kat2_init, drbg_kat2_next0, drbg_kat2_retry0, drbg_kat2_next1]

theorem drbg_kat2_2 : drbgT (drbgInit (hexv drbgKey2)) 2 =
    hexv "7597887cbd76321f32e30440679a22cf7f8d9d2eac390e581fea091ce202ba94" := by
  simp only [drbgT, drbg_kat2_init, drbg_kat2_next0, drbg_kat2_retry0, drbg_kat2_next1, drbg_kat2_retry1, drbg_kat2_next2]

end Spec
