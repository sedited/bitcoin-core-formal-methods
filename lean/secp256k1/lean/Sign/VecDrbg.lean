import Sign.Spec
import Spec.Vec

namespace Spec

def drbgKey1 : String :=
  "0102030405060708090a0b0c0d0e0f101112131415161718191a1b1c1d1e1f004bf5122f344554c53bde2ebb8cd2b7e3d1600ad631c385a5d7cce23c7785459a"

theorem drbg_kat1_init : drbgInit (hexv drbgKey1) =
    ⟨hexv "4917111b6c349955d6815ec1951d43c62d424ea0b6f96d4bd548b0637c7b8a9d",
     hexv "b3c87247ad5bedd0caa8492634c10fa0c5c932e7c98375470dd1a3ce71319f55"⟩ := by
  decide +kernel

theorem drbg_kat1_next0 : drbgNext ⟨hexv "4917111b6c349955d6815ec1951d43c62d424ea0b6f96d4bd548b0637c7b8a9d",
    hexv "b3c87247ad5bedd0caa8492634c10fa0c5c932e7c98375470dd1a3ce71319f55"⟩ =
    ⟨hexv "4917111b6c349955d6815ec1951d43c62d424ea0b6f96d4bd548b0637c7b8a9d",
     hexv "4fe29525b2086809159acdf0506efb86b0ec932c7ba44256ab321e421e67e9fb"⟩ := by
  decide +kernel

theorem drbg_kat1_retry0 : drbgRetry ⟨hexv "4917111b6c349955d6815ec1951d43c62d424ea0b6f96d4bd548b0637c7b8a9d",
    hexv "4fe29525b2086809159acdf0506efb86b0ec932c7ba44256ab321e421e67e9fb"⟩ =
    ⟨hexv "6e236e3c62800a4c15fe26b261ad48f71410bbeefe911da9b2deaac08f1fc0cd",
     hexv "a5f3bae3d64ae7ab4ea608786b12462966a08b02128dd9202e5d896f4a6ef36f"⟩ := by
  decide +kernel

theorem drbg_kat1_next1 : drbgNext ⟨hexv "6e236e3c62800a4c15fe26b261ad48f71410bbeefe911da9b2deaac08f1fc0cd",
    hexv "a5f3bae3d64ae7ab4ea608786b12462966a08b02128dd9202e5d896f4a6ef36f"⟩ =
    ⟨hexv "6e236e3c62800a4c15fe26b261ad48f71410bbeefe911da9b2deaac08f1fc0cd",
     hexv "2bf0fff1d3c378a22dc5de1d856522325c65b504491a0cbd01cb8f3aa67ffd4a"⟩ := by
  decide +kernel

theorem drbg_kat1_retry1 : drbgRetry ⟨hexv "6e236e3c62800a4c15fe26b261ad48f71410bbeefe911da9b2deaac08f1fc0cd",
    hexv "2bf0fff1d3c378a22dc5de1d856522325c65b504491a0cbd01cb8f3aa67ffd4a"⟩ =
    ⟨hexv "153f93a31d2019aa8b1028e6a1efc40343b8faac389105ae51965e9118766784",
     hexv "bf1cc423df4550f5ed73674a8172a9cc4bb127c7b75940b3a411dee6571cfde4"⟩ := by
  decide +kernel

theorem drbg_kat1_next2 : drbgNext ⟨hexv "153f93a31d2019aa8b1028e6a1efc40343b8faac389105ae51965e9118766784",
    hexv "bf1cc423df4550f5ed73674a8172a9cc4bb127c7b75940b3a411dee6571cfde4"⟩ =
    ⟨hexv "153f93a31d2019aa8b1028e6a1efc40343b8faac389105ae51965e9118766784",
     hexv "f528b410cb541f77000d7afb6c5b53c5c471eab43e466d9ac5190c39c82fd82e"⟩ := by
  decide +kernel

theorem drbg_kat1_0 : drbgT (drbgInit (hexv drbgKey1)) 0 =
    hexv "4fe29525b2086809159acdf0506efb86b0ec932c7ba44256ab321e421e67e9fb" := by
  simp only [drbgT, drbg_kat1_init, drbg_kat1_next0]

theorem drbg_kat1_1 : drbgT (drbgInit (hexv drbgKey1)) 1 =
    hexv "2bf0fff1d3c378a22dc5de1d856522325c65b504491a0cbd01cb8f3aa67ffd4a" := by
  simp only [drbgT, drbg_kat1_init, drbg_kat1_next0, drbg_kat1_retry0, drbg_kat1_next1]

theorem drbg_kat1_2 : drbgT (drbgInit (hexv drbgKey1)) 2 =
    hexv "f528b410cb541f77000d7afb6c5b53c5c471eab43e466d9ac5190c39c82fd82e" := by
  simp only [drbgT, drbg_kat1_init, drbg_kat1_next0, drbg_kat1_retry0, drbg_kat1_next1, drbg_kat1_retry1, drbg_kat1_next2]

end Spec
