import GTable.Check

namespace GTable

def G : Nat × Nat := (0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798,
  0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8)

def D1 : Nat × Nat := (0xc6047f9441ed7d6d3045406e95c07cd85c778e4b8cef3ca7abac09b95c709ee5,
  0x1ae168fea63dc339a3c58419466ceaeef7f632653266d0e1236431a950cfe52a)

def G128 : Nat × Nat := (0x8f68b9d2f63b5f339239c1ad981f162ee88c5678723ea3351b7b444c9ec4c0da,
  0x662a9f2dba063986de1d90c2b6be215dbbea2cfe95510bfdf23cbf79501fff82)

def D2 : Nat × Nat := (0x4d49aefd784e8158fcafebe77fd9af59d89858ade7627eaee6847df84cf27076,
  0xcd32fc59a10dd135e723f210359ca6f06e0f2d1a7df4d8466b90b66203aa781e)

theorem G_on_curve : onCurve G.1 G.2 = true := by decide +kernel

theorem D1_dbl : dblOk G.1 G.2 D1.1 D1.2 = true := by decide +kernel

theorem G128_pow : jeqAffine (jiter 128 ⟨G.1, G.2, 1⟩) G128.1 G128.2 = true := by decide +kernel

theorem D2_dbl : dblOk G128.1 G128.2 D2.1 D2.2 = true := by decide +kernel

end GTable
