import Ell.VecBase

namespace Spec

def inv2_0 : List (ℕ × ℕ × List (Option ℕ)) := [
    (0xb682f3d03bbb5dee4f54b5ebfba931b4f52f6a191e5c2f483c73c66e9ace97e1, 0x904717bf0bc0cb7873fcdc38aa97f19e3a62630972acff92b24cc6dda197cb96, [none, none, none, none, none, none, none, none]),
    (0xc17ec69e665f0fb0dbab48d9c2f94d12ec8a9d7eacb58084833091801eb0b80b, 0x147756e66d96e31c426d3cc85ed0c4cfbef6341dd8b285585aa574ea0204b55e, [some 0x6f4aea431a0043bdd03134d6d9159119ce034b88c32e50e8e36c4ee45eac7ae9, some 0xfd5be16d4ffa2690126c67c3ef7cb9d29b74d397c78b06b3605fda34dc9696a6, some 0x5e9c60792a2f000e45c6250f296f875e174efc0e9703e628706103a9dd2d82c7, none, some 0x90b515bce5ffbc422fcecb2926ea6ee631fcb4773cd1af171c93b11aa1538146, some 0x02a41e92b005d96fed93983c1083462d648b2c683874f94c9fa025ca23696589, some 0xa1639f86d5d0fff1ba39daf0d69078a1e8b103f168fc19d78f9efc5522d27968, none]),
    (0xc25172fc3f29b6fc4a1155b8575233155486b27464b74b8b260b499a3f53cb14, 0x1ea9cbdb35cf6e0329aa31b0bb0a702a65123ed008655a93b7dcd5280e52e1ab, [none, none, some 0x7422edc7843136af0053bb8854448a8299994f9ddcefd3a9a92d45462c59298a, some 0x78c7774a266f8b97ea23d05d064f033c77319f923f6b78bce4e20bf05fa5398d, none, none, some 0x8bdd12387bcec950ffac4477abbb757d6666b06223102c5656d2bab8d3a6d2a5, some 0x873888b5d990746815dc2fa2f9b0fcc388ce606dc09487431b1df40ea05ac2a2]),
    (0xcab6626f832a4b1280ba7add2fc5322ff011caededf7ff4db6735d5026dc0367, 0x2b2bef0852c6f7c95d72ac99a23802b875029cd573b248d1f1b3fc8033788eb6, [none, none, none, none, none, none, none, none])]

theorem inv2_0_exec : invCheck inv2_0 = true := by
  decide +kernel

theorem inv2_0_spec : ∀ v ∈ inv2_0, ∀ c < 8, xswiftecInv (v.2.1 : F) (v.1 : F) c =
    (v.2.2.getD c none).map (fun r : ℕ => (r : F)) :=
  inv_of_exec inv2_0 inv2_0_exec

def inv2_1 : List (ℕ × ℕ × List (Option ℕ)) := [
    (0xd8621b4ffc85b9ed56e99d8dd1dd24aedcecb14763b861a17112dc771a104fd2, 0x812cabe972a22aa67c7da0c94d8a936296eb9949d70c37cb2b2487574cb3ce58, [some 0xfbc5febc6fdbc9ae3eb88a93b982196e8b6275a6d5a73c17387e000c711bd0e3, some 0x8724c96bd4e5527f2dd195a51c468d2d211ba2fac7cbe0b4b3434253409fb42d, none, none, some 0x043a014390243651c147756c467de691749d8a592a58c3e8c781fff28ee42b4c, some 0x78db36942b1aad80d22e6a5ae3b972d2dee45d0538341f4b4cbcbdabbf604802, none, none]),
    (0xda463164c6f4bf7129ee5f0ec00f65a675a8adf1bd931b39b64806afdcda9a22, 0x25b9ce9b390b408ed611a0f13ff09a598a57520e426ce4c649b7f94f2325620d, [none, none, none, none, none, none, none, none]),
    (0xdafc971e4a3a7b6dcfb42a08d9692d82ad9e7838523fcbda1d4827e14481ae2d, 0x250368e1b5c58492304bd5f72696d27d526187c7adc03425e2b7d81dbb7e4e02, [none, none, some 0x370c28f1be665efacde6aa436bf86fe21e6e314c1e53dd040e6c73a46b4c8c49, some 0xcd8acee98ffe56531a84d7eb3e48fa4034206ce825ace907d0edf0eaeb5e9ca2, none, none, some 0xc8f3d70e4199a105321955bc9407901de191ceb3e1ac22fbf1938c5a94b36fe6, some 0x327531167001a9ace57b2814c1b705bfcbdf9317da5316f82f120f1414a15f8d]),
    (0xe0294c8bc1a36b4166ee92bfa70a5c34976fa9829405efea8f9cd54dcb29b99e, 0xae9690d13b8d20a0fbbf37bed8474f67a04e142f56efd78770a76b359165d8a1, [none, none, some 0xdcd45d935613916af167b029058ba3a700d37150b9df34728cb05412c16d4182, none, none, none, some 0x232ba26ca9ec6e950e984fd6fa745c58ff2c8eaf4620cb8d734fabec3e92baad, none])]

theorem inv2_1_exec : invCheck inv2_1 = true := by
  decide +kernel

theorem inv2_1_spec : ∀ v ∈ inv2_1, ∀ c < 8, xswiftecInv (v.2.1 : F) (v.1 : F) c =
    (v.2.2.getD c none).map (fun r : ℕ => (r : F)) :=
  inv_of_exec inv2_1 inv2_1_exec

end Spec
