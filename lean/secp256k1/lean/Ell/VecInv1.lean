import Ell.VecBase

namespace Spec

def inv1_0 : List (ℕ × ℕ × List (Option ℕ)) := [
    (0x5fa88b3365a635cbbcee003cce9ef51dd1a310de277e441abccdb7be1e4ba249, 0x79461ff62bfcbcac4249ba84dd040f2cec3c63f725204dc7f464c16bf0ff3170, [none, none, some 0x6bb700e1f4d7e236e8d193ff4a76c1b3bcd4e2b25acac3d51c8dac653fe909a0, some 0xf4c73410633da7f63a4f1d55aec6dd32c4c6d89ee74075edb5515ed90da9e683, none, none, some 0x9448ff1e0b281dc9172e6c00b5893e4c432b1d4da5353c2ae3725399c016f28f, some 0x0b38cbef9cc25809c5b0e2aa513922cd3b39276118bf8a124aaea125f25615ac]),
    (0x6fb31c7531f03130b42b155b952779efbb46087dd9807d241a48eac63c3d96d6, 0x56f81be753e8d4ae4940ea6f46f6ec9fda66a6f96cc95f506cb2b57490e94260, [none, none, some 0x59059774795bdb7a837fbe1140a5fa59984f48af8df95d57dd6d1c05437dcec1, some 0x22a644db79376ad4e7b3a009e58b3f13137c54fdf911122cc93667c47077d784, none, none, some 0xa6fa688b86a424857c8041eebf5a05a667b0b7507206a2a82292e3f9bc822d6e, some 0xdd59bb2486c8952b184c5ff61a74c0ecec83ab0206eeedd336c9983a8f8824ab]),
    (0x704cd226e71cb6826a590e80dac90f2d2f5830f0fdf135a3eae3965bff25ff12, 0x138e0afa68936ee670bd2b8db53aedbb7bea2a8597388b24d0518edd22ad66ec, [none, none, none, none, none, none, none, none]),
    (0x725e914792cb8c8949e7e1168b7cdd8a8094c91c6ec2202ccd53a6a18771edeb, 0x8da16eb86d347376b6181ee9748322757f6b36e3913ddfd332ac595d788e0e44, [some 0xdd357786b9f6873330391aa5625809654e43116e82a5a5d82ffd1d6624101fc4, some 0xa0b7efca01814594c59c9aae8e49700186ca5d95e88bcc80399044d9c2d8613d, none, none, some 0x22ca8879460978cccfc6e55a9da7f69ab1bcee917d5a5a27d002e298dbefdc6b, some 0x5f481035fe7eba6b3a63655171b68ffe7935a26a1774337fc66fbb253d279af2, none, none])]

theorem inv1_0_exec : invCheck inv1_0 = true := by
  decide +kernel

theorem inv1_0_spec : ∀ v ∈ inv1_0, ∀ c < 8, xswiftecInv (v.2.1 : F) (v.1 : F) c =
    (v.2.2.getD c none).map (fun r : ℕ => (r : F)) :=
  inv_of_exec inv1_0 inv1_0_exec

def inv1_1 : List (ℕ × ℕ × List (Option ℕ)) := [
    (0x78fe6b717f2ea4a32708d79c151bf503a5312a18c0963437e865cc6ed3f6ae97, 0x8701948e80d15b5cd8f72863eae40afc5aced5e73f69cbc8179a33902c094d98, [none, none, none, none, none, none, none, none]),
    (0x7c37bb9c5061dc07413f11acd5a34006e64c5c457fdb9a438f217255a961f50d, 0x5c1a76b44568eb59d6789a7442d9ed7cdc6226b7752b4ff8eaf8e1a95736e507, [none, none, some 0xb94d30cd7dbff60b64620c17ca0fafaa40b3d1f52d077a60a2e0cafd145086c2, none, none, none, some 0x46b2cf32824009f49b9df3e835f05055bf4c2e0ad2f8859f5d1f3501ebaf756d, none]),
    (0x82388888967f82a6b444438a7d44838e13c0d478b9ca060da95a41fb94303de6, 0x29e9654170628fec8b4972898b113cf98807f4609274f4f3140d0674157c90a0, [none, none, none, none, none, none, none, none]),
    (0x91298f5770af7a27f0a47188d24c3b7bf98ab2990d84b0b898507e3c561d6472, 0x144f4ccbd9a74698a88cbf6fd00ad886d339d29ea19448f2c572cac0a07d5562, [some 0xe6a0ffa3807f09dadbe71e0f4be4725f2832e76cad8dc1d943ce839375eff248, some 0x837b8e68d4917544764ad0903cb11f8615d2823cefbb06d89049dbabc69befda, none, none, some 0x195f005c7f80f6252418e1f0b41b8da0d7cd189352723e26bc317c6b8a1009e7, some 0x7c8471972b6e8abb89b52f6fc34ee079ea2d7dc31044f9276fb6245339640c55, none, none])]

theorem inv1_1_exec : invCheck inv1_1 = true := by
  decide +kernel

theorem inv1_1_spec : ∀ v ∈ inv1_1, ∀ c < 8, xswiftecInv (v.2.1 : F) (v.1 : F) c =
    (v.2.2.getD c none).map (fun r : ℕ => (r : F)) :=
  inv_of_exec inv1_1 inv1_1_exec

end Spec
