import Sha256.Spec

namespace Sha256

def hex1 (c : Char) : Nat :=
  if c.toNat ≤ 57 then c.toNat - 48 else c.toNat - 87

def hexBytes : List Char → List UInt8
  | a :: b :: r => (hex1 a * 16 + hex1 b).toUInt8 :: hexBytes r
  | _ => []

def hex (s : String) : List UInt8 := hexBytes s.toList

theorem vec_abc :
    sha256 (ascii "abc") = hex "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad" := by
  decide +kernel

theorem vec_empty :
    sha256 (ascii "") = hex "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855" := by
  decide +kernel

theorem vec_448 :
    sha256 (ascii "abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq") =
      hex "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1" := by
  decide +kernel

theorem vec_896 :
    sha256 (ascii ("abcdefghbcdefghicdefghijdefghijkefghijklfghijklmghijklmnhijklmnoijklmnopjklmnopqklmnopqrlmnopqrs" ++
      "mnopqrstnopqrstu")) = hex "cf5b16a778af8380036ce59e7b0492370b249b11e8f07a51afac45037afee9d1" := by
  decide +kernel

theorem vec_a1000 :
    sha256 (List.replicate 1000 0x61) = hex "41edece42d63e8d9bf515a9ba6932e1c20cbc9f5a5d134645adb5db1b9737ea3" := by
  decide +kernel

end Sha256
