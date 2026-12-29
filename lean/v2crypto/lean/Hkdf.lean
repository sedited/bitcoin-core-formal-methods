import Common.Sha256

open Sha256

namespace V2Transport

structure HkdfState where
  prk : ByteArray
  deriving BEq

def HkdfState.init (ikm salt : ByteArray) : HkdfState :=
  { prk := hmacSha256 salt ikm }

def HkdfState.expand32 (st : HkdfState) (info : ByteArray) : ByteArray :=
  hmacSha256 st.prk (info.push 1)

theorem hkdf_prk_size (ikm salt : ByteArray) : (HkdfState.init ikm salt).prk.size = 32 :=
  hmacSha256_size salt ikm

theorem hkdf_expand32_size (st : HkdfState) (info : ByteArray) : (st.expand32 info).size = 32 :=
  hmacSha256_size st.prk (info.push 1)

end V2Transport
