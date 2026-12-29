import Sha512
import Hmac
import Sha3
import Aes
import Common.Wire

open Wire

namespace Ffi

def doSha512 (rec : ByteArray) : Wr := Id.run do
  let r := Rd.mk rec 0
  let (chunks1, r) := r.list Rd.lenList
  let mut h := Sha512.CSHA512.init
  for chunk in chunks1 do
    h := h.write chunk
  let sz1 := h.size
  let out1 := h.finalize
  h := h.reset
  let (chunks2, _) := r.list Rd.lenList
  for chunk in chunks2 do
    h := h.write chunk
  let sz2 := h.size
  let out2 := h.finalize
  let mut w := Wr.mk ByteArray.empty
  w := w.u64 (UInt64.ofNat sz1)
  w := w.rawList out1
  w := w.u64 (UInt64.ofNat sz2)
  w := w.rawList out2
  return w

def doHmacSha256 (rec : ByteArray) : Wr := Id.run do
  let r := Rd.mk rec 0
  let (key, r) := r.lenList
  let (chunks, _) := r.list Rd.lenList
  let mut h := Hmac.CHMAC_SHA256.init key
  for chunk in chunks do
    h := h.write chunk
  return (Wr.mk ByteArray.empty).rawList h.finalize

def doHmacSha512 (rec : ByteArray) : Wr := Id.run do
  let r := Rd.mk rec 0
  let (key, r) := r.lenList
  let (chunks, _) := r.list Rd.lenList
  let mut h := Hmac.CHMAC_SHA512.init key
  for chunk in chunks do
    h := h.write chunk
  return (Wr.mk ByteArray.empty).rawList h.finalize

def doSha3 (rec : ByteArray) : Wr := Id.run do
  let r := Rd.mk rec 0
  let (chunks1, r) := r.list Rd.lenList
  let mut h := Sha3.SHA3_256.init
  for chunk in chunks1 do
    h := h.write chunk
  let out1 := h.finalize
  h := h.reset
  let (chunks2, _) := r.list Rd.lenList
  for chunk in chunks2 do
    h := h.write chunk
  let out2 := h.finalize
  let mut w := Wr.mk ByteArray.empty
  w := w.rawList out1
  w := w.rawList out2
  return w

def doAes256 (rec : ByteArray) : Wr := Id.run do
  let r := Rd.mk rec 0
  let (key, r) := r.rawList 32
  let (blk, _) := r.rawList 16
  let enc := Aes.AES256Encrypt.init key
  let dec := Aes.AES256Decrypt.init key
  let ct := enc.encrypt blk
  let pt := dec.decrypt ct
  let rawDec := dec.decrypt blk
  let mut w := Wr.mk ByteArray.empty
  w := w.rawList ct
  w := w.rawList pt
  w := w.rawList rawDec
  return w

def doAes256Cbc (rec : ByteArray) : Wr := Id.run do
  let r := Rd.mk rec 0
  let (key, r) := r.rawList 32
  let (iv, r) := r.rawList 16
  let (padFlag, r) := r.bool
  let (plain, r) := r.lenList
  let (rawCt, r) := r.lenList
  let (tamperIdx, r) := r.u32
  let (tamperMask, _) := r.u8
  let enc := Aes.AES256CBCEncrypt.init key iv padFlag
  let dec := Aes.AES256CBCDecrypt.init key iv padFlag
  let ct := enc.encrypt plain
  let decOk := (dec.decrypt ct).getD []
  let mut tampered := ByteArray.mk ct.toArray
  if tamperMask != 0 && tamperIdx.toNat < tampered.size then
    let i := tamperIdx.toNat
    tampered := tampered.set! i ((tampered.get! i) ^^^ tamperMask)
  let decTamper := (dec.decrypt tampered.toList).getD []
  let decRaw := (dec.decrypt rawCt).getD []
  let mut w := Wr.mk ByteArray.empty
  w := w.lenList ct
  w := w.lenList decOk
  w := w.lenList decTamper
  w := w.lenList decRaw
  return w

@[export lean_crypto_prim_sha512]
def leanCryptoPrimSha512 (rec : ByteArray) : ByteArray :=
  (doSha512 rec).b

@[export lean_crypto_prim_hmac_sha256]
def leanCryptoPrimHmacSha256 (rec : ByteArray) : ByteArray :=
  (doHmacSha256 rec).b

@[export lean_crypto_prim_hmac_sha512]
def leanCryptoPrimHmacSha512 (rec : ByteArray) : ByteArray :=
  (doHmacSha512 rec).b

@[export lean_crypto_prim_sha3]
def leanCryptoPrimSha3 (rec : ByteArray) : ByteArray :=
  (doSha3 rec).b

@[export lean_crypto_prim_aes256]
def leanCryptoPrimAes256 (rec : ByteArray) : ByteArray :=
  (doAes256 rec).b

@[export lean_crypto_prim_aes256_cbc]
def leanCryptoPrimAes256Cbc (rec : ByteArray) : ByteArray :=
  (doAes256Cbc rec).b

end Ffi
