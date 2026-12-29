import Bech32
import Common.Wire

open Wire
open Bech32

namespace Ffi

def decodeEncoding (b : UInt8) : Encoding :=
  match b with
  | 1 => .bech32
  | 2 => .bech32m
  | _ => .invalid

def encodeEncoding : Encoding → UInt8
  | .invalid => 0
  | .bech32  => 1
  | .bech32m => 2

def decodeLimit (b : UInt8) : CharLimit :=
  if b == 1 then .silentPayments else .bech32

def doEncode (rec : ByteArray) : Wr := Id.run do
  let r := Rd.mk rec 0
  let (encByte, r) := r.u8
  let (hrp, r) := r.lenList
  let (vals, _) := r.lenList
  let out := encode (decodeEncoding encByte) hrp vals
  return (Wr.mk ByteArray.empty).lenList out

def doDecode (rec : ByteArray) : Wr := Id.run do
  let r := Rd.mk rec 0
  let (limByte, r) := r.u8
  let (str, _) := r.lenList
  let res := decode str (decodeLimit limByte)
  let mut w := Wr.mk ByteArray.empty
  w := w.u8 (encodeEncoding res.encoding)
  w := w.lenList res.hrp
  w := w.lenList res.data
  return w

def doLocateErrors (rec : ByteArray) : Wr := Id.run do
  let r := Rd.mk rec 0
  let (limByte, r) := r.u8
  let (str, _) := r.lenList
  let (msg, locs) := locateErrors str (decodeLimit limByte)
  let mut w := Wr.mk ByteArray.empty
  w := w.str msg
  w := w.natList locs
  return w

@[export lean_bech32_encode]
def leanBech32Encode (rec : ByteArray) : ByteArray :=
  (doEncode rec).b

@[export lean_bech32_decode]
def leanBech32Decode (rec : ByteArray) : ByteArray :=
  (doDecode rec).b

@[export lean_bech32_locate_errors]
def leanBech32LocateErrors (rec : ByteArray) : ByteArray :=
  (doLocateErrors rec).b

end Ffi
