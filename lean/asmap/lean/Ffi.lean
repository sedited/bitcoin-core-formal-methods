import Asmap
import NetGroup
import Common.Wire

open Wire
open Asmap
open NetGroup

namespace Ffi

def doSanity (rec : ByteArray) : Wr := Id.run do
  let r := Rd.mk rec 0
  let (bits, r) := r.u32
  let (asmap, _) := r.bytes
  let ok := sanityCheckAsmap asmap bits.toNat
  let stdOk := checkStandardAsmap asmap
  let mut w := Wr.mk ByteArray.empty
  w := w.bool ok
  w := w.bool stdOk
  return w

def doInterpret (rec : ByteArray) : Wr := Id.run do
  let r := Rd.mk rec 0
  let (asmap, r) := r.bytes
  let (ip, _) := r.bytes
  let ok := sanityCheckAsmap asmap (ip.size * 8)
  let mut w := Wr.mk ByteArray.empty
  w := w.bool ok
  if ok then
    match interpret asmap ip with
    | some asn =>
      w := w.bool true
      w := w.u32 asn
    | none =>
      w := w.bool false
      w := w.u32 0
  else
    w := w.bool false
    w := w.u32 0
  return w

def doNetGroup (rec : ByteArray) : Wr := Id.run do
  let r := Rd.mk rec 0
  let (asmap, r) := r.bytes
  let (netCode, r) := r.u8
  let (addrBytes, _) := r.bytes
  let mut w := Wr.mk ByteArray.empty
  match decodeNetKind netCode with
  | none =>
    w := w.bool false
    w := w.u32 0
    w := w.bytesList []
    return w
  | some nk =>
    let addr : NetAddr := ⟨nk, addrBytes⟩
    let useAm := usingAsmap asmap
    let asn := getMappedAS asmap addr
    let grp := getGroup asmap addr
    w := w.bool useAm
    w := w.u32 asn
    w := w.bytesList grp
    return w

@[export lean_asmap_sanity]
def leanAsmapSanity (rec : ByteArray) : ByteArray :=
  (doSanity rec).b

@[export lean_asmap_interpret]
def leanAsmapInterpret (rec : ByteArray) : ByteArray :=
  (doInterpret rec).b

@[export lean_asmap_netgroup]
def leanAsmapNetGroup (rec : ByteArray) : ByteArray :=
  (doNetGroup rec).b

end Ffi
