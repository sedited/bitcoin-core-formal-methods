import Common.Sha256
import Common.ChaCha20
import Num3072
import MuHash
import Common.Wire

open Wire
open Num3072 MuHash

namespace Ffi

def _root_.Wire.Rd.num3072 (r : Rd) : Nat × Rd :=
  let (bs, r') := r.rawList 384
  (fromBytes bs, r')

def _root_.Wire.Wr.num3072 (w : Wr) (v : Nat) : Wr :=
  w.rawList (toBytes v)

def doNumMul (rec : ByteArray) : Wr := Id.run do
  let r := Rd.mk rec 0
  let (a, r) := r.num3072
  let (b, _) := r.num3072
  let prod := Num3072.multiply a b
  let sq := Num3072.square a
  let mut w := Wr.mk ByteArray.empty
  w := w.num3072 prod
  w := w.num3072 sq
  return w

def doNumDiv (rec : ByteArray) : Wr := Id.run do
  let r := Rd.mk rec 0
  let (a, r) := r.num3072
  let (b, _) := r.num3072
  let q := Num3072.divide a b
  let mut w := Wr.mk ByteArray.empty
  w := w.num3072 q
  return w

def doNumBytes (rec : ByteArray) : Wr := Id.run do
  let r := Rd.mk rec 0
  let (bs, _) := r.rawList 384
  let v := fromBytes bs
  let mut w := Wr.mk ByteArray.empty
  w := w.num3072 v
  w := w.bool (isOverflow v)
  w := w.num3072 (fullReduce v)
  w := w.num3072 (Num3072.divide v setToOne)
  return w

def doToNum3072 (rec : ByteArray) : Wr := Id.run do
  let r := Rd.mk rec 0
  let (data, _) := r.lenList64
  let n := toNum3072 data
  let (_, fin) := finalize (singleton data)
  let mut w := Wr.mk ByteArray.empty
  w := w.num3072 n
  w := w.rawList fin
  return w

def doMuHashOps (rec : ByteArray) : Wr := Id.run do
  let r := Rd.mk rec 0
  let (nOps, r0) := r.u32
  let mut rCur := r0
  let mut regs : Array MuHashState := #[empty, empty, empty, empty]
  let mut w := Wr.mk ByteArray.empty
  for _ in [0:nOps.toNat] do
    let (op, r1) := rCur.u8
    let (dstU, r2) := r1.u8
    let (srcU, r3) := r2.u8
    let dst := (dstU.toNat) % 4
    let src := (srcU.toNat) % 4
    if op == 0 then
      let (data, r4) := r3.lenList64
      regs := regs.set! dst (insert (regs.getD dst empty) data)
      rCur := r4
    else if op == 1 then
      let (data, r4) := r3.lenList64
      regs := regs.set! dst (remove (regs.getD dst empty) data)
      rCur := r4
    else if op == 2 then
      regs := regs.set! dst (mulAssign (regs.getD dst empty) (regs.getD src empty))
      rCur := r3
    else if op == 3 then
      regs := regs.set! dst (divAssign (regs.getD dst empty) (regs.getD src empty))
      rCur := r3
    else if op == 4 then
      let (data, r4) := r3.lenList64
      regs := regs.set! dst (singleton data)
      rCur := r4
    else if op == 5 then
      regs := regs.set! dst empty
      rCur := r3
    else
      let (st', h) := finalize (regs.getD dst empty)
      regs := regs.set! dst st'
      w := w.rawList h
      rCur := r3
  for i in [0:4] do
    let (_, h) := finalize (regs.getD i empty)
    w := w.rawList h
  return w

def doMuHashSer (rec : ByteArray) : Wr := Id.run do
  let r := Rd.mk rec 0
  let (kind, r1) := r.u8
  let mut w := Wr.mk ByteArray.empty
  if kind == 0 then
    let (raw, _) := r1.rawList 768
    let st := deserializeState raw
    w := w.bool true
    w := w.rawList (serializeState st)
    let (st', h1) := finalize st
    w := w.rawList (serializeState st')
    let (_, h2) := finalize st'
    w := w.rawList h1
    w := w.rawList h2
  else
    let (e1, r2) := r1.lenList64
    let (e2, _) := r2.lenList64
    let st := remove (insert empty e1) e2
    let serBefore := serializeState st
    let stRt := deserializeState serBefore
    let (st', h1) := finalize st
    let (_, hRt) := finalize stRt
    w := w.rawList serBefore
    w := w.rawList (serializeState st')
    w := w.rawList h1
    w := w.rawList hRt
  return w

@[export lean_muhash_num_mul]
def leanMuHashNumMul (rec : ByteArray) : ByteArray :=
  (doNumMul rec).b

@[export lean_muhash_num_div]
def leanMuHashNumDiv (rec : ByteArray) : ByteArray :=
  (doNumDiv rec).b

@[export lean_muhash_num_bytes]
def leanMuHashNumBytes (rec : ByteArray) : ByteArray :=
  (doNumBytes rec).b

@[export lean_muhash_to_num3072]
def leanMuHashToNum3072 (rec : ByteArray) : ByteArray :=
  (doToNum3072 rec).b

@[export lean_muhash_ops]
def leanMuHashOps (rec : ByteArray) : ByteArray :=
  (doMuHashOps rec).b

@[export lean_muhash_ser]
def leanMuHashSer (rec : ByteArray) : ByteArray :=
  (doMuHashSer rec).b

end Ffi
