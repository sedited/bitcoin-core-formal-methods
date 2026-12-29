import HttpSpec
import Common.Wire

open Wire
open HttpSpec

namespace Ffi

def doRun (rec : ByteArray) : Wr := Id.run do
  let r := Rd.mk rec 0
  let (modeByte, r) := r.u8
  let mode : Mode := if modeByte == 1 then .strictRfc else .coreCompat
  let (nChunks, r) := r.u32
  let mut rCur := r
  let mut chunks : List ByteArray := []
  for _ in [0:nChunks.toNat] do
    let (c, rNext) := rCur.bytes
    chunks := chunks ++ [c]
    rCur := rNext
  let st := feedChunks mode {} chunks
  let mut w := Wr.mk ByteArray.empty
  w := w.bool st.disconnect
  w := w.bool st.keepAlive
  w := w.u8 st.curReq.phase.toReqStateUInt8
  match st.error with
  | none =>
    w := w.bool false
  | some err =>
    w := w.bool true
    w := w.u32 (UInt32.ofNat err.status)
    w := w.u8 (UInt8.ofNat err.version.major)
    w := w.u8 (UInt8.ofNat err.version.minor)
    w := w.bool err.replyKeepAlive
  w := w.bytes (if st.disconnect then ByteArray.empty else st.lineBuf)
  w := w.u32 (UInt32.ofNat st.completed.size)
  for c in st.completed do
    w := w.u8 c.method.toUInt8
    w := w.u8 (UInt8.ofNat c.version.major)
    w := w.u8 (UInt8.ofNat c.version.minor)
    w := w.bytes c.target
    w := w.bytes c.body
    w := w.u32 (UInt32.ofNat c.replyStatus)
    w := w.bool c.replyKeepAlive
    w := w.u32 (UInt32.ofNat c.headers.size)
    for h in c.headers do
      w := w.bytes h.key
      w := w.bytes h.val
  w := w.bytes st.sentWire
  return w

@[export lean_httpserver_run]
def leanHttpserverRun (rec : ByteArray) : ByteArray :=
  (doRun rec).b

end Ffi
