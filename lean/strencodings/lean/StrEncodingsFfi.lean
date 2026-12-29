import Common.Wire
import ConvertBits
import Base64
import Base32
import Hex
import Parsers
import Address
import SignMessage

namespace StrEncodingsFfi

open Wire
open StrEncodings

def writeOptBytes (w : Wr) : Option (List UInt8) → Wr
  | none => w.bool false
  | some bs => (w.bool true).lenList bs

def decodeBase64Mutant (input : List UInt8) : Option (List UInt8) :=
  if input.length % 4 != 0 then none
  else
    let s1 := stripOneEq input
    let s2 := stripOneEq s1
    match convertBitsWith 6 8 true decodeBase64Char s2 with
    | none => none
    | some ns => some (ns.map UInt8.ofNat)

def splitHostPortMutant (inp : List UInt8) (initPort : UInt16) : Bool × UInt16 × List UInt8 :=
  match findLastByte 0x3a inp with
  | none =>
    (true, initPort, stripOuterBrackets inp)
  | some colon =>
    let fBracketed := inp.getD 0 0 == 0x5b && inp.getD (colon - 1) 0 == 0x5d
    let fMultiColon := colon != 0 && (findLastByte 0x3a (inp.take colon)).isSome
    if colon == 0 || fBracketed || !fMultiColon then
      match toIntegralU16 (inp.drop (colon + 1)) 10 with
      | some n =>
        (true, n, stripOuterBrackets (inp.take colon))
      | none =>
        (false, initPort, stripOuterBrackets inp)
    else
      (true, initPort, stripOuterBrackets inp)

def messageHashMutant (msg : List UInt8) : List UInt8 :=
  Sha256.hash256 (Bytes.serBytes ("Bitcoin Signed Message:\r\n".toUTF8.toList) ++ Bytes.serBytes msg)

def byteUnitOfU8 (b : UInt8) : ByteUnit :=
  match b.toNat % 9 with
  | 0 => .NOOP
  | 1 => .k
  | 2 => .K
  | 3 => .m
  | 4 => .M
  | 5 => .g
  | 6 => .G
  | 7 => .t
  | _ => .T

def runMode (rec : ByteArray) : Wr :=
  let r := Rd.mk rec 0
  let (mode, r) := r.u8
  let (cal, r) := r.u8
  let w0 := Wr.mk ByteArray.empty
  if mode == 0 then
    let (raw, r) := r.lenList
    let (encIn, _) := r.lenList
    let encoded := encodeBase64 raw
    let decFn := if cal == 1 then decodeBase64Mutant else decodeBase64
    let decoded := decFn encIn
    let roundtrip := decFn encoded
    let w1 := w0.lenList encoded
    let w2 := writeOptBytes w1 decoded
    writeOptBytes w2 roundtrip
  else if mode == 1 then
    let (padFlag, r) := r.bool
    let (raw, r) := r.lenList
    let (encIn, _) := r.lenList
    let encoded := encodeBase32 raw padFlag
    let decoded := decodeBase32 encIn
    let roundtrip := decodeBase32 encoded
    let w1 := w0.lenList encoded
    let w2 := writeOptBytes w1 decoded
    writeOptBytes w2 roundtrip
  else if mode == 2 then
    let (ch, r) := r.u8
    let (raw, r) := r.lenList
    let (hexIn, r) := r.lenList
    let (bitsIn, r) := r.lenList
    let (from5In, _) := r.lenList
    let hd := hexDigit ch
    let hs := hexStr raw
    let ih := isHex hexIn
    let tph := tryParseHex hexIn
    let ph := parseHex hexIn
    let cb85p := (convertBits 8 5 true (bitsIn.map UInt8.toNat)).map (·.map UInt8.ofNat)
    let cb85n := (convertBits 8 5 false (bitsIn.map UInt8.toNat)).map (·.map UInt8.ofNat)
    let cb58n := (convertBits 5 8 false (from5In.map (fun b => b.toNat % 32))).map (·.map UInt8.ofNat)
    let cb58p := (convertBits 5 8 true (from5In.map (fun b => b.toNat % 32))).map (·.map UInt8.ofNat)
    let w1 := w0.i32 hd
    let w2 := w1.lenList hs
    let w3 := w2.bool ih
    let w4 := writeOptBytes w3 tph
    let w5 := w4.lenList ph
    let w6 := writeOptBytes w5 cb85p
    let w7 := writeOptBytes w6 cb85n
    let w8 := writeOptBytes w7 cb58n
    writeOptBytes w8 cb58p
  else if mode == 3 then
    let (initPort, r) := r.u16
    let (hpIn, r) := r.lenList
    let (intIn, r) := r.lenList
    let (baseByte, r) := r.u8
    let (buIn, r) := r.lenList
    let (buDef, _) := r.u8
    let splitFn := if cal == 2 then splitHostPortMutant else splitHostPort
    let (ok, pOut, hOut) := splitFn hpIn initPort
    let base : Nat := if baseByte == 0 then 10 else 16
    let u16r := toIntegralU16 intIn base
    let u64r := toIntegralU64 intIn base
    let i64r := toIntegralI64 intIn base
    let bur := parseByteUnits buIn (byteUnitOfU8 buDef)
    let w1 := w0.bool ok
    let w2 := w1.u16 pOut
    let w3 := w2.lenList hOut
    let w4 := match u16r with
      | none => w3.bool false
      | some v => (w3.bool true).u16 v
    let w5 := match u64r with
      | none => w4.bool false
      | some v => (w4.bool true).u64 v
    let w6 := match i64r with
      | none => w5.bool false
      | some v => (w5.bool true).i64 v.toInt
    match bur with
    | none => w6.bool false
    | some v => (w6.bool true).u64 v
  else
    let (doSign, r) := r.bool
    let (compressed, r) := r.bool
    let (privkey, r) := r.lenList
    let (addr, r) := r.lenList
    let (sig, r) := r.lenList
    let (msg, _) := r.lenList
    let mh := if cal == 3 then messageHashMutant msg else messageHash msg
    let w1 := w0.lenList mh
    let w2 :=
      if doSign then
        writeOptBytes w1 (messageSign privkey compressed msg)
      else
        w1.bool false
    let vr :=
      if cal == 3 then
        match decodeDestination addr with
        | .invalid => MessageVerificationResult.ERR_INVALID_ADDRESS
        | .nonKey => .ERR_ADDRESS_NO_KEY
        | .pkHash expectedHash =>
          match decodeBase64 sig with
          | none => .ERR_MALFORMED_SIGNATURE
          | some sigBytes =>
            match recoverCompact mh sigBytes with
            | none => .ERR_PUBKEY_NOT_RECOVERED
            | some pubkeyBytes =>
              if Sha256.hash160 pubkeyBytes == expectedHash then .OK else .ERR_NOT_SIGNED
      else
        messageVerify addr sig msg
    w2.u8 vr.toUInt8

@[export lean_strencodings_run]
def leanStrencodingsRun (rec : ByteArray) : ByteArray :=
  (runMode rec).b

end StrEncodingsFfi
