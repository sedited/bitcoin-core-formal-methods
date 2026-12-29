import UtxoSer.Types
import Common.CompactSize

namespace UtxoSer

/-! ### Pure secp256k1 point validation & decompression for uncompressed P2PK (`nSize = 4, 5`) -/

/-- secp256k1 field prime `p = 2^256 - 2^32 - 977`. -/
def SECP256K1_P : Nat :=
  0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F

/-- Square-root exponent `(p + 1) / 4` (valid since `p ≡ 3 (mod 4)`). -/
def SECP256K1_SQRT_EXP : Nat :=
  (SECP256K1_P + 1) / 4

/-- Big-endian decoding of a byte list into a natural number. -/
def beNat (bs : List UInt8) : Nat :=
  bs.foldl (fun acc b => acc * 256 + b.toNat) 0

/-- Big-endian 32-byte encoding of a natural number (mod `2^256`). -/
def be256Bytes (n : Nat) : List UInt8 :=
  (List.range 32).map (fun i => UInt8.ofNat (n / 2 ^ (8 * (31 - i))))

/-- Modular exponentiation `base ^ exp % modulus` via binary exponentiation. -/
def modPow (base exp modulus : Nat) : Nat :=
  if modulus ≤ 1 then 0
  else go (base % modulus) exp 1
where
  go (b e acc : Nat) : Nat :=
    if h : e == 0 then
      acc
    else
      let acc' := if e % 2 == 1 then (acc * b) % modulus else acc
      go ((b * b) % modulus) (e / 2) acc'
  termination_by e
  decreasing_by
    have : e ≠ 0 := by simpa using h
    omega

/-- Pluggable public-key codec interface for uncompressed P2PK script compression (`nSize = 4, 5`).
    Separates curve arithmetic from script framing so proofs can quantify over any lawful codec
    while execution defaults to exact pure-Lean `secp256k1Codec`. -/
structure PubKeyCodec where
  /-- Check whether a 65-byte uncompressed key (`0x04 || X || Y`) is a valid secp256k1 point
      (`CPubKey::IsFullyValid()` in `src/pubkey.cpp:320-325`). -/
  isFullyValidUncompressed : List UInt8 → Bool
  /-- Decompress a compressed key (`prefix ∈ {0x02, 0x03}`, 32-byte X) into a 65-byte uncompressed key
      (`CPubKey::Decompress()` in `src/pubkey.cpp:327-339`). -/
  decompress : UInt8 → List UInt8 → Option (List UInt8)

/-- Lawfulness contract for a `PubKeyCodec`: any valid 65-byte uncompressed key decompresses
    uniquely back to itself from its X coordinate and Y parity. -/
def PubKeyCodec.Lawful (c : PubKeyCodec) : Prop :=
  ∀ pk : List UInt8,
    pk.length = 65 →
    pk.getD 0 0 = 0x04 →
    c.isFullyValidUncompressed pk = true →
    let tag : UInt8 := if (pk.getD 64 0).toNat % 2 == 1 then 0x03 else 0x02
    c.decompress tag ((pk.drop 1).take 32) = some pk

/-- Exact pure-Lean secp256k1 uncompressed-key validator (`y^2 ≡ x^3 + 7 (mod p)`, `x < p`, `y < p`). -/
def secp256k1IsValidUncompressed (pk : List UInt8) : Bool :=
  if pk.length == 65 && pk.getD 0 0 == 0x04 then
    let x := beNat ((pk.drop 1).take 32)
    let y := beNat ((pk.drop 33).take 32)
    let p := SECP256K1_P
    decide (x < p ∧ y < p ∧ (y * y) % p = (x * x * x + 7) % p)
  else
    false

/-- Exact pure-Lean secp256k1 point decompression from `(tag ∈ {0x02, 0x03}, xBytes[32])`. -/
def secp256k1Decompress (tag : UInt8) (xBytes : List UInt8) : Option (List UInt8) :=
  if (tag == 0x02 || tag == 0x03) && xBytes.length == 32 then
    let x := beNat xBytes
    let p := SECP256K1_P
    if x ≥ p then
      none
    else
      let rhs := (x * x * x + 7) % p
      let y0 := modPow rhs SECP256K1_SQRT_EXP p
      if (y0 * y0) % p != rhs then
        none
      else
        let wantOdd := tag == 0x03
        let y := if (y0 % 2 == 1) == wantOdd then y0 else if y0 == 0 then 0 else p - y0
        some (0x04 :: xBytes ++ be256Bytes y)
  else
    none

/-- Default exact pure-Lean secp256k1 `PubKeyCodec` matching `libsecp256k1` bit-for-bit. -/
def secp256k1Codec : PubKeyCodec :=
  { isFullyValidUncompressed := secp256k1IsValidUncompressed
    decompress := secp256k1Decompress }

/-- Trivial codec that rejects all uncompressed P2PK keys (useful for non-uncompressed testing). -/
def noUncompressedCodec : PubKeyCodec :=
  { isFullyValidUncompressed := fun _ => false
    decompress := fun _ _ => none }

/-! ### Script template matchers (`IsToKeyID`, `IsToScriptID`, `IsToPubKey` in `src/compressor.cpp:19-53`) -/

/-- Match P2PKH: `OP_DUP OP_HASH160 <20 bytes> OP_EQUALVERIFY OP_CHECKSIG` (25 bytes). -/
def isToKeyID (script : List UInt8) : Option (List UInt8) :=
  if script.length == 25 &&
     script.getD 0 0 == OP_DUP &&
     script.getD 1 0 == OP_HASH160 &&
     script.getD 2 0 == 20 &&
     script.getD 23 0 == OP_EQUALVERIFY &&
     script.getD 24 0 == OP_CHECKSIG then
    some ((script.drop 3).take 20)
  else
    none

/-- Match P2SH: `OP_HASH160 <20 bytes> OP_EQUAL` (23 bytes). -/
def isToScriptID (script : List UInt8) : Option (List UInt8) :=
  if script.length == 23 &&
     script.getD 0 0 == OP_HASH160 &&
     script.getD 1 0 == 20 &&
     script.getD 22 0 == OP_EQUAL then
    some ((script.drop 2).take 20)
  else
    none

/-- Match compressed P2PK: `<33 bytes starting with 0x02 or 0x03> OP_CHECKSIG` (35 bytes).
    Note: Bitcoin Core does not perform curve validation on compressed P2PK (`compressor.cpp:42-46`). -/
def isToCompressedPubKey (script : List UInt8) : Option (Nat × List UInt8) :=
  if script.length == 35 &&
     script.getD 0 0 == 33 &&
     script.getD 34 0 == OP_CHECKSIG &&
     (script.getD 1 0 == 0x02 || script.getD 1 0 == 0x03) then
    some ((script.getD 1 0).toNat, (script.drop 2).take 32)
  else
    none

/-- Match valid uncompressed P2PK: `<65 bytes starting with 0x04> OP_CHECKSIG` (67 bytes),
    validated via `codec.isFullyValidUncompressed` (`compressor.cpp:47-51, 78-81`). -/
def isToUncompressedPubKey (codec : PubKeyCodec) (script : List UInt8) : Option (Nat × List UInt8) :=
  if script.length == 67 &&
     script.getD 0 0 == 65 &&
     script.getD 66 0 == OP_CHECKSIG &&
     script.getD 1 0 == 0x04 then
    let pk := (script.drop 1).take 65
    if codec.isFullyValidUncompressed pk then
      let tag := 4 + (script.getD 65 0).toNat % 2
      some (tag, (script.drop 2).take 32)
    else
      none
  else
    none

/-! ### `CompressScript`, `GetSpecialScriptSize`, `DecompressScript` (`src/compressor.cpp:55-138`) -/

/-- Special payload byte length for a special script type `nSize < 6` (`GetSpecialScriptSize`). -/
def getSpecialScriptSize (nSize : Nat) : Nat :=
  if nSize == 0 || nSize == 1 then
    20
  else if nSize == 2 || nSize == 3 || nSize == 4 || nSize == 5 then
    32
  else
    0

/-- Attempt to compress `script` into a special template `(nSize, payload)` with `nSize < 6`
    (`CompressScript` in `src/compressor.cpp:55-84`). Returns `none` for raw scripts. -/
def compressScriptWith (codec : PubKeyCodec) (script : List UInt8) : Option (Nat × List UInt8) :=
  match isToKeyID script with
  | some h => some (0, h)
  | none =>
    match isToScriptID script with
    | some h => some (1, h)
    | none =>
      match isToCompressedPubKey script with
      | some p => some p
      | none => isToUncompressedPubKey codec script

/-- `compressScript` instantiated with the exact pure-Lean `secp256k1Codec`. -/
def compressScript (script : List UInt8) : Option (Nat × List UInt8) :=
  compressScriptWith secp256k1Codec script

/-- Reconstruct a script from a special template `(nSize, data)` (`DecompressScript` in `src/compressor.cpp:95-138`).
    Returns `none` if `nSize ≥ 6`, `data.length` does not match `getSpecialScriptSize nSize`,
    or `codec.decompress` fails for `nSize ∈ {4, 5}`. -/
def decompressScriptWith (codec : PubKeyCodec) (nSize : Nat) (data : List UInt8) :
    Option (List UInt8) :=
  match nSize with
  | 0 =>
    if data.length == 20 then
      some ([OP_DUP, OP_HASH160, 20] ++ data ++ [OP_EQUALVERIFY, OP_CHECKSIG])
    else none
  | 1 =>
    if data.length == 20 then
      some ([OP_HASH160, 20] ++ data ++ [OP_EQUAL])
    else none
  | 2 =>
    if data.length == 32 then
      some ([33, 0x02] ++ data ++ [OP_CHECKSIG])
    else none
  | 3 =>
    if data.length == 32 then
      some ([33, 0x03] ++ data ++ [OP_CHECKSIG])
    else none
  | 4 =>
    if data.length == 32 then
      match codec.decompress 0x02 data with
      | some pk =>
        if pk.length == 65 then
          some ([65] ++ pk ++ [OP_CHECKSIG])
        else none
      | none => none
    else none
  | 5 =>
    if data.length == 32 then
      match codec.decompress 0x03 data with
      | some pk =>
        if pk.length == 65 then
          some ([65] ++ pk ++ [OP_CHECKSIG])
        else none
      | none => none
    else none
  | _ => none

/-- `decompressScript` instantiated with the exact pure-Lean `secp256k1Codec`. -/
def decompressScript (nSize : Nat) (data : List UInt8) : Option (List UInt8) :=
  decompressScriptWith secp256k1Codec nSize data

/-! ### `ScriptCompression` wire formatter (`src/compressor.h:54-96`) -/

/-- Serialize a script via `ScriptCompression::Ser` (`src/compressor.h:64-74`) using a pluggable `PubKeyCodec`. -/
def serializeCompressedScriptWith (codec : PubKeyCodec) (script : List UInt8) : List UInt8 :=
  match compressScriptWith codec script with
  | some (nSize, payload) => UInt8.ofNat nSize :: payload
  | none => writeVarIntU32 (UInt32.ofNat (script.length + N_SPECIAL_SCRIPTS)) ++ script

/-- Unserialize a script via `ScriptCompression::Unser` (`src/compressor.h:76-95`) using a pluggable `PubKeyCodec`.
    Matches Bitcoin Core bit-for-bit:
    - For `nSize < 6`: reads `getSpecialScriptSize nSize` bytes and calls `decompressScriptWith`;
      if decompression fails (`nSize ∈ {4, 5}` invalid pubkey), leaves `script` empty `[]` without throwing.
    - For `nSize ≥ 6` with `nSize - 6 > MAX_SCRIPT_SIZE`: skips `nSize - 6` bytes from stream and returns `[OP_RETURN]`.
    - Otherwise reads `nSize - 6` raw script bytes. -/
def unserializeCompressedScriptWith (codec : PubKeyCodec) (bs : List UInt8) :
    Option (List UInt8 × List UInt8) := do
  let (nSizeU32, rest) ← readVarIntU32 bs
  let nSize := nSizeU32.toNat
  if nSize < N_SPECIAL_SCRIPTS then
    let (vch, rest') ← Common.CompactSize.readBytes rest (getSpecialScriptSize nSize)
    match decompressScriptWith codec nSize vch with
    | some script => some (script, rest')
    | none => some ([], rest')
  else
    let rawSize := nSize - N_SPECIAL_SCRIPTS
    if rawSize > MAX_SCRIPT_SIZE then
      let (_, rest') ← Common.CompactSize.readBytes rest rawSize
      some ([OP_RETURN], rest')
    else
      Common.CompactSize.readBytes rest rawSize

/-- `ScriptCompression::Ser` with the default exact `secp256k1Codec`. -/
def serializeCompressedScript (script : List UInt8) : List UInt8 :=
  serializeCompressedScriptWith secp256k1Codec script

/-- `ScriptCompression::Unser` with the default exact `secp256k1Codec`. -/
def unserializeCompressedScript (bs : List UInt8) : Option (List UInt8 × List UInt8) :=
  unserializeCompressedScriptWith secp256k1Codec bs

end UtxoSer
