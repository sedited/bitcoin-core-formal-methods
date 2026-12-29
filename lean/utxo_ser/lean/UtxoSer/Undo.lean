import UtxoSer.Types
import UtxoSer.Amount
import UtxoSer.Script
import ConsensusSer.VarInt
import ConsensusSer.TxSer
import Common.CompactSize

namespace UtxoSer

/-! ### `AmountCompression` and `TxOutCompression` (`src/compressor.h:98-116`) -/

/-- Serialize a `CAmount` (`int64_t`) via `AmountCompression::Ser` (`src/compressor.h:100-103`). -/
def serializeCompressedAmount (val : Int) : List UInt8 :=
  ConsensusSer.writeVarIntDefault (compressAmountU64 (Int64.ofInt val).toUInt64)

/-- Unserialize a `CAmount` (`int64_t`) via `AmountCompression::Unser` (`src/compressor.h:104-109`). -/
def unserializeCompressedAmount (bs : List UInt8) : Option (Int × List UInt8) := do
  let (v, rest) ← ConsensusSer.readVarIntDefault bs
  some ((decompressAmountU64 v).toInt64.toInt, rest)

/-- Serialize a `TxOut` via `TxOutCompression` (`src/compressor.h:113-116`) with a pluggable `PubKeyCodec`. -/
def serializeTxOutCompressionWith (codec : PubKeyCodec) (out : ConsensusSer.TxOut) : List UInt8 :=
  serializeCompressedAmount out.nValue ++ serializeCompressedScriptWith codec out.scriptPubKey

/-- Unserialize a `TxOut` via `TxOutCompression` (`src/compressor.h:113-116`) with a pluggable `PubKeyCodec`. -/
def unserializeTxOutCompressionWith (codec : PubKeyCodec) (bs : List UInt8) :
    Option (ConsensusSer.TxOut × List UInt8) := do
  let (nValue, bs) ← unserializeCompressedAmount bs
  let (scriptPubKey, bs) ← unserializeCompressedScriptWith codec bs
  some ({ nValue, scriptPubKey }, bs)

/-- `TxOutCompression::Ser` with the default exact `secp256k1Codec`. -/
def serializeTxOutCompression (out : ConsensusSer.TxOut) : List UInt8 :=
  serializeTxOutCompressionWith secp256k1Codec out

/-- `TxOutCompression::Unser` with the default exact `secp256k1Codec`. -/
def unserializeTxOutCompression (bs : List UInt8) : Option (ConsensusSer.TxOut × List UInt8) :=
  unserializeTxOutCompressionWith secp256k1Codec bs

/-! ### `Coin` serialization (`src/coins.h:74-90`) -/

/-- Bit-packed `(height << 1) | (coinbase ? 1 : 0)` code shared by `Coin` and `TxInUndoFormatter`. -/
def coinCode (nHeight : UInt32) (fCoinBase : Bool) : UInt32 :=
  (nHeight <<< 1) ||| (if fCoinBase then 1 else 0)

/-- Serialize a `Coin` (`Coin::Serialize` in `src/coins.h:74-80`) with a pluggable `PubKeyCodec`. -/
def serializeCoinWith (codec : PubKeyCodec) (c : Coin) : List UInt8 :=
  writeVarIntU32 (coinCode c.nHeight c.fCoinBase) ++
    serializeTxOutCompressionWith codec c.out

/-- Unserialize a `Coin` (`Coin::Unserialize` in `src/coins.h:82-89`) with a pluggable `PubKeyCodec`. -/
def unserializeCoinWith (codec : PubKeyCodec) (bs : List UInt8) : Option (Coin × List UInt8) := do
  let (code, bs) ← readVarIntU32 bs
  let nHeight := code >>> 1
  let fCoinBase := (code &&& 1) != 0
  let (out, bs) ← unserializeTxOutCompressionWith codec bs
  some ({ out, nHeight, fCoinBase }, bs)

/-- `Coin::Serialize` with the default exact `secp256k1Codec`. -/
def serializeCoin (c : Coin) : List UInt8 :=
  serializeCoinWith secp256k1Codec c

/-- `Coin::Unserialize` with the default exact `secp256k1Codec`. -/
def unserializeCoin (bs : List UInt8) : Option (Coin × List UInt8) :=
  unserializeCoinWith secp256k1Codec bs

/-! ### `TxInUndoFormatter`, `CTxUndo`, and `CBlockUndo` (`src/undo.h:22-70`) -/

/-- Serialize a spent `Coin` via `TxInUndoFormatter::Ser` (`src/undo.h:24-33`).
    When `c.nHeight > 0`, emits the legacy compatibility dummy byte `0x00`. -/
def serializeTxInUndoWith (codec : PubKeyCodec) (c : Coin) : List UInt8 :=
  writeVarIntU32 (coinCode c.nHeight c.fCoinBase) ++
    (if c.nHeight > 0 then [0x00] else []) ++
    serializeTxOutCompressionWith codec c.out

/-- Unserialize a spent `Coin` via `TxInUndoFormatter::Unser` (`src/undo.h:35-49`).
    When `nHeight > 0`, reads and discards a `uint32_t` VarInt `nVersionDummy`. -/
def unserializeTxInUndoWith (codec : PubKeyCodec) (bs : List UInt8) : Option (Coin × List UInt8) := do
  let (code, bs) ← readVarIntU32 bs
  let nHeight := code >>> 1
  let fCoinBase := (code &&& 1) != 0
  let bs ← if nHeight > 0 then
    let (_, bs') ← readVarIntU32 bs
    some bs'
  else
    some bs
  let (out, bs) ← unserializeTxOutCompressionWith codec bs
  some ({ out, nHeight, fCoinBase }, bs)

/-- `TxInUndoFormatter::Ser` with the default exact `secp256k1Codec`. -/
def serializeTxInUndo (c : Coin) : List UInt8 :=
  serializeTxInUndoWith secp256k1Codec c

/-- `TxInUndoFormatter::Unser` with the default exact `secp256k1Codec`. -/
def unserializeTxInUndo (bs : List UInt8) : Option (Coin × List UInt8) :=
  unserializeTxInUndoWith secp256k1Codec bs

/-- Serialize a `TxUndo` (`CTxUndo`, `VectorFormatter<TxInUndoFormatter>`, `src/undo.h:53-60`). -/
def serializeTxUndoWith (codec : PubKeyCodec) (u : TxUndo) : List UInt8 :=
  Common.CompactSize.encode u.vprevout.length ++
    ConsensusSer.serializeList (serializeTxInUndoWith codec) u.vprevout

/-- Unserialize a `TxUndo` (`CTxUndo`, `src/undo.h:53-60`). -/
def unserializeTxUndoWith (codec : PubKeyCodec) (bs : List UInt8) : Option (TxUndo × List UInt8) := do
  let (count, bs) ← Common.CompactSize.readCompactSize bs true
  let (vprevout, bs) ← ConsensusSer.readList count.toNat (unserializeTxInUndoWith codec) bs
  some ({ vprevout }, bs)

/-- `CTxUndo::Serialize` with the default exact `secp256k1Codec`. -/
def serializeTxUndo (u : TxUndo) : List UInt8 :=
  serializeTxUndoWith secp256k1Codec u

/-- `CTxUndo::Unserialize` with the default exact `secp256k1Codec`. -/
def unserializeTxUndo (bs : List UInt8) : Option (TxUndo × List UInt8) :=
  unserializeTxUndoWith secp256k1Codec bs

/-- Serialize a `BlockUndo` (`CBlockUndo`, `std::vector<CTxUndo>`, `src/undo.h:63-69`). -/
def serializeBlockUndoWith (codec : PubKeyCodec) (bu : BlockUndo) : List UInt8 :=
  Common.CompactSize.encode bu.vtxundo.length ++
    ConsensusSer.serializeList (serializeTxUndoWith codec) bu.vtxundo

/-- Unserialize a `BlockUndo` (`CBlockUndo`, `src/undo.h:63-69`). -/
def unserializeBlockUndoWith (codec : PubKeyCodec) (bs : List UInt8) :
    Option (BlockUndo × List UInt8) := do
  let (count, bs) ← Common.CompactSize.readCompactSize bs true
  let (vtxundo, bs) ← ConsensusSer.readList count.toNat (unserializeTxUndoWith codec) bs
  some ({ vtxundo }, bs)

/-- `CBlockUndo::Serialize` with the default exact `secp256k1Codec`. -/
def serializeBlockUndo (bu : BlockUndo) : List UInt8 :=
  serializeBlockUndoWith secp256k1Codec bu

/-- `CBlockUndo::Unserialize` with the default exact `secp256k1Codec`. -/
def unserializeBlockUndo (bs : List UInt8) : Option (BlockUndo × List UInt8) :=
  unserializeBlockUndoWith secp256k1Codec bs

end UtxoSer
