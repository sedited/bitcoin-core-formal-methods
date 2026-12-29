import Common.FeeFrac
import RbfPolicy
import Proofs
import Common.Wire

open Wire
open Common
open Mempool

namespace Ffi

def _root_.Wire.Rd.outPoint (r : Rd) : OutPoint × Rd :=
  let (t, r) := r.u32
  let (n, r) := r.u32
  (⟨t.toNat, n.toNat⟩, r)

def _root_.Wire.Rd.tx (r : Rd) : Tx × Rd :=
  let (i, r) := r.u32
  let (ins, r) := r.list Wire.Rd.outPoint
  let (nOut, r) := r.u32
  let (fee, r) := r.i64
  let (vsize, r) := r.i64
  let (weight, r) := r.i64
  (⟨i.toNat, ins, nOut.toNat, fee, vsize, weight⟩, r)

def _root_.Wire.Rd.env (r : Rd) : Env × Rd :=
  let (minRelay, r) := r.feefrac
  let (incr, r) := r.feefrac
  let (minFee, r) := r.feefrac
  let (cc, r) := r.u32
  let (cs, r) := r.i64
  let (conf, r) := r.list Wire.Rd.outPoint
  (⟨⟨minRelay, incr, minFee, cc.toNat, cs⟩, conf⟩, r)

def _root_.Wire.Rd.diagram (r : Rd) : Diagram × Rd :=
  let (o, r) := r.feeFracList
  let (n, r) := r.feeFracList
  ((o, n), r)

def paysCode : Option PaysErr → UInt8
  | none => 0
  | some .lessFees => 1
  | some .notEnoughAdditional => 2

def txResultCode : TxResult → UInt8
  | .unset => 0
  | .consensus => 1
  | .missingInputs => 4
  | .conflict => 8
  | .mempoolPolicy => 9
  | .reconsiderable => 11

def pkgResultCode : PkgResult → UInt8
  | .unset => 0
  | .policy => 1
  | .tx => 2

def resultTypeCode : ResultType → UInt8
  | .valid => 0
  | .invalid => 1
  | .mempoolEntry => 2

def _root_.Wire.Wr.acceptResult (w : Wr) (a : AcceptResult) : Wr :=
  ((((w.u8 (resultTypeCode a.rtype)).u8 (txResultCode a.state.result)).str a.state.reason).u8
    (paysCode a.state.pays)).natList a.replaced

def _root_.Wire.Wr.pkgState (w : Wr) (s : PkgState) : Wr :=
  ((w.u8 (pkgResultCode s.result)).str s.reason).u8 (paysCode s.pays)

def doAcceptSingle (rec : ByteArray) : Wr :=
  let r := Rd.mk rec 0
  let (env, r) := r.env
  let (pool, r) := r.list Wire.Rd.tx
  let (tape, r) := r.list Wire.Rd.diagram
  let (t, _) := r.tx
  let o := acceptSingle env pool tape t
  (((Wr.mk ByteArray.empty).acceptResult o.result).natList (ids o.pool)).u32
    (tape.length - o.tape.length).toUInt32

def doAcceptPackage (rec : ByteArray) : Wr :=
  let r := Rd.mk rec 0
  let (env, r) := r.env
  let (pool, r) := r.list Wire.Rd.tx
  let (tape, r) := r.list Wire.Rd.diagram
  let (pkg, _) := r.list Wire.Rd.tx
  let o := acceptPackage env pool tape pkg
  let w := ((Wr.mk ByteArray.empty).pkgState o.state).u32 o.results.length.toUInt32
  let w := o.results.foldl (fun w (i, a) => (w.u32 i.toUInt32).acceptResult a) w
  (w.natList (ids o.pool)).u32 (tape.length - o.tape.length).toUInt32

def doCompareChunks (rec : ByteArray) : Wr :=
  let r := Rd.mk rec 0
  let (c0, r) := r.feeFracList
  let (c1, _) := r.feeFracList
  (Wr.mk ByteArray.empty).u8 (partOrdToU8 (compareChunks c0 c1))

def doImproveDiagram (rec : ByteArray) : Wr :=
  let r := Rd.mk rec 0
  let (oldC, r) := r.feeFracList
  let (newC, _) := r.feeFracList
  (Wr.mk ByteArray.empty).bool (improvesFeerateDiagram oldC newC)

def doGetFee (rec : ByteArray) : Wr :=
  let r := Rd.mk rec 0
  let (rawRelay, r) := r.feefrac
  let (vsize, _) := r.i32
  let fr := mkFeeRate rawRelay.fee rawRelay.size
  (Wr.mk ByteArray.empty).i64 (getFee fr vsize)

def doPaysForRBF (rec : ByteArray) : Wr :=
  let r := Rd.mk rec 0
  let (origFee, r) := r.i64
  let (replFee, r) := r.i64
  let (replVsize, r) := r.i32
  let (rawRelay, _) := r.feefrac
  let fr := mkFeeRate rawRelay.fee rawRelay.size
  (Wr.mk ByteArray.empty).u8 (paysCode (paysForRBFError origFee replFee replVsize fr))

@[export lean_mempool_compare_chunks]
def leanMempoolCompareChunks (rec : ByteArray) : ByteArray :=
  (doCompareChunks rec).b

@[export lean_mempool_improve_diagram]
def leanMempoolImproveDiagram (rec : ByteArray) : ByteArray :=
  (doImproveDiagram rec).b

@[export lean_mempool_get_fee]
def leanMempoolGetFee (rec : ByteArray) : ByteArray :=
  (doGetFee rec).b

@[export lean_mempool_pays_for_rbf]
def leanMempoolPaysForRBF (rec : ByteArray) : ByteArray :=
  (doPaysForRBF rec).b

@[export lean_mempool_accept_single]
def leanMempoolAcceptSingle (rec : ByteArray) : ByteArray :=
  (doAcceptSingle rec).b

@[export lean_mempool_accept_package]
def leanMempoolAcceptPackage (rec : ByteArray) : ByteArray :=
  (doAcceptPackage rec).b

end Ffi
