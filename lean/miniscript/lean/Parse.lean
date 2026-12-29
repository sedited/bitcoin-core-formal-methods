import Types

open Miniscript

namespace Miniscript

def MAX_STANDARD_P2WSH_SCRIPT_SIZE : Nat := 3600
def MAX_TAPSCRIPT_SCRIPT_SIZE : Nat := 329482
def MAX_OPS_PER_SCRIPT : Nat := 201
def MAX_STACK_SIZE : Nat := 1000
def MAX_STANDARD_P2WSH_STACK_ITEMS : Nat := 100
def MAX_PUBKEYS_PER_MULTISIG : Nat := 20
def MAX_PUBKEYS_PER_MULTI_A : Nat := 999

def maxScriptSize : MsContext → Nat
  | .p2wsh => MAX_STANDARD_P2WSH_SCRIPT_SIZE
  | .tapscript => MAX_TAPSCRIPT_SCRIPT_SIZE

def scriptNumBytes (v : Int) : List UInt8 :=
  if v == 0 then []
  else
    let neg := v < 0
    let absV := v.natAbs
    let rec go (n : Nat) (acc : List UInt8) : List UInt8 :=
      if h : n = 0 then acc.reverse
      else
        have _ : n / 256 < n := Nat.div_lt_self (Nat.pos_of_ne_zero h) (by decide)
        go (n / 256) (UInt8.ofNat (n % 256) :: acc)
    let raw := go absV []
    match raw.reverse with
    | [] => []
    | last :: rest =>
      if (last &&& 0x80) != 0 then
        raw ++ [if neg then 0x80 else 0x00]
      else if neg then
        (rest.reverse) ++ [last ||| 0x80]
      else
        raw

def pushData (bs : List UInt8) : List UInt8 :=
  let n := bs.length
  if n < 0x4c then
    UInt8.ofNat n :: bs
  else if n ≤ 0xff then
    0x4c :: UInt8.ofNat n :: bs
  else if n ≤ 0xffff then
    0x4d :: UInt8.ofNat (n % 256) :: UInt8.ofNat (n / 256) :: bs
  else
    0x4e :: UInt8.ofNat (n % 256) :: UInt8.ofNat ((n / 256) % 256) ::
      UInt8.ofNat ((n / 65536) % 256) :: UInt8.ofNat ((n / 16777216) % 256) :: bs

def pushInt (v : Int) : List UInt8 :=
  if v == -1 then [0x4f]
  else if v == 0 then [0x00]
  else if v ≥ 1 && v ≤ 16 then [UInt8.ofNat (0x50 + v.toNat)]
  else pushData (scriptNumBytes v)

def pushIntLen (v : Nat) : Nat :=
  (pushInt (Int.ofNat v)).length

def toPKBytes (ctx : MsContext) (id : UInt8) : List UInt8 :=
  match ctx with
  | .p2wsh => 0x02 :: List.replicate 31 0 ++ [id]
  | .tapscript => List.replicate 31 0 ++ [id]

def toPKHBytes (ctx : MsContext) (id : UInt8) : List UInt8 :=
  match ctx with
  | .p2wsh => 0x11 :: List.replicate 18 0 ++ [id]
  | .tapscript => 0x22 :: List.replicate 18 0 ++ [id]

structure MaxNat where
  valid : Bool
  val : Nat
  deriving Repr, DecidableEq, Inhabited

def MaxNat.none : MaxNat := ⟨false, 0⟩
def MaxNat.some (v : Nat) : MaxNat := ⟨true, v⟩

def MaxNat.add (a b : MaxNat) : MaxNat :=
  if !a.valid || !b.valid then MaxNat.none else MaxNat.some (a.val + b.val)

def MaxNat.or (a b : MaxNat) : MaxNat :=
  if !a.valid then b
  else if !b.valid then a
  else MaxNat.some (Nat.max a.val b.val)

structure OpsInfo where
  count : Nat
  sat : MaxNat
  dsat : MaxNat
  deriving Repr, DecidableEq, Inhabited

structure SatInfo where
  valid : Bool
  netdiff : Int
  exec : Int
  deriving Repr, DecidableEq, Inhabited

def SatInfo.none : SatInfo := ⟨false, 0, 0⟩
def SatInfo.mk1 (nd ex : Int) : SatInfo := ⟨true, nd, ex⟩
def SatInfo.empty : SatInfo := ⟨true, 0, 0⟩
def SatInfo.push : SatInfo := ⟨true, -1, 0⟩
def SatInfo.hash : SatInfo := ⟨true, 0, 0⟩
def SatInfo.nop : SatInfo := ⟨true, 0, 0⟩
def SatInfo.opIf : SatInfo := ⟨true, 1, 1⟩
def SatInfo.binOp : SatInfo := ⟨true, 1, 1⟩
def SatInfo.opDup : SatInfo := ⟨true, -1, 0⟩
def SatInfo.opIfDup (nz : Bool) : SatInfo := ⟨true, if nz then -1 else 0, 0⟩
def SatInfo.opEqualVerify : SatInfo := ⟨true, 2, 2⟩
def SatInfo.opEqual : SatInfo := ⟨true, 1, 1⟩
def SatInfo.opSize : SatInfo := ⟨true, -1, 0⟩
def SatInfo.opCheckSig : SatInfo := ⟨true, 1, 1⟩
def SatInfo.op0NotEqual : SatInfo := ⟨true, 0, 0⟩
def SatInfo.opVerify : SatInfo := ⟨true, 1, 1⟩

def SatInfo.union (a b : SatInfo) : SatInfo :=
  if !a.valid && !b.valid then SatInfo.none
  else if !a.valid then b
  else if !b.valid then a
  else ⟨true, max a.netdiff b.netdiff, max a.exec b.exec⟩

def SatInfo.concat (a b : SatInfo) : SatInfo :=
  if !a.valid || !b.valid then SatInfo.none
  else ⟨true, a.netdiff + b.netdiff, max b.exec (b.netdiff + a.exec)⟩

structure StackSizeInfo where
  sat : SatInfo
  dsat : SatInfo
  deriving Repr, DecidableEq, Inhabited

structure WitnessSizeInfo where
  sat : MaxNat
  dsat : MaxNat
  deriving Repr, DecidableEq, Inhabited

inductive Node where
  | mk (frag : Fragment) (k : UInt32) (keys : List UInt8) (data : List UInt8)
       (subs : List Node) (ctx : MsContext)
  deriving Repr

instance : Inhabited Node :=
  ⟨.mk .just0 0 [] [] [] .p2wsh⟩

def Node.frag : Node → Fragment | .mk f _ _ _ _ _ => f
def Node.k : Node → UInt32 | .mk _ k _ _ _ _ => k
def Node.keys : Node → List UInt8 | .mk _ _ ks _ _ _ => ks
def Node.data : Node → List UInt8 | .mk _ _ _ d _ _ => d
def Node.subs : Node → List Node | .mk _ _ _ _ ss _ => ss
def Node.ctx : Node → MsContext | .mk _ _ _ _ _ c => c

mutual
def nodeType : Node → MsType
  | .mk frag k _ _ subs ctx =>
    let subTypes := nodeTypeList subs
    let x := subTypes.getD 0 0
    let y := subTypes.getD 1 0
    let z := subTypes.getD 2 0
    calcType frag x y z subTypes k subs.length ctx

def nodeTypeList : List Node → List MsType
  | [] => []
  | s :: ss => nodeType s :: nodeTypeList ss
end

def computeScriptLen (frag : Fragment) (sub0typ : MsType) (subsize : Nat)
    (k : UInt32) (nSubs nKeys : Nat) (ctx : MsContext) : Nat :=
  match frag with
  | .just1 | .just0 => 1
  | .pkK => if isTapscript ctx then 33 else 34
  | .pkH => 24
  | .older | .after => 1 + pushIntLen k.toNat
  | .hash256 | .sha256 => 39
  | .hash160 | .ripemd160 => 27
  | .multi => 1 + pushIntLen nKeys + pushIntLen k.toNat + 34 * nKeys
  | .multiA => 34 * nKeys + pushIntLen k.toNat + 1
  | .andV => subsize
  | .wrapV => subsize + (if has sub0typ tx then 1 else 0)
  | .wrapS | .wrapC | .wrapN | .andB | .orB => subsize + 1
  | .wrapA | .orC => subsize + 2
  | .wrapD | .orD | .orI | .andOr => subsize + 3
  | .wrapJ => subsize + 4
  | .thresh => subsize + nSubs + pushIntLen k.toNat

mutual
def scriptLen : Node → Nat
  | .mk frag k keys _ subs ctx =>
    let subsize := scriptLenSum subs
    let sub0typ := match subs with | s :: _ => nodeType s | [] => 0
    computeScriptLen frag sub0typ subsize k subs.length keys.length ctx

def scriptLenSum : List Node → Nat
  | [] => 0
  | s :: ss => scriptLen s + scriptLenSum ss
end

def calcOpsThreshAux (k : UInt32) : List OpsInfo → Nat → Array MaxNat → OpsInfo
  | [], count, sats =>
    ⟨count, sats.getD k.toNat MaxNat.none, sats.getD 0 MaxNat.none⟩
  | sub :: rest, count, sats =>
    let next := Id.run do
      let mut arr : Array MaxNat := Array.mkEmpty (sats.size + 1)
      arr := arr.push ((sats.getD 0 MaxNat.none).add sub.dsat)
      for j in [1:sats.size] do
        let a := (sats.getD j MaxNat.none).add sub.dsat
        let b := (sats.getD (j - 1) MaxNat.none).add sub.sat
        arr := arr.push (a.or b)
      arr := arr.push ((sats.getD (sats.size - 1) MaxNat.none).add sub.sat)
      return arr
    calcOpsThreshAux k rest (count + sub.count + 1) next

mutual
def calcOps : Node → OpsInfo
  | .mk frag k keys _ subs _ =>
    let subOps := calcOpsList subs
    let s0 := subOps.getD 0 ⟨0, MaxNat.none, MaxNat.none⟩
    let s1 := subOps.getD 1 ⟨0, MaxNat.none, MaxNat.none⟩
    let s2 := subOps.getD 2 ⟨0, MaxNat.none, MaxNat.none⟩
    match frag with
    | .just1 => ⟨0, MaxNat.some 0, MaxNat.none⟩
    | .just0 => ⟨0, MaxNat.none, MaxNat.some 0⟩
    | .pkK => ⟨0, MaxNat.some 0, MaxNat.some 0⟩
    | .pkH => ⟨3, MaxNat.some 0, MaxNat.some 0⟩
    | .older | .after => ⟨1, MaxNat.some 0, MaxNat.none⟩
    | .sha256 | .ripemd160 | .hash256 | .hash160 => ⟨4, MaxNat.some 0, MaxNat.none⟩
    | .andV => ⟨s0.count + s1.count, s0.sat.add s1.sat, MaxNat.none⟩
    | .andB => ⟨1 + s0.count + s1.count, s0.sat.add s1.sat, s0.dsat.add s1.dsat⟩
    | .orB => ⟨1 + s0.count + s1.count, (s0.sat.add s1.dsat).or (s1.sat.add s0.dsat), s0.dsat.add s1.dsat⟩
    | .orD => ⟨3 + s0.count + s1.count, s0.sat.or (s1.sat.add s0.dsat), s0.dsat.add s1.dsat⟩
    | .orC => ⟨2 + s0.count + s1.count, s0.sat.or (s1.sat.add s0.dsat), MaxNat.none⟩
    | .orI => ⟨3 + s0.count + s1.count, s0.sat.or s1.sat, s0.dsat.or s1.dsat⟩
    | .andOr => ⟨3 + s0.count + s1.count + s2.count, (s1.sat.add s0.sat).or (s0.dsat.add s2.sat), s0.dsat.add s2.dsat⟩
    | .multi => ⟨1, MaxNat.some keys.length, MaxNat.some keys.length⟩
    | .multiA => ⟨keys.length + 1, MaxNat.some 0, MaxNat.some 0⟩
    | .wrapS | .wrapC | .wrapN => ⟨1 + s0.count, s0.sat, s0.dsat⟩
    | .wrapA => ⟨2 + s0.count, s0.sat, s0.dsat⟩
    | .wrapD => ⟨3 + s0.count, s0.sat, MaxNat.some 0⟩
    | .wrapJ => ⟨4 + s0.count, s0.sat, MaxNat.some 0⟩
    | .wrapV =>
      let sub0typ := match subs with | s :: _ => nodeType s | [] => 0
      ⟨s0.count + (if has sub0typ tx then 1 else 0), s0.sat, MaxNat.none⟩
    | .thresh => calcOpsThreshAux k subOps 0 #[MaxNat.some 0]

def calcOpsList : List Node → List OpsInfo
  | [] => []
  | s :: ss => calcOps s :: calcOpsList ss
end

mutual
def calcStackSize : Node → StackSizeInfo
  | .mk frag k keys _ subs _ =>
    let subSS := calcStackSizeList subs
    let x := subSS.getD 0 ⟨SatInfo.none, SatInfo.none⟩
    let y := subSS.getD 1 ⟨SatInfo.none, SatInfo.none⟩
    let z := subSS.getD 2 ⟨SatInfo.none, SatInfo.none⟩
    match frag with
    | .just0 => ⟨SatInfo.none, SatInfo.push⟩
    | .just1 => ⟨SatInfo.push, SatInfo.none⟩
    | .older | .after => ⟨SatInfo.push.concat SatInfo.nop, SatInfo.none⟩
    | .pkK => ⟨SatInfo.push, SatInfo.push⟩
    | .pkH =>
      let p := ((SatInfo.opDup.concat SatInfo.hash).concat SatInfo.push).concat SatInfo.opEqualVerify
      ⟨p, p⟩
    | .sha256 | .ripemd160 | .hash256 | .hash160 =>
      let p := ((((SatInfo.opSize.concat SatInfo.push).concat SatInfo.opEqualVerify).concat SatInfo.hash).concat SatInfo.push).concat SatInfo.opEqual
      ⟨p, SatInfo.none⟩
    | .andOr =>
      let s := ((x.sat.concat SatInfo.opIf).concat y.sat).union ((x.dsat.concat SatInfo.opIf).concat z.sat)
      let d := (x.dsat.concat SatInfo.opIf).concat z.dsat
      ⟨s, d⟩
    | .andV => ⟨x.sat.concat y.sat, SatInfo.none⟩
    | .andB => ⟨(x.sat.concat y.sat).concat SatInfo.binOp, (x.dsat.concat y.dsat).concat SatInfo.binOp⟩
    | .orB =>
      let s := ((x.sat.concat y.dsat).union (x.dsat.concat y.sat)).concat SatInfo.binOp
      let d := (x.dsat.concat y.dsat).concat SatInfo.binOp
      ⟨s, d⟩
    | .orC => ⟨(x.sat.concat SatInfo.opIf).union ((x.dsat.concat SatInfo.opIf).concat y.sat), SatInfo.none⟩
    | .orD =>
      let s := ((x.sat.concat (SatInfo.opIfDup true)).concat SatInfo.opIf).union (((x.dsat.concat (SatInfo.opIfDup false)).concat SatInfo.opIf).concat y.sat)
      let d := ((x.dsat.concat (SatInfo.opIfDup false)).concat SatInfo.opIf).concat y.dsat
      ⟨s, d⟩
    | .orI => ⟨SatInfo.opIf.concat (x.sat.union y.sat), SatInfo.opIf.concat (x.dsat.union y.dsat)⟩
    | .multi =>
      let p := SatInfo.mk1 (Int.ofNat k.toNat) (Int.ofNat (k.toNat + keys.length + 2))
      ⟨p, p⟩
    | .multiA =>
      let p := SatInfo.mk1 (Int.ofNat keys.length - 1) (Int.ofNat keys.length)
      ⟨p, p⟩
    | .wrapA | .wrapN | .wrapS => x
    | .wrapC => ⟨x.sat.concat SatInfo.opCheckSig, x.dsat.concat SatInfo.opCheckSig⟩
    | .wrapD => ⟨(SatInfo.opDup.concat SatInfo.opIf).concat x.sat, SatInfo.opDup.concat SatInfo.opIf⟩
    | .wrapV => ⟨x.sat.concat SatInfo.opVerify, SatInfo.none⟩
    | .wrapJ =>
      let pfx := (SatInfo.opSize.concat SatInfo.op0NotEqual).concat SatInfo.opIf
      ⟨pfx.concat x.sat, pfx⟩
    | .thresh => Id.run do
      let mut sats : Array SatInfo := #[SatInfo.empty]
      let mut i : Nat := 0
      for sub in subSS do
        let add := if i > 0 then SatInfo.binOp else SatInfo.empty
        let mut next : Array SatInfo := Array.mkEmpty (sats.size + 1)
        next := next.push (((sats.getD 0 SatInfo.none).concat sub.dsat).concat add)
        for j in [1:sats.size] do
          let a := (sats.getD j SatInfo.none).concat sub.dsat
          let b := (sats.getD (j - 1) SatInfo.none).concat sub.sat
          next := next.push ((a.union b).concat add)
        next := next.push (((sats.getD (sats.size - 1) SatInfo.none).concat sub.sat).concat add)
        sats := next
        i := i + 1
      let tail := SatInfo.push.concat SatInfo.opEqual
      return ⟨(sats.getD k.toNat SatInfo.none).concat tail, (sats.getD 0 SatInfo.none).concat tail⟩

def calcStackSizeList : List Node → List StackSizeInfo
  | [] => []
  | s :: ss => calcStackSize s :: calcStackSizeList ss
end

mutual
def calcWitnessSize : Node → WitnessSizeInfo
  | .mk frag k keys _ subs ctx =>
    let sigSize : Nat := if isTapscript ctx then 66 else 73
    let pkSize : Nat := if isTapscript ctx then 33 else 34
    let subWS := calcWitnessSizeList subs
    let s0 := subWS.getD 0 ⟨MaxNat.none, MaxNat.none⟩
    let s1 := subWS.getD 1 ⟨MaxNat.none, MaxNat.none⟩
    let s2 := subWS.getD 2 ⟨MaxNat.none, MaxNat.none⟩
    match frag with
    | .just0 => ⟨MaxNat.none, MaxNat.some 0⟩
    | .just1 | .older | .after => ⟨MaxNat.some 0, MaxNat.none⟩
    | .pkK => ⟨MaxNat.some sigSize, MaxNat.some 1⟩
    | .pkH => ⟨MaxNat.some (sigSize + pkSize), MaxNat.some (1 + pkSize)⟩
    | .sha256 | .ripemd160 | .hash256 | .hash160 => ⟨MaxNat.some 33, MaxNat.none⟩
    | .andOr => ⟨(s0.sat.add s1.sat).or (s0.dsat.add s2.sat), s0.dsat.add s2.dsat⟩
    | .andV => ⟨s0.sat.add s1.sat, MaxNat.none⟩
    | .andB => ⟨s0.sat.add s1.sat, s0.dsat.add s1.dsat⟩
    | .orB => ⟨(s0.dsat.add s1.sat).or (s0.sat.add s1.dsat), s0.dsat.add s1.dsat⟩
    | .orC => ⟨s0.sat.or (s0.dsat.add s1.sat), MaxNat.none⟩
    | .orD => ⟨s0.sat.or (s0.dsat.add s1.sat), s0.dsat.add s1.dsat⟩
    | .orI =>
      ⟨(s0.sat.add (MaxNat.some 2)).or (s1.sat.add (MaxNat.some 1)),
       (s0.dsat.add (MaxNat.some 2)).or (s1.dsat.add (MaxNat.some 1))⟩
    | .multi => ⟨MaxNat.some (k.toNat * sigSize + 1), MaxNat.some (k.toNat + 1)⟩
    | .multiA => ⟨MaxNat.some (k.toNat * sigSize + keys.length - k.toNat), MaxNat.some keys.length⟩
    | .wrapA | .wrapN | .wrapS | .wrapC => s0
    | .wrapD => ⟨(MaxNat.some 2).add s0.sat, MaxNat.some 1⟩
    | .wrapV => ⟨s0.sat, MaxNat.none⟩
    | .wrapJ => ⟨s0.sat, MaxNat.some 1⟩
    | .thresh => Id.run do
      let mut sats : Array MaxNat := #[MaxNat.some 0]
      for sub in subWS do
        let mut next : Array MaxNat := Array.mkEmpty (sats.size + 1)
        next := next.push ((sats.getD 0 MaxNat.none).add sub.dsat)
        for j in [1:sats.size] do
          let a := (sats.getD j MaxNat.none).add sub.dsat
          let b := (sats.getD (j - 1) MaxNat.none).add sub.sat
          next := next.push (a.or b)
        next := next.push ((sats.getD (sats.size - 1) MaxNat.none).add sub.sat)
        sats := next
      return ⟨sats.getD k.toNat MaxNat.none, sats.getD 0 MaxNat.none⟩

def calcWitnessSizeList : List Node → List WitnessSizeInfo
  | [] => []
  | s :: ss => calcWitnessSize s :: calcWitnessSizeList ss
end

mutual
def collectKeys : Node → List UInt8
  | .mk _ _ keys _ subs _ => keys ++ collectKeysList subs

def collectKeysList : List Node → List UInt8
  | [] => []
  | s :: ss => collectKeys s ++ collectKeysList ss
end

def hasDupListAux (seen : Array Bool) : List UInt8 → Bool
  | [] => false
  | k :: ks =>
    if seen.getD k.toNat false then true
    else hasDupListAux (seen.set! k.toNat true) ks

def hasDupList (ks : List UInt8) : Bool :=
  hasDupListAux (Array.replicate 256 false) ks

def checkDuplicateKey (n : Node) : Bool :=
  !hasDupList (collectKeys n)

def getOps (n : Node) : Option Nat :=
  let o := calcOps n
  if !o.sat.valid then none else some (o.count + o.sat.val)

def checkOpsLimit (n : Node) : Bool :=
  if isTapscript n.ctx then true
  else match getOps n with
    | none => true
    | some v => v ≤ MAX_OPS_PER_SCRIPT

def isBKW (n : Node) : Bool :=
  (nodeType n &&& tBKW) != 0

def getStackSize (n : Node) : Option UInt32 :=
  let ss := calcStackSize n
  if !ss.sat.valid then none
  else some (UInt32.ofInt (ss.sat.netdiff + (if isBKW n then 1 else 0)))

def getExecStackSize (n : Node) : Option UInt32 :=
  let ss := calcStackSize n
  if !ss.sat.valid then none
  else some (UInt32.ofInt (ss.sat.exec + (if isBKW n then 1 else 0)))

def checkStackSize (n : Node) : Bool :=
  if isTapscript n.ctx then
    match getExecStackSize n with
    | none => true
    | some v => v.toNat ≤ MAX_STACK_SIZE
  else
    match getStackSize n with
    | none => true
    | some v => v.toNat ≤ MAX_STANDARD_P2WSH_STACK_ITEMS

def isValid (n : Node) : Bool :=
  nodeType n != 0 && scriptLen n ≤ maxScriptSize n.ctx

def isValidTopLevel (n : Node) : Bool :=
  isValid n && has (nodeType n) tB

def isNonMalleable (n : Node) : Bool :=
  has (nodeType n) tm

def needsSignature (n : Node) : Bool :=
  has (nodeType n) ts

def checkTimeLocksMix (n : Node) : Bool :=
  has (nodeType n) tk

def validSatisfactions (n : Node) : Bool :=
  isValid n && checkOpsLimit n && checkStackSize n

def isSaneSubexpression (n : Node) : Bool :=
  validSatisfactions n && isNonMalleable n && checkTimeLocksMix n && checkDuplicateKey n

def isSane (n : Node) : Bool :=
  isValidTopLevel n && isSaneSubexpression n && needsSignature n

mutual
def toScriptAux : Node → Bool → List UInt8
  | .mk frag k keys data subs ctx, verify =>
    match frag with
    | .pkK => pushData (toPKBytes ctx (keys.getD 0 0))
    | .pkH => [0x76, 0xa9] ++ pushData (toPKHBytes ctx (keys.getD 0 0)) ++ [0x88]
    | .older => pushInt (Int.ofNat k.toNat) ++ [0xb2]
    | .after => pushInt (Int.ofNat k.toNat) ++ [0xb1]
    | .sha256 => [0x82] ++ pushInt 32 ++ [0x88, 0xa8] ++ pushData data ++ [if verify then 0x88 else 0x87]
    | .ripemd160 => [0x82] ++ pushInt 32 ++ [0x88, 0xa6] ++ pushData data ++ [if verify then 0x88 else 0x87]
    | .hash256 => [0x82] ++ pushInt 32 ++ [0x88, 0xaa] ++ pushData data ++ [if verify then 0x88 else 0x87]
    | .hash160 => [0x82] ++ pushInt 32 ++ [0x88, 0xa9] ++ pushData data ++ [if verify then 0x88 else 0x87]
    | .wrapA =>
      match subs with
      | s0 :: _ => [0x6b] ++ toScriptAux s0 false ++ [0x6c]
      | [] => [0x6b, 0x6c]
    | .wrapS =>
      match subs with
      | s0 :: _ => [0x7c] ++ toScriptAux s0 verify
      | [] => [0x7c]
    | .wrapC =>
      (match subs with | s0 :: _ => toScriptAux s0 false | [] => []) ++ [if verify then 0xad else 0xac]
    | .wrapD =>
      match subs with
      | s0 :: _ => [0x76, 0x63] ++ toScriptAux s0 false ++ [0x68]
      | [] => [0x76, 0x63, 0x68]
    | .wrapV =>
      match subs with
      | s0 :: _ =>
        let sc := toScriptAux s0 true
        if has (nodeType s0) tx then sc ++ [0x69] else sc
      | [] => []
    | .wrapJ =>
      match subs with
      | s0 :: _ => [0x82, 0x92, 0x63] ++ toScriptAux s0 false ++ [0x68]
      | [] => [0x82, 0x92, 0x63, 0x68]
    | .wrapN =>
      (match subs with | s0 :: _ => toScriptAux s0 false | [] => []) ++ [0x92]
    | .just1 => [0x51]
    | .just0 => [0x00]
    | .andV =>
      match subs with
      | s0 :: s1 :: _ => toScriptAux s0 false ++ toScriptAux s1 verify
      | _ => []
    | .andB =>
      (match subs with | s0 :: s1 :: _ => toScriptAux s0 false ++ toScriptAux s1 false | _ => []) ++ [0x9a]
    | .orB =>
      (match subs with | s0 :: s1 :: _ => toScriptAux s0 false ++ toScriptAux s1 false | _ => []) ++ [0x9b]
    | .orD =>
      match subs with
      | s0 :: s1 :: _ => toScriptAux s0 false ++ [0x73, 0x64] ++ toScriptAux s1 false ++ [0x68]
      | _ => [0x73, 0x64, 0x68]
    | .orC =>
      match subs with
      | s0 :: s1 :: _ => toScriptAux s0 false ++ [0x64] ++ toScriptAux s1 false ++ [0x68]
      | _ => [0x64, 0x68]
    | .orI =>
      match subs with
      | s0 :: s1 :: _ => [0x63] ++ toScriptAux s0 false ++ [0x67] ++ toScriptAux s1 false ++ [0x68]
      | _ => [0x63, 0x67, 0x68]
    | .andOr =>
      match subs with
      | s0 :: s1 :: s2 :: _ =>
        toScriptAux s0 false ++ [0x64] ++ toScriptAux s2 false ++ [0x67] ++ toScriptAux s1 false ++ [0x68]
      | _ => [0x64, 0x67, 0x68]
    | .multi =>
      let ks := keys.flatMap (fun key => pushData (toPKBytes ctx key))
      pushInt (Int.ofNat k.toNat) ++ ks ++ pushInt (Int.ofNat keys.length) ++ [if verify then 0xaf else 0xae]
    | .multiA =>
      match keys with
      | [] => []
      | k0 :: rest =>
        let head := pushData (toPKBytes ctx k0) ++ [0xac]
        let tail := rest.flatMap (fun key => pushData (toPKBytes ctx key) ++ [0xba])
        head ++ tail ++ pushInt (Int.ofNat k.toNat) ++ [if verify then 0x9d else 0x9c]
    | .thresh =>
      match subs with
      | [] => []
      | s0 :: rest =>
        let head := toScriptAux s0 false
        let tail := toScriptThreshTail rest
        head ++ tail ++ pushInt (Int.ofNat k.toNat) ++ [if verify then 0x88 else 0x87]

def toScriptThreshTail : List Node → List UInt8
  | [] => []
  | s :: rest => toScriptAux s false ++ [0x93] ++ toScriptThreshTail rest
end

def toScript (n : Node) : List UInt8 :=
  toScriptAux n false

inductive ParseCtx where
  | wrappedExpr
  | expr
  | swap
  | alt
  | check
  | dupIf
  | verify
  | nonZero
  | zeroNotEqual
  | wrapU
  | wrapT
  | andN
  | andV
  | andB
  | andOr
  | orB
  | orC
  | orD
  | orI
  | thresh
  | comma
  | closeBracket
  deriving Repr, DecidableEq, Inhabited

def startsWith (arr : Array Char) (pos : Nat) (lit : String) : Bool := Id.run do
  let cs := lit.toList
  if pos + cs.length > arr.size then return false
  let mut i := 0
  for c in cs do
    if arr.getD (pos + i) '\x00' != c then return false
    i := i + 1
  return true

def parseInt64 (arr : Array Char) (lo hi : Nat) : Option Int := Id.run do
  if lo ≥ hi then return none
  let mut idx := lo
  let mut neg := false
  if arr.getD idx '\x00' == '-' then
    neg := true
    idx := idx + 1
    if idx ≥ hi then return none
  let mut acc : Nat := 0
  let limit : Nat := if neg then 9223372036854775808 else 9223372036854775807
  while idx < hi do
    let c := arr.getD idx '\x00'
    if c < '0' || c > '9' then return none
    let d := c.toNat - '0'.toNat
    if acc > (limit - d) / 10 then return none
    acc := acc * 10 + d
    idx := idx + 1
  if neg then return some (-(Int.ofNat acc))
  else return some (Int.ofNat acc)

def hexDigit (c : Char) : Option Nat :=
  if c ≥ '0' && c ≤ '9' then some (c.toNat - '0'.toNat)
  else if c ≥ 'a' && c ≤ 'f' then some (10 + c.toNat - 'a'.toNat)
  else if c ≥ 'A' && c ≤ 'F' then some (10 + c.toNat - 'A'.toNat)
  else none

def parseHexSpan (arr : Array Char) (lo hi expectedBytes : Nat) : Option (List UInt8) := Id.run do
  if hi < lo then return none
  let len := hi - lo
  if len != expectedBytes * 2 then return none
  let mut out : Array UInt8 := Array.mkEmpty expectedBytes
  for i in [0:expectedBytes] do
    let h1 := hexDigit (arr.getD (lo + 2 * i) '\x00')
    let h2 := hexDigit (arr.getD (lo + 2 * i + 1) '\x00')
    match h1, h2 with
    | some a, some b => out := out.push (UInt8.ofNat (a * 16 + b))
    | _, _ => return none
  return some out.toList

def parseKeySpan (arr : Array Char) (lo hi : Nat) : Option UInt8 := Id.run do
  if hi ≤ lo + 1 then return none
  if arr.getD lo '\x00' != 'k' then return none
  let numLen := hi - (lo + 1)
  if numLen > 1 && arr.getD (lo + 1) '\x00' == '0' then return none
  let mut acc : Nat := 0
  for i in [lo + 1 : hi] do
    let c := arr.getD i '\x00'
    if c < '0' || c > '9' then return none
    acc := acc * 10 + (c.toNat - '0'.toNat)
    if acc > 255 then return none
  return some (UInt8.ofNat acc)

def scanExprEnd (arr : Array Char) (pos : Nat) : Nat := Id.run do
  let mut level : Nat := 0
  let mut i := pos
  while i < arr.size do
    let c := arr.getD i '\x00'
    if c == '(' || c == '{' then
      level := level + 1
    else if level > 0 && (c == ')' || c == '}') then
      level := level - 1
    else if level == 0 && (c == ')' || c == '}' || c == ',') then
      break
    i := i + 1
  return i

def matchFunc (arr : Array Char) (lo hi : Nat) (fname : String) : Option (Nat × Nat) :=
  let flen := fname.length
  if hi - lo ≥ flen + 2 && startsWith arr lo fname &&
     arr.getD (lo + flen) '\x00' == '(' && arr.getD (hi - 1) '\x00' == ')' then
    some (lo + flen + 1, hi - 1)
  else
    none

def findNextChar (arr : Array Char) (pos : Nat) (m : Char) : Option Nat := Id.run do
  let mut i := pos
  while i < arr.size do
    let c := arr.getD i '\x00'
    if c == m then return some (i - pos)
    if c == ')' then break
    i := i + 1
  return none

def parseMiniscript (s : String) (ctx : MsContext) : Option Node := Id.run do
  let arr := s.toList.toArray
  let mut pos : Nat := 0
  let mut scriptSize : Nat := 1
  let maxSize := maxScriptSize ctx
  let mut toParse : Array (ParseCtx × Nat × Nat) := #[(.wrappedExpr, 0, 0)]
  let mut constructed : Array Node := #[]
  while !toParse.isEmpty do
    if scriptSize > maxSize then return none
    let (cur, n, k) := toParse.back!
    toParse := toParse.pop
    match cur with
    | .wrappedExpr =>
      let mut colonIdx : Option Nat := none
      let mut i : Nat := 1
      while pos + i < arr.size do
        let c := arr.getD (pos + i) '\x00'
        if c == ':' then
          colonIdx := some i
          break
        if c < 'a' || c > 'z' then break
        i := i + 1
      match colonIdx with
      | some ci =>
        let mut lastWasV := false
        for j in [0:ci] do
          if scriptSize > maxSize then return none
          let c := arr.getD (pos + j) '\x00'
          if c == 'a' then
            scriptSize := scriptSize + 2
            toParse := toParse.push (.alt, 0, 0)
          else if c == 's' then
            scriptSize := scriptSize + 1
            toParse := toParse.push (.swap, 0, 0)
          else if c == 'c' then
            scriptSize := scriptSize + 1
            toParse := toParse.push (.check, 0, 0)
          else if c == 'd' then
            scriptSize := scriptSize + 3
            toParse := toParse.push (.dupIf, 0, 0)
          else if c == 'j' then
            scriptSize := scriptSize + 4
            toParse := toParse.push (.nonZero, 0, 0)
          else if c == 'n' then
            scriptSize := scriptSize + 1
            toParse := toParse.push (.zeroNotEqual, 0, 0)
          else if c == 'v' then
            if lastWasV then return none
            toParse := toParse.push (.verify, 0, 0)
          else if c == 'u' then
            scriptSize := scriptSize + 4
            toParse := toParse.push (.wrapU, 0, 0)
          else if c == 't' then
            scriptSize := scriptSize + 1
            toParse := toParse.push (.wrapT, 0, 0)
          else if c == 'l' then
            scriptSize := scriptSize + 4
            constructed := constructed.push (.mk .just0 0 [] [] [] ctx)
            toParse := toParse.push (.orI, 0, 0)
          else
            return none
          lastWasV := (c == 'v')
        toParse := toParse.push (.expr, 0, 0)
        pos := pos + ci + 1
      | none =>
        toParse := toParse.push (.expr, 0, 0)
    | .expr =>
      if startsWith arr pos "0" then
        pos := pos + 1
        constructed := constructed.push (.mk .just0 0 [] [] [] ctx)
      else if startsWith arr pos "1" then
        pos := pos + 1
        constructed := constructed.push (.mk .just1 0 [] [] [] ctx)
      else if startsWith arr pos "pk(" then
        let eEnd := scanExprEnd arr pos
        match matchFunc arr pos eEnd "pk" with
        | none => return none
        | some (a, b) =>
          match parseKeySpan arr a b with
          | none => return none
          | some key =>
            pos := eEnd
            constructed := constructed.push (.mk .wrapC 0 [] [] [.mk .pkK 0 [key] [] [] ctx] ctx)
            scriptSize := scriptSize + (if isTapscript ctx then 33 else 34)
      else if startsWith arr pos "pkh(" then
        let eEnd := scanExprEnd arr pos
        match matchFunc arr pos eEnd "pkh" with
        | none => return none
        | some (a, b) =>
          match parseKeySpan arr a b with
          | none => return none
          | some key =>
            pos := eEnd
            constructed := constructed.push (.mk .wrapC 0 [] [] [.mk .pkH 0 [key] [] [] ctx] ctx)
            scriptSize := scriptSize + 24
      else if startsWith arr pos "pk_k(" then
        let eEnd := scanExprEnd arr pos
        match matchFunc arr pos eEnd "pk_k" with
        | none => return none
        | some (a, b) =>
          match parseKeySpan arr a b with
          | none => return none
          | some key =>
            pos := eEnd
            constructed := constructed.push (.mk .pkK 0 [key] [] [] ctx)
            scriptSize := scriptSize + (if isTapscript ctx then 32 else 33)
      else if startsWith arr pos "pk_h(" then
        let eEnd := scanExprEnd arr pos
        match matchFunc arr pos eEnd "pk_h" with
        | none => return none
        | some (a, b) =>
          match parseKeySpan arr a b with
          | none => return none
          | some key =>
            pos := eEnd
            constructed := constructed.push (.mk .pkH 0 [key] [] [] ctx)
            scriptSize := scriptSize + 23
      else if startsWith arr pos "sha256(" then
        let eEnd := scanExprEnd arr pos
        match matchFunc arr pos eEnd "sha256" with
        | none => return none
        | some (a, b) =>
          match parseHexSpan arr a b 32 with
          | none => return none
          | some h =>
            pos := eEnd
            constructed := constructed.push (.mk .sha256 0 [] h [] ctx)
            scriptSize := scriptSize + 38
      else if startsWith arr pos "ripemd160(" then
        let eEnd := scanExprEnd arr pos
        match matchFunc arr pos eEnd "ripemd160" with
        | none => return none
        | some (a, b) =>
          match parseHexSpan arr a b 20 with
          | none => return none
          | some h =>
            pos := eEnd
            constructed := constructed.push (.mk .ripemd160 0 [] h [] ctx)
            scriptSize := scriptSize + 26
      else if startsWith arr pos "hash256(" then
        let eEnd := scanExprEnd arr pos
        match matchFunc arr pos eEnd "hash256" with
        | none => return none
        | some (a, b) =>
          match parseHexSpan arr a b 32 with
          | none => return none
          | some h =>
            pos := eEnd
            constructed := constructed.push (.mk .hash256 0 [] h [] ctx)
            scriptSize := scriptSize + 38
      else if startsWith arr pos "hash160(" then
        let eEnd := scanExprEnd arr pos
        match matchFunc arr pos eEnd "hash160" with
        | none => return none
        | some (a, b) =>
          match parseHexSpan arr a b 20 with
          | none => return none
          | some h =>
            pos := eEnd
            constructed := constructed.push (.mk .hash160 0 [] h [] ctx)
            scriptSize := scriptSize + 26
      else if startsWith arr pos "after(" then
        let eEnd := scanExprEnd arr pos
        match matchFunc arr pos eEnd "after" with
        | none => return none
        | some (a, b) =>
          match parseInt64 arr a b with
          | none => return none
          | some num =>
            if num < 1 || num ≥ 0x80000000 then return none
            pos := eEnd
            let nu := num.toNat
            constructed := constructed.push (.mk .after (UInt32.ofNat nu) [] [] [] ctx)
            scriptSize := scriptSize + 1 +
              (if nu > 16 then 1 else 0) + (if nu > 0x7f then 1 else 0) +
              (if nu > 0x7fff then 1 else 0) + (if nu > 0x7fffff then 1 else 0)
      else if startsWith arr pos "older(" then
        let eEnd := scanExprEnd arr pos
        match matchFunc arr pos eEnd "older" with
        | none => return none
        | some (a, b) =>
          match parseInt64 arr a b with
          | none => return none
          | some num =>
            if num < 1 || num ≥ 0x80000000 then return none
            pos := eEnd
            let nu := num.toNat
            constructed := constructed.push (.mk .older (UInt32.ofNat nu) [] [] [] ctx)
            scriptSize := scriptSize + 1 +
              (if nu > 16 then 1 else 0) + (if nu > 0x7f then 1 else 0) +
              (if nu > 0x7fff then 1 else 0) + (if nu > 0x7fffff then 1 else 0)
      else if startsWith arr pos "multi(" || startsWith arr pos "multi_a(" then
        let isMultiA := startsWith arr pos "multi_a("
        pos := pos + (if isMultiA then 8 else 6)
        let reqCtx := if isMultiA then MsContext.tapscript else MsContext.p2wsh
        if ctx != reqCtx then return none
        let maxKeys := if isMultiA then MAX_PUBKEYS_PER_MULTI_A else MAX_PUBKEYS_PER_MULTISIG
        match findNextChar arr pos ',' with
        | none => return none
        | some nc =>
          if nc < 1 then return none
          match parseInt64 arr pos (pos + nc) with
          | none => return none
          | some kv =>
            pos := pos + nc + 1
            let mut keys : Array UInt8 := #[]
            let mut hasMore := true
            while hasMore do
              let commaOpt := findNextChar arr pos ','
              let keyLenOpt := match commaOpt with
                | some c => some c
                | none => findNextChar arr pos ')'
              match keyLenOpt with
              | none => return none
              | some kl =>
                if kl < 1 then return none
                match parseKeySpan arr pos (pos + kl) with
                | none => return none
                | some key =>
                  keys := keys.push key
                  pos := pos + kl + 1
                  hasMore := commaOpt.isSome
            if keys.size < 1 || keys.size > maxKeys then return none
            if kv < 1 || kv > Int.ofNat keys.size then return none
            let ku := kv.toNat
            if isMultiA then
              scriptSize := scriptSize + 34 * keys.size + pushIntLen ku
              constructed := constructed.push (.mk .multiA (UInt32.ofNat ku) keys.toList [] [] ctx)
            else
              scriptSize := scriptSize + 2 + (if keys.size > 16 then 1 else 0) + (if ku > 16 then 1 else 0) + 34 * keys.size
              constructed := constructed.push (.mk .multi (UInt32.ofNat ku) keys.toList [] [] ctx)
      else if startsWith arr pos "thresh(" then
        pos := pos + 7
        match findNextChar arr pos ',' with
        | none => return none
        | some nc =>
          if nc < 1 then return none
          match parseInt64 arr pos (pos + nc) with
          | none => return none
          | some kv =>
            if kv < 1 then return none
            let ku := kv.toNat
            pos := pos + nc + 1
            toParse := toParse.push (.thresh, 1, ku)
            toParse := toParse.push (.wrappedExpr, 0, 0)
            scriptSize := scriptSize + 2 +
              (if ku > 16 then 1 else 0) + (if ku > 0x7f then 1 else 0) +
              (if ku > 0x7fff then 1 else 0) + (if ku > 0x7fffff then 1 else 0)
      else if startsWith arr pos "andor(" then
        pos := pos + 6
        toParse := toParse.push (.andOr, 0, 0)
        toParse := toParse.push (.closeBracket, 0, 0)
        toParse := toParse.push (.wrappedExpr, 0, 0)
        toParse := toParse.push (.comma, 0, 0)
        toParse := toParse.push (.wrappedExpr, 0, 0)
        toParse := toParse.push (.comma, 0, 0)
        toParse := toParse.push (.wrappedExpr, 0, 0)
        scriptSize := scriptSize + 5
      else
        let binOp : Option (ParseCtx × Nat × Nat) :=
          if startsWith arr pos "and_n(" then some (.andN, 6, 5)
          else if startsWith arr pos "and_b(" then some (.andB, 6, 2)
          else if startsWith arr pos "and_v(" then some (.andV, 6, 1)
          else if startsWith arr pos "or_b(" then some (.orB, 5, 2)
          else if startsWith arr pos "or_c(" then some (.orC, 5, 3)
          else if startsWith arr pos "or_d(" then some (.orD, 5, 4)
          else if startsWith arr pos "or_i(" then some (.orI, 5, 4)
          else none
        match binOp with
        | none => return none
        | some (pctx, litLen, addSz) =>
          pos := pos + litLen
          toParse := toParse.push (pctx, 0, 0)
          scriptSize := scriptSize + addSz
          toParse := toParse.push (.closeBracket, 0, 0)
          toParse := toParse.push (.wrappedExpr, 0, 0)
          toParse := toParse.push (.comma, 0, 0)
          toParse := toParse.push (.wrappedExpr, 0, 0)
    | .alt =>
      let c := constructed.back!
      constructed := constructed.pop.push (.mk .wrapA 0 [] [] [c] ctx)
    | .swap =>
      let c := constructed.back!
      constructed := constructed.pop.push (.mk .wrapS 0 [] [] [c] ctx)
    | .check =>
      let c := constructed.back!
      constructed := constructed.pop.push (.mk .wrapC 0 [] [] [c] ctx)
    | .dupIf =>
      let c := constructed.back!
      constructed := constructed.pop.push (.mk .wrapD 0 [] [] [c] ctx)
    | .nonZero =>
      let c := constructed.back!
      constructed := constructed.pop.push (.mk .wrapJ 0 [] [] [c] ctx)
    | .zeroNotEqual =>
      let c := constructed.back!
      constructed := constructed.pop.push (.mk .wrapN 0 [] [] [c] ctx)
    | .verify =>
      let c := constructed.back!
      if has (nodeType c) tx then scriptSize := scriptSize + 1
      constructed := constructed.pop.push (.mk .wrapV 0 [] [] [c] ctx)
    | .wrapU =>
      let c := constructed.back!
      constructed := constructed.pop.push (.mk .orI 0 [] [] [c, .mk .just0 0 [] [] [] ctx] ctx)
    | .wrapT =>
      let c := constructed.back!
      constructed := constructed.pop.push (.mk .andV 0 [] [] [c, .mk .just1 0 [] [] [] ctx] ctx)
    | .andN =>
      let mid := constructed.back!
      constructed := constructed.pop
      let left := constructed.back!
      constructed := constructed.pop.push (.mk .andOr 0 [] [] [left, mid, .mk .just0 0 [] [] [] ctx] ctx)
    | .andV =>
      let right := constructed.back!
      constructed := constructed.pop
      let left := constructed.back!
      constructed := constructed.pop.push (.mk .andV 0 [] [] [left, right] ctx)
    | .andB =>
      let right := constructed.back!
      constructed := constructed.pop
      let left := constructed.back!
      constructed := constructed.pop.push (.mk .andB 0 [] [] [left, right] ctx)
    | .orB =>
      let right := constructed.back!
      constructed := constructed.pop
      let left := constructed.back!
      constructed := constructed.pop.push (.mk .orB 0 [] [] [left, right] ctx)
    | .orC =>
      let right := constructed.back!
      constructed := constructed.pop
      let left := constructed.back!
      constructed := constructed.pop.push (.mk .orC 0 [] [] [left, right] ctx)
    | .orD =>
      let right := constructed.back!
      constructed := constructed.pop
      let left := constructed.back!
      constructed := constructed.pop.push (.mk .orD 0 [] [] [left, right] ctx)
    | .orI =>
      let right := constructed.back!
      constructed := constructed.pop
      let left := constructed.back!
      constructed := constructed.pop.push (.mk .orI 0 [] [] [left, right] ctx)
    | .andOr =>
      let right := constructed.back!
      constructed := constructed.pop
      let mid := constructed.back!
      constructed := constructed.pop
      let left := constructed.back!
      constructed := constructed.pop.push (.mk .andOr 0 [] [] [left, mid, right] ctx)
    | .thresh =>
      if pos ≥ arr.size then return none
      let ch := arr.getD pos '\x00'
      if ch == ',' then
        pos := pos + 1
        toParse := toParse.push (.thresh, n + 1, k)
        toParse := toParse.push (.wrappedExpr, 0, 0)
        scriptSize := scriptSize + 2
      else if ch == ')' then
        if k > n then return none
        pos := pos + 1
        let mut subs : List Node := []
        for _ in [0:n] do
          subs := constructed.back! :: subs
          constructed := constructed.pop
        constructed := constructed.push (.mk .thresh (UInt32.ofNat k) [] [] subs ctx)
      else
        return none
    | .comma =>
      if pos ≥ arr.size || arr.getD pos '\x00' != ',' then return none
      pos := pos + 1
    | .closeBracket =>
      if pos ≥ arr.size || arr.getD pos '\x00' != ')' then return none
      pos := pos + 1
  if constructed.size != 1 then return none
  if pos < arr.size then return none
  return some constructed[0]!

theorem satInfo_union_comm (a b : SatInfo) : SatInfo.union a b = SatInfo.union b a := by
  cases a with
  | mk va na ea =>
    cases b with
    | mk vb nb eb =>
      unfold SatInfo.union
      cases va <;> cases vb <;> simp [Int.max_comm]

theorem satInfo_union_none_left (a : SatInfo) (ha : a.valid = true) : SatInfo.union SatInfo.none a = a := by
  cases a with
  | mk va na ea =>
    dsimp only at ha
    subst ha
    unfold SatInfo.union SatInfo.none
    rfl

theorem satInfo_union_none_right (a : SatInfo) (ha : a.valid = true) : SatInfo.union a SatInfo.none = a := by
  rw [satInfo_union_comm]
  exact satInfo_union_none_left a ha

theorem satInfo_concat_none_left (a : SatInfo) : SatInfo.concat SatInfo.none a = SatInfo.none := by
  unfold SatInfo.concat SatInfo.none
  rfl

theorem satInfo_concat_none_right (a : SatInfo) : SatInfo.concat a SatInfo.none = SatInfo.none := by
  cases a with
  | mk va na ea =>
    unfold SatInfo.concat SatInfo.none
    cases va <;> rfl

def WellFormedNodeHead (frag : Fragment) (k : UInt32) (keys : List UInt8)
    (data : List UInt8) (subs : List Node) (ctx : MsContext) : Prop :=
  match frag with
  | .just0 | .just1 | .pkK | .pkH | .older | .after => subs = []
  | .sha256 | .hash256 => subs = [] ∧ data.length = 32
  | .ripemd160 | .hash160 => subs = [] ∧ data.length = 20
  | .multi => subs = [] ∧ ctx = .p2wsh ∧ k.toNat ≥ 1
  | .multiA => subs = [] ∧ ctx = .tapscript ∧ keys ≠ [] ∧ k.toNat ≥ 1
  | .wrapA | .wrapS | .wrapC | .wrapD | .wrapV | .wrapJ | .wrapN => subs.length = 1
  | .andV | .andB | .orB | .orD | .orC | .orI => subs.length = 2
  | .andOr => subs.length = 3
  | .thresh => subs ≠ []

mutual
def WellFormedNode : Node → Prop
  | .mk frag k keys data subs ctx =>
    WellFormedNodeHead frag k keys data subs ctx ∧ WellFormedNodes subs

def WellFormedNodes : List Node → Prop
  | [] => True
  | s :: ss => WellFormedNode s ∧ WellFormedNodes ss
end

theorem WellFormedNodes_mem : ∀ {l : List Node}, WellFormedNodes l → ∀ {s : Node}, s ∈ l → WellFormedNode s
  | [], _, _, h => nomatch h
  | _ :: ss, ⟨h1, h2⟩, _, h => by
    cases h with
    | head => exact h1
    | tail _ hmem => exact WellFormedNodes_mem h2 hmem

theorem nodeType_sanitized (n : Node) : sanitizeType (nodeType n) = nodeType n := by
  cases n with
  | mk frag k keys data subs ctx =>
    unfold nodeType calcType
    exact sanitizeType_idempotent _

theorem getD_nodeTypeList_imp (subs : List Node)
    (hsub : ∀ s ∈ subs, has (nodeType s) tK = true → has (nodeType s) ts = true) (i : Nat) :
    has ((nodeTypeList subs).getD i 0) tK = true →
      has ((nodeTypeList subs).getD i 0) ts = true := by
  induction subs generalizing i with
  | nil =>
    intro h0
    simp [nodeTypeList] at h0
    exact absurd h0 (by decide)
  | cons s ss ih =>
    cases i with
    | zero =>
      simp only [nodeTypeList, List.getD_cons_zero]
      exact hsub s (List.Mem.head ss)
    | succ j =>
      simp only [nodeTypeList, List.getD_cons_succ]
      exact ih (fun x hx => hsub x (List.Mem.tail s hx)) j

theorem nodeType_tK_implies_ts : ∀ (n : Node), has (nodeType n) tK = true → has (nodeType n) ts = true
  | .mk frag k keys data subs ctx => by
    intro hk
    have hsub : ∀ s ∈ subs, has (nodeType s) tK = true → has (nodeType s) ts = true := by
      intro s hs
      have : sizeOf s < sizeOf (Node.mk frag k keys data subs ctx) := by
        have h1 := List.sizeOf_lt_of_mem hs
        simp [Node.mk.sizeOf_spec]
        omega
      exact nodeType_tK_implies_ts s
    have hgetD := getD_nodeTypeList_imp subs hsub
    unfold nodeType at hk ⊢
    exact calcType_tK_implies_ts_step frag _ _ _ _ k subs.length ctx
      (hgetD 0) (hgetD 1) (hgetD 2) hk
termination_by n => sizeOf n

theorem toPKBytes_length (ctx : MsContext) (id : UInt8) :
    (toPKBytes ctx id).length = if isTapscript ctx then 32 else 33 := by
  cases ctx <;> simp [toPKBytes, isTapscript]

theorem toPKHBytes_length (ctx : MsContext) (id : UInt8) :
    (toPKHBytes ctx id).length = 20 := by
  cases ctx <;> simp [toPKHBytes]

theorem pushData_length_small (bs : List UInt8) (h : bs.length < 0x4c) :
    (pushData bs).length = bs.length + 1 := by
  unfold pushData
  simp [h]

theorem scriptNumBytes_32 : scriptNumBytes 32 = [32] := by
  unfold scriptNumBytes
  have h32 : (32 : Nat) ≠ 0 := by decide
  have hgo : scriptNumBytes.go 32 [] = [32] := by
    rw [scriptNumBytes.go]
    simp only [h32, ↓reduceDIte]
    rw [scriptNumBytes.go]
    simp
  simp [hgo]

theorem pushInt_32_length : (pushInt 32).length = 2 := by
  unfold pushInt
  simp [scriptNumBytes_32, pushData]

theorem flatMap_pk_p2wsh_length (keys : List UInt8) :
    (keys.flatMap (fun key => pushData (toPKBytes .p2wsh key))).length = 34 * keys.length := by
  induction keys with
  | nil => rfl
  | cons k rest ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, ih]
    have hlen : (pushData (toPKBytes .p2wsh k)).length = 34 := by
      rw [pushData_length_small _ (by rw [toPKBytes_length]; decide)]
      rw [toPKBytes_length]; rfl
    rw [hlen]
    omega

theorem flatMap_pk_tapscript_op_length (keys : List UInt8) :
    (keys.flatMap (fun key => pushData (toPKBytes .tapscript key) ++ [0xba])).length = 34 * keys.length := by
  induction keys with
  | nil => rfl
  | cons k rest ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, ih]
    have hlen : (pushData (toPKBytes .tapscript k)).length = 33 := by
      rw [pushData_length_small _ (by rw [toPKBytes_length]; decide)]
      rw [toPKBytes_length]; rfl
    rw [hlen]
    simp only [List.length_nil]
    omega

theorem toScriptAux_length_verify_indep :
    ∀ (n : Node) (v1 v2 : Bool), (toScriptAux n v1).length = (toScriptAux n v2).length
  | .mk frag k keys data subs ctx, v1, v2 => by
    cases frag with
    | pkK | pkH | older | after | just1 | just0
    | wrapA | wrapD | wrapV | wrapJ | wrapN | andB | orB | orD | orC | orI | andOr =>
      unfold toScriptAux; rfl
    | sha256 | ripemd160 | hash256 | hash160 | wrapC | multi =>
      unfold toScriptAux
      cases v1 <;> cases v2 <;> simp
    | wrapS =>
      cases subs with
      | nil => unfold toScriptAux; rfl
      | cons s0 rest =>
        have : sizeOf s0 < sizeOf (Node.mk .wrapS k keys data (s0 :: rest) ctx) := by
          simp [Node.mk.sizeOf_spec]; omega
        simp only [toScriptAux, List.length_append, List.length_cons, List.length_nil]
        rw [toScriptAux_length_verify_indep s0 v1 v2]
    | andV =>
      cases subs with
      | nil => unfold toScriptAux; rfl
      | cons s0 rest =>
        cases rest with
        | nil => unfold toScriptAux; rfl
        | cons s1 rest2 =>
          have : sizeOf s1 < sizeOf (Node.mk .andV k keys data (s0 :: s1 :: rest2) ctx) := by
            simp [Node.mk.sizeOf_spec]; omega
          simp only [toScriptAux, List.length_append]
          rw [toScriptAux_length_verify_indep s1 v1 v2]
    | multiA =>
      cases keys <;> cases v1 <;> cases v2 <;> simp [toScriptAux]
    | thresh =>
      cases subs <;> cases v1 <;> cases v2 <;> simp [toScriptAux]
termination_by n => sizeOf n

theorem toScriptAux_length_eq_scriptLen_aux (n : Node) (verify : Bool) (hwf : WellFormedNode n) :
    (toScriptAux n verify).length = scriptLen n := by
  cases n with
  | mk frag k keys data subs ctx =>
    have hrec : ∀ s ∈ subs, ∀ v, WellFormedNode s → (toScriptAux s v).length = scriptLen s := by
      intro s hs v hws
      have : sizeOf s < sizeOf (Node.mk frag k keys data subs ctx) := by
        have h1 := List.sizeOf_lt_of_mem hs
        simp [Node.mk.sizeOf_spec]
        omega
      exact toScriptAux_length_eq_scriptLen_aux s v hws
    have hhead := hwf.1
    have hsubs := hwf.2
    cases frag with
    | just1 | just0 =>
      simp [toScriptAux, scriptLen, computeScriptLen]
    | pkK =>
      simp only [toScriptAux, scriptLen, computeScriptLen]
      rw [pushData_length_small _ (by rw [toPKBytes_length]; cases ctx <;> decide)]
      rw [toPKBytes_length]
      cases ctx <;> rfl
    | pkH =>
      simp only [toScriptAux, scriptLen, computeScriptLen, List.length_append, List.length_cons, List.length_nil]
      rw [pushData_length_small _ (by rw [toPKHBytes_length]; decide)]
      rw [toPKHBytes_length]
    | older | after =>
      simp only [toScriptAux, scriptLen, computeScriptLen, pushIntLen, List.length_append, List.length_cons, List.length_nil]
      omega
    | sha256 | hash256 =>
      dsimp only [WellFormedNodeHead] at hhead
      simp only [toScriptAux, scriptLen, computeScriptLen, List.length_append, List.length_cons, List.length_nil]
      rw [pushInt_32_length, pushData_length_small _ (by omega), hhead.2]
    | ripemd160 | hash160 =>
      dsimp only [WellFormedNodeHead] at hhead
      simp only [toScriptAux, scriptLen, computeScriptLen, List.length_append, List.length_cons, List.length_nil]
      rw [pushInt_32_length, pushData_length_small _ (by omega), hhead.2]
    | multi =>
      dsimp only [WellFormedNodeHead] at hhead
      obtain ⟨_, rfl, _⟩ := hhead
      simp only [toScriptAux, scriptLen, computeScriptLen, pushIntLen, List.length_append, List.length_cons, List.length_nil]
      rw [flatMap_pk_p2wsh_length]
      omega
    | multiA =>
      dsimp only [WellFormedNodeHead] at hhead
      obtain ⟨_, rfl, hne, _⟩ := hhead
      cases keys with
      | nil => exact absurd rfl hne
      | cons k0 rest =>
        simp only [toScriptAux, scriptLen, computeScriptLen, pushIntLen, List.length_append, List.length_cons, List.length_nil]
        have hk0 : (pushData (toPKBytes .tapscript k0)).length = 33 := by
          rw [pushData_length_small _ (by rw [toPKBytes_length]; decide)]
          rw [toPKBytes_length]; rfl
        rw [hk0, flatMap_pk_tapscript_op_length]
        omega
    | wrapA | wrapS | wrapC | wrapD | wrapJ | wrapN =>
      dsimp only [WellFormedNodeHead] at hhead
      match subs, hhead, hsubs, hrec with
      | [s0], _, ⟨hws0, _⟩, hrec =>
        have h1 := hrec s0 (List.Mem.head []) false hws0
        have h2 := hrec s0 (List.Mem.head []) verify hws0
        simp only [toScriptAux, scriptLen, scriptLenSum, computeScriptLen,
          List.length_append, List.length_cons, List.length_nil]
        omega
    | wrapV =>
      dsimp only [WellFormedNodeHead] at hhead
      match subs, hhead, hsubs, hrec with
      | [s0], _, ⟨hws0, _⟩, hrec =>
        have hs0 := hrec s0 (List.Mem.head []) true hws0
        simp only [toScriptAux, scriptLen, scriptLenSum, computeScriptLen]
        split
        · simp only [List.length_append, List.length_cons, List.length_nil]; omega
        · omega
    | andV | andB | orB | orD | orC | orI =>
      dsimp only [WellFormedNodeHead] at hhead
      match subs, hhead, hsubs, hrec with
      | [s0, s1], _, ⟨hws0, hws1, _⟩, hrec =>
        have hs0 := hrec s0 (List.Mem.head _)
        have hs1 := hrec s1 (List.Mem.tail _ (List.Mem.head _))
        simp only [toScriptAux, scriptLen, scriptLenSum, computeScriptLen,
          List.length_append, List.length_cons, List.length_nil]
        first
        | (rw [hs0 false hws0, hs1 verify hws1]; omega)
        | (rw [hs0 false hws0, hs1 false hws1]; omega)
    | andOr =>
      dsimp only [WellFormedNodeHead] at hhead
      match subs, hhead, hsubs, hrec with
      | [s0, s1, s2], _, ⟨hws0, hws1, hws2, _⟩, hrec =>
        have hs0 := hrec s0 (List.Mem.head _)
        have hs1 := hrec s1 (List.Mem.tail _ (List.Mem.head _))
        have hs2 := hrec s2 (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
        simp only [toScriptAux, scriptLen, scriptLenSum, computeScriptLen,
          List.length_append, List.length_cons, List.length_nil]
        rw [hs0 false hws0, hs1 false hws1, hs2 false hws2]
        omega
    | thresh =>
      dsimp only [WellFormedNodeHead] at hhead
      match subs, hhead, hsubs, hrec with
      | [], hne, _, _ => exact absurd rfl hne
      | s0 :: rest, _, ⟨hws0, hwrest⟩, hrec =>
        have hs0 := hrec s0 (List.Mem.head _) false hws0
        have htail : ∀ (l : List Node),
            (∀ s ∈ l, (toScriptAux s false).length = scriptLen s) →
            (toScriptThreshTail l).length = scriptLenSum l + l.length := by
          intro l
          induction l with
          | nil => intro _; rfl
          | cons x xs ih =>
            intro hrecx
            simp only [toScriptThreshTail, scriptLenSum, List.length_append, List.length_cons, List.length_nil]
            rw [hrecx x (List.Mem.head _), ih (fun y hy => hrecx y (List.Mem.tail _ hy))]
            omega
        have hrest := htail rest (fun s hs =>
          hrec s (List.Mem.tail _ hs) false (WellFormedNodes_mem hwrest hs))
        simp only [toScriptAux, scriptLen, scriptLenSum, computeScriptLen, pushIntLen,
          List.length_append, List.length_cons, List.length_nil]
        rw [hs0, hrest]
        omega
termination_by sizeOf n

theorem toScript_length_eq_scriptLen (n : Node) (h : WellFormedNode n) :
    (toScript n).length = scriptLen n :=
  toScriptAux_length_eq_scriptLen_aux n false h

theorem isValid_implies_toScript_bounded (n : Node) (h : WellFormedNode n) (hv : isValid n = true) :
    (toScript n).length ≤ maxScriptSize n.ctx := by
  rw [toScript_length_eq_scriptLen n h]
  unfold isValid at hv
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
  exact hv.2

theorem mem_collectKeysList_iff (subs : List Node) (key : UInt8) :
    key ∈ collectKeysList subs ↔ ∃ s ∈ subs, key ∈ collectKeys s := by
  induction subs with
  | nil => simp [collectKeysList]
  | cons s ss ih =>
    simp only [collectKeysList, List.mem_append, List.mem_cons, ih]
    constructor
    · rintro (h | ⟨t, ht, hkt⟩)
      · exact ⟨s, Or.inl rfl, h⟩
      · exact ⟨t, Or.inr ht, hkt⟩
    · rintro ⟨t, rfl | ht, hkt⟩
      · exact Or.inl hkt
      · exact Or.inr ⟨t, ht, hkt⟩

theorem mem_collectKeys_iff (n : Node) (key : UInt8) :
    key ∈ collectKeys n ↔ key ∈ n.keys ∨ ∃ s ∈ n.subs, key ∈ collectKeys s := by
  cases n with
  | mk frag k keys data subs ctx =>
    simp only [collectKeys, Node.keys, Node.subs, List.mem_append, mem_collectKeysList_iff]

theorem hasDupListAux_false_iff (seen : Array Bool) (hsz : seen.size = 256) (ks : List UInt8) :
    hasDupListAux seen ks = false ↔ ks.Nodup ∧ ∀ k ∈ ks, seen.getD k.toNat false = false := by
  induction ks generalizing seen with
  | nil =>
    simp [hasDupListAux]
  | cons k rest ih =>
    unfold hasDupListAux
    by_cases hseen : seen.getD k.toNat false = true
    · simp only [hseen, ↓reduceIte, Bool.true_eq_false, false_iff]
      rintro ⟨_, hall⟩
      have hk0 := hall k (List.Mem.head _)
      rw [hseen] at hk0
      exact absurd hk0 (by decide)
    · have hsf : seen.getD k.toNat false = false := Bool.eq_false_iff.mpr hseen
      simp only [hsf, Bool.false_eq_true, ↓reduceIte]
      have hsz' : (seen.set! k.toNat true).size = 256 := by
        simp [hsz]
      rw [ih (seen.set! k.toNat true) hsz']
      have hk256 := k.toNat_lt
      have hklt : k.toNat < seen.size := by omega
      have hget_set : ∀ (x : UInt8),
          (seen.set! k.toNat true).getD x.toNat false =
            if x = k then true else seen.getD x.toNat false := by
        intro x
        have hx256 := x.toNat_lt
        have hxlt : x.toNat < seen.size := by omega
        simp only [Array.getD, hxlt, ↓reduceDIte, Array.set!, Array.setIfInBounds, hklt]
        by_cases hxk : x = k
        · subst hxk
          simp [hklt]
        · have hne : k.toNat ≠ x.toNat := fun heq =>
            hxk (UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq heq.symm))
          simp [hxk, hxlt, hne]
      constructor
      · rintro ⟨hnd, hall⟩
        refine ⟨List.nodup_cons.mpr ⟨?_, hnd⟩, ?_⟩
        · intro hmem
          have h := hall k hmem
          rw [hget_set k] at h
          simp at h
        · intro x hx
          cases hx with
          | head => exact hsf
          | tail _ hmem =>
            have h := hall x hmem
            rw [hget_set x] at h
            by_cases hxk : x = k
            · subst hxk; simp at h
            · simpa [hxk] using h
      · rintro ⟨hnd, hall⟩
        rw [List.nodup_cons] at hnd
        refine ⟨hnd.2, ?_⟩
        intro x hx
        rw [hget_set x]
        have hxk : x ≠ k := fun heq => hnd.1 (heq ▸ hx)
        simp only [hxk, ↓reduceIte]
        exact hall x (List.Mem.tail _ hx)

theorem hasDupList_false_iff_nodup (ks : List UInt8) :
    hasDupList ks = false ↔ ks.Nodup := by
  unfold hasDupList
  rw [hasDupListAux_false_iff (Array.replicate 256 false) (by simp) ks]
  constructor
  · exact fun h => h.1
  · intro h
    refine ⟨h, fun k _ => ?_⟩
    simp [Array.getD, k.toNat_lt]

theorem checkDuplicateKey_iff_nodup (n : Node) :
    checkDuplicateKey n = true ↔ (collectKeys n).Nodup := by
  unfold checkDuplicateKey
  rw [Bool.not_eq_true', hasDupList_false_iff_nodup]

theorem nodup_collectKeysList_sub (subs : List Node) (s : Node)
    (hnd : (collectKeysList subs).Nodup) (hs : s ∈ subs) :
    (collectKeys s).Nodup := by
  induction subs with
  | nil => cases hs
  | cons a as ih =>
    simp only [collectKeysList] at hnd
    have hpair := List.nodup_append.mp hnd
    cases hs with
    | head => exact hpair.1
    | tail _ hmem => exact ih hpair.2.1 hmem

theorem checkDuplicateKey_sub_hereditary (n s : Node)
    (h : checkDuplicateKey n = true) (hs : s ∈ n.subs) :
    checkDuplicateKey s = true := by
  rw [checkDuplicateKey_iff_nodup] at h ⊢
  cases n with
  | mk frag k keys data subs ctx =>
    simp only [collectKeys] at h
    simp only [Node.subs] at hs
    exact nodup_collectKeysList_sub subs s (List.nodup_append.mp h).2.1 hs

def calcOpsCountSum : List Node → Nat
  | [] => 0
  | s :: ss => (calcOps s).count + calcOpsCountSum ss

theorem calcOpsThreshAux_count (k : UInt32) (subOps : List OpsInfo) (acc : Nat) (sats : Array MaxNat) :
    (calcOpsThreshAux k subOps acc sats).count =
      acc + (subOps.map (fun o => o.count)).sum + subOps.length := by
  induction subOps generalizing acc sats with
  | nil => simp [calcOpsThreshAux]
  | cons o rest ih =>
    simp only [calcOpsThreshAux, List.map_cons, List.sum_cons, List.length_cons]
    rw [ih]
    omega

theorem calcOpsList_count_sum (subs : List Node) :
    ((calcOpsList subs).map (fun o => o.count)).sum = calcOpsCountSum subs := by
  induction subs with
  | nil => rfl
  | cons s ss ih =>
    simp [calcOpsList, calcOpsCountSum, ih]

theorem calcOps_count_ge_subs_sum (n : Node) (h : WellFormedNode n) :
    (calcOps n).count ≥ calcOpsCountSum n.subs := by
  cases n with
  | mk frag k keys data subs ctx =>
    have hhead := h.1
    cases frag with
    | just1 | just0 | pkK | pkH | older | after | multi | multiA =>
      dsimp only [WellFormedNodeHead] at hhead
      have hnil : subs = [] := by
        first | exact hhead | exact hhead.1
      subst hnil
      simp [Node.subs, calcOpsCountSum]
    | sha256 | ripemd160 | hash256 | hash160 =>
      dsimp only [WellFormedNodeHead] at hhead
      rcases hhead with ⟨rfl, _⟩
      simp [Node.subs, calcOpsCountSum]
    | wrapS | wrapC | wrapN | wrapA | wrapD | wrapJ | wrapV =>
      dsimp only [WellFormedNodeHead] at hhead
      match subs, hhead with
      | [s0], _ =>
        simp only [calcOps, calcOpsList, calcOpsCountSum, Node.subs, List.getD_cons_zero]
        omega
    | andV | andB | orB | orD | orC | orI =>
      dsimp only [WellFormedNodeHead] at hhead
      match subs, hhead with
      | [s0, s1], _ =>
        simp only [calcOps, calcOpsList, calcOpsCountSum, Node.subs,
          List.getD_cons_zero, List.getD_cons_succ]
        omega
    | andOr =>
      dsimp only [WellFormedNodeHead] at hhead
      match subs, hhead with
      | [s0, s1, s2], _ =>
        simp only [calcOps, calcOpsList, calcOpsCountSum, Node.subs,
          List.getD_cons_zero, List.getD_cons_succ]
        omega
    | thresh =>
      simp only [calcOps, Node.subs]
      rw [calcOpsThreshAux_count, calcOpsList_count_sum]
      omega

theorem checkOpsLimit_p2wsh_bound (n : Node) (hctx : n.ctx = .p2wsh)
    (hlim : checkOpsLimit n = true) (hv : (calcOps n).sat.valid = true) :
    (calcOps n).count + (calcOps n).sat.val ≤ MAX_OPS_PER_SCRIPT := by
  unfold checkOpsLimit getOps at hlim
  rw [hctx] at hlim
  simp [isTapscript, hv] at hlim
  exact hlim

theorem isSane_implies_validTopLevel (n : Node) (h : isSane n = true) :
    isValidTopLevel n = true := by
  unfold isSane at h
  simp only [Bool.and_eq_true] at h
  exact h.1.1

theorem isSane_implies_no_timelock_mix (n : Node) (h : isSane n = true) :
    checkTimeLocksMix n = true := by
  unfold isSane isSaneSubexpression at h
  simp only [Bool.and_eq_true] at h
  exact h.1.2.1.2

theorem isSane_implies_needs_sig (n : Node) (h : isSane n = true) :
    needsSignature n = true := by
  unfold isSane at h
  simp only [Bool.and_eq_true] at h
  exact h.2

theorem isSane_implies_no_dup_key (n : Node) (h : isSane n = true) :
    checkDuplicateKey n = true := by
  unfold isSane isSaneSubexpression at h
  simp only [Bool.and_eq_true] at h
  exact h.1.2.2

private theorem pushData_length_pos (bs : List UInt8) : 1 ≤ (pushData bs).length := by
  unfold pushData
  dsimp only
  split
  · simp
  · split
    · simp
    · split
      · simp
      · simp

theorem toScriptAux_nonempty (n : Node) (verify : Bool) (h : WellFormedNode n) :
    1 ≤ (toScriptAux n verify).length := by
  match n with
  | .mk frag k keys data subs ctx =>
    have hhead := h.1
    have hsubs := h.2
    have hrec : ∀ s ∈ subs, ∀ (v : Bool), WellFormedNode s → 1 ≤ (toScriptAux s v).length := by
      intro s hs v hws
      have : sizeOf s < sizeOf (Node.mk frag k keys data subs ctx) := by
        have h1 := List.sizeOf_lt_of_mem hs
        simp [Node.mk.sizeOf_spec]
        omega
      exact toScriptAux_nonempty s v hws
    cases frag with
    | just1 | just0 => simp [toScriptAux]
    | pkK =>
      simp only [toScriptAux]
      exact pushData_length_pos _
    | pkH | older | after | sha256 | ripemd160 | hash256 | hash160 =>
      simp [toScriptAux]
    | wrapA | wrapS | wrapC | wrapD | wrapJ | wrapN =>
      dsimp only [WellFormedNodeHead] at hhead
      match subs, hhead with
      | [s0], _ => simp [toScriptAux]
    | wrapV =>
      dsimp only [WellFormedNodeHead] at hhead
      match subs, hhead, hsubs with
      | [s0], _, ⟨hws0, _⟩ =>
        have hs0 := hrec s0 (List.Mem.head []) true hws0
        simp only [toScriptAux]
        split
        · simp only [List.length_append, List.length_cons, List.length_nil]; omega
        · exact hs0
    | andV =>
      dsimp only [WellFormedNodeHead] at hhead
      match subs, hhead, hsubs with
      | [s0, s1], _, ⟨hws0, _, _⟩ =>
        have hs0 := hrec s0 (List.Mem.head _) false hws0
        simp only [toScriptAux, List.length_append]
        omega
    | andB | orB | orD | orC | orI =>
      dsimp only [WellFormedNodeHead] at hhead
      match subs, hhead with
      | [s0, s1], _ => simp [toScriptAux]; try omega
    | andOr =>
      dsimp only [WellFormedNodeHead] at hhead
      match subs, hhead with
      | [s0, s1, s2], _ => simp [toScriptAux]; omega
    | multi => simp [toScriptAux]; omega
    | multiA =>
      dsimp only [WellFormedNodeHead] at hhead
      rcases hhead with ⟨_, _, hne, _⟩
      cases keys with
      | nil => exact absurd rfl hne
      | cons k0 rest => simp [toScriptAux]; omega
    | thresh =>
      dsimp only [WellFormedNodeHead] at hhead
      cases subs with
      | nil => exact absurd rfl hhead
      | cons s0 rest => simp [toScriptAux]; omega
termination_by sizeOf n

theorem toScript_nonempty (n : Node) (h : WellFormedNode n) :
    toScript n ≠ [] ∧ 1 ≤ (toScript n).length := by
  have hlen : 1 ≤ (toScript n).length := toScriptAux_nonempty n false h
  refine ⟨?_, hlen⟩
  intro hnil
  rw [hnil] at hlen
  simp at hlen

theorem toScriptAux_verify_preserves_length (n : Node) (h : WellFormedNode n) :
    (toScriptAux n true).length = (toScript n).length := by
  rw [toScriptAux_length_eq_scriptLen_aux n true h, toScript_length_eq_scriptLen n h]

theorem toScriptAux_verify_eq_when_tx (n : Node) (hw : WellFormedNode n)
    (hx : has (nodeType n) tx = true) :
    toScriptAux n true = toScript n := by
  match n with
  | .mk frag k keys data subs ctx =>
    have hhead := hw.1
    have hsubs := hw.2
    have hrec : ∀ s ∈ subs, WellFormedNode s → has (nodeType s) tx = true →
        toScriptAux s true = toScript s := by
      intro s hs hws hsx
      have : sizeOf s < sizeOf (Node.mk frag k keys data subs ctx) := by
        have h1 := List.sizeOf_lt_of_mem hs
        simp [Node.mk.sizeOf_spec]
        omega
      exact toScriptAux_verify_eq_when_tx s hws hsx
    cases frag with
    | pkK | pkH | older | after | just1 | just0
    | wrapA | wrapD | wrapV | wrapJ | wrapN | andB | orB | orD | orC | orI | andOr =>
      unfold toScript toScriptAux; rfl
    | sha256 | ripemd160 | hash256 | hash160 | wrapC | multi | multiA | thresh =>
      exfalso
      unfold nodeType at hx
      rw [calcType_fusable_tx_false _ _ _ _ _ k subs.length ctx (by simp)] at hx
      exact Bool.noConfusion hx
    | wrapS =>
      dsimp only [WellFormedNodeHead] at hhead
      match subs, hhead, hsubs, hrec with
      | [s0], _, ⟨hws0, _⟩, hrec =>
        have hs0x : has (nodeType s0) tx = true := by
          unfold nodeType at hx
          simp only [nodeTypeList, List.getD_cons_zero] at hx
          exact calcType_wrapS_tx_implies (nodeType s0) 0 0 [nodeType s0] k 1 ctx hx
        simp only [toScript, toScriptAux]
        rw [hrec s0 (List.Mem.head []) hws0 hs0x]
        rfl
    | andV =>
      dsimp only [WellFormedNodeHead] at hhead
      match subs, hhead, hsubs, hrec with
      | [s0, s1], _, ⟨_, hws1, _⟩, hrec =>
        have hs1x : has (nodeType s1) tx = true := by
          unfold nodeType at hx
          simp only [nodeTypeList, List.getD_cons_zero, List.getD_cons_succ, List.getD_nil] at hx
          exact calcType_andV_tx_implies (nodeType s0) (nodeType s1) 0 [nodeType s0, nodeType s1] k 2 ctx hx
        simp only [toScript, toScriptAux]
        rw [hrec s1 (List.Mem.tail _ (List.Mem.head [])) hws1 hs1x]
        rfl
termination_by sizeOf n

theorem toScriptAux_verify_fuses_last_byte (n : Node) (hw : WellFormedNode n)
    (hne : nodeType n ≠ 0) (hnx : has (nodeType n) tx = false) :
    ∃ (pfx : List UInt8) (op : UInt8),
      (op = 0x87 ∨ op = 0xac ∨ op = 0xae ∨ op = 0x9c) ∧
      toScript n = pfx ++ [op] ∧
      toScriptAux n true = pfx ++ [op + 1] := by
  match n with
  | .mk frag k keys data subs ctx =>
    have hhead := hw.1
    have hsubs := hw.2
    have hrec : ∀ s ∈ subs, WellFormedNode s → nodeType s ≠ 0 → has (nodeType s) tx = false →
        ∃ (pfx : List UInt8) (op : UInt8),
          (op = 0x87 ∨ op = 0xac ∨ op = 0xae ∨ op = 0x9c) ∧
          toScript s = pfx ++ [op] ∧
          toScriptAux s true = pfx ++ [op + 1] := by
      intro s hs hws hsne hsnx
      have : sizeOf s < sizeOf (Node.mk frag k keys data subs ctx) := by
        have h1 := List.sizeOf_lt_of_mem hs
        simp [Node.mk.sizeOf_spec]
        omega
      exact toScriptAux_verify_fuses_last_byte s hws hsne hsnx
    cases frag with
    | pkK | pkH | older | after | just1 | just0
    | wrapA | wrapD | wrapV | wrapJ | wrapN | andB | orB | orD | orC | orI | andOr =>
      exfalso
      unfold nodeType at hne hnx
      rw [calcType_nonfusable_tx_true _ _ _ _ _ k subs.length ctx (by simp) hne] at hnx
      exact Bool.noConfusion hnx
    | sha256 =>
      exact ⟨[0x82] ++ pushInt 32 ++ [0x88, 0xa8] ++ pushData data, 0x87, Or.inl rfl, rfl, rfl⟩
    | ripemd160 =>
      exact ⟨[0x82] ++ pushInt 32 ++ [0x88, 0xa6] ++ pushData data, 0x87, Or.inl rfl, rfl, rfl⟩
    | hash256 =>
      exact ⟨[0x82] ++ pushInt 32 ++ [0x88, 0xaa] ++ pushData data, 0x87, Or.inl rfl, rfl, rfl⟩
    | hash160 =>
      exact ⟨[0x82] ++ pushInt 32 ++ [0x88, 0xa9] ++ pushData data, 0x87, Or.inl rfl, rfl, rfl⟩
    | wrapC =>
      dsimp only [WellFormedNodeHead] at hhead
      match subs, hhead with
      | [s0], _ => exact ⟨toScriptAux s0 false, 0xac, Or.inr (Or.inl rfl), rfl, rfl⟩
    | multi =>
      exact ⟨pushInt (Int.ofNat k.toNat) ++ keys.flatMap (fun key => pushData (toPKBytes ctx key)) ++
        pushInt (Int.ofNat keys.length), 0xae, Or.inr (Or.inr (Or.inl rfl)), rfl, rfl⟩
    | multiA =>
      dsimp only [WellFormedNodeHead] at hhead
      rcases hhead with ⟨_, _, hne_k, _⟩
      cases keys with
      | nil => exact absurd rfl hne_k
      | cons k0 rest =>
        exact ⟨(pushData (toPKBytes ctx k0) ++ [0xac]) ++
          rest.flatMap (fun key => pushData (toPKBytes ctx key) ++ [0xba]) ++
          pushInt (Int.ofNat k.toNat), 0x9c, Or.inr (Or.inr (Or.inr rfl)), rfl, rfl⟩
    | thresh =>
      dsimp only [WellFormedNodeHead] at hhead
      cases subs with
      | nil => exact absurd rfl hhead
      | cons s0 rest =>
        exact ⟨toScriptAux s0 false ++ toScriptThreshTail rest ++ pushInt (Int.ofNat k.toNat),
          0x87, Or.inl rfl, rfl, rfl⟩
    | wrapS =>
      dsimp only [WellFormedNodeHead] at hhead
      match subs, hhead, hsubs, hrec with
      | [s0], _, ⟨hws0, _⟩, hrec =>
        unfold nodeType at hne hnx
        simp only [nodeTypeList, List.getD_cons_zero] at hne hnx
        obtain ⟨hs0ne, hs0nx⟩ := calcType_wrapS_ne_zero_tx_false (nodeType s0) 0 0 [nodeType s0] k 1 ctx hne hnx
        obtain ⟨pfx, op, hop, hf, ht⟩ := hrec s0 (List.Mem.head []) hws0 hs0ne hs0nx
        refine ⟨[0x7c] ++ pfx, op, hop, ?_, ?_⟩
        · simp only [toScript, toScriptAux] at hf ⊢
          rw [hf, List.append_assoc]
        · simp only [toScriptAux]
          rw [ht, List.append_assoc]
    | andV =>
      dsimp only [WellFormedNodeHead] at hhead
      match subs, hhead, hsubs, hrec with
      | [s0, s1], _, ⟨_, hws1, _⟩, hrec =>
        unfold nodeType at hne hnx
        simp only [nodeTypeList, List.getD_cons_zero, List.getD_cons_succ, List.getD_nil] at hne hnx
        obtain ⟨hs1ne, hs1nx⟩ :=
          calcType_andV_ne_zero_tx_false (nodeType s0) (nodeType s1) 0 [nodeType s0, nodeType s1] k 2 ctx hne hnx
        obtain ⟨pfx, op, hop, hf, ht⟩ := hrec s1 (List.Mem.tail _ (List.Mem.head [])) hws1 hs1ne hs1nx
        refine ⟨toScriptAux s0 false ++ pfx, op, hop, ?_, ?_⟩
        · simp only [toScript, toScriptAux] at hf ⊢
          rw [hf, List.append_assoc]
        · simp only [toScriptAux]
          rw [ht, List.append_assoc]
termination_by sizeOf n

theorem toScript_wrapV_complete (k : UInt32) (keys data : List UInt8) (s0 : Node) (ctx : MsContext)
    (hw : WellFormedNode s0) (hne : nodeType s0 ≠ 0) :
    (has (nodeType s0) tx = true →
      toScript (.mk .wrapV k keys data [s0] ctx) = toScript s0 ++ [0x69]) ∧
    (has (nodeType s0) tx = false →
      ∃ (pfx : List UInt8) (op : UInt8),
        (op = 0x87 ∨ op = 0xac ∨ op = 0xae ∨ op = 0x9c) ∧
        toScript s0 = pfx ++ [op] ∧
        toScript (.mk .wrapV k keys data [s0] ctx) = pfx ++ [op + 1]) := by
  refine ⟨fun hx => ?_, fun hnx => ?_⟩
  · simp only [toScript, toScriptAux, hx, ↓reduceIte]
    rw [toScriptAux_verify_eq_when_tx s0 hw hx]
    rfl
  · obtain ⟨pfx, op, hop, hf, ht⟩ := toScriptAux_verify_fuses_last_byte s0 hw hne hnx
    refine ⟨pfx, op, hop, hf, ?_⟩
    simp only [toScript, toScriptAux, hnx, Bool.false_eq_true, ↓reduceIte]
    exact ht

theorem toScript_wrapV_wrapC_fused (k kc : UInt32) (keys keysc data datac : List UInt8)
    (s0 : Node) (ctx ctxc : MsContext) :
    toScript (.mk .wrapV k keys data [.mk .wrapC kc keysc datac [s0] ctxc] ctx) =
    toScript s0 ++ [0xad] := by
  have hx : has (nodeType (.mk .wrapC kc keysc datac [s0] ctxc)) tx = false := by
    unfold nodeType
    exact calcType_fusable_tx_false .wrapC _ _ _ _ kc 1 ctxc (by simp)
  simp [toScript, toScriptAux, hx]

theorem toScript_wrapV_length_diff (k : UInt32) (keys data : List UInt8) (s0 : Node) (ctx : MsContext)
    (hs0 : WellFormedNode s0) :
    (toScript (.mk .wrapV k keys data [s0] ctx)).length =
    (toScript s0).length + (if has (nodeType s0) tx then 1 else 0) := by
  by_cases hx : has (nodeType s0) tx = true
  · simp only [toScript, toScriptAux, hx, ↓reduceIte, List.length_append, List.length_cons, List.length_nil]
    have hl := toScriptAux_verify_preserves_length s0 hs0
    unfold toScript at hl
    rw [hl]
  · have hxf : has (nodeType s0) tx = false := Bool.eq_false_iff.mpr hx
    simp only [toScript, toScriptAux, hxf, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    exact toScriptAux_verify_preserves_length s0 hs0

theorem nodeTypeList_length (subs : List Node) : (nodeTypeList subs).length = subs.length := by
  induction subs with
  | nil => rfl
  | cons _ ss ih => simp [nodeTypeList, ih]

theorem nodeTypeList_getElem (subs : List Node) (i : Nat) (hi : i < subs.length) :
    (nodeTypeList subs)[i]'(by rw [nodeTypeList_length]; exact hi) = nodeType subs[i] := by
  induction subs generalizing i with
  | nil => simp at hi
  | cons s ss ih =>
    cases i with
    | zero => rfl
    | succ j => exact ih j (Nat.lt_of_succ_lt_succ hi)

theorem mem_nodeTypeList_of_mem (subs : List Node) (s : Node) (hs : s ∈ subs) :
    nodeType s ∈ nodeTypeList subs := by
  induction subs with
  | nil => nomatch hs
  | cons a as ih =>
    cases hs with
    | head => exact List.Mem.head _
    | tail _ hmem => exact List.Mem.tail _ (ih hmem)

theorem checkTimeLocksMix_older (k : UInt32) (keys data : List UInt8) (subs : List Node) (ctx : MsContext) :
    let n := Node.mk .older k keys data subs ctx
    checkTimeLocksMix n = true ∧
    has (nodeType n) tg = ((k &&& SEQUENCE_LOCKTIME_TYPE_FLAG) != 0) ∧
    has (nodeType n) th = ((k &&& SEQUENCE_LOCKTIME_TYPE_FLAG) == 0) := by
  dsimp only
  have hb : has (computeType .older ((nodeTypeList subs).getD 0 0) ((nodeTypeList subs).getD 1 0)
      ((nodeTypeList subs).getD 2 0) (nodeTypeList subs) k subs.length ctx) tB = true := by
    rw [has_tB_bit]; unfold computeType; simp [UInt32.toBitVec_or, tB]
  have hnb := numBaseTypes_ne_zero_of_tB _ hb
  have hbf : (numBaseTypes (computeType .older ((nodeTypeList subs).getD 0 0) ((nodeTypeList subs).getD 1 0)
      ((nodeTypeList subs).getD 2 0) (nodeTypeList subs) k subs.length ctx) == 0) = false :=
    beq_false_of_ne hnb
  have hnt : nodeType (Node.mk .older k keys data subs ctx) =
      computeType .older ((nodeTypeList subs).getD 0 0) ((nodeTypeList subs).getD 1 0)
        ((nodeTypeList subs).getD 2 0) (nodeTypeList subs) k subs.length ctx := by
    unfold nodeType calcType sanitizeType
    dsimp only
    rw [hbf]
    rfl
  refine ⟨?_, ?_, ?_⟩
  · unfold checkTimeLocksMix
    rw [hnt, has_tk_bit]
    unfold computeType
    simp [UInt32.toBitVec_or, tk]
  · apply Bool.eq_iff_iff.mpr
    rw [hnt, has_tg_bit]
    unfold computeType
    simp [ifFlag_elem, UInt32.toBitVec_or, tg, th, tB, tz, tf, tm, tx, tk]
  · apply Bool.eq_iff_iff.mpr
    rw [hnt, has_th_bit]
    unfold computeType
    simp [ifFlag_elem, UInt32.toBitVec_or, tg, th, tB, tz, tf, tm, tx, tk]

theorem checkTimeLocksMix_after (k : UInt32) (keys data : List UInt8) (subs : List Node) (ctx : MsContext) :
    let n := Node.mk .after k keys data subs ctx
    checkTimeLocksMix n = true ∧
    has (nodeType n) ti = decide (k ≥ LOCKTIME_THRESHOLD) ∧
    has (nodeType n) tj = decide (k < LOCKTIME_THRESHOLD) := by
  dsimp only
  have hb : has (computeType .after ((nodeTypeList subs).getD 0 0) ((nodeTypeList subs).getD 1 0)
      ((nodeTypeList subs).getD 2 0) (nodeTypeList subs) k subs.length ctx) tB = true := by
    rw [has_tB_bit]; unfold computeType; simp [UInt32.toBitVec_or, tB]
  have hnb := numBaseTypes_ne_zero_of_tB _ hb
  have hbf : (numBaseTypes (computeType .after ((nodeTypeList subs).getD 0 0) ((nodeTypeList subs).getD 1 0)
      ((nodeTypeList subs).getD 2 0) (nodeTypeList subs) k subs.length ctx) == 0) = false :=
    beq_false_of_ne hnb
  have hnt : nodeType (Node.mk .after k keys data subs ctx) =
      computeType .after ((nodeTypeList subs).getD 0 0) ((nodeTypeList subs).getD 1 0)
        ((nodeTypeList subs).getD 2 0) (nodeTypeList subs) k subs.length ctx := by
    unfold nodeType calcType sanitizeType
    dsimp only
    rw [hbf]
    rfl
  refine ⟨?_, ?_, ?_⟩
  · unfold checkTimeLocksMix
    rw [hnt, has_tk_bit]
    unfold computeType
    simp [UInt32.toBitVec_or, tk]
  · apply Bool.eq_iff_iff.mpr
    rw [hnt, has_ti_bit]
    unfold computeType
    simp [ifFlag_elem, UInt32.toBitVec_or, ti, tj, tB, tz, tf, tm, tx, tk]
  · apply Bool.eq_iff_iff.mpr
    rw [hnt, has_tj_bit]
    unfold computeType
    simp [ifFlag_elem, UInt32.toBitVec_or, ti, tj, tB, tz, tf, tm, tx, tk]

theorem checkTimeLocksMix_andV (k : UInt32) (keys data : List UInt8) (s0 s1 : Node) (ctx : MsContext)
    (h : checkTimeLocksMix (.mk .andV k keys data [s0, s1] ctx) = true) :
    checkTimeLocksMix s0 = true ∧ checkTimeLocksMix s1 = true ∧
    hasTimelockConflict (nodeType s0) (nodeType s1) = false := by
  unfold checkTimeLocksMix nodeType at h
  simp only [nodeTypeList, List.getD_cons_zero, List.getD_cons_succ, List.getD_nil, List.length_cons,
    List.length_nil] at h
  exact andV_k_implies_no_conflict (nodeType s0) (nodeType s1) ctx h

theorem checkTimeLocksMix_andB (k : UInt32) (keys data : List UInt8) (s0 s1 : Node) (ctx : MsContext)
    (h : checkTimeLocksMix (.mk .andB k keys data [s0, s1] ctx) = true) :
    checkTimeLocksMix s0 = true ∧ checkTimeLocksMix s1 = true ∧
    hasTimelockConflict (nodeType s0) (nodeType s1) = false := by
  unfold checkTimeLocksMix nodeType at h
  simp only [nodeTypeList, List.getD_cons_zero, List.getD_cons_succ, List.getD_nil, List.length_cons,
    List.length_nil] at h
  exact andB_k_implies_no_conflict (nodeType s0) (nodeType s1) ctx h

theorem checkTimeLocksMix_andV_conflict_false (k : UInt32) (keys data : List UInt8)
    (s0 s1 : Node) (ctx : MsContext)
    (hc : hasTimelockConflict (nodeType s0) (nodeType s1) = true) :
    checkTimeLocksMix (.mk .andV k keys data [s0, s1] ctx) = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  have hnc := (checkTimeLocksMix_andV k keys data s0 s1 ctx h).2.2
  rw [hc] at hnc
  exact absurd hnc (by decide)

theorem checkTimeLocksMix_andB_conflict_false (k : UInt32) (keys data : List UInt8)
    (s0 s1 : Node) (ctx : MsContext)
    (hc : hasTimelockConflict (nodeType s0) (nodeType s1) = true) :
    checkTimeLocksMix (.mk .andB k keys data [s0, s1] ctx) = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  have hnc := (checkTimeLocksMix_andB k keys data s0 s1 ctx h).2.2
  rw [hc] at hnc
  exact absurd hnc (by decide)

theorem checkTimeLocksMix_andOr (k : UInt32) (keys data : List UInt8)
    (s0 s1 s2 : Node) (ctx : MsContext)
    (h : checkTimeLocksMix (.mk .andOr k keys data [s0, s1, s2] ctx) = true) :
    checkTimeLocksMix s0 = true ∧ checkTimeLocksMix s1 = true ∧ checkTimeLocksMix s2 = true ∧
    hasTimelockConflict (nodeType s0) (nodeType s1) = false := by
  unfold checkTimeLocksMix nodeType at h
  simp only [nodeTypeList, List.getD_cons_zero, List.getD_cons_succ] at h
  exact calcType_andOr_tk_implies (nodeType s0) (nodeType s1) (nodeType s2) _ k _ ctx h

theorem checkTimeLocksMix_or (frag : Fragment) (k : UInt32) (keys data : List UInt8)
    (s0 s1 : Node) (ctx : MsContext)
    (hf : frag = .orB ∨ frag = .orD ∨ frag = .orC ∨ frag = .orI)
    (h : checkTimeLocksMix (.mk frag k keys data [s0, s1] ctx) = true) :
    checkTimeLocksMix s0 = true ∧ checkTimeLocksMix s1 = true := by
  unfold checkTimeLocksMix nodeType at h
  simp only [nodeTypeList, List.getD_cons_zero, List.getD_cons_succ, List.getD_nil] at h
  exact calcType_or_tk_implies frag (nodeType s0) (nodeType s1) 0 _ k _ ctx hf h

theorem checkTimeLocksMix_wrap (frag : Fragment) (k : UInt32) (keys data : List UInt8)
    (s0 : Node) (ctx : MsContext)
    (hf : frag = .wrapA ∨ frag = .wrapS ∨ frag = .wrapC ∨ frag = .wrapD ∨
          frag = .wrapV ∨ frag = .wrapJ ∨ frag = .wrapN)
    (h : checkTimeLocksMix (.mk frag k keys data [s0] ctx) = true) :
    checkTimeLocksMix s0 = true := by
  unfold checkTimeLocksMix nodeType at h
  simp only [nodeTypeList, List.getD_cons_zero] at h
  exact calcType_wrap_tk_implies frag (nodeType s0) 0 0 _ k _ ctx hf h

theorem checkTimeLocksMix_thresh (k : UInt32) (keys data : List UInt8) (subs : List Node) (ctx : MsContext)
    (h : checkTimeLocksMix (.mk .thresh k keys data subs ctx) = true) :
    (∀ s ∈ subs, checkTimeLocksMix s = true) ∧
    (k > 1 → ∀ (i j : Nat) (hi : i < subs.length) (hj : j < subs.length), i ≠ j →
      hasTimelockConflict (nodeType subs[i]) (nodeType subs[j]) = false) := by
  unfold checkTimeLocksMix nodeType calcType at h
  obtain ⟨_, hck⟩ := sanitizeType_has_iff _ tk (by decide) h
  unfold computeType at hck
  obtain ⟨_, hall, hpair⟩ := threshTypeAux_tk_spec k subs.length (nodeTypeList subs) true true 0 0 tk 0 hck
  refine ⟨fun s hs => hall (nodeType s) (mem_nodeTypeList_of_mem subs s hs), ?_⟩
  intro hk1 i j hi hj hne
  have hi' : i < (nodeTypeList subs).length := by rw [nodeTypeList_length]; exact hi
  have hj' : j < (nodeTypeList subs).length := by rw [nodeTypeList_length]; exact hj
  have hnc := (hpair hk1).2 i j hi' hj' hne
  rwa [nodeTypeList_getElem subs i hi, nodeTypeList_getElem subs j hj] at hnc

theorem checkTimeLocksMix_sub_hereditary (n : Node) (hw : WellFormedNode n)
    (h : checkTimeLocksMix n = true) :
    ∀ s ∈ n.subs, checkTimeLocksMix s = true := by
  cases n with
  | mk frag k keys data subs ctx =>
    have hhead := hw.1
    cases frag with
    | just0 | just1 | pkK | pkH | older | after =>
      dsimp only [WellFormedNodeHead] at hhead
      subst hhead
      intro _ hs; nomatch hs
    | sha256 | hash256 | ripemd160 | hash160 | multi | multiA =>
      dsimp only [WellFormedNodeHead] at hhead
      have hnil : subs = [] := hhead.1
      subst hnil
      intro _ hs; nomatch hs
    | wrapA | wrapS | wrapC | wrapD | wrapV | wrapJ | wrapN =>
      dsimp only [WellFormedNodeHead] at hhead
      match subs, hhead with
      | [s0], _ =>
        intro s hs
        cases hs with
        | head =>
          exact checkTimeLocksMix_wrap _ k keys data s0 ctx (by simp) h
        | tail _ hm => nomatch hm
    | andV =>
      dsimp only [WellFormedNodeHead] at hhead
      match subs, hhead with
      | [s0, s1], _ =>
        have h12 := checkTimeLocksMix_andV k keys data s0 s1 ctx h
        intro s hs
        cases hs with
        | head => exact h12.1
        | tail _ hs1 =>
          cases hs1 with
          | head => exact h12.2.1
          | tail _ hm => nomatch hm
    | andB =>
      dsimp only [WellFormedNodeHead] at hhead
      match subs, hhead with
      | [s0, s1], _ =>
        have h12 := checkTimeLocksMix_andB k keys data s0 s1 ctx h
        intro s hs
        cases hs with
        | head => exact h12.1
        | tail _ hs1 =>
          cases hs1 with
          | head => exact h12.2.1
          | tail _ hm => nomatch hm
    | orB | orD | orC | orI =>
      dsimp only [WellFormedNodeHead] at hhead
      match subs, hhead with
      | [s0, s1], _ =>
        have h12 := checkTimeLocksMix_or _ k keys data s0 s1 ctx (by simp) h
        intro s hs
        cases hs with
        | head => exact h12.1
        | tail _ hs1 =>
          cases hs1 with
          | head => exact h12.2
          | tail _ hm => nomatch hm
    | andOr =>
      dsimp only [WellFormedNodeHead] at hhead
      match subs, hhead with
      | [s0, s1, s2], _ =>
        have h123 := checkTimeLocksMix_andOr k keys data s0 s1 s2 ctx h
        intro s hs
        cases hs with
        | head => exact h123.1
        | tail _ hs1 =>
          cases hs1 with
          | head => exact h123.2.1
          | tail _ hs2 =>
            cases hs2 with
            | head => exact h123.2.2.1
            | tail _ hm => nomatch hm
    | thresh =>
      exact (checkTimeLocksMix_thresh k keys data subs ctx h).1

theorem isValidTopLevel_iff (n : Node) :
    isValidTopLevel n = true ↔
    nodeType n ≠ 0 ∧ scriptLen n ≤ maxScriptSize n.ctx ∧ has (nodeType n) tB = true := by
  unfold isValidTopLevel isValid
  simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨hne, hlen⟩, hb⟩; exact ⟨hne, hlen, hb⟩
  · rintro ⟨hne, hlen, hb⟩; exact ⟨⟨hne, hlen⟩, hb⟩

theorem isValidTopLevel_toScript_bounded (n : Node) (hw : WellFormedNode n)
    (hv : isValidTopLevel n = true) :
    1 ≤ (toScript n).length ∧ (toScript n).length ≤ maxScriptSize n.ctx := by
  have h1 := (toScript_nonempty n hw).2
  have h2 := isValid_implies_toScript_bounded n hw (by unfold isValidTopLevel at hv; simp at hv; exact hv.1)
  exact ⟨h1, h2⟩

theorem isValidTopLevel_rejects_non_B_frags (frag : Fragment) (k : UInt32) (keys data : List UInt8)
    (subs : List Node) (ctx : MsContext)
    (hf : frag = .pkK ∨ frag = .pkH ∨ frag = .wrapA ∨ frag = .wrapS ∨ frag = .wrapV ∨ frag = .orC) :
    isValidTopLevel (.mk frag k keys data subs ctx) = false := by
  apply Bool.eq_false_iff.mpr
  intro hv
  have hb := ((isValidTopLevel_iff _).mp hv).2.2
  unfold nodeType at hb
  rw [calcType_non_B_frags_tB_false frag _ _ _ _ k subs.length ctx hf] at hb
  exact absurd hb (by decide)

theorem isValidTopLevel_andV_children (k : UInt32) (keys data : List UInt8)
    (s0 s1 : Node) (ctx : MsContext)
    (hv : isValidTopLevel (.mk .andV k keys data [s0, s1] ctx) = true) :
    has (nodeType s0) tV = true ∧ has (nodeType s1) tB = true := by
  have hb := ((isValidTopLevel_iff _).mp hv).2.2
  unfold nodeType at hb
  simp only [nodeTypeList, List.getD_cons_zero, List.getD_cons_succ, List.getD_nil] at hb
  exact calcType_andV_tB_implies (nodeType s0) (nodeType s1) 0 _ k _ ctx hb

theorem isValidTopLevel_andB_children (k : UInt32) (keys data : List UInt8)
    (s0 s1 : Node) (ctx : MsContext)
    (hv : isValidTopLevel (.mk .andB k keys data [s0, s1] ctx) = true) :
    has (nodeType s0) tB = true ∧ has (nodeType s1) tW = true := by
  have hb := ((isValidTopLevel_iff _).mp hv).2.2
  unfold nodeType at hb
  simp only [nodeTypeList, List.getD_cons_zero, List.getD_cons_succ, List.getD_nil] at hb
  exact calcType_andB_tB_implies (nodeType s0) (nodeType s1) 0 _ k _ ctx hb

theorem isValidTopLevel_orD_children (k : UInt32) (keys data : List UInt8)
    (s0 s1 : Node) (ctx : MsContext)
    (hv : isValidTopLevel (.mk .orD k keys data [s0, s1] ctx) = true) :
    has (nodeType s0) (tB ||| td ||| tu) = true ∧ has (nodeType s1) tB = true := by
  have hb := ((isValidTopLevel_iff _).mp hv).2.2
  unfold nodeType at hb
  simp only [nodeTypeList, List.getD_cons_zero, List.getD_cons_succ, List.getD_nil] at hb
  exact calcType_orD_tB_implies (nodeType s0) (nodeType s1) 0 _ k _ ctx hb

theorem isValidTopLevel_wrapC_properties (k : UInt32) (keys data : List UInt8)
    (s0 : Node) (ctx : MsContext)
    (hv : isValidTopLevel (.mk .wrapC k keys data [s0] ctx) = true) :
    has (nodeType s0) tK = true ∧
    has (nodeType (.mk .wrapC k keys data [s0] ctx)) tu = true ∧
    needsSignature (.mk .wrapC k keys data [s0] ctx) = true := by
  have hb := ((isValidTopLevel_iff _).mp hv).2.2
  change has (calcType .wrapC (nodeType s0) 0 0 [nodeType s0] k 1 ctx) tB = true at hb
  change has (nodeType s0) tK = true ∧
    has (calcType .wrapC (nodeType s0) 0 0 [nodeType s0] k 1 ctx) tu = true ∧
    has (calcType .wrapC (nodeType s0) 0 0 [nodeType s0] k 1 ctx) ts = true
  exact calcType_wrapC_tB_implies (nodeType s0) 0 0 [nodeType s0] k 1 ctx hb

theorem isValidTopLevel_orB_children (k : UInt32) (keys data : List UInt8)
    (s0 s1 : Node) (ctx : MsContext)
    (hv : isValidTopLevel (.mk .orB k keys data [s0, s1] ctx) = true) :
    has (nodeType s0) (tB ||| td) = true ∧ has (nodeType s1) (tW ||| td) = true := by
  have hb := ((isValidTopLevel_iff _).mp hv).2.2
  unfold nodeType at hb
  simp only [nodeTypeList, List.getD_cons_zero, List.getD_cons_succ, List.getD_nil] at hb
  exact calcType_orB_tB_implies (nodeType s0) (nodeType s1) 0 _ k _ ctx hb

theorem isValidTopLevel_orI_children (k : UInt32) (keys data : List UInt8)
    (s0 s1 : Node) (ctx : MsContext)
    (hv : isValidTopLevel (.mk .orI k keys data [s0, s1] ctx) = true) :
    has (nodeType s0) tB = true ∧ has (nodeType s1) tB = true := by
  have hb := ((isValidTopLevel_iff _).mp hv).2.2
  unfold nodeType at hb
  simp only [nodeTypeList, List.getD_cons_zero, List.getD_cons_succ, List.getD_nil] at hb
  exact calcType_orI_tB_implies (nodeType s0) (nodeType s1) 0 _ k _ ctx hb

theorem isValidTopLevel_andOr_children (k : UInt32) (keys data : List UInt8)
    (s0 s1 s2 : Node) (ctx : MsContext)
    (hv : isValidTopLevel (.mk .andOr k keys data [s0, s1, s2] ctx) = true) :
    has (nodeType s0) (tB ||| td ||| tu) = true ∧ has (nodeType s1) tB = true ∧ has (nodeType s2) tB = true := by
  have hb := ((isValidTopLevel_iff _).mp hv).2.2
  unfold nodeType at hb
  simp only [nodeTypeList, List.getD_cons_zero, List.getD_cons_succ] at hb
  exact calcType_andOr_tB_implies (nodeType s0) (nodeType s1) (nodeType s2) _ k _ ctx hb

theorem isValidTopLevel_wrapD_children (k : UInt32) (keys data : List UInt8)
    (s0 : Node) (ctx : MsContext)
    (hv : isValidTopLevel (.mk .wrapD k keys data [s0] ctx) = true) :
    has (nodeType s0) (tV ||| tz) = true := by
  have hb := ((isValidTopLevel_iff _).mp hv).2.2
  unfold nodeType at hb
  simp only [nodeTypeList, List.getD_cons_zero] at hb
  exact calcType_wrapD_tB_implies (nodeType s0) 0 0 _ k _ ctx hb

theorem isValidTopLevel_wrapJ_children (k : UInt32) (keys data : List UInt8)
    (s0 : Node) (ctx : MsContext)
    (hv : isValidTopLevel (.mk .wrapJ k keys data [s0] ctx) = true) :
    has (nodeType s0) (tB ||| tn) = true := by
  have hb := ((isValidTopLevel_iff _).mp hv).2.2
  unfold nodeType at hb
  simp only [nodeTypeList, List.getD_cons_zero] at hb
  exact calcType_wrapJ_tB_implies (nodeType s0) 0 0 _ k _ ctx hb

theorem isValidTopLevel_wrapN_children (k : UInt32) (keys data : List UInt8)
    (s0 : Node) (ctx : MsContext)
    (hv : isValidTopLevel (.mk .wrapN k keys data [s0] ctx) = true) :
    has (nodeType s0) tB = true := by
  have hb := ((isValidTopLevel_iff _).mp hv).2.2
  unfold nodeType at hb
  simp only [nodeTypeList, List.getD_cons_zero] at hb
  exact calcType_wrapN_tB_implies (nodeType s0) 0 0 _ k _ ctx hb

theorem isValidTopLevel_thresh_children (k : UInt32) (keys data : List UInt8)
    (s0 : Node) (rest : List Node) (ctx : MsContext)
    (hv : isValidTopLevel (.mk .thresh k keys data (s0 :: rest) ctx) = true) :
    has (nodeType s0) (tB ||| td ||| tu) = true ∧
    ∀ s ∈ rest, has (nodeType s) (tW ||| td ||| tu) = true := by
  have hne := ((isValidTopLevel_iff _).mp hv).1
  have hcomp_ne : threshTypeAux k (s0 :: rest).length (nodeTypeList (s0 :: rest)) true true 0 0 tk 0 ≠ 0 := by
    intro hz
    apply hne
    unfold nodeType calcType computeType
    dsimp only
    rw [hz]
    rfl
  have hreqs := (threshTypeAux_reqs k (s0 :: rest).length (nodeTypeList (s0 :: rest))
    true true 0 0 tk 0 hcomp_ne).2 rfl
  simp only [nodeTypeList] at hreqs
  exact ⟨hreqs.1, fun s hs => hreqs.2 (nodeType s) (mem_nodeTypeList_of_mem rest s hs)⟩

end Miniscript
