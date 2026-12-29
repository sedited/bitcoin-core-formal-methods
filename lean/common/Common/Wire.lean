namespace Wire

structure Rd where
  b : ByteArray
  o : Nat

structure Wr where
  b : ByteArray

def Rd.u8 (r : Rd) : UInt8 × Rd :=
  (if r.o < r.b.size then r.b.get! r.o else 0, ⟨r.b, r.o + 1⟩)

def Rd.u16 (r : Rd) : UInt16 × Rd :=
  let (b0, r) := r.u8
  let (b1, r) := r.u8
  (b0.toUInt16 ||| (b1.toUInt16 <<< 8), r)

def Rd.u32 (r : Rd) : UInt32 × Rd := Id.run do
  let mut x : UInt32 := 0
  let mut r := r
  for i in [0:4] do
    let (v, r') := r.u8
    x := x ||| (v.toUInt32 <<< (8 * i).toUInt32)
    r := r'
  return (x, r)

def Rd.u64 (r : Rd) : UInt64 × Rd := Id.run do
  let mut x : UInt64 := 0
  let mut r := r
  for i in [0:8] do
    let (v, r') := r.u8
    x := x ||| (v.toUInt64 <<< (8 * i).toUInt64)
    r := r'
  return (x, r)

def Rd.bool (r : Rd) : Bool × Rd :=
  let (x, r) := r.u8
  (x != 0, r)

def Rd.i32 (r : Rd) : Int × Rd :=
  let (u, r) := r.u32
  ((Int32.ofUInt32 u).toInt, r)

def Rd.i64 (r : Rd) : Int × Rd :=
  let (u, r) := r.u64
  ((Int64.ofUInt64 u).toInt, r)

def Wr.u8 (w : Wr) (x : UInt8) : Wr := ⟨w.b.push x⟩

def Wr.u16 (w : Wr) (x : UInt16) : Wr :=
  ⟨(w.b.push x.toUInt8).push (x >>> 8).toUInt8⟩

def Wr.u32 (w : Wr) (x : UInt32) : Wr := Id.run do
  let mut b := w.b
  for i in [0:4] do
    b := b.push (x >>> (8 * i).toUInt32).toUInt8
  return ⟨b⟩

def Wr.u64 (w : Wr) (x : UInt64) : Wr := Id.run do
  let mut b := w.b
  for i in [0:8] do
    b := b.push (x >>> (8 * i).toUInt64).toUInt8
  return ⟨b⟩

def Wr.bool (w : Wr) (x : Bool) : Wr := w.u8 (if x then 1 else 0)

def Wr.i32 (w : Wr) (x : Int) : Wr := w.u32 (Int32.ofInt x).toUInt32

def Wr.i64 (w : Wr) (x : Int) : Wr := w.u64 (Int64.ofInt x).toUInt64

def Rd.raw (r : Rd) (n : Nat) : ByteArray × Rd :=
  (r.b.extract r.o (r.o + n), ⟨r.b, r.o + n⟩)

def Rd.rawList (r : Rd) (n : Nat) : List UInt8 × Rd :=
  let (ba, r') := r.raw n
  (ba.toList, r')

def Rd.bytes (r : Rd) : ByteArray × Rd :=
  let (len, r1) := r.u32
  r1.raw len.toNat

def Rd.lenList (r : Rd) : List UInt8 × Rd :=
  let (len, r1) := r.u32
  r1.rawList len.toNat

def Rd.lenList64 (r : Rd) : List UInt8 × Rd :=
  let (len, r1) := r.u64
  r1.rawList len.toNat

def Rd.list {α : Type} (r : Rd) (f : Rd → α × Rd) : List α × Rd := Id.run do
  let (n, r0) := r.u32
  let mut rCur := r0
  let mut xs : Array α := #[]
  for _ in [0:n.toNat] do
    let (v, r1) := f rCur
    xs := xs.push v
    rCur := r1
  return (xs.toList, rCur)

def Rd.list64 {α : Type} (r : Rd) (f : Rd → α × Rd) : List α × Rd := Id.run do
  let (n, r0) := r.u64
  let mut rCur := r0
  let mut xs : Array α := #[]
  for _ in [0:n.toNat] do
    let (v, r1) := f rCur
    xs := xs.push v
    rCur := r1
  return (xs.toList, rCur)

def Rd.natList (r : Rd) : List Nat × Rd :=
  r.list (fun r' => let (v, r'') := r'.u32; (v.toNat, r''))

def Wr.raw (w : Wr) (v : ByteArray) : Wr := ⟨w.b ++ v⟩

def Wr.rawList (w : Wr) (xs : List UInt8) : Wr :=
  ⟨w.b ++ ByteArray.mk xs.toArray⟩

def Wr.bytes (w : Wr) (v : ByteArray) : Wr :=
  (w.u32 (UInt32.ofNat v.size)).raw v

def Wr.lenList (w : Wr) (xs : List UInt8) : Wr :=
  (w.u32 (UInt32.ofNat xs.length)).rawList xs

abbrev Wr.bytesList (w : Wr) (xs : List UInt8) : Wr :=
  w.lenList xs

def Wr.lenList64 (w : Wr) (xs : List UInt8) : Wr :=
  (w.u64 (UInt64.ofNat xs.length)).rawList xs

def Wr.list {α : Type} (w : Wr) (f : Wr → α → Wr) (xs : List α) : Wr :=
  xs.foldl f (w.u32 (UInt32.ofNat xs.length))

def Wr.list64 {α : Type} (w : Wr) (f : Wr → α → Wr) (xs : List α) : Wr :=
  xs.foldl f (w.u64 (UInt64.ofNat xs.length))

def Wr.str (w : Wr) (s : String) : Wr :=
  w.bytes s.toUTF8

def Wr.natList (w : Wr) (xs : List Nat) : Wr :=
  w.list (fun acc x => acc.u32 x.toUInt32) xs

end Wire
