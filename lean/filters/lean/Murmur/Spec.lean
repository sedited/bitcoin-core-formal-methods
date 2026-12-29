namespace MurmurSpec

def ROTL32 (x : UInt32) (r : UInt32) : UInt32 := (x <<< r) ||| (x >>> (32 - r))

def getblock32 (b0 b1 b2 b3 : UInt8) : UInt32 :=
  b0.toUInt32 ||| (b1.toUInt32 <<< 8) ||| (b2.toUInt32 <<< 16) ||| (b3.toUInt32 <<< 24)

def fmix32 (h : UInt32) : UInt32 :=
  let h := h ^^^ (h >>> 16)
  let h := h * 0x85ebca6b
  let h := h ^^^ (h >>> 13)
  let h := h * 0xc2b2ae35
  h ^^^ (h >>> 16)

def c1 : UInt32 := 0xcc9e2d51
def c2 : UInt32 := 0x1b873593

def mixK (k1 : UInt32) : UInt32 := ROTL32 (k1 * c1) 15 * c2

def mixH (h1 k1 : UInt32) : UInt32 := ROTL32 (h1 ^^^ mixK k1) 13 * 5 + 0xe6546b64

def blocks : List UInt8 → List UInt32 × List UInt8
  | [] => ([], [])
  | [t0] => ([], [t0])
  | [t0, t1] => ([], [t0, t1])
  | [t0, t1, t2] => ([], [t0, t1, t2])
  | b0 :: b1 :: b2 :: b3 :: r => (getblock32 b0 b1 b2 b3 :: (blocks r).1, (blocks r).2)

def tailMix (h1 : UInt32) : List UInt8 → UInt32
  | [t0, t1, t2] => h1 ^^^ mixK ((((0 : UInt32) ^^^ (t2.toUInt32 <<< 16)) ^^^ (t1.toUInt32 <<< 8)) ^^^ t0.toUInt32)
  | [t0, t1] => h1 ^^^ mixK (((0 : UInt32) ^^^ (t1.toUInt32 <<< 8)) ^^^ t0.toUInt32)
  | [t0] => h1 ^^^ mixK ((0 : UInt32) ^^^ t0.toUInt32)
  | [] => h1
  | _ :: _ :: _ :: _ :: _ => h1

def MurmurHash3_x86_32 (key : List UInt8) (seed : UInt32) : UInt32 :=
  let h1 := (blocks key).1.foldl mixH seed
  let tail := (blocks key).2
  fmix32 (tailMix h1 tail ^^^ UInt32.ofNat key.length)

end MurmurSpec
