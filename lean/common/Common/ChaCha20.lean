namespace ChaCha20

def rotl32 (x : UInt32) (n : UInt32) : UInt32 :=
  (x <<< n) ||| (x >>> (32 - n))

def readLE32 (b : ByteArray) (off : Nat) : UInt32 :=
  (b.data.getD off 0).toUInt32 |||
  ((b.data.getD (off + 1) 0).toUInt32 <<< 8) |||
  ((b.data.getD (off + 2) 0).toUInt32 <<< 16) |||
  ((b.data.getD (off + 3) 0).toUInt32 <<< 24)

def pushLE32 (b : ByteArray) (x : UInt32) : ByteArray :=
  (((b.push x.toUInt8).push (x >>> 8).toUInt8).push (x >>> 16).toUInt8).push (x >>> 24).toUInt8

def pushLE64 (b : ByteArray) (x : UInt64) : ByteArray :=
  pushLE32 (pushLE32 b x.toUInt32) (x >>> 32).toUInt32

def quarterRound (a b c d : UInt32) : UInt32 × UInt32 × UInt32 × UInt32 :=
  let a1 := a + b
  let d1 := rotl32 (d ^^^ a1) 16
  let c1 := c + d1
  let b1 := rotl32 (b ^^^ c1) 12
  let a2 := a1 + b1
  let d2 := rotl32 (d1 ^^^ a2) 8
  let c2 := c1 + d2
  let b2 := rotl32 (b1 ^^^ c2) 7
  (a2, b2, c2, d2)

def chacha20DoubleRound (s : Array UInt32) : Array UInt32 :=
  let (x0, x4, x8, x12) := quarterRound (s.getD 0 0) (s.getD 4 0) (s.getD 8 0) (s.getD 12 0)
  let (x1, x5, x9, x13) := quarterRound (s.getD 1 0) (s.getD 5 0) (s.getD 9 0) (s.getD 13 0)
  let (x2, x6, x10, x14) := quarterRound (s.getD 2 0) (s.getD 6 0) (s.getD 10 0) (s.getD 14 0)
  let (x3, x7, x11, x15) := quarterRound (s.getD 3 0) (s.getD 7 0) (s.getD 11 0) (s.getD 15 0)
  let (y0, y5, y10, y15) := quarterRound x0 x5 x10 x15
  let (y1, y6, y11, y12) := quarterRound x1 x6 x11 x12
  let (y2, y7, y8, y13) := quarterRound x2 x7 x8 x13
  let (y3, y4, y9, y14) := quarterRound x3 x4 x9 x14
  #[y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13, y14, y15]

def chacha20BlockWords (key : ByteArray) (nonceFirst : UInt32) (nonceSecond : UInt64) (blockCounter : UInt32) : Array UInt32 := Id.run do
  let init : Array UInt32 := #[
    0x61707865, 0x3320646e, 0x79622d32, 0x6b206574,
    readLE32 key 0, readLE32 key 4, readLE32 key 8, readLE32 key 12,
    readLE32 key 16, readLE32 key 20, readLE32 key 24, readLE32 key 28,
    blockCounter, nonceFirst, nonceSecond.toUInt32, (nonceSecond >>> 32).toUInt32
  ]
  let mut st := init
  for _ in [0:10] do
    st := chacha20DoubleRound st
  let mut out : Array UInt32 := Array.mkEmpty 16
  for i in [0:16] do
    out := out.push (st.getD i 0 + init.getD i 0)
  return out

def chacha20Block (key : ByteArray) (nonceFirst : UInt32) (nonceSecond : UInt64) (blockCounter : UInt32) : ByteArray :=
  let w := chacha20BlockWords key nonceFirst nonceSecond blockCounter
  let b0 := pushLE32 (pushLE32 (pushLE32 (pushLE32 ByteArray.empty (w.getD 0 0)) (w.getD 1 0)) (w.getD 2 0)) (w.getD 3 0)
  let b1 := pushLE32 (pushLE32 (pushLE32 (pushLE32 b0 (w.getD 4 0)) (w.getD 5 0)) (w.getD 6 0)) (w.getD 7 0)
  let b2 := pushLE32 (pushLE32 (pushLE32 (pushLE32 b1 (w.getD 8 0)) (w.getD 9 0)) (w.getD 10 0)) (w.getD 11 0)
  pushLE32 (pushLE32 (pushLE32 (pushLE32 b2 (w.getD 12 0)) (w.getD 13 0)) (w.getD 14 0)) (w.getD 15 0)

def chacha20KeystreamFrom (key : ByteArray) (nonceFirst : UInt32) (nonceSecond : UInt64) (startBlock : UInt32) (startByte len : Nat) : ByteArray := Id.run do
  let mut out := ByteArray.emptyWithCapacity len
  let mut curBlk : Nat := (startByte / 64) + 1
  let mut blk := ByteArray.empty
  for i in [0:len] do
    let pos := startByte + i
    let blkIdx := pos / 64
    if blkIdx != curBlk then
      curBlk := blkIdx
      let sum64 : UInt64 := startBlock.toUInt64 + UInt64.ofNat blkIdx
      let bc : UInt32 := sum64.toUInt32
      let nf : UInt32 := nonceFirst + (sum64 >>> 32).toUInt32
      blk := chacha20Block key nf nonceSecond bc
    out := out.push (blk.data.getD (pos % 64) 0)
  return out

def keystream384 (keyBytes : List UInt8) : List UInt8 :=
  (chacha20KeystreamFrom (ByteArray.mk keyBytes.toArray) 0 0 0 0 384).data.toList

def xorBytesAux (a b : ByteArray) (i : Nat) (acc : ByteArray) : ByteArray :=
  if h : i < a.size then
    let xb := if hb : i < b.size then b[i] else 0
    xorBytesAux a b (i + 1) (acc.push (a[i] ^^^ xb))
  else
    acc
termination_by a.size - i

def xorBytes (a b : ByteArray) : ByteArray :=
  xorBytesAux a b 0 ByteArray.empty

def chacha20CryptFrom (key : ByteArray) (nonceFirst : UInt32) (nonceSecond : UInt64) (startBlock : UInt32) (startByte : Nat) (msg : ByteArray) : ByteArray :=
  let ks := chacha20KeystreamFrom key nonceFirst nonceSecond startBlock startByte msg.size
  xorBytes msg ks

def chacha20Crypt (key : ByteArray) (nonceFirst : UInt32) (nonceSecond : UInt64) (startBlock : UInt32) (msg : ByteArray) : ByteArray :=
  chacha20CryptFrom key nonceFirst nonceSecond startBlock 0 msg

structure FSChaCha20State where
  key : ByteArray
  rekeyInterval : Nat
  chunkCounter : Nat
  rekeyCounter : UInt64
  bytePos : Nat
  deriving BEq

def FSChaCha20State.init (key : ByteArray) (rekeyInterval : Nat) : FSChaCha20State :=
  { key := key
    rekeyInterval := rekeyInterval
    chunkCounter := 0
    rekeyCounter := 0
    bytePos := 0 }

def FSChaCha20State.advance (st : FSChaCha20State) (len : Nat) : FSChaCha20State :=
  let bytePos' := st.bytePos + len
  let cc' := st.chunkCounter + 1
  if cc' == st.rekeyInterval then
    let newKey := chacha20KeystreamFrom st.key 0 st.rekeyCounter 0 bytePos' 32
    { key := newKey
      rekeyInterval := st.rekeyInterval
      chunkCounter := 0
      rekeyCounter := st.rekeyCounter + 1
      bytePos := 0 }
  else
    { st with chunkCounter := cc', bytePos := bytePos' }

def FSChaCha20State.crypt (st : FSChaCha20State) (msg : ByteArray) : ByteArray × FSChaCha20State :=
  let out := chacha20CryptFrom st.key 0 st.rekeyCounter 0 st.bytePos msg
  (out, st.advance msg.size)

theorem pushLE32_size (b : ByteArray) (x : UInt32) :
    (pushLE32 b x).size = b.size + 4 := by
  simp [pushLE32, ByteArray.size_push]

theorem pushLE64_size (b : ByteArray) (x : UInt64) :
    (pushLE64 b x).size = b.size + 8 := by
  simp [pushLE64, pushLE32_size]

theorem chacha20Block_size (key : ByteArray) (nf : UInt32) (ns : UInt64) (bc : UInt32) :
    (chacha20Block key nf ns bc).size = 64 := by
  simp [chacha20Block, pushLE32_size]

theorem xorBytesAux_size (a b : ByteArray) :
    ∀ n i acc, a.size - i = n →
      (xorBytesAux a b i acc).size = acc.size + (a.size - i) := by
  intro n
  refine Nat.strongRecOn n ?_
  intro n ih i acc hn
  rw [xorBytesAux.eq_def]
  split
  · rename_i hlt
    have hrec := ih (a.size - (i + 1)) (by omega) (i + 1) (acc.push (a[i] ^^^ if hb : i < b.size then b[i] else 0)) rfl
    rw [hrec, ByteArray.size_push]
    omega
  · rename_i hge
    omega

theorem xorBytes_size (a b : ByteArray) : (xorBytes a b).size = a.size := by
  unfold xorBytes
  have h := xorBytesAux_size a b a.size 0 ByteArray.empty (by omega)
  simp only [ByteArray.size_empty, Nat.zero_add, Nat.sub_zero] at h
  exact h

theorem byteArray_getElem_push_lt (a : ByteArray) (v : UInt8) (i : Nat) (hi : i < a.size) :
    (a.push v)[i]'(by rw [ByteArray.size_push]; omega) = a[i] := by
  cases a with | mk d =>
  exact Array.getElem_push_lt hi

theorem byteArray_getElem_push_eq (a : ByteArray) (v : UInt8) :
    (a.push v)[a.size]'(by rw [ByteArray.size_push]; omega) = v := by
  cases a with | mk d =>
  exact Array.getElem_push_eq

theorem xorBytesAux_get (a b : ByteArray) :
    ∀ n i acc, a.size - i = n →
      (∀ j (hj : j < acc.size), j < i → acc[j] = a[j]! ^^^ b[j]!) →
      acc.size = i →
      ∀ k (hk : k < (xorBytesAux a b i acc).size),
        (xorBytesAux a b i acc)[k] = a[k]! ^^^ b[k]! := by
  intro n
  refine Nat.strongRecOn n ?_
  intro n ih i acc hn hprev hsz k hk
  generalize hres : xorBytesAux a b i acc = res at hk ⊢
  rw [xorBytesAux.eq_def] at hres
  split at hres
  · rename_i hlt
    subst hres
    let bv := if hb : i < b.size then b[i] else 0
    have hbv : bv = b[i]! := by
      dsimp only [bv]
      split
      · rename_i hb; simp [getElem!_pos, hb]
      · rename_i hnb; simp [getElem!_neg, hnb]; rfl
    have hprev' : ∀ j (hj : j < (acc.push (a[i] ^^^ bv)).size), j < i + 1 →
        (acc.push (a[i] ^^^ bv))[j] = a[j]! ^^^ b[j]! := by
      intro j hj hji
      rw [ByteArray.size_push] at hj
      by_cases hje : j < acc.size
      · rw [byteArray_getElem_push_lt acc (a[i] ^^^ bv) j hje]
        exact hprev j hje (by omega)
      · have heq : j = acc.size := by omega
        subst heq
        rw [byteArray_getElem_push_eq]
        have heqi : acc.size = i := hsz
        subst heqi
        rw [hbv]
        simp [getElem!_pos, hlt]
    exact ih (a.size - (i + 1)) (by omega) (i + 1) (acc.push (a[i] ^^^ bv)) rfl hprev'
      (by rw [ByteArray.size_push]; omega) k hk
  · rename_i hge
    subst hres
    exact hprev k hk (by omega)

theorem xorBytes_get (a b : ByteArray) (k : Nat) (hk : k < a.size) :
    (xorBytes a b)[k]'(by rw [xorBytes_size]; exact hk) = a[k]! ^^^ b[k]! := by
  unfold xorBytes
  exact xorBytesAux_get a b a.size 0 ByteArray.empty (by omega) (fun _ hj _ => by simp at hj) rfl k
    (by rw [xorBytesAux_size a b a.size 0 ByteArray.empty (by omega)]; simp; exact hk)

theorem uint8_xor_involutive (x y : UInt8) : (x ^^^ y) ^^^ y = x := by
  have h : x.toBitVec ^^^ y.toBitVec ^^^ y.toBitVec = x.toBitVec := by
    rw [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]
  exact UInt8.toBitVec_inj.mp h

theorem byteArray_ext {a b : ByteArray} (hsz : a.size = b.size)
    (hget : ∀ i (hi : i < a.size), a[i] = b[i]'(by omega)) : a = b := by
  cases a with | mk da =>
  cases b with | mk db =>
  congr 1
  apply Array.ext
  · exact hsz
  · intro i hi1 hi2
    exact hget i hi1

theorem xorBytes_involutive (a b : ByteArray) : xorBytes (xorBytes a b) b = a := by
  refine byteArray_ext (by rw [xorBytes_size, xorBytes_size]) (fun i hi => ?_)
  have hi' : i < a.size := by rw [xorBytes_size, xorBytes_size] at hi; exact hi
  have h1 := xorBytes_get (xorBytes a b) b i (by rw [xorBytes_size]; exact hi')
  have h2 := xorBytes_get a b i hi'
  rw [h1]
  have hbang : (xorBytes a b)[i]! = (xorBytes a b)[i]'(by rw [xorBytes_size]; exact hi') :=
    getElem!_pos (xorBytes a b) i (by rw [xorBytes_size]; exact hi')
  rw [hbang, h2]
  have hab : a[i]! = a[i] := getElem!_pos a i hi'
  rw [hab, uint8_xor_involutive]

theorem chacha20CryptFrom_size (key : ByteArray) (nf : UInt32) (ns : UInt64) (bc : UInt32) (pos : Nat) (msg : ByteArray) :
    (chacha20CryptFrom key nf ns bc pos msg).size = msg.size :=
  xorBytes_size msg _

theorem chacha20Crypt_size (key : ByteArray) (nf : UInt32) (ns : UInt64) (bc : UInt32) (msg : ByteArray) :
    (chacha20Crypt key nf ns bc msg).size = msg.size :=
  xorBytes_size msg _

theorem chacha20CryptFrom_involutive (key : ByteArray) (nf : UInt32) (ns : UInt64) (bc : UInt32) (pos : Nat) (msg : ByteArray) :
    chacha20CryptFrom key nf ns bc pos (chacha20CryptFrom key nf ns bc pos msg) = msg := by
  unfold chacha20CryptFrom
  rw [xorBytes_size]
  exact xorBytes_involutive msg _

theorem chacha20Crypt_involutive (key : ByteArray) (nf : UInt32) (ns : UInt64) (bc : UInt32) (msg : ByteArray) :
    chacha20Crypt key nf ns bc (chacha20Crypt key nf ns bc msg) = msg :=
  chacha20CryptFrom_involutive key nf ns bc 0 msg

theorem fsChaCha20_crypt_size (st : FSChaCha20State) (msg : ByteArray) :
    (st.crypt msg).1.size = msg.size := by
  unfold FSChaCha20State.crypt
  exact xorBytes_size msg _

theorem fsChaCha20_crypt_involution (st : FSChaCha20State) (msg : ByteArray) :
    let (ct, st1) := st.crypt msg
    let (pt, st2) := st.crypt ct
    pt = msg ∧ st1 = st2 := by
  dsimp only [FSChaCha20State.crypt]
  refine ⟨chacha20CryptFrom_involutive st.key 0 st.rekeyCounter 0 st.bytePos msg, ?_⟩
  rw [chacha20CryptFrom_size]

end ChaCha20
