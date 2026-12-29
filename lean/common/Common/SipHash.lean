import Common.Bytes

namespace Common.SipHash

open Bytes

def rotl64 (x : UInt64) (n : UInt64) : UInt64 :=
  (x <<< n) ||| (x >>> (64 - n))

def getUint64LE (u : List UInt8) (pos : Nat) : UInt64 :=
  le64 ((u.drop (pos * 8)).take 8)

structure SipHashState where
  m_v0 : UInt64
  m_v1 : UInt64
  m_v2 : UInt64
  m_v3 : UInt64
  deriving DecidableEq, Repr

def C0 : UInt64 := 0x736f6d6570736575
def C1 : UInt64 := 0x646f72616e646f6d
def C2 : UInt64 := 0x6c7967656e657261
def C3 : UInt64 := 0x7465646279746573
def FINALIZER : UInt64 := 0xFF
def FINALIZER_UNPADDED : UInt64 := 0x6465646461706e75

def sipRound (s : SipHashState) : SipHashState :=
  let m_v0 := s.m_v0 + s.m_v1
  let m_v1 := rotl64 s.m_v1 13
  let m_v1 := m_v1 ^^^ m_v0
  let m_v0 := rotl64 m_v0 32
  let m_v2 := s.m_v2 + s.m_v3
  let m_v3 := rotl64 s.m_v3 16
  let m_v3 := m_v3 ^^^ m_v2
  let m_v0 := m_v0 + m_v3
  let m_v3 := rotl64 m_v3 21
  let m_v3 := m_v3 ^^^ m_v0
  let m_v2 := m_v2 + m_v1
  let m_v1 := rotl64 m_v1 17
  let m_v1 := m_v1 ^^^ m_v2
  let m_v2 := rotl64 m_v2 32
  ⟨m_v0, m_v1, m_v2, m_v3⟩

def rounds : Nat → SipHashState → SipHashState
  | 0, s => s
  | n + 1, s => rounds n (sipRound s)

def SipHashState.new (k0 k1 : UInt64) : SipHashState :=
  ⟨C0 ^^^ k0, C1 ^^^ k1, C2 ^^^ k0, C3 ^^^ k1⟩

def compress1 (s : SipHashState) (data : UInt64) : SipHashState :=
  let s := { s with m_v3 := s.m_v3 ^^^ data }
  let s := sipRound s
  { s with m_v0 := s.m_v0 ^^^ data }

def compress1Jumbo (s : SipHashState) (data : List UInt8) : SipHashState :=
  let d0 := getUint64LE data 0
  let d1 := getUint64LE data 1
  let d2 := getUint64LE data 2
  let d3 := getUint64LE data 3
  let s := { s with m_v3 := s.m_v3 ^^^ d0 }
  let s := { s with m_v0 := s.m_v0 ^^^ d1 }
  let s := { s with m_v1 := s.m_v1 ^^^ d2 }
  let s := { s with m_v2 := s.m_v2 ^^^ d3 }
  let s := sipRound s
  let s := { s with m_v0 := s.m_v0 ^^^ d0 }
  let s := { s with m_v1 := s.m_v1 ^^^ d1 }
  let s := { s with m_v2 := s.m_v2 ^^^ d2 }
  { s with m_v3 := s.m_v3 ^^^ d3 }

def compress2 (s : SipHashState) (data : UInt64) : SipHashState :=
  let s := { s with m_v3 := s.m_v3 ^^^ data }
  let s := sipRound s
  let s := sipRound s
  { s with m_v0 := s.m_v0 ^^^ data }

def finalize4 (s : SipHashState) : UInt64 :=
  let s := { s with m_v2 := s.m_v2 ^^^ FINALIZER }
  let s := sipRound s
  let s := sipRound s
  let s := sipRound s
  let s := sipRound s
  s.m_v0 ^^^ s.m_v1 ^^^ s.m_v2 ^^^ s.m_v3

def finalize3U (s : SipHashState) : UInt64 :=
  let s := { s with m_v2 := s.m_v2 ^^^ FINALIZER_UNPADDED }
  let s := sipRound s
  let s := sipRound s
  let s := sipRound s
  s.m_v0 ^^^ s.m_v1 ^^^ s.m_v2 ^^^ s.m_v3

structure CSipHasher where
  m_state : SipHashState
  m_tmp : UInt64
  m_count : UInt8
  deriving DecidableEq, Repr

def CSipHasher.new (k0 k1 : UInt64) : CSipHasher :=
  ⟨SipHashState.new k0 k1, 0, 0⟩

def CSipHasher.writeU64 (h : CSipHasher) (data : UInt64) : Option CSipHasher :=
  if h.m_count % 8 = 0 then some ⟨compress2 h.m_state data, h.m_tmp, h.m_count + 8⟩ else none

def writeLoop : SipHashState → UInt64 → UInt8 → List UInt8 → SipHashState × UInt64 × UInt8
  | state, t, c, [] => (state, t, c)
  | state, t, c, b :: data =>
    let t := t ||| (b.toUInt64 <<< (8 * (c % 8)).toUInt64)
    let c := c + 1
    if c &&& 7 = 0 then writeLoop (compress2 state t) 0 c data else writeLoop state t c data

def CSipHasher.write (h : CSipHasher) (data : List UInt8) : CSipHasher :=
  let (state, t, c) := writeLoop h.m_state h.m_tmp h.m_count data
  ⟨state, t, c⟩

def CSipHasher.finalize (h : CSipHasher) : UInt64 :=
  finalize4 (compress2 h.m_state (h.m_tmp ||| (h.m_count.toUInt64 <<< 56)))

structure SipHasher13UJ where
  m_state : SipHashState
  deriving DecidableEq, Repr

def SipHasher13UJ.new (k0 k1 : UInt64) : SipHasher13UJ :=
  ⟨SipHashState.new k0 k1⟩

def SipHasher13UJ.write (h : SipHasher13UJ) (data : UInt64) : SipHasher13UJ :=
  ⟨compress1 h.m_state data⟩

def SipHasher13UJ.writeJumbo (h : SipHasher13UJ) (hash : List UInt8) : SipHasher13UJ :=
  ⟨compress1Jumbo h.m_state hash⟩

def SipHasher13UJ.finalize (h : SipHasher13UJ) : UInt64 :=
  finalize3U h.m_state

def SipHasher13UJ.hash (h : SipHasher13UJ) (val : List UInt8) : UInt64 :=
  finalize3U (compress1Jumbo h.m_state val)

def SipHasher13UJ.hashExtra (h : SipHasher13UJ) (val : List UInt8) (extra : UInt64) : UInt64 :=
  finalize3U (compress1 (compress1Jumbo h.m_state val) extra)

structure PresaltedSipHasher where
  m_state : SipHashState
  deriving DecidableEq, Repr

def PresaltedSipHasher.new (k0 k1 : UInt64) : PresaltedSipHasher :=
  ⟨SipHashState.new k0 k1⟩

def PresaltedSipHasher.call (h : PresaltedSipHasher) (val : List UInt8) : UInt64 :=
  finalize4 (compress2 (compress2 (compress2 (compress2 (compress2 h.m_state (getUint64LE val 0))
    (getUint64LE val 1)) (getUint64LE val 2)) (getUint64LE val 3)) ((32 : UInt64) <<< 56))

def PresaltedSipHasher.callExtra (h : PresaltedSipHasher) (val : List UInt8) (extra : UInt32) : UInt64 :=
  finalize4 (compress2 (compress2 (compress2 (compress2 (compress2 h.m_state (getUint64LE val 0))
    (getUint64LE val 1)) (getUint64LE val 2)) (getUint64LE val 3)) (((36 : UInt64) <<< 56) ||| extra.toUInt64))

def presaltedSipHash24 (k0 k1 : UInt64) (val : List UInt8) : UInt64 :=
  (PresaltedSipHasher.new k0 k1).call val

def initStateFromKeyBytes (k : List UInt8) : SipHashState :=
  SipHashState.new (le64 (k.take 8)) (le64 ((k.drop 8).take 8))

def msgBlockWords : Nat → List UInt8 → List UInt64
  | 0, _ => []
  | n + 1, m => le64 (m.take 8) :: msgBlockWords n (m.drop 8)

def lastBlockWord (m : List UInt8) : List UInt8 :=
  m.drop (8 * (m.length / 8)) ++ List.replicate (7 - m.length % 8) 0 ++ [UInt8.ofNat m.length]

def msgWords (m : List UInt8) : List UInt64 :=
  msgBlockWords (m.length / 8) m ++ [le64 (lastBlockWord m)]

def compressRounds (c : Nat) (s : SipHashState) (mi : UInt64) : SipHashState :=
  let s := rounds c { s with m_v3 := s.m_v3 ^^^ mi }
  { s with m_v0 := s.m_v0 ^^^ mi }

def finishRounds (d : Nat) (s : SipHashState) : UInt64 :=
  let s := rounds d { s with m_v2 := s.m_v2 ^^^ FINALIZER }
  s.m_v0 ^^^ s.m_v1 ^^^ s.m_v2 ^^^ s.m_v3

def siphash (c d : Nat) (k m : List UInt8) : UInt64 :=
  finishRounds d ((msgWords m).foldl (compressRounds c) (initStateFromKeyBytes k))

def siphash24 (k m : List UInt8) : UInt64 :=
  siphash 2 4 k m

theorem compressRounds_two (s : SipHashState) (mi : UInt64) :
    compressRounds 2 s mi = compress2 s mi := rfl

theorem finishRounds_four (s : SipHashState) :
    finishRounds 4 s = finalize4 s := rfl

def rotr64 (x : UInt64) (n : UInt64) : UInt64 :=
  (x >>> n) ||| (x <<< (64 - n))

def sipRoundInv (s : SipHashState) : SipHashState :=
  let m_v2 := rotr64 s.m_v2 32
  let m_v1 := s.m_v1 ^^^ m_v2
  let m_v1 := rotr64 m_v1 17
  let m_v2 := m_v2 - m_v1
  let m_v3 := s.m_v3 ^^^ s.m_v0
  let m_v3 := rotr64 m_v3 21
  let m_v0 := s.m_v0 - m_v3
  let m_v3 := m_v3 ^^^ m_v2
  let m_v3 := rotr64 m_v3 16
  let m_v2 := m_v2 - m_v3
  let m_v0 := rotr64 m_v0 32
  let m_v1 := m_v1 ^^^ m_v0
  let m_v1 := rotr64 m_v1 13
  let m_v0 := m_v0 - m_v1
  ⟨m_v0, m_v1, m_v2, m_v3⟩

def finishRoundsWith (fin : UInt64) (d : Nat) (s : SipHashState) : UInt64 :=
  let s := rounds d { s with m_v2 := s.m_v2 ^^^ fin }
  s.m_v0 ^^^ s.m_v1 ^^^ s.m_v2 ^^^ s.m_v3

theorem rotr64_rotl64 (x n : UInt64) (h1 : 0 < n.toNat) (h2 : n.toNat < 64) : rotr64 (rotl64 x n) n = x := by
  apply UInt64.toBitVec_inj.mp
  simp only [rotl64, rotr64, UInt64.toBitVec_or, UInt64.toBitVec_shiftLeft, UInt64.toBitVec_shiftRight, UInt64.toBitVec_sub]
  ext i hi
  simp [BitVec.getElem_or, BitVec.getElem_shiftLeft, BitVec.getElem_ushiftRight]
  have e1 : (18446744073709551616 - n.toNat) % 64 = 64 - n.toNat := by omega
  have e2 : n.toNat % 64 = n.toNat := Nat.mod_eq_of_lt h2
  simp only [e1, e2]
  by_cases hc : n.toNat + i < 64
  · have hg : 64 ≤ 64 - n.toNat + (n.toNat + i) := by omega
    have hd : ¬ (n.toNat + i < n.toNat) := by omega
    have hg2 : i < 64 - n.toNat := by omega
    simp [hc, hd, hg2, BitVec.getLsbD_of_ge _ _ hg, BitVec.getLsbD_eq_getElem hi]
  · have hn : ¬ i < 64 - n.toNat := by omega
    have hg : 64 ≤ 64 - n.toNat + (n.toNat + i) := by omega
    have hm : i - (64 - n.toNat) < n.toNat := by omega
    have hl : 64 - n.toNat + (i - (64 - n.toNat)) = i := by omega
    simp [hc, hn, hm, hl, BitVec.getLsbD_of_ge _ _ hg, BitVec.getLsbD_eq_getElem hi]

theorem xor_xor_cancel_right (a b : UInt64) : (a ^^^ b) ^^^ b = a := by
  rw [UInt64.xor_assoc, UInt64.xor_self, UInt64.xor_zero]

theorem sipRoundInv_sipRound (s : SipHashState) : sipRoundInv (sipRound s) = s := by
  obtain ⟨a, b, c, d⟩ := s
  have r : ∀ x k : UInt64, 0 < k.toNat → k.toNat < 64 → rotr64 (rotl64 x k) k = x := rotr64_rotl64
  simp only [sipRound, sipRoundInv, SipHashState.mk.injEq]
  simp only [r _ 32 (by decide) (by decide), r _ 17 (by decide) (by decide), r _ 21 (by decide) (by decide),
    r _ 16 (by decide) (by decide), r _ 13 (by decide) (by decide), xor_xor_cancel_right, UInt64.add_sub_cancel]
  exact ⟨trivial, trivial, trivial, trivial⟩

theorem sipRound_injective (s t : SipHashState) (h : sipRound s = sipRound t) : s = t := by
  rw [← sipRoundInv_sipRound s, h, sipRoundInv_sipRound]

theorem finishRounds_eq_with (d : Nat) (s : SipHashState) :
    finishRounds d s = finishRoundsWith FINALIZER d s := rfl

theorem finalize3U_eq_with (s : SipHashState) :
    finalize3U s = finishRoundsWith FINALIZER_UNPADDED 3 s := rfl

theorem rotl64_rotr64 (x n : UInt64) (h1 : 0 < n.toNat) (h2 : n.toNat < 64) : rotl64 (rotr64 x n) n = x := by
  apply UInt64.toBitVec_inj.mp
  simp only [rotl64, rotr64, UInt64.toBitVec_or, UInt64.toBitVec_shiftLeft, UInt64.toBitVec_shiftRight, UInt64.toBitVec_sub]
  ext i hi
  simp [BitVec.getElem_or, BitVec.getElem_shiftLeft, BitVec.getElem_ushiftRight]
  have e1 : (18446744073709551616 - n.toNat) % 64 = 64 - n.toNat := by omega
  have e2 : n.toNat % 64 = n.toNat := Nat.mod_eq_of_lt h2
  simp only [e1, e2]
  by_cases hc : i < n.toNat
  · have hg : 64 ≤ n.toNat + (64 - n.toNat + i) := by omega
    have hd : ¬ (64 - n.toNat + i < 64 - n.toNat) := by omega
    have hl : 64 - n.toNat + i < 64 := by omega
    simp [hc, hd, hl, BitVec.getLsbD_of_ge _ _ hg, BitVec.getLsbD_eq_getElem hi]
  · have hn : ¬ (64 - n.toNat + i < 64) := by omega
    have hm : n.toNat + (i - n.toNat) = i := by omega
    have hg : 64 ≤ n.toNat + (64 - n.toNat + i) := by omega
    have hlt : i - n.toNat < 64 - n.toNat := by omega
    simp [hc, hn, hm, hlt, BitVec.getLsbD_of_ge _ _ hg, BitVec.getLsbD_eq_getElem hi]

theorem sipRound_sipRoundInv (s : SipHashState) : sipRound (sipRoundInv s) = s := by
  obtain ⟨a, b, c, d⟩ := s
  have r : ∀ x k : UInt64, 0 < k.toNat → k.toNat < 64 → rotl64 (rotr64 x k) k = x := rotl64_rotr64
  simp only [sipRound, sipRoundInv, SipHashState.mk.injEq]
  simp only [UInt64.sub_add_cancel, r _ 13 (by decide) (by decide), xor_xor_cancel_right,
    r _ 32 (by decide) (by decide), r _ 16 (by decide) (by decide), r _ 21 (by decide) (by decide),
    r _ 17 (by decide) (by decide)]
  exact ⟨trivial, trivial, trivial, trivial⟩

def roundsInv : Nat → SipHashState → SipHashState
  | 0, s => s
  | n + 1, s => roundsInv n (sipRoundInv s)

theorem rounds_add (a b : Nat) (s : SipHashState) :
    rounds (a + b) s = rounds b (rounds a s) := by
  induction a generalizing s with
  | zero => simp [rounds]
  | succ k ih =>
    rw [Nat.succ_add, rounds, rounds, ih]

theorem roundsInv_add (a b : Nat) (s : SipHashState) :
    roundsInv (a + b) s = roundsInv b (roundsInv a s) := by
  induction a generalizing s with
  | zero => simp [roundsInv]
  | succ k ih =>
    rw [Nat.succ_add, roundsInv, roundsInv, ih]

theorem roundsInv_rounds (n : Nat) (s : SipHashState) : roundsInv n (rounds n s) = s := by
  induction n generalizing s with
  | zero => rfl
  | succ k ih =>
    rw [rounds, show k + 1 = k + 1 from rfl, roundsInv_add k 1, ih, roundsInv, roundsInv, sipRoundInv_sipRound]

theorem rounds_roundsInv (n : Nat) (s : SipHashState) : rounds n (roundsInv n s) = s := by
  induction n generalizing s with
  | zero => rfl
  | succ k ih =>
    rw [roundsInv, rounds_add k 1, ih, rounds, rounds, sipRound_sipRoundInv]

theorem rounds_injective (n : Nat) (s t : SipHashState) (h : rounds n s = rounds n t) : s = t := by
  rw [← roundsInv_rounds n s, h, roundsInv_rounds n t]

def compress1Inv (s : SipHashState) (data : UInt64) : SipHashState :=
  let s := { s with m_v0 := s.m_v0 ^^^ data }
  let s := sipRoundInv s
  { s with m_v3 := s.m_v3 ^^^ data }

private theorem sipHashState_eta (t : SipHashState) :
    SipHashState.mk t.m_v0 t.m_v1 t.m_v2 t.m_v3 = t := by
  cases t; rfl

theorem compress1Inv_compress1 (s : SipHashState) (data : UInt64) :
    compress1Inv (compress1 s data) data = s := by
  obtain ⟨v0, v1, v2, v3⟩ := s
  simp only [compress1, compress1Inv, xor_xor_cancel_right, sipHashState_eta, sipRoundInv_sipRound]

theorem compress1_compress1Inv (s : SipHashState) (data : UInt64) :
    compress1 (compress1Inv s data) data = s := by
  obtain ⟨v0, v1, v2, v3⟩ := s
  simp only [compress1, compress1Inv, xor_xor_cancel_right, sipHashState_eta, sipRound_sipRoundInv]

theorem compress1_injective (data : UInt64) (s t : SipHashState)
    (h : compress1 s data = compress1 t data) : s = t := by
  rw [← compress1Inv_compress1 s data, h, compress1Inv_compress1 t data]

theorem compress1_zero_eq_sipRound (s : SipHashState) :
    compress1 s 0 = sipRound s := by
  obtain ⟨v0, v1, v2, v3⟩ := s
  simp only [compress1, UInt64.xor_zero]

def compress1JumboInv (s : SipHashState) (data : List UInt8) : SipHashState :=
  let d0 := getUint64LE data 0
  let d1 := getUint64LE data 1
  let d2 := getUint64LE data 2
  let d3 := getUint64LE data 3
  let s := { s with m_v3 := s.m_v3 ^^^ d3 }
  let s := { s with m_v2 := s.m_v2 ^^^ d2 }
  let s := { s with m_v1 := s.m_v1 ^^^ d1 }
  let s := { s with m_v0 := s.m_v0 ^^^ d0 }
  let s := sipRoundInv s
  let s := { s with m_v2 := s.m_v2 ^^^ d3 }
  let s := { s with m_v1 := s.m_v1 ^^^ d2 }
  let s := { s with m_v0 := s.m_v0 ^^^ d1 }
  { s with m_v3 := s.m_v3 ^^^ d0 }

theorem compress1JumboInv_compress1Jumbo (s : SipHashState) (data : List UInt8) :
    compress1JumboInv (compress1Jumbo s data) data = s := by
  obtain ⟨v0, v1, v2, v3⟩ := s
  simp only [compress1Jumbo, compress1JumboInv, xor_xor_cancel_right, sipHashState_eta, sipRoundInv_sipRound]

theorem compress1Jumbo_compress1JumboInv (s : SipHashState) (data : List UInt8) :
    compress1Jumbo (compress1JumboInv s data) data = s := by
  obtain ⟨v0, v1, v2, v3⟩ := s
  simp only [compress1Jumbo, compress1JumboInv, xor_xor_cancel_right, sipHashState_eta, sipRound_sipRoundInv]

theorem compress1Jumbo_injective (data : List UInt8) (s t : SipHashState)
    (h : compress1Jumbo s data = compress1Jumbo t data) : s = t := by
  rw [← compress1JumboInv_compress1Jumbo s data, h, compress1JumboInv_compress1Jumbo t data]

private theorem drop_take_of_take32 (a b : List UInt8) (pos : Nat) (hpos : pos ≤ 3)
    (ht : a.take 32 = b.take 32) :
    (a.drop (pos * 8)).take 8 = (b.drop (pos * 8)).take 8 := by
  have h1 : ∀ u : List UInt8, (u.drop (pos * 8)).take 8 = ((u.take 32).drop (pos * 8)).take 8 := by
    intro u
    rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega)]
  rw [h1 a, h1 b, ht]

theorem compress1Jumbo_take32 (s : SipHashState) (a b : List UInt8)
    (ht : a.take 32 = b.take 32) :
    compress1Jumbo s a = compress1Jumbo s b := by
  unfold compress1Jumbo getUint64LE
  rw [drop_take_of_take32 a b 0 (by omega) ht,
      drop_take_of_take32 a b 1 (by omega) ht,
      drop_take_of_take32 a b 2 (by omega) ht,
      drop_take_of_take32 a b 3 (by omega) ht]

theorem compress1Jumbo_zero_eq_sipRound (s : SipHashState) :
    compress1Jumbo s (List.replicate 32 0) = sipRound s := by
  have gz : ∀ i, getUint64LE (List.replicate 32 0) i = 0 := by
    intro i
    unfold getUint64LE le64
    rw [List.drop_replicate, List.take_replicate, leNat_replicate_zero]
    rfl
  obtain ⟨v0, v1, v2, v3⟩ := s
  simp only [compress1Jumbo, gz, UInt64.xor_zero]

theorem compress1Jumbo_words (s : SipHashState) (d0 d1 d2 d3 : UInt64) :
    compress1Jumbo s (le64bytes d0 ++ le64bytes d1 ++ le64bytes d2 ++ le64bytes d3) =
    let t := sipRound ⟨s.m_v0 ^^^ d1, s.m_v1 ^^^ d2, s.m_v2 ^^^ d3, s.m_v3 ^^^ d0⟩
    ⟨t.m_v0 ^^^ d0, t.m_v1 ^^^ d1, t.m_v2 ^^^ d2, t.m_v3 ^^^ d3⟩ := by
  have hl : ∀ x : UInt64, (le64bytes x).length = 8 := fun _ => rfl
  have g0 : getUint64LE (le64bytes d0 ++ le64bytes d1 ++ le64bytes d2 ++ le64bytes d3) 0 = d0 := by
    unfold getUint64LE
    rw [show (0 : Nat) * 8 = 0 from rfl, List.drop_zero, List.append_assoc, List.append_assoc,
        List.take_append_of_le_length (Nat.le_of_eq (hl d0).symm),
        List.take_of_length_le (Nat.le_of_eq (hl d0)), le64_le64bytes]
  have g1 : getUint64LE (le64bytes d0 ++ le64bytes d1 ++ le64bytes d2 ++ le64bytes d3) 1 = d1 := by
    unfold getUint64LE
    rw [show (1 : Nat) * 8 = 8 from rfl, List.append_assoc, List.append_assoc,
        List.drop_append_of_le_length (Nat.le_of_eq (hl d0).symm),
        List.drop_of_length_le (Nat.le_of_eq (hl d0)),
        List.nil_append, List.take_append_of_le_length (Nat.le_of_eq (hl d1).symm),
        List.take_of_length_le (Nat.le_of_eq (hl d1)), le64_le64bytes]
  have g2 : getUint64LE (le64bytes d0 ++ le64bytes d1 ++ le64bytes d2 ++ le64bytes d3) 2 = d2 := by
    unfold getUint64LE
    rw [show (2 : Nat) * 8 = 16 from rfl, List.append_assoc,
        List.drop_append_of_le_length (by simp [hl]), List.drop_of_length_le (by simp [hl]),
        List.nil_append, List.take_append_of_le_length (Nat.le_of_eq (hl d2).symm),
        List.take_of_length_le (Nat.le_of_eq (hl d2)), le64_le64bytes]
  have g3 : getUint64LE (le64bytes d0 ++ le64bytes d1 ++ le64bytes d2 ++ le64bytes d3) 3 = d3 := by
    unfold getUint64LE
    rw [show (3 : Nat) * 8 = 24 from rfl,
        List.drop_append_of_le_length (by simp [hl]), List.drop_of_length_le (by simp [hl]),
        List.nil_append, List.take_of_length_le (Nat.le_of_eq (hl d3)), le64_le64bytes]
  unfold compress1Jumbo
  rw [g0, g1, g2, g3]

theorem finalize3U_xor_finalizer (s : SipHashState) :
    finalize3U { s with m_v2 := s.m_v2 ^^^ FINALIZER_UNPADDED } =
    let t := rounds 3 s
    t.m_v0 ^^^ t.m_v1 ^^^ t.m_v2 ^^^ t.m_v3 := by
  obtain ⟨v0, v1, v2, v3⟩ := s
  simp only [finalize3U, rounds, xor_xor_cancel_right]

theorem finalize3U_of_roundsInv (s t : SipHashState)
    (ht : roundsInv 3 t = { s with m_v2 := s.m_v2 ^^^ FINALIZER_UNPADDED }) :
    finalize3U s = t.m_v0 ^^^ t.m_v1 ^^^ t.m_v2 ^^^ t.m_v3 := by
  have hr : rounds 3 { s with m_v2 := s.m_v2 ^^^ FINALIZER_UNPADDED } = t := by
    rw [← ht, rounds_roundsInv]
  rw [finalize3U_eq_with]
  unfold finishRoundsWith
  rw [hr]

theorem finalizer_unpadded_ne_padded : FINALIZER_UNPADDED ≠ FINALIZER := by
  decide

end Common.SipHash
