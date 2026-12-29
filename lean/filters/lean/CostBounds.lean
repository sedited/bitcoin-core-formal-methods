import Rolling.Guarantee
import Rolling.Distinct
import Gcs.Basic

namespace FilterCostBounds

open Bytes
open Common.CompactSize
open Bip158 RollingCore RollingBits RollingSlots RollingWindow RollingGuarantee RollingDistinct
open GcsCore GcsBits GcsWriter GcsReader GcsGolomb GcsBuild GcsDecode GcsBasic

def WORD_BYTES : Nat := 8
def ROLLING_MAX_HASH_FUNCS : Nat := 50

def RECENT_REJECTS_ELEMENTS : UInt32 := 120000
def RECENT_REJECTS_HASH_FUNCS : Int := 20
def RECENT_REJECTS_FILTER_BITS : UInt32 := 5175951

def RECENT_REJECTS_RECONSIDERABLE_ELEMENTS : UInt32 := 120000
def RECENT_REJECTS_RECONSIDERABLE_HASH_FUNCS : Int := 20
def RECENT_REJECTS_RECONSIDERABLE_FILTER_BITS : UInt32 := 5175951

def RECENT_CONFIRMED_ELEMENTS : UInt32 := 48000
def RECENT_CONFIRMED_HASH_FUNCS : Int := 20
def RECENT_CONFIRMED_FILTER_BITS : UInt32 := 2070381

def TX_INV_KNOWN_ELEMENTS : UInt32 := 50000
def TX_INV_KNOWN_HASH_FUNCS : Int := 20
def TX_INV_KNOWN_FILTER_BITS : UInt32 := 2156646

def MAX_BLOCK_WEIGHT : Nat := 4000000
def MIN_EMPTY_OUTPUT_WEIGHT : Nat := 36
def MIN_NONEMPTY_OUTPUT_WEIGHT : Nat := 40
def MIN_INPUT_WEIGHT : Nat := 164
def MAX_BASIC_FILTER_ELEMENTS_4MWU : Nat := MAX_BLOCK_WEIGHT / MIN_NONEMPTY_OUTPUT_WEIGHT

def listSum : List Nat → Nat
  | [] => 0
  | x :: xs => x + listSum xs

def outputMinWeight (script : List UInt8) : Nat :=
  if script.isEmpty then MIN_EMPTY_OUTPUT_WEIGHT else MIN_NONEMPTY_OUTPUT_WEIGHT

def outputSerializedWeight (script : List UInt8) : Nat :=
  4 * (8 + (Common.CompactSize.encode script.length).length + script.length)

def blockMinWeight (vtx vtxundo : List (List (List UInt8))) : Nat :=
  listSum (vtx.flatten.map outputMinWeight) + MIN_INPUT_WEIGHT * vtxundo.flatten.length

def blockSerializedWeight (vtx vtxundo : List (List (List UInt8))) : Nat :=
  listSum (vtx.flatten.map outputSerializedWeight) + MIN_INPUT_WEIGHT * vtxundo.flatten.length

def rollingDataBytes (f : CRollingBloomFilter) : Nat := f.data.size * WORD_BYTES

theorem foldl_wipeStep_size (m1 m2 : UInt64) : ∀ (l : List Nat) (d : Array UInt64),
    (l.foldl (wipeStep m1 m2) d).size = d.size
  | [], _ => rfl
  | j :: js, d => by
    simp only [List.foldl_cons]
    rw [foldl_wipeStep_size m1 m2 js, wipeStep_size]

theorem wipe_size_any (d : Array UInt64) (m1 m2 : UInt64) : (wipe d m1 m2).size = d.size := by
  rw [wipe_eq]
  exact foldl_wipeStep_size m1 m2 _ d

theorem foldl_hashStep_size (t : UInt32) (k : List UInt8) (g : Int) : ∀ (l : List Nat) (d : Array UInt64),
    (l.foldl (hashStep t k g) d).size = d.size
  | [], _ => rfl
  | n :: ns, d => by
    simp only [List.foldl_cons]
    rw [foldl_hashStep_size t k g ns, hashStep_size]

theorem CRollingBloomFilter_insert_data_size (f : CRollingBloomFilter) (vKey : List UInt8) :
    (f.insert vKey).data.size = f.data.size := by
  unfold CRollingBloomFilter.insert
  split
  · simp only [foldl_hashStep_size, wipe_size_any]
  · simp only [foldl_hashStep_size]

theorem CRollingBloomFilter_reset_data_size (f : CRollingBloomFilter) (randTweak : UInt32) :
    (f.reset randTweak).data.size = f.data.size := by
  simp [CRollingBloomFilter.reset]

theorem CRollingBloomFilter_foldl_insert_data_size (f : CRollingBloomFilter) (keys : List (List UInt8)) :
    (keys.foldl CRollingBloomFilter.insert f).data.size = f.data.size := by
  induction keys generalizing f with
  | nil => rfl
  | cons k ks ih =>
    simp only [List.foldl_cons]
    rw [ih, CRollingBloomFilter_insert_data_size]

theorem CRollingBloomFilter_insert_bytes (f : CRollingBloomFilter) (vKey : List UInt8) :
    rollingDataBytes (f.insert vKey) = rollingDataBytes f := by
  simp [rollingDataBytes, CRollingBloomFilter_insert_data_size]

theorem CRollingBloomFilter_reset_bytes (f : CRollingBloomFilter) (randTweak : UInt32) :
    rollingDataBytes (f.reset randTweak) = rollingDataBytes f := by
  simp [rollingDataBytes, CRollingBloomFilter_reset_data_size]

theorem CRollingBloomFilter_new_footprint (nElements : UInt32) (roundedHashFuncs : Int)
    (nFilterBits randTweak : UInt32) :
    (CRollingBloomFilter.new nElements roundedHashFuncs nFilterBits randTweak).data.size =
      CeilDiv nFilterBits.toNat 64 * 2 ∧
    rollingDataBytes (CRollingBloomFilter.new nElements roundedHashFuncs nFilterBits randTweak) =
      CeilDiv nFilterBits.toNat 64 * 2 * WORD_BYTES ∧
    1 ≤ (CRollingBloomFilter.new nElements roundedHashFuncs nFilterBits randTweak).nHashFuncs.toNat ∧
    (CRollingBloomFilter.new nElements roundedHashFuncs nFilterBits randTweak).nHashFuncs.toNat ≤
      ROLLING_MAX_HASH_FUNCS := by
  obtain ⟨h1, h2, _, hsz, _⟩ := CRollingBloomFilter_new_shape nElements roundedHashFuncs nFilterBits randTweak
  refine ⟨hsz, by simp [rollingDataBytes, hsz], ?_, ?_⟩
  · omega
  · simp only [ROLLING_MAX_HASH_FUNCS]; omega

theorem CRollingBloomFilter_new_nHashFuncs (nElements : UInt32) (roundedHashFuncs : Int)
    (nFilterBits randTweak : UInt32) :
    (CRollingBloomFilter.new nElements roundedHashFuncs nFilterBits randTweak).nHashFuncs =
      max 1 (min roundedHashFuncs 50) := rfl

theorem CRollingBloomFilter_mainnet_instance (nElements : UInt32) (hFuncs : Int) (nFilterBits randTweak : UInt32)
    (keys : List (List UInt8)) (expWords expBytes expHf : Nat) (expEpg : Int)
    (hw : CeilDiv nFilterBits.toNat 64 * 2 = expWords)
    (hb : expWords * WORD_BYTES = expBytes)
    (hh : (max 1 (min hFuncs 50)).toNat = expHf)
    (he : (CeilDiv nElements.toNat 2 : Int) = expEpg) :
    let f := CRollingBloomFilter.new nElements hFuncs nFilterBits randTweak
    (keys.foldl CRollingBloomFilter.insert f).data.size = expWords ∧
    rollingDataBytes (keys.foldl CRollingBloomFilter.insert f) = expBytes ∧
    f.nHashFuncs.toNat = expHf ∧
    f.nEntriesPerGeneration = expEpg := by
  intro f
  obtain ⟨_, _, hep, hsz, _⟩ := CRollingBloomFilter_new_shape nElements hFuncs nFilterBits randTweak
  have hfold := CRollingBloomFilter_foldl_insert_data_size f keys
  have hsz' : f.data.size = expWords := by rw [hsz, hw]
  refine ⟨by rw [hfold, hsz'], by rw [rollingDataBytes, hfold, hsz', hb], ?_, by rw [hep, he]⟩
  rw [CRollingBloomFilter_new_nHashFuncs, hh]

theorem CRollingBloomFilter_mainnet_footprints (randTweak : UInt32) (keys : List (List UInt8)) :
    let fRej := CRollingBloomFilter.new RECENT_REJECTS_ELEMENTS RECENT_REJECTS_HASH_FUNCS RECENT_REJECTS_FILTER_BITS randTweak
    let fRec := CRollingBloomFilter.new RECENT_REJECTS_RECONSIDERABLE_ELEMENTS RECENT_REJECTS_RECONSIDERABLE_HASH_FUNCS RECENT_REJECTS_RECONSIDERABLE_FILTER_BITS randTweak
    let fConf := CRollingBloomFilter.new RECENT_CONFIRMED_ELEMENTS RECENT_CONFIRMED_HASH_FUNCS RECENT_CONFIRMED_FILTER_BITS randTweak
    let fInv := CRollingBloomFilter.new TX_INV_KNOWN_ELEMENTS TX_INV_KNOWN_HASH_FUNCS TX_INV_KNOWN_FILTER_BITS randTweak
    ((keys.foldl CRollingBloomFilter.insert fRej).data.size = 161750 ∧
      rollingDataBytes (keys.foldl CRollingBloomFilter.insert fRej) = 1294000 ∧
      fRej.nHashFuncs.toNat = 20 ∧ fRej.nEntriesPerGeneration = 60000) ∧
    ((keys.foldl CRollingBloomFilter.insert fRec).data.size = 161750 ∧
      rollingDataBytes (keys.foldl CRollingBloomFilter.insert fRec) = 1294000 ∧
      fRec.nHashFuncs.toNat = 20 ∧ fRec.nEntriesPerGeneration = 60000) ∧
    ((keys.foldl CRollingBloomFilter.insert fConf).data.size = 64700 ∧
      rollingDataBytes (keys.foldl CRollingBloomFilter.insert fConf) = 517600 ∧
      fConf.nHashFuncs.toNat = 20 ∧ fConf.nEntriesPerGeneration = 24000) ∧
    ((keys.foldl CRollingBloomFilter.insert fInv).data.size = 67396 ∧
      rollingDataBytes (keys.foldl CRollingBloomFilter.insert fInv) = 539168 ∧
      fInv.nHashFuncs.toNat = 20 ∧ fInv.nEntriesPerGeneration = 25000) :=
  ⟨CRollingBloomFilter_mainnet_instance _ _ _ randTweak keys 161750 1294000 20 60000 rfl rfl rfl rfl,
   CRollingBloomFilter_mainnet_instance _ _ _ randTweak keys 161750 1294000 20 60000 rfl rfl rfl rfl,
   CRollingBloomFilter_mainnet_instance _ _ _ randTweak keys 64700 517600 20 24000 rfl rfl rfl rfl,
   CRollingBloomFilter_mainnet_instance _ _ _ randTweak keys 67396 539168 20 25000 rfl rfl rfl rfl⟩

def containsProbe (f : CRollingBloomFilter) (vKey : List UInt8) (n : Nat) : Bool :=
  let h := RollingBloomHash n f.nTweak vKey
  let bit := (h &&& 0x3F).toNat
  let pos := FastRange32 h (UInt32.ofNat f.data.size)
  (((f.data.getD (pos &&& ~~~1).toNat 0 ||| f.data.getD (pos ||| 1).toNat 0) >>> bit.toUInt64) &&& 1) != 0

def containsLoopWithCost (f : CRollingBloomFilter) (vKey : List UInt8) : List Nat → Bool × Nat × Nat
  | [] => (true, 0, 0)
  | n :: ns =>
    if containsProbe f vKey n then
      let r := containsLoopWithCost f vKey ns
      (r.1, r.2.1 + 1, r.2.2 + 2)
    else
      (false, 1, 2)

def containsWithCost (f : CRollingBloomFilter) (vKey : List UInt8) : Bool × Nat × Nat :=
  containsLoopWithCost f vKey (List.range f.nHashFuncs.toNat)

theorem containsLoopWithCost_spec (f : CRollingBloomFilter) (vKey : List UInt8) : ∀ (ns : List Nat),
    (containsLoopWithCost f vKey ns).1 = ns.all (containsProbe f vKey) ∧
    (containsLoopWithCost f vKey ns).2.1 ≤ ns.length ∧
    (containsLoopWithCost f vKey ns).2.2 = 2 * (containsLoopWithCost f vKey ns).2.1
  | [] => ⟨rfl, Nat.le_refl 0, rfl⟩
  | n :: ns => by
    have ih := containsLoopWithCost_spec f vKey ns
    unfold containsLoopWithCost
    cases hp : containsProbe f vKey n
    · simp [List.all_cons, hp]
    · simp only [↓reduceIte, List.all_cons, hp, Bool.true_and, List.length_cons]
      refine ⟨ih.1, Nat.succ_le_succ ih.2.1, ?_⟩
      omega

theorem CRollingBloomFilter_containsWithCost_spec (f : CRollingBloomFilter) (vKey : List UInt8) :
    (containsWithCost f vKey).1 = f.contains vKey ∧
    (containsWithCost f vKey).2.1 ≤ f.nHashFuncs.toNat ∧
    (containsWithCost f vKey).2.2 = 2 * (containsWithCost f vKey).2.1 ∧
    (containsWithCost f vKey).2.2 ≤ 2 * f.nHashFuncs.toNat := by
  unfold containsWithCost
  have h := containsLoopWithCost_spec f vKey (List.range f.nHashFuncs.toNat)
  rw [List.length_range] at h
  exact ⟨h.1, h.2.1, h.2.2, by omega⟩

def wipeLoopWithCost (m1 m2 : UInt64) : List Nat → Array UInt64 → Array UInt64 × Nat
  | [], d => (d, 0)
  | j :: js, d =>
    let d' := wipeStep m1 m2 d j
    let r := wipeLoopWithCost m1 m2 js d'
    (r.1, r.2 + 2)

theorem wipeLoopWithCost_spec (m1 m2 : UInt64) : ∀ (js : List Nat) (d : Array UInt64),
    (wipeLoopWithCost m1 m2 js d).1 = js.foldl (wipeStep m1 m2) d ∧
    (wipeLoopWithCost m1 m2 js d).2 = 2 * js.length
  | [], _ => ⟨rfl, rfl⟩
  | j :: js, d => by
    have ih := wipeLoopWithCost_spec m1 m2 js (wipeStep m1 m2 d j)
    unfold wipeLoopWithCost
    simp only [List.foldl_cons, List.length_cons]
    exact ⟨ih.1, by omega⟩

def hashLoopWithCost (t : UInt32) (vKey : List UInt8) (g : Int) : List Nat → Array UInt64 → Array UInt64 × Nat × Nat
  | [], d => (d, 0, 0)
  | n :: ns, d =>
    let d' := hashStep t vKey g d n
    let r := hashLoopWithCost t vKey g ns d'
    (r.1, r.2.1 + 1, r.2.2 + 2)

theorem hashLoopWithCost_spec (t : UInt32) (vKey : List UInt8) (g : Int) : ∀ (ns : List Nat) (d : Array UInt64),
    (hashLoopWithCost t vKey g ns d).1 = ns.foldl (hashStep t vKey g) d ∧
    (hashLoopWithCost t vKey g ns d).2.1 = ns.length ∧
    (hashLoopWithCost t vKey g ns d).2.2 = 2 * ns.length
  | [], _ => ⟨rfl, rfl, rfl⟩
  | n :: ns, d => by
    have ih := hashLoopWithCost_spec t vKey g ns (hashStep t vKey g d n)
    unfold hashLoopWithCost
    simp only [List.foldl_cons, List.length_cons]
    exact ⟨ih.1, by omega, by omega⟩

def insertWithCost (f : CRollingBloomFilter) (vKey : List UInt8) : CRollingBloomFilter × Nat × Nat × Nat :=
  let step1 :=
    if f.nEntriesThisGeneration = f.nEntriesPerGeneration then
      let nGeneration := f.nGeneration + 1
      let nGeneration := if nGeneration = 4 then 1 else nGeneration
      let nGenerationMask1 : UInt64 := 0 - UInt64.ofNat (nGeneration.toNat % 2)
      let nGenerationMask2 : UInt64 := 0 - UInt64.ofNat (nGeneration.toNat / 2)
      let w := wipeLoopWithCost nGenerationMask1 nGenerationMask2 (List.range ((f.data.size + 1) / 2)) f.data
      ({ f with nEntriesThisGeneration := 0, nGeneration := nGeneration, data := w.1 }, w.2)
    else
      (f, 0)
  let f2 := { step1.1 with nEntriesThisGeneration := step1.1.nEntriesThisGeneration + 1 }
  let h := hashLoopWithCost f2.nTweak vKey f2.nGeneration (List.range f2.nHashFuncs.toNat) f2.data
  ({ f2 with data := h.1 }, h.2.1, step1.2, h.2.2)

theorem CRollingBloomFilter_insertWithCost_spec (f : CRollingBloomFilter) (vKey : List UInt8) :
    (insertWithCost f vKey).1 = f.insert vKey ∧
    (insertWithCost f vKey).1.data.size = f.data.size ∧
    (insertWithCost f vKey).2.1 = f.nHashFuncs.toNat ∧
    (insertWithCost f vKey).2.2.2 = 2 * f.nHashFuncs.toNat ∧
    (f.nEntriesThisGeneration = f.nEntriesPerGeneration →
      (insertWithCost f vKey).2.2.1 = 2 * ((f.data.size + 1) / 2) ∧
      (f.data.size % 2 = 0 → (insertWithCost f vKey).2.2.1 = f.data.size) ∧
      (f.data.size % 2 = 0 → 2 * f.nHashFuncs.toNat ≤ f.data.size →
        (insertWithCost f vKey).2.2.1 + (insertWithCost f vKey).2.2.2 ≤ 2 * f.data.size)) ∧
    (f.nEntriesThisGeneration ≠ f.nEntriesPerGeneration →
      (insertWithCost f vKey).2.2.1 = 0 ∧
      (insertWithCost f vKey).2.2.1 + (insertWithCost f vKey).2.2.2 = 2 * f.nHashFuncs.toNat) := by
  by_cases hc : f.nEntriesThisGeneration = f.nEntriesPerGeneration
  · have hstep : insertWithCost f vKey =
        let g := if f.nGeneration + 1 = 4 then 1 else f.nGeneration + 1
        let m1 : UInt64 := 0 - UInt64.ofNat (g.toNat % 2)
        let m2 : UInt64 := 0 - UInt64.ofNat (g.toNat / 2)
        let w := wipeLoopWithCost m1 m2 (List.range ((f.data.size + 1) / 2)) f.data
        let h := hashLoopWithCost f.nTweak vKey g (List.range f.nHashFuncs.toNat) w.1
        ({ f with nEntriesThisGeneration := 0 + 1, nGeneration := g, data := h.1 }, h.2.1, w.2, h.2.2) := by
      simp only [insertWithCost, hc, ↓reduceIte]
    have hins : f.insert vKey =
        let g := if f.nGeneration + 1 = 4 then 1 else f.nGeneration + 1
        let m1 : UInt64 := 0 - UInt64.ofNat (g.toNat % 2)
        let m2 : UInt64 := 0 - UInt64.ofNat (g.toNat / 2)
        { f with nEntriesThisGeneration := 0 + 1, nGeneration := g,
                 data := (List.range f.nHashFuncs.toNat).foldl (hashStep f.nTweak vKey g) (wipe f.data m1 m2) } := by
      simp only [CRollingBloomFilter.insert, hc, ↓reduceIte]
    rw [hstep, hins]
    generalize hg : (if f.nGeneration + 1 = 4 then 1 else f.nGeneration + 1) = g
    have hw := wipeLoopWithCost_spec (0 - UInt64.ofNat (g.toNat % 2)) (0 - UInt64.ofNat (g.toNat / 2))
      (List.range ((f.data.size + 1) / 2)) f.data
    rw [List.length_range] at hw
    have hh := hashLoopWithCost_spec f.nTweak vKey g (List.range f.nHashFuncs.toNat)
      (wipeLoopWithCost (0 - UInt64.ofNat (g.toNat % 2)) (0 - UInt64.ofNat (g.toNat / 2))
        (List.range ((f.data.size + 1) / 2)) f.data).1
    rw [List.length_range] at hh
    refine ⟨?_, ?_, hh.2.1, hh.2.2, ?_, fun h => absurd hc h⟩
    · dsimp only
      rw [hh.1, hw.1, ← wipe_eq]
    · dsimp only
      rw [hh.1, foldl_hashStep_size, hw.1, foldl_wipeStep_size]
    · intro _
      dsimp only
      refine ⟨hw.2, fun he => by omega, fun he hle => by omega⟩
  · have hstep : insertWithCost f vKey =
        let h := hashLoopWithCost f.nTweak vKey f.nGeneration (List.range f.nHashFuncs.toNat) f.data
        ({ f with nEntriesThisGeneration := f.nEntriesThisGeneration + 1, data := h.1 }, h.2.1, 0, h.2.2) := by
      simp only [insertWithCost, hc, ↓reduceIte]
    have hins : f.insert vKey =
        { f with nEntriesThisGeneration := f.nEntriesThisGeneration + 1,
                 data := (List.range f.nHashFuncs.toNat).foldl (hashStep f.nTweak vKey f.nGeneration) f.data } := by
      simp only [CRollingBloomFilter.insert, hc, ↓reduceIte]
    rw [hstep, hins]
    have hh := hashLoopWithCost_spec f.nTweak vKey f.nGeneration (List.range f.nHashFuncs.toNat) f.data
    rw [List.length_range] at hh
    refine ⟨?_, ?_, hh.2.1, hh.2.2, fun h => absurd h hc, ?_⟩
    · dsimp only
      rw [hh.1]
    · dsimp only
      rw [hh.1, foldl_hashStep_size]
    · intro _
      dsimp only
      exact ⟨rfl, by omega⟩

def resetWithCost (f : CRollingBloomFilter) (randTweak : UInt32) : CRollingBloomFilter × Nat :=
  (f.reset randTweak, f.data.size)

theorem CRollingBloomFilter_resetWithCost_spec (f : CRollingBloomFilter) (randTweak : UInt32) :
    (resetWithCost f randTweak).1 = f.reset randTweak ∧
    (resetWithCost f randTweak).1.data.size = f.data.size ∧
    (resetWithCost f randTweak).2 = f.data.size ∧
    ∀ i, (resetWithCost f randTweak).1.data.getD i 0 = 0 := by
  refine ⟨rfl, CRollingBloomFilter_reset_data_size f randTweak, rfl, ?_⟩
  intro i
  simp only [resetWithCost, CRollingBloomFilter.reset, Array.getD_eq_getD_getElem?, Array.getElem?_replicate]
  split <;> rfl

theorem emplace_length_le (l : List (List UInt8)) (e : List UInt8) : (emplace l e).length ≤ l.length + 1 := by
  unfold emplace
  split
  · omega
  · simp

theorem fold_inner_length_le_filtered (skip : List UInt8 → Bool) : ∀ (scripts : List (List UInt8)) (s : List (List UInt8)),
    (scripts.foldl (fun s script => if skip script then s else emplace s script) s).length ≤
      s.length + (scripts.filter (fun script => !skip script)).length
  | [], _ => by simp
  | sc :: scs, s => by
    simp only [List.foldl_cons, List.filter_cons]
    cases hs : skip sc
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, List.length_cons]
      have h1 := fold_inner_length_le_filtered skip scs (emplace s sc)
      have h2 := emplace_length_le s sc
      omega
    · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
      exact fold_inner_length_le_filtered skip scs s

theorem fold_outer_length_le_filtered (skip : List UInt8 → Bool) : ∀ (groups : List (List (List UInt8))) (s : List (List UInt8)),
    (groups.foldl (fun s g => g.foldl (fun s script => if skip script then s else emplace s script) s) s).length ≤
      s.length + (groups.flatten.filter (fun script => !skip script)).length
  | [], _ => by simp
  | g :: gs, s => by
    simp only [List.foldl_cons, List.flatten_cons, List.filter_append, List.length_append]
    have h1 := fold_inner_length_le_filtered skip g s
    have h2 := fold_outer_length_le_filtered skip gs (g.foldl (fun s script => if skip script then s else emplace s script) s)
    omega

theorem BasicFilterElements_length_le_filtered (vtx vtxundo : List (List (List UInt8))) :
    (BasicFilterElements vtx vtxundo).length ≤
      (vtx.flatten.filter (fun s => !(s.isEmpty || s.headD 0 == GcsCore.OP_RETURN))).length +
      (vtxundo.flatten.filter (fun s => !s.isEmpty)).length := by
  unfold BasicFilterElements
  have h1 := fold_outer_length_le_filtered (fun s => s.isEmpty || s.headD 0 == GcsCore.OP_RETURN) vtx []
  have h2 := fold_outer_length_le_filtered (fun s => s.isEmpty) vtxundo
    (vtx.foldl (fun elements vout => vout.foldl (fun elements script =>
      if (script.isEmpty || script.headD 0 == GcsCore.OP_RETURN) = true then elements else emplace elements script) elements) [])
  simp only [List.length_nil, Nat.zero_add] at h1
  exact Nat.le_trans h2 (Nat.add_le_add_right h1 _)

theorem BasicFilterElements_length_le (vtx vtxundo : List (List (List UInt8))) :
    (BasicFilterElements vtx vtxundo).length ≤ vtx.flatten.length + vtxundo.flatten.length := by
  have h1 := BasicFilterElements_length_le_filtered vtx vtxundo
  have h2 := List.length_filter_le (fun s : List UInt8 => !(s.isEmpty || s.headD 0 == GcsCore.OP_RETURN)) vtx.flatten
  have h3 := List.length_filter_le (fun s : List UInt8 => !s.isEmpty) vtxundo.flatten
  omega

theorem listSum_outputMinWeight_ge_filtered : ∀ (scripts : List (List UInt8)),
    MIN_NONEMPTY_OUTPUT_WEIGHT * (scripts.filter (fun s => !(s.isEmpty || s.headD 0 == GcsCore.OP_RETURN))).length ≤
      listSum (scripts.map outputMinWeight)
  | [] => by simp [listSum]
  | s :: ss => by
    have ih := listSum_outputMinWeight_ge_filtered ss
    simp only [List.filter_cons, List.map_cons, listSum]
    cases hemp : s.isEmpty
    · have hw : outputMinWeight s = MIN_NONEMPTY_OUTPUT_WEIGHT := by
        simp [outputMinWeight, hemp]
      rw [hw]
      cases hop : (s.headD 0 == GcsCore.OP_RETURN)
      · simp only [Bool.false_or, Bool.not_false, ↓reduceIte, List.length_cons]
        rw [Nat.mul_add, Nat.mul_one]
        omega
      · simp only [Bool.false_or, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        omega
    · simp only [Bool.true_or, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      omega

theorem compactSize_length_pos (n : Nat) : 1 ≤ (Common.CompactSize.encode n).length := by
  rw [Common.CompactSize.encode_length_eq]
  unfold Common.CompactSize.encodedLen Bytes.compactSizeLen
  split
  · omega
  · split
    · omega
    · split
      · omega
      · omega

theorem outputMinWeight_le_serialized (script : List UInt8) :
    outputMinWeight script ≤ outputSerializedWeight script := by
  have hpos := compactSize_length_pos script.length
  unfold outputMinWeight outputSerializedWeight MIN_EMPTY_OUTPUT_WEIGHT MIN_NONEMPTY_OUTPUT_WEIGHT
  cases script with
  | nil => simp at hpos ⊢; omega
  | cons _ _ => simp at hpos ⊢; omega

theorem blockMinWeight_le_serialized (vtx vtxundo : List (List (List UInt8))) :
    blockMinWeight vtx vtxundo ≤ blockSerializedWeight vtx vtxundo := by
  unfold blockMinWeight blockSerializedWeight
  suffices h : ∀ ss : List (List UInt8),
      listSum (ss.map outputMinWeight) ≤ listSum (ss.map outputSerializedWeight) by
    have := h vtx.flatten
    omega
  intro ss
  induction ss with
  | nil => simp [listSum]
  | cons s rest ih =>
    simp only [List.map_cons, listSum]
    have h1 := outputMinWeight_le_serialized s
    omega

theorem BasicFilterElements_4mwu_cap (vtx vtxundo : List (List (List UInt8)))
    (hw : blockMinWeight vtx vtxundo ≤ MAX_BLOCK_WEIGHT) :
    (BasicFilterElements vtx vtxundo).length ≤ MAX_BASIC_FILTER_ELEMENTS_4MWU := by
  have hlen := BasicFilterElements_length_le_filtered vtx vtxundo
  have hout := listSum_outputMinWeight_ge_filtered vtx.flatten
  have hin := List.length_filter_le (fun s : List UInt8 => !s.isEmpty) vtxundo.flatten
  unfold blockMinWeight at hw
  simp only [MIN_NONEMPTY_OUTPUT_WEIGHT, MIN_INPUT_WEIGHT, MAX_BLOCK_WEIGHT, MAX_BASIC_FILTER_ELEMENTS_4MWU] at hw hout ⊢
  omega

theorem BasicFilterElements_4mwu_cap_serialized (vtx vtxundo : List (List (List UInt8)))
    (hw : blockSerializedWeight vtx vtxundo ≤ MAX_BLOCK_WEIGHT) :
    (BasicFilterElements vtx vtxundo).length ≤ MAX_BASIC_FILTER_ELEMENTS_4MWU :=
  BasicFilterElements_4mwu_cap vtx vtxundo (Nat.le_trans (blockMinWeight_le_serialized vtx vtxundo) hw)

def hashElementsWithCost (p : Params) (m_F : UInt64) : List (List UInt8) → List UInt64 × Nat
  | [] => ([], 0)
  | e :: es =>
    let r := hashElementsWithCost p m_F es
    (HashToRange p m_F e :: r.1, r.2 + 1)

theorem hashElementsWithCost_spec (p : Params) (m_F : UInt64) : ∀ (es : List (List UInt8)),
    (hashElementsWithCost p m_F es).1 = es.map (HashToRange p m_F) ∧
    (hashElementsWithCost p m_F es).2 = es.length
  | [] => ⟨rfl, rfl⟩
  | e :: es => by
    have ih := hashElementsWithCost_spec p m_F es
    unfold hashElementsWithCost
    simp only [List.map_cons, List.length_cons, ih.1, ih.2, and_self]

def insertSortedWithSteps (x : UInt64) : List UInt64 → List UInt64 × Nat
  | [] => ([x], 0)
  | y :: ys =>
    if x ≤ y then (x :: y :: ys, 1)
    else
      let r := insertSortedWithSteps x ys
      (y :: r.1, r.2 + 1)

theorem insertSortedWithSteps_spec (x : UInt64) : ∀ (l : List UInt64),
    (insertSortedWithSteps x l).1 = GcsCore.insertSorted x l ∧
    (insertSortedWithSteps x l).2 ≤ l.length
  | [] => ⟨rfl, Nat.le_refl 0⟩
  | y :: ys => by
    unfold insertSortedWithSteps GcsCore.insertSorted
    split
    · exact ⟨rfl, Nat.succ_le_succ (Nat.zero_le _)⟩
    · have ih := insertSortedWithSteps_spec x ys
      exact ⟨congrArg (y :: ·) ih.1, Nat.succ_le_succ ih.2⟩

def sortWithSteps : List UInt64 → List UInt64 × Nat
  | [] => ([], 0)
  | x :: xs =>
    let r1 := sortWithSteps xs
    let r2 := insertSortedWithSteps x r1.1
    (r2.1, r1.2 + r2.2)

theorem tri_step (n : Nat) : n * (n - 1) / 2 + n ≤ (n + 1) * n / 2 := by
  cases n with
  | zero => simp
  | succ k =>
    simp only [Nat.add_sub_cancel]
    have hmul : (k + 1) * k + 2 * (k + 1) = (k + 2) * (k + 1) := by
      rw [Nat.mul_comm 2 (k + 1), ← Nat.mul_add, Nat.mul_comm]
    have hdiv : ((k + 1) * k + 2 * (k + 1)) / 2 = (k + 1) * k / 2 + (k + 1) := by
      rw [Nat.mul_comm 2 (k + 1), Nat.add_mul_div_right _ _ (by decide)]
    rw [← hdiv, hmul]
    exact Nat.le_refl _

theorem sortWithSteps_spec : ∀ (l : List UInt64),
    (sortWithSteps l).1 = GcsCore.sort l ∧
    (sortWithSteps l).2 ≤ l.length * (l.length - 1) / 2
  | [] => ⟨rfl, Nat.le_refl 0⟩
  | x :: xs => by
    have ih := sortWithSteps_spec xs
    have hi := insertSortedWithSteps_spec x (sortWithSteps xs).1
    have hlen : (sortWithSteps xs).1.length = xs.length := by
      rw [ih.1]
      exact (GcsBuild.sort_perm xs).length_eq
    unfold sortWithSteps GcsCore.sort
    refine ⟨by rw [hi.1, ih.1], ?_⟩
    rw [hlen] at hi
    simp only [List.length_cons, Nat.add_sub_cancel]
    exact Nat.le_trans (Nat.add_le_add ih.2 hi.2) (tri_step xs.length)

theorem fastRange64_le (x n : UInt64) : (FastRange64 x n).toNat ≤ n.toNat := by
  unfold FastRange64
  rw [UInt64.toNat_ofNat']
  have hx := x.toNat_lt
  have hn := n.toNat_lt
  have h1 : x.toNat * n.toNat / 2 ^ 64 ≤ n.toNat := by
    calc x.toNat * n.toNat / 2 ^ 64
        ≤ 2 ^ 64 * n.toNat / 2 ^ 64 := Nat.div_le_div_right (Nat.mul_le_mul_right _ (Nat.le_of_lt hx))
      _ = n.toNat := Nat.mul_div_cancel_left _ (Nat.two_pow_pos _)
  rw [Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt h1 hn)]
  exact h1

theorem fastRange64_lt (x n : UInt64) (hn : 0 < n.toNat) : (FastRange64 x n).toNat < n.toNat := by
  unfold FastRange64
  rw [UInt64.toNat_ofNat']
  have hx := x.toNat_lt
  have hlt : x.toNat * n.toNat / 2 ^ 64 < n.toNat := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos 64), Nat.mul_comm]
    exact Nat.mul_lt_mul_of_pos_left hx hn
  rw [Nat.mod_eq_of_lt (Nat.lt_trans hlt n.toNat_lt)]
  exact hlt

def buildHashedSetWithCost (p : Params) (m_F : UInt64) (elements : List (List UInt8)) : List UInt64 × Nat × Nat :=
  let h := hashElementsWithCost p m_F elements
  let s := sortWithSteps h.1
  (s.1, h.2, s.2)

theorem GCSFilter_buildHashedSetWithCost_spec (p : Params) (m_F : UInt64) (elements : List (List UInt8)) :
    (buildHashedSetWithCost p m_F elements).1 = BuildHashedSet p m_F elements ∧
    (buildHashedSetWithCost p m_F elements).1.length = elements.length ∧
    (buildHashedSetWithCost p m_F elements).2.1 = elements.length ∧
    (buildHashedSetWithCost p m_F elements).2.2 ≤ elements.length * (elements.length - 1) / 2 ∧
    (∀ h ∈ (buildHashedSetWithCost p m_F elements).1, h.toNat ≤ m_F.toNat) ∧
    (0 < m_F.toNat → ∀ h ∈ (buildHashedSetWithCost p m_F elements).1, h.toNat < m_F.toNat) := by
  have hh := hashElementsWithCost_spec p m_F elements
  have hs := sortWithSteps_spec (hashElementsWithCost p m_F elements).1
  unfold buildHashedSetWithCost BuildHashedSet
  have hres : (sortWithSteps (hashElementsWithCost p m_F elements).1).1 =
      GcsCore.sort (elements.map (HashToRange p m_F)) := by
    rw [hs.1, hh.1]
  have hlen : (hashElementsWithCost p m_F elements).1.length = elements.length := by
    rw [hh.1, List.length_map]
  refine ⟨hres, ?_, hh.2, ?_, ?_, ?_⟩
  · rw [hres, (GcsBuild.sort_perm _).length_eq, List.length_map]
  · rw [← hlen]; exact hs.2
  · intro h hm
    rw [hres, (GcsBuild.sort_perm _).mem_iff, List.mem_map] at hm
    rcases hm with ⟨e, _, rfl⟩
    exact fastRange64_le _ _
  · intro hpos h hm
    rw [hres, (GcsBuild.sort_perm _).mem_iff, List.mem_map] at hm
    rcases hm with ⟨e, _, rfl⟩
    exact fastRange64_lt _ _ hpos

theorem div_add_div_le (a b c : Nat) : a / c + b / c ≤ (a + b) / c := by
  rcases Nat.eq_zero_or_pos c with rfl | hc
  · simp
  · rw [Nat.le_div_iff_mul_le hc, Nat.add_mul]
    exact Nat.add_le_add (Nat.div_mul_le_self a c) (Nat.div_mul_le_self b c)

theorem golombEncode_length (P x : Nat) : (golombEncode P x).length = x / 2 ^ P + 1 + P := by
  simp only [golombEncode, List.length_append, List.length_replicate, List.length_cons, List.length_nil, bitsBE_length]

theorem flatMap_golombEncode_length (P : Nat) : ∀ (ds : List Nat),
    (ds.flatMap (golombEncode P)).length ≤ listSum ds / 2 ^ P + ds.length * (P + 1)
  | [] => by simp [listSum]
  | d :: ds => by
    have ih := flatMap_golombEncode_length P ds
    simp only [List.flatMap_cons, List.length_append, golombEncode_length, listSum, List.length_cons]
    have hdiv := div_add_div_le d (listSum ds) (2 ^ P)
    have hmul : (ds.length + 1) * (P + 1) = ds.length * (P + 1) + (P + 1) := by
      rw [Nat.add_mul, Nat.one_mul]
    omega

theorem deltas_sum_le (F : Nat) : ∀ (last : Nat) (vals : List Nat),
    vals.Pairwise (· ≤ ·) → (∀ v ∈ vals, last ≤ v) → (∀ v ∈ vals, v ≤ F) → last ≤ F →
    listSum (deltas last vals) + last ≤ F
  | _, [], _, _, _, hF => by simp [deltas, listSum]; exact hF
  | last, v :: vs, hp, hl, hle, _ => by
    rw [List.pairwise_cons] at hp
    have hlv : last ≤ v := hl v List.mem_cons_self
    have hvF : v ≤ F := hle v List.mem_cons_self
    have ih := deltas_sum_le F v vs hp.2 hp.1 (fun w hw => hle w (List.mem_cons_of_mem _ hw)) hvF
    simp only [deltas, listSum]
    omega

theorem GCSFilter_build_size_bound (p : Params) (els : List (List UInt8))
    (hN : els.length < 2 ^ 32) (hP : p.m_P.toNat < 64) :
    ∃ f, GCSFilter.build p els = some f ∧
      (codeBits p f.m_F els).length ≤ els.length * p.m_M.toNat / 2 ^ p.m_P.toNat + els.length * (p.m_P.toNat + 1) ∧
      f.m_encoded.length ≤ (Common.CompactSize.encode els.length).length +
        (els.length * p.m_M.toNat / 2 ^ p.m_P.toNat + els.length * (p.m_P.toNat + 1) + 7) / 8 ∧
      f.m_encoded.length ≤ 5 +
        (els.length * p.m_M.toNat / 2 ^ p.m_P.toNat + els.length * (p.m_P.toNat + 1) + 7) / 8 := by
  obtain ⟨f, X, pad, hbuild, henc, hpad, hbits, hp, hN', hF⟩ := encoded_split p els hN hP
  have hs : (BuildHashedSet p f.m_F els).Pairwise (· ≤ ·) := GcsBuild.sort_sorted _
  have hdmap := GcsBuild.deltas_map 0 (BuildHashedSet p f.m_F els) hs (fun _ _ => UInt64.zero_le)
  have hcode : codeBits p f.m_F els =
      (deltas 0 ((BuildHashedSet p f.m_F els).map UInt64.toNat)).flatMap (golombEncode p.m_P.toNat) := by
    unfold codeBits
    rw [show (0 : UInt64).toNat = 0 from rfl] at hdmap
    rw [← hdmap, List.flatMap_map]
  have hsortNat : ((BuildHashedSet p f.m_F els).map UInt64.toNat).Pairwise (· ≤ ·) := by
    rw [List.pairwise_map]
    exact hs.imp (fun h => UInt64.le_iff_toNat_le.mp h)
  have hleF : ∀ v ∈ (BuildHashedSet p f.m_F els).map UInt64.toNat, v ≤ f.m_F.toNat := by
    intro v hv
    rw [List.mem_map] at hv
    rcases hv with ⟨u, hu, rfl⟩
    unfold BuildHashedSet at hu
    rw [(GcsBuild.sort_perm _).mem_iff, List.mem_map] at hu
    rcases hu with ⟨e, _, rfl⟩
    exact fastRange64_le _ _
  have hsum := deltas_sum_le f.m_F.toNat 0 ((BuildHashedSet p f.m_F els).map UInt64.toNat)
    hsortNat (fun _ _ => Nat.zero_le _) hleF (Nat.zero_le _)
  have hflat := flatMap_golombEncode_length p.m_P.toNat (deltas 0 ((BuildHashedSet p f.m_F els).map UInt64.toNat))
  have hdlen : (deltas 0 ((BuildHashedSet p f.m_F els).map UInt64.toNat)).length = els.length := by
    rw [show (0 : UInt64).toNat = 0 from rfl] at hdmap
    rw [← hdmap, List.length_map, deltasU_length, buildHashedSet_length]
  have hcb : (codeBits p f.m_F els).length ≤ els.length * p.m_M.toNat / 2 ^ p.m_P.toNat + els.length * (p.m_P.toNat + 1) := by
    rw [hcode]
    have hdiv : listSum (deltas 0 ((BuildHashedSet p f.m_F els).map UInt64.toNat)) / 2 ^ p.m_P.toNat ≤
        (els.length * p.m_M.toNat) / 2 ^ p.m_P.toNat := by
      apply Nat.div_le_div_right
      omega
    rw [hdlen] at hflat
    omega
  have hXlen : X.length ≤ ((codeBits p f.m_F els).length + 7) / 8 := by
    have hbl := congrArg List.length hbits
    simp only [bytesBits_length, List.length_append, List.length_replicate] at hbl
    omega
  have hXbound : X.length ≤ (els.length * p.m_M.toNat / 2 ^ p.m_P.toNat + els.length * (p.m_P.toNat + 1) + 7) / 8 :=
    Nat.le_trans hXlen (Nat.div_le_div_right (by omega))
  have hcs5 := Common.CompactSize.encode_length_le_5 els.length hN
  refine ⟨f, hbuild, hcb, ?_, ?_⟩
  · rw [henc, List.length_append]
    exact Nat.add_le_add_left hXbound _
  · rw [henc, List.length_append]
    exact Nat.add_le_add hcs5 hXbound

def onesLoopWithSteps : Nat → BitStreamWriter → UInt64 → Option BitStreamWriter × Nat
  | 0, w, _ => (some w, 0)
  | fuel + 1, w, q =>
    if q > 0 then
      let nbits := if q ≤ 64 then q.toNat else 64
      match w.Write (~~~0) nbits with
      | none => (none, 1)
      | some w' =>
        let r := onesLoopWithSteps fuel w' (q - UInt64.ofNat nbits)
        (r.1, r.2 + 1)
    else (some w, 0)

theorem onesLoopWithSteps_spec : ∀ (fuel : Nat) (w : BitStreamWriter) (q : UInt64),
    (onesLoopWithSteps fuel w q).1 = onesLoop fuel w q ∧
    (onesLoopWithSteps fuel w q).2 ≤ fuel
  | 0, _, _ => ⟨rfl, Nat.le_refl 0⟩
  | fuel + 1, w, q => by
    unfold onesLoopWithSteps onesLoop
    by_cases hq : q > 0
    · simp only [hq, ↓reduceIte]
      cases hw : w.Write (~~~0) (if q ≤ 64 then q.toNat else 64) with
      | none =>
        simp only [Option.bind_eq_bind, Option.bind_none]
        exact ⟨trivial, Nat.succ_le_succ (Nat.zero_le _)⟩
      | some w' =>
        have ih := onesLoopWithSteps_spec fuel w' (q - UInt64.ofNat (if q ≤ 64 then q.toNat else 64))
        simp only [Option.bind_eq_bind, Option.bind_some]
        exact ⟨ih.1, Nat.succ_le_succ ih.2⟩
    · simp only [hq, ↓reduceIte]
      exact ⟨trivial, Nat.zero_le _⟩

def golombRiceEncodeWithSteps (bitwriter : BitStreamWriter) (P : UInt8) (x : UInt64) : Option BitStreamWriter × Nat :=
  let q := x >>> P.toUInt64
  let r1 := onesLoopWithSteps (q.toNat / 64 + 1) bitwriter q
  match r1.1 with
  | none => (none, r1.2)
  | some w1 =>
    match w1.Write 0 1 with
    | none => (none, r1.2 + 1)
    | some w2 => (w2.Write x P.toNat, r1.2 + 2)

theorem golombRiceEncodeWithSteps_spec (w : BitStreamWriter) (P : UInt8) (x : UInt64) (hP : P.toNat < 64) :
    (golombRiceEncodeWithSteps w P x).1 = GolombRiceEncode w P x ∧
    (golombRiceEncodeWithSteps w P x).2 ≤ x.toNat / 2 ^ P.toNat / 64 + 3 := by
  have hq : (x >>> P.toUInt64).toNat = x.toNat / 2 ^ P.toNat := by
    rw [UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
    simp only [UInt8.toNat_toUInt64, Nat.mod_eq_of_lt hP]
  have ho := onesLoopWithSteps_spec ((x >>> P.toUInt64).toNat / 64 + 1) w (x >>> P.toUInt64)
  have hle : (onesLoopWithSteps ((x >>> P.toUInt64).toNat / 64 + 1) w (x >>> P.toUInt64)).2 ≤
      x.toNat / 2 ^ P.toNat / 64 + 1 := by
    have h2 := ho.2
    rw [← hq]
    exact h2
  unfold golombRiceEncodeWithSteps GolombRiceEncode
  cases h1 : (onesLoopWithSteps ((x >>> P.toUInt64).toNat / 64 + 1) w (x >>> P.toUInt64)).1 with
  | none =>
    have ho1 : onesLoop ((x >>> P.toUInt64).toNat / 64 + 1) w (x >>> P.toUInt64) = none := by rw [← ho.1, h1]
    simp only [h1, ho1, Option.bind_eq_bind, Option.bind_none]
    exact ⟨trivial, by omega⟩
  | some w1 =>
    have ho1 : onesLoop ((x >>> P.toUInt64).toNat / 64 + 1) w (x >>> P.toUInt64) = some w1 := by rw [← ho.1, h1]
    simp only [h1, ho1, Option.bind_eq_bind, Option.bind_some]
    cases h2 : w1.Write 0 1 with
    | none =>
      simp only [Option.bind_none]
      exact ⟨trivial, by omega⟩
    | some w2 =>
      simp only [Option.bind_some]
      exact ⟨trivial, by omega⟩

def encodeLoopWithSteps (P : UInt8) : List UInt64 → BitStreamWriter → UInt64 → Option BitStreamWriter × Nat × Nat
  | [], w, _ => (some w, 0, 0)
  | value :: values, w, last_value =>
    let delta := value - last_value
    let r1 := golombRiceEncodeWithSteps w P delta
    match r1.1 with
    | none => (none, 1, r1.2)
    | some w1 =>
      let r2 := encodeLoopWithSteps P values w1 value
      (r2.1, r2.2.1 + 1, r1.2 + r2.2.2)

theorem encodeLoopWithSteps_spec (P : UInt8) (hP : P.toNat < 64) :
    ∀ (vals : List UInt64) (w : BitStreamWriter) (last : UInt64),
      vals.Pairwise (· ≤ ·) → (∀ v ∈ vals, last ≤ v) →
      (encodeLoopWithSteps P vals w last).1 = encodeLoop P vals w last ∧
      (encodeLoopWithSteps P vals w last).2.1 ≤ vals.length ∧
      (encodeLoopWithSteps P vals w last).2.2 ≤
        listSum (deltas last.toNat (vals.map UInt64.toNat)) / 2 ^ P.toNat / 64 + 3 * vals.length
  | [], _, _, _, _ => ⟨rfl, Nat.le_refl 0, Nat.zero_le _⟩
  | v :: vs, w, last, hp, hl => by
    rw [List.pairwise_cons] at hp
    have hlv : last ≤ v := hl v List.mem_cons_self
    have hg := golombRiceEncodeWithSteps_spec w P (v - last) hP
    have hd : (v - last).toNat = v.toNat - last.toNat := UInt64.toNat_sub_of_le v last hlv
    unfold encodeLoopWithSteps encodeLoop
    cases h1 : (golombRiceEncodeWithSteps w P (v - last)).1 with
    | none =>
      have hg1 : GolombRiceEncode w P (v - last) = none := by rw [← hg.1, h1]
      simp only [h1, hg1, Option.bind_eq_bind, Option.bind_none, List.length_cons, List.map_cons, deltas, listSum]
      have hdiv : (v.toNat - last.toNat) / 2 ^ P.toNat / 64 ≤
          (v.toNat - last.toNat + listSum (deltas v.toNat (vs.map UInt64.toNat))) / 2 ^ P.toNat / 64 :=
        Nat.div_le_div_right (Nat.div_le_div_right (Nat.le_add_right _ _))
      rw [hd] at hg
      exact ⟨trivial, Nat.succ_le_succ (Nat.zero_le _), by omega⟩
    | some w1 =>
      have hg1 : GolombRiceEncode w P (v - last) = some w1 := by rw [← hg.1, h1]
      have ih := encodeLoopWithSteps_spec P hP vs w1 v hp.2 hp.1
      simp only [h1, hg1, Option.bind_eq_bind, Option.bind_some, List.length_cons, List.map_cons, deltas, listSum]
      have hdiv1 := div_add_div_le (v.toNat - last.toNat) (listSum (deltas v.toNat (vs.map UInt64.toNat))) (2 ^ P.toNat)
      have hdiv2 := div_add_div_le ((v.toNat - last.toNat) / 2 ^ P.toNat)
        (listSum (deltas v.toNat (vs.map UInt64.toNat)) / 2 ^ P.toNat) 64
      have hdiv3 := Nat.div_le_div_right (c := 64) hdiv1
      rw [hd] at hg
      exact ⟨ih.1, Nat.succ_le_succ ih.2.1, by omega⟩

theorem GCSFilter_encodeLoop_steps_bound (p : Params) (els : List (List UInt8))
    (hN : els.length < 2 ^ 32) (hP : p.m_P.toNat < 64) (w : BitStreamWriter) :
    let m_N := UInt32.ofNat els.length
    let m_F := m_N.toUInt64 * p.m_M.toUInt64
    (encodeLoopWithSteps p.m_P (BuildHashedSet p m_F els) w 0).1 =
      encodeLoop p.m_P (BuildHashedSet p m_F els) w 0 ∧
    (encodeLoopWithSteps p.m_P (BuildHashedSet p m_F els) w 0).2.1 ≤ els.length ∧
    (encodeLoopWithSteps p.m_P (BuildHashedSet p m_F els) w 0).2.2 ≤
      els.length * p.m_M.toNat / 2 ^ p.m_P.toNat / 64 + 3 * els.length := by
  intro m_N m_F
  have hs : (BuildHashedSet p m_F els).Pairwise (· ≤ ·) := GcsBuild.sort_sorted _
  have he := encodeLoopWithSteps_spec p.m_P hP (BuildHashedSet p m_F els) w 0 hs (fun _ _ => UInt64.zero_le)
  have hlen : (BuildHashedSet p m_F els).length = els.length := buildHashedSet_length p m_F els
  have hF : m_F.toNat = els.length * p.m_M.toNat := by
    simp only [m_F, m_N, UInt64.toNat_mul, UInt32.toNat_toUInt64, UInt32.toNat_ofNat']
    rw [Nat.mod_eq_of_lt hN]
    apply Nat.mod_eq_of_lt
    calc els.length * p.m_M.toNat < 2 ^ 32 * 2 ^ 32 := Nat.mul_lt_mul'' hN p.m_M.toNat_lt
      _ = 2 ^ 64 := by decide
  have hsortNat : ((BuildHashedSet p m_F els).map UInt64.toNat).Pairwise (· ≤ ·) := by
    rw [List.pairwise_map]
    exact hs.imp (fun h => UInt64.le_iff_toNat_le.mp h)
  have hleF : ∀ v ∈ (BuildHashedSet p m_F els).map UInt64.toNat, v ≤ m_F.toNat := by
    intro v hv
    rw [List.mem_map] at hv
    rcases hv with ⟨u, hu, rfl⟩
    unfold BuildHashedSet at hu
    rw [(GcsBuild.sort_perm _).mem_iff, List.mem_map] at hu
    rcases hu with ⟨e, _, rfl⟩
    exact fastRange64_le _ _
  have hsum := deltas_sum_le m_F.toNat 0 ((BuildHashedSet p m_F els).map UInt64.toNat)
    hsortNat (fun _ _ => Nat.zero_le _) hleF (Nat.zero_le _)
  have hdiv : listSum (deltas 0 ((BuildHashedSet p m_F els).map UInt64.toNat)) / 2 ^ p.m_P.toNat / 64 ≤
      els.length * p.m_M.toNat / 2 ^ p.m_P.toNat / 64 :=
    Nat.div_le_div_right (Nat.div_le_div_right (by omega))
  rw [hlen, show (0 : UInt64).toNat = 0 from rfl] at he
  exact ⟨he.1, he.2.1, Nat.le_trans he.2.2 (Nat.add_le_add_right hdiv _)⟩

def BASIC_4MWU_MAX_CODE_BITS : Nat :=
  MAX_BASIC_FILTER_ELEMENTS_4MWU * BASIC_FILTER_M.toNat / 2 ^ BASIC_FILTER_P.toNat +
  MAX_BASIC_FILTER_ELEMENTS_4MWU * (BASIC_FILTER_P.toNat + 1)

def BASIC_4MWU_MAX_ENCODED_BYTES : Nat :=
  5 + (BASIC_4MWU_MAX_CODE_BITS + 7) / 8

def BASIC_4MWU_MAX_ENCODE_WRITE_CALLS : Nat :=
  MAX_BASIC_FILTER_ELEMENTS_4MWU * BASIC_FILTER_M.toNat / 2 ^ BASIC_FILTER_P.toNat / 64 +
  3 * MAX_BASIC_FILTER_ELEMENTS_4MWU

def BASIC_4MWU_MAX_SORT_COMPARISONS : Nat :=
  MAX_BASIC_FILTER_ELEMENTS_4MWU * (MAX_BASIC_FILTER_ELEMENTS_4MWU - 1) / 2

theorem BlockFilter_4mwu_bounds (block_hash : List UInt8) (vtx vtxundo : List (List (List UInt8)))
    (hw : blockMinWeight vtx vtxundo ≤ MAX_BLOCK_WEIGHT) :
    ∃ f, BlockFilter block_hash vtx vtxundo = some f ∧
      f.m_N.toNat ≤ MAX_BASIC_FILTER_ELEMENTS_4MWU ∧
      (codeBits (BuildParams block_hash) f.m_F (BasicFilterElements vtx vtxundo)).length ≤ BASIC_4MWU_MAX_CODE_BITS ∧
      f.m_encoded.length ≤ BASIC_4MWU_MAX_ENCODED_BYTES ∧
      (buildHashedSetWithCost (BuildParams block_hash) f.m_F (BasicFilterElements vtx vtxundo)).2.1 ≤ MAX_BASIC_FILTER_ELEMENTS_4MWU ∧
      (buildHashedSetWithCost (BuildParams block_hash) f.m_F (BasicFilterElements vtx vtxundo)).2.2 ≤ BASIC_4MWU_MAX_SORT_COMPARISONS ∧
      (encodeLoopWithSteps (BuildParams block_hash).m_P
        (BuildHashedSet (BuildParams block_hash) ((UInt32.ofNat (BasicFilterElements vtx vtxundo).length).toUInt64 * (BuildParams block_hash).m_M.toUInt64) (BasicFilterElements vtx vtxundo))
        ⟨0, 0, writeCompactSize [] (UInt32.ofNat (BasicFilterElements vtx vtxundo).length).toUInt64⟩ 0).2.2 ≤ BASIC_4MWU_MAX_ENCODE_WRITE_CALLS := by
  have hcap := BasicFilterElements_4mwu_cap vtx vtxundo hw
  have hN : (BasicFilterElements vtx vtxundo).length < 2 ^ 32 := by
    simp only [MAX_BASIC_FILTER_ELEMENTS_4MWU, MAX_BLOCK_WEIGHT, MIN_NONEMPTY_OUTPUT_WEIGHT] at hcap
    omega
  have hP : (BuildParams block_hash).m_P.toNat < 64 := by
    show (19 : UInt8).toNat < 64
    decide
  obtain ⟨f, hbuild, hcb, _, henc5⟩ := GCSFilter_build_size_bound (BuildParams block_hash) (BasicFilterElements vtx vtxundo) hN hP
  obtain ⟨f', hbuild', _, _, hN', _, _⟩ := build_spec (BuildParams block_hash) (BasicFilterElements vtx vtxundo) hN hP
  have hfeq : f' = f := Option.some.inj (hbuild'.symm.trans hbuild)
  subst hfeq
  have hbhs := GCSFilter_buildHashedSetWithCost_spec (BuildParams block_hash) f'.m_F (BasicFilterElements vtx vtxundo)
  have henc := GCSFilter_encodeLoop_steps_bound (BuildParams block_hash) (BasicFilterElements vtx vtxundo) hN hP
    ⟨0, 0, writeCompactSize [] (UInt32.ofNat (BasicFilterElements vtx vtxundo).length).toUInt64⟩
  have hmono1 : (BasicFilterElements vtx vtxundo).length * BASIC_FILTER_M.toNat / 2 ^ BASIC_FILTER_P.toNat ≤
      MAX_BASIC_FILTER_ELEMENTS_4MWU * BASIC_FILTER_M.toNat / 2 ^ BASIC_FILTER_P.toNat :=
    Nat.div_le_div_right (Nat.mul_le_mul_right _ hcap)
  have hmono2 : (BasicFilterElements vtx vtxundo).length * (BASIC_FILTER_P.toNat + 1) ≤
      MAX_BASIC_FILTER_ELEMENTS_4MWU * (BASIC_FILTER_P.toNat + 1) :=
    Nat.mul_le_mul_right _ hcap
  have hmono3 : (BasicFilterElements vtx vtxundo).length * ((BasicFilterElements vtx vtxundo).length - 1) / 2 ≤
      BASIC_4MWU_MAX_SORT_COMPARISONS :=
    Nat.div_le_div_right (Nat.mul_le_mul hcap (Nat.sub_le_sub_right hcap 1))
  have hmono4 : (BasicFilterElements vtx vtxundo).length * BASIC_FILTER_M.toNat / 2 ^ BASIC_FILTER_P.toNat / 64 ≤
      MAX_BASIC_FILTER_ELEMENTS_4MWU * BASIC_FILTER_M.toNat / 2 ^ BASIC_FILTER_P.toNat / 64 :=
    Nat.div_le_div_right hmono1
  refine ⟨f', hbuild, by omega, ?_, ?_, by omega, Nat.le_trans hbhs.2.2.2.1 hmono3, ?_⟩
  · have hcb' : (codeBits (BuildParams block_hash) f'.m_F (BasicFilterElements vtx vtxundo)).length ≤
        (BasicFilterElements vtx vtxundo).length * BASIC_FILTER_M.toNat / 2 ^ BASIC_FILTER_P.toNat +
        (BasicFilterElements vtx vtxundo).length * (BASIC_FILTER_P.toNat + 1) := hcb
    exact Nat.le_trans hcb' (Nat.add_le_add hmono1 hmono2)
  · have henc5' : f'.m_encoded.length ≤ 5 +
        ((BasicFilterElements vtx vtxundo).length * BASIC_FILTER_M.toNat / 2 ^ BASIC_FILTER_P.toNat +
        (BasicFilterElements vtx vtxundo).length * (BASIC_FILTER_P.toNat + 1) + 7) / 8 := henc5
    exact Nat.le_trans henc5' (Nat.add_le_add_left (Nat.div_le_div_right (Nat.add_le_add_right (Nat.add_le_add hmono1 hmono2) 7)) 5)
  · have hencW : (encodeLoopWithSteps (BuildParams block_hash).m_P
        (BuildHashedSet (BuildParams block_hash) ((UInt32.ofNat (BasicFilterElements vtx vtxundo).length).toUInt64 * (BuildParams block_hash).m_M.toUInt64) (BasicFilterElements vtx vtxundo))
        ⟨0, 0, writeCompactSize [] (UInt32.ofNat (BasicFilterElements vtx vtxundo).length).toUInt64⟩ 0).2.2 ≤
        (BasicFilterElements vtx vtxundo).length * BASIC_FILTER_M.toNat / 2 ^ BASIC_FILTER_P.toNat / 64 +
        3 * (BasicFilterElements vtx vtxundo).length := henc.2.2
    exact Nat.le_trans hencW (Nat.add_le_add hmono4 (Nat.mul_le_mul_left 3 hcap))

theorem readLoop_remainingBits : ∀ (fuel : Nat) (r : BitStreamReader) (data : UInt64) (n : Nat)
    (d : UInt64) (r' : BitStreamReader),
    n ≤ fuel → ROk r → readLoop fuel r data n = some (d, r') →
    ROk r' ∧ remainingBits r' + n = remainingBits r
  | 0, r, data, n, d, r', hf, hr, heq => by
    have hn : n = 0 := by omega
    subst hn
    simp only [readLoop, Option.some.injEq, Prod.mk.injEq] at heq
    rw [← heq.2]
    exact ⟨hr, rfl⟩
  | fuel + 1, r, data, n, d, r', hf, hr, heq => by
    by_cases hn0 : n = 0
    · subst hn0
      simp only [readLoop, Nat.not_lt_zero, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at heq
      rw [← heq.2]
      exact ⟨hr, rfl⟩
    · unfold readLoop at heq
      simp only [show n > 0 by omega, ↓reduceIte] at heq
      by_cases h8 : r.m_offset = 8
      · simp only [h8, ↓reduceIte] at heq
        cases hs : r.m_istream with
        | nil =>
          simp only [hs, Option.bind_eq_bind, Option.bind_none] at heq
          cases heq
        | cons b s =>
          simp only [hs, Option.bind_eq_bind, Option.bind_some] at heq
          have hr1 : ROk ⟨b, 0 + min (8 - 0) n, s⟩ := by unfold ROk; simp only; omega
          have ih := readLoop_remainingBits fuel ⟨b, 0 + min (8 - 0) n, s⟩ _ (n - min (8 - 0) n) d r' (by omega) hr1 heq
          refine ⟨ih.1, ?_⟩
          simp only [remainingBits, h8, hs, List.length_cons] at ih ⊢
          omega
      · simp only [h8, ↓reduceIte, Option.bind_eq_bind, Option.bind_some] at heq
        have hoff : r.m_offset < 8 := by unfold ROk at hr; omega
        have hr1 : ROk ⟨r.m_buffer, r.m_offset + min (8 - r.m_offset) n, r.m_istream⟩ := by
          unfold ROk; simp only; omega
        have ih := readLoop_remainingBits fuel ⟨r.m_buffer, r.m_offset + min (8 - r.m_offset) n, r.m_istream⟩
          _ (n - min (8 - r.m_offset) n) d r' (by omega) hr1 heq
        refine ⟨ih.1, ?_⟩
        simp only [remainingBits] at ih ⊢
        omega

theorem bitStreamReader_Read_remainingBits (r : BitStreamReader) (n : Nat) (d : UInt64) (r' : BitStreamReader)
    (hr : ROk r) (h : r.Read n = some (d, r')) :
    ROk r' ∧ remainingBits r' + n = remainingBits r := by
  unfold BitStreamReader.Read at h
  split at h
  · cases h
  · exact readLoop_remainingBits n r 0 n d r' (Nat.le_refl n) hr h

def unaryLoopWithSteps : Nat → BitStreamReader → UInt64 → Option (UInt64 × BitStreamReader) × Nat
  | 0, _, _ => (none, 0)
  | fuel + 1, r, q =>
    match r.Read 1 with
    | none => (none, 1)
    | some (b, r') =>
      if b = 1 then
        let u := unaryLoopWithSteps fuel r' (q + 1)
        (u.1, u.2 + 1)
      else
        (some (q, r'), 1)

theorem unaryLoopWithSteps_spec : ∀ (fuel : Nat) (r : BitStreamReader) (q : UInt64),
    ROk r →
    (unaryLoopWithSteps fuel r q).1 = unaryLoop fuel r q ∧
    (∀ v r', (unaryLoopWithSteps fuel r q).1 = some (v, r') →
      ROk r' ∧ 1 ≤ (unaryLoopWithSteps fuel r q).2 ∧ remainingBits r' + (unaryLoopWithSteps fuel r q).2 = remainingBits r) ∧
    ((unaryLoopWithSteps fuel r q).1 = none → (unaryLoopWithSteps fuel r q).2 ≤ remainingBits r + 1)
  | 0, _, _, _ => ⟨rfl, fun _ _ h => (by cases h), fun _ => Nat.zero_le _⟩
  | fuel + 1, r, q, hr => by
    unfold unaryLoopWithSteps unaryLoop
    cases hread : r.Read 1 with
    | none =>
      simp only [Option.bind_eq_bind, Option.bind_none]
      exact ⟨trivial, fun _ _ h => (by cases h), fun _ => by omega⟩
    | some p =>
      rcases p with ⟨b, r1⟩
      obtain ⟨hr1, hrem1⟩ := bitStreamReader_Read_remainingBits r 1 b r1 hr hread
      simp only [Option.bind_eq_bind, Option.bind_some]
      by_cases hb : b = 1
      · simp only [hb, ↓reduceIte]
        have ih := unaryLoopWithSteps_spec fuel r1 (q + 1) hr1
        refine ⟨ih.1, ?_, ?_⟩
        · intro v r' hres
          obtain ⟨hr', h1, hrem2⟩ := ih.2.1 v r' hres
          exact ⟨hr', by omega, by omega⟩
        · intro hnone
          have := ih.2.2 hnone
          omega
      · simp only [hb, ↓reduceIte]
        refine ⟨trivial, ?_, fun h => (by cases h)⟩
        intro v r' hres
        injection hres with hp
        injection hp with _ hr'
        rw [← hr']
        exact ⟨hr1, Nat.le_refl 1, hrem1⟩

def golombRiceDecodeWithSteps (r : BitStreamReader) (P : UInt8) : Option (UInt64 × BitStreamReader) × Nat :=
  let u := unaryLoopWithSteps (remainingBits r + 1) r 0
  match u.1 with
  | none => (none, u.2)
  | some (q, r1) =>
    match r1.Read P.toNat with
    | none => (none, u.2 + 1)
    | some (rem, r2) => (some ((q <<< P.toUInt64) + rem, r2), u.2 + 1)

theorem golombRiceDecodeWithSteps_spec (r : BitStreamReader) (P : UInt8) (hr : ROk r) :
    (golombRiceDecodeWithSteps r P).1 = GolombRiceDecode r P ∧
    (∀ v r', (golombRiceDecodeWithSteps r P).1 = some (v, r') →
      ROk r' ∧
      remainingBits r' + (P.toNat + 1) ≤ remainingBits r ∧
      (golombRiceDecodeWithSteps r P).2 + remainingBits r' ≤ remainingBits r + 1) ∧
    ((golombRiceDecodeWithSteps r P).1 = none → (golombRiceDecodeWithSteps r P).2 ≤ remainingBits r + 1) := by
  have hu := unaryLoopWithSteps_spec (remainingBits r + 1) r 0 hr
  unfold golombRiceDecodeWithSteps GolombRiceDecode
  cases h1 : (unaryLoopWithSteps (remainingBits r + 1) r 0).1 with
  | none =>
    have hu1 : unaryLoop (remainingBits r + 1) r 0 = none := by rw [← hu.1, h1]
    simp only [h1, hu1, Option.bind_eq_bind, Option.bind_none]
    exact ⟨trivial, fun _ _ h => (by cases h), fun _ => hu.2.2 h1⟩
  | some p =>
    rcases p with ⟨q, r1⟩
    have hu1 : unaryLoop (remainingBits r + 1) r 0 = some (q, r1) := by rw [← hu.1, h1]
    obtain ⟨hr1, hge1, hrem1⟩ := hu.2.1 q r1 h1
    simp only [h1, hu1, Option.bind_eq_bind, Option.bind_some]
    cases h2 : r1.Read P.toNat with
    | none =>
      simp only [Option.bind_none]
      exact ⟨trivial, fun _ _ h => (by cases h), fun _ => by omega⟩
    | some p2 =>
      rcases p2 with ⟨rem, r2⟩
      obtain ⟨hr2, hrem2⟩ := bitStreamReader_Read_remainingBits r1 P.toNat rem r2 hr1 h2
      simp only [Option.bind_some]
      refine ⟨trivial, ?_, fun h => (by cases h)⟩
      intro v r' hres
      injection hres with hp
      injection hp with _ hr'
      rw [← hr']
      exact ⟨hr2, by omega, by omega⟩

def checkLoopWithSteps (P : UInt8) : Nat → BitStreamReader → Option BitStreamReader × Nat × Nat
  | 0, r => (some r, 0, 0)
  | i + 1, r =>
    let d := golombRiceDecodeWithSteps r P
    match d.1 with
    | none => (none, 1, d.2)
    | some (_, r1) =>
      let rest := checkLoopWithSteps P i r1
      (rest.1, rest.2.1 + 1, d.2 + rest.2.2)

theorem checkLoopWithSteps_spec (P : UInt8) : ∀ (n : Nat) (r : BitStreamReader),
    ROk r →
    (checkLoopWithSteps P n r).1 = checkLoop P n r ∧
    (checkLoopWithSteps P n r).2.1 ≤ n ∧
    (checkLoopWithSteps P n r).2.1 ≤ remainingBits r / (P.toNat + 1) + 1 ∧
    (checkLoopWithSteps P n r).2.2 ≤ remainingBits r + (checkLoopWithSteps P n r).2.1 ∧
    (∀ r', (checkLoopWithSteps P n r).1 = some r' → n * (P.toNat + 1) ≤ remainingBits r)
  | 0, r, _ => ⟨rfl, Nat.le_refl 0, Nat.zero_le _, Nat.zero_le _, fun _ _ => by simp⟩
  | i + 1, r, hr => by
    have hd := golombRiceDecodeWithSteps_spec r P hr
    unfold checkLoopWithSteps checkLoop
    cases h1 : (golombRiceDecodeWithSteps r P).1 with
    | none =>
      have hd1 : GolombRiceDecode r P = none := by rw [← hd.1, h1]
      simp only [h1, hd1, Option.bind_eq_bind, Option.bind_none]
      have hrc := hd.2.2 h1
      exact ⟨trivial, Nat.succ_le_succ (Nat.zero_le _), Nat.succ_le_succ (Nat.zero_le _), hrc, fun _ h => (by cases h)⟩
    | some p =>
      rcases p with ⟨v, r1⟩
      have hd1 : GolombRiceDecode r P = some (v, r1) := by rw [← hd.1, h1]
      obtain ⟨hr1, hstep, hrc⟩ := hd.2.1 v r1 h1
      have ih := checkLoopWithSteps_spec P i r1 hr1
      simp only [h1, hd1, Option.bind_eq_bind, Option.bind_some]
      have hdivStep : remainingBits r1 / (P.toNat + 1) + 1 ≤ remainingBits r / (P.toNat + 1) := by
        have h1' : (remainingBits r1 + (P.toNat + 1)) / (P.toNat + 1) = remainingBits r1 / (P.toNat + 1) + 1 :=
          Nat.add_div_right _ (Nat.succ_pos _)
        rw [← h1']
        exact Nat.div_le_div_right hstep
      refine ⟨ih.1, Nat.succ_le_succ ih.2.1, ?_, ?_, ?_⟩
      · omega
      · omega
      · intro r' hres
        have hrem := ih.2.2.2.2 r' hres
        rw [Nat.succ_mul]
        omega

theorem GCSFilter_decode_step_bound (params : Params) (stream : List UInt8) (m_N : Nat) :
    (checkLoopWithSteps params.m_P m_N ⟨0, 8, stream⟩).1 = checkLoop params.m_P m_N ⟨0, 8, stream⟩ ∧
    (checkLoopWithSteps params.m_P m_N ⟨0, 8, stream⟩).2.1 ≤ m_N ∧
    (checkLoopWithSteps params.m_P m_N ⟨0, 8, stream⟩).2.1 ≤ 8 * stream.length / (params.m_P.toNat + 1) + 1 ∧
    (checkLoopWithSteps params.m_P m_N ⟨0, 8, stream⟩).2.2 ≤
      8 * stream.length + (checkLoopWithSteps params.m_P m_N ⟨0, 8, stream⟩).2.1 ∧
    (∀ r', (checkLoopWithSteps params.m_P m_N ⟨0, 8, stream⟩).1 = some r' →
      m_N * (params.m_P.toNat + 1) ≤ 8 * stream.length) := by
  have h := checkLoopWithSteps_spec params.m_P m_N ⟨0, 8, stream⟩ (by unfold ROk; exact Nat.le_refl 8)
  have hrem : remainingBits ⟨0, 8, stream⟩ = 8 * stream.length := by simp [remainingBits]
  rw [hrem] at h
  exact h

def innerLoopWithSteps (hashes : List UInt64) (value : UInt64) : Nat → Nat → Sum Bool Nat × Nat
  | 0, idx => (.inr idx, 0)
  | fuel + 1, idx =>
    if idx = hashes.length then (.inl false, 1)
    else if hashes.getD idx 0 = value then (.inl true, 1)
    else if hashes.getD idx 0 > value then (.inr idx, 1)
    else
      let r := innerLoopWithSteps hashes value fuel (idx + 1)
      (r.1, r.2 + 1)

theorem innerLoopWithSteps_spec (hashes : List UInt64) (value : UInt64) :
    ∀ (fuel idx : Nat), idx ≤ hashes.length →
    (innerLoopWithSteps hashes value fuel idx).1 = innerLoop hashes value fuel idx ∧
    (∀ b, (innerLoopWithSteps hashes value fuel idx).1 = .inl b →
      (innerLoopWithSteps hashes value fuel idx).2 ≤ hashes.length - idx + 1) ∧
    (∀ idx', (innerLoopWithSteps hashes value fuel idx).1 = .inr idx' →
      idx ≤ idx' ∧ idx' ≤ hashes.length ∧ (innerLoopWithSteps hashes value fuel idx).2 ≤ (idx' - idx) + 1)
  | 0, idx, hidx => ⟨rfl, fun _ h => (by cases h), fun idx' h => (by
      injection h with e
      subst e
      exact ⟨Nat.le_refl _, hidx, by simp [innerLoopWithSteps]⟩)⟩
  | fuel + 1, idx, hidx => by
    unfold innerLoopWithSteps innerLoop
    by_cases h1 : idx = hashes.length
    · simp only [h1, ↓reduceIte]
      exact ⟨trivial, fun _ _ => by omega, fun _ h => (by cases h)⟩
    · simp only [h1, ↓reduceIte]
      by_cases h2 : hashes.getD idx 0 = value
      · simp only [h2, ↓reduceIte]
        exact ⟨trivial, fun _ _ => by omega, fun _ h => (by cases h)⟩
      · simp only [h2, ↓reduceIte]
        by_cases h3 : hashes.getD idx 0 > value
        · simp only [h3, ↓reduceIte]
          exact ⟨trivial, fun _ h => (by cases h), fun idx' h => (by
            injection h with e
            subst e
            exact ⟨Nat.le_refl _, hidx, by omega⟩)⟩
        · simp only [h3, ↓reduceIte]
          have ih := innerLoopWithSteps_spec hashes value fuel (idx + 1) (by omega)
          refine ⟨ih.1, ?_, ?_⟩
          · intro b hb
            have := ih.2.1 b hb
            omega
          · intro idx' hidx'
            obtain ⟨a1, a2, a3⟩ := ih.2.2 idx' hidx'
            exact ⟨by omega, a2, by omega⟩

def matchLoopWithSteps (P : UInt8) (hashes : List UInt64) :
    Nat → BitStreamReader → UInt64 → Nat → Option Bool × Nat × Nat × Nat
  | 0, _, _, _ => (some false, 0, 0, 0)
  | i + 1, r, value, idx =>
    let d := golombRiceDecodeWithSteps r P
    match d.1 with
    | none => (none, 1, d.2, 0)
    | some (delta, r1) =>
      let value' := value + delta
      let inner := innerLoopWithSteps hashes value' (hashes.length - idx + 1) idx
      match inner.1 with
      | .inl b => (some b, 1, d.2, inner.2)
      | .inr idx' =>
        let rest := matchLoopWithSteps P hashes i r1 value' idx'
        (rest.1, rest.2.1 + 1, d.2 + rest.2.2.1, inner.2 + rest.2.2.2)

theorem matchLoopWithSteps_spec (P : UInt8) (hashes : List UInt64) :
    ∀ (n : Nat) (r : BitStreamReader) (value : UInt64) (idx : Nat),
    ROk r → idx ≤ hashes.length →
    (matchLoopWithSteps P hashes n r value idx).1 = matchLoop P hashes n r value idx ∧
    (matchLoopWithSteps P hashes n r value idx).2.1 ≤ n ∧
    (matchLoopWithSteps P hashes n r value idx).2.1 ≤ remainingBits r / (P.toNat + 1) + 1 ∧
    (matchLoopWithSteps P hashes n r value idx).2.2.1 ≤ remainingBits r + (matchLoopWithSteps P hashes n r value idx).2.1 ∧
    (matchLoopWithSteps P hashes n r value idx).2.2.2 ≤ n + (hashes.length - idx)
  | 0, _, _, _, _, _ => ⟨rfl, Nat.le_refl 0, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩
  | i + 1, r, value, idx, hr, hidx => by
    have hd := golombRiceDecodeWithSteps_spec r P hr
    unfold matchLoopWithSteps matchLoop
    cases h1 : (golombRiceDecodeWithSteps r P).1 with
    | none =>
      have hd1 : GolombRiceDecode r P = none := by rw [← hd.1, h1]
      simp only [h1, hd1, Option.bind_eq_bind, Option.bind_none]
      exact ⟨trivial, Nat.succ_le_succ (Nat.zero_le _), Nat.succ_le_succ (Nat.zero_le _), hd.2.2 h1, Nat.zero_le _⟩
    | some p =>
      rcases p with ⟨delta, r1⟩
      have hd1 : GolombRiceDecode r P = some (delta, r1) := by rw [← hd.1, h1]
      obtain ⟨hr1, hstep, hrc⟩ := hd.2.1 delta r1 h1
      have hi := innerLoopWithSteps_spec hashes (value + delta) (hashes.length - idx + 1) idx hidx
      simp only [h1, hd1, Option.bind_eq_bind, Option.bind_some]
      cases h2 : (innerLoopWithSteps hashes (value + delta) (hashes.length - idx + 1) idx).1 with
      | inl b =>
        have hi1 : innerLoop hashes (value + delta) (hashes.length - idx + 1) idx = .inl b := by rw [← hi.1, h2]
        simp only [hi1]
        have hcmps := hi.2.1 b h2
        exact ⟨trivial, Nat.succ_le_succ (Nat.zero_le _), Nat.succ_le_succ (Nat.zero_le _), by omega, by omega⟩
      | inr idx' =>
        have hi1 : innerLoop hashes (value + delta) (hashes.length - idx + 1) idx = .inr idx' := by rw [← hi.1, h2]
        obtain ⟨hiLe1, hiLe2, hcmps⟩ := hi.2.2 idx' h2
        have ih := matchLoopWithSteps_spec P hashes i r1 (value + delta) idx' hr1 hiLe2
        simp only [hi1]
        have hdivStep : remainingBits r1 / (P.toNat + 1) + 1 ≤ remainingBits r / (P.toNat + 1) := by
          have h1' : (remainingBits r1 + (P.toNat + 1)) / (P.toNat + 1) = remainingBits r1 / (P.toNat + 1) + 1 :=
            Nat.add_div_right _ (Nat.succ_pos _)
          rw [← h1']
          exact Nat.div_le_div_right hstep
        refine ⟨ih.1, Nat.succ_le_succ ih.2.1, ?_, ?_, ?_⟩
        · omega
        · omega
        · omega

theorem GCSFilter_matchInternal_step_bound (f : GCSFilter) (hashes : List UInt64) (stream : List UInt8)
    (hcs : readCompactSize f.m_encoded true = some (f.m_N.toUInt64, stream)) :
    (matchLoopWithSteps f.m_params.m_P hashes f.m_N.toNat ⟨0, 8, stream⟩ 0 0).1 = f.MatchInternal hashes ∧
    (matchLoopWithSteps f.m_params.m_P hashes f.m_N.toNat ⟨0, 8, stream⟩ 0 0).2.1 ≤ f.m_N.toNat ∧
    (matchLoopWithSteps f.m_params.m_P hashes f.m_N.toNat ⟨0, 8, stream⟩ 0 0).2.1 ≤
      8 * stream.length / (f.m_params.m_P.toNat + 1) + 1 ∧
    (matchLoopWithSteps f.m_params.m_P hashes f.m_N.toNat ⟨0, 8, stream⟩ 0 0).2.2.1 ≤
      8 * stream.length + (matchLoopWithSteps f.m_params.m_P hashes f.m_N.toNat ⟨0, 8, stream⟩ 0 0).2.1 ∧
    (matchLoopWithSteps f.m_params.m_P hashes f.m_N.toNat ⟨0, 8, stream⟩ 0 0).2.2.2 ≤
      f.m_N.toNat + hashes.length := by
  have hm := matchLoopWithSteps_spec f.m_params.m_P hashes f.m_N.toNat ⟨0, 8, stream⟩ 0 0
    (by unfold ROk; exact Nat.le_refl 8) (Nat.zero_le _)
  have hrem : remainingBits ⟨0, 8, stream⟩ = 8 * stream.length := by simp [remainingBits]
  rw [hrem, Nat.sub_zero] at hm
  unfold GCSFilter.MatchInternal
  rw [hcs]
  simp only [Option.bind_eq_bind, Option.bind_some, ne_eq, not_true_eq_false, ↓reduceIte]
  exact hm

theorem GCSFilter_match_step_bound (f : GCSFilter) (element : List UInt8) (stream : List UInt8)
    (hcs : readCompactSize f.m_encoded true = some (f.m_N.toUInt64, stream)) :
    (matchLoopWithSteps f.m_params.m_P [HashToRange f.m_params f.m_F element] f.m_N.toNat ⟨0, 8, stream⟩ 0 0).1 =
      f.Match element ∧
    (matchLoopWithSteps f.m_params.m_P [HashToRange f.m_params f.m_F element] f.m_N.toNat ⟨0, 8, stream⟩ 0 0).2.1 ≤
      f.m_N.toNat ∧
    (matchLoopWithSteps f.m_params.m_P [HashToRange f.m_params f.m_F element] f.m_N.toNat ⟨0, 8, stream⟩ 0 0).2.1 ≤
      8 * stream.length / (f.m_params.m_P.toNat + 1) + 1 ∧
    (matchLoopWithSteps f.m_params.m_P [HashToRange f.m_params f.m_F element] f.m_N.toNat ⟨0, 8, stream⟩ 0 0).2.2.1 ≤
      8 * stream.length +
        (matchLoopWithSteps f.m_params.m_P [HashToRange f.m_params f.m_F element] f.m_N.toNat ⟨0, 8, stream⟩ 0 0).2.1 ∧
    (matchLoopWithSteps f.m_params.m_P [HashToRange f.m_params f.m_F element] f.m_N.toNat ⟨0, 8, stream⟩ 0 0).2.2.2 ≤
      f.m_N.toNat + 1 := by
  simpa [GCSFilter.Match] using
    GCSFilter_matchInternal_step_bound f [HashToRange f.m_params f.m_F element] stream hcs

theorem GCSFilter_matchAny_step_bound (f : GCSFilter) (queries : List (List UInt8)) (stream : List UInt8)
    (hcs : readCompactSize f.m_encoded true = some (f.m_N.toUInt64, stream)) :
    let qh := buildHashedSetWithCost f.m_params f.m_F queries
    let ml := matchLoopWithSteps f.m_params.m_P qh.1 f.m_N.toNat ⟨0, 8, stream⟩ 0 0
    ml.1 = f.MatchAny queries ∧
    qh.2.1 = queries.length ∧
    qh.2.2 ≤ queries.length * (queries.length - 1) / 2 ∧
    ml.2.1 ≤ f.m_N.toNat ∧
    ml.2.1 ≤ 8 * stream.length / (f.m_params.m_P.toNat + 1) + 1 ∧
    ml.2.2.1 ≤ 8 * stream.length + ml.2.1 ∧
    ml.2.2.2 ≤ f.m_N.toNat + queries.length := by
  have hq := GCSFilter_buildHashedSetWithCost_spec f.m_params f.m_F queries
  have hm := GCSFilter_matchInternal_step_bound f (BuildHashedSet f.m_params f.m_F queries) stream hcs
  rw [buildHashedSet_length] at hm
  simp only [hq.1, GCSFilter.MatchAny]
  exact ⟨hm.1, hq.2.2.1, hq.2.2.2.1, hm.2.1, hm.2.2.1, hm.2.2.2.1, hm.2.2.2.2⟩

def insertTotalWordWrites (f : CRollingBloomFilter) (vKey : List UInt8) : Nat :=
  (insertWithCost f vKey).2.2.1 + (insertWithCost f vKey).2.2.2

theorem CRollingBloomFilter_mainnet_contains_bounds (f : CRollingBloomFilter) (vKey : List UInt8)
    (hhf : f.nHashFuncs.toNat = 20) :
    (containsWithCost f vKey).2.1 ≤ 20 ∧ (containsWithCost f vKey).2.2 ≤ 40 := by
  have h := CRollingBloomFilter_containsWithCost_spec f vKey
  omega

theorem CRollingBloomFilter_mainnet_insert_no_rollover_bound (f : CRollingBloomFilter) (vKey : List UInt8)
    (h : f.nHashFuncs.toNat = 20 ∧ f.nEntriesThisGeneration ≠ f.nEntriesPerGeneration) :
    insertTotalWordWrites f vKey ≤ 40 := by
  unfold insertTotalWordWrites
  have hspec := (CRollingBloomFilter_insertWithCost_spec f vKey).2.2.2.2.2 h.2
  omega

theorem CRollingBloomFilter_mainnet_insert_no_rollover_witness :
    ∃ (p : CRollingBloomFilter × List UInt8),
      (p.1.nHashFuncs.toNat = 20 ∧ p.1.nEntriesThisGeneration ≠ p.1.nEntriesPerGeneration) ∧
      insertTotalWordWrites p.1 p.2 = 40 := by
  let f := CRollingBloomFilter.new RECENT_REJECTS_ELEMENTS RECENT_REJECTS_HASH_FUNCS RECENT_REJECTS_FILTER_BITS 0
  have hfp := (CRollingBloomFilter_mainnet_footprints 0 []).1
  have hhf : f.nHashFuncs.toNat = 20 := hfp.2.2.1
  have hne : f.nEntriesThisGeneration ≠ f.nEntriesPerGeneration := by
    have h0 : f.nEntriesThisGeneration = 0 := rfl
    rw [h0, hfp.2.2.2]
    omega
  have hspec := (CRollingBloomFilter_insertWithCost_spec f []).2.2.2.2.2 hne
  refine ⟨(f, []), ⟨hhf, hne⟩, ?_⟩
  dsimp only [insertTotalWordWrites]
  rw [hspec.2, hhf]

private theorem insertTotalWordWrites_le_of_shape (f : CRollingBloomFilter) (vKey : List UInt8)
    (W H : Nat) (hsz : f.data.size = W) (heven : W % 2 = 0) (hhf : f.nHashFuncs.toNat = H) :
    insertTotalWordWrites f vKey ≤ W + 2 * H := by
  unfold insertTotalWordWrites
  have hspec := CRollingBloomFilter_insertWithCost_spec f vKey
  by_cases hc : f.nEntriesThisGeneration = f.nEntriesPerGeneration
  · have hroll := (hspec.2.2.2.2.1 hc).2.1 (by omega)
    omega
  · have hno := (hspec.2.2.2.2.2 hc).2
    omega

private theorem insertTotalWordWrites_rollover_witness_of_new
    (nElements : UInt32) (hFuncs : Int) (nFilterBits : UInt32) (W H : Nat)
    (hsz : (CRollingBloomFilter.new nElements hFuncs nFilterBits 0).data.size = W)
    (heven : W % 2 = 0)
    (hhf : (CRollingBloomFilter.new nElements hFuncs nFilterBits 0).nHashFuncs.toNat = H) :
    ∃ (p : CRollingBloomFilter × List UInt8),
      (p.1.data.size = W ∧ p.1.nHashFuncs.toNat = H) ∧
      insertTotalWordWrites p.1 p.2 = W + 2 * H := by
  let f0 := CRollingBloomFilter.new nElements hFuncs nFilterBits 0
  let f := { f0 with nEntriesThisGeneration := f0.nEntriesPerGeneration }
  have hspec := CRollingBloomFilter_insertWithCost_spec f []
  have hszf : f.data.size = W := hsz
  have hhff : f.nHashFuncs.toNat = H := hhf
  have hroll := (hspec.2.2.2.2.1 rfl).2.1 (by rw [hszf]; exact heven)
  refine ⟨(f, []), ⟨hszf, hhff⟩, ?_⟩
  dsimp only [insertTotalWordWrites]
  rw [hroll, hspec.2.2.2.1, hszf, hhff]

theorem CRollingBloomFilter_recent_rejects_rollover_bound (f : CRollingBloomFilter) (vKey : List UInt8)
    (h : f.data.size = 161750 ∧ f.nHashFuncs.toNat = 20) :
    insertTotalWordWrites f vKey ≤ 161790 :=
  insertTotalWordWrites_le_of_shape f vKey 161750 20 h.1 rfl h.2

theorem CRollingBloomFilter_recent_rejects_rollover_witness :
    ∃ (p : CRollingBloomFilter × List UInt8),
      (p.1.data.size = 161750 ∧ p.1.nHashFuncs.toNat = 20) ∧
      insertTotalWordWrites p.1 p.2 = 161790 := by
  have hfp := (CRollingBloomFilter_mainnet_footprints 0 []).1
  exact insertTotalWordWrites_rollover_witness_of_new
    RECENT_REJECTS_ELEMENTS RECENT_REJECTS_HASH_FUNCS RECENT_REJECTS_FILTER_BITS
    161750 20 hfp.1 rfl hfp.2.2.1

theorem CRollingBloomFilter_recent_confirmed_rollover_bound (f : CRollingBloomFilter) (vKey : List UInt8)
    (h : f.data.size = 64700 ∧ f.nHashFuncs.toNat = 20) :
    insertTotalWordWrites f vKey ≤ 64740 :=
  insertTotalWordWrites_le_of_shape f vKey 64700 20 h.1 rfl h.2

theorem CRollingBloomFilter_recent_confirmed_rollover_witness :
    ∃ (p : CRollingBloomFilter × List UInt8),
      (p.1.data.size = 64700 ∧ p.1.nHashFuncs.toNat = 20) ∧
      insertTotalWordWrites p.1 p.2 = 64740 := by
  have hfp := (CRollingBloomFilter_mainnet_footprints 0 []).2.2.1
  exact insertTotalWordWrites_rollover_witness_of_new
    RECENT_CONFIRMED_ELEMENTS RECENT_CONFIRMED_HASH_FUNCS RECENT_CONFIRMED_FILTER_BITS
    64700 20 hfp.1 rfl hfp.2.2.1

theorem CRollingBloomFilter_tx_inv_known_rollover_bound (f : CRollingBloomFilter) (vKey : List UInt8)
    (h : f.data.size = 67396 ∧ f.nHashFuncs.toNat = 20) :
    insertTotalWordWrites f vKey ≤ 67436 :=
  insertTotalWordWrites_le_of_shape f vKey 67396 20 h.1 rfl h.2

theorem CRollingBloomFilter_tx_inv_known_rollover_witness :
    ∃ (p : CRollingBloomFilter × List UInt8),
      (p.1.data.size = 67396 ∧ p.1.nHashFuncs.toNat = 20) ∧
      insertTotalWordWrites p.1 p.2 = 67436 := by
  have hfp := (CRollingBloomFilter_mainnet_footprints 0 []).2.2.2
  exact insertTotalWordWrites_rollover_witness_of_new
    TX_INV_KNOWN_ELEMENTS TX_INV_KNOWN_HASH_FUNCS TX_INV_KNOWN_FILTER_BITS
    67396 20 hfp.1 rfl hfp.2.2.1

def BASIC_4MWU_MAX_PAYLOAD_BYTES : Nat :=
  (BASIC_4MWU_MAX_CODE_BITS + 7) / 8

def BASIC_4MWU_MAX_DECODE_READ_CALLS : Nat :=
  8 * BASIC_4MWU_MAX_PAYLOAD_BYTES + MAX_BASIC_FILTER_ELEMENTS_4MWU

def BASIC_4MWU_MATCH_SINGLE_MAX_COMPARISONS : Nat :=
  MAX_BASIC_FILTER_ELEMENTS_4MWU + 1

theorem GCSFilter_4mwu_decode_read_bound (params : Params) (stream : List UInt8) (m_N : Nat)
    (hN : m_N ≤ MAX_BASIC_FILTER_ELEMENTS_4MWU)
    (hS : stream.length ≤ BASIC_4MWU_MAX_PAYLOAD_BYTES) :
    (checkLoopWithSteps params.m_P m_N ⟨0, 8, stream⟩).2.2 ≤ BASIC_4MWU_MAX_DECODE_READ_CALLS := by
  have h := GCSFilter_decode_step_bound params stream m_N
  unfold BASIC_4MWU_MAX_DECODE_READ_CALLS
  omega

theorem GCSFilter_4mwu_match_single_bound (f : GCSFilter) (element : List UInt8) (stream : List UInt8)
    (hcs : readCompactSize f.m_encoded true = some (f.m_N.toUInt64, stream))
    (hN : f.m_N.toNat ≤ MAX_BASIC_FILTER_ELEMENTS_4MWU) :
    (matchLoopWithSteps f.m_params.m_P [HashToRange f.m_params f.m_F element] f.m_N.toNat ⟨0, 8, stream⟩ 0 0).2.2.2 ≤
      BASIC_4MWU_MATCH_SINGLE_MAX_COMPARISONS := by
  have h := (GCSFilter_match_step_bound f element stream hcs).2.2.2.2
  unfold BASIC_4MWU_MATCH_SINGLE_MAX_COMPARISONS
  omega

theorem CRollingBloomFilter_recent_rejects_words (randTweak : UInt32) (keys : List (List UInt8)) :
    (keys.foldl CRollingBloomFilter.insert
      (CRollingBloomFilter.new RECENT_REJECTS_ELEMENTS RECENT_REJECTS_HASH_FUNCS RECENT_REJECTS_FILTER_BITS randTweak)).data.size = 161750 :=
  (CRollingBloomFilter_mainnet_footprints randTweak keys).1.1

theorem CRollingBloomFilter_recent_rejects_bytes (randTweak : UInt32) (keys : List (List UInt8)) :
    rollingDataBytes (keys.foldl CRollingBloomFilter.insert
      (CRollingBloomFilter.new RECENT_REJECTS_ELEMENTS RECENT_REJECTS_HASH_FUNCS RECENT_REJECTS_FILTER_BITS randTweak)) = 1294000 :=
  (CRollingBloomFilter_mainnet_footprints randTweak keys).1.2.1

theorem CRollingBloomFilter_recent_rejects_reconsiderable_words (randTweak : UInt32) (keys : List (List UInt8)) :
    (keys.foldl CRollingBloomFilter.insert
      (CRollingBloomFilter.new RECENT_REJECTS_RECONSIDERABLE_ELEMENTS RECENT_REJECTS_RECONSIDERABLE_HASH_FUNCS RECENT_REJECTS_RECONSIDERABLE_FILTER_BITS randTweak)).data.size = 161750 :=
  (CRollingBloomFilter_mainnet_footprints randTweak keys).2.1.1

theorem CRollingBloomFilter_recent_rejects_reconsiderable_bytes (randTweak : UInt32) (keys : List (List UInt8)) :
    rollingDataBytes (keys.foldl CRollingBloomFilter.insert
      (CRollingBloomFilter.new RECENT_REJECTS_RECONSIDERABLE_ELEMENTS RECENT_REJECTS_RECONSIDERABLE_HASH_FUNCS RECENT_REJECTS_RECONSIDERABLE_FILTER_BITS randTweak)) = 1294000 :=
  (CRollingBloomFilter_mainnet_footprints randTweak keys).2.1.2.1

theorem CRollingBloomFilter_recent_confirmed_words (randTweak : UInt32) (keys : List (List UInt8)) :
    (keys.foldl CRollingBloomFilter.insert
      (CRollingBloomFilter.new RECENT_CONFIRMED_ELEMENTS RECENT_CONFIRMED_HASH_FUNCS RECENT_CONFIRMED_FILTER_BITS randTweak)).data.size = 64700 :=
  (CRollingBloomFilter_mainnet_footprints randTweak keys).2.2.1.1

theorem CRollingBloomFilter_recent_confirmed_bytes (randTweak : UInt32) (keys : List (List UInt8)) :
    rollingDataBytes (keys.foldl CRollingBloomFilter.insert
      (CRollingBloomFilter.new RECENT_CONFIRMED_ELEMENTS RECENT_CONFIRMED_HASH_FUNCS RECENT_CONFIRMED_FILTER_BITS randTweak)) = 517600 :=
  (CRollingBloomFilter_mainnet_footprints randTweak keys).2.2.1.2.1

theorem CRollingBloomFilter_tx_inv_known_words (randTweak : UInt32) (keys : List (List UInt8)) :
    (keys.foldl CRollingBloomFilter.insert
      (CRollingBloomFilter.new TX_INV_KNOWN_ELEMENTS TX_INV_KNOWN_HASH_FUNCS TX_INV_KNOWN_FILTER_BITS randTweak)).data.size = 67396 :=
  (CRollingBloomFilter_mainnet_footprints randTweak keys).2.2.2.1

theorem CRollingBloomFilter_tx_inv_known_bytes (randTweak : UInt32) (keys : List (List UInt8)) :
    rollingDataBytes (keys.foldl CRollingBloomFilter.insert
      (CRollingBloomFilter.new TX_INV_KNOWN_ELEMENTS TX_INV_KNOWN_HASH_FUNCS TX_INV_KNOWN_FILTER_BITS randTweak)) = 539168 :=
  (CRollingBloomFilter_mainnet_footprints randTweak keys).2.2.2.2.1

theorem CRollingBloomFilter_mainnet_contains_hashes_bound (f : CRollingBloomFilter) (vKey : List UInt8)
    (hhf : f.nHashFuncs.toNat = 20) :
    (containsWithCost f vKey).2.1 ≤ 20 :=
  (CRollingBloomFilter_mainnet_contains_bounds f vKey hhf).1

theorem CRollingBloomFilter_mainnet_contains_word_reads_bound (f : CRollingBloomFilter) (vKey : List UInt8)
    (hhf : f.nHashFuncs.toNat = 20) :
    (containsWithCost f vKey).2.2 ≤ 40 :=
  (CRollingBloomFilter_mainnet_contains_bounds f vKey hhf).2

theorem CRollingBloomFilter_mainnet_insert_no_rollover_bound_packed (p : CRollingBloomFilter × List UInt8)
    (h : p.1.nHashFuncs.toNat = 20 ∧ p.1.nEntriesThisGeneration ≠ p.1.nEntriesPerGeneration) :
    insertTotalWordWrites p.1 p.2 ≤ 40 :=
  CRollingBloomFilter_mainnet_insert_no_rollover_bound p.1 p.2 h

theorem CRollingBloomFilter_recent_rejects_rollover_bound_packed (p : CRollingBloomFilter × List UInt8)
    (h : p.1.data.size = 161750 ∧ p.1.nHashFuncs.toNat = 20) :
    insertTotalWordWrites p.1 p.2 ≤ 161790 :=
  CRollingBloomFilter_recent_rejects_rollover_bound p.1 p.2 h

theorem CRollingBloomFilter_recent_confirmed_rollover_bound_packed (p : CRollingBloomFilter × List UInt8)
    (h : p.1.data.size = 64700 ∧ p.1.nHashFuncs.toNat = 20) :
    insertTotalWordWrites p.1 p.2 ≤ 64740 :=
  CRollingBloomFilter_recent_confirmed_rollover_bound p.1 p.2 h

theorem CRollingBloomFilter_tx_inv_known_rollover_bound_packed (p : CRollingBloomFilter × List UInt8)
    (h : p.1.data.size = 67396 ∧ p.1.nHashFuncs.toNat = 20) :
    insertTotalWordWrites p.1 p.2 ≤ 67436 :=
  CRollingBloomFilter_tx_inv_known_rollover_bound p.1 p.2 h

theorem BlockFilter_4mwu_code_bits_bound
    (x : List UInt8 × List (List (List UInt8)) × List (List (List UInt8)))
    (hw : blockMinWeight x.2.1 x.2.2 ≤ MAX_BLOCK_WEIGHT) :
    ∃ f, BlockFilter x.1 x.2.1 x.2.2 = some f ∧
      (codeBits (BuildParams x.1) f.m_F (BasicFilterElements x.2.1 x.2.2)).length ≤ BASIC_4MWU_MAX_CODE_BITS :=
  let ⟨f, hf, _, hcb, _, _, _, _⟩ := BlockFilter_4mwu_bounds x.1 x.2.1 x.2.2 hw
  ⟨f, hf, hcb⟩

theorem BlockFilter_4mwu_encoded_bytes_bound
    (x : List UInt8 × List (List (List UInt8)) × List (List (List UInt8)))
    (hw : blockMinWeight x.2.1 x.2.2 ≤ MAX_BLOCK_WEIGHT) :
    ∃ f, BlockFilter x.1 x.2.1 x.2.2 = some f ∧
      f.m_encoded.length ≤ BASIC_4MWU_MAX_ENCODED_BYTES :=
  let ⟨f, hf, _, _, henc, _, _, _⟩ := BlockFilter_4mwu_bounds x.1 x.2.1 x.2.2 hw
  ⟨f, hf, henc⟩

theorem BlockFilter_4mwu_encode_write_calls_bound (block_hash : List UInt8) (vtx vtxundo : List (List (List UInt8)))
    (hw : blockMinWeight vtx vtxundo ≤ MAX_BLOCK_WEIGHT) :
    (encodeLoopWithSteps (BuildParams block_hash).m_P
      (BuildHashedSet (BuildParams block_hash) ((UInt32.ofNat (BasicFilterElements vtx vtxundo).length).toUInt64 * (BuildParams block_hash).m_M.toUInt64) (BasicFilterElements vtx vtxundo))
      ⟨0, 0, writeCompactSize [] (UInt32.ofNat (BasicFilterElements vtx vtxundo).length).toUInt64⟩ 0).2.2 ≤ BASIC_4MWU_MAX_ENCODE_WRITE_CALLS :=
  let ⟨_, _, _, _, _, _, _, hwcalls⟩ := BlockFilter_4mwu_bounds block_hash vtx vtxundo hw
  hwcalls

theorem BlockFilter_4mwu_sort_comparisons_bound
    (x : List UInt8 × List (List (List UInt8)) × List (List (List UInt8)))
    (hw : blockMinWeight x.2.1 x.2.2 ≤ MAX_BLOCK_WEIGHT) :
    ∃ f, BlockFilter x.1 x.2.1 x.2.2 = some f ∧
      (buildHashedSetWithCost (BuildParams x.1) f.m_F (BasicFilterElements x.2.1 x.2.2)).2.2 ≤ BASIC_4MWU_MAX_SORT_COMPARISONS :=
  let ⟨f, hf, _, _, _, _, hsort, _⟩ := BlockFilter_4mwu_bounds x.1 x.2.1 x.2.2 hw
  ⟨f, hf, hsort⟩

theorem GCSFilter_4mwu_decode_read_bound_conj (params : Params) (stream : List UInt8) (m_N : Nat)
    (h : m_N ≤ MAX_BASIC_FILTER_ELEMENTS_4MWU ∧ stream.length ≤ BASIC_4MWU_MAX_PAYLOAD_BYTES) :
    (checkLoopWithSteps params.m_P m_N ⟨0, 8, stream⟩).2.2 ≤ BASIC_4MWU_MAX_DECODE_READ_CALLS :=
  GCSFilter_4mwu_decode_read_bound params stream m_N h.1 h.2

theorem GCSFilter_4mwu_match_single_bound_conj (f : GCSFilter) (element : List UInt8) (stream : List UInt8)
    (h : readCompactSize f.m_encoded true = some (f.m_N.toUInt64, stream) ∧
      f.m_N.toNat ≤ MAX_BASIC_FILTER_ELEMENTS_4MWU) :
    (matchLoopWithSteps f.m_params.m_P [HashToRange f.m_params f.m_F element] f.m_N.toNat ⟨0, 8, stream⟩ 0 0).2.2.2 ≤
      BASIC_4MWU_MATCH_SINGLE_MAX_COMPARISONS :=
  GCSFilter_4mwu_match_single_bound f element stream h.1 h.2

end FilterCostBounds
