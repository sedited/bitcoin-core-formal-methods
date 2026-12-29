import ConsensusSer
import Bloom.Core
import Bloom.Proof
import Bloom.WireSer

namespace BloomWireSer

open Bytes
open BloomCore
open Common.CompactSize (encode encodedLen readBytes)
open ConsensusSer (readVarBytes readUInt32LE)

/-! ### Wire size constraint characterization -/

/-- `isWithinSizeConstraintsWire` is definitionally identical to `CBloomFilter.IsWithinSizeConstraints`. -/
theorem isWithinSizeConstraintsWire_eq (f : CBloomFilter) :
    isWithinSizeConstraintsWire f = f.IsWithinSizeConstraints := rfl

/-- Exact boolean characterization of `isWithinSizeConstraintsWire`, matching Bitcoin Core's
    `CBloomFilter::IsWithinSizeConstraints()` (`src/common/bloom.cpp:98-101`). -/
theorem isWithinSizeConstraintsWire_iff (f : CBloomFilter) :
    isWithinSizeConstraintsWire f = true ↔
      f.vData.size ≤ BloomCore.MAX_BLOOM_FILTER_SIZE ∧ f.nHashFuncs ≤ BloomCore.MAX_HASH_FUNCS := by
  unfold isWithinSizeConstraintsWire
  rw [Bool.and_eq_true, decide_eq_true_iff, decide_eq_true_iff]

/-- Any filter within wire size constraints satisfies the `ConsensusSer.MAX_SIZE` CompactSize bound. -/
theorem isWithinSizeConstraintsWire_vData_le_max_size {f : CBloomFilter}
    (h : isWithinSizeConstraintsWire f = true) :
    f.vData.size ≤ ConsensusSer.MAX_SIZE := by
  have hle := ((isWithinSizeConstraintsWire_iff f).mp h).1
  unfold BloomCore.MAX_BLOOM_FILTER_SIZE at hle
  unfold ConsensusSer.MAX_SIZE
  omega

/-! ### Low-level helpers for `readVarBytes` canonicality and range check -/

private theorem writeCompactSize_eq_encode (n : UInt64) :
    ConsensusSer.writeCompactSize n = encode n.toNat := by
  rw [← Common.CompactSize.writeCompactSize_eq_encode]
  unfold ConsensusSer.writeCompactSize Common.CompactSize.writeCompactSize
    Common.CompactSize.serWriteData16 Common.CompactSize.serWriteData32 Common.CompactSize.serWriteData64
  split
  · simp
  · split
    · simp
    · split
      · simp
      · simp

private theorem readCompactSize_range_le {bs rest : List UInt8} {n : UInt64}
    (h : Common.CompactSize.readCompactSize bs true = some (n, rest)) :
    n.toNat ≤ ConsensusSer.MAX_SIZE := by
  rw [ConsensusSer.common_readCompactSize_eq] at h
  unfold ConsensusSer.readCompactSize at h
  split at h
  · cases h
  · next n' rest' _ =>
    split at h
    · cases h
    · next hnot =>
      injection h with hpair
      injection hpair with hn _
      subst hn
      simp only [Bool.true_and, decide_eq_true_eq] at hnot
      omega

private theorem readVarBytes_canonical {bs data rest : List UInt8}
    (h : readVarBytes bs = some (data, rest)) :
    bs = encode data.length ++ data ++ rest ∧ data.length ≤ ConsensusSer.MAX_SIZE := by
  unfold readVarBytes at h
  cases hcs : Common.CompactSize.readCompactSize bs true with
  | none => simp [hcs] at h
  | some p =>
    rcases p with ⟨len, bs1⟩
    simp only [hcs, Option.bind_eq_bind, Option.bind_some] at h
    rcases ConsensusSer.readBytes_some h with ⟨hbs1, hlen⟩
    have hrange : len.toNat ≤ ConsensusSer.MAX_SIZE := readCompactSize_range_le hcs
    have hcs' : ConsensusSer.readCompactSize bs true = some (len, bs1) := by
      rwa [← ConsensusSer.common_readCompactSize_eq]
    have hcan : bs = encode len.toNat ++ bs1 := by
      have := ConsensusSer.compactSize_canonical bs true len bs1 hcs'
      rwa [writeCompactSize_eq_encode] at this
    refine ⟨?_, ?_⟩
    · rw [hcan, hbs1, hlen, List.append_assoc]
    · rw [hlen]; exact hrange

/-! ### Roundtrip and canonicality theorems -/

/-- `CBloomFilter` wire serialization roundtrip: any filter whose `vData` length fits within
    Bitcoin Core's `MAX_SIZE` CompactSize limit deserializes back identically, preserving `rest`. -/
theorem bloomFilter_roundtrip (f : CBloomFilter) (rest : List UInt8)
    (hsize : f.vData.size ≤ ConsensusSer.MAX_SIZE) :
    unserializeBloomFilter (serializeBloomFilter f ++ rest) = some (f, rest) := by
  unfold unserializeBloomFilter serializeBloomFilter
  have hvar : readVarBytes
      ((encode f.vData.size ++ f.vData.toList) ++
        (le32bytes f.nHashFuncs ++ (le32bytes f.nTweak ++ ([f.nFlags] ++ rest)))) =
      some (f.vData.toList, le32bytes f.nHashFuncs ++ (le32bytes f.nTweak ++ ([f.nFlags] ++ rest))) := by
    have hser : encode f.vData.size ++ f.vData.toList = Bytes.serBytes f.vData.toList := by
      unfold encode Bytes.serBytes
      simp
    rw [hser]
    exact ConsensusSer.readVarBytes_serBytes f.vData.toList _ (by simpa using hsize)
  have hreassoc :
      encode f.vData.size ++ f.vData.toList ++ le32bytes f.nHashFuncs ++ le32bytes f.nTweak ++
          [f.nFlags] ++ rest =
      (encode f.vData.size ++ f.vData.toList) ++
        (le32bytes f.nHashFuncs ++ (le32bytes f.nTweak ++ ([f.nFlags] ++ rest))) := by
    simp [List.append_assoc]
  rw [hreassoc, hvar]
  simp only [Option.bind_eq_bind, Option.bind_some]
  rw [ConsensusSer.readUInt32LE_le32bytes]
  simp only [Option.bind_some]
  rw [ConsensusSer.readUInt32LE_le32bytes]
  simp only [Option.bind_some]
  have hflag : readBytes ([f.nFlags] ++ rest) 1 = some ([f.nFlags], rest) :=
    ConsensusSer.readBytes_append [f.nFlags] rest
  rw [hflag]
  rfl

/-- Corollary of `bloomFilter_roundtrip` for any filter satisfying `isWithinSizeConstraintsWire`. -/
theorem bloomFilter_roundtrip_within_constraints (f : CBloomFilter) (rest : List UInt8)
    (h : isWithinSizeConstraintsWire f = true) :
    unserializeBloomFilter (serializeBloomFilter f ++ rest) = some (f, rest) :=
  bloomFilter_roundtrip f rest (isWithinSizeConstraintsWire_vData_le_max_size h)

/-- Canonical encoding uniqueness: any byte stream accepted by `unserializeBloomFilter`
    begins with the unique canonical `serializeBloomFilter` bytes of the decoded filter,
    and the decoded `vData` size satisfies `ConsensusSer.MAX_SIZE`. -/
theorem bloomFilter_canonical {bs rest : List UInt8} {f : CBloomFilter}
    (h : unserializeBloomFilter bs = some (f, rest)) :
    bs = serializeBloomFilter f ++ rest ∧ f.vData.size ≤ ConsensusSer.MAX_SIZE := by
  unfold unserializeBloomFilter at h
  cases hv : readVarBytes bs with
  | none => simp [hv] at h
  | some p1 =>
    rcases p1 with ⟨vDataList, bs1⟩
    simp only [hv, Option.bind_eq_bind, Option.bind_some] at h
    cases hh : readUInt32LE bs1 with
    | none => simp [hh] at h
    | some p2 =>
      rcases p2 with ⟨nHashFuncs, bs2⟩
      simp only [hh, Option.bind_some] at h
      cases ht : readUInt32LE bs2 with
      | none => simp [ht] at h
      | some p3 =>
        rcases p3 with ⟨nTweak, bs3⟩
        simp only [ht, Option.bind_some] at h
        cases hf : readBytes bs3 1 with
        | none => simp [hf] at h
        | some p4 =>
          rcases p4 with ⟨flagBytes, bs4⟩
          simp only [hf, Option.bind_some] at h
          rcases readVarBytes_canonical hv with ⟨hbs, hlen⟩
          have hbs1 := ConsensusSer.readUInt32LE_some hh
          have hbs2 := ConsensusSer.readUInt32LE_some ht
          rcases ConsensusSer.readBytes_some hf with ⟨hbs3, hflen⟩
          match flagBytes, hflen with
          | [nFlags], _ =>
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl⟩
            refine ⟨?_, by simpa using hlen⟩
            unfold serializeBloomFilter
            rw [hbs, hbs1, hbs2, hbs3]
            simp [List.append_assoc]

/-- Injectivity of `serializeBloomFilter` on filters within `ConsensusSer.MAX_SIZE`. -/
theorem bloomFilter_serialize_injective {f₁ f₂ : CBloomFilter}
    (h₁ : f₁.vData.size ≤ ConsensusSer.MAX_SIZE)
    (h₂ : f₂.vData.size ≤ ConsensusSer.MAX_SIZE)
    (heq : serializeBloomFilter f₁ = serializeBloomFilter f₂) :
    f₁ = f₂ := by
  have hr₁ := bloomFilter_roundtrip f₁ [] h₁
  have hr₂ := bloomFilter_roundtrip f₂ [] h₂
  rw [heq] at hr₁
  rw [hr₁] at hr₂
  injection hr₂ with hpair
  injection hpair

/-! ### Wire size bounds -/

/-- Exact serialized byte length of a `CBloomFilter`. -/
theorem bloomFilter_wire_len (f : CBloomFilter) :
    (serializeBloomFilter f).length = encodedLen f.vData.size + f.vData.size + 9 := by
  unfold serializeBloomFilter
  simp only [List.length_append, Common.CompactSize.encode_length_eq, Array.length_toList,
    Bytes.le32bytes, List.length_cons, List.length_nil]

/-- Exact upper bound on the serialized wire size of any `CBloomFilter` satisfying
    `isWithinSizeConstraintsWire`:
    3 bytes (CompactSize for ≤ 36000 ≤ 65535) + 36000 bytes (`vData`) + 4 (`nHashFuncs`)
    + 4 (`nTweak`) + 1 (`nFlags`) = 36012 bytes. -/
theorem bloomFilter_wire_len_bound (f : CBloomFilter)
    (h : isWithinSizeConstraintsWire f = true) :
    (serializeBloomFilter f).length ≤ 3 + 36000 + 4 + 4 + 1 := by
  have hsize : f.vData.size ≤ 36000 := ((isWithinSizeConstraintsWire_iff f).mp h).1
  rw [bloomFilter_wire_len]
  have hcs : encodedLen f.vData.size ≤ 3 := by
    unfold encodedLen Bytes.compactSizeLen
    split
    · omega
    · split
      · omega
      · omega
  omega

/-- Tightness of the 36012-byte upper bound: a maximal valid filter achieves exact length 36012. -/
theorem bloomFilter_wire_len_tight :
    ∃ f : CBloomFilter,
      isWithinSizeConstraintsWire f = true ∧
      (serializeBloomFilter f).length = 3 + 36000 + 4 + 4 + 1 := by
  refine ⟨{ vData := Array.replicate 36000 0, nHashFuncs := 50, nTweak := 0, nFlags := 0 }, ?_, ?_⟩
  · rw [isWithinSizeConstraintsWire_iff]
    simp [BloomCore.MAX_BLOOM_FILTER_SIZE, BloomCore.MAX_HASH_FUNCS]
  · rw [bloomFilter_wire_len]
    simp only [Array.size_replicate]
    decide

/-! ### `CBloomFilter_no_false_negatives` preserved across wire serialization -/

private theorem foldl_modify_size (f : CBloomFilter) (vKey : List UInt8) (l : List Nat)
    (v : Array UInt8) :
    (l.foldl (fun vData i =>
      let nIndex := f.Hash (UInt32.ofNat i) vKey
      vData.modify (nIndex >>> 3).toNat (· ||| bitMask nIndex)) v).size = v.size := by
  induction l generalizing v with
  | nil => rfl
  | cons i l ih =>
    simp only [List.foldl_cons]
    rw [ih, Array.size_modify]

/-- `CBloomFilter.insert` preserves `vData.size`. -/
theorem bloomFilter_insert_vData_size (f : CBloomFilter) (vKey : List UInt8) :
    (f.insert vKey).vData.size = f.vData.size := by
  unfold CBloomFilter.insert
  split
  · rfl
  · exact foldl_modify_size f vKey _ f.vData

/-- `CBloomFilter.insert` preserves `nHashFuncs`. -/
theorem bloomFilter_insert_nHashFuncs (f : CBloomFilter) (vKey : List UInt8) :
    (f.insert vKey).nHashFuncs = f.nHashFuncs := by
  unfold CBloomFilter.insert
  split <;> rfl

/-- `CBloomFilter.insert` preserves `isWithinSizeConstraintsWire`. -/
theorem bloomFilter_insert_within_constraints (f : CBloomFilter) (vKey : List UInt8)
    (h : isWithinSizeConstraintsWire f = true) :
    isWithinSizeConstraintsWire (f.insert vKey) = true := by
  rw [isWithinSizeConstraintsWire_iff] at h ⊢
  rw [bloomFilter_insert_vData_size, bloomFilter_insert_nHashFuncs]
  exact h

/-- Iterated `CBloomFilter.insert` preserves `vData.size`. -/
theorem bloomFilter_foldl_insert_vData_size (f : CBloomFilter) (ks : List (List UInt8)) :
    (ks.foldl CBloomFilter.insert f).vData.size = f.vData.size := by
  induction ks generalizing f with
  | nil => rfl
  | cons k ks ih =>
    simp only [List.foldl_cons]
    rw [ih, bloomFilter_insert_vData_size]

/-- Iterated `CBloomFilter.insert` preserves `isWithinSizeConstraintsWire`. -/
theorem bloomFilter_foldl_insert_within_constraints (f : CBloomFilter) (ks : List (List UInt8))
    (h : isWithinSizeConstraintsWire f = true) :
    isWithinSizeConstraintsWire (ks.foldl CBloomFilter.insert f) = true := by
  induction ks generalizing f with
  | nil => exact h
  | cons k ks ih =>
    simp only [List.foldl_cons]
    exact ih (f.insert k) (bloomFilter_insert_within_constraints f k h)

/-- No false negatives across P2P wire serialization: inserting `vKey` followed by any list
    `later` of additional elements, serializing the resulting `CBloomFilter` to wire bytes,
    and unserializing back yields a filter `f'` with `f'.contains vKey = true`. -/
theorem bloomFilter_no_false_negatives_across_wire
    (f : CBloomFilter) (vKey : List UInt8) (later : List (List UInt8)) (rest : List UInt8)
    (hsize : f.vData.size ≤ ConsensusSer.MAX_SIZE) :
    ∃ f',
      unserializeBloomFilter
        (serializeBloomFilter (later.foldl CBloomFilter.insert (f.insert vKey)) ++ rest) =
        some (f', rest) ∧
      f'.contains vKey = true := by
  let fFinal := later.foldl CBloomFilter.insert (f.insert vKey)
  have hfinalSize : fFinal.vData.size ≤ ConsensusSer.MAX_SIZE := by
    dsimp only [fFinal]
    rw [bloomFilter_foldl_insert_vData_size, bloomFilter_insert_vData_size]
    exact hsize
  exact ⟨fFinal, bloomFilter_roundtrip fFinal rest hfinalSize,
    BloomProof.CBloomFilter_no_false_negatives f vKey later⟩

/-- Corollary of `bloomFilter_no_false_negatives_across_wire` under `isWithinSizeConstraintsWire`. -/
theorem bloomFilter_no_false_negatives_across_wire_within
    (f : CBloomFilter) (vKey : List UInt8) (later : List (List UInt8)) (rest : List UInt8)
    (h : isWithinSizeConstraintsWire f = true) :
    ∃ f',
      unserializeBloomFilter
        (serializeBloomFilter (later.foldl CBloomFilter.insert (f.insert vKey)) ++ rest) =
        some (f', rest) ∧
      f'.contains vKey = true :=
  bloomFilter_no_false_negatives_across_wire f vKey later rest
    (isWithinSizeConstraintsWire_vData_le_max_size h)

/-- End-to-end no-false-negatives-across-wire theorem starting from `CBloomFilter.new`
    (no external size precondition required). -/
theorem bloomFilter_no_false_negatives_across_wire_new
    (nElements : UInt32) (rateIsZero : Bool) (scaledFloor : Nat)
    (hashFuncsTrunc nTweak : UInt32) (nFlags : UInt8)
    (vKey : List UInt8) (later : List (List UInt8)) (rest : List UInt8) :
    let f0 := CBloomFilter.new nElements rateIsZero scaledFloor hashFuncsTrunc nTweak nFlags
    ∃ f',
      unserializeBloomFilter
        (serializeBloomFilter (later.foldl CBloomFilter.insert (f0.insert vKey)) ++ rest) =
        some (f', rest) ∧
      f'.contains vKey = true := by
  dsimp only
  exact bloomFilter_no_false_negatives_across_wire_within _ vKey later rest
    (BloomProof.CBloomFilter_new_within nElements rateIsZero scaledFloor hashFuncsTrunc nTweak nFlags)

/-- Outpoint specialization: `insertOutPoint` followed by wire roundtrip preserves `containsOutPoint`. -/
theorem bloomFilter_outPoint_no_false_negatives_across_wire
    (f : CBloomFilter) (hash : List UInt8) (n : UInt32) (later : List (List UInt8))
    (rest : List UInt8) (hsize : f.vData.size ≤ ConsensusSer.MAX_SIZE) :
    ∃ f',
      unserializeBloomFilter
        (serializeBloomFilter (later.foldl CBloomFilter.insert (f.insertOutPoint hash n)) ++ rest) =
        some (f', rest) ∧
      f'.containsOutPoint hash n = true :=
  bloomFilter_no_false_negatives_across_wire f (outPointBytes hash n) later rest hsize

/-! ### Bitcoin Core `src/test/bloom_tests.cpp:59` test vector -/

/-- Exact wire byte vector from Bitcoin Core `src/test/bloom_tests.cpp:59`. -/
def coreBloomVector : List UInt8 :=
  [0x03, 0x61, 0x4e, 0x9b, 0x05, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x01]

/-- Decoded `CBloomFilter` corresponding to `coreBloomVector`. -/
def coreBloomFilter : CBloomFilter :=
  { vData := #[0x61, 0x4e, 0x9b], nHashFuncs := 5, nTweak := 0, nFlags := 1 }

/-- Kernel-verified match on Bitcoin Core's `src/test/bloom_tests.cpp:59` vector:
    `unserializeBloomFilter` decodes `coreBloomVector` to `coreBloomFilter` with empty remainder,
    `serializeBloomFilter` reproduces the exact byte vector, and the filter satisfies
    `isWithinSizeConstraintsWire`. -/
theorem bloomFilter_vector_match :
    unserializeBloomFilter coreBloomVector = some (coreBloomFilter, []) ∧
    serializeBloomFilter coreBloomFilter = coreBloomVector ∧
    isWithinSizeConstraintsWire coreBloomFilter = true := by
  refine ⟨?_, ?_, ?_⟩
  · rfl
  · rfl
  · decide

end BloomWireSer
