import CmpctBlock

namespace CmpctBlock

theorem fixBytes32_length (bs : List UInt8) : (fixBytes32 bs).length = 32 := by
  unfold fixBytes32
  rw [List.length_take, List.length_append, List.length_replicate]
  omega

theorem header_serialize_length (h : BlockHeader) : h.serialize.length = 80 := by
  unfold BlockHeader.serialize Bytes.le32bytes
  simp only [List.length_append, List.length_cons, List.length_nil, fixBytes32_length]

theorem shorttxid_mask_lt_pow48 : SHORTTXID_MASK.toNat < 2 ^ (SHORTTXIDS_LENGTH * 8) := by
  decide

theorem getShortID_lt_pow48 (k0 k1 : UInt64) (wtxid : List UInt8) :
    (getShortID k0 k1 wtxid).toNat < 2 ^ (SHORTTXIDS_LENGTH * 8) := by
  unfold getShortID
  rw [UInt64.toNat_and]
  have hle : (Common.SipHash.presaltedSipHash24 k0 k1 wtxid).toNat &&& SHORTTXID_MASK.toNat ≤ SHORTTXID_MASK.toNat :=
    Nat.and_le_right
  have hlt := shorttxid_mask_lt_pow48
  omega

theorem shortIDFor_lt_pow48 (c : CmpctBlock) (wtxid : List UInt8) :
    (c.shortIDFor wtxid).toNat < 2 ^ (SHORTTXIDS_LENGTH * 8) := by
  unfold CmpctBlock.shortIDFor
  exact getShortID_lt_pow48 _ _ wtxid

theorem makeCmpctBlock_spec (header : BlockHeader) (nonce : UInt64) (cb : TxRef) (rest : List TxRef) :
    ∃ c, makeCmpctBlock header nonce (cb :: rest) = some c ∧
      c.header = header ∧
      c.nonce = nonce ∧
      c.blockTxCount = (cb :: rest).length ∧
      c.prefilledtxn = [{ index := 0, tx := cb }] ∧
      c.shorttxids.length = rest.length ∧
      ∀ sid ∈ c.shorttxids, sid.toNat < 2 ^ (SHORTTXIDS_LENGTH * 8) := by
  refine ⟨_, rfl, rfl, rfl, ?_, rfl, ?_, ?_⟩
  · simp [CmpctBlock.blockTxCount]
  · simp
  · intro sid hmem
    simp only [List.mem_map] at hmem
    rcases hmem with ⟨tx, _, rfl⟩
    exact getShortID_lt_pow48 _ _ tx.wtxid

theorem makeCmpctBlock_shorttxids (header : BlockHeader) (nonce : UInt64) (cb : TxRef) (rest : List TxRef) :
    (makeCmpctBlock header nonce (cb :: rest)).map CmpctBlock.shorttxids =
      some (rest.map fun tx =>
        getShortID (fillShortTxIDSelector header nonce).1 (fillShortTxIDSelector header nonce).2 tx.wtxid) := rfl

theorem diffDecodeAux_spec (shift : Nat) (ds : List Nat) (vs : List UInt16)
    (h : diffDecodeAux shift ds = some vs) :
    List.Pairwise (· < ·) vs ∧ ∀ v ∈ vs, shift ≤ v.toNat := by
  induction ds generalizing shift vs with
  | nil =>
    simp [diffDecodeAux] at h
    subst h
    simp
  | cons n rest ih =>
    simp only [diffDecodeAux] at h
    split at h
    · cases h
    · next hle =>
      cases hrec : diffDecodeAux (shift + n + 1) rest with
      | none => simp [hrec] at h
      | some tail =>
        simp only [hrec, Option.some.injEq] at h
        subst h
        have ⟨hpw, hge⟩ := ih (shift + n + 1) tail hrec
        have hsn : (UInt16.ofNat (shift + n)).toNat = shift + n := by
          rw [UInt16.toNat_ofNat']
          have hmax : MAX_UINT16 = 65535 := rfl
          omega
        refine ⟨List.pairwise_cons.mpr ⟨?_, hpw⟩, ?_⟩
        · intro u hu
          have := hge u hu
          change (UInt16.ofNat (shift + n)).toNat < u.toNat
          omega
        · intro v hv
          rcases List.mem_cons.mp hv with rfl | hv'
          · omega
          · have := hge v hv'
            omega

theorem diffDecode_strictly_increasing (ds : List Nat) (vs : List UInt16)
    (h : diffDecode ds = some vs) : List.Pairwise (· < ·) vs :=
  (diffDecodeAux_spec 0 ds vs h).1

theorem diffDecode_diffEncodeAux (shift : Nat) (vs : List UInt16) (ds : List Nat)
    (h : diffEncodeAux shift vs = some ds) : diffDecodeAux shift ds = some vs := by
  induction vs generalizing shift ds with
  | nil =>
    simp [diffEncodeAux] at h
    subst h
    rfl
  | cons v rest ih =>
    simp only [diffEncodeAux] at h
    split at h
    · cases h
    · next hge =>
      cases hrec : diffEncodeAux (v.toNat + 1) rest with
      | none => simp [hrec] at h
      | some dtail =>
        simp only [hrec, Option.some.injEq] at h
        subst h
        have hvlt : v.toNat ≤ MAX_UINT16 := by
          have := v.toNat_lt
          have hmax : MAX_UINT16 = 65535 := rfl
          omega
        have hsum : shift + (v.toNat - shift) = v.toNat := by omega
        simp only [diffDecodeAux, hsum]
        have hnotgt : ¬ (v.toNat > MAX_UINT16) := by omega
        simp only [hnotgt, ↓reduceIte]
        rw [ih (v.toNat + 1) dtail hrec]
        simp [UInt16.ofNat_toNat]

theorem diffDecode_diffEncode (vs : List UInt16) (ds : List Nat)
    (h : diffEncode vs = some ds) : diffDecode ds = some vs :=
  diffDecode_diffEncodeAux 0 vs ds h

theorem decodePrefilledIndicesAux_spec (shortCount nextMin i : Nat)
    (prefilled : List PrefilledTx) (idxs : List Nat)
    (h : decodePrefilledIndicesAux shortCount nextMin i prefilled = some idxs) :
    idxs.length = prefilled.length ∧
    List.Pairwise (· < ·) idxs ∧
    ∀ idx ∈ idxs, nextMin ≤ idx ∧ idx ≤ MAX_UINT16 ∧ idx < shortCount + i + prefilled.length := by
  induction prefilled generalizing nextMin i idxs with
  | nil =>
    simp [decodePrefilledIndicesAux] at h
    subst h
    simp
  | cons p rest ih =>
    simp only [decodePrefilledIndicesAux] at h
    split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · cases h
        · next hnotNull hle16 hleBound =>
          cases hrec : decodePrefilledIndicesAux shortCount (nextMin + p.index.toNat + 1) (i + 1) rest with
          | none => simp [hrec] at h
          | some tail =>
            simp only [hrec, Option.some.injEq] at h
            subst h
            have ⟨hlen, hpw, hmem⟩ := ih (nextMin + p.index.toNat + 1) (i + 1) tail hrec
            refine ⟨?_, ?_, ?_⟩
            · simp [hlen]
            · refine List.pairwise_cons.mpr ⟨?_, hpw⟩
              intro y hy
              have := (hmem y hy).1
              omega
            · intro idx hidx
              rcases List.mem_cons.mp hidx with rfl | hidx'
              · simp only [List.length_cons]
                omega
              · have ⟨h1, h2, h3⟩ := hmem idx hidx'
                simp only [List.length_cons]
                omega

theorem decodePrefilledIndices_spec (prefilled : List PrefilledTx) (shortCount : Nat)
    (idxs : List Nat) (h : decodePrefilledIndices prefilled shortCount = some idxs) :
    idxs.length = prefilled.length ∧
    List.Pairwise (· < ·) idxs ∧
    idxs.Nodup ∧
    ∀ idx ∈ idxs, idx ≤ MAX_UINT16 ∧ idx < shortCount + prefilled.length := by
  have ⟨hlen, hpw, hmem⟩ := decodePrefilledIndicesAux_spec shortCount 0 0 prefilled idxs h
  refine ⟨hlen, hpw, List.Pairwise.imp (fun hlt => Nat.ne_of_lt hlt) hpw, ?_⟩
  intro idx hidx
  have ⟨_, h1, h2⟩ := hmem idx hidx
  omega

theorem placePrefilledAux_size (shortCount nextMin i : Nat) (avail : Array (Option TxRef))
    (prefilled : List PrefilledTx) :
    (placePrefilledAux shortCount nextMin i avail prefilled).2.size = avail.size := by
  induction prefilled generalizing nextMin i avail with
  | nil => rfl
  | cons p rest ih =>
    simp only [placePrefilledAux]
    split
    · rfl
    · split
      · rfl
      · split
        · rfl
        · rw [ih]
          exact Array.size_setIfInBounds

theorem placePrefilledAux_ok_iff (shortCount nextMin i : Nat) (avail : Array (Option TxRef))
    (prefilled : List PrefilledTx) :
    (placePrefilledAux shortCount nextMin i avail prefilled).1 = true ↔
      (decodePrefilledIndicesAux shortCount nextMin i prefilled).isSome = true := by
  induction prefilled generalizing nextMin i avail with
  | nil => simp [placePrefilledAux, decodePrefilledIndicesAux]
  | cons p rest ih =>
    simp only [placePrefilledAux, decodePrefilledIndicesAux]
    split
    · simp
    · split
      · simp
      · split
        · simp
        · rw [ih]
          cases decodePrefilledIndicesAux shortCount (nextMin + p.index.toNat + 1) (i + 1) rest <;> simp

theorem placePrefilledAux_preserves_lt (shortCount nextMin i : Nat) (avail : Array (Option TxRef))
    (prefilled : List PrefilledTx) (pos : Nat) (hpos : pos < nextMin) :
    (placePrefilledAux shortCount nextMin i avail prefilled).2[pos]? = avail[pos]? := by
  induction prefilled generalizing nextMin i avail with
  | nil => rfl
  | cons p rest ih =>
    simp only [placePrefilledAux]
    split
    · rfl
    · split
      · rfl
      · split
        · rfl
        · rw [ih (nextMin + p.index.toNat + 1) (i + 1) (avail.set! (nextMin + p.index.toNat) (some p.tx)) (by omega)]
          have hne : nextMin + p.index.toNat ≠ pos := by omega
          by_cases hlt : nextMin + p.index.toNat < avail.size
          · simp [Array.set!, Array.setIfInBounds, hlt, hne]
          · simp [Array.set!, Array.setIfInBounds, hlt]

theorem placePrefilledAux_places_all (shortCount nextMin i : Nat) (avail : Array (Option TxRef))
    (prefilled : List PrefilledTx) (idxs : List Nat)
    (hsize : shortCount + i + prefilled.length ≤ avail.size)
    (hdec : decodePrefilledIndicesAux shortCount nextMin i prefilled = some idxs) :
    ∀ k (hk : k < prefilled.length) (hki : k < idxs.length),
      (placePrefilledAux shortCount nextMin i avail prefilled).2[idxs[k]]? =
        some (some prefilled[k].tx) := by
  induction prefilled generalizing nextMin i avail idxs with
  | nil =>
    intro k hk
    simp at hk
  | cons p rest ih =>
    simp only [decodePrefilledIndicesAux] at hdec
    split at hdec
    · cases hdec
    · split at hdec
      · cases hdec
      · split at hdec
        · cases hdec
        · next hnotNull hle16 hleBound =>
          cases hrec : decodePrefilledIndicesAux shortCount (nextMin + p.index.toNat + 1) (i + 1) rest with
          | none => simp [hrec] at hdec
          | some tail =>
            simp only [hrec, Option.some.injEq] at hdec
            subst hdec
            have hltAvail : nextMin + p.index.toNat < avail.size := by
              simp only [List.length_cons] at hsize
              omega
            intro k hk hki
            simp only [placePrefilledAux, hnotNull, Bool.false_eq_true, ↓reduceIte, hle16, hleBound]
            cases k with
            | zero =>
              simp only [List.getElem_cons_zero]
              rw [placePrefilledAux_preserves_lt shortCount (nextMin + p.index.toNat + 1) (i + 1) _ rest _ (by omega)]
              simp [Array.set!, Array.setIfInBounds, hltAvail]
            | succ k' =>
              simp only [List.getElem_cons_succ]
              have hsize' : shortCount + (i + 1) + rest.length ≤ (avail.set! (nextMin + p.index.toNat) (some p.tx)).size := by
                simp only [Array.size_set!, List.length_cons] at hsize ⊢
                omega
              exact ih (nextMin + p.index.toNat + 1) (i + 1) _ tail hsize' hrec k' (by simp at hk; omega) (by simp at hki; omega)

theorem nextEmptySlot_ge (avail : Array (Option TxRef)) (pos : Nat) :
    pos ≤ nextEmptySlot avail pos := by
  induction hn : avail.size - pos using Nat.strongRecOn generalizing pos with
  | ind n ih =>
    unfold nextEmptySlot
    split
    · next hlt =>
      split
      · have hrec := ih (avail.size - (pos + 1)) (by omega) (pos + 1) rfl
        omega
      · exact Nat.le_refl pos
    · exact Nat.le_refl pos

theorem nextEmptySlot_none (avail : Array (Option TxRef)) (pos : Nat)
    (hlt : nextEmptySlot avail pos < avail.size) :
    avail[nextEmptySlot avail pos]? = some none := by
  induction hn : avail.size - pos using Nat.strongRecOn generalizing pos with
  | ind n ih =>
    unfold nextEmptySlot at hlt ⊢
    split at hlt
    · next hpos =>
      simp only [hpos, ↓reduceDIte]
      cases hval : avail[pos] with
      | some tx =>
        simp only [hval] at hlt ⊢
        exact ih (avail.size - (pos + 1)) (by omega) (pos + 1) hlt rfl
      | none =>
        simp [hpos, hval]
    · next hnot =>
      omega

theorem lookupShortId_some_mem (m : List (UInt64 × Nat)) (sid : UInt64) (idx : Nat)
    (h : lookupShortId m sid = some idx) : (sid, idx) ∈ m := by
  induction m with
  | nil => simp [lookupShortId] at h
  | cons p rest ih =>
    rcases p with ⟨k, v⟩
    simp only [lookupShortId] at h
    split at h
    · next heq =>
      simp only [beq_iff_eq] at heq
      cases h
      subst heq
      exact List.Mem.head rest
    · exact List.Mem.tail _ (ih h)

theorem lookupShortId_isSome_of_mem (m : List (UInt64 × Nat)) (sid : UInt64) (idx : Nat)
    (h : (sid, idx) ∈ m) : (lookupShortId m sid).isSome = true := by
  induction m with
  | nil => cases h
  | cons p rest ih =>
    rcases p with ⟨k, v⟩
    simp only [lookupShortId]
    rcases List.mem_cons.mp h with heq | htail
    · cases heq
      simp
    · split
      · simp
      · exact ih htail

theorem lookupShortId_none_of_not_mem (m : List (UInt64 × Nat)) (sid : UInt64)
    (h : ∀ idx, (sid, idx) ∉ m) : lookupShortId m sid = none := by
  cases hlu : lookupShortId m sid with
  | none => rfl
  | some idx =>
    exact absurd (lookupShortId_some_mem m sid idx hlu) (h idx)

theorem countMissingList_drop_succ (xs : List (Option TxRef)) (i : Nat) (hi : i < xs.length) :
    countMissingList (xs.drop i) =
      (match xs[i] with | none => 1 | some _ => 0) + countMissingList (xs.drop (i + 1)) := by
  have hcons : xs.drop i = xs[i] :: xs.drop (i + 1) := List.drop_eq_getElem_cons hi
  rw [hcons]
  cases xs[i] <;> simp [countMissingList]

def emptyCount (avail : Array (Option TxRef)) (pos : Nat) : Nat :=
  countMissingList (avail.toList.drop pos)

theorem emptyCount_of_ge (avail : Array (Option TxRef)) (pos : Nat) (h : avail.size ≤ pos) :
    emptyCount avail pos = 0 := by
  unfold emptyCount
  rw [List.drop_eq_nil_of_le (by simpa using h)]
  rfl

theorem emptyCount_some (avail : Array (Option TxRef)) (pos : Nat) (hpos : pos < avail.size)
    (tx : TxRef) (hval : avail[pos] = some tx) :
    emptyCount avail pos = emptyCount avail (pos + 1) := by
  unfold emptyCount
  rw [countMissingList_drop_succ avail.toList pos (by simpa using hpos)]
  simp [hval]

theorem emptyCount_none (avail : Array (Option TxRef)) (pos : Nat) (hpos : pos < avail.size)
    (hval : avail[pos] = none) :
    emptyCount avail pos = 1 + emptyCount avail (pos + 1) := by
  unfold emptyCount
  rw [countMissingList_drop_succ avail.toList pos (by simpa using hpos)]
  simp [hval]

theorem emptyCount_succ_le (avail : Array (Option TxRef)) (pos : Nat) :
    emptyCount avail (pos + 1) ≤ emptyCount avail pos := by
  by_cases hpos : pos < avail.size
  · cases hval : avail[pos] with
    | some tx => rw [emptyCount_some avail pos hpos tx hval]; exact Nat.le_refl _
    | none => rw [emptyCount_none avail pos hpos hval]; omega
  · rw [emptyCount_of_ge avail (pos + 1) (by omega)]
    omega

theorem emptyCount_anti (avail : Array (Option TxRef)) (a b : Nat) (h : a ≤ b) :
    emptyCount avail b ≤ emptyCount avail a := by
  induction b with
  | zero =>
    have : a = 0 := by omega
    subst this
    exact Nat.le_refl _
  | succ b ih =>
    by_cases hab : a ≤ b
    · exact Nat.le_trans (emptyCount_succ_le avail b) (ih hab)
    · have : a = b + 1 := by omega
      subst this
      exact Nat.le_refl _

theorem nextEmptySlot_le_max (avail : Array (Option TxRef)) (pos : Nat) :
    nextEmptySlot avail pos ≤ max pos avail.size := by
  induction hn : avail.size - pos using Nat.strongRecOn generalizing pos with
  | ind n ih =>
    unfold nextEmptySlot
    split
    · next hlt =>
      split
      · have hrec := ih (avail.size - (pos + 1)) (by omega) (pos + 1) rfl
        omega
      · omega
    · omega

theorem nextEmptySlot_emptyCount (avail : Array (Option TxRef)) (pos : Nat)
    (h : 0 < emptyCount avail pos) :
    nextEmptySlot avail pos < avail.size ∧
      emptyCount avail (nextEmptySlot avail pos + 1) + 1 = emptyCount avail pos := by
  induction hn : avail.size - pos using Nat.strongRecOn generalizing pos with
  | ind n ih =>
    by_cases hpos : pos < avail.size
    · cases hval : avail[pos] with
      | some tx =>
        have hstep : nextEmptySlot avail pos = nextEmptySlot avail (pos + 1) := by
          conv => lhs; unfold nextEmptySlot
          simp [hpos, hval]
        have hc := emptyCount_some avail pos hpos tx hval
        rw [hstep, hc]
        exact ih (avail.size - (pos + 1)) (by omega) (pos + 1) (by omega) rfl
      | none =>
        have hstep : nextEmptySlot avail pos = pos := by
          unfold nextEmptySlot
          simp [hpos, hval]
        rw [hstep, emptyCount_none avail pos hpos hval]
        omega
    · rw [emptyCount_of_ge avail pos (by omega)] at h
      omega

theorem nextEmptySlot_ge_of_filled (avail : Array (Option TxRef)) (pos N : Nat)
    (hfull : ∀ k, pos ≤ k → k < N → ∃ tx, avail[k]? = some (some tx)) :
    N ≤ nextEmptySlot avail pos := by
  induction hn : N - pos using Nat.strongRecOn generalizing pos with
  | ind n ih =>
    by_cases hlt : pos < N
    · obtain ⟨tx, htx⟩ := hfull pos (Nat.le_refl pos) hlt
      have hpos : pos < avail.size := by
        rcases Nat.lt_or_ge pos avail.size with hp | hp
        · exact hp
        · rw [Array.getElem?_eq_none hp] at htx
          cases htx
      have hval : avail[pos] = some tx := by
        rw [Array.getElem?_eq_getElem hpos] at htx
        exact Option.some.inj htx
      have hstep : nextEmptySlot avail pos = nextEmptySlot avail (pos + 1) := by
        conv => lhs; unfold nextEmptySlot
        simp [hpos, hval]
      rw [hstep]
      exact ih (N - (pos + 1)) (by omega) (pos + 1)
        (fun k hk hkN => hfull k (by omega) hkN) rfl
    · have := nextEmptySlot_ge avail pos
      omega

theorem scanIndexOffset_some_spec (avail : Array (Option TxRef)) (i off off' : Nat)
    (h : scanIndexOffset avail i off = some off')
    (hcnt : 0 < emptyCount avail (i + off)) :
    i + off' < avail.size ∧
      avail[i + off']? = some none ∧
      emptyCount avail (i + off) ≤ emptyCount avail (i + off' + 1) + 1 := by
  unfold scanIndexOffset at h
  dsimp only at h
  split at h
  · cases h
    have hge := nextEmptySlot_ge avail (i + off)
    have hs : i + (nextEmptySlot avail (i + off) - i) = nextEmptySlot avail (i + off) := by omega
    rw [hs]
    have ⟨hlt, heq⟩ := nextEmptySlot_emptyCount avail (i + off) hcnt
    exact ⟨hlt, nextEmptySlot_none avail (i + off) hlt, by omega⟩
  · split at h
    · next hq =>
      cases h
      have hge := nextEmptySlot_ge avail i
      have hs : i + (nextEmptySlot avail i - i) = nextEmptySlot avail i := by omega
      rw [hs]
      have hanti := emptyCount_anti avail i (i + off) (by omega)
      have ⟨hlt, _⟩ := nextEmptySlot_emptyCount avail i (by omega)
      have hanti2 := emptyCount_anti avail (nextEmptySlot avail i + 1) (i + off) (by omega)
      exact ⟨hlt, nextEmptySlot_none avail i hlt, by omega⟩
    · cases h

theorem scanIndexOffset_small (avail : Array (Option TxRef)) (i off : Nat)
    (hsz : avail.size < UINT16_RANGE) (hoff : off < UINT16_RANGE) :
    scanIndexOffset avail i off = some (nextEmptySlot avail (i + off) - i) ∧
      nextEmptySlot avail (i + off) - i < UINT16_RANGE := by
  have hmax := nextEmptySlot_le_max avail (i + off)
  have hlt : nextEmptySlot avail (i + off) < i + UINT16_RANGE := by
    unfold UINT16_RANGE at hsz hoff ⊢
    omega
  unfold scanIndexOffset
  simp only [hlt, ↓reduceIte, true_and]
  omega

theorem buildShortIdMapAux_dup_ne_ok (avail : Array (Option TxRef)) (i off : Nat)
    (acc : List (UInt64 × Nat)) (bucketCount : Nat) (sids : List UInt64) (m : List (UInt64 × Nat)) :
    buildShortIdMapAux avail i off acc true bucketCount sids ≠ .ok m := by
  induction sids generalizing i off acc with
  | nil => simp [buildShortIdMapAux]
  | cons sid rest ih =>
    simp only [buildShortIdMapAux]
    split
    · simp
    · next off' _ =>
      rcases hassign : assignShortId acc sid ((i + off') % UINT16_RANGE) with ⟨acc', isDup⟩
      dsimp only
      split
      · simp
      · simpa using ih (i + 1) off' acc'

theorem buildShortIdMapAux_spec (avail : Array (Option TxRef)) (i off : Nat)
    (acc : List (UInt64 × Nat)) (dup : Bool) (bucketCount : Nat) (sids : List UInt64)
    (m : List (UInt64 × Nat))
    (hbkt : ∀ b, bucketSize bucketCount acc b ≤ MAX_SHORTTXID_BUCKET_SIZE)
    (h : buildShortIdMapAux avail i off acc dup bucketCount sids = .ok m) :
    dup = false ∧
    sids.Nodup ∧
    m.length = acc.length + sids.length ∧
    (∀ p ∈ acc, p ∈ m) ∧
    (∀ sid ∈ sids, ∃ slot, (sid, slot) ∈ m) ∧
    (∀ sid ∈ sids, lookupShortId acc sid = none) ∧
    (∀ b, bucketSize bucketCount m b ≤ MAX_SHORTTXID_BUCKET_SIZE) ∧
    (∀ b, (sids.filter (fun sid => bucketOf bucketCount sid == b)).length +
      bucketSize bucketCount acc b = bucketSize bucketCount m b) := by
  cases dup with
  | true => exact absurd h (buildShortIdMapAux_dup_ne_ok avail i off acc bucketCount sids m)
  | false =>
  refine ⟨rfl, ?_⟩
  induction sids generalizing i off acc with
  | nil =>
    simp [buildShortIdMapAux] at h
    subst h
    refine ⟨List.nodup_nil, by simp, fun p hp => hp, by simp, by simp, hbkt, by simp⟩
  | cons sid rest ih =>
    simp only [buildShortIdMapAux] at h
    split at h
    · cases h
    · next off' _ =>
      cases hlu : lookupShortId acc sid with
      | some _ =>
        have hassign : assignShortId acc sid ((i + off') % UINT16_RANGE) =
            (acc.map (fun p => if p.1 == sid then (sid, (i + off') % UINT16_RANGE) else p), true) := by
          simp [assignShortId, hlu]
        rw [hassign] at h
        dsimp only at h
        split at h
        · cases h
        · exact absurd h (by simpa using buildShortIdMapAux_dup_ne_ok avail (i + 1) off' _ bucketCount rest m)
      | none =>
        let slot := (i + off') % UINT16_RANGE
        have hassign : assignShortId acc sid slot = ((sid, slot) :: acc, false) := by
          simp [assignShortId, hlu]
        rw [hassign] at h
        dsimp only at h
        split at h
        · cases h
        · next hnotOver =>
          let acc' := (sid, slot) :: acc
          have hbkt' : ∀ b, bucketSize bucketCount acc' b ≤ MAX_SHORTTXID_BUCKET_SIZE := by
            intro b
            unfold bucketSize
            dsimp only [acc']
            by_cases hbeq : (bucketOf bucketCount sid == b) = true
            · have hbe : bucketOf bucketCount sid = b := beq_iff_eq.mp hbeq
              rw [← hbe]
              unfold bucketSize at hnotOver
              omega
            · simp only [List.filter_cons, hbeq, Bool.false_eq_true, ↓reduceIte]
              exact hbkt b
          have ⟨hnodup, hlen, hsub, hmem, hfresh, hbktM, hcntM⟩ :=
            ih (i + 1) off' acc' hbkt' (by simpa using h)
          refine ⟨?_, ?_, ?_, ?_, ?_, hbktM, ?_⟩
          · refine List.nodup_cons.mpr ⟨?_, hnodup⟩
            intro hmem_rest
            have hnone_sid := hfresh sid hmem_rest
            simp [acc', lookupShortId] at hnone_sid
          · simp only [acc', List.length_cons] at hlen ⊢
            omega
          · intro p hp
            exact hsub p (List.Mem.tail _ hp)
          · intro x hx
            rcases List.mem_cons.mp hx with rfl | hx'
            · exact ⟨slot, hsub (x, slot) (List.Mem.head _)⟩
            · exact hmem x hx'
          · intro x hx
            rcases List.mem_cons.mp hx with rfl | hx'
            · exact hlu
            · have hfx := hfresh x hx'
              simp only [acc', lookupShortId] at hfx
              split at hfx
              · cases hfx
              · exact hfx
          · intro b
            have hcb := hcntM b
            have hacc'_cnt : bucketSize bucketCount acc' b =
                (if (bucketOf bucketCount sid == b) = true then 1 else 0) + bucketSize bucketCount acc b := by
              unfold bucketSize
              dsimp only [acc']
              simp only [List.filter_cons]
              split <;> simp [List.length_cons] <;> omega
            simp only [List.filter_cons]
            cases hbeq : (bucketOf bucketCount sid == b)
            · simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at hacc'_cnt ⊢
              omega
            · simp only [hbeq, ↓reduceIte, List.length_cons] at hacc'_cnt ⊢
              omega

theorem buildShortIdMapAux_slots (avail : Array (Option TxRef)) (i off : Nat)
    (acc : List (UInt64 × Nat)) (dup : Bool) (bucketCount : Nat) (sids : List UInt64)
    (m : List (UInt64 × Nat))
    (hacc : ∀ p ∈ acc, ∃ s, s < avail.size ∧ p.2 = s % UINT16_RANGE ∧ avail[s]? = some none)
    (hcnt : sids.length ≤ emptyCount avail (i + off))
    (h : buildShortIdMapAux avail i off acc dup bucketCount sids = .ok m) :
    ∀ p ∈ m, ∃ s, s < avail.size ∧ p.2 = s % UINT16_RANGE ∧ avail[s]? = some none := by
  induction sids generalizing i off acc dup with
  | nil =>
    simp only [buildShortIdMapAux] at h
    split at h
    · cases h
    · cases h
      exact hacc
  | cons sid rest ih =>
    simp only [buildShortIdMapAux] at h
    split at h
    · cases h
    · next off' hscan =>
      have ⟨hslt, hsnone, hscnt⟩ := scanIndexOffset_some_spec avail i off off' hscan
        (by simp only [List.length_cons] at hcnt; omega)
      have hcnt' : rest.length ≤ emptyCount avail (i + 1 + off') := by
        simp only [List.length_cons] at hcnt
        have : i + 1 + off' = i + off' + 1 := by omega
        rw [this]
        omega
      rcases hassign : assignShortId acc sid ((i + off') % UINT16_RANGE) with ⟨acc', isDup⟩
      rw [hassign] at h
      dsimp only at h
      split at h
      · cases h
      · refine ih (i + 1) off' acc' (dup || isDup) ?_ hcnt' h
        intro p hp
        unfold assignShortId at hassign
        split at hassign
        · simp only [Prod.mk.injEq] at hassign
          rcases hassign with ⟨rfl, _⟩
          rcases List.mem_map.mp hp with ⟨q, hq, hpq⟩
          by_cases hqs : (q.1 == sid) = true
          · simp only [hqs, ↓reduceIte] at hpq
            subst hpq
            exact ⟨i + off', hslt, rfl, hsnone⟩
          · simp only [hqs, Bool.false_eq_true, ↓reduceIte] at hpq
            subst hpq
            exact hacc q hq
        · simp only [Prod.mk.injEq] at hassign
          rcases hassign with ⟨rfl, _⟩
          rcases List.mem_cons.mp hp with rfl | hp'
          · exact ⟨i + off', hslt, rfl, hsnone⟩
          · exact hacc p hp'

theorem buildShortIdMapAux_ne_diverges (avail : Array (Option TxRef)) (i off : Nat)
    (acc : List (UInt64 × Nat)) (dup : Bool) (bucketCount : Nat) (sids : List UInt64)
    (hsz : avail.size < UINT16_RANGE) (hoff : off < UINT16_RANGE) :
    buildShortIdMapAux avail i off acc dup bucketCount sids ≠ .diverges := by
  induction sids generalizing i off acc dup with
  | nil =>
    simp only [buildShortIdMapAux]
    split <;> simp
  | cons sid rest ih =>
    have ⟨hscan, hlt⟩ := scanIndexOffset_small avail i off hsz hoff
    simp only [buildShortIdMapAux, hscan]
    rcases assignShortId acc sid ((i + (nextEmptySlot avail (i + off) - i)) % UINT16_RANGE) with ⟨acc', isDup⟩
    dsimp only
    split
    · simp
    · exact ih (i + 1) _ acc' _ hlt

theorem buildShortIdMap_some_spec (avail : Array (Option TxRef)) (sids : List UInt64)
    (bucketCount : Nat) (m : List (UInt64 × Nat))
    (h : buildShortIdMap avail sids bucketCount = .ok m) :
    sids.Nodup ∧
    m.length = sids.length ∧
    (∀ sid ∈ sids, ∃ slot, (sid, slot) ∈ m) ∧
    (∀ b, bucketSize bucketCount m b ≤ MAX_SHORTTXID_BUCKET_SIZE) ∧
    (∀ b, (sids.filter (fun sid => bucketOf bucketCount sid == b)).length ≤ MAX_SHORTTXID_BUCKET_SIZE) := by
  have ⟨_, hnodup, hlen, _, hmem, _, hbkt, hcnt⟩ :=
    buildShortIdMapAux_spec avail 0 0 [] false bucketCount sids m
      (by intro b; simp [bucketSize]) h
  refine ⟨hnodup, by simpa using hlen, hmem, hbkt, ?_⟩
  intro b
  have hcb := hcnt b
  have hb0 : bucketSize bucketCount [] b = 0 := rfl
  have hbm := hbkt b
  omega

theorem buildShortIdMap_slots (avail : Array (Option TxRef)) (sids : List UInt64)
    (bucketCount : Nat) (m : List (UInt64 × Nat))
    (hcnt : sids.length ≤ countMissing avail)
    (h : buildShortIdMap avail sids bucketCount = .ok m) :
    ∀ p ∈ m, ∃ s, s < avail.size ∧ p.2 = s % UINT16_RANGE ∧ avail[s]? = some none :=
  buildShortIdMapAux_slots avail 0 0 [] false bucketCount sids m (by simp)
    (by simpa [emptyCount, countMissing] using hcnt) h

theorem buildShortIdMap_slots_exact (avail : Array (Option TxRef)) (sids : List UInt64)
    (bucketCount : Nat) (m : List (UInt64 × Nat))
    (hsz : avail.size ≤ UINT16_RANGE)
    (hcnt : sids.length ≤ countMissing avail)
    (h : buildShortIdMap avail sids bucketCount = .ok m) :
    ∀ p ∈ m, p.2 < avail.size ∧ avail[p.2]? = some none := by
  intro p hp
  obtain ⟨s, hs, hps, hnone⟩ := buildShortIdMap_slots avail sids bucketCount m hcnt h p hp
  have hmod : s % UINT16_RANGE = s := Nat.mod_eq_of_lt (by omega)
  rw [hmod] at hps
  rw [hps]
  exact ⟨hs, hnone⟩

theorem buildShortIdMap_ne_diverges (avail : Array (Option TxRef)) (sids : List UInt64)
    (bucketCount : Nat) (hsz : avail.size < UINT16_RANGE) :
    buildShortIdMap avail sids bucketCount ≠ .diverges :=
  buildShortIdMapAux_ne_diverges avail 0 0 [] false bucketCount sids hsz (by unfold UINT16_RANGE; omega)

theorem buildShortIdMap_diverges_of_full (avail : Array (Option TxRef)) (sid : UInt64)
    (rest : List UInt64) (bucketCount : Nat)
    (hfull : ∀ k, k < UINT16_RANGE → ∃ tx, avail[k]? = some (some tx)) :
    buildShortIdMap avail (sid :: rest) bucketCount = .diverges := by
  have hge := nextEmptySlot_ge_of_filled avail 0 UINT16_RANGE (fun k _ hk => hfull k hk)
  have hscan : scanIndexOffset avail 0 0 = none := by
    unfold scanIndexOffset
    have h1 : ¬ (nextEmptySlot avail (0 + 0) < 0 + UINT16_RANGE) := by simpa using hge
    have h2 : ¬ (nextEmptySlot avail 0 < 0 + 0) := by omega
    simp only [h1, h2, ↓reduceIte]
  unfold buildShortIdMap
  simp only [buildShortIdMapAux, hscan]

theorem buildShortIdMap_ne_ok_of_not_nodup (avail : Array (Option TxRef)) (sids : List UInt64)
    (bucketCount : Nat) (hdup : ¬ sids.Nodup) (m : List (UInt64 × Nat)) :
    buildShortIdMap avail sids bucketCount ≠ .ok m := by
  intro hm
  exact hdup (buildShortIdMap_some_spec avail sids bucketCount m hm).1

theorem buildShortIdMap_ne_ok_of_bucket_overflow (avail : Array (Option TxRef)) (sids : List UInt64)
    (bucketCount : Nat) (b : Nat)
    (hover : (sids.filter (fun sid => bucketOf bucketCount sid == b)).length > MAX_SHORTTXID_BUCKET_SIZE)
    (m : List (UInt64 × Nat)) :
    buildShortIdMap avail sids bucketCount ≠ .ok m := by
  intro hm
  have hle := (buildShortIdMap_some_spec avail sids bucketCount m hm).2.2.2.2 b
  omega

theorem buildShortIdMap_failed_of_ne (avail : Array (Option TxRef)) (sids : List UInt64)
    (bucketCount : Nat) (hsz : avail.size < UINT16_RANGE)
    (hne : ∀ m, buildShortIdMap avail sids bucketCount ≠ .ok m) :
    buildShortIdMap avail sids bucketCount = .failed := by
  cases hr : buildShortIdMap avail sids bucketCount with
  | ok m => exact absurd hr (hne m)
  | failed => rfl
  | diverges => exact absurd hr (buildShortIdMap_ne_diverges avail sids bucketCount hsz)

theorem countMissingList_set_some (l : List (Option TxRef)) (n : Nat) (tx : TxRef) :
    countMissingList l ≤ countMissingList (l.set n (some tx)) + 1 := by
  induction l generalizing n with
  | nil => simp [countMissingList]
  | cons x xs ih =>
    cases n with
    | zero => cases x <;> simp [countMissingList] <;> omega
    | succ n =>
      have := ih n
      cases x <;> simp [countMissingList] <;> omega

theorem countMissingList_replicate_none (n : Nat) :
    countMissingList (List.replicate n (none : Option TxRef)) = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, countMissingList, ih]; omega

theorem placePrefilledAux_countMissing (shortCount nextMin i : Nat) (avail : Array (Option TxRef))
    (prefilled : List PrefilledTx) :
    countMissing avail ≤
      countMissing (placePrefilledAux shortCount nextMin i avail prefilled).2 + prefilled.length := by
  induction prefilled generalizing nextMin i avail with
  | nil => simp [placePrefilledAux]
  | cons p rest ih =>
    simp only [placePrefilledAux, List.length_cons]
    split
    · dsimp only; omega
    · split
      · dsimp only; omega
      · split
        · dsimp only; omega
        · have hrec := ih (nextMin + p.index.toNat + 1) (i + 1)
            (avail.set! (nextMin + p.index.toNat) (some p.tx))
          have hset : countMissing avail ≤
              countMissing (avail.set! (nextMin + p.index.toNat) (some p.tx)) + 1 := by
            unfold countMissing
            simp only [Array.set!, Array.toList_setIfInBounds]
            exact countMissingList_set_some avail.toList _ p.tx
          omega

theorem initData_shortids_fit (cmpct : CmpctBlock) :
    cmpct.shorttxids.length ≤ countMissing (placePrefilledAux cmpct.shorttxids.length 0 0
      (Array.replicate cmpct.blockTxCount none) cmpct.prefilledtxn).2 := by
  have h := placePrefilledAux_countMissing cmpct.shorttxids.length 0 0
    (Array.replicate cmpct.blockTxCount none) cmpct.prefilledtxn
  have h0 : countMissing (Array.replicate cmpct.blockTxCount (none : Option TxRef)) = cmpct.blockTxCount := by
    unfold countMissing
    simp [countMissingList_replicate_none]
  have hb : cmpct.blockTxCount = cmpct.shorttxids.length + cmpct.prefilledtxn.length := rfl
  omega

theorem initData_ok_implies_nodup_shortids (pdb : PartiallyDownloadedBlock) (cmpct : CmpctBlock)
    (mempool : List MempoolEntry) (extra : List ExtraTxnEntry) (bucketCount : Nat := 0)
    (pdb' : PartiallyDownloadedBlock)
    (h : initData pdb cmpct mempool extra bucketCount = (.ok, pdb')) :
    cmpct.shorttxids.Nodup := by
  unfold initData at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · cases h
      · dsimp only at h
        split at h
        · cases h
        · cases hm : buildShortIdMap (placePrefilledAux cmpct.shorttxids.length 0 0
              (Array.replicate cmpct.blockTxCount none) cmpct.prefilledtxn).2 cmpct.shorttxids bucketCount with
          | ok m =>
            exact (buildShortIdMap_some_spec _ cmpct.shorttxids bucketCount m hm).1
          | failed => rw [hm] at h; cases h
          | diverges => rw [hm] at h; cases h

theorem initData_ok_implies_bucket_bounded (pdb : PartiallyDownloadedBlock) (cmpct : CmpctBlock)
    (mempool : List MempoolEntry) (extra : List ExtraTxnEntry) (bucketCount : Nat)
    (pdb' : PartiallyDownloadedBlock)
    (h : initData pdb cmpct mempool extra bucketCount = (.ok, pdb')) :
    ∀ b, (cmpct.shorttxids.filter (fun sid => bucketOf bucketCount sid == b)).length ≤
      MAX_SHORTTXID_BUCKET_SIZE := by
  unfold initData at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · cases h
      · dsimp only at h
        split at h
        · cases h
        · cases hm : buildShortIdMap (placePrefilledAux cmpct.shorttxids.length 0 0
              (Array.replicate cmpct.blockTxCount none) cmpct.prefilledtxn).2 cmpct.shorttxids bucketCount with
          | ok m =>
            exact (buildShortIdMap_some_spec _ cmpct.shorttxids bucketCount m hm).2.2.2.2
          | failed => rw [hm] at h; cases h
          | diverges => rw [hm] at h; cases h

theorem initData_avail_size (cmpct : CmpctBlock) :
    (placePrefilledAux cmpct.shorttxids.length 0 0
      (Array.replicate cmpct.blockTxCount none) cmpct.prefilledtxn).2.size = cmpct.blockTxCount := by
  rw [placePrefilledAux_size, Array.size_replicate]

theorem initData_shortid_collision_fails (pdb : PartiallyDownloadedBlock) (cmpct : CmpctBlock)
    (mempool : List MempoolEntry) (extra : List ExtraTxnEntry) (bucketCount : Nat := 0)
    (hhdr : cmpct.header.isNull = false)
    (hnonempty : (cmpct.shorttxids.isEmpty && cmpct.prefilledtxn.isEmpty) = false)
    (hwire : cmpct.blockTxCount < UINT16_RANGE)
    (hpdbHdr : pdb.header.isNull = true)
    (hpdbEmpty : pdb.txnAvailable.isEmpty = true)
    (hpre : (decodePrefilledIndices cmpct.prefilledtxn cmpct.shorttxids.length).isSome = true)
    (hdup : ¬ cmpct.shorttxids.Nodup) :
    (initData pdb cmpct mempool extra bucketCount).1 = .failed := by
  unfold initData
  have h1 : (cmpct.header.isNull || (cmpct.shorttxids.isEmpty && cmpct.prefilledtxn.isEmpty)) = false := by
    simp [hhdr, hnonempty]
  have h2 : ¬ (cmpct.blockTxCount > MAX_BLOCK_TX_COUNT) := by
    unfold MAX_BLOCK_TX_COUNT MAX_BLOCK_WEIGHT MIN_SERIALIZABLE_TRANSACTION_WEIGHT WITNESS_SCALE_FACTOR
    unfold UINT16_RANGE at hwire
    omega
  have h3 : (!pdb.header.isNull || !pdb.txnAvailable.isEmpty) = false := by
    simp [hpdbHdr, hpdbEmpty]
  simp only [h1, Bool.false_eq_true, ↓reduceIte, h2, h3]
  have hpreOk : (placePrefilledAux cmpct.shorttxids.length 0 0
      (Array.replicate cmpct.blockTxCount none) cmpct.prefilledtxn).1 = true :=
    (placePrefilledAux_ok_iff _ _ _ _ _).mpr hpre
  simp only [hpreOk, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rw [buildShortIdMap_failed_of_ne _ cmpct.shorttxids bucketCount (by rw [initData_avail_size]; exact hwire)
    (buildShortIdMap_ne_ok_of_not_nodup _ cmpct.shorttxids bucketCount hdup)]

theorem initData_bucket_overflow_fails (pdb : PartiallyDownloadedBlock) (cmpct : CmpctBlock)
    (mempool : List MempoolEntry) (extra : List ExtraTxnEntry) (bucketCount : Nat) (b : Nat)
    (hhdr : cmpct.header.isNull = false)
    (hnonempty : (cmpct.shorttxids.isEmpty && cmpct.prefilledtxn.isEmpty) = false)
    (hwire : cmpct.blockTxCount < UINT16_RANGE)
    (hpdbHdr : pdb.header.isNull = true)
    (hpdbEmpty : pdb.txnAvailable.isEmpty = true)
    (hpre : (decodePrefilledIndices cmpct.prefilledtxn cmpct.shorttxids.length).isSome = true)
    (hover : (cmpct.shorttxids.filter (fun sid => bucketOf bucketCount sid == b)).length >
      MAX_SHORTTXID_BUCKET_SIZE) :
    (initData pdb cmpct mempool extra bucketCount).1 = .failed := by
  unfold initData
  have h1 : (cmpct.header.isNull || (cmpct.shorttxids.isEmpty && cmpct.prefilledtxn.isEmpty)) = false := by
    simp [hhdr, hnonempty]
  have h2 : ¬ (cmpct.blockTxCount > MAX_BLOCK_TX_COUNT) := by
    unfold MAX_BLOCK_TX_COUNT MAX_BLOCK_WEIGHT MIN_SERIALIZABLE_TRANSACTION_WEIGHT WITNESS_SCALE_FACTOR
    unfold UINT16_RANGE at hwire
    omega
  have h3 : (!pdb.header.isNull || !pdb.txnAvailable.isEmpty) = false := by
    simp [hpdbHdr, hpdbEmpty]
  simp only [h1, Bool.false_eq_true, ↓reduceIte, h2, h3]
  have hpreOk : (placePrefilledAux cmpct.shorttxids.length 0 0
      (Array.replicate cmpct.blockTxCount none) cmpct.prefilledtxn).1 = true :=
    (placePrefilledAux_ok_iff _ _ _ _ _).mpr hpre
  simp only [hpreOk, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rw [buildShortIdMap_failed_of_ne _ cmpct.shorttxids bucketCount (by rw [initData_avail_size]; exact hwire)
    (buildShortIdMap_ne_ok_of_bucket_overflow _ cmpct.shorttxids bucketCount b hover)]

theorem initData_terminates (pdb : PartiallyDownloadedBlock) (cmpct : CmpctBlock)
    (mempool : List MempoolEntry) (extra : List ExtraTxnEntry) (bucketCount : Nat)
    (hwire : cmpct.blockTxCount < UINT16_RANGE) :
    (initData pdb cmpct mempool extra bucketCount).1 ≠ .diverges := by
  unfold initData
  split
  · simp
  · split
    · simp
    · split
      · simp
      · dsimp only
        split
        · simp
        · have hne := buildShortIdMap_ne_diverges (placePrefilledAux cmpct.shorttxids.length 0 0
            (Array.replicate cmpct.blockTxCount none) cmpct.prefilledtxn).2 cmpct.shorttxids bucketCount
            (by rw [initData_avail_size]; exact hwire)
          cases hm : buildShortIdMap (placePrefilledAux cmpct.shorttxids.length 0 0
              (Array.replicate cmpct.blockTxCount none) cmpct.prefilledtxn).2 cmpct.shorttxids bucketCount with
          | ok m => simp
          | failed => simp
          | diverges => exact absurd hm hne

theorem initData_diverges_of_prefilled_cover (pdb : PartiallyDownloadedBlock) (cmpct : CmpctBlock)
    (mempool : List MempoolEntry) (extra : List ExtraTxnEntry) (bucketCount : Nat)
    (idxs : List Nat)
    (hhdr : cmpct.header.isNull = false)
    (hbound : cmpct.blockTxCount ≤ MAX_BLOCK_TX_COUNT)
    (hpdbHdr : pdb.header.isNull = true)
    (hpdbEmpty : pdb.txnAvailable.isEmpty = true)
    (hdec : decodePrefilledIndices cmpct.prefilledtxn cmpct.shorttxids.length = some idxs)
    (hcover : ∀ k, k < UINT16_RANGE → k ∈ idxs)
    (hshort : cmpct.shorttxids ≠ []) :
    (initData pdb cmpct mempool extra bucketCount).1 = .diverges := by
  obtain ⟨sid, rest, hsids⟩ := List.exists_cons_of_ne_nil hshort
  have hnonempty : (cmpct.shorttxids.isEmpty && cmpct.prefilledtxn.isEmpty) = false := by
    rw [hsids]; simp
  have hlenEq := (decodePrefilledIndices_spec _ _ idxs hdec).1
  have hfull : ∀ k, k < UINT16_RANGE → ∃ tx, (placePrefilledAux cmpct.shorttxids.length 0 0
      (Array.replicate cmpct.blockTxCount none) cmpct.prefilledtxn).2[k]? = some (some tx) := by
    intro k hk
    obtain ⟨j, hj, hjk⟩ := List.getElem_of_mem (hcover k hk)
    have hjp : j < cmpct.prefilledtxn.length := by omega
    have hplaced := placePrefilledAux_places_all cmpct.shorttxids.length 0 0
      (Array.replicate cmpct.blockTxCount none) cmpct.prefilledtxn idxs
      (by rw [Array.size_replicate]; simp [CmpctBlock.blockTxCount]) hdec j hjp hj
    rw [hjk] at hplaced
    exact ⟨_, hplaced⟩
  unfold initData
  have h1 : (cmpct.header.isNull || (cmpct.shorttxids.isEmpty && cmpct.prefilledtxn.isEmpty)) = false := by
    simp [hhdr, hnonempty]
  have h2 : ¬ (cmpct.blockTxCount > MAX_BLOCK_TX_COUNT) := by omega
  have h3 : (!pdb.header.isNull || !pdb.txnAvailable.isEmpty) = false := by
    simp [hpdbHdr, hpdbEmpty]
  simp only [h1, Bool.false_eq_true, ↓reduceIte, h2, h3]
  have hpreOk : (placePrefilledAux cmpct.shorttxids.length 0 0
      (Array.replicate cmpct.blockTxCount none) cmpct.prefilledtxn).1 = true :=
    (placePrefilledAux_ok_iff _ _ _ _ _).mpr (by unfold decodePrefilledIndices at hdec; simp [hdec])
  simp only [hpreOk, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  have hdiv := buildShortIdMap_diverges_of_full _ sid rest bucketCount hfull
  rw [← hsids] at hdiv
  rw [hdiv]

theorem scanMempoolStep_size (k0 k1 : UInt64) (shortMap : List (UInt64 × Nat))
    (avail : Array (Option TxRef)) (src : Array TxSource) (cnt : Nat) (entry : MempoolEntry) :
    (scanMempoolStep k0 k1 shortMap avail src cnt entry).1.size = avail.size ∧
    (scanMempoolStep k0 k1 shortMap avail src cnt entry).2.1.size = src.size := by
  unfold scanMempoolStep
  dsimp only
  split
  · exact ⟨rfl, rfl⟩
  · split <;> simp

theorem scanMempoolAux_size (k0 k1 : UInt64) (shortMap : List (UInt64 × Nat)) (shortCount : Nat)
    (avail : Array (Option TxRef)) (src : Array TxSource) (cnt : Nat) (entries : List MempoolEntry) :
    (scanMempoolAux k0 k1 shortMap shortCount avail src cnt entries).1.size = avail.size ∧
    (scanMempoolAux k0 k1 shortMap shortCount avail src cnt entries).2.1.size = src.size := by
  induction entries generalizing avail src cnt with
  | nil => exact ⟨rfl, rfl⟩
  | cons entry rest ih =>
    simp only [scanMempoolAux]
    have ⟨hs1, hs2⟩ := scanMempoolStep_size k0 k1 shortMap avail src cnt entry
    split
    · exact ⟨hs1, hs2⟩
    · have ⟨hr1, hr2⟩ := ih
        (scanMempoolStep k0 k1 shortMap avail src cnt entry).1
        (scanMempoolStep k0 k1 shortMap avail src cnt entry).2.1
        (scanMempoolStep k0 k1 shortMap avail src cnt entry).2.2
      exact ⟨hr1.trans hs1, hr2.trans hs2⟩

theorem scanExtraStep_size (k0 k1 : UInt64) (shortMap : List (UInt64 × Nat))
    (avail : Array (Option TxRef)) (src : Array TxSource) (cnt : Nat) (entry : ExtraTxnEntry) :
    (scanExtraStep k0 k1 shortMap avail src cnt entry).1.size = avail.size ∧
    (scanExtraStep k0 k1 shortMap avail src cnt entry).2.1.size = src.size := by
  unfold scanExtraStep
  dsimp only
  split
  · exact ⟨rfl, rfl⟩
  · split
    · simp
    · exact ⟨rfl, rfl⟩
    · split <;> simp

theorem scanExtraAux_size (k0 k1 : UInt64) (shortMap : List (UInt64 × Nat)) (shortCount : Nat)
    (avail : Array (Option TxRef)) (src : Array TxSource) (cnt : Nat) (entries : List ExtraTxnEntry) :
    (scanExtraAux k0 k1 shortMap shortCount avail src cnt entries).1.size = avail.size ∧
    (scanExtraAux k0 k1 shortMap shortCount avail src cnt entries).2.1.size = src.size := by
  induction entries generalizing avail src cnt with
  | nil => exact ⟨rfl, rfl⟩
  | cons entry rest ih =>
    simp only [scanExtraAux]
    have ⟨hs1, hs2⟩ := scanExtraStep_size k0 k1 shortMap avail src cnt entry
    split
    · exact ⟨hs1, hs2⟩
    · have ⟨hr1, hr2⟩ := ih
        (scanExtraStep k0 k1 shortMap avail src cnt entry).1
        (scanExtraStep k0 k1 shortMap avail src cnt entry).2.1
        (scanExtraStep k0 k1 shortMap avail src cnt entry).2.2
      exact ⟨hr1.trans hs1, hr2.trans hs2⟩

theorem scanMempoolStep_collision_clears_slot (k0 k1 : UInt64) (shortMap : List (UInt64 × Nat))
    (avail : Array (Option TxRef)) (src : Array TxSource) (cnt : Nat) (entry : MempoolEntry)
    (idx : Nat) (hidxA : idx < avail.size) (hidxS : idx < src.size)
    (hmap : lookupShortId shortMap (getShortID k0 k1 entry.wtxid) = some idx)
    (hsrc : src[idx] = .mempool) :
    let res := scanMempoolStep k0 k1 shortMap avail src cnt entry
    res.1[idx]? = some none ∧ res.2.1[idx]? = some .collided ∧ res.2.2 = cnt - 1 := by
  have hget : src.getD idx .none = .mempool := by
    simp [Array.getD, hidxS, hsrc]
  unfold scanMempoolStep
  dsimp only
  rw [hmap]
  dsimp only
  rw [hget]
  refine ⟨?_, ?_, rfl⟩
  · simp [Array.set!, Array.setIfInBounds, hidxA]
  · simp [Array.set!, Array.setIfInBounds, hidxS]

theorem scanMempoolStep_collided_sticky (k0 k1 : UInt64) (shortMap : List (UInt64 × Nat))
    (avail : Array (Option TxRef)) (src : Array TxSource) (cnt : Nat) (entry : MempoolEntry)
    (idx : Nat) (hidxA : idx < avail.size) (hidxS : idx < src.size)
    (havail : avail[idx]? = some none) (hsrc : src[idx]? = some .collided) :
    let res := scanMempoolStep k0 k1 shortMap avail src cnt entry
    res.1[idx]? = some none ∧ res.2.1[idx]? = some .collided := by
  unfold scanMempoolStep
  dsimp only
  cases hlu : lookupShortId shortMap (getShortID k0 k1 entry.wtxid) with
  | none => exact ⟨havail, hsrc⟩
  | some j =>
    dsimp only
    by_cases hjeq : j = idx
    · subst hjeq
      have hget : src.getD j .none = .collided := by
        simp only [Array.getD, hidxS, ↓reduceDIte]
        have : src[j]? = some src[j] := by simp [hidxS]
        rw [this] at hsrc
        exact Option.some.inj hsrc
      rw [hget]
      exact ⟨havail, hsrc⟩
    · split
      · refine ⟨?_, ?_⟩
        · by_cases hlt : j < avail.size
          · simp [Array.set!, Array.setIfInBounds, hlt, hjeq, havail]
          · simp [Array.set!, Array.setIfInBounds, hlt, havail]
        · by_cases hlt : j < src.size
          · simp [Array.set!, Array.setIfInBounds, hlt, hjeq, hsrc]
          · simp [Array.set!, Array.setIfInBounds, hlt, hsrc]
      · exact ⟨havail, hsrc⟩
      · refine ⟨?_, ?_⟩
        · by_cases hlt : j < avail.size
          · simp [Array.set!, Array.setIfInBounds, hlt, hjeq, havail]
          · simp [Array.set!, Array.setIfInBounds, hlt, havail]
        · by_cases hlt : j < src.size
          · simp [Array.set!, Array.setIfInBounds, hlt, hjeq, hsrc]
          · simp [Array.set!, Array.setIfInBounds, hlt, hsrc]

theorem scanMempoolAux_collided_sticky (k0 k1 : UInt64) (shortMap : List (UInt64 × Nat))
    (shortCount : Nat) (avail : Array (Option TxRef)) (src : Array TxSource) (cnt : Nat)
    (entries : List MempoolEntry) (idx : Nat) (hidxA : idx < avail.size) (hidxS : idx < src.size)
    (havail : avail[idx]? = some none) (hsrc : src[idx]? = some .collided) :
    let res := scanMempoolAux k0 k1 shortMap shortCount avail src cnt entries
    res.1[idx]? = some none ∧ res.2.1[idx]? = some .collided := by
  induction entries generalizing avail src cnt with
  | nil => exact ⟨havail, hsrc⟩
  | cons entry rest ih =>
    simp only [scanMempoolAux]
    have ⟨ha', hs'⟩ := scanMempoolStep_collided_sticky k0 k1 shortMap avail src cnt entry idx hidxA hidxS havail hsrc
    have ⟨hszA, hszS⟩ := scanMempoolStep_size k0 k1 shortMap avail src cnt entry
    split
    · exact ⟨ha', hs'⟩
    · exact ih
        (scanMempoolStep k0 k1 shortMap avail src cnt entry).1
        (scanMempoolStep k0 k1 shortMap avail src cnt entry).2.1
        (scanMempoolStep k0 k1 shortMap avail src cnt entry).2.2
        (by omega) (by omega) ha' hs'

theorem scanExtraStep_collision_clears_slot (k0 k1 : UInt64) (shortMap : List (UInt64 × Nat))
    (avail : Array (Option TxRef)) (src : Array TxSource) (cnt : Nat) (entry : ExtraTxnEntry)
    (idx : Nat) (existingTx : TxRef) (hidxA : idx < avail.size) (hidxS : idx < src.size)
    (hmap : lookupShortId shortMap (getShortID k0 k1 entry.wtxid) = some idx)
    (hsrc : src[idx] = .mempool ∨ src[idx] = .extra)
    (havail : avail[idx] = some existingTx)
    (hdiff : existingTx.wtxid ≠ entry.tx.wtxid) :
    let res := scanExtraStep k0 k1 shortMap avail src cnt entry
    res.1[idx]? = some none ∧ res.2.1[idx]? = some .collided ∧ res.2.2 = cnt - 1 := by
  have hgetA : avail.getD idx none = some existingTx := by
    simp [Array.getD, hidxA, havail]
  have hne : (Option.map (fun x => x.wtxid) (avail.getD idx none) != some entry.tx.wtxid) = true := by
    rw [hgetA]
    simp [hdiff]
  unfold scanExtraStep
  dsimp only
  rw [hmap]
  dsimp only
  rcases hsrc with hm | he
  · have hgetS : src.getD idx .none = .mempool := by simp [Array.getD, hidxS, hm]
    rw [hgetS]
    dsimp only
    simp only [hne, ↓reduceIte]
    exact ⟨by simp [Array.set!, Array.setIfInBounds, hidxA],
           by simp [Array.set!, Array.setIfInBounds, hidxS], trivial⟩
  · have hgetS : src.getD idx .none = .extra := by simp [Array.getD, hidxS, he]
    rw [hgetS]
    dsimp only
    simp only [hne, ↓reduceIte]
    exact ⟨by simp [Array.set!, Array.setIfInBounds, hidxA],
           by simp [Array.set!, Array.setIfInBounds, hidxS], trivial⟩

theorem scanExtraStep_same_wtxid_preserves (k0 k1 : UInt64) (shortMap : List (UInt64 × Nat))
    (avail : Array (Option TxRef)) (src : Array TxSource) (cnt : Nat) (entry : ExtraTxnEntry)
    (idx : Nat) (existingTx : TxRef) (hidxA : idx < avail.size) (hidxS : idx < src.size)
    (hmap : lookupShortId shortMap (getShortID k0 k1 entry.wtxid) = some idx)
    (hsrc : src[idx] = .mempool ∨ src[idx] = .extra)
    (havail : avail[idx] = some existingTx)
    (hsame : existingTx.wtxid = entry.tx.wtxid) :
    scanExtraStep k0 k1 shortMap avail src cnt entry = (avail, src, cnt) := by
  have hgetA : avail.getD idx none = some existingTx := by
    simp [Array.getD, hidxA, havail]
  have heq : (Option.map (fun x => x.wtxid) (avail.getD idx none) != some entry.tx.wtxid) = false := by
    rw [hgetA]
    simp [hsame]
  unfold scanExtraStep
  dsimp only
  rw [hmap]
  dsimp only
  rcases hsrc with hm | he
  · have hgetS : src.getD idx .none = .mempool := by simp [Array.getD, hidxS, hm]
    rw [hgetS]
    dsimp only
    simp only [heq, Bool.false_eq_true, ↓reduceIte]
  · have hgetS : src.getD idx .none = .extra := by simp [Array.getD, hidxS, he]
    rw [hgetS]
    dsimp only
    simp only [heq, Bool.false_eq_true, ↓reduceIte]

theorem scanExtraStep_collided_sticky (k0 k1 : UInt64) (shortMap : List (UInt64 × Nat))
    (avail : Array (Option TxRef)) (src : Array TxSource) (cnt : Nat) (entry : ExtraTxnEntry)
    (idx : Nat) (hidxA : idx < avail.size) (hidxS : idx < src.size)
    (havail : avail[idx]? = some none) (hsrc : src[idx]? = some .collided) :
    let res := scanExtraStep k0 k1 shortMap avail src cnt entry
    res.1[idx]? = some none ∧ res.2.1[idx]? = some .collided := by
  unfold scanExtraStep
  dsimp only
  cases hlu : lookupShortId shortMap (getShortID k0 k1 entry.wtxid) with
  | none => exact ⟨havail, hsrc⟩
  | some j =>
    dsimp only
    by_cases hjeq : j = idx
    · subst hjeq
      have hget : src.getD j .none = .collided := by
        simp only [Array.getD, hidxS, ↓reduceDIte]
        have : src[j]? = some src[j] := by simp [hidxS]
        rw [this] at hsrc
        exact Option.some.inj hsrc
      rw [hget]
      exact ⟨havail, hsrc⟩
    · split
      · refine ⟨?_, ?_⟩
        · by_cases hlt : j < avail.size
          · simp [Array.set!, Array.setIfInBounds, hlt, hjeq, havail]
          · simp [Array.set!, Array.setIfInBounds, hlt, havail]
        · by_cases hlt : j < src.size
          · simp [Array.set!, Array.setIfInBounds, hlt, hjeq, hsrc]
          · simp [Array.set!, Array.setIfInBounds, hlt, hsrc]
      · exact ⟨havail, hsrc⟩
      · split
        · refine ⟨?_, ?_⟩
          · by_cases hlt : j < avail.size
            · simp [Array.set!, Array.setIfInBounds, hlt, hjeq, havail]
            · simp [Array.set!, Array.setIfInBounds, hlt, havail]
          · by_cases hlt : j < src.size
            · simp [Array.set!, Array.setIfInBounds, hlt, hjeq, hsrc]
            · simp [Array.set!, Array.setIfInBounds, hlt, hsrc]
        · exact ⟨havail, hsrc⟩

theorem scanExtraAux_collided_sticky (k0 k1 : UInt64) (shortMap : List (UInt64 × Nat))
    (shortCount : Nat) (avail : Array (Option TxRef)) (src : Array TxSource) (cnt : Nat)
    (entries : List ExtraTxnEntry) (idx : Nat) (hidxA : idx < avail.size) (hidxS : idx < src.size)
    (havail : avail[idx]? = some none) (hsrc : src[idx]? = some .collided) :
    let res := scanExtraAux k0 k1 shortMap shortCount avail src cnt entries
    res.1[idx]? = some none ∧ res.2.1[idx]? = some .collided := by
  induction entries generalizing avail src cnt with
  | nil => exact ⟨havail, hsrc⟩
  | cons entry rest ih =>
    simp only [scanExtraAux]
    have ⟨ha', hs'⟩ := scanExtraStep_collided_sticky k0 k1 shortMap avail src cnt entry idx hidxA hidxS havail hsrc
    have ⟨hszA, hszS⟩ := scanExtraStep_size k0 k1 shortMap avail src cnt entry
    split
    · exact ⟨ha', hs'⟩
    · exact ih
        (scanExtraStep k0 k1 shortMap avail src cnt entry).1
        (scanExtraStep k0 k1 shortMap avail src cnt entry).2.1
        (scanExtraStep k0 k1 shortMap avail src cnt entry).2.2
        (by omega) (by omega) ha' hs'

theorem scanMempoolAux_preserves_unmapped (k0 k1 : UInt64) (shortMap : List (UInt64 × Nat))
    (shortCount : Nat) (avail : Array (Option TxRef)) (src : Array TxSource) (cnt : Nat)
    (entries : List MempoolEntry) (pos : Nat)
    (hunmapped : ∀ sid, lookupShortId shortMap sid ≠ some pos) :
    (scanMempoolAux k0 k1 shortMap shortCount avail src cnt entries).1[pos]? = avail[pos]? := by
  induction entries generalizing avail src cnt with
  | nil => rfl
  | cons entry rest ih =>
    simp only [scanMempoolAux]
    have hstep : (scanMempoolStep k0 k1 shortMap avail src cnt entry).1[pos]? = avail[pos]? := by
      unfold scanMempoolStep
      dsimp only
      cases hlu : lookupShortId shortMap (getShortID k0 k1 entry.wtxid) with
      | none => rfl
      | some j =>
        dsimp only
        have hne : j ≠ pos := fun heq => hunmapped _ (heq ▸ hlu)
        split
        · by_cases hlt : j < avail.size
          · simp [Array.set!, Array.setIfInBounds, hlt, hne]
          · simp [Array.set!, Array.setIfInBounds, hlt]
        · rfl
        · by_cases hlt : j < avail.size
          · simp [Array.set!, Array.setIfInBounds, hlt, hne]
          · simp [Array.set!, Array.setIfInBounds, hlt]
    split
    · exact hstep
    · rw [ih]
      exact hstep

theorem scanExtraAux_preserves_unmapped (k0 k1 : UInt64) (shortMap : List (UInt64 × Nat))
    (shortCount : Nat) (avail : Array (Option TxRef)) (src : Array TxSource) (cnt : Nat)
    (entries : List ExtraTxnEntry) (pos : Nat)
    (hunmapped : ∀ sid, lookupShortId shortMap sid ≠ some pos) :
    (scanExtraAux k0 k1 shortMap shortCount avail src cnt entries).1[pos]? = avail[pos]? := by
  induction entries generalizing avail src cnt with
  | nil => rfl
  | cons entry rest ih =>
    simp only [scanExtraAux]
    have hstep : (scanExtraStep k0 k1 shortMap avail src cnt entry).1[pos]? = avail[pos]? := by
      unfold scanExtraStep
      dsimp only
      cases hlu : lookupShortId shortMap (getShortID k0 k1 entry.wtxid) with
      | none => rfl
      | some j =>
        dsimp only
        have hne : j ≠ pos := fun heq => hunmapped _ (heq ▸ hlu)
        split
        · by_cases hlt : j < avail.size
          · simp [Array.set!, Array.setIfInBounds, hlt, hne]
          · simp [Array.set!, Array.setIfInBounds, hlt]
        · rfl
        · split
          · by_cases hlt : j < avail.size
            · simp [Array.set!, Array.setIfInBounds, hlt, hne]
            · simp [Array.set!, Array.setIfInBounds, hlt]
          · rfl
    split
    · exact hstep
    · rw [ih]
      exact hstep

theorem initData_prefilled_preserved (pdb : PartiallyDownloadedBlock) (cmpct : CmpctBlock)
    (mempool : List MempoolEntry) (extra : List ExtraTxnEntry) (bucketCount : Nat := 0)
    (pdb' : PartiallyDownloadedBlock)
    (idxs : List Nat)
    (hwire : cmpct.blockTxCount ≤ UINT16_RANGE)
    (hinit : initData pdb cmpct mempool extra bucketCount = (.ok, pdb'))
    (hdec : decodePrefilledIndices cmpct.prefilledtxn cmpct.shorttxids.length = some idxs) :
    ∀ k (hk : k < cmpct.prefilledtxn.length) (hki : k < idxs.length),
      pdb'.txnAvailable[idxs[k]]? = some (some cmpct.prefilledtxn[k].tx) := by
  unfold initData at hinit
  split at hinit
  · cases hinit
  · split at hinit
    · cases hinit
    · split at hinit
      · cases hinit
      · dsimp only at hinit
        split at hinit
        · cases hinit
        · cases hm : buildShortIdMap (placePrefilledAux cmpct.shorttxids.length 0 0
              (Array.replicate cmpct.blockTxCount none) cmpct.prefilledtxn).2 cmpct.shorttxids bucketCount with
          | failed =>
            rw [hm] at hinit
            cases hinit
          | diverges =>
            rw [hm] at hinit
            cases hinit
          | ok shortMap =>
            rw [hm] at hinit
            simp only [Prod.mk.injEq] at hinit
            rcases hinit with ⟨_, rfl⟩
            intro k hk hki
            have hsz0 : (Array.replicate cmpct.blockTxCount (none : Option TxRef)).size = cmpct.blockTxCount :=
              Array.size_replicate
            have hsz1 := initData_avail_size cmpct
            have hplaced := placePrefilledAux_places_all cmpct.shorttxids.length 0 0
              (Array.replicate cmpct.blockTxCount none) cmpct.prefilledtxn idxs
              (by rw [hsz0]; simp [CmpctBlock.blockTxCount]) hdec k hk hki
            have hunmapped : ∀ sid, lookupShortId shortMap sid ≠ some idxs[k] := by
              intro sid hlu
              have hmemMap := lookupShortId_some_mem shortMap sid idxs[k] hlu
              have hslot := (buildShortIdMap_slots_exact _ cmpct.shorttxids bucketCount shortMap
                (by rw [hsz1]; exact hwire) (initData_shortids_fit cmpct) hm) (sid, idxs[k]) hmemMap
              have hnone := hslot.2
              dsimp only at hnone
              rw [hplaced] at hnone
              cases hnone
            dsimp only
            rw [scanExtraAux_preserves_unmapped _ _ _ _ _ _ _ _ idxs[k] hunmapped]
            rw [scanMempoolAux_preserves_unmapped _ _ _ _ _ _ _ _ idxs[k] hunmapped]
            exact hplaced

theorem initData_mempool_collision_never_substitutes (k0 k1 : UInt64)
    (shortMap : List (UInt64 × Nat)) (shortCount : Nat)
    (avail : Array (Option TxRef)) (src : Array TxSource) (cnt : Nat)
    (m1 m2 : MempoolEntry) (rest : List MempoolEntry) (extra : List ExtraTxnEntry)
    (idx : Nat) (hidxA : idx < avail.size) (hidxS : idx < src.size)
    (hsrc0 : src[idx] = .none)
    (hmap1 : lookupShortId shortMap (getShortID k0 k1 m1.wtxid) = some idx)
    (hmap2 : lookupShortId shortMap (getShortID k0 k1 m2.wtxid) = some idx)
    (hnoExit : cnt + 1 ≠ shortCount) :
    let r1 := scanMempoolAux k0 k1 shortMap shortCount avail src cnt (m1 :: m2 :: rest)
    let r2 := scanExtraAux k0 k1 shortMap shortCount r1.1 r1.2.1 r1.2.2 extra
    r2.1[idx]? = some none ∧ r2.2.1[idx]? = some .collided := by
  dsimp only [scanMempoolAux]
  have hstep1 : scanMempoolStep k0 k1 shortMap avail src cnt m1 =
      (avail.set! idx (some m1.tx), src.set! idx .mempool, cnt + 1) := by
    have hget : src.getD idx .none = .none := by simp [Array.getD, hidxS, hsrc0]
    unfold scanMempoolStep
    dsimp only
    rw [hmap1]
    dsimp only
    rw [hget]
  rw [hstep1]
  have hne1 : (cnt + 1 == shortCount) = false := beq_false_of_ne hnoExit
  simp only [hne1, Bool.false_eq_true, ↓reduceIte]
  have hidxA1 : idx < (avail.set! idx (some m1.tx)).size := by
    simp only [Array.size_set!]; exact hidxA
  have hidxS1 : idx < (src.set! idx .mempool).size := by
    simp only [Array.size_set!]; exact hidxS
  have hsrc1 : (src.set! idx .mempool)[idx] = .mempool := by
    simp [Array.set!, Array.setIfInBounds, hidxS]
  have ⟨ha2, hs2, _⟩ := scanMempoolStep_collision_clears_slot k0 k1 shortMap
    (avail.set! idx (some m1.tx)) (src.set! idx .mempool) (cnt + 1) m2 idx hidxA1 hidxS1 hmap2 hsrc1
  have ⟨hszA2, hszS2⟩ := scanMempoolStep_size k0 k1 shortMap
    (avail.set! idx (some m1.tx)) (src.set! idx .mempool) (cnt + 1) m2
  have hidxA2 : idx < (scanMempoolStep k0 k1 shortMap (avail.set! idx (some m1.tx)) (src.set! idx .mempool) (cnt + 1) m2).1.size := by
    omega
  have hidxS2 : idx < (scanMempoolStep k0 k1 shortMap (avail.set! idx (some m1.tx)) (src.set! idx .mempool) (cnt + 1) m2).2.1.size := by
    omega
  split
  · exact scanExtraAux_collided_sticky k0 k1 shortMap shortCount _ _ _ extra idx hidxA2 hidxS2 ha2 hs2
  · let s2 := scanMempoolStep k0 k1 shortMap (avail.set! idx (some m1.tx)) (src.set! idx .mempool) (cnt + 1) m2
    have ⟨ha3, hs3⟩ := scanMempoolAux_collided_sticky k0 k1 shortMap shortCount s2.1 s2.2.1 s2.2.2 rest idx hidxA2 hidxS2 ha2 hs2
    have ⟨hszA3, hszS3⟩ := scanMempoolAux_size k0 k1 shortMap shortCount s2.1 s2.2.1 s2.2.2 rest
    have hidxA3 : idx < (scanMempoolAux k0 k1 shortMap shortCount s2.1 s2.2.1 s2.2.2 rest).1.size := by
      rw [hszA3]; exact hidxA2
    have hidxS3 : idx < (scanMempoolAux k0 k1 shortMap shortCount s2.1 s2.2.1 s2.2.2 rest).2.1.size := by
      rw [hszS3]; exact hidxS2
    exact scanExtraAux_collided_sticky k0 k1 shortMap shortCount _ _ _ extra idx hidxA3 hidxS3 ha3 hs3

theorem isTxAvailable_iff (pdb : PartiallyDownloadedBlock) (index : Nat) :
    isTxAvailable pdb index = true ↔
      pdb.header.isNull = false ∧ ∃ tx, pdb.txnAvailable[index]? = some (some tx) := by
  unfold isTxAvailable
  cases hh : pdb.header.isNull with
  | true => simp
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, true_and]
    cases hget : pdb.txnAvailable[index]? with
    | none => simp
    | some o =>
      cases o with
      | none => simp
      | some tx => simp

theorem fillSlotsAux_none_iff (avail : Array (Option TxRef)) (i : Nat) (missing : List TxRef)
    (movedAvail : Array (Option TxRef)) (accRev : List TxRef) (hi : i ≤ avail.size) :
    (fillSlotsAux avail i missing movedAvail accRev).1 = none ↔
      missing.length < countMissingList (avail.toList.drop i) := by
  induction hn : avail.size - i using Nat.strongRecOn generalizing i missing movedAvail accRev with
  | ind n ih =>
    unfold fillSlotsAux
    by_cases hlt : i < avail.size
    · simp only [hlt, ↓reduceDIte]
      have hdrop := countMissingList_drop_succ avail.toList i (by simpa using hlt)
      have hgetEq : avail.toList[i]'(by simpa using hlt) = avail[i] := by simp
      rw [hgetEq] at hdrop
      cases hcur : avail[i] with
      | none =>
        simp only [hcur] at hdrop ⊢
        cases missing with
        | nil =>
          simp only [List.length_nil, hdrop, true_iff]
          omega
        | cons tx rest =>
          have hrec := ih (avail.size - (i + 1)) (by omega) (i + 1) rest movedAvail (tx :: accRev) (by omega) rfl
          rw [hrec]
          simp only [List.length_cons, hdrop]
          omega
      | some tx =>
        simp only [hcur] at hdrop ⊢
        have hrec := ih (avail.size - (i + 1)) (by omega) (i + 1) missing (movedAvail.set! i none) (tx :: accRev) (by omega) rfl
        rw [hrec, hdrop]
        omega
    · simp only [hlt, ↓reduceDIte]
      have heq : i = avail.size := by omega
      subst heq
      have hnil : avail.toList.drop avail.size = [] := by
        rw [List.drop_eq_nil_iff]
        simp
      rw [hnil]
      simp [countMissingList]

theorem fillSlotsAux_some_spec (avail : Array (Option TxRef)) (i : Nat) (missing : List TxRef)
    (movedAvail : Array (Option TxRef)) (accRev : List TxRef) (vtx rem : List TxRef)
    (hi : i ≤ avail.size)
    (h : (fillSlotsAux avail i missing movedAvail accRev).1 = some (vtx, rem)) :
    vtx.length = accRev.length + (avail.size - i) ∧
    rem.length + countMissingList (avail.toList.drop i) = missing.length ∧
    (∀ k, k < accRev.length → vtx[k]? = accRev.reverse[k]?) ∧
    (∀ j (hj : j < avail.size), i ≤ j →
      ∀ tx, avail[j] = some tx → vtx[accRev.length + (j - i)]? = some tx) := by
  induction hn : avail.size - i using Nat.strongRecOn generalizing i missing movedAvail accRev with
  | ind n ih =>
    unfold fillSlotsAux at h
    by_cases hlt : i < avail.size
    · simp only [hlt, ↓reduceDIte] at h
      have hdrop := countMissingList_drop_succ avail.toList i (by simpa using hlt)
      have hgetEq : avail.toList[i]'(by simpa using hlt) = avail[i] := by simp
      rw [hgetEq] at hdrop
      cases hcur : avail[i] with
      | none =>
        simp only [hcur] at hdrop h
        cases missing with
        | nil => cases h
        | cons tx rest =>
          have ⟨hlen, hrem, hpre, hpost⟩ :=
            ih (avail.size - (i + 1)) (by omega) (i + 1) rest movedAvail (tx :: accRev) (by omega) h rfl
          refine ⟨by simp at hlen; omega, by simp at hrem ⊢; omega, ?_, ?_⟩
          · intro k hk
            have hk' : k < (tx :: accRev).length := by simp; omega
            have := hpre k hk'
            rw [this, List.reverse_cons, List.getElem?_append_left (by simp; omega)]
          · intro j hj hge tx' htx'
            have hne : j ≠ i := by
              intro heq
              subst heq
              rw [hcur] at htx'
              cases htx'
            have hgt : i + 1 ≤ j := by omega
            have hstep := hpost j hj hgt tx' htx'
            have hidx : (tx :: accRev).length + (j - (i + 1)) = accRev.length + (j - i) := by
              simp; omega
            rw [← hidx]
            exact hstep
      | some tx =>
        simp only [hcur] at hdrop h
        have ⟨hlen, hrem, hpre, hpost⟩ :=
          ih (avail.size - (i + 1)) (by omega) (i + 1) missing (movedAvail.set! i none) (tx :: accRev) (by omega) h rfl
        refine ⟨by simp at hlen; omega, by omega, ?_, ?_⟩
        · intro k hk
          have hk' : k < (tx :: accRev).length := by simp; omega
          have := hpre k hk'
          rw [this, List.reverse_cons, List.getElem?_append_left (by simp; omega)]
        · intro j hj hge tx' htx'
          by_cases hjeq : j = i
          · subst hjeq
            rw [hcur] at htx'
            cases htx'
            have hk' : accRev.length < (tx :: accRev).length := by simp
            have h1 := hpre accRev.length hk'
            have hidx : accRev.length + (j - j) = accRev.length := by omega
            rw [hidx, h1, List.reverse_cons]
            rw [List.getElem?_append_right (by simp)]
            simp
          · have hgt : i + 1 ≤ j := by omega
            have hstep := hpost j hj hgt tx' htx'
            have hidx : (tx :: accRev).length + (j - (i + 1)) = accRev.length + (j - i) := by
              simp; omega
            rw [← hidx]
            exact hstep
    · simp only [hlt, ↓reduceDIte] at h
      cases h
      have heq : i = avail.size := by omega
      subst heq
      have hnil : avail.toList.drop avail.size = [] := by
        rw [List.drop_eq_nil_iff]
        simp
      refine ⟨by simp; omega, by rw [hnil]; simp [countMissingList], fun _ _ => rfl, ?_⟩
      intro j hj hge
      omega

theorem fillBlock_null_header_invalid (pdb : PartiallyDownloadedBlock) (vtxMissing : List TxRef)
    (segwitActive : Bool) (isMutated : Block → Bool → Bool) (hnull : pdb.header.isNull = true) :
    fillBlock pdb vtxMissing segwitActive isMutated = (.invalid, pdb, none) := by
  simp [fillBlock, hnull]

theorem fillBlock_ok_completeness (pdb : PartiallyDownloadedBlock) (vtxMissing : List TxRef)
    (segwitActive : Bool) (isMutated : Block → Bool → Bool)
    (pdb' : PartiallyDownloadedBlock) (blk : Block)
    (h : fillBlock pdb vtxMissing segwitActive isMutated = (.ok, pdb', some blk)) :
    pdb.header.isNull = false ∧
    pdb' = PartiallyDownloadedBlock.empty ∧
    blk.header = pdb.header ∧
    blk.vtx.length = pdb.txnAvailable.size ∧
    vtxMissing.length = countMissing pdb.txnAvailable ∧
    (∀ i (hi : i < pdb.txnAvailable.size) tx, pdb.txnAvailable[i] = some tx → blk.vtx[i]? = some tx) ∧
    isMutated blk segwitActive = false := by
  unfold fillBlock at h
  cases hh : pdb.header.isNull with
  | true => simp [hh] at h
  | false =>
    simp only [hh, Bool.false_eq_true, ↓reduceIte] at h
    cases hf : fillSlotsAux pdb.txnAvailable 0 vtxMissing pdb.txnAvailable [] with
    | mk res moved =>
      cases res with
      | none => simp [hf] at h
      | some p =>
        rcases p with ⟨vtx, rem⟩
        simp only [hf] at h
        split at h
        · cases h
        · next hremEmpty =>
          split at h
          · cases h
          · next hnotMut =>
            simp only [Prod.mk.injEq, Option.some.injEq] at h
            rcases h with ⟨_, rfl, rfl⟩
            have hremNil : rem = [] := by
              cases rem with
              | nil => rfl
              | cons _ _ => simp at hremEmpty
            have hfs : (fillSlotsAux pdb.txnAvailable 0 vtxMissing pdb.txnAvailable []).1 = some (vtx, rem) := by
              rw [hf]
            have ⟨hlen, hcnt, _, hpost⟩ :=
              fillSlotsAux_some_spec pdb.txnAvailable 0 vtxMissing pdb.txnAvailable [] vtx rem (Nat.zero_le _) hfs
            refine ⟨rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩
            · simp at hlen
              exact hlen
            · subst hremNil
              simp only [List.length_nil, Nat.zero_add, List.drop_zero] at hcnt
              exact hcnt.symm
            · intro i hi tx htx
              simpa using hpost i hi (Nat.zero_le i) tx htx
            · cases hm : isMutated { header := pdb.header, vtx := vtx } segwitActive with
              | false => rfl
              | true => exact absurd hm hnotMut

theorem fillBlock_single_use (pdb : PartiallyDownloadedBlock) (vtxMissing vtxMissing2 : List TxRef)
    (segwitActive segwitActive2 : Bool) (isMutated isMutated2 : Block → Bool → Bool)
    (pdb' : PartiallyDownloadedBlock) (blk : Block)
    (h : fillBlock pdb vtxMissing segwitActive isMutated = (.ok, pdb', some blk)) :
    fillBlock pdb' vtxMissing2 segwitActive2 isMutated2 = (.invalid, pdb', none) := by
  have ⟨_, hpdb', _, _, _, _, _⟩ := fillBlock_ok_completeness pdb vtxMissing segwitActive isMutated pdb' blk h
  subst hpdb'
  exact fillBlock_null_header_invalid PartiallyDownloadedBlock.empty vtxMissing2 segwitActive2 isMutated2 rfl

theorem fillBlock_count_mismatch_invalid (pdb : PartiallyDownloadedBlock) (vtxMissing : List TxRef)
    (segwitActive : Bool) (isMutated : Block → Bool → Bool)
    (hne : vtxMissing.length ≠ countMissing pdb.txnAvailable) :
    (fillBlock pdb vtxMissing segwitActive isMutated).1 = .invalid := by
  unfold fillBlock
  cases hh : pdb.header.isNull with
  | true => simp
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases hf : fillSlotsAux pdb.txnAvailable 0 vtxMissing pdb.txnAvailable [] with
    | mk res moved =>
      cases res with
      | none => rfl
      | some p =>
        rcases p with ⟨vtx, rem⟩
        have hfs : (fillSlotsAux pdb.txnAvailable 0 vtxMissing pdb.txnAvailable []).1 = some (vtx, rem) := by
          rw [hf]
        have ⟨_, hcnt, _, _⟩ :=
          fillSlotsAux_some_spec pdb.txnAvailable 0 vtxMissing pdb.txnAvailable [] vtx rem (Nat.zero_le _) hfs
        simp only [List.drop_zero] at hcnt
        have hremNe : rem.length ≠ 0 := by
          intro h0
          apply hne
          unfold countMissing
          omega
        have hnotEmpty : (!rem.isEmpty) = true := by
          cases rem with
          | nil => simp at hremNe
          | cons _ _ => rfl
        simp [hnotEmpty]

theorem fillBlock_mutated_failed (pdb : PartiallyDownloadedBlock) (vtxMissing : List TxRef)
    (segwitActive : Bool) (isMutated : Block → Bool → Bool)
    (hhdr : pdb.header.isNull = false)
    (vtx : List TxRef) (moved : Array (Option TxRef))
    (hslots : fillSlotsAux pdb.txnAvailable 0 vtxMissing pdb.txnAvailable [] = (some (vtx, []), moved))
    (hmut : isMutated { header := pdb.header, vtx := vtx } segwitActive = true) :
    fillBlock pdb vtxMissing segwitActive isMutated = (.failed, PartiallyDownloadedBlock.empty, none) := by
  simp [fillBlock, hhdr, hslots, hmut]

theorem diffSer64Step_max_none (shift : UInt64) :
    DifferenceFormatter.ser shift (UInt64.ofNat MAX_UINT64) = none := by
  simp [DifferenceFormatter.ser]

theorem diffSer64Step_roundtrip (shift v delta nextShift : UInt64)
    (h : DifferenceFormatter.ser shift v = some (delta, nextShift))
    (hcs : delta.toNat ≤ MAX_COMPACT_SIZE) :
    DifferenceFormatter.unser shift delta = some (v, nextShift) ∧
    nextShift.toNat = v.toNat + 1 ∧
    v.toNat < MAX_UINT64 := by
  unfold DifferenceFormatter.ser at h
  split at h
  · cases h
  · next hok =>
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    have hnotLt : ¬ (v < shift) := by
      intro hlt
      apply hok
      simp [hlt]
    have hnotMax : v ≠ UInt64.ofNat MAX_UINT64 := by
      intro heq
      apply hok
      simp [heq]
    have hvge : shift.toNat ≤ v.toNat := by
      have : ¬ (v.toNat < shift.toNat) := fun hlt => hnotLt (by simpa [UInt64.lt_iff_toNat_lt] using hlt)
      omega
    have hvlt : v.toNat < MAX_UINT64 := by
      have hlt64 : v.toNat < UInt64.size := v.toNat_lt
      have hmax : MAX_UINT64 = 18446744073709551615 := rfl
      have hsize : UInt64.size = 18446744073709551616 := rfl
      cases Nat.lt_or_ge v.toNat MAX_UINT64 with
      | inl hlt => exact hlt
      | inr hge =>
        exfalso
        apply hnotMax
        apply UInt64.eq_of_toBitVec_eq
        apply BitVec.eq_of_toNat_eq
        change v.toNat = (UInt64.ofNat MAX_UINT64).toNat
        have hm : (UInt64.ofNat MAX_UINT64).toNat = MAX_UINT64 := by decide
        omega
    have hdeltaNat : (v - shift).toNat = v.toNat - shift.toNat := by
      rw [UInt64.toNat_sub_of_le]
      exact hvge
    have hsub : shift + (v - shift) = v := by
      apply UInt64.eq_of_toBitVec_eq
      apply BitVec.eq_of_toNat_eq
      change (shift + (v - shift)).toNat = v.toNat
      rw [UInt64.toNat_add, hdeltaNat]
      have hlt64 : v.toNat < UInt64.size := v.toNat_lt
      have hsum : shift.toNat + (v.toNat - shift.toNat) = v.toNat := by omega
      rw [hsum, Nat.mod_eq_of_lt hlt64]
    have hnotWrap : ¬ (v < v - shift) := by
      rw [UInt64.lt_iff_toNat_lt, hdeltaNat]
      omega
    have hnext : (v + 1).toNat = v.toNat + 1 := by
      have hmax : MAX_UINT64 = 18446744073709551615 := rfl
      have hsize : UInt64.size = 18446744073709551616 := rfl
      rw [UInt64.toNat_add]
      change (v.toNat + 1) % UInt64.size = v.toNat + 1
      rw [Nat.mod_eq_of_lt]
      omega
    refine ⟨?_, hnext, hvlt⟩
    unfold DifferenceFormatter.unser
    have hnotGt : ¬ ((v - shift).toNat > MAX_COMPACT_SIZE) := by omega
    simp [hnotGt, hsub, hnotWrap, hnotMax]

theorem diffUnser64Step_overflow_none (shift n : UInt64)
    (hover : shift.toNat + n.toNat ≥ MAX_UINT64) :
    DifferenceFormatter.unser shift n = none := by
  unfold DifferenceFormatter.unser
  split
  · rfl
  · next hle =>
    have hmax : MAX_UINT64 = 18446744073709551615 := rfl
    have hsize : UInt64.size = 18446744073709551616 := rfl
    have hshiftLt : shift.toNat < UInt64.size := shift.toNat_lt
    have hnLt : n.toNat < UInt64.size := n.toNat_lt
    by_cases heq : shift.toNat + n.toNat = MAX_UINT64
    · have hsumEq : shift + n = UInt64.ofNat MAX_UINT64 := by
        apply UInt64.eq_of_toBitVec_eq
        apply BitVec.eq_of_toNat_eq
        change (shift + n).toNat = (UInt64.ofNat MAX_UINT64).toNat
        rw [UInt64.toNat_add]
        have hm : (UInt64.ofNat MAX_UINT64).toNat = MAX_UINT64 := by decide
        rw [hm, Nat.mod_eq_of_lt]
        · exact heq
        · omega
      simp [hsumEq]
    · have hsumLt : (shift + n) < n := by
        rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_add]
        have hmod : (shift.toNat + n.toNat) % UInt64.size = shift.toNat + n.toNat - UInt64.size := by
          have h1 : shift.toNat + n.toNat ≥ UInt64.size := by omega
          have h2 : shift.toNat + n.toNat - UInt64.size < UInt64.size := by omega
          have h3 : shift.toNat + n.toNat = (shift.toNat + n.toNat - UInt64.size) + UInt64.size := by omega
          conv => lhs; rw [h3]
          rw [Nat.add_mod_right, Nat.mod_eq_of_lt h2]
        rw [hmod]
        omega
      simp [hsumLt]

theorem initData_txcount_overflow_invalid (pdb : PartiallyDownloadedBlock) (cmpct : CmpctBlock)
    (mempool : List MempoolEntry) (extra : List ExtraTxnEntry) (bucketCount : Nat)
    (hover : cmpct.blockTxCount > MAX_BLOCK_TX_COUNT) :
    initData pdb cmpct mempool extra bucketCount = (.invalid, pdb) := by
  unfold initData
  split
  · rfl
  · rfl

theorem initData_reinit_nonempty_avail_invalid (pdb : PartiallyDownloadedBlock) (cmpct : CmpctBlock)
    (mempool : List MempoolEntry) (extra : List ExtraTxnEntry) (bucketCount : Nat)
    (hne : pdb.txnAvailable.isEmpty = false) :
    initData pdb cmpct mempool extra bucketCount = (.invalid, pdb) := by
  unfold initData
  split
  · rfl
  · split
    · rfl
    · simp [hne]

end CmpctBlock
