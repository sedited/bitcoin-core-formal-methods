import CmpctBlock
import Proofs

namespace CmpctBlock

def TX_REF_BYTES : Nat := 16
def TX_SOURCE_BYTES : Nat := 1
def SHORTTXID_MAP_ENTRY_BYTES : Nat := 24
def MEMPOOL_SCAN_ENTRY_BYTES : Nat := 40

def INIT_DATA_PREFILLED_SLOPE : Nat := 2
def INIT_DATA_SHORTID_SLOPE : Nat := 2
def INIT_DATA_MEMPOOL_SLOPE : Nat := 1
def INIT_DATA_EXTRA_SLOPE : Nat := 1
def INIT_DATA_CONST_STEPS : Nat := 3

def FILL_BLOCK_TX_SLOPE : Nat := 1
def FILL_BLOCK_CONST_STEPS : Nat := 3

def placePrefilledWithSteps (shortCount nextMin i : Nat)
    (avail : Array (Option TxRef)) : List PrefilledTx → (Bool × Array (Option TxRef)) × Nat
  | [] => ((true, avail), 0)
  | p :: rest =>
    if p.tx.isNull then
      ((false, avail), 1)
    else
      let pos := nextMin + p.index.toNat
      if pos > MAX_UINT16 then
        ((false, avail), 1)
      else if pos > shortCount + i then
        ((false, avail), 1)
      else
        let (res, st) := placePrefilledWithSteps shortCount (pos + 1) (i + 1) (avail.set! pos (some p.tx)) rest
        (res, st + 1)

def nextEmptySlotWithSteps (avail : Array (Option TxRef)) (pos : Nat) : Nat × Nat :=
  if h : pos < avail.size then
    match avail[pos] with
    | some _ =>
      let (slot, st) := nextEmptySlotWithSteps avail (pos + 1)
      (slot, st + 1)
    | none => (pos, 1)
  else
    (pos, 1)
termination_by avail.size - pos

def scanIndexOffsetWithSteps (avail : Array (Option TxRef)) (i off : Nat) : Option Nat × Nat :=
  let (p, st1) := nextEmptySlotWithSteps avail (i + off)
  if p < i + UINT16_RANGE then
    (some (p - i), st1)
  else
    let (q, st2) := nextEmptySlotWithSteps avail i
    if q < i + off then (some (q - i), st1 + st2) else (none, st1 + st2)

def buildShortIdMapWithSteps (avail : Array (Option TxRef)) (i off : Nat)
    (acc : List (UInt64 × Nat)) (dup : Bool) (bucketCount : Nat := 0) :
    List UInt64 → ShortIdMapResult × Nat
  | [] => (if dup then .failed else .ok acc, 0)
  | sid :: rest =>
    match scanIndexOffsetWithSteps avail i off with
    | (none, stSlot) => (.diverges, stSlot)
    | (some off', stSlot) =>
      let (acc', isDup) := assignShortId acc sid ((i + off') % UINT16_RANGE)
      if bucketSize bucketCount acc' (bucketOf bucketCount sid) > MAX_SHORTTXID_BUCKET_SIZE then
        (.failed, stSlot)
      else
        let (res, stRest) := buildShortIdMapWithSteps avail (i + 1) off' acc' (dup || isDup) bucketCount rest
        (res, stSlot + stRest)

def scanMempoolWithSteps (k0 k1 : UInt64) (shortMap : List (UInt64 × Nat)) (shortCount : Nat)
    (avail : Array (Option TxRef)) (src : Array TxSource) (availCount : Nat) :
    List MempoolEntry → (Array (Option TxRef) × Array TxSource × Nat) × Nat
  | [] => ((avail, src, availCount), 0)
  | entry :: rest =>
    let (avail', src', cnt') := scanMempoolStep k0 k1 shortMap avail src availCount entry
    if cnt' == shortCount then
      ((avail', src', cnt'), 1)
    else
      let (res, st) := scanMempoolWithSteps k0 k1 shortMap shortCount avail' src' cnt' rest
      (res, st + 1)

def scanExtraWithSteps (k0 k1 : UInt64) (shortMap : List (UInt64 × Nat)) (shortCount : Nat)
    (avail : Array (Option TxRef)) (src : Array TxSource) (availCount : Nat) :
    List ExtraTxnEntry → (Array (Option TxRef) × Array TxSource × Nat) × Nat
  | [] => ((avail, src, availCount), 0)
  | entry :: rest =>
    let (avail', src', cnt') := scanExtraStep k0 k1 shortMap avail src availCount entry
    if cnt' == shortCount then
      ((avail', src', cnt'), 1)
    else
      let (res, st) := scanExtraWithSteps k0 k1 shortMap shortCount avail' src' cnt' rest
      (res, st + 1)

def initDataWithSteps (pdb : PartiallyDownloadedBlock) (cmpct : CmpctBlock)
    (mempool : List MempoolEntry) (extra : List ExtraTxnEntry) (bucketCount : Nat := 0) :
    (ReadStatus × PartiallyDownloadedBlock) × Nat :=
  if cmpct.header.isNull || (cmpct.shorttxids.isEmpty && cmpct.prefilledtxn.isEmpty) then
    ((.invalid, pdb), 1)
  else if cmpct.blockTxCount > MAX_BLOCK_TX_COUNT then
    ((.invalid, pdb), 2)
  else if !pdb.header.isNull || !pdb.txnAvailable.isEmpty then
    ((.invalid, pdb), 3)
  else
    let txCount := cmpct.blockTxCount
    let avail0 : Array (Option TxRef) := Array.replicate txCount none
    let ((preOk, avail1), stPre) := placePrefilledWithSteps cmpct.shorttxids.length 0 0 avail0 cmpct.prefilledtxn
    if !preOk then
      ((.invalid, { header := cmpct.header, txnAvailable := avail1 }), 3 + stPre)
    else
      let (mRes, stMap) := buildShortIdMapWithSteps avail1 0 0 [] false bucketCount cmpct.shorttxids
      match mRes with
      | .diverges =>
        ((.diverges, { header := cmpct.header, txnAvailable := avail1 }), 3 + stPre + stMap)
      | .failed =>
        ((.failed, { header := cmpct.header, txnAvailable := avail1 }), 3 + stPre + stMap)
      | .ok shortMap =>
        let (k0, k1) := fillShortTxIDSelector cmpct.header cmpct.nonce
        let src0 : Array TxSource := Array.replicate txCount .none
        let shortCount := cmpct.shorttxids.length
        let ((avail2, src2, cnt2), stMp) :=
          scanMempoolWithSteps k0 k1 shortMap shortCount avail1 src0 0 mempool
        let ((avail3, _, _), stEx) :=
          scanExtraWithSteps k0 k1 shortMap shortCount avail2 src2 cnt2 extra
        ((.ok, { header := cmpct.header, txnAvailable := avail3 }),
          3 + stPre + stMap + stMp + stEx)

def initDataHashProbeBound (shortCount mempoolLen extraLen : Nat) : Nat :=
  MAX_SHORTTXID_BUCKET_SIZE * (shortCount + mempoolLen + extraLen)

def fillSlotsWithSteps (avail : Array (Option TxRef)) (i : Nat) (missing : List TxRef)
    (movedAvail : Array (Option TxRef)) (accRev : List TxRef) :
    (Option (List TxRef × List TxRef) × Array (Option TxRef)) × Nat :=
  if h : i < avail.size then
    match avail[i] with
    | none =>
      match missing with
      | [] => ((none, movedAvail), 1)
      | tx :: rest =>
        let (res, st) := fillSlotsWithSteps avail (i + 1) rest movedAvail (tx :: accRev)
        (res, st + 1)
    | some tx =>
      let (res, st) := fillSlotsWithSteps avail (i + 1) missing (movedAvail.set! i none) (tx :: accRev)
      (res, st + 1)
  else
    ((some (accRev.reverse, missing), movedAvail), 0)
termination_by avail.size - i

def fillBlockWithSteps (pdb : PartiallyDownloadedBlock) (vtxMissing : List TxRef)
    (segwitActive : Bool) (isMutated : Block → Bool → Bool) :
    (ReadStatus × PartiallyDownloadedBlock × Option Block) × Nat :=
  if pdb.header.isNull then
    ((.invalid, pdb, none), 1)
  else
    let (slotRes, stSlots) := fillSlotsWithSteps pdb.txnAvailable 0 vtxMissing pdb.txnAvailable []
    match slotRes with
    | (none, movedAvail) =>
      ((.invalid, { pdb with txnAvailable := movedAvail }, none), 1 + stSlots)
    | (some (vtx, remMissing), _) =>
      let cleared : PartiallyDownloadedBlock := PartiallyDownloadedBlock.empty
      if !remMissing.isEmpty then
        ((.invalid, cleared, none), 2 + stSlots)
      else
        let blk : Block := { header := pdb.header, vtx := vtx }
        if isMutated blk segwitActive then
          ((.failed, cleared, none), 3 + stSlots)
        else
          ((.ok, cleared, some blk), 3 + stSlots)

def initDataWorkingBytes (txCount shortCount : Nat) : Nat :=
  txCount * (TX_REF_BYTES + TX_SOURCE_BYTES) + shortCount * SHORTTXID_MAP_ENTRY_BYTES

theorem placePrefilledWithSteps_spec (shortCount nextMin i : Nat)
    (avail : Array (Option TxRef)) (prefilled : List PrefilledTx) :
    (placePrefilledWithSteps shortCount nextMin i avail prefilled).1 =
      placePrefilledAux shortCount nextMin i avail prefilled ∧
    (placePrefilledWithSteps shortCount nextMin i avail prefilled).2 ≤ prefilled.length := by
  induction prefilled generalizing nextMin i avail with
  | nil => simp [placePrefilledWithSteps, placePrefilledAux]
  | cons p rest ih =>
    simp only [placePrefilledWithSteps, placePrefilledAux, List.length_cons]
    split
    · exact ⟨rfl, by omega⟩
    · split
      · exact ⟨rfl, by omega⟩
      · split
        · exact ⟨rfl, by omega⟩
        · have ⟨heq, hle⟩ := ih (nextMin + p.index.toNat + 1) (i + 1) (avail.set! (nextMin + p.index.toNat) (some p.tx))
          exact ⟨heq, by omega⟩

theorem nextEmptySlotWithSteps_spec (avail : Array (Option TxRef)) (pos : Nat) :
    (nextEmptySlotWithSteps avail pos).1 = nextEmptySlot avail pos ∧
    (nextEmptySlotWithSteps avail pos).2 = (nextEmptySlot avail pos - pos) + 1 ∧
    (pos ≤ avail.size → nextEmptySlot avail pos ≤ avail.size) := by
  induction hn : avail.size - pos using Nat.strongRecOn generalizing pos with
  | ind n ih =>
    unfold nextEmptySlotWithSteps nextEmptySlot
    by_cases hlt : pos < avail.size
    · simp only [hlt, ↓reduceDIte]
      cases hval : avail[pos] with
      | some tx =>
        dsimp only
        have ⟨heq, hst, hle⟩ := ih (avail.size - (pos + 1)) (by omega) (pos + 1) rfl
        have hge := nextEmptySlot_ge avail (pos + 1)
        refine ⟨heq, ?_, ?_⟩
        · rw [hst]
          omega
        · intro _
          exact hle (by omega)
      | none =>
        dsimp only
        refine ⟨rfl, by omega, fun _ => by omega⟩
    · simp only [hlt, ↓reduceDIte]
      refine ⟨trivial, by omega, fun h => h⟩

theorem scanIndexOffsetWithSteps_val (avail : Array (Option TxRef)) (i off : Nat) :
    (scanIndexOffsetWithSteps avail i off).1 = scanIndexOffset avail i off := by
  unfold scanIndexOffsetWithSteps scanIndexOffset
  have ⟨h1, _, _⟩ := nextEmptySlotWithSteps_spec avail (i + off)
  have ⟨h2, _, _⟩ := nextEmptySlotWithSteps_spec avail i
  rcases hp : nextEmptySlotWithSteps avail (i + off) with ⟨p, st1⟩
  rcases hq : nextEmptySlotWithSteps avail i with ⟨q, st2⟩
  rw [hp] at h1
  rw [hq] at h2
  dsimp only at h1 h2 ⊢
  subst h1 h2
  split
  · rfl
  · split <;> rfl

theorem scanIndexOffsetWithSteps_small (avail : Array (Option TxRef)) (i off : Nat)
    (hsz : avail.size < UINT16_RANGE) (hoff : off < UINT16_RANGE) :
    scanIndexOffsetWithSteps avail i off =
      (some (nextEmptySlot avail (i + off) - i), (nextEmptySlot avail (i + off) - (i + off)) + 1) := by
  have ⟨h1, hst, _⟩ := nextEmptySlotWithSteps_spec avail (i + off)
  have hmax := nextEmptySlot_le_max avail (i + off)
  have hlt : nextEmptySlot avail (i + off) < i + UINT16_RANGE := by
    unfold UINT16_RANGE at hsz hoff ⊢
    omega
  unfold scanIndexOffsetWithSteps
  rcases hp : nextEmptySlotWithSteps avail (i + off) with ⟨p, st1⟩
  rw [hp] at h1 hst
  dsimp only at h1 hst ⊢
  subst h1 hst
  simp [hlt]

theorem buildShortIdMapWithSteps_val (avail : Array (Option TxRef)) (i off : Nat)
    (acc : List (UInt64 × Nat)) (dup : Bool) (bucketCount : Nat) (sids : List UInt64) :
    (buildShortIdMapWithSteps avail i off acc dup bucketCount sids).1 =
      buildShortIdMapAux avail i off acc dup bucketCount sids := by
  induction sids generalizing i off acc dup with
  | nil => simp [buildShortIdMapWithSteps, buildShortIdMapAux]
  | cons sid rest ih =>
    simp only [buildShortIdMapWithSteps, buildShortIdMapAux]
    have hv := scanIndexOffsetWithSteps_val avail i off
    rcases hs : scanIndexOffsetWithSteps avail i off with ⟨r, st⟩
    rw [hs] at hv
    dsimp only at hv
    rw [← hv]
    cases r with
    | none => rfl
    | some off' =>
      dsimp only
      rcases assignShortId acc sid ((i + off') % UINT16_RANGE) with ⟨acc', isDup⟩
      dsimp only
      split
      · rfl
      · exact ih (i + 1) off' acc' (dup || isDup)

theorem buildShortIdMapWithSteps_spec (avail : Array (Option TxRef)) (i off : Nat)
    (acc : List (UInt64 × Nat)) (dup : Bool) (bucketCount : Nat) (sids : List UInt64) :
    (buildShortIdMapWithSteps avail i off acc dup bucketCount sids).1 =
      buildShortIdMapAux avail i off acc dup bucketCount sids ∧
    (avail.size < UINT16_RANGE → off < UINT16_RANGE →
      (buildShortIdMapWithSteps avail i off acc dup bucketCount sids).2 ≤
        (avail.size - (i + off)) + sids.length) := by
  refine ⟨buildShortIdMapWithSteps_val avail i off acc dup bucketCount sids, ?_⟩
  intro hsz hoff
  induction sids generalizing i off acc dup with
  | nil => simp [buildShortIdMapWithSteps]
  | cons sid rest ih =>
    simp only [buildShortIdMapWithSteps, List.length_cons]
    rw [scanIndexOffsetWithSteps_small avail i off hsz hoff]
    have ⟨_, _, hslotLe⟩ := nextEmptySlotWithSteps_spec avail (i + off)
    have hslotGe := nextEmptySlot_ge avail (i + off)
    have hmax := nextEmptySlot_le_max avail (i + off)
    have hoff' : nextEmptySlot avail (i + off) - i < UINT16_RANGE := (scanIndexOffset_small avail i off hsz hoff).2
    dsimp only
    rcases assignShortId acc sid ((i + (nextEmptySlot avail (i + off) - i)) % UINT16_RANGE) with ⟨acc', isDup⟩
    dsimp only
    split
    · omega
    · have hst := ih (i + 1) (nextEmptySlot avail (i + off) - i) acc' (dup || isDup) hoff'
      have hpos : i + 1 + (nextEmptySlot avail (i + off) - i) = nextEmptySlot avail (i + off) + 1 := by omega
      rw [hpos] at hst
      by_cases hle : i + off ≤ avail.size
      · have := hslotLe hle
        omega
      · have hnot : ¬ (i + off < avail.size) := by omega
        have heqSlot : nextEmptySlot avail (i + off) = i + off := by
          unfold nextEmptySlot
          simp [hnot]
        omega

theorem scanMempoolWithSteps_spec (k0 k1 : UInt64) (shortMap : List (UInt64 × Nat))
    (shortCount : Nat) (avail : Array (Option TxRef)) (src : Array TxSource) (cnt : Nat)
    (entries : List MempoolEntry) :
    (scanMempoolWithSteps k0 k1 shortMap shortCount avail src cnt entries).1 =
      scanMempoolAux k0 k1 shortMap shortCount avail src cnt entries ∧
    (scanMempoolWithSteps k0 k1 shortMap shortCount avail src cnt entries).2 ≤ entries.length := by
  induction entries generalizing avail src cnt with
  | nil => simp [scanMempoolWithSteps, scanMempoolAux]
  | cons entry rest ih =>
    simp only [scanMempoolWithSteps, scanMempoolAux, List.length_cons]
    rcases hst : scanMempoolStep k0 k1 shortMap avail src cnt entry with ⟨avail', src', cnt'⟩
    dsimp only
    split
    · exact ⟨rfl, by omega⟩
    · have ⟨heq, hle⟩ := ih avail' src' cnt'
      exact ⟨heq, by omega⟩

theorem scanExtraWithSteps_spec (k0 k1 : UInt64) (shortMap : List (UInt64 × Nat))
    (shortCount : Nat) (avail : Array (Option TxRef)) (src : Array TxSource) (cnt : Nat)
    (entries : List ExtraTxnEntry) :
    (scanExtraWithSteps k0 k1 shortMap shortCount avail src cnt entries).1 =
      scanExtraAux k0 k1 shortMap shortCount avail src cnt entries ∧
    (scanExtraWithSteps k0 k1 shortMap shortCount avail src cnt entries).2 ≤ entries.length := by
  induction entries generalizing avail src cnt with
  | nil => simp [scanExtraWithSteps, scanExtraAux]
  | cons entry rest ih =>
    simp only [scanExtraWithSteps, scanExtraAux, List.length_cons]
    rcases hst : scanExtraStep k0 k1 shortMap avail src cnt entry with ⟨avail', src', cnt'⟩
    dsimp only
    split
    · exact ⟨rfl, by omega⟩
    · have ⟨heq, hle⟩ := ih avail' src' cnt'
      exact ⟨heq, by omega⟩

theorem initDataWithSteps_spec (pdb : PartiallyDownloadedBlock) (cmpct : CmpctBlock)
    (mempool : List MempoolEntry) (extra : List ExtraTxnEntry) (bucketCount : Nat := 0) :
    (initDataWithSteps pdb cmpct mempool extra bucketCount).1 = initData pdb cmpct mempool extra bucketCount ∧
    (cmpct.blockTxCount < UINT16_RANGE →
    (initDataWithSteps pdb cmpct mempool extra bucketCount).2 ≤
      INIT_DATA_PREFILLED_SLOPE * cmpct.prefilledtxn.length +
      INIT_DATA_SHORTID_SLOPE * cmpct.shorttxids.length +
      INIT_DATA_MEMPOOL_SLOPE * mempool.length +
      INIT_DATA_EXTRA_SLOPE * extra.length +
      INIT_DATA_CONST_STEPS) := by
  unfold initDataWithSteps initData
  unfold INIT_DATA_PREFILLED_SLOPE INIT_DATA_SHORTID_SLOPE INIT_DATA_MEMPOOL_SLOPE
    INIT_DATA_EXTRA_SLOPE INIT_DATA_CONST_STEPS
  split
  · exact ⟨rfl, fun _ => by omega⟩
  · split
    · exact ⟨rfl, fun _ => by omega⟩
    · split
      · exact ⟨rfl, fun _ => by omega⟩
      · dsimp only
        have ⟨hpreEq, hpreLe⟩ := placePrefilledWithSteps_spec cmpct.shorttxids.length 0 0
          (Array.replicate cmpct.blockTxCount none) cmpct.prefilledtxn
        rcases hp : placePrefilledWithSteps cmpct.shorttxids.length 0 0
          (Array.replicate cmpct.blockTxCount none) cmpct.prefilledtxn with ⟨⟨preOk, avail1⟩, stPre⟩
        rw [hp] at hpreEq hpreLe
        dsimp only at hpreEq hpreLe
        rw [← hpreEq]
        dsimp only
        split
        · exact ⟨rfl, fun _ => by omega⟩
        · have ⟨hmapEq, hmapLe⟩ := buildShortIdMapWithSteps_spec avail1 0 0 [] false bucketCount cmpct.shorttxids
          have hsz1 : avail1.size = cmpct.shorttxids.length + cmpct.prefilledtxn.length := by
            have h1 := placePrefilledAux_size cmpct.shorttxids.length 0 0
              (Array.replicate cmpct.blockTxCount none) cmpct.prefilledtxn
            rw [← hpreEq] at h1
            dsimp only at h1
            rw [h1, Array.size_replicate]
            rfl
          rw [hsz1] at hmapLe
          rcases hm : buildShortIdMapWithSteps avail1 0 0 [] false bucketCount cmpct.shorttxids with ⟨mOpt, stMap⟩
          rw [hm] at hmapEq hmapLe
          dsimp only at hmapEq hmapLe
          unfold buildShortIdMap
          rw [← hmapEq]
          have hmapLe' : cmpct.blockTxCount < UINT16_RANGE → stMap ≤ cmpct.shorttxids.length + cmpct.prefilledtxn.length - (0 + 0) + cmpct.shorttxids.length :=
            fun hw => hmapLe (by unfold CmpctBlock.blockTxCount at hw; exact hw) (by unfold UINT16_RANGE; omega)
          cases mOpt with
          | diverges =>
            dsimp only
            exact ⟨rfl, fun hw => by have := hmapLe' hw; omega⟩
          | failed =>
            dsimp only
            exact ⟨rfl, fun hw => by have := hmapLe' hw; omega⟩
          | ok shortMap =>
            dsimp only
            rcases hk : fillShortTxIDSelector cmpct.header cmpct.nonce with ⟨k0, k1⟩
            dsimp only
            have ⟨hmpEq, hmpLe⟩ := scanMempoolWithSteps_spec k0 k1 shortMap cmpct.shorttxids.length
              avail1 (Array.replicate cmpct.blockTxCount .none) 0 mempool
            rcases hmp : scanMempoolWithSteps k0 k1 shortMap cmpct.shorttxids.length
              avail1 (Array.replicate cmpct.blockTxCount .none) 0 mempool with ⟨⟨avail2, src2, cnt2⟩, stMp⟩
            rw [hmp] at hmpEq hmpLe
            dsimp only at hmpEq hmpLe
            rw [← hmpEq]
            dsimp only
            have ⟨hexEq, hexLe⟩ := scanExtraWithSteps_spec k0 k1 shortMap cmpct.shorttxids.length
              avail2 src2 cnt2 extra
            rcases hex : scanExtraWithSteps k0 k1 shortMap cmpct.shorttxids.length
              avail2 src2 cnt2 extra with ⟨⟨avail3, src3, cnt3⟩, stEx⟩
            rw [hex] at hexEq hexLe
            dsimp only at hexEq hexLe
            rw [← hexEq]
            exact ⟨rfl, fun hw => by have := hmapLe' hw; omega⟩

theorem fillSlotsWithSteps_spec (avail : Array (Option TxRef)) (i : Nat) (missing : List TxRef)
    (movedAvail : Array (Option TxRef)) (accRev : List TxRef) :
    (fillSlotsWithSteps avail i missing movedAvail accRev).1 =
      fillSlotsAux avail i missing movedAvail accRev ∧
    (fillSlotsWithSteps avail i missing movedAvail accRev).2 ≤ avail.size - i := by
  induction hn : avail.size - i using Nat.strongRecOn generalizing i missing movedAvail accRev with
  | ind n ih =>
    unfold fillSlotsWithSteps fillSlotsAux
    by_cases hlt : i < avail.size
    · simp only [hlt, ↓reduceDIte]
      cases hcur : avail[i] with
      | none =>
        dsimp only
        cases missing with
        | nil =>
          dsimp only
          exact ⟨rfl, by omega⟩
        | cons tx rest =>
          dsimp only
          have ⟨heq, hle⟩ := ih (avail.size - (i + 1)) (by omega) (i + 1) rest movedAvail (tx :: accRev) rfl
          exact ⟨heq, by omega⟩
      | some tx =>
        dsimp only
        have ⟨heq, hle⟩ := ih (avail.size - (i + 1)) (by omega) (i + 1) missing (movedAvail.set! i none) (tx :: accRev) rfl
        exact ⟨heq, by omega⟩
    · simp only [hlt, ↓reduceDIte]
      exact ⟨trivial, by omega⟩

theorem fillBlockWithSteps_spec (pdb : PartiallyDownloadedBlock) (vtxMissing : List TxRef)
    (segwitActive : Bool) (isMutated : Block → Bool → Bool) :
    (fillBlockWithSteps pdb vtxMissing segwitActive isMutated).1 =
      fillBlock pdb vtxMissing segwitActive isMutated ∧
    (fillBlockWithSteps pdb vtxMissing segwitActive isMutated).2 ≤
      FILL_BLOCK_TX_SLOPE * pdb.txnAvailable.size + FILL_BLOCK_CONST_STEPS := by
  unfold fillBlockWithSteps fillBlock FILL_BLOCK_TX_SLOPE FILL_BLOCK_CONST_STEPS
  split
  · exact ⟨rfl, by omega⟩
  · dsimp only
    have ⟨heq, hle⟩ := fillSlotsWithSteps_spec pdb.txnAvailable 0 vtxMissing pdb.txnAvailable []
    rcases hf : fillSlotsWithSteps pdb.txnAvailable 0 vtxMissing pdb.txnAvailable [] with ⟨slotRes, stSlots⟩
    rw [hf] at heq hle
    dsimp only at heq hle
    rw [← heq]
    rcases slotRes with ⟨res, moved⟩
    cases res with
    | none =>
      dsimp only
      exact ⟨rfl, by omega⟩
    | some p =>
      rcases p with ⟨vtx, rem⟩
      dsimp only
      split
      · exact ⟨rfl, by omega⟩
      · split
        · exact ⟨rfl, by omega⟩
        · exact ⟨rfl, by omega⟩

theorem initData_memory_bounds (pdb : PartiallyDownloadedBlock) (cmpct : CmpctBlock)
    (mempool : List MempoolEntry) (extra : List ExtraTxnEntry) (bucketCount : Nat := 0)
    (pdb' : PartiallyDownloadedBlock)
    (h : initData pdb cmpct mempool extra bucketCount = (.ok, pdb')) :
    pdb'.txnAvailable.size = cmpct.blockTxCount ∧
    pdb'.txnAvailable.size ≤ MAX_BLOCK_TX_COUNT ∧
    cmpct.shorttxids.length ≤ cmpct.blockTxCount ∧
    initDataWorkingBytes pdb'.txnAvailable.size cmpct.shorttxids.length ≤
      MAX_BLOCK_TX_COUNT * (TX_REF_BYTES + TX_SOURCE_BYTES + SHORTTXID_MAP_ENTRY_BYTES) ∧
    (cmpct.blockTxCount ≤ MAX_UINT16 →
      initDataWorkingBytes pdb'.txnAvailable.size cmpct.shorttxids.length ≤
        MAX_UINT16 * (TX_REF_BYTES + TX_SOURCE_BYTES + SHORTTXID_MAP_ENTRY_BYTES)) := by
  unfold initData at h
  split at h
  · cases h
  · split at h
    · cases h
    · next hnotgt =>
      split at h
      · cases h
      · dsimp only at h
        split at h
        · cases h
        · cases hm : buildShortIdMap (placePrefilledAux cmpct.shorttxids.length 0 0
              (Array.replicate cmpct.blockTxCount none) cmpct.prefilledtxn).2 cmpct.shorttxids bucketCount with
          | failed =>
            rw [hm] at h
            cases h
          | diverges =>
            rw [hm] at h
            cases h
          | ok shortMap =>
            rw [hm] at h
            rcases hk : fillShortTxIDSelector cmpct.header cmpct.nonce with ⟨k0, k1⟩
            rw [hk] at h
            rcases hpre : placePrefilledAux cmpct.shorttxids.length 0 0
                (Array.replicate cmpct.blockTxCount none) cmpct.prefilledtxn with ⟨preOk, avail1⟩
            have hsz1 : avail1.size = cmpct.blockTxCount := by
              have h1 := placePrefilledAux_size cmpct.shorttxids.length 0 0
                (Array.replicate cmpct.blockTxCount none) cmpct.prefilledtxn
              rw [hpre] at h1
              dsimp only at h1
              rw [h1, Array.size_replicate]
            rcases hmp : scanMempoolAux k0 k1 shortMap cmpct.shorttxids.length avail1
                (Array.replicate cmpct.blockTxCount .none) 0 mempool with ⟨avail2, src2, cnt2⟩
            have hsz2 : avail2.size = avail1.size := by
              have h2 := (scanMempoolAux_size k0 k1 shortMap cmpct.shorttxids.length avail1
                (Array.replicate cmpct.blockTxCount .none) 0 mempool).1
              rw [hmp] at h2
              exact h2
            rcases hex : scanExtraAux k0 k1 shortMap cmpct.shorttxids.length avail2 src2 cnt2 extra with ⟨avail3, src3, cnt3⟩
            have hsz3 : avail3.size = avail2.size := by
              have h3 := (scanExtraAux_size k0 k1 shortMap cmpct.shorttxids.length avail2 src2 cnt2 extra).1
              rw [hex] at h3
              exact h3
            rw [hpre] at h
            dsimp only at h
            rw [hmp] at h
            dsimp only at h
            rw [hex] at h
            simp only [Prod.mk.injEq] at h
            rcases h with ⟨_, rfl⟩
            have hszFinal : avail3.size = cmpct.blockTxCount := hsz3.trans (hsz2.trans hsz1)
            have hleMax : cmpct.blockTxCount ≤ MAX_BLOCK_TX_COUNT := by omega
            have hshortLe : cmpct.shorttxids.length ≤ cmpct.blockTxCount := by
              unfold CmpctBlock.blockTxCount
              omega
            refine ⟨hszFinal, ?_, hshortLe, ?_, ?_⟩
            · dsimp only
              omega
            · dsimp only
              rw [hszFinal]
              unfold initDataWorkingBytes TX_REF_BYTES TX_SOURCE_BYTES SHORTTXID_MAP_ENTRY_BYTES
              omega
            · intro hwire
              dsimp only
              rw [hszFinal]
              unfold initDataWorkingBytes TX_REF_BYTES TX_SOURCE_BYTES SHORTTXID_MAP_ENTRY_BYTES
              omega

theorem initDataHashProbeBound_spec (shortCount mempoolLen extraLen : Nat) :
    initDataHashProbeBound shortCount mempoolLen extraLen =
      MAX_SHORTTXID_BUCKET_SIZE * (shortCount + mempoolLen + extraLen) ∧
    (shortCount ≤ MAX_BLOCK_TX_COUNT →
      initDataHashProbeBound shortCount 0 0 ≤ MAX_SHORTTXID_BUCKET_SIZE * MAX_BLOCK_TX_COUNT) := by
  unfold initDataHashProbeBound MAX_SHORTTXID_BUCKET_SIZE MAX_BLOCK_TX_COUNT
  exact ⟨rfl, fun h => by omega⟩

theorem mempoolScanFootprint_spec (n : Nat) :
    n * MEMPOOL_SCAN_ENTRY_BYTES = 40 * n := by
  unfold MEMPOOL_SCAN_ENTRY_BYTES
  omega

theorem fillBlockWithSteps_4mwu_bound (pdb : PartiallyDownloadedBlock) (vtxMissing : List TxRef)
    (segwitActive : Bool) (isMutated : Block → Bool → Bool)
    (hsz : pdb.txnAvailable.size ≤ MAX_BLOCK_TX_COUNT) :
    (fillBlockWithSteps pdb vtxMissing segwitActive isMutated).2 ≤
      FILL_BLOCK_TX_SLOPE * MAX_BLOCK_TX_COUNT + FILL_BLOCK_CONST_STEPS := by
  have h := (fillBlockWithSteps_spec pdb vtxMissing segwitActive isMutated).2
  exact Nat.le_trans h (Nat.add_le_add_right (Nat.mul_le_mul_left FILL_BLOCK_TX_SLOPE hsz) _)

theorem fillBlockWithSteps_wire_bound (pdb : PartiallyDownloadedBlock) (vtxMissing : List TxRef)
    (segwitActive : Bool) (isMutated : Block → Bool → Bool)
    (hsz : pdb.txnAvailable.size ≤ MAX_UINT16) :
    (fillBlockWithSteps pdb vtxMissing segwitActive isMutated).2 ≤
      FILL_BLOCK_TX_SLOPE * MAX_UINT16 + FILL_BLOCK_CONST_STEPS := by
  have h := (fillBlockWithSteps_spec pdb vtxMissing segwitActive isMutated).2
  exact Nat.le_trans h (Nat.add_le_add_right (Nat.mul_le_mul_left FILL_BLOCK_TX_SLOPE hsz) _)

theorem initData_working_bytes_4mwu_bound
    (x : PartiallyDownloadedBlock × CmpctBlock × List MempoolEntry × List ExtraTxnEntry × Nat × PartiallyDownloadedBlock)
    (h : initData x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 = (.ok, x.2.2.2.2.2)) :
    initDataWorkingBytes x.2.2.2.2.2.txnAvailable.size x.2.1.shorttxids.length ≤
      MAX_BLOCK_TX_COUNT * (TX_REF_BYTES + TX_SOURCE_BYTES + SHORTTXID_MAP_ENTRY_BYTES) :=
  (initData_memory_bounds x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2 h).2.2.2.1

theorem initData_working_bytes_wire_bound
    (x : PartiallyDownloadedBlock × CmpctBlock × List MempoolEntry × List ExtraTxnEntry × Nat × PartiallyDownloadedBlock)
    (h : initData x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 = (.ok, x.2.2.2.2.2) ∧ x.2.1.blockTxCount ≤ MAX_UINT16) :
    initDataWorkingBytes x.2.2.2.2.2.txnAvailable.size x.2.1.shorttxids.length ≤
      MAX_UINT16 * (TX_REF_BYTES + TX_SOURCE_BYTES + SHORTTXID_MAP_ENTRY_BYTES) :=
  (initData_memory_bounds x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2 h.1).2.2.2.2 h.2

theorem initDataHashProbeBound_4mwu_bound (shortCount : Nat)
    (h : shortCount ≤ MAX_BLOCK_TX_COUNT) :
    initDataHashProbeBound shortCount 0 0 ≤ MAX_SHORTTXID_BUCKET_SIZE * MAX_BLOCK_TX_COUNT :=
  (initDataHashProbeBound_spec shortCount 0 0).2 h

end CmpctBlock
