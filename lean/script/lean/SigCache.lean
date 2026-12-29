import Common.Bytes
import Ripemd160Sha1
import SigHash
import Secp256k1
import Verify

namespace SigCache

open Bytes Sha256 SigHash Secp256k1 Verify

def padECDSA : List UInt8 := 0x45 :: List.replicate 31 0

def padSchnorr : List UInt8 := 0x53 :: List.replicate 31 0

def computeEntryECDSA (nonce sighash sigNoHt pk : List UInt8) : List UInt8 :=
  sha256 (nonce ++ padECDSA ++ sighash ++ pk ++ sigNoHt)

def computeEntrySchnorr (nonce sighash sig64 xonlyPk : List UInt8) : List UInt8 :=
  sha256 (nonce ++ padSchnorr ++ sighash ++ xonlyPk ++ sig64)

structure SignatureCache where
  nonce : List UInt8
  entries : List (List UInt8)
  gcMarked : List (List UInt8) := []
  deriving DecidableEq, Repr

def SignatureCache.empty (nonce : List UInt8) : SignatureCache :=
  ⟨nonce, [], []⟩

def SignatureCache.contains (c : SignatureCache) (entry : List UInt8) : Bool :=
  c.entries.contains entry

def SignatureCache.get (c : SignatureCache) (entry : List UInt8) (erase : Bool) : Bool × SignatureCache :=
  if c.entries.contains entry then
    if erase then
      let gm := if c.gcMarked.contains entry then c.gcMarked else entry :: c.gcMarked
      (true, { c with gcMarked := gm })
    else (true, c)
  else
    (false, c)

def SignatureCache.set (c : SignatureCache) (entry : List UInt8) : SignatureCache :=
  let es := if c.entries.contains entry then c.entries else entry :: c.entries
  { c with entries := es, gcMarked := c.gcMarked.filter (· != entry) }

def SignatureCache.evict (c : SignatureCache) (keep : List UInt8 → Bool) : SignatureCache :=
  { c with entries := c.entries.filter keep, gcMarked := c.gcMarked.filter keep }

def verifyECDSACached (c : SignatureCache) (store : Bool) (sigNoHt pk sighash : List UInt8) :
    Bool × SignatureCache :=
  let entry := computeEntryECDSA c.nonce sighash sigNoHt pk
  let (hit, c1) := c.get entry (!store)
  if hit then (true, c1)
  else if Secp256k1.verifyECDSA sigNoHt pk sighash then
    let c2 := if store then c1.set entry else c1
    (true, c2)
  else
    (false, c1)

def verifySchnorrCached (c : SignatureCache) (store : Bool) (sig64 xonlyPk sighash : List UInt8) :
    Bool × SignatureCache :=
  let entry := computeEntrySchnorr c.nonce sighash sig64 xonlyPk
  let (hit, c1) := c.get entry (!store)
  if hit then (true, c1)
  else if Secp256k1.verifySchnorr sig64 xonlyPk sighash then
    let c2 := if store then c1.set entry else c1
    (true, c2)
  else
    (false, c1)

def validPubKeySize (pk : List UInt8) : Bool :=
  match pk with
  | [] => false
  | b0 :: _ =>
    if b0 == 0x02 || b0 == 0x03 then pk.length == 33
    else if b0 == 0x04 || b0 == 0x06 || b0 == 0x07 then pk.length == 65
    else false

theorem validPubKeySize_eq_pubKeyHeaderValid (pk : List UInt8) :
    validPubKeySize pk = pubKeyHeaderValid pk := by
  cases pk with
  | nil => rfl
  | cons b0 t =>
    unfold validPubKeySize pubKeyHeaderValid
    by_cases h23 : (b0 == 0x02 || b0 == 0x03) = true
    · by_cases h467 : (b0 == 0x04 || b0 == 0x06 || b0 == 0x07) = true
      · simp only [Bool.or_eq_true, beq_iff_eq] at h23 h467
        rcases h23 with rfl | rfl <;> rcases h467 with (h | h) | h <;> cases h
      · simp only [h23, ↓reduceIte, List.getD_cons_zero, Bool.and_true, Bool.not_eq_true] at h467 ⊢
        simp [h467]
    · have h23f : (b0 == 0x02 || b0 == 0x03) = false := Bool.eq_false_iff.mpr h23
      simp only [h23f, Bool.false_eq_true, ↓reduceIte, List.getD_cons_zero, Bool.and_false, Bool.false_or]
      split <;> simp_all

def checkECDSACachedWithSigHash (tx : Tx) (nIn : Nat) (amount : Int64) (txdata : Option PrecomputedTxData)
    (store : Bool) (shc : SigHashCache) (sc : SignatureCache)
    (sig pk scriptCode : List UInt8) (sv : SigVersion) : Bool × SigHashCache × SignatureCache :=
  if !validPubKeySize pk then (false, shc, sc)
  else if sig.isEmpty then (false, shc, sc)
  else if sv == .witnessV0 && amount.toInt < 0 then (false, shc, sc)
  else
    let htByte := sig.getLastD 0
    let sigNoHt := sig.dropLast
    let ht : Int32 := Int32.ofInt (htByte.toNat : Int)
    let (sh, shc') := signatureHashCached scriptCode tx nIn ht amount sv txdata shc
    let (ok, sc') := verifyECDSACached sc store sigNoHt pk sh
    (ok, shc', sc')

def checkSchnorrCached (tx : Tx) (nIn : Nat) (txdata : Option PrecomputedTxData)
    (store : Bool) (sc : SignatureCache) (sig pk : List UInt8) (sv : SigVersion) (ed : ExecData) :
    Except ScriptError ExecData × SignatureCache :=
  if pk.length != 32 then (.error .schnorrSig, sc)
  else
    match parseSchnorrSig sig with
    | .badSize => (.error .schnorrSigSize, sc)
    | .badHashType => (.error .schnorrSigHashType, sc)
    | .ok sig64 ht =>
      match txdata with
      | none => (.error .ok, sc)
      | some pre =>
        match signatureHashSchnorr ed tx nIn ht sv pre with
        | none => (.error .schnorrSigHashType, sc)
        | some (sh, ed') =>
          let (ok, sc') := verifySchnorrCached sc store sig64 pk sh
          if ok then (.ok ed', sc') else (.error .schnorrSig, sc')

def ValidEntry (nonce e : List UInt8) : Prop :=
  (∃ sh sig pk, e = computeEntryECDSA nonce sh sig pk ∧ Secp256k1.verifyECDSA sig pk sh = true) ∨
  (∃ sh sig pk, e = computeEntrySchnorr nonce sh sig pk ∧ Secp256k1.verifySchnorr sig pk sh = true)

def SignatureCache.Sound (c : SignatureCache) : Prop :=
  ∀ e, e ∈ c.entries → ValidEntry c.nonce e

structure HashCollisionFree (nonce : List UInt8) : Prop where
  ecdsaInj : ∀ sh1 sig1 pk1 sh2 sig2 pk2,
    computeEntryECDSA nonce sh1 sig1 pk1 = computeEntryECDSA nonce sh2 sig2 pk2 →
    sh1 = sh2 ∧ sig1 = sig2 ∧ pk1 = pk2
  schnorrInj : ∀ sh1 sig1 pk1 sh2 sig2 pk2,
    computeEntrySchnorr nonce sh1 sig1 pk1 = computeEntrySchnorr nonce sh2 sig2 pk2 →
    sh1 = sh2 ∧ sig1 = sig2 ∧ pk1 = pk2
  domainSep : ∀ sh1 sig1 pk1 sh2 sig2 pk2,
    computeEntryECDSA nonce sh1 sig1 pk1 ≠ computeEntrySchnorr nonce sh2 sig2 pk2

theorem empty_sound (nonce : List UInt8) : (SignatureCache.empty nonce).Sound := by
  intro e he
  cases he

theorem evict_preserves_sound {c : SignatureCache} (hs : c.Sound) (keep : List UInt8 → Bool) :
    (c.evict keep).Sound := by
  intro e he
  unfold SignatureCache.evict at he
  simp only [List.mem_filter] at he
  exact hs e he.1

theorem get_nonce (c : SignatureCache) (entry : List UInt8) (erase : Bool) :
    (c.get entry erase).2.nonce = c.nonce := by
  unfold SignatureCache.get
  split
  · split <;> rfl
  · rfl

theorem get_entries (c : SignatureCache) (entry : List UInt8) (erase : Bool) :
    (c.get entry erase).2.entries = c.entries := by
  unfold SignatureCache.get
  split
  · split <;> rfl
  · rfl

theorem get_preserves_sound {c : SignatureCache} (hs : c.Sound) (entry : List UInt8) (erase : Bool) :
    (c.get entry erase).2.Sound := by
  intro e he
  rw [get_nonce]
  rw [get_entries] at he
  exact hs e he

theorem get_subset (c : SignatureCache) (entry : List UInt8) (erase : Bool) (e : List UInt8) :
    e ∈ (c.get entry erase).2.entries → e ∈ c.entries := by
  rw [get_entries]
  exact id

theorem get_hit_mem {c : SignatureCache} {entry : List UInt8} {erase : Bool}
    (h : (c.get entry erase).1 = true) : entry ∈ c.entries := by
  unfold SignatureCache.get at h
  split at h
  · next hmem => exact List.contains_iff_mem.mp hmem
  · cases h

theorem get_miss_eq {c : SignatureCache} {entry : List UInt8} {erase : Bool}
    (h : (c.get entry erase).1 = false) : (c.get entry erase).2 = c := by
  unfold SignatureCache.get at h ⊢
  split at h
  · split at h <;> cases h
  · next hnot =>
    have hf : c.entries.contains entry = false := Bool.eq_false_iff.mpr hnot
    rw [hf]; rfl

theorem set_nonce (c : SignatureCache) (entry : List UInt8) :
    (c.set entry).nonce = c.nonce := rfl

theorem set_preserves_sound {c : SignatureCache} (hs : c.Sound) {entry : List UInt8}
    (hv : ValidEntry c.nonce entry) : (c.set entry).Sound := by
  intro e he
  rw [set_nonce]
  unfold SignatureCache.set at he
  dsimp only at he
  split at he
  · exact hs e he
  · simp only [List.mem_cons] at he
    rcases he with rfl | hmem
    · exact hv
    · exact hs e hmem

theorem cache_soundness_ecdsa {c : SignatureCache} (hs : c.Sound) (store : Bool)
    (sigNoHt pk sighash : List UInt8) :
    (verifyECDSACached c store sigNoHt pk sighash).2.Sound := by
  unfold verifyECDSACached
  dsimp only
  have hs1 := get_preserves_sound hs (computeEntryECDSA c.nonce sighash sigNoHt pk) (!store)
  have hn1 := get_nonce c (computeEntryECDSA c.nonce sighash sigNoHt pk) (!store)
  split
  · exact hs1
  · split
    · next hok =>
      split
      · apply set_preserves_sound hs1
        rw [hn1]
        exact Or.inl ⟨sighash, sigNoHt, pk, rfl, hok⟩
      · exact hs1
    · exact hs1

theorem cache_soundness_schnorr {c : SignatureCache} (hs : c.Sound) (store : Bool)
    (sig64 xonlyPk sighash : List UInt8) :
    (verifySchnorrCached c store sig64 xonlyPk sighash).2.Sound := by
  unfold verifySchnorrCached
  dsimp only
  have hs1 := get_preserves_sound hs (computeEntrySchnorr c.nonce sighash sig64 xonlyPk) (!store)
  have hn1 := get_nonce c (computeEntrySchnorr c.nonce sighash sig64 xonlyPk) (!store)
  split
  · exact hs1
  · split
    · next hok =>
      split
      · apply set_preserves_sound hs1
        rw [hn1]
        exact Or.inr ⟨sighash, sig64, xonlyPk, rfl, hok⟩
      · exact hs1
    · exact hs1

theorem ecdsa_valid_of_mem {c : SignatureCache} (hs : c.Sound) (hcf : HashCollisionFree c.nonce)
    {sigNoHt pk sighash : List UInt8}
    (hmem : computeEntryECDSA c.nonce sighash sigNoHt pk ∈ c.entries) :
    Secp256k1.verifyECDSA sigNoHt pk sighash = true := by
  rcases hs _ hmem with ⟨sh', sig', pk', heq, hv⟩ | ⟨sh', sig', pk', heq, _⟩
  · rcases hcf.ecdsaInj _ _ _ _ _ _ heq with ⟨rfl, rfl, rfl⟩
    exact hv
  · exact absurd heq (hcf.domainSep _ _ _ _ _ _)

theorem schnorr_valid_of_mem {c : SignatureCache} (hs : c.Sound) (hcf : HashCollisionFree c.nonce)
    {sig64 xonlyPk sighash : List UInt8}
    (hmem : computeEntrySchnorr c.nonce sighash sig64 xonlyPk ∈ c.entries) :
    Secp256k1.verifySchnorr sig64 xonlyPk sighash = true := by
  rcases hs _ hmem with ⟨sh', sig', pk', heq, _⟩ | ⟨sh', sig', pk', heq, hv⟩
  · exact absurd heq.symm (hcf.domainSep _ _ _ _ _ _)
  · rcases hcf.schnorrInj _ _ _ _ _ _ heq with ⟨rfl, rfl, rfl⟩
    exact hv

theorem verifyECDSACached_step_equiv {c : SignatureCache} (hs : c.Sound)
    (hcf : HashCollisionFree c.nonce) (store : Bool) (sigNoHt pk sighash : List UInt8) :
    (verifyECDSACached c store sigNoHt pk sighash).1 = Secp256k1.verifyECDSA sigNoHt pk sighash ∧
    (verifyECDSACached c store sigNoHt pk sighash).2.Sound ∧
    (verifyECDSACached c store sigNoHt pk sighash).2.nonce = c.nonce := by
  refine ⟨?_, cache_soundness_ecdsa hs store sigNoHt pk sighash, ?_⟩
  · unfold verifyECDSACached
    dsimp only
    cases hhit : (c.get (computeEntryECDSA c.nonce sighash sigNoHt pk) (!store)).1 with
    | true =>
      simp only [↓reduceIte]
      exact (ecdsa_valid_of_mem hs hcf (get_hit_mem hhit)).symm
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      cases hv : Secp256k1.verifyECDSA sigNoHt pk sighash <;> simp
  · unfold verifyECDSACached
    dsimp only
    have hn := get_nonce c (computeEntryECDSA c.nonce sighash sigNoHt pk) (!store)
    split
    · exact hn
    · split
      · split
        · exact hn
        · exact hn
      · exact hn

theorem verifySchnorrCached_step_equiv {c : SignatureCache} (hs : c.Sound)
    (hcf : HashCollisionFree c.nonce) (store : Bool) (sig64 xonlyPk sighash : List UInt8) :
    (verifySchnorrCached c store sig64 xonlyPk sighash).1 = Secp256k1.verifySchnorr sig64 xonlyPk sighash ∧
    (verifySchnorrCached c store sig64 xonlyPk sighash).2.Sound ∧
    (verifySchnorrCached c store sig64 xonlyPk sighash).2.nonce = c.nonce := by
  refine ⟨?_, cache_soundness_schnorr hs store sig64 xonlyPk sighash, ?_⟩
  · unfold verifySchnorrCached
    dsimp only
    cases hhit : (c.get (computeEntrySchnorr c.nonce sighash sig64 xonlyPk) (!store)).1 with
    | true =>
      simp only [↓reduceIte]
      exact (schnorr_valid_of_mem hs hcf (get_hit_mem hhit)).symm
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      cases hv : Secp256k1.verifySchnorr sig64 xonlyPk sighash <;> simp
  · unfold verifySchnorrCached
    dsimp only
    have hn := get_nonce c (computeEntrySchnorr c.nonce sighash sig64 xonlyPk) (!store)
    split
    · exact hn
    · split
      · split
        · exact hn
        · exact hn
      · exact hn

theorem failed_sig_never_inserted_ecdsa {c : SignatureCache} (hs : c.Sound)
    (hcf : HashCollisionFree c.nonce) (store : Bool) (sigNoHt pk sighash : List UInt8)
    (hfail : Secp256k1.verifyECDSA sigNoHt pk sighash = false) :
    verifyECDSACached c store sigNoHt pk sighash = (false, c) := by
  unfold verifyECDSACached
  dsimp only
  cases hhit : (c.get (computeEntryECDSA c.nonce sighash sigNoHt pk) (!store)).1 with
  | true =>
    have hok := ecdsa_valid_of_mem hs hcf (get_hit_mem hhit)
    rw [hfail] at hok; cases hok
  | false =>
    have hmiss := get_miss_eq hhit
    simp only [Bool.false_eq_true, ↓reduceIte, hfail, hmiss]

theorem failed_sig_never_inserted_schnorr {c : SignatureCache} (hs : c.Sound)
    (hcf : HashCollisionFree c.nonce) (store : Bool) (sig64 xonlyPk sighash : List UInt8)
    (hfail : Secp256k1.verifySchnorr sig64 xonlyPk sighash = false) :
    verifySchnorrCached c store sig64 xonlyPk sighash = (false, c) := by
  unfold verifySchnorrCached
  dsimp only
  cases hhit : (c.get (computeEntrySchnorr c.nonce sighash sig64 xonlyPk) (!store)).1 with
  | true =>
    have hok := schnorr_valid_of_mem hs hcf (get_hit_mem hhit)
    rw [hfail] at hok; cases hok
  | false =>
    have hmiss := get_miss_eq hhit
    simp only [Bool.false_eq_true, ↓reduceIte, hfail, hmiss]

theorem store_false_readonly_ecdsa (c : SignatureCache) (sigNoHt pk sighash : List UInt8) :
    (verifyECDSACached c false sigNoHt pk sighash).2.entries = c.entries := by
  unfold verifyECDSACached
  dsimp only
  split
  · exact get_entries _ _ _
  · split
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact get_entries _ _ _
    · exact get_entries _ _ _

theorem store_false_readonly_schnorr (c : SignatureCache) (sig64 xonlyPk sighash : List UInt8) :
    (verifySchnorrCached c false sig64 xonlyPk sighash).2.entries = c.entries := by
  unfold verifySchnorrCached
  dsimp only
  split
  · exact get_entries _ _ _
  · split
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact get_entries _ _ _
    · exact get_entries _ _ _

theorem store_false_no_insert_ecdsa (c : SignatureCache) (sigNoHt pk sighash e : List UInt8)
    (he : e ∈ (verifyECDSACached c false sigNoHt pk sighash).2.entries) :
    e ∈ c.entries := by
  rw [store_false_readonly_ecdsa] at he
  exact he

theorem store_false_no_insert_schnorr (c : SignatureCache) (sig64 xonlyPk sighash e : List UInt8)
    (he : e ∈ (verifySchnorrCached c false sig64 xonlyPk sighash).2.entries) :
    e ∈ c.entries := by
  rw [store_false_readonly_schnorr] at he
  exact he

theorem store_false_miss_unchanged_ecdsa (c : SignatureCache) (sigNoHt pk sighash : List UInt8)
    (hmiss : c.contains (computeEntryECDSA c.nonce sighash sigNoHt pk) = false) :
    (verifyECDSACached c false sigNoHt pk sighash).2 = c := by
  unfold verifyECDSACached SignatureCache.get SignatureCache.contains at *
  simp only [hmiss, Bool.false_eq_true, ↓reduceIte]
  split <;> rfl

theorem store_false_miss_unchanged_schnorr (c : SignatureCache) (sig64 xonlyPk sighash : List UInt8)
    (hmiss : c.contains (computeEntrySchnorr c.nonce sighash sig64 xonlyPk) = false) :
    (verifySchnorrCached c false sig64 xonlyPk sighash).2 = c := by
  unfold verifySchnorrCached SignatureCache.get SignatureCache.contains at *
  simp only [hmiss, Bool.false_eq_true, ↓reduceIte]
  split <;> rfl

inductive CacheOp where
  | ecdsa (store : Bool) (sigNoHt pk sighash : List UInt8)
  | schnorr (store : Bool) (sig64 xonlyPk sighash : List UInt8)
  | evict (keep : List UInt8 → Bool)

def runCachedOps (c : SignatureCache) : List CacheOp → List Bool
  | [] => []
  | .ecdsa store sig pk sh :: rest =>
    let (ok, c') := verifyECDSACached c store sig pk sh
    ok :: runCachedOps c' rest
  | .schnorr store sig pk sh :: rest =>
    let (ok, c') := verifySchnorrCached c store sig pk sh
    ok :: runCachedOps c' rest
  | .evict keep :: rest =>
    runCachedOps (c.evict keep) rest

def runUncachedOps : List CacheOp → List Bool
  | [] => []
  | .ecdsa _ sig pk sh :: rest => Secp256k1.verifyECDSA sig pk sh :: runUncachedOps rest
  | .schnorr _ sig pk sh :: rest => Secp256k1.verifySchnorr sig pk sh :: runUncachedOps rest
  | .evict _ :: rest => runUncachedOps rest

theorem caching_checker_equiv_mixed {c : SignatureCache} (hs : c.Sound)
    (hcf : HashCollisionFree c.nonce) (ops : List CacheOp) :
    runCachedOps c ops = runUncachedOps ops := by
  induction ops generalizing c with
  | nil => rfl
  | cons op rest ih =>
    cases op with
    | ecdsa store sig pk sh =>
      simp only [runCachedOps, runUncachedOps]
      have ⟨hok, hs', hn'⟩ := verifyECDSACached_step_equiv hs hcf store sig pk sh
      rw [hok, ih hs' (by rw [hn']; exact hcf)]
    | schnorr store sig pk sh =>
      simp only [runCachedOps, runUncachedOps]
      have ⟨hok, hs', hn'⟩ := verifySchnorrCached_step_equiv hs hcf store sig pk sh
      rw [hok, ih hs' (by rw [hn']; exact hcf)]
    | evict keep =>
      simp only [runCachedOps, runUncachedOps]
      exact ih (evict_preserves_sound hs keep) hcf

theorem caching_checker_equiv_ecdsa {c : SignatureCache} (hs : c.Sound)
    (hcf : HashCollisionFree c.nonce) (qs : List (Bool × List UInt8 × List UInt8 × List UInt8)) :
    runCachedOps c (qs.map fun q => .ecdsa q.1 q.2.1 q.2.2.1 q.2.2.2) =
      qs.map fun q => Secp256k1.verifyECDSA q.2.1 q.2.2.1 q.2.2.2 := by
  rw [caching_checker_equiv_mixed hs hcf]
  induction qs with
  | nil => rfl
  | cons q rest ih => simp [runUncachedOps, ih]

theorem caching_checker_equiv_schnorr {c : SignatureCache} (hs : c.Sound)
    (hcf : HashCollisionFree c.nonce) (qs : List (Bool × List UInt8 × List UInt8 × List UInt8)) :
    runCachedOps c (qs.map fun q => .schnorr q.1 q.2.1 q.2.2.1 q.2.2.2) =
      qs.map fun q => Secp256k1.verifySchnorr q.2.1 q.2.2.1 q.2.2.2 := by
  rw [caching_checker_equiv_mixed hs hcf]
  induction qs with
  | nil => rfl
  | cons q rest ih => simp [runUncachedOps, ih]

theorem verifyECDSA_false_of_invalid_pk_size {sig pk sh : List UInt8}
    (h : validPubKeySize pk = false) :
    Secp256k1.verifyECDSA sig pk sh = false := by
  have hp : Secp256k1.parsePubKey pk = none := by
    unfold Secp256k1.parsePubKey
    unfold validPubKeySize at h
    cases pk with
    | nil => rfl
    | cons b0 r =>
      simp only [List.length_cons, List.getD_cons_zero] at h ⊢
      split at h
      · next h23 =>
        have hlen : (r.length + 1 == 33) = false := h
        by_cases h33 : (r.length + 1 == 33) = true
        · rw [h33] at hlen; cases hlen
        · simp only [h33, Bool.false_eq_true, ↓reduceIte]
          split
          · have h467 : (b0 == 0x04 || b0 == 0x06 || b0 == 0x07) = false := by
              cases h23' : (b0 == 0x02) <;> cases h3' : (b0 == 0x03)
              · simp [h23', h3'] at h23
              · have hb : b0 = 0x03 := by simpa using h3'
                subst hb; rfl
              · have hb : b0 = 0x02 := by simpa using h23'
                subst hb; rfl
              · have hb : b0 = 0x02 := by simpa using h23'
                subst hb; rfl
            simp [h467]
          · rfl
      · next hn23 =>
        split at h
        · next h467 =>
          have h65 : (r.length + 1 == 65) = false := h
          by_cases h33 : (r.length + 1 == 33) = true
          · simp only [h33, ↓reduceIte]
            have hn23f : (b0 == 0x02 || b0 == 0x03) = false := Bool.eq_false_iff.mpr hn23
            simp [hn23f]
          · simp [h33, h65]
        · next _ =>
          split
          · rfl
          · split
            · rfl
            · rfl
  simp [Secp256k1.verifyECDSA, hp]

theorem checkECDSACachedWithSigHash_step_equiv
    (tx : Tx) (nIn : Nat) (amount : Int64) (txdata : Option PrecomputedTxData)
    (sv : SigVersion) (store : Bool)
    {shc : SigHashCache} {sc : SignatureCache}
    (hshv : shc.Valid tx nIn amount sv txdata)
    (hscv : sc.Sound) (hcf : HashCollisionFree sc.nonce)
    (sig pk scriptCode : List UInt8) :
    let res := checkECDSACachedWithSigHash tx nIn amount txdata store shc sc sig pk scriptCode sv
    res.1 = (realTransactionChecker tx nIn amount txdata).checkECDSA sig pk scriptCode sv ∧
    res.2.1.Valid tx nIn amount sv txdata ∧
    res.2.2.Sound ∧
    res.2.2.nonce = sc.nonce := by
  dsimp only
  unfold checkECDSACachedWithSigHash realTransactionChecker transactionChecker
  dsimp only
  rw [← validPubKeySize_eq_pubKeyHeaderValid]
  cases hpk : validPubKeySize pk with
  | false =>
    simp only [Bool.not_false, ↓reduceIte]
    refine ⟨?_, hshv, hscv, trivial⟩
    split
    · rfl
    · split
      · rfl
      · rfl
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    cases hemp : sig.isEmpty with
    | true =>
      simp only [↓reduceIte]
      exact ⟨trivial, hshv, hscv, trivial⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      cases hamt : (sv == .witnessV0 && decide (amount.toInt < 0)) with
      | true =>
        simp only [↓reduceIte]
        exact ⟨trivial, hshv, hscv, trivial⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        have ⟨hshEq, hshv'⟩ := signatureHashCached_equiv scriptCode tx nIn
          (Int32.ofInt (sig.getLastD 0).toNat) amount sv txdata shc hshv
        have ⟨hokEq, hscv', hnonce'⟩ := verifyECDSACached_step_equiv hscv hcf store
          sig.dropLast pk (signatureHashCached scriptCode tx nIn (Int32.ofInt (sig.getLastD 0).toNat) amount sv txdata shc).1
        exact ⟨hokEq.trans (congrArg (Secp256k1.verifyECDSA sig.dropLast pk) hshEq), hshv', hscv', hnonce'⟩

def runFullCachedSeq (tx : Tx) (nIn : Nat) (amount : Int64) (txdata : Option PrecomputedTxData)
    (sv : SigVersion) (shc : SigHashCache) (sc : SignatureCache) :
    List (Bool × List UInt8 × List UInt8 × List UInt8) → List Bool
  | [] => []
  | (store, sig, pk, scriptCode) :: rest =>
    let (ok, shc', sc') := checkECDSACachedWithSigHash tx nIn amount txdata store shc sc sig pk scriptCode sv
    ok :: runFullCachedSeq tx nIn amount txdata sv shc' sc' rest

theorem sigcache_with_sighashcache_equiv
    (tx : Tx) (nIn : Nat) (amount : Int64) (txdata : Option PrecomputedTxData)
    (sv : SigVersion) (nonce : List UInt8) (hcf : HashCollisionFree nonce)
    (qs : List (Bool × List UInt8 × List UInt8 × List UInt8)) :
    runFullCachedSeq tx nIn amount txdata sv SigHashCache.empty (SignatureCache.empty nonce) qs =
      qs.map fun q => (realTransactionChecker tx nIn amount txdata).checkECDSA q.2.1 q.2.2.1 q.2.2.2 sv := by
  suffices ∀ (shc : SigHashCache) (sc : SignatureCache),
      shc.Valid tx nIn amount sv txdata → sc.Sound → sc.nonce = nonce →
      runFullCachedSeq tx nIn amount txdata sv shc sc qs =
        qs.map fun q => (realTransactionChecker tx nIn amount txdata).checkECDSA q.2.1 q.2.2.1 q.2.2.2 sv by
    exact this SigHashCache.empty (SignatureCache.empty nonce)
      (SigHashCache.empty_valid tx nIn amount sv txdata) (empty_sound nonce) rfl
  induction qs with
  | nil => intro _ _ _ _ _; rfl
  | cons q rest ih =>
    intro shc sc hshv hscv hnonce
    rcases q with ⟨store, sig, pk, scriptCode⟩
    simp only [runFullCachedSeq, List.map_cons]
    have hstep := checkECDSACachedWithSigHash_step_equiv tx nIn amount txdata sv store
      hshv hscv (by rw [hnonce]; exact hcf) sig pk scriptCode
    dsimp only at hstep
    rcases hstep with ⟨hok, hshv', hscv', hnonce'⟩
    rw [hok, ih _ _ hshv' hscv' (hnonce'.trans hnonce)]

end SigCache
