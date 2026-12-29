import ScriptCost.Core
import ScriptCost.SummaryTypes

namespace ScriptCost

open Bytes Sha256 ScriptNum Timelock SigHash Secp256k1 Verify SigOps Cost

private theorem foldl_add_congr {α : Type} (f g : α → Nat) (l : List α) (h : ∀ x ∈ l, f x = g x) :
    l.foldl (fun acc x => acc + f x) 0 = l.foldl (fun acc x => acc + g x) 0 :=
  Nat.le_antisymm
    (foldl_add_le f g l 0 0 (Nat.le_refl 0) fun x hx => Nat.le_of_eq (h x hx))
    (foldl_add_le g f l 0 0 (Nat.le_refl 0) fun x hx => Nat.le_of_eq (h x hx).symm)

private theorem foldl_add_const {α : Type} (k : Nat) : ∀ (l : List α),
    l.foldl (fun acc _ => acc + k) 0 = k * l.length
  | [] => by simp
  | _ :: r => by
    simp only [List.foldl_cons, List.length_cons, Nat.zero_add]
    rw [foldl_add_shift (fun _ => k) r k, foldl_add_const k r, Nat.mul_succ]; omega

private theorem foldl_add_mul_left {α : Type} (k : Nat) (f : α → Nat) : ∀ (l : List α),
    k * l.foldl (fun acc x => acc + f x) 0 = l.foldl (fun acc x => acc + k * f x) 0
  | [] => by simp
  | x :: r => by
    simp only [List.foldl_cons, Nat.zero_add]
    rw [foldl_add_shift f r (f x), foldl_add_shift (fun y => k * f y) r (k * f x), Nat.mul_add,
        foldl_add_mul_left k f r]

private theorem foldl_add_add {α : Type} (f g : α → Nat) : ∀ (l : List α),
    l.foldl (fun acc x => acc + f x) 0 + l.foldl (fun acc x => acc + g x) 0 =
      l.foldl (fun acc x => acc + (f x + g x)) 0
  | [] => by simp
  | x :: r => by
    simp only [List.foldl_cons, Nat.zero_add]
    rw [foldl_add_shift f r (f x), foldl_add_shift g r (g x),
        foldl_add_shift (fun y => f y + g y) r (f x + g x), ← foldl_add_add f g r]; omega

private theorem witnessSerializeSize_fold_eq (w : List (List UInt8)) (a : Nat) :
    w.foldl (fun acc e => acc + compactSizeLen e.length + e.length) a =
      w.foldl (fun acc e => acc + (compactSizeLen e.length + e.length)) a := by
  congr 1; funext u e; omega

def runSighashSeqCost (tx : Tx) (nIn : Nat) (amount : Int64) (sv : SigVersion)
    (cache : Option PrecomputedTxData) (shc : SigHashCache) :
    List (List UInt8 × Int32) → CostM (List (List UInt8) × SigHashCache)
  | [] => pure ([], shc)
  | (sc, h) :: rest => do
    let (d, shc') ← signatureHashCost sc tx nIn h amount sv cache shc
    let (ds, shc'') ← runSighashSeqCost tx nIn amount sv cache shc' rest
    pure (d :: ds, shc'')

def verifyTxWitnessV0SighashCost (tx : Tx) (spent : List TxOut) (nIn : Nat) (amount : Int64)
    (qs : List (List UInt8 × Int32)) : CostM (List (List UInt8) × SigHashCache) := do
  let pre ← precomputeTxDataCost tx spent false
  runSighashSeqCost tx nIn amount .witnessV0 (some { pre with bip143Ready := true }) SigHashCache.empty qs

theorem precomputedTxData_init_hash_lengths (tx : Tx) (spent : List TxOut) (force : Bool) :
    (PrecomputedTxData.init tx spent force).hashPrevouts.length = 32 ∧
    (PrecomputedTxData.init tx spent force).hashSequence.length = 32 ∧
    (PrecomputedTxData.init tx spent force).hashOutputs.length = 32 := by
  unfold PrecomputedTxData.init; dsimp only
  refine ⟨?_, ?_, ?_⟩ <;> (split <;> simp [sha256_length, zero32])

private theorem runSighashSeqCost_sha256_le (tx : Tx) (nIn : Nat) (amount : Int64) (sv : SigVersion)
    (cache : Option PrecomputedTxData) (shc : SigHashCache) (qs : List (List UInt8 × Int32))
    (B : Nat) (c : Cost)
    (hstep : ∀ q ∈ qs, ∀ sh c0,
      (signatureHashCost q.1 tx nIn q.2 amount sv cache sh c0).2.sha256Bytes ≤ c0.sha256Bytes + B) :
    (runSighashSeqCost tx nIn amount sv cache shc qs c).2.sha256Bytes ≤
      c.sha256Bytes + qs.length * B := by
  induction qs generalizing shc c with
  | nil => simp [runSighashSeqCost, Pure.pure]
  | cons q rest ih =>
    rcases q with ⟨sc, h⟩
    unfold runSighashSeqCost; simp only [Bind.bind, Pure.pure, List.length_cons]
    have hs := hstep (sc, h) (List.mem_cons_self ..) shc c
    cases hres : signatureHashCost sc tx nIn h amount sv cache shc c with
    | mk p c' =>
      rw [hres] at hs; dsimp only at hs ⊢
      have := ih p.2 c' fun x hx => hstep x (List.mem_cons_of_mem _ hx)
      rw [Nat.add_mul, Nat.one_mul]; omega

theorem runSighashSeqCost_witnessV0_le (tx : Tx) (nIn : Nat) (amount : Int64)
    (pre : PrecomputedTxData) (shc : SigHashCache) (qs : List (List UInt8 × Int32)) (maxSC : Nat) (c : Cost)
    (hv : validPrevoutHashes tx) (hready : pre.bip143Ready = true)
    (hlen : pre.hashPrevouts.length = 32 ∧ pre.hashSequence.length = 32 ∧ pre.hashOutputs.length = 32)
    (hqs : ∀ q ∈ qs, q.1.length ≤ maxSC ∧ isHashSingle q.2 = false) :
    (runSighashSeqCost tx nIn amount .witnessV0 (some pre) shc qs c).2.sha256Bytes ≤
      c.sha256Bytes + qs.length * (188 + compactSizeLen maxSC + maxSC) :=
  runSighashSeqCost_sha256_le tx nIn amount .witnessV0 (some pre) shc qs _ c fun q hq sh c0 => by
    have ⟨hl, hns⟩ := hqs q hq
    have := signatureHashCost_witnessV0_sha256_le q.1 tx nIn q.2 amount pre sh c0 hv hready hlen hns
    have := compactSizeLen_mono hl; omega

theorem witnessV0_sighash_linear (tx : Tx) (spent : List TxOut) (nIn : Nat) (amount : Int64)
    (qs : List (List UInt8 × Int32)) (maxSC : Nat)
    (hv : validPrevoutHashes tx) (hno341 : (precompFlags tx spent false).2 = false)
    (hqs : ∀ q ∈ qs, q.1.length ≤ maxSC ∧ isHashSingle q.2 = false) :
    (verifyTxWitnessV0SighashCost tx spent nIn amount qs Cost.zero).2.sha256Bytes ≤
      txBaseSize tx + 96 + qs.length * (188 + compactSizeLen maxSC + maxSC) := by
  unfold verifyTxWitnessV0SighashCost; simp only [Bind.bind, precomputeTxDataCost_val_eq]
  have hpre := precomputeTxDataCost_bip143_sha256_le tx spent false Cost.zero hv hno341
  have hseq := runSighashSeqCost_witnessV0_le tx nIn amount
    { PrecomputedTxData.init tx spent false with bip143Ready := true }
    SigHashCache.empty qs maxSC (precomputeTxDataCost tx spent false Cost.zero).2 hv rfl
    (precomputedTxData_init_hash_lengths tx spent false) hqs
  dsimp only at hseq ⊢
  rw [show Cost.zero.sha256Bytes = 0 from rfl, Nat.zero_add] at hpre; omega

theorem base_sighash_quadratic_bound (tx : Tx) (nIn : Nat) (amount : Int64)
    (qs : List (List UInt8 × Int32)) (maxSC : Nat) (shc : SigHashCache) (c : Cost)
    (hv : validPrevoutHashes tx) (hqs : ∀ q ∈ qs, q.1.length ≤ maxSC) :
    (runSighashSeqCost tx nIn amount .base none shc qs c).2.sha256Bytes ≤
      c.sha256Bytes + qs.length * (txBaseSize tx + compactSizeLen maxSC + maxSC + 36) :=
  runSighashSeqCost_sha256_le tx nIn amount .base none shc qs _ c fun q hq sh c0 => by
    have hl := hqs q hq
    have := signatureHashCost_base_sha256_le q.1 tx nIn q.2 amount none sh c0 hv
    have := compactSizeLen_mono hl; omega

structure BlockTxBudget where
  sigops : Nat
  baseSize : Nat
  sha256Bytes : Nat
  deriving DecidableEq, Repr

def blockSigops (blk : List BlockTxBudget) : Nat := blk.foldl (fun acc t => acc + t.sigops) 0
def blockBaseSize (blk : List BlockTxBudget) : Nat := blk.foldl (fun acc t => acc + t.baseSize) 0
def blockSha256Bytes (blk : List BlockTxBudget) : Nat := blk.foldl (fun acc t => acc + t.sha256Bytes) 0

theorem sum_prod_le_prod_sum (blk : List BlockTxBudget) :
    blk.foldl (fun acc t => acc + t.sigops * t.baseSize) 0 ≤
      blockSigops blk * blockBaseSize blk := by
  unfold blockSigops blockBaseSize
  induction blk with
  | nil => simp
  | cons t r ih =>
    simp only [List.foldl_cons, Nat.zero_add]
    rw [foldl_add_shift (fun x => x.sigops * x.baseSize) r,
        foldl_add_shift (fun x => x.sigops) r, foldl_add_shift (fun x => x.baseSize) r,
        Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega

theorem pre_bip54_block_sighash_bound (blk : List BlockTxBudget)
    (htx : ∀ t ∈ blk, t.sha256Bytes ≤ t.sigops * t.baseSize)
    (hsig : blockSigops blk ≤ 20000) (hsz : blockBaseSize blk ≤ 1000000) :
    blockSha256Bytes blk ≤ 20000 * 1000000 :=
  Nat.le_trans
    (foldl_add_le (fun t => t.sha256Bytes) (fun t => t.sigops * t.baseSize) blk 0 0 (Nat.le_refl 0) htx)
    (Nat.le_trans (sum_prod_le_prod_sum blk) (Nat.mul_le_mul hsig hsz))

theorem bip54_block_sighash_bound (blk : List BlockTxBudget)
    (htx : ∀ t ∈ blk, t.sha256Bytes ≤ t.sigops * t.baseSize)
    (hbip54 : ∀ t ∈ blk, t.sigops ≤ 2500) (hsz : blockBaseSize blk ≤ 1000000) :
    blockSha256Bytes blk ≤ 2500 * 1000000 := by
  have h1 : blockSha256Bytes blk ≤ 2500 * blockBaseSize blk := by
    unfold blockSha256Bytes blockBaseSize; rw [foldl_add_mul_left]
    exact foldl_add_le _ _ blk 0 0 (Nat.le_refl 0) fun t ht =>
      Nat.le_trans (htx t ht) (Nat.mul_le_mul_right t.baseSize (hbip54 t ht))
  exact Nat.le_trans h1 (Nat.mul_le_mul_left 2500 hsz)

theorem bip54_eight_times_reduction : 20000 * 1000000 = 8 * (2500 * 1000000) := by decide

def codeSepQueries : Nat → List (List UInt8 × Int32)
  | 0 => []
  | k + 1 => (List.replicate (k + 1) 0xac, 1) :: codeSepQueries k

def largeVoutTx (m : Nat) : Tx :=
  { version := 2, vin := [⟨⟨zero32, 0⟩, [], 0xffffffff, []⟩], vout := List.replicate m ⟨0, [0x51]⟩, nLockTime := 0 }

theorem largeVoutTx_vout_length (m : Nat) : (largeVoutTx m).vout.length = m := by simp [largeVoutTx]

theorem largeVoutTx_baseSize (m : Nat) :
    txBaseSize (largeVoutTx m) = 50 + compactSizeLen m + 10 * m := by
  unfold txBaseSize largeVoutTx vinBaseSize voutPayloadSize
  simp only [List.length_cons, List.length_nil, List.length_replicate,
    List.foldl_cons, List.foldl_nil, Nat.zero_add]
  have : txInBaseSize ⟨⟨zero32, 0⟩, [], 0xffffffff, []⟩ = 41 := by simp [txInBaseSize, compactSizeLen]
  have : (List.replicate m (TxOut.mk 0 [0x51])).foldl (fun acc to_ => acc + txOutSize to_) 0 = 10 * m := by
    rw [foldl_add_congr _ (fun _ => 10) _ (fun x hx => by
      rw [List.eq_of_mem_replicate hx]; simp [txOutSize, compactSizeLen]), foldl_add_const, List.length_replicate]
  have : compactSizeLen 1 = 1 := by simp [compactSizeLen]
  omega

theorem legacyPreimageBody_largeVoutTx_ge (sc : List UInt8) (m : Nat) :
    (legacyPreimageBody sc (largeVoutTx m) 0 1).length ≥ txBaseSize (largeVoutTx m) := by
  rw [largeVoutTx_baseSize]; unfold legacyPreimageBody largeVoutTx
  have hf : isAnyoneCanPay 1 = false ∧ isHashSingle 1 = false ∧ isHashNone 1 = false := by decide
  simp only [hf.1, hf.2.1, hf.2.2, Bool.false_eq_true, ↓reduceIte, Bool.or_self, Bool.and_false,
    Bool.false_and, List.length_cons, List.length_nil, List.length_replicate, List.length_append,
    compactSize_length]
  rw [foldl_append_length, foldl_append_length]; simp only [List.length_nil]
  have hin : (List.range 1).foldl (fun acc i => acc +
      (match ([TxIn.mk ⟨zero32, 0⟩ [] 0xffffffff []])[i]? with
       | none => []
       | some ti => serOutPoint ti.prevout ++ (if i != 0 then serBytes [] else serializeScriptCode sc) ++ le32bytes ti.nSequence).length) 0 ≥ 41 := by
    simp only [List.range_succ, List.range_zero, List.nil_append, List.foldl_cons, List.foldl_nil,
      Nat.zero_add, List.getElem?_cons_zero, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
      List.length_append, serOutPoint, zero32, le32bytes, List.length_replicate, List.length_cons, List.length_nil]
    have : (serializeScriptCode sc).length ≥ 1 := by
      unfold serializeScriptCode; simp only [List.length_append, compactSize_length]
      have := compactSizeLen_pos (sc.length - countCodeSepAux sc 0); omega
    omega
  have hout : (List.range m).foldl (fun acc o => acc +
      (match (List.replicate m (TxOut.mk 0 [0x51]))[o]? with
       | none => nullTxOutBytes
       | some to_ => serTxOut to_).length) 0 = 10 * m := by
    rw [foldl_add_congr _ (fun _ => 10) (List.range m) (fun o ho => by
      rw [List.mem_range] at ho; simp [ho, serTxOut_length, txOutSize, compactSizeLen]),
      foldl_add_const, List.length_range]
  have hle4 : (le32bytes 2).length = 4 ∧ (le32bytes 0).length = 4 := by simp [le32bytes]
  have hcomb : ∀ a b, a ≥ 41 → b = 10 * m → 4 + 1 + a + compactSizeLen m + b + 4 ≥ 50 + compactSizeLen m + 10 * m := by
    intros; omega
  rw [show (0 : Nat) + 1 = 1 from rfl, show compactSizeLen 1 = 1 by simp [compactSizeLen], hle4.1, hle4.2]
  exact hcomb _ _ hin hout

def cacheSlotGt (shc : SigHashCache) (h : Int32) (n : Nat) : Prop :=
  ∀ sc hw, shc.entries (cacheIndex h) = some (sc, hw) → sc.length > n

theorem codeseparator_cache_miss_witness_aux (k m : Nat) (shc : SigHashCache) (c : Cost)
    (hslot : cacheSlotGt shc 1 k) :
    (runSighashSeqCost (largeVoutTx m) 0 0 .base none shc (codeSepQueries k) c).2.sha256Bytes ≥
      c.sha256Bytes + k * (txBaseSize (largeVoutTx m) + 36) := by
  induction k generalizing shc c with
  | zero => simp [codeSepQueries, runSighashSeqCost, Pure.pure]
  | succ k ih =>
    unfold codeSepQueries runSighashSeqCost signatureHashCost
    have hmiss : shc.load 1 (List.replicate (k + 1) 0xac) = none := by
      unfold SigHashCache.load
      cases hent : shc.entries (cacheIndex 1) with
      | none => rfl
      | some p =>
        have hgt := hslot p.1 p.2 hent
        have hne : (p.1 == List.replicate (k + 1) 0xac) = false := beq_false_of_ne fun heq => by
          have := congrArg List.length heq; simp at this; omega
        simp [hne]
    simp only [show isHashSingle 1 = false by decide, Bool.and_false, Bool.false_and, Bool.false_eq_true,
      ↓reduceIte, hmiss, show (SigVersion.base == SigVersion.witnessV0) = false by decide,
      Bind.bind, Pure.pure, tickSha256]
    have hslot' : ∀ hw, cacheSlotGt (shc.store 1 (List.replicate (k + 1) 0xac) hw) 1 k := by
      intro hw sc0 hw0 hent
      unfold SigHashCache.store at hent; simp only [beq_self_eq_true, ↓reduceIte] at hent
      injection hent with hp
      have := congrArg (List.length ∘ Prod.fst) hp; simp at this; omega
    have hbody := legacyPreimageBody_largeVoutTx_ge (List.replicate (k + 1) 0xac) m
    refine Nat.le_trans ?_ (ih _ _ (hslot' _))
    dsimp only [preimageBody]; rw [Nat.add_mul, Nat.one_mul]; omega

theorem codeseparator_cache_miss_witness (k m : Nat) :
    (runSighashSeqCost (largeVoutTx m) 0 0 .base none SigHashCache.empty (codeSepQueries k) Cost.zero).2.sha256Bytes ≥
      k * (txBaseSize (largeVoutTx m) + 36) := by
  simpa [Cost.zero] using codeseparator_cache_miss_witness_aux k m SigHashCache.empty Cost.zero
    fun _ _ hent => by simp [SigHashCache.empty] at hent

theorem no_linear_bound_without_per_tx_cap (C : Nat) :
    ∃ (k m : Nat),
      (runSighashSeqCost (largeVoutTx m) 0 0 .base none SigHashCache.empty (codeSepQueries k) Cost.zero).2.sha256Bytes >
        C * txBaseSize (largeVoutTx m) := by
  refine ⟨C + 1, 100, ?_⟩
  have hw := codeseparator_cache_miss_witness (C + 1) 100
  have := largeVoutTx_baseSize 100
  rw [Nat.mul_add, Nat.add_mul, Nat.one_mul] at hw; omega

theorem multisigLoopCost_ecdsa_le (sigs pks : List (List UInt8)) (scriptCode : List UInt8)
    (flags : VerifyFlags) (cc : CostChecker) (sv : SigVersion) (shc : SigHashCache) (c : Cost)
    (hlow : ∀ s c0, (cc.checkLowS s c0).2.ecdsaChecks = c0.ecdsaChecks)
    (hcc : ∀ s pk sc sh c0, (cc.checkECDSA s pk sc sv sh c0).2.ecdsaChecks ≤ c0.ecdsaChecks + 1) :
    (multisigLoopCost sigs pks scriptCode flags cc sv shc c).2.ecdsaChecks ≤
      c.ecdsaChecks + pks.length := by
  have hse : ∀ sig c0, (checkSignatureEncodingCost sig flags cc c0).2.ecdsaChecks = c0.ecdsaChecks := by
    intro sig c0; unfold checkSignatureEncodingCost; simp only [Bind.bind, Pure.pure]
    repeat (split; · rfl)
    split
    · dsimp only; split <;> first | exact hlow _ _ | (split <;> exact hlow _ _)
    · split <;> rfl
  induction pks generalizing sigs shc c with
  | nil => cases sigs <;> simp [multisigLoopCost, Pure.pure]
  | cons pk restPks ih =>
    cases sigs with
    | nil => simp [multisigLoopCost, Pure.pure]
    | cons sig restSigs =>
      unfold multisigLoopCost
      by_cases hgt : (sig :: restSigs).length > (pk :: restPks).length
      · simp only [hgt, ↓reduceIte, Pure.pure]; simp only [List.length_cons]; omega
      · simp only [hgt, ↓reduceIte, Bind.bind, Pure.pure]
        have hsec := hse sig c
        cases (checkSignatureEncodingCost sig flags cc c).1 with
        | error _ => simp only [List.length_cons]; omega
        | ok _ =>
          cases checkPubKeyEncoding pk flags sv with
          | error _ => simp only [List.length_cons]; omega
          | ok _ =>
            have h1 := hcc sig pk scriptCode shc (checkSignatureEncodingCost sig flags cc c).2
            rw [hsec] at h1
            cases hres : cc.checkECDSA sig pk scriptCode sv shc (checkSignatureEncodingCost sig flags cc c).2 with
            | mk p c2 =>
              rcases p with ⟨fOk, shc'⟩
              simp only [hres] at h1 ⊢
              cases fOk with
              | true => simp only [↓reduceIte, List.length_cons]; have := ih restSigs shc' c2; omega
              | false =>
                simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons]
                split
                · dsimp only; omega
                · have := ih (sig :: restSigs) shc' c2; omega

theorem realCostChecker_ecdsa_le_one (tx : Tx) (nIn : Nat) (amount : Int64)
    (txdata : Option PrecomputedTxData) (sv : SigVersion) :
    ∀ s pk sc sh c0,
      ((realCostChecker tx nIn amount txdata).checkECDSA s pk sc sv sh c0).2.ecdsaChecks ≤ c0.ecdsaChecks + 1 := by
  intro s pk sc sh c0; unfold realCostChecker; dsimp only
  repeat (split; · simp [Pure.pure])
  simp only [Bind.bind, Pure.pure, tickEcdsa]
  have hsh : (signatureHashCost sc tx nIn (Int32.ofInt (s.getLastD 0).toNat) amount sv txdata sh c0).2.ecdsaChecks =
      c0.ecdsaChecks := by
    unfold signatureHashCost; split; · rfl
    · cases sh.load _ sc <;> rfl
  rw [hsh]; exact Nat.le_refl _

theorem multisig_1of20_worst_case (sig : List UInt8) (pks : List (List UInt8))
    (scriptCode : List UInt8) (cc : CostChecker) (sv : SigVersion) (shc : SigHashCache) (c : Cost)
    (hlen : pks.length = 20)
    (hfail : ∀ pk ∈ pks, ∀ sh c0,
      (cc.checkECDSA sig pk scriptCode sv sh c0).1.1 = false ∧
      (cc.checkECDSA sig pk scriptCode sv sh c0).2.ecdsaChecks = c0.ecdsaChecks + 1) :
    (multisigLoopCost [sig] pks scriptCode {} cc sv shc c).2.ecdsaChecks = c.ecdsaChecks + 20 := by
  have hgen : ∀ (ps : List (List UInt8)) (sh : SigHashCache) (c0 : Cost),
      (∀ pk ∈ ps, ∀ sh' c',
        (cc.checkECDSA sig pk scriptCode sv sh' c').1.1 = false ∧
        (cc.checkECDSA sig pk scriptCode sv sh' c').2.ecdsaChecks = c'.ecdsaChecks + 1) →
      (multisigLoopCost [sig] ps scriptCode {} cc sv sh c0).2.ecdsaChecks = c0.ecdsaChecks + ps.length := by
    intro ps; induction ps with
    | nil => intro sh c0 _; simp [multisigLoopCost, Pure.pure]
    | cons pk rest ih =>
      intro sh c0 hf; unfold multisigLoopCost
      have hse : checkSignatureEncodingCost sig {} cc c0 = (.ok (), c0) := by
        unfold checkSignatureEncodingCost; split <;> simp [Pure.pure]
      have hpe : checkPubKeyEncoding pk {} sv = .ok () := by simp [checkPubKeyEncoding]
      have h1 := hf pk (List.mem_cons_self ..) sh c0
      simp only [show ¬ ([sig].length > (pk :: rest).length) by simp, ↓reduceIte, Bind.bind, Pure.pure,
        hse, hpe, h1.1, Bool.false_eq_true]
      cases rest with
      | nil => simp only [List.length_cons, List.length_nil, Nat.lt_succ_self, ↓reduceIte, h1.2]
      | cons pk2 r2 =>
        simp only [show ¬ ([sig].length > (pk2 :: r2).length) by simp, ↓reduceIte]
        rw [ih _ _ fun x hx => hf x (List.mem_cons_of_mem pk hx), h1.2]
        simp only [List.length_cons]; omega
  rw [hgen pks shc c hfail, hlen]

theorem checkmultisig_double_verify_bound (tx : Tx) (spent : List TxOut)
    (policyFlags consensusFlags : VerifyFlags) (maxStandardSigops : Nat)
    (hpol : ∀ c, (verifyTxCost tx spent policyFlags c).2.ecdsaChecks ≤ c.ecdsaChecks + maxStandardSigops)
    (hcon : ∀ c, (verifyTxCost tx spent consensusFlags c).2.ecdsaChecks ≤ c.ecdsaChecks + maxStandardSigops) :
    (verifyTxDoubleCost tx spent policyFlags consensusFlags Cost.zero).2.ecdsaChecks ≤
      2 * maxStandardSigops := by
  unfold verifyTxDoubleCost; simp only [Bind.bind]
  have h1 := hpol Cost.zero
  have h2 := hcon (verifyTxCost tx spent policyFlags Cost.zero).2
  rw [show Cost.zero.ecdsaChecks = 0 from rfl, Nat.zero_add] at h1; omega

theorem witnessTotalBytes_nil : witnessTotalBytes [] = 0 := rfl

theorem witnessTotalBytes_cons (x : List UInt8) (xs : List (List UInt8)) :
    witnessTotalBytes (x :: xs) = x.length + witnessTotalBytes xs := by
  unfold witnessTotalBytes; simp only [List.foldl_cons, Nat.zero_add]
  exact foldl_add_shift List.length xs x.length

theorem witnessTotalBytes_reverse (w : List (List UInt8)) :
    witnessTotalBytes w.reverse = witnessTotalBytes w := by
  induction w with
  | nil => rfl
  | cons x xs ih =>
    rw [List.reverse_cons, witnessTotalBytes_cons]
    unfold witnessTotalBytes at ih ⊢
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil]; omega

def witnessPayloadBytes (w : List (List UInt8)) : Nat := witnessTotalBytes w

def defaultMaxVectorAllocate : Nat := 5000000
def defaultVecElemBytes : Nat := 24
def defaultAllocPageSlack : Nat := 4096

def vectorBatchSize (maxVectorAllocate vecElemBytes : Nat) : Nat :=
  maxVectorAllocate / vecElemBytes

def vectorPrevAlloc (n batch : Nat) : Nat :=
  if n = 0 then 0 else ((n - 1) / batch) * batch

def outerBufBytes (count vecElemBytes allocPageSlack : Nat) : Nat :=
  if count = 0 then 0 else count * vecElemBytes + allocPageSlack

def witnessUnserializePeakBound (maxVectorAllocate vecElemBytes allocPageSlack wire : Nat) : Nat :=
  if wire = 0 then 0
  else
    let batch := vectorBatchSize maxVectorAllocate vecElemBytes
    let prev := vectorPrevAlloc wire batch
    (prev + wire) * vecElemBytes + 2 * allocPageSlack + (4 + wire + allocPageSlack)

def unserializeWitnessLoop (batch vecElemBytes allocPageSlack : Nat)
    (prev : Nat) (rem : List (List UInt8)) : CostM Unit :=
  match rem with
  | [] => pure ()
  | a :: r =>
    if batch = 0 then pure ()
    else
      let chunk := (a :: r).take batch
      let rest := (a :: r).drop batch
      let next := prev + chunk.length
      do
        alloc (outerBufBytes next vecElemBytes allocPageSlack)
        free (outerBufBytes prev vecElemBytes allocPageSlack)
        alloc (witnessPayloadBytes chunk)
        unserializeWitnessLoop batch vecElemBytes allocPageSlack next rest
termination_by rem.length
decreasing_by
  simp only [List.length_drop, List.length_cons]
  omega

def unserializeWitnessCostBatched (maxVectorAllocate vecElemBytes allocPageSlack : Nat)
    (w : List (List UInt8)) : CostM Unit :=
  if w.isEmpty then
    pure ()
  else
    let batch := vectorBatchSize maxVectorAllocate vecElemBytes
    do
      alloc (4 + witnessSerializeSize w + allocPageSlack)
      unserializeWitnessLoop batch vecElemBytes allocPageSlack 0 w
      free (outerBufBytes w.length vecElemBytes allocPageSlack + witnessPayloadBytes w)

def unserializeWitnessCost (w : List (List UInt8)) : CostM Unit :=
  unserializeWitnessCostBatched defaultMaxVectorAllocate defaultVecElemBytes defaultAllocPageSlack w

def unserializeFlatWitnessCost (w : List (List UInt8)) : CostM Unit := alloc (witnessSerializeSize w)
def txOutHeapExtra (o : TxOut) : Nat := if o.scriptPubKey.length ≤ 28 then 0 else o.scriptPubKey.length
def voutHeapExtra (vout : List TxOut) : Nat := vout.foldl (fun acc o => acc + txOutHeapExtra o) 0
def unserializeVoutCost (structBytes : Nat) (vout : List TxOut) : CostM Unit :=
  alloc (structBytes * vout.length + voutHeapExtra vout)
def txInHeapExtra (ti : TxIn) : Nat := if ti.scriptSig.length ≤ 28 then 0 else ti.scriptSig.length
def vinHeapExtra (vin : List TxIn) : Nat := vin.foldl (fun acc ti => acc + txInHeapExtra ti) 0

def unserializeWitnessesCost : List TxIn → CostM Unit
  | [] => pure ()
  | ti :: rest => do unserializeWitnessCost ti.scriptWitness; unserializeWitnessesCost rest

def unserializeTxCost (tx : Tx) : CostM Unit := do
  alloc (96 * tx.vin.length + vinHeapExtra tx.vin)
  unserializeVoutCost 48 tx.vout
  unserializeWitnessesCost tx.vin

theorem witness_items_plus_payload_le_wire (w : List (List UInt8)) :
    w.length + witnessPayloadBytes w + 1 ≤ witnessSerializeSize w := by
  unfold witnessSerializeSize witnessPayloadBytes witnessTotalBytes
  have hcs := compactSizeLen_pos w.length
  have hfold : w.length + w.foldl (fun acc elem => acc + elem.length) 0 ≤
      w.foldl (fun acc elem => acc + compactSizeLen elem.length + elem.length) 0 := by
    rw [witnessSerializeSize_fold_eq, show w.length = 1 * w.length by omega,
        ← foldl_add_const 1 w, foldl_add_add]
    exact foldl_add_le _ _ w 0 0 (Nat.le_refl 0) fun e _ => by have := compactSizeLen_pos e.length; omega
  omega

private theorem witnessPayloadBytes_append (a b : List (List UInt8)) :
    witnessPayloadBytes (a ++ b) = witnessPayloadBytes a + witnessPayloadBytes b := by
  induction a with
  | nil => simp [witnessPayloadBytes, witnessTotalBytes_nil]
  | cons x xs ih =>
    simp only [List.cons_append, witnessPayloadBytes, witnessTotalBytes_cons] at ih ⊢
    omega

private theorem witnessPayloadBytes_replicate_empty (n : Nat) :
    witnessPayloadBytes (List.replicate n []) = 0 := by
  unfold witnessPayloadBytes witnessTotalBytes
  rw [foldl_add_congr _ (fun _ => 0) _ (fun x hx => by rw [List.eq_of_mem_replicate hx]; rfl),
      foldl_add_const]
  simp

private theorem vectorBatchSize_pos {maxVectorAllocate vecElemBytes : Nat}
    (hve : vecElemBytes > 0) (hmva : maxVectorAllocate ≥ vecElemBytes) :
    vectorBatchSize maxVectorAllocate vecElemBytes > 0 := by
  unfold vectorBatchSize
  exact Nat.div_pos hmva hve

private theorem vectorPrevAlloc_mono {m n batch : Nat} (hmn : m ≤ n) :
    vectorPrevAlloc m batch ≤ vectorPrevAlloc n batch := by
  unfold vectorPrevAlloc
  split
  · exact Nat.zero_le _
  · next hm =>
    split
    · omega
    · exact Nat.mul_le_mul_right batch (Nat.div_le_div_right (by omega))

private theorem outerBufBytes_mono {m n vecElemBytes allocPageSlack : Nat} (hmn : m ≤ n) :
    outerBufBytes m vecElemBytes allocPageSlack ≤ outerBufBytes n vecElemBytes allocPageSlack := by
  unfold outerBufBytes
  split
  · exact Nat.zero_le _
  · next hm =>
    split
    · omega
    · have := Nat.mul_le_mul_right vecElemBytes hmn
      omega

private theorem outerBufBytes_le (n vecElemBytes allocPageSlack : Nat) :
    outerBufBytes n vecElemBytes allocPageSlack ≤ n * vecElemBytes + allocPageSlack := by
  unfold outerBufBytes
  split <;> omega

private theorem unserializeWitnessLoop_wellFormed
    (batch vecElemBytes allocPageSlack : Nat) (prev : Nat) (rem : List (List UInt8)) (c : Cost)
    (hc : c.WellFormed) :
    (unserializeWitnessLoop batch vecElemBytes allocPageSlack prev rem c).2.WellFormed := by
  induction hn : rem.length using Nat.strongRecOn generalizing prev rem c with
  | ind n ih =>
    cases rem with
    | nil =>
      unfold unserializeWitnessLoop
      exact hc
    | cons a r =>
      unfold unserializeWitnessLoop
      dsimp only
      split
      · exact hc
      · next hb =>
        simp only [Bind.bind]
        have hdrop : ((a :: r).drop batch).length < n := by
          simp only [List.length_drop, List.length_cons] at hn ⊢
          omega
        exact ih ((a :: r).drop batch).length hdrop (prev + ((a :: r).take batch).length)
          ((a :: r).drop batch) _ (peak_ge_cur_alloc _ _) rfl

private theorem unserializeWitnessCostBatched_wellFormed
    (maxVectorAllocate vecElemBytes allocPageSlack : Nat) (w : List (List UInt8)) (c : Cost)
    (hc : c.WellFormed) :
    (unserializeWitnessCostBatched maxVectorAllocate vecElemBytes allocPageSlack w c).2.WellFormed := by
  unfold unserializeWitnessCostBatched
  split
  · exact hc
  · simp only [Bind.bind]
    exact peak_ge_cur_free _ _
      (unserializeWitnessLoop_wellFormed _ _ _ _ _ _ (peak_ge_cur_alloc _ _))

private theorem unserializeWitnessLoop_bounds
    (batch vecElemBytes allocPageSlack : Nat) (hb : batch > 0)
    (prev : Nat) (rem : List (List UInt8)) (base : Nat) (c : Cost)
    (hmod : prev % batch = 0)
    (hcur : c.curAllocBytes = base + outerBufBytes prev vecElemBytes allocPageSlack) :
    (unserializeWitnessLoop batch vecElemBytes allocPageSlack prev rem c).2.curAllocBytes =
      base + outerBufBytes (prev + rem.length) vecElemBytes allocPageSlack + witnessPayloadBytes rem ∧
    (unserializeWitnessLoop batch vecElemBytes allocPageSlack prev rem c).2.peakAllocBytes ≤
      max c.peakAllocBytes
        (base +
          outerBufBytes (vectorPrevAlloc (prev + rem.length) batch) vecElemBytes allocPageSlack +
          outerBufBytes (prev + rem.length) vecElemBytes allocPageSlack +
          witnessPayloadBytes rem) := by
  induction hn : rem.length using Nat.strongRecOn generalizing prev rem base c with
  | ind k ih =>
    rw [← hn]
    cases rem with
    | nil =>
      unfold unserializeWitnessLoop
      simp only [Pure.pure, List.length_nil, Nat.add_zero, witnessPayloadBytes, witnessTotalBytes_nil]
      exact ⟨hcur, Nat.le_max_left _ _⟩
    | cons a r =>
      unfold unserializeWitnessLoop
      have hb0 : batch ≠ 0 := by omega
      simp only [hb0, ↓reduceIte, Bind.bind]
      let chunk := (a :: r).take batch
      let rest := (a :: r).drop batch
      let next := prev + chunk.length
      have hsplit : chunk ++ rest = a :: r := List.take_append_drop batch (a :: r)
      have hlen : chunk.length + rest.length = (a :: r).length := by
        have := congrArg List.length hsplit
        simpa [List.length_append] using this
      have hpay : witnessPayloadBytes chunk + witnessPayloadBytes rest = witnessPayloadBytes (a :: r) := by
        have := congrArg witnessPayloadBytes hsplit
        rw [witnessPayloadBytes_append] at this
        exact this
      have hprev_le : prev ≤ vectorPrevAlloc (prev + (a :: r).length) batch := by
        unfold vectorPrevAlloc
        have hpos : prev + (a :: r).length ≠ 0 := by simp
        simp only [hpos, ↓reduceIte]
        have hdm : batch * (prev / batch) + prev % batch = prev := Nat.div_add_mod prev batch
        have hdiv : prev = (prev / batch) * batch := by
          rw [Nat.mul_comm]
          omega
        have hle1 : prev / batch ≤ (prev + (a :: r).length - 1) / batch :=
          Nat.div_le_div_right (by simp)
        have hle2 : (prev / batch) * batch ≤ ((prev + (a :: r).length - 1) / batch) * batch :=
          Nat.mul_le_mul_right batch hle1
        omega
      have hnext_le : next ≤ prev + (a :: r).length := by omega
      have hob_prev : outerBufBytes prev vecElemBytes allocPageSlack ≤
          outerBufBytes (vectorPrevAlloc (prev + (a :: r).length) batch) vecElemBytes allocPageSlack :=
        outerBufBytes_mono hprev_le
      have hob_next : outerBufBytes next vecElemBytes allocPageSlack ≤
          outerBufBytes (prev + (a :: r).length) vecElemBytes allocPageSlack :=
        outerBufBytes_mono hnext_le
      let c1 := (alloc (outerBufBytes next vecElemBytes allocPageSlack) c).2
      let c2 := (free (outerBufBytes prev vecElemBytes allocPageSlack) c1).2
      let c3 := (alloc (witnessPayloadBytes chunk) c2).2
      have hc3_cur : c3.curAllocBytes =
          (base + witnessPayloadBytes chunk) + outerBufBytes next vecElemBytes allocPageSlack := by
        dsimp only [c3, c2, c1, alloc, free]
        omega
      have hc3_peak : c3.peakAllocBytes ≤
          max c.peakAllocBytes
            (base +
              outerBufBytes (vectorPrevAlloc (prev + (a :: r).length) batch) vecElemBytes allocPageSlack +
              outerBufBytes (prev + (a :: r).length) vecElemBytes allocPageSlack +
              witnessPayloadBytes (a :: r)) := by
        dsimp only [c3, c2, c1, alloc, free]
        omega
      cases hrest : rest with
      | nil =>
        have hchunk_len : chunk.length = (a :: r).length := by
          rw [hrest] at hlen
          simp only [List.length_nil, Nat.add_zero] at hlen
          exact hlen
        have hchunk_pay : witnessPayloadBytes chunk = witnessPayloadBytes (a :: r) := by
          rw [hrest] at hpay
          simp only [witnessPayloadBytes, witnessTotalBytes_nil, Nat.add_zero] at hpay
          exact hpay
        change (unserializeWitnessLoop batch vecElemBytes allocPageSlack next rest c3).2.curAllocBytes = _ ∧
          (unserializeWitnessLoop batch vecElemBytes allocPageSlack next rest c3).2.peakAllocBytes ≤ _
        rw [hrest]
        unfold unserializeWitnessLoop
        simp only [Pure.pure]
        refine ⟨?_, hc3_peak⟩
        have hnext_eq : next = prev + (a :: r).length := by omega
        rw [hc3_cur, hnext_eq, hchunk_pay]
        omega
      | cons b rb =>
        have hrest_lt : rest.length < k := by
          have : rest.length = (a :: r).length - batch := List.length_drop
          rw [hn] at this
          have hcons : (a :: r).length ≥ 1 := by simp
          omega
        have hchunk_eq : chunk.length = batch := by
          have hrlen : rest.length = (a :: r).length - batch := List.length_drop
          have hrpos : rest.length > 0 := by rw [hrest]; simp
          have htake : chunk.length = min batch (a :: r).length := List.length_take
          omega
        have hnext_mod : next % batch = 0 := by
          have : next = prev + batch := by omega
          rw [this, Nat.add_mod_right]
          exact hmod
        have hrec := ih rest.length hrest_lt next rest (base + witnessPayloadBytes chunk) c3
          hnext_mod hc3_cur rfl
        have hsum_len : next + rest.length = prev + (a :: r).length := by omega
        rw [hsum_len] at hrec
        change (unserializeWitnessLoop batch vecElemBytes allocPageSlack next rest c3).2.curAllocBytes = _ ∧
          (unserializeWitnessLoop batch vecElemBytes allocPageSlack next rest c3).2.peakAllocBytes ≤ _
        refine ⟨?_, ?_⟩
        · rw [hrec.1]
          omega
        · have hrec2 : (unserializeWitnessLoop batch vecElemBytes allocPageSlack next rest c3).2.peakAllocBytes ≤
              max c3.peakAllocBytes
                (base +
                  outerBufBytes (vectorPrevAlloc (prev + (a :: r).length) batch) vecElemBytes allocPageSlack +
                  outerBufBytes (prev + (a :: r).length) vecElemBytes allocPageSlack +
                  witnessPayloadBytes (a :: r)) := by
            have := hrec.2
            omega
          omega

private theorem unserializeWitnessLoop_replicate_empty_ge
    (batch vecElemBytes allocPageSlack : Nat) (hb : batch > 0)
    (prev m base : Nat) (hm : m > 0) (c : Cost)
    (hmod : prev % batch = 0)
    (hcur : c.curAllocBytes = base + outerBufBytes prev vecElemBytes allocPageSlack) :
    base +
      outerBufBytes (vectorPrevAlloc (prev + m) batch) vecElemBytes allocPageSlack +
      outerBufBytes (prev + m) vecElemBytes allocPageSlack ≤
    (unserializeWitnessLoop batch vecElemBytes allocPageSlack prev (List.replicate m []) c).2.peakAllocBytes := by
  induction m using Nat.strongRecOn generalizing prev c with
  | ind m ih =>
    cases m with
    | zero => omega
    | succ m' =>
      rw [List.replicate_succ]
      unfold unserializeWitnessLoop
      have hb0 : batch ≠ 0 := by omega
      simp only [hb0, ↓reduceIte, Bind.bind]
      have hrep_eq : ([] : List UInt8) :: List.replicate m' [] = List.replicate (m' + 1) [] :=
        (List.replicate_succ).symm
      let chunk := (([] : List UInt8) :: List.replicate m' []).take batch
      let rest := (([] : List UInt8) :: List.replicate m' []).drop batch
      let next := prev + chunk.length
      have hchunk_rep : chunk = List.replicate (min batch (m' + 1)) [] := by
        dsimp only [chunk]
        rw [hrep_eq, List.take_replicate]
      have hrest_rep : rest = List.replicate (m' + 1 - batch) [] := by
        dsimp only [rest]
        rw [hrep_eq, List.drop_replicate]
      have hpay0 : witnessPayloadBytes chunk = 0 := by
        rw [hchunk_rep]
        exact witnessPayloadBytes_replicate_empty _
      let c1 := (alloc (outerBufBytes next vecElemBytes allocPageSlack) c).2
      let c2 := (free (outerBufBytes prev vecElemBytes allocPageSlack) c1).2
      let c3 := (alloc (witnessPayloadBytes chunk) c2).2
      have hc3_cur : c3.curAllocBytes = base + outerBufBytes next vecElemBytes allocPageSlack := by
        dsimp only [c3, c2, c1, alloc, free]
        rw [hpay0]
        omega
      change _ ≤ (unserializeWitnessLoop batch vecElemBytes allocPageSlack next rest c3).2.peakAllocBytes
      by_cases hle : m' + 1 ≤ batch
      · have hrest_nil : rest = [] := by
          rw [hrest_rep, show m' + 1 - batch = 0 by omega]
          rfl
        have hnext_eq : next = prev + (m' + 1) := by
          have : chunk.length = min batch (m' + 1) := by rw [hchunk_rep, List.length_replicate]
          omega
        have hprev_eq : vectorPrevAlloc (prev + (m' + 1)) batch = prev := by
          unfold vectorPrevAlloc
          have hpos : prev + (m' + 1) ≠ 0 := by omega
          simp only [hpos, ↓reduceIte]
          have hdm : batch * (prev / batch) + prev % batch = prev := Nat.div_add_mod prev batch
          have hq : prev = (prev / batch) * batch := by rw [Nat.mul_comm]; omega
          have hdiv : (prev + (m' + 1) - 1) / batch = prev / batch := by
            have hrewrite : prev + (m' + 1) - 1 = m' + batch * (prev / batch) := by omega
            rw [hrewrite, Nat.add_mul_div_left _ _ hb, Nat.div_eq_of_lt (by omega), Nat.zero_add]
          rw [hdiv]
          exact hq.symm
        rw [hrest_nil]
        unfold unserializeWitnessLoop
        simp only [Pure.pure]
        rw [hprev_eq, ← hnext_eq]
        dsimp only [c3, c2, c1, alloc, free]
        omega
      · have hm_pos : m' + 1 - batch > 0 := by omega
        have hm_lt : m' + 1 - batch < m' + 1 := by omega
        have hchunk_len : chunk.length = batch := by
          rw [hchunk_rep, List.length_replicate]
          omega
        have hnext_eq : next = prev + batch := by omega
        have hnext_mod : next % batch = 0 := by
          rw [hnext_eq, Nat.add_mod_right]
          exact hmod
        have hsum : next + (m' + 1 - batch) = prev + (m' + 1) := by omega
        rw [hrest_rep, ← hsum]
        exact ih (m' + 1 - batch) hm_lt next hm_pos c3 hnext_mod hc3_cur

theorem unserialize_witness_batched_bound
    (maxVectorAllocate vecElemBytes allocPageSlack : Nat)
    (hve : vecElemBytes > 0) (hmva : maxVectorAllocate ≥ vecElemBytes)
    (w : List (List UInt8)) :
    (unserializeWitnessCostBatched maxVectorAllocate vecElemBytes allocPageSlack w Cost.zero).2.peakAllocBytes ≤
      witnessUnserializePeakBound maxVectorAllocate vecElemBytes allocPageSlack (witnessSerializeSize w) := by
  unfold unserializeWitnessCostBatched witnessUnserializePeakBound
  cases w with
  | nil =>
    simp [Pure.pure, Cost.zero]
  | cons a r =>
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, Bind.bind]
    have hwire := witness_items_plus_payload_le_wire (a :: r)
    have hwire_pos : witnessSerializeSize (a :: r) ≠ 0 := by omega
    simp only [hwire_pos, ↓reduceIte]
    have hb : vectorBatchSize maxVectorAllocate vecElemBytes > 0 := vectorBatchSize_pos hve hmva
    let base := 4 + witnessSerializeSize (a :: r) + allocPageSlack
    let c0 := (alloc base Cost.zero).2
    have hc0_cur : c0.curAllocBytes = base + outerBufBytes 0 vecElemBytes allocPageSlack := by
      simp [c0, alloc, Cost.zero, outerBufBytes]
    have hc0_peak : c0.peakAllocBytes = base := by
      simp [c0, alloc, Cost.zero]
    have hloop := unserializeWitnessLoop_bounds
      (vectorBatchSize maxVectorAllocate vecElemBytes) vecElemBytes allocPageSlack hb
      0 (a :: r) base c0 (Nat.zero_mod _) hc0_cur
    have hfree_peak :
        (free (outerBufBytes (a :: r).length vecElemBytes allocPageSlack + witnessPayloadBytes (a :: r))
          (unserializeWitnessLoop (vectorBatchSize maxVectorAllocate vecElemBytes)
            vecElemBytes allocPageSlack 0 (a :: r) c0).2).2.peakAllocBytes =
        (unserializeWitnessLoop (vectorBatchSize maxVectorAllocate vecElemBytes)
          vecElemBytes allocPageSlack 0 (a :: r) c0).2.peakAllocBytes := rfl
    change (free _ (unserializeWitnessLoop _ _ _ 0 (a :: r) c0).2).2.peakAllocBytes ≤ _
    rw [hfree_peak]
    have hprev_mono : vectorPrevAlloc (a :: r).length (vectorBatchSize maxVectorAllocate vecElemBytes) ≤
        vectorPrevAlloc (witnessSerializeSize (a :: r)) (vectorBatchSize maxVectorAllocate vecElemBytes) :=
      vectorPrevAlloc_mono (by omega)
    have hprev_buf : outerBufBytes
        (vectorPrevAlloc (a :: r).length (vectorBatchSize maxVectorAllocate vecElemBytes))
        vecElemBytes allocPageSlack ≤
        vectorPrevAlloc (witnessSerializeSize (a :: r)) (vectorBatchSize maxVectorAllocate vecElemBytes) *
          vecElemBytes + allocPageSlack :=
      Nat.le_trans (outerBufBytes_le _ _ _)
        (Nat.add_le_add_right (Nat.mul_le_mul_right vecElemBytes hprev_mono) allocPageSlack)
    have hcur_buf : outerBufBytes (a :: r).length vecElemBytes allocPageSlack + witnessPayloadBytes (a :: r) ≤
        witnessSerializeSize (a :: r) * vecElemBytes + allocPageSlack := by
      have h1 := outerBufBytes_le (a :: r).length vecElemBytes allocPageSlack
      have h2 : witnessPayloadBytes (a :: r) ≤ witnessPayloadBytes (a :: r) * vecElemBytes :=
        Nat.le_mul_of_pos_right _ hve
      have h3 : ((a :: r).length + witnessPayloadBytes (a :: r)) * vecElemBytes ≤
          witnessSerializeSize (a :: r) * vecElemBytes :=
        Nat.mul_le_mul_right vecElemBytes (by omega)
      rw [Nat.add_mul] at h3
      omega
    have hloop_pk := hloop.2
    simp only [Nat.zero_add, hc0_peak] at hloop_pk
    rw [Nat.add_mul]
    omega

theorem unserialize_empty_witness_amp_bound (w : List (List UInt8)) :
    (unserializeWitnessCost w Cost.zero).2.peakAllocBytes ≤
      witnessUnserializePeakBound defaultMaxVectorAllocate defaultVecElemBytes defaultAllocPageSlack
        (witnessSerializeSize w) :=
  unserialize_witness_batched_bound defaultMaxVectorAllocate defaultVecElemBytes defaultAllocPageSlack
    (by decide) (by decide) w

theorem unserialize_empty_witness_batched_tight
    (maxVectorAllocate vecElemBytes allocPageSlack n : Nat)
    (hve : vecElemBytes > 0) (hmva : maxVectorAllocate ≥ vecElemBytes) (hn : n ≥ 1) :
    (unserializeWitnessCostBatched maxVectorAllocate vecElemBytes allocPageSlack
      (List.replicate n []) Cost.zero).2.peakAllocBytes =
      outerBufBytes (vectorPrevAlloc n (vectorBatchSize maxVectorAllocate vecElemBytes))
        vecElemBytes allocPageSlack +
      outerBufBytes n vecElemBytes allocPageSlack +
      (4 + witnessSerializeSize (List.replicate n []) + allocPageSlack) := by
  unfold unserializeWitnessCostBatched
  have hne : (List.replicate n ([] : List UInt8)).isEmpty = false := by
    cases n with | zero => omega | succ _ => rfl
  simp only [hne, Bool.false_eq_true, ↓reduceIte, Bind.bind]
  have hb : vectorBatchSize maxVectorAllocate vecElemBytes > 0 := vectorBatchSize_pos hve hmva
  let base := 4 + witnessSerializeSize (List.replicate n []) + allocPageSlack
  let c0 := (alloc base Cost.zero).2
  have hc0_cur : c0.curAllocBytes = base + outerBufBytes 0 vecElemBytes allocPageSlack := by
    simp [c0, alloc, Cost.zero, outerBufBytes]
  have hc0_peak : c0.peakAllocBytes = base := by
    simp [c0, alloc, Cost.zero]
  have hup := (unserializeWitnessLoop_bounds
    (vectorBatchSize maxVectorAllocate vecElemBytes) vecElemBytes allocPageSlack hb
    0 (List.replicate n []) base c0 (Nat.zero_mod _) hc0_cur).2
  have hlo := unserializeWitnessLoop_replicate_empty_ge
    (vectorBatchSize maxVectorAllocate vecElemBytes) vecElemBytes allocPageSlack hb
    0 n base (by omega) c0 (Nat.zero_mod _) hc0_cur
  simp only [Nat.zero_add, List.length_replicate, witnessPayloadBytes_replicate_empty,
    hc0_peak, Nat.add_zero] at hup hlo
  change (free _ (unserializeWitnessLoop _ _ _ 0 (List.replicate n []) c0).2).2.peakAllocBytes = _
  have hfree_peak :
      (free (outerBufBytes (List.replicate n ([] : List UInt8)).length vecElemBytes allocPageSlack +
        witnessPayloadBytes (List.replicate n []))
        (unserializeWitnessLoop (vectorBatchSize maxVectorAllocate vecElemBytes)
          vecElemBytes allocPageSlack 0 (List.replicate n []) c0).2).2.peakAllocBytes =
      (unserializeWitnessLoop (vectorBatchSize maxVectorAllocate vecElemBytes)
        vecElemBytes allocPageSlack 0 (List.replicate n []) c0).2.peakAllocBytes := rfl
  rw [hfree_peak]
  omega

theorem unserialize_empty_witness_tight (n : Nat) (hn : n ≥ 1) :
    (unserializeWitnessCost (List.replicate n []) Cost.zero).2.peakAllocBytes =
      outerBufBytes (vectorPrevAlloc n (vectorBatchSize defaultMaxVectorAllocate defaultVecElemBytes))
        defaultVecElemBytes defaultAllocPageSlack +
      outerBufBytes n defaultVecElemBytes defaultAllocPageSlack +
      (4 + witnessSerializeSize (List.replicate n []) + defaultAllocPageSlack) :=
  unserialize_empty_witness_batched_tight defaultMaxVectorAllocate defaultVecElemBytes
    defaultAllocPageSlack n (by decide) (by decide) hn

theorem unserialize_empty_witness_3999125_eval :
    witnessUnserializePeakBound defaultMaxVectorAllocate defaultVecElemBytes defaultAllocPageSlack 3999125 =
      194990265 := rfl

theorem unserialize_flat_witness_bound (w : List (List UInt8)) :
    (unserializeFlatWitnessCost w Cost.zero).2.peakAllocBytes ≤ 2 * witnessSerializeSize w := by
  unfold unserializeFlatWitnessCost alloc; simp only [Cost.zero, Nat.zero_add]; omega

theorem txOut_alloc_le_4x (o : TxOut) (hne : o.scriptPubKey.length ≥ 1) :
    40 + txOutHeapExtra o ≤ 4 * txOutSize o := by
  unfold txOutHeapExtra txOutSize; have := compactSizeLen_pos o.scriptPubKey.length; split <;> omega

theorem txOut_alloc_le_48_tenths (o : TxOut) (hne : o.scriptPubKey.length ≥ 1) :
    10 * (48 + txOutHeapExtra o) ≤ 48 * txOutSize o := by
  unfold txOutHeapExtra txOutSize; have := compactSizeLen_pos o.scriptPubKey.length; split <;> omega

private theorem unserializeVout_linear_bound (a b s : Nat) (vout : List TxOut)
    (h : ∀ o ∈ vout, a * (s + txOutHeapExtra o) ≤ b * txOutSize o) :
    a * (unserializeVoutCost s vout Cost.zero).2.peakAllocBytes ≤ b * voutWireBytes vout := by
  unfold unserializeVoutCost alloc voutWireBytes voutHeapExtra voutPayloadSize
  simp only [Cost.zero, Nat.zero_add, Nat.zero_max]
  have h1 : a * (s * vout.length + vout.foldl (fun acc o => acc + txOutHeapExtra o) 0) ≤
      b * vout.foldl (fun acc o => acc + txOutSize o) 0 := by
    rw [← foldl_add_const s vout, foldl_add_add, foldl_add_mul_left, foldl_add_mul_left]
    exact foldl_add_le _ _ vout 0 0 (Nat.le_refl 0) h
  exact Nat.le_trans h1 (Nat.mul_le_mul_left b (Nat.le_add_left _ _))

theorem unserialize_max_vout_bound (vout : List TxOut)
    (hne : ∀ o ∈ vout, o.scriptPubKey.length ≥ 1) :
    (unserializeVoutCost 40 vout Cost.zero).2.peakAllocBytes ≤ 4 * voutWireBytes vout := by
  simpa using unserializeVout_linear_bound 1 4 40 vout fun o ho => by simpa using txOut_alloc_le_4x o (hne o ho)

theorem unserialize_core_vout_bound (vout : List TxOut)
    (hne : ∀ o ∈ vout, o.scriptPubKey.length ≥ 1) :
    10 * (unserializeVoutCost 48 vout Cost.zero).2.peakAllocBytes ≤ 48 * voutWireBytes vout :=
  unserializeVout_linear_bound 10 48 48 vout fun o ho => txOut_alloc_le_48_tenths o (hne o ho)

theorem verifyBlockCost_nil (flags : VerifyFlags) (c : Cost) :
    verifyBlockCost [] flags c = (.ok (), c) := rfl

theorem unserializeTxCost_wellFormed (tx : Tx) :
    (unserializeTxCost tx Cost.zero).2.WellFormed := by
  have hwit : ∀ (vs : List TxIn) (c : Cost), c.WellFormed → (unserializeWitnessesCost vs c).2.WellFormed := by
    intro vs; induction vs with
    | nil => intro _ hc; exact hc
    | cons ti rest ih =>
      intro _ hc; unfold unserializeWitnessesCost unserializeWitnessCost; simp only [Bind.bind]
      exact ih _ (unserializeWitnessCostBatched_wellFormed _ _ _ _ _ hc)
  unfold unserializeTxCost unserializeVoutCost; simp only [Bind.bind]
  exact hwit tx.vin _ (peak_ge_cur_alloc _ _)

theorem stackBytes_nil : stackBytes [] = 0 := rfl

theorem stackBytes_cons (x : List UInt8) (r : List (List UInt8)) :
    stackBytes (x :: r) = 24 + x.length + stackBytes r := by
  unfold stackBytes; simp only [List.foldl_cons, Nat.zero_add]
  have hf : ∀ a, r.foldl (fun acc y => acc + 24 + y.length) a =
      r.foldl (fun acc y => acc + (24 + y.length)) a := fun _ => by congr 1; funext u v; omega
  rw [hf, hf, foldl_add_shift (fun y => 24 + y.length) r (24 + x.length)]

theorem stackBytes_append : ∀ (a b : List (List UInt8)), stackBytes (a ++ b) = stackBytes a + stackBytes b
  | [], _ => by simp [stackBytes_nil]
  | x :: r, b => by simp only [List.cons_append, stackBytes_cons, stackBytes_append r b]; omega

theorem stackBytes_reverse : ∀ (s : List (List UInt8)), stackBytes s.reverse = stackBytes s
  | [] => rfl
  | x :: r => by
    rw [List.reverse_cons, stackBytes_append, stackBytes_cons, stackBytes_cons, stackBytes_nil, stackBytes_reverse r]; omega

theorem stackBytes_le_of_all_le : ∀ (s : List (List UInt8)) (M : Nat),
    (∀ x ∈ s, x.length ≤ M) → stackBytes s ≤ s.length * (24 + M)
  | [], _, _ => by simp [stackBytes_nil]
  | x :: r, M, h => by
    rw [stackBytes_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
    have := h x (List.mem_cons_self ..)
    have := stackBytes_le_of_all_le r M fun y hy => h y (List.mem_cons_of_mem x hy); omega

theorem stackBytes_removeAt_le (k : Nat) (xs : List (List UInt8)) :
    stackBytes (removeAt k xs) ≤ stackBytes xs := by
  match xs, k with
  | [], _ => simp [removeAt]
  | _ :: _, 0 => simp [removeAt, stackBytes_cons]
  | _ :: r, k' + 1 => simp only [removeAt, stackBytes_cons]; have := stackBytes_removeAt_le k' r; omega

theorem stackBytes_drop_le (k : Nat) (xs : List (List UInt8)) :
    stackBytes (xs.drop k) ≤ stackBytes xs := by
  have hsb := congrArg stackBytes (List.take_append_drop k xs); rw [stackBytes_append] at hsb; omega

theorem stackBytes_le_25_witnessSerializeSize (w : List (List UInt8)) :
    stackBytes w ≤ 25 * witnessSerializeSize w := by
  have h1 : stackBytes w = 24 * w.length + witnessPayloadBytes w := by
    unfold stackBytes witnessPayloadBytes witnessTotalBytes
    rw [show w.foldl (fun acc y => acc + 24 + y.length) 0 = w.foldl (fun acc y => acc + (24 + y.length)) 0 by
      congr 1; funext u v; omega, ← foldl_add_add, foldl_add_const]
  have := witness_items_plus_payload_le_wire w; omega

theorem serBytes_mem_le_witnessSerializeSize {x : List UInt8} {w : List (List UInt8)}
    (hx : x ∈ w) : (serBytes x).length ≤ witnessSerializeSize w := by
  rw [serBytes_length]; unfold witnessSerializeSize; rw [witnessSerializeSize_fold_eq]
  have hfold : compactSizeLen x.length + x.length ≤
      w.foldl (fun acc e => acc + (compactSizeLen e.length + e.length)) 0 := by
    induction w with
    | nil => cases hx
    | cons a r ih =>
      simp only [List.foldl_cons, Nat.zero_add]
      rw [foldl_add_shift (fun e => compactSizeLen e.length + e.length) r]
      rcases List.mem_cons.mp hx with rfl | hr
      · omega
      · have := ih hr; omega
  omega

theorem serBytes_pair_le_witnessSerializeSize {a b : List UInt8} {r : List (List UInt8)} :
    (serBytes a).length + (serBytes b).length ≤ witnessSerializeSize (a :: b :: r) := by
  rw [serBytes_length, serBytes_length]; unfold witnessSerializeSize
  rw [witnessSerializeSize_fold_eq]; simp only [List.foldl_cons]
  rw [foldl_add_shift (fun e => compactSizeLen e.length + e.length) r]; omega

theorem ripemd160_length (m : List UInt8) : (ripemd160 m).length = 20 := by simp [ripemd160, le32bytes]
theorem sha1_length (m : List UInt8) : (sha1 m).length = 20 := by simp [sha1, be32bytes]
theorem hash160_length (m : List UInt8) : (hash160 m).length = 20 := ripemd160_length (sha256 m)

theorem setVchPos_lt : ∀ (vch : List UInt8), (ScriptNum.setVchPos vch).1 < 2 ^ (8 * vch.length)
  | [] => by simp [ScriptNum.setVchPos]
  | [b] => by simp only [ScriptNum.setVchPos, List.length_singleton]; have := ScriptNum.uint8_and_7f_toNat b; omega
  | b :: c :: r' => by
    have hrec := setVchPos_lt (c :: r'); have := b.toNat_lt; have := Bytes.pow8_succ (r'.length + 1)
    simp only [ScriptNum.setVchPos, List.length_cons] at hrec ⊢; omega

theorem decode_4_bounds {vch : List UInt8} {reqMin : Bool} {v : Int}
    (h : ScriptNum.decode vch reqMin 4 = some v) : -(2 ^ 32 : Int) ≤ v ∧ v ≤ 2 ^ 32 := by
  unfold ScriptNum.decode at h
  repeat (split at h; · cases h)
  next hlen _ =>
    injection h with hv; subst hv
    have hlt := setVchPos_lt vch
    have : 2 ^ (8 * vch.length) ≤ 2 ^ 32 := Nat.pow_le_pow_right (by omega) (by omega)
    cases hp : ScriptNum.setVchPos vch with
    | mk m neg => rw [hp] at hlt; simp only [ScriptNum.setVch, hp]; cases neg <;> simp <;> omega

theorem encodePos_length_le_self (n : Nat) : (ScriptNum.encodePos n).length ≤ n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h0 : n = 0
    · subst h0; simp [ScriptNum.encodePos_zero]
    · have hn : n > 0 := Nat.pos_of_ne_zero h0
      rw [ScriptNum.encodePos_pos hn, List.length_cons]
      have := ih (n / 256) (Nat.div_lt_self hn (by omega)); omega

theorem serialize_nat_length_le (n : Nat) : (ScriptNum.serialize n).length ≤ n + 1 := by
  unfold ScriptNum.serialize
  split; · simp
  · split; · omega
    · have h1 := ScriptNum.appendSign_length_add1 (ScriptNum.encodePos (n : Int).natAbs) false
      have h2 := encodePos_length_le_self (n : Int).natAbs
      simp only [Int.natAbs_natCast] at h1 h2 ⊢; omega

theorem serialize_nat_le_4 {n : Nat} (h : n ≤ 1000) : (ScriptNum.serialize n).length ≤ 4 :=
  ScriptNum.serialize_length_4 (n : Int) (by omega) (by omega)

theorem findAndDeleteAux_length_le (b : List UInt8) (hb : b.length > 0)
    (s : List UInt8) (nFound : Nat) (out : List UInt8) :
    (findAndDeleteAux b hb s nFound out).2.length ≤ out.length + s.length := by
  induction hn : s.length using Nat.strongRecOn generalizing s nFound out with
  | ind n ih =>
    unfold findAndDeleteAux; have hsp := stripPrefixLoop_le b hb s nFound; dsimp only
    split
    · simp only [List.length_append]; omega
    · next op pd rest hgop =>
      have := getScriptOp_rest_lt hgop
      have hrec := ih rest.length (by omega) rest (stripPrefixLoop b hb s nFound).1
        (out ++ (stripPrefixLoop b hb s nFound).2.take ((stripPrefixLoop b hb s nFound).2.length - rest.length)) rfl
      simp only [List.length_append, List.length_take] at hrec; omega

theorem findAndDelete_length_le (sc sub : List UInt8) :
    (findAndDelete sc sub).2.length ≤ sc.length := by
  unfold findAndDelete
  split
  · next hb =>
    have h := findAndDeleteAux_length_le sub hb sc 0 []
    simp only [List.length_nil, Nat.zero_add] at h; dsimp only
    split <;> first | exact h | exact Nat.le_refl _
  · exact Nat.le_refl _

theorem removeAt_mem {α : Type} {k : Nat} {x : α} {xs : List α}
    (h : x ∈ removeAt k xs) : x ∈ xs := by
  match xs, k with
  | [], _ => simp [removeAt] at h
  | a :: _, 0 => exact List.mem_cons_of_mem a h
  | _ :: _, _ + 1 => simp only [removeAt, List.mem_cons] at h ⊢; exact h.elim Or.inl (Or.inr ∘ removeAt_mem)

theorem removeAt_length_le {α : Type} (k : Nat) (xs : List α) :
    (removeAt k xs).length ≤ xs.length := by
  match xs, k with
  | [], _ => simp [removeAt]
  | _ :: _, 0 => simp [removeAt]
  | _ :: r, k' + 1 => simp only [removeAt, List.length_cons]; have := removeAt_length_le k' r; omega

theorem getD_mem_of_lt {α : Type} {k : Nat} {xs : List α} {d : α}
    (h : k < xs.length) : xs.getD k d ∈ xs := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]; exact List.getElem_mem h

theorem p2sh_witness_disjoint {s : List UInt8} (h : isPayToScriptHash s = true) :
    isWitnessProgram s = none := by
  unfold isPayToScriptHash at h; simp only [Bool.and_eq_true, beq_iff_eq] at h
  unfold isWitnessProgram
  split; · rfl
  · dsimp only; rw [h.1.1.2]
    simp only [show ((0xa9 : UInt8) != 0x00 && (decide ((0xa9 : UInt8) < 0x51) || decide ((0xa9 : UInt8) > 0x60))) = true by decide, ↓reduceIte]

end ScriptCost
