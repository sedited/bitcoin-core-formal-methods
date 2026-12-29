import Common.Bytes
import Ripemd160Sha1
import ScriptNum
import Timelock
import SigHash
import Secp256k1
import Verify
import SigOps
import Cost

namespace ScriptCost

open Bytes Sha256 ScriptNum Timelock SigHash Secp256k1 Verify SigOps Cost

def txInBaseSize (ti : TxIn) : Nat :=
  36 + compactSizeLen ti.scriptSig.length + ti.scriptSig.length + 4

def txOutSize (to_ : TxOut) : Nat :=
  8 + compactSizeLen to_.scriptPubKey.length + to_.scriptPubKey.length

def vinBaseSize (vin : List TxIn) : Nat :=
  vin.foldl (fun acc ti => acc + txInBaseSize ti) 0

def voutPayloadSize (vout : List TxOut) : Nat :=
  vout.foldl (fun acc to_ => acc + txOutSize to_) 0

def voutWireBytes (vout : List TxOut) : Nat :=
  compactSizeLen vout.length + voutPayloadSize vout

def txBaseSize (tx : Tx) : Nat :=
  4 + compactSizeLen tx.vin.length + vinBaseSize tx.vin +
  compactSizeLen tx.vout.length + voutPayloadSize tx.vout + 4

def validPrevoutHashes (tx : Tx) : Prop :=
  ∀ ti ∈ tx.vin, ti.prevout.hash.length = 32

theorem compactSize_length (n : Nat) : (compactSize n).length = compactSizeLen n :=
  Bytes.compactSize_length n

theorem compactSizeLen_pos (n : Nat) : 1 ≤ compactSizeLen n := by
  unfold compactSizeLen
  split
  · omega
  · split
    · omega
    · split <;> omega

theorem compactSizeLen_mono {a b : Nat} (h : a ≤ b) : compactSizeLen a ≤ compactSizeLen b := by
  unfold compactSizeLen
  by_cases ha1 : a < 253
  · simp only [ha1, ↓reduceIte]
    split
    · omega
    · split
      · omega
      · split <;> omega
  · simp only [ha1, ↓reduceIte]
    by_cases ha2 : a ≤ 0xffff
    · simp only [ha2, ↓reduceIte]
      split
      · omega
      · split
        · omega
        · split <;> omega
    · simp only [ha2, ↓reduceIte]
      by_cases ha3 : a ≤ 0xffffffff
      · simp only [ha3, ↓reduceIte]
        split
        · omega
        · split
          · omega
          · split <;> omega
      · simp only [ha3, ↓reduceIte]
        split
        · omega
        · split
          · omega
          · split <;> omega

theorem serBytes_length (bs : List UInt8) :
    (serBytes bs).length = compactSizeLen bs.length + bs.length :=
  Bytes.serBytes_length bs

theorem serTxOut_length (o : TxOut) :
    (serTxOut o).length = txOutSize o := by
  simp only [serTxOut, txOutSize, le64bytes, serBytes_length, List.length_append, List.length_cons, List.length_nil]
  omega

theorem sha256_length (m : List UInt8) : (sha256 m).length = 32 := by
  simp [sha256, digest, be32bytes]

theorem hash256_length (m : List UInt8) : (hash256 m).length = 32 :=
  sha256_length (sha256 m)

theorem foldl_append_length {α : Type} (f : α → List UInt8) (l : List α) (acc : List UInt8) :
    (l.foldl (fun a x => a ++ f x) acc).length =
      l.foldl (fun n x => n + (f x).length) acc.length := by
  induction l generalizing acc with
  | nil => rfl
  | cons x r ih =>
    simp only [List.foldl_cons, ih, List.length_append]

theorem foldl_add_shift {α : Type} (f : α → Nat) (l : List α) (a : Nat) :
    l.foldl (fun acc x => acc + f x) a = a + l.foldl (fun acc x => acc + f x) 0 := by
  induction l generalizing a with
  | nil => simp
  | cons x r ih =>
    simp only [List.foldl_cons]
    rw [ih (a + f x), ih (0 + f x)]
    omega

theorem foldl_add_le {α : Type} (f g : α → Nat) (l : List α) (a b : Nat)
    (hab : a ≤ b) (hfg : ∀ x ∈ l, f x ≤ g x) :
    l.foldl (fun acc x => acc + f x) a ≤ l.foldl (fun acc x => acc + g x) b := by
  induction l generalizing a b with
  | nil => exact hab
  | cons x r ih =>
    simp only [List.foldl_cons]
    have hx : f x ≤ g x := hfg x (List.mem_cons_self ..)
    exact ih (a + f x) (b + g x) (by omega) (fun y hy => hfg y (List.mem_cons_of_mem x hy))

theorem prevouts_and_sequences_le_vinBaseSize (vin : List TxIn)
    (hv : ∀ ti ∈ vin, ti.prevout.hash.length = 32) :
    (vin.foldl (fun acc ti => acc ++ serOutPoint ti.prevout) []).length +
    (vin.foldl (fun acc ti => acc ++ le32bytes ti.nSequence) []).length ≤ vinBaseSize vin := by
  rw [foldl_append_length, foldl_append_length]
  simp only [List.length_nil]
  unfold vinBaseSize
  induction vin with
  | nil => simp
  | cons ti r ih =>
    simp only [List.foldl_cons]
    rw [foldl_add_shift _ r (0 + (serOutPoint ti.prevout).length),
        foldl_add_shift _ r (0 + (le32bytes ti.nSequence).length),
        foldl_add_shift _ r (0 + txInBaseSize ti)]
    have hti : ti.prevout.hash.length = 32 := hv ti (List.mem_cons_self ..)
    have hrec := ih (fun x hx => hv x (List.mem_cons_of_mem ti hx))
    have h1 : (serOutPoint ti.prevout).length = 36 := by
      simp [serOutPoint, le32bytes, hti]
    have h2 : (le32bytes ti.nSequence).length = 4 := by
      simp [le32bytes]
    have h3 : txInBaseSize ti ≥ 41 := by
      unfold txInBaseSize
      have hp := compactSizeLen_pos ti.scriptSig.length
      omega
    omega

theorem getOutputsBytes_length (tx : Tx) :
    (getOutputsBytes tx).length = voutPayloadSize tx.vout := by
  unfold getOutputsBytes voutPayloadSize
  rw [foldl_append_length]
  simp only [List.length_nil]
  congr 1
  funext acc o
  rw [serTxOut_length]

theorem precompute_bip143_input_bytes_le (tx : Tx) (hv : validPrevoutHashes tx) :
    (getPrevoutsBytes tx).length + (getSequencesBytes tx).length + (getOutputsBytes tx).length ≤
      txBaseSize tx := by
  have h1 := prevouts_and_sequences_le_vinBaseSize tx.vin hv
  have h2 := getOutputsBytes_length tx
  unfold getPrevoutsBytes getSequencesBytes txBaseSize at *
  omega

theorem stripCodeSepAux_length_le (s acc : List UInt8) :
    (stripCodeSepAux s acc).length ≤ acc.length + s.length := by
  induction hn : s.length using Nat.strongRecOn generalizing s acc with
  | ind n ih =>
    unfold stripCodeSepAux
    split
    · next rest _ =>
      simp only [List.length_append, List.length_take]
      omega
    · next op data rest hgop =>
      have hlt : rest.length < n := hn ▸ getScriptOp_rest_lt hgop
      dsimp only
      split
      · have hrec := ih rest.length hlt rest acc rfl
        omega
      · have hrec := ih rest.length hlt rest (acc ++ s.take (s.length - rest.length)) rfl
        simp only [List.length_append, List.length_take] at hrec
        omega

theorem serializeScriptCode_length_le (sc : List UInt8) :
    (serializeScriptCode sc).length ≤ compactSizeLen sc.length + sc.length := by
  unfold serializeScriptCode
  simp only [List.length_append, compactSize_length]
  have h1 := compactSizeLen_mono (show sc.length - countCodeSepAux sc 0 ≤ sc.length by omega)
  have h2 := stripCodeSepAux_length_le sc []
  simp only [List.length_nil, Nat.zero_add] at h2
  omega

theorem bip143PreimageBody_length (sc : List UInt8) (tx : Tx) (nIn : Nat) (h : Int32)
    (amount : Int64) (cache : Option PrecomputedTxData)
    (hv : validPrevoutHashes tx)
    (hc : ∀ c, cache = some c →
      c.hashPrevouts.length = 32 ∧ c.hashSequence.length = 32 ∧ c.hashOutputs.length = 32) :
    (bip143PreimageBody sc tx nIn h amount cache).length =
      152 + compactSizeLen sc.length + sc.length := by
  unfold bip143PreimageBody
  dsimp only
  have hle : (le32bytes tx.version).length = 4 ∧ (le64bytes amount.toUInt64).length = 8 ∧ (le32bytes tx.nLockTime).length = 4 := by
    simp [le32bytes, le64bytes]
  have hlen32 : ∀ (b : Bool) (x y : List UInt8), x.length = 32 → y.length = 32 → (if b then x else y).length = 32 := by
    intro b x y hx hy; cases b <;> assumption
  have hhp : ∀ (hp : List UInt8), hp.length = 32 →
      ∀ (hseq : List UInt8), hseq.length = 32 →
      ∀ (ho : List UInt8), ho.length = 32 →
      (le32bytes tx.version ++ hp ++ hseq ++
        (match tx.vin[nIn]? with | some ti => (serOutPoint ti.prevout, le32bytes ti.nSequence) | none => (zero32 ++ le32bytes 0, le32bytes 0)).1 ++
        serBytes sc ++ le64bytes amount.toUInt64 ++
        (match tx.vin[nIn]? with | some ti => (serOutPoint ti.prevout, le32bytes ti.nSequence) | none => (zero32 ++ le32bytes 0, le32bytes 0)).2 ++
        ho ++ le32bytes tx.nLockTime).length = 152 + compactSizeLen sc.length + sc.length := by
    intro hp h1 hseq h2 ho h3
    cases hget : tx.vin[nIn]? with
    | none =>
      simp only [List.length_append, serBytes_length, hle.1, hle.2.1, hle.2.2, h1, h2, h3]
      have hz : zero32.length = 32 ∧ (le32bytes 0).length = 4 := by simp [zero32, le32bytes]
      rw [hz.1, hz.2]
      omega
    | some ti =>
      have hmem : ti ∈ tx.vin := List.mem_of_getElem? hget
      have hlen := hv ti hmem
      simp only [List.length_append, serBytes_length, hle.1, hle.2.1, hle.2.2, h1, h2, h3]
      have hti : (serOutPoint ti.prevout).length = 36 ∧ (le32bytes ti.nSequence).length = 4 := by
        simp [serOutPoint, le32bytes, hlen]
      rw [hti.1, hti.2]
      omega
  apply hhp
  · apply hlen32
    · cases hca : cache with
      | none => exact hash256_length _
      | some c => exact hlen32 _ _ _ (hc c hca).1 (hash256_length _)
    · simp [zero32]
  · apply hlen32
    · cases hca : cache with
      | none => exact hash256_length _
      | some c => exact hlen32 _ _ _ (hc c hca).2.1 (hash256_length _)
    · simp [zero32]
  · apply hlen32
    · cases hca : cache with
      | none => exact hash256_length _
      | some c => exact hlen32 _ _ _ (hc c hca).2.2 (hash256_length _)
    · apply hlen32
      · cases tx.vout[nIn]? with
        | none => simp [zero32]
        | some to_ => exact hash256_length _
      · simp [zero32]

theorem foldl_range_add (f : Nat → Nat) (n : Nat) :
    (List.range (n + 1)).foldl (fun acc i => acc + f i) 0 =
      (List.range n).foldl (fun acc i => acc + f i) 0 + f n := by
  rw [List.range_succ, List.foldl_append]
  rfl

theorem foldl_range_le_list_foldl {α : Type} (l : List α) (f : Nat → Nat) (g : α → Nat) (k : Nat)
    (hk : k ≤ l.length)
    (hfg : ∀ i, i < k → f i ≤ match l[i]? with | some x => g x | none => 0) :
    (List.range k).foldl (fun acc i => acc + f i) 0 ≤ l.foldl (fun acc x => acc + g x) 0 := by
  induction k generalizing l with
  | zero => simp
  | succ k ih =>
    have hlt : k < l.length := by omega
    rw [foldl_range_add]
    have hsplit : l = l.take k ++ [l[k]] ++ l.drop (k + 1) := by
      conv => lhs; rw [← List.take_append_drop k l, List.drop_eq_getElem_cons hlt]
      simp
    have htake_len : (l.take k).length = k := by rw [List.length_take]; omega
    have hrec : (List.range k).foldl (fun acc i => acc + f i) 0 ≤
        (l.take k).foldl (fun acc x => acc + g x) 0 := by
      apply ih (l.take k) (by omega)
      intro i hi
      have hget : (l.take k)[i]? = l[i]? := by
        rw [List.getElem?_take_of_lt hi]
      rw [hget]
      exact hfg i (by omega)
    have hfk : f k ≤ g l[k] := by
      have h1 := hfg k (by omega)
      rw [List.getElem?_eq_getElem hlt] at h1
      exact h1
    have hlist : l.foldl (fun acc x => acc + g x) 0 =
        (l.take k).foldl (fun acc x => acc + g x) 0 + g l[k] +
        (l.drop (k + 1)).foldl (fun acc x => acc + g x) 0 := by
      conv => lhs; rw [hsplit]
      rw [List.foldl_append, List.foldl_append]
      simp only [List.foldl_cons, List.foldl_nil]
      rw [foldl_add_shift g (l.drop (k + 1))]
    rw [hlist]
    omega

theorem foldl_range_le_list_foldl_plus_one {α : Type} (l : List α) (f : Nat → Nat) (g : α → Nat)
    (k target bonus : Nat) (hk : k ≤ l.length)
    (hfg : ∀ i, i < k →
      f i ≤ (match l[i]? with | some x => g x | none => 0) + (if i = target then bonus else 0)) :
    (List.range k).foldl (fun acc i => acc + f i) 0 ≤
      l.foldl (fun acc x => acc + g x) 0 + bonus := by
  have hsum : (List.range k).foldl (fun acc i => acc + f i) 0 ≤
      (List.range k).foldl (fun acc i => acc + (match l[i]? with | some x => g x | none => 0)) 0 +
      (List.range k).foldl (fun acc i => acc + (if i = target then bonus else 0)) 0 := by
    clear hk
    induction k with
    | zero => simp
    | succ k ih =>
      rw [foldl_range_add, foldl_range_add, foldl_range_add]
      have h1 := ih (fun i hi => hfg i (by omega))
      have h2 := hfg k (by omega)
      omega
  have hbase : (List.range k).foldl (fun acc i => acc + (match l[i]? with | some x => g x | none => 0)) 0 ≤
      l.foldl (fun acc x => acc + g x) 0 :=
    foldl_range_le_list_foldl l (fun i => match l[i]? with | some x => g x | none => 0) g k hk
      (fun _ _ => Nat.le_refl _)
  have hbon : (List.range k).foldl (fun acc i => acc + (if i = target then bonus else 0)) 0 ≤ bonus := by
    clear hfg hsum hbase hk
    induction k with
    | zero => simp
    | succ k ih =>
      rw [foldl_range_add]
      by_cases hkt : k = target
      · subst hkt
        have hzero : (List.range k).foldl (fun acc i => acc + (if i = k then bonus else 0)) 0 = 0 := by
          have hmem : ∀ i ∈ List.range k, (if i = k then bonus else 0) = 0 := by
            intro i hi
            rw [List.mem_range] at hi
            simp [Nat.ne_of_lt hi]
          clear ih
          generalize List.range k = rs at hmem ⊢
          induction rs with
          | nil => rfl
          | cons a r ihr =>
            simp only [List.foldl_cons]
            have ha := hmem a (List.mem_cons_self ..)
            rw [ha, Nat.add_zero]
            exact ihr (fun y hy => hmem y (List.mem_cons_of_mem a hy))
        rw [hzero]
        simp
      · simp [hkt, ih]
  omega

theorem legacyPreimageBody_length_le (sc : List UInt8) (tx : Tx) (nIn : Nat) (h : Int32)
    (hv : validPrevoutHashes tx)
    (hsok : !(isHashSingle h && decide (nIn ≥ tx.vout.length))) :
    (legacyPreimageBody sc tx nIn h).length ≤
      txBaseSize tx + compactSizeLen sc.length + sc.length := by
  unfold legacyPreimageBody txBaseSize
  dsimp only
  simp only [List.length_append, compactSize_length]
  have hle_ends : (le32bytes tx.version).length = 4 ∧ (le32bytes tx.nLockTime).length = 4 := by
    simp [le32bytes]
  rw [hle_ends.1, hle_ends.2, foldl_append_length, foldl_append_length]
  simp only [List.length_nil]
  have hcsIn : compactSizeLen (if isAnyoneCanPay h then 1 else tx.vin.length) ≤
      compactSizeLen tx.vin.length := by
    split
    · cases hlen : tx.vin.length with
      | zero => simp [compactSizeLen]
      | succ m => exact compactSizeLen_mono (by omega)
    · exact Nat.le_refl _
  have hcsOut : compactSizeLen (if isHashNone h then 0 else if isHashSingle h then nIn + 1 else tx.vout.length) ≤
      compactSizeLen tx.vout.length := by
    split
    · exact compactSizeLen_mono (Nat.zero_le _)
    · split
      · next hsing =>
        have hlt : nIn < tx.vout.length := by
          simp only [hsing, Bool.true_and, Bool.not_eq_true', decide_eq_false_iff_not, Nat.not_le] at hsok
          exact hsok
        exact compactSizeLen_mono (by omega)
      · exact Nat.le_refl _
  have hin : (List.range (if isAnyoneCanPay h then 1 else tx.vin.length)).foldl
      (fun acc i => acc +
        (match tx.vin[if isAnyoneCanPay h then nIn else i]? with
         | none => []
         | some ti =>
           serOutPoint ti.prevout ++
           (if (if isAnyoneCanPay h then nIn else i) != nIn then serBytes [] else serializeScriptCode sc) ++
           (if (if isAnyoneCanPay h then nIn else i) != nIn && (isHashSingle h || isHashNone h) then le32bytes 0 else le32bytes ti.nSequence)).length)
      0 ≤ vinBaseSize tx.vin + (compactSizeLen sc.length + sc.length) := by
    by_cases hacp : isAnyoneCanPay h = true
    · simp only [hacp, ↓reduceIte, bne_self_eq_false, Bool.false_and, Bool.false_eq_true]
      simp only [List.range_succ, List.range_zero, List.nil_append, List.foldl_cons, List.foldl_nil, Nat.zero_add]
      cases hget : tx.vin[nIn]? with
      | none => simp
      | some ti =>
        have hmem : ti ∈ tx.vin := List.mem_of_getElem? hget
        have hlen := hv ti hmem
        have hsc := serializeScriptCode_length_le sc
        have hti_le : txInBaseSize ti ≤ vinBaseSize tx.vin := by
          unfold vinBaseSize
          clear hcsIn hcsOut hacp hget hlen hsc
          generalize tx.vin = vs at hmem ⊢
          induction vs with
          | nil => cases hmem
          | cons x r ih =>
            simp only [List.foldl_cons]
            rw [foldl_add_shift txInBaseSize r (0 + txInBaseSize x)]
            rcases List.mem_cons.mp hmem with rfl | hr
            · omega
            · have := ih hr; omega
        have hti_lb : 40 ≤ txInBaseSize ti := by
          unfold txInBaseSize
          have hp := compactSizeLen_pos ti.scriptSig.length
          omega
        simp only [List.length_append, serOutPoint, le32bytes, List.length_cons, List.length_nil, hlen]
        omega
    · have hacpf : isAnyoneCanPay h = false := Bool.eq_false_iff.mpr hacp
      simp only [hacpf, Bool.false_eq_true, ↓reduceIte]
      unfold vinBaseSize
      apply foldl_range_le_list_foldl_plus_one tx.vin _ txInBaseSize tx.vin.length nIn (compactSizeLen sc.length + sc.length) (Nat.le_refl _)
      intro i _
      cases hget : tx.vin[i]? with
      | none => simp
      | some ti =>
        have hmem : ti ∈ tx.vin := List.mem_of_getElem? hget
        have hlen := hv ti hmem
        have hsc := serializeScriptCode_length_le sc
        have hp := compactSizeLen_pos ti.scriptSig.length
        by_cases hieq : i = nIn
        · subst hieq
          simp only [bne_self_eq_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
            List.length_append, serOutPoint, le32bytes, List.length_cons, List.length_nil, hlen]
          unfold txInBaseSize
          omega
        · have hbne : (i != nIn) = true := bne_iff_ne.mpr hieq
          simp only [hbne, ↓reduceIte, hieq, Bool.true_and, List.length_append, serOutPoint,
            serBytes_length, List.length_nil, hlen]
          have hcs0 : compactSizeLen 0 = 1 := by simp [compactSizeLen]
          have hseqlen : (if (isHashSingle h || isHashNone h) = true then le32bytes 0 else le32bytes ti.nSequence).length = 4 := by
            split <;> simp [le32bytes]
          have hle4 : (le32bytes ti.prevout.n).length = 4 := by simp [le32bytes]
          rw [hcs0, hseqlen, hle4]
          unfold txInBaseSize
          omega
  have hout : (List.range (if isHashNone h then 0 else if isHashSingle h then nIn + 1 else tx.vout.length)).foldl
      (fun acc o => acc +
        (if isHashSingle h && o != nIn then nullTxOutBytes
         else match tx.vout[o]? with | none => nullTxOutBytes | some to_ => serTxOut to_).length)
      0 ≤ voutPayloadSize tx.vout := by
    by_cases hnone : isHashNone h = true
    · simp [hnone]
    · have hnonef : isHashNone h = false := Bool.eq_false_iff.mpr hnone
      simp only [hnonef, Bool.false_eq_true, ↓reduceIte]
      by_cases hsing : isHashSingle h = true
      · simp only [hsing, Bool.true_and, ↓reduceIte]
        have hlt : nIn < tx.vout.length := by
          simp only [hsing, Bool.true_and, Bool.not_eq_true', decide_eq_false_iff_not, Nat.not_le] at hsok
          exact hsok
        unfold voutPayloadSize
        apply foldl_range_le_list_foldl tx.vout _ txOutSize (nIn + 1) (by omega)
        intro o ho
        have holt : o < tx.vout.length := by omega
        rw [List.getElem?_eq_getElem holt]
        dsimp only
        split
        · have hnull : nullTxOutBytes.length = 9 := by
            simp only [nullTxOutBytes, List.length_append, le64bytes, serBytes_length, List.length_cons, List.length_nil]
            simp [compactSizeLen]
          rw [hnull]
          have h9 : 9 ≤ txOutSize (tx.vout[o]'holt) := by
            unfold txOutSize
            have hp := compactSizeLen_pos (tx.vout[o]'holt).scriptPubKey.length
            omega
          exact h9
        · rw [serTxOut_length]
          exact Nat.le_refl _
      · have hsingf : isHashSingle h = false := Bool.eq_false_iff.mpr hsing
        simp only [hsingf, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        unfold voutPayloadSize
        apply foldl_range_le_list_foldl tx.vout _ txOutSize tx.vout.length (Nat.le_refl _)
        intro o ho
        rw [List.getElem?_eq_getElem ho]
        dsimp only
        rw [serTxOut_length]
        exact Nat.le_refl _
  have hcomb : ∀ a b c d,
      a ≤ compactSizeLen tx.vin.length →
      b ≤ vinBaseSize tx.vin + (compactSizeLen sc.length + sc.length) →
      c ≤ compactSizeLen tx.vout.length →
      d ≤ voutPayloadSize tx.vout →
      4 + a + b + c + d + 4 ≤
        4 + compactSizeLen tx.vin.length + vinBaseSize tx.vin +
        compactSizeLen tx.vout.length + voutPayloadSize tx.vout + 4 +
        compactSizeLen sc.length + sc.length := by
    intro a b c d ha hb hc hd; omega
  exact hcomb _ _ _ _ hcsIn hin hcsOut hout

def precomputeTxDataCost (tx : Tx) (spent : List TxOut) (force : Bool := false) :
    CostM PrecomputedTxData := do
  let spentReady := !spent.isEmpty && spent.length == tx.vin.length
  let fl := precompFlags tx spent force
  let uses143 := fl.1
  let uses341 := fl.2
  if uses143 || uses341 then
    tickSha256 ((getPrevoutsBytes tx).length + (getSequencesBytes tx).length + (getOutputsBytes tx).length) 3
  if uses143 then
    tickSha256 96 3
  if uses341 && spentReady then
    tickSha256 ((getSpentAmountsBytes spent).length + (getSpentScriptsBytes spent).length) 2
  pure (PrecomputedTxData.init tx spent force)

theorem precomputeTxDataCost_val_eq (tx : Tx) (spent : List TxOut) (force : Bool) (c : Cost) :
    (precomputeTxDataCost tx spent force c).1 = PrecomputedTxData.init tx spent force := by
  unfold precomputeTxDataCost
  simp only [Bind.bind, Pure.pure, tickSha256]
  split <;> split <;> split <;> rfl

theorem precomputeTxDataCost_bip143_sha256_le (tx : Tx) (spent : List TxOut) (force : Bool) (c : Cost)
    (hv : validPrevoutHashes tx)
    (hno341 : (precompFlags tx spent force).2 = false) :
    (precomputeTxDataCost tx spent force c).2.sha256Bytes ≤ c.sha256Bytes + txBaseSize tx + 96 := by
  have hle := precompute_bip143_input_bytes_le tx hv
  unfold precomputeTxDataCost
  simp only [hno341, Bool.false_and, Bool.or_false, Bool.false_eq_true, ↓reduceIte,
    Bind.bind, Pure.pure, tickSha256]
  cases (precompFlags tx spent force).1 <;> simp <;> omega

def bip143UncachedExtraBytes (tx : Tx) (nIn : Nat) (h : Int32) (cache : Option PrecomputedTxData) : Nat :=
  let acp := isAnyoneCanPay h
  let hs := isHashSingle h
  let hn := isHashNone h
  let cacheReady := match cache with | some c => c.bip143Ready | none => false
  let prevB := if !acp && !cacheReady then (getPrevoutsBytes tx).length + 32 else 0
  let seqB := if !acp && !hs && !hn && !cacheReady then (getSequencesBytes tx).length + 32 else 0
  let outB :=
    if !hs && !hn && !cacheReady then (getOutputsBytes tx).length + 32
    else if hs && nIn < tx.vout.length then
      match tx.vout[nIn]? with
      | some to_ => (serTxOut to_).length + 32
      | none => 0
    else 0
  prevB + seqB + outB

def bip143UncachedExtraCalls (tx : Tx) (nIn : Nat) (h : Int32) (cache : Option PrecomputedTxData) : Nat :=
  let acp := isAnyoneCanPay h
  let hs := isHashSingle h
  let hn := isHashNone h
  let cacheReady := match cache with | some c => c.bip143Ready | none => false
  let prevC := if !acp && !cacheReady then 2 else 0
  let seqC := if !acp && !hs && !hn && !cacheReady then 2 else 0
  let outC :=
    if !hs && !hn && !cacheReady then 2
    else if hs && nIn < tx.vout.length then
      match tx.vout[nIn]? with
      | some _ => 2
      | none => 0
    else 0
  prevC + seqC + outC

def signatureHashCost (scriptCode : List UInt8) (tx : Tx) (nIn : Nat) (h : Int32)
    (amount : Int64) (sv : SigVersion) (cache : Option PrecomputedTxData) (shc : SigHashCache) :
    CostM (List UInt8 × SigHashCache) :=
  if sv != .witnessV0 && isHashSingle h && nIn ≥ tx.vout.length then
    pure (uint256One, shc)
  else
    match shc.load h scriptCode with
    | some hw => do
      tickSha256 36 2
      pure ((hw.write (le32bytes h.toUInt32)).getHash, shc)
    | none => do
      let body := preimageBody scriptCode tx nIn h amount sv cache
      let extra := if sv == .witnessV0 then bip143UncachedExtraBytes tx nIn h cache else 0
      let extraCalls := if sv == .witnessV0 then bip143UncachedExtraCalls tx nIn h cache else 0
      tickSha256 (extra + body.length + 36) (extraCalls + 2)
      let hw := HashWriter.empty.write body
      let shc' := shc.store h scriptCode hw
      pure ((hw.write (le32bytes h.toUInt32)).getHash, shc')

theorem signatureHashCost_val_eq (sc : List UInt8) (tx : Tx) (nIn : Nat) (h : Int32)
    (amount : Int64) (sv : SigVersion) (cache : Option PrecomputedTxData) (shc : SigHashCache) (c : Cost) :
    (signatureHashCost sc tx nIn h amount sv cache shc c).1 =
      signatureHashCached sc tx nIn h amount sv cache shc := by
  unfold signatureHashCost signatureHashCached
  split
  · rfl
  · cases shc.load h sc with
    | some hw => rfl
    | none => rfl

theorem signatureHashCost_hit_sha256 (sc : List UInt8) (tx : Tx) (nIn : Nat) (h : Int32)
    (amount : Int64) (sv : SigVersion) (cache : Option PrecomputedTxData) (shc : SigHashCache)
    (hw : HashWriter) (c : Cost)
    (hsok : !(sv != .witnessV0 && isHashSingle h && decide (nIn ≥ tx.vout.length)))
    (hhit : shc.load h sc = some hw) :
    (signatureHashCost sc tx nIn h amount sv cache shc c).2.sha256Bytes = c.sha256Bytes + 36 := by
  unfold signatureHashCost
  simp only [Bool.not_eq_true'] at hsok
  simp [hsok, hhit, Bind.bind, Pure.pure, tickSha256]

theorem signatureHashCost_witnessV0_sha256_le (sc : List UInt8) (tx : Tx) (nIn : Nat) (h : Int32)
    (amount : Int64) (pre : PrecomputedTxData) (shc : SigHashCache) (c : Cost)
    (hv : validPrevoutHashes tx)
    (hready : pre.bip143Ready = true)
    (hlen : pre.hashPrevouts.length = 32 ∧ pre.hashSequence.length = 32 ∧ pre.hashOutputs.length = 32)
    (hns : isHashSingle h = false) :
    (signatureHashCost sc tx nIn h amount .witnessV0 (some pre) shc c).2.sha256Bytes ≤
      c.sha256Bytes + 188 + compactSizeLen sc.length + sc.length := by
  unfold signatureHashCost
  simp only [bne_self_eq_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  cases shc.load h sc with
  | some hw =>
    simp only [Bind.bind, Pure.pure, tickSha256]
    omega
  | none =>
    simp only [beq_self_eq_true, ↓reduceIte, Bind.bind, Pure.pure, tickSha256]
    have hextra : bip143UncachedExtraBytes tx nIn h (some pre) = 0 := by
      simp [bip143UncachedExtraBytes, hready, hns]
    have hbody : (preimageBody sc tx nIn h amount .witnessV0 (some pre)).length =
        152 + compactSizeLen sc.length + sc.length := by
      unfold preimageBody
      exact bip143PreimageBody_length sc tx nIn h amount (some pre) hv (fun _ hsome => by cases hsome; exact hlen)
    rw [hextra, hbody]
    omega

theorem signatureHashCost_base_sha256_le (sc : List UInt8) (tx : Tx) (nIn : Nat) (h : Int32)
    (amount : Int64) (cache : Option PrecomputedTxData) (shc : SigHashCache) (c : Cost)
    (hv : validPrevoutHashes tx) :
    (signatureHashCost sc tx nIn h amount .base cache shc c).2.sha256Bytes ≤
      c.sha256Bytes + txBaseSize tx + compactSizeLen sc.length + sc.length + 36 := by
  unfold signatureHashCost
  by_cases hoob : (SigVersion.base != SigVersion.witnessV0 && isHashSingle h && decide (nIn ≥ tx.vout.length)) = true
  · simp only [hoob, ↓reduceIte, Pure.pure]
    omega
  · have hoobf : (SigVersion.base != SigVersion.witnessV0 && isHashSingle h && decide (nIn ≥ tx.vout.length)) = false :=
      Bool.eq_false_iff.mpr hoob
    simp only [hoobf, Bool.false_eq_true, ↓reduceIte]
    cases shc.load h sc with
    | some hw =>
      simp only [Bind.bind, Pure.pure, tickSha256]
      omega
    | none =>
      simp only [show (SigVersion.base == SigVersion.witnessV0) = false by decide,
        Bool.false_eq_true, ↓reduceIte, Bind.bind, Pure.pure, tickSha256]
      have hsok : !(isHashSingle h && decide (nIn ≥ tx.vout.length)) := by
        simp only [show (SigVersion.base != SigVersion.witnessV0) = true by decide, Bool.true_and] at hoobf
        simp [hoobf]
      have hbody := legacyPreimageBody_length_le sc tx nIn h hv hsok
      unfold preimageBody
      dsimp only
      omega

def signatureHashSchnorrCost (execdata : ExecData) (tx : Tx) (inPos : Nat)
    (hashType : UInt8) (sv : SigVersion) (cache : PrecomputedTxData) :
    CostM (Option (List UInt8 × ExecData)) := do
  match sv with
  | .taproot | .tapscript =>
    if !(cache.bip341Ready && cache.spentOutputsReady) || !isValidSchnorrHashType hashType || inPos ≥ tx.vin.length then
      pure (signatureHashSchnorr execdata tx inPos hashType sv cache)
    else
      let outputType : UInt8 := if hashType == 0 then 1 else hashType &&& 3
      let inputType : UInt8 := hashType &&& 0x80
      let headerB : Nat := 64 + 10
      let inputB : Nat :=
        if inputType != 0x80 then 128 + 4
        else
          match tx.vin[inPos]?, cache.spentOutputs[inPos]? with
          | some ti, some so => (serOutPoint ti.prevout).length + (serTxOut so).length + 4
          | _, _ => 0
      let outB : Nat := if outputType == 1 then 32 else 0
      let annexB : Nat := if execdata.annexPresent then 32 else 0
      let singleOutB : Nat :=
        if outputType == 3 && inPos < tx.vout.length then
          match execdata.outputHash with
          | some _ => 32
          | none =>
            match tx.vout[inPos]? with
            | some to_ => (serTxOut to_).length + 32
            | none => 0
        else 0
      let singleOutC : Nat :=
        if outputType == 3 && inPos < tx.vout.length then
          match execdata.outputHash with
          | some _ => 0
          | none =>
            match tx.vout[inPos]? with
            | some _ => 1
            | none => 0
        else 0
      let extB : Nat := if sv == .tapscript then 37 else 0
      tickSha256 (headerB + inputB + outB + 1 + annexB + singleOutB + extB) (1 + singleOutC)
      pure (signatureHashSchnorr execdata tx inPos hashType sv cache)
  | _ =>
    pure (signatureHashSchnorr execdata tx inPos hashType sv cache)

theorem signatureHashSchnorrCost_val_eq (execdata : ExecData) (tx : Tx) (inPos : Nat)
    (hashType : UInt8) (sv : SigVersion) (cache : PrecomputedTxData) (c : Cost) :
    (signatureHashSchnorrCost execdata tx inPos hashType sv cache c).1 =
      signatureHashSchnorr execdata tx inPos hashType sv cache := by
  unfold signatureHashSchnorrCost
  cases sv <;> simp only [Bind.bind, Pure.pure, tickSha256]
  · split <;> rfl
  · split <;> rfl

def isValidPubKeyHeader (pk : List UInt8) : Bool :=
  (pk.length == 33 && (pk.getD 0 0 == 0x02 || pk.getD 0 0 == 0x03)) ||
  (pk.length == 65 && (pk.getD 0 0 == 0x04 || pk.getD 0 0 == 0x06 || pk.getD 0 0 == 0x07))

theorem parsePubKey_none_of_invalid_header (pk : List UInt8) (h : isValidPubKeyHeader pk = false) :
    Secp256k1.parsePubKey pk = none := by
  unfold Secp256k1.parsePubKey
  unfold isValidPubKeyHeader at h
  simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff] at h
  rcases h with ⟨h33, h65⟩
  split
  · next hl33 =>
    rcases h33 with hne | hbad
    · rw [hl33] at hne; cases hne
    · have hb : (pk.getD 0 0 == 0x02 || pk.getD 0 0 == 0x03) = false := by
        rw [hbad.1, hbad.2]; rfl
      dsimp only
      rw [hb]
      rfl
  · split
    · next hl65 =>
      rcases h65 with hne | hbad
      · rw [hl65] at hne; cases hne
      · have hb : (pk.getD 0 0 == 0x04 || pk.getD 0 0 == 0x06 || pk.getD 0 0 == 0x07) = false := by
          rw [hbad.1.1, hbad.1.2, hbad.2]; rfl
        dsimp only
        rw [hb]
        rfl
    · rfl

theorem verifyECDSA_false_of_invalid_header (sig pk msg : List UInt8)
    (h : isValidPubKeyHeader pk = false) :
    Secp256k1.verifyECDSA sig pk msg = false := by
  unfold Secp256k1.verifyECDSA
  rw [parsePubKey_none_of_invalid_header pk h]

structure CostChecker where
  checkECDSA : List UInt8 → List UInt8 → List UInt8 → SigVersion → SigHashCache → CostM (Bool × SigHashCache)
  checkLowS : List UInt8 → CostM Bool
  checkSchnorr : List UInt8 → List UInt8 → SigVersion → ExecData → CostM (Except ScriptError ExecData)
  checkLockTime : Int → CostM Bool
  checkSequence : Int → CostM Bool
  verifyTaprootCommitment : List UInt8 → List UInt8 → List UInt8 → CostM Bool

def CostChecker.toChecker (cc : CostChecker) : Checker :=
  { checkECDSA := fun sig pk sc sv => (cc.checkECDSA sig pk sc sv SigHashCache.empty Cost.zero).1.1
    checkLowS := fun sig => (cc.checkLowS sig Cost.zero).1
    checkSchnorr := fun sig pk sv ed => (cc.checkSchnorr sig pk sv ed Cost.zero).1
    checkLockTime := fun lt => (cc.checkLockTime lt Cost.zero).1
    checkSequence := fun seq => (cc.checkSequence seq Cost.zero).1
    verifyTaprootCommitment := fun ctrl prog lh => (cc.verifyTaprootCommitment ctrl prog lh Cost.zero).1 }

def realCostChecker (tx : Tx) (nIn : Nat) (amount : Int64) (txdata : Option PrecomputedTxData) :
    CostChecker :=
  { checkECDSA := fun sig pk scriptCode sv shc =>
      if sig.isEmpty then pure (false, shc)
      else if sv == .witnessV0 && amount.toInt < 0 then pure (false, shc)
      else if !isValidPubKeyHeader pk then pure (false, shc)
      else do
        let htByte := sig.getLastD 0
        let sigNoHt := sig.dropLast
        let ht : Int32 := Int32.ofInt (htByte.toNat : Int)
        let (sh, shc') ← signatureHashCost scriptCode tx nIn ht amount sv txdata shc
        tickEcdsa 1
        pure (Secp256k1.verifyECDSA sigNoHt pk sh, shc')
    checkLowS := fun sigNoHt => do
      tick 1
      pure (Secp256k1.checkLowS sigNoHt)
    checkSchnorr := fun sig pk sv ed =>
      if pk.length != 32 then pure (.error .schnorrSig)
      else
        match parseSchnorrSig sig with
        | .badSize => pure (.error .schnorrSigSize)
        | .badHashType => pure (.error .schnorrSigHashType)
        | .ok sig64 ht =>
          match txdata with
          | none => pure (.error .ok)
          | some pre => do
            let shRes ← signatureHashSchnorrCost ed tx nIn ht sv pre
            match shRes with
            | none => pure (.error .schnorrSigHashType)
            | some (sh, ed') => do
              tickSchnorr 1
              if Secp256k1.verifySchnorr sig64 pk sh then pure (.ok ed')
              else pure (.error .schnorrSig)
    checkLockTime := fun lt => do
      tick 1
      pure (match tx.vin[nIn]? with
        | some ti => Timelock.checkLockTime tx.nLockTime ti.nSequence lt
        | none => false)
    checkSequence := fun seq => do
      tick 1
      pure (match tx.vin[nIn]? with
        | some ti => Timelock.checkSequence tx.version ti.nSequence seq
        | none => false)
    verifyTaprootCommitment := fun control program tapleafHash => do
      tickTapTweak 1
      pure (Secp256k1.verifyTaprootCommitment control program tapleafHash) }

def CostCheckerRefines (cc : CostChecker) (ch : Checker) (P : SigHashCache → Prop) (sv : SigVersion) : Prop :=
  (∀ sig c, (cc.checkLowS sig c).1 = ch.checkLowS sig) ∧
  (∀ lt c, (cc.checkLockTime lt c).1 = ch.checkLockTime lt) ∧
  (∀ seq c, (cc.checkSequence seq c).1 = ch.checkSequence seq) ∧
  (∀ ctrl prog lh c, (cc.verifyTaprootCommitment ctrl prog lh c).1 = ch.verifyTaprootCommitment ctrl prog lh) ∧
  (∀ sig pk sc shc c, P shc →
    (cc.checkECDSA sig pk sc sv shc c).1.1 = ch.checkECDSA sig pk sc sv ∧
    P (cc.checkECDSA sig pk sc sv shc c).1.2) ∧
  (∀ sig pk ed c, (cc.checkSchnorr sig pk sv ed c).1 = ch.checkSchnorr sig pk sv ed)

theorem realCostChecker_refines (tx : Tx) (nIn : Nat) (amount : Int64)
    (txdata : Option PrecomputedTxData) (sv : SigVersion) :
    CostCheckerRefines (realCostChecker tx nIn amount txdata)
      (realTransactionChecker tx nIn amount txdata)
      (fun shc => shc.Valid tx nIn amount sv txdata) sv := by
  refine ⟨fun sig c => by unfold realCostChecker realTransactionChecker transactionChecker; simp only [Bind.bind, Pure.pure, tick],
          fun lt c => by unfold realCostChecker realTransactionChecker transactionChecker; dsimp only [Bind.bind, Pure.pure, tick]; cases tx.vin[nIn]? <;> rfl,
          fun seq c => by unfold realCostChecker realTransactionChecker transactionChecker; dsimp only [Bind.bind, Pure.pure, tick]; cases tx.vin[nIn]? <;> rfl,
          fun ctrl prog lh c => by unfold realCostChecker realTransactionChecker transactionChecker; simp only [Bind.bind, Pure.pure, tickTapTweak], ?_, ?_⟩
  · intro sig pk sc shc c hv
    unfold realCostChecker realTransactionChecker transactionChecker
    dsimp only
    by_cases hemp : sig.isEmpty = true
    · simp [hemp, Pure.pure, hv]
    · have hempf : sig.isEmpty = false := Bool.eq_false_iff.mpr hemp
      simp only [hempf, Bool.false_eq_true, ↓reduceIte]
      by_cases hamt : (sv == .witnessV0 && decide (amount.toInt < 0)) = true
      · simp [hamt, Pure.pure, hv]
      · have hamtf : (sv == .witnessV0 && decide (amount.toInt < 0)) = false := Bool.eq_false_iff.mpr hamt
        simp only [hamtf, Bool.false_eq_true, ↓reduceIte]
        have hpkv : pubKeyHeaderValid pk = isValidPubKeyHeader pk := rfl
        rw [hpkv]
        cases hpk : isValidPubKeyHeader pk with
        | false =>
          simp only [Bool.not_false, ↓reduceIte, Pure.pure]
          exact ⟨trivial, hv⟩
        | true =>
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bind.bind, Pure.pure, tickEcdsa]
          have hval := signatureHashCost_val_eq sc tx nIn (Int32.ofInt (sig.getLastD 0).toNat) amount sv txdata shc c
          have heq := signatureHashCached_equiv sc tx nIn (Int32.ofInt (sig.getLastD 0).toNat) amount sv txdata shc hv
          rw [hval, heq.1]
          exact ⟨rfl, heq.2⟩
  · intro sig pk ed c
    unfold realCostChecker realTransactionChecker transactionChecker
    dsimp only
    split
    · rfl
    · cases parseSchnorrSig sig with
      | badSize => rfl
      | badHashType => rfl
      | ok sig64 ht =>
        cases txdata with
        | none => rfl
        | some pre =>
          simp only [Bind.bind, Pure.pure, tickSchnorr]
          have hval := signatureHashSchnorrCost_val_eq ed tx nIn ht sv pre c
          rw [hval]
          cases signatureHashSchnorr ed tx nIn ht sv pre with
          | none => rfl
          | some p =>
            rcases p with ⟨sh, ed'⟩
            dsimp only
            split <;> rfl

def checkSignatureEncodingCost (sig : List UInt8) (flags : VerifyFlags) (cc : CostChecker) :
    CostM (Except ScriptError Unit) := do
  if sig.isEmpty then pure (.ok ())
  else if (flags.derSig || flags.lowS || flags.strictEnc) && !isValidSignatureEncoding sig then
    pure (.error .sigDer)
  else if flags.lowS then do
    let okLowS ← cc.checkLowS sig.dropLast
    if !okLowS then pure (.error .sigHighS)
    else if flags.strictEnc && !isDefinedHashtypeSignature sig then pure (.error .sigHashType)
    else pure (.ok ())
  else if flags.strictEnc && !isDefinedHashtypeSignature sig then
    pure (.error .sigHashType)
  else
    pure (.ok ())

def evalChecksigPreTapscriptCost (sig pk codeSub : List UInt8) (flags : VerifyFlags)
    (cc : CostChecker) (sv : SigVersion) (shc : SigHashCache) :
    CostM (Except ScriptError (Bool × SigHashCache)) := do
  let scRes : Except ScriptError (List UInt8) ←
    if sv == .base then do
      tickFindAndDelete codeSub.length
      let (found, sc') := findAndDelete codeSub (scriptPush sig)
      if found > 0 && flags.constScriptCode then pure (.error .sigFindAndDelete)
      else pure (.ok sc')
    else pure (.ok codeSub)
  match scRes with
  | .error e => pure (.error e)
  | .ok scriptCode => do
    let seRes ← checkSignatureEncodingCost sig flags cc
    match seRes with
    | .error e => pure (.error e)
    | .ok () =>
      match checkPubKeyEncoding pk flags sv with
      | .error e => pure (.error e)
      | .ok () => do
        let (fSuccess, shc') ← cc.checkECDSA sig pk scriptCode sv shc
        if !fSuccess && flags.nullFail && !sig.isEmpty then
          pure (.error .sigNullFail)
        else
          pure (.ok (fSuccess, shc'))

def evalChecksigTapscriptCost (sig pk : List UInt8) (execdata : ExecData) (flags : VerifyFlags)
    (cc : CostChecker) : CostM (Except ScriptError (Bool × ExecData)) := do
  let success := !sig.isEmpty
  match tapscriptWeightStep sig execdata with
  | .error e => pure (.error e)
  | .ok execdata1 =>
    if pk.isEmpty then
      pure (.error .tapscriptEmptyPubkey)
    else if pk.length == 32 then
      if success then do
        let r ← cc.checkSchnorr sig pk .tapscript execdata1
        pure (tapscriptSchnorrResult r)
      else
        pure (.ok (false, execdata1))
    else
      if flags.discourageUpgradablePubKeyType then
        pure (.error .discourageUpgradablePubkeyType)
      else
        pure (.ok (success, execdata1))

def evalChecksigCost (sig pk codeSub : List UInt8) (execdata : ExecData) (flags : VerifyFlags)
    (cc : CostChecker) (sv : SigVersion) (shc : SigHashCache) :
    CostM (Except ScriptError (Bool × ExecData × SigHashCache)) :=
  match sv with
  | .tapscript => do
    let r ← evalChecksigTapscriptCost sig pk execdata flags cc
    match r with
    | .error e => pure (.error e)
    | .ok (b, ed') => pure (.ok (b, ed', shc))
  | _ => do
    let r ← evalChecksigPreTapscriptCost sig pk codeSub flags cc sv shc
    match r with
    | .error e => pure (.error e)
    | .ok (b, shc') => pure (.ok (b, execdata, shc'))

def findAndDeleteSigsCost (sigs : List (List UInt8)) (sc : List UInt8) (flags : VerifyFlags)
    (sv : SigVersion) : CostM (Except ScriptError (List UInt8)) :=
  match sigs with
  | [] => pure (.ok sc)
  | sig :: rest =>
    if sv == .base then do
      tickFindAndDelete sc.length
      let (found, sc') := findAndDelete sc (scriptPush sig)
      if found > 0 && flags.constScriptCode then pure (.error .sigFindAndDelete)
      else findAndDeleteSigsCost rest sc' flags sv
    else
      findAndDeleteSigsCost rest sc flags sv

def multisigLoopCost (sigs pks : List (List UInt8)) (scriptCode : List UInt8)
    (flags : VerifyFlags) (cc : CostChecker) (sv : SigVersion) (shc : SigHashCache) :
    CostM (Except ScriptError (Bool × SigHashCache)) :=
  match sigs with
  | [] => pure (.ok (true, shc))
  | sig :: restSigs =>
    if sigs.length > pks.length then pure (.ok (false, shc))
    else
      match pks with
      | [] => pure (.ok (false, shc))
      | pk :: restPks => do
        let seRes ← checkSignatureEncodingCost sig flags cc
        match seRes with
        | .error e => pure (.error e)
        | .ok () =>
          match checkPubKeyEncoding pk flags sv with
          | .error e => pure (.error e)
          | .ok () => do
            let (fOk, shc') ← cc.checkECDSA sig pk scriptCode sv shc
            if fOk then
              multisigLoopCost restSigs restPks scriptCode flags cc sv shc'
            else
              if sigs.length > restPks.length then pure (.ok (false, shc'))
              else multisigLoopCost (sig :: restSigs) restPks scriptCode flags cc sv shc'

def stackBytes (s : List (List UInt8)) : Nat :=
  s.foldl (fun acc x => acc + 24 + x.length) 0

def stateAlloc (st : EvalState) : Nat :=
  stackBytes st.stack + stackBytes st.altstack

def castToBoolScanBytes : List UInt8 → Nat
  | [] => 0
  | [_] => 1
  | b :: rest => if b != 0 then 1 else 1 + castToBoolScanBytes rest

theorem castToBoolScanBytes_le (x : List UInt8) : castToBoolScanBytes x ≤ x.length := by
  induction x with
  | nil => simp [castToBoolScanBytes]
  | cons b r ih =>
    cases r with
    | nil => simp [castToBoolScanBytes]
    | cons b2 r2 =>
      unfold castToBoolScanBytes
      split <;> simp at ih ⊢ <;> omega

def bytesCmpPrefix : List UInt8 → List UInt8 → Nat
  | [], _ => 0
  | _, [] => 0
  | a :: as, b :: bs => if a != b then 1 else 1 + bytesCmpPrefix as bs

theorem bytesCmpPrefix_le (x y : List UInt8) : bytesCmpPrefix x y ≤ min x.length y.length := by
  induction x generalizing y with
  | nil => simp [bytesCmpPrefix]
  | cons a as ih =>
    cases y with
    | nil => simp [bytesCmpPrefix]
    | cons b bs =>
      unfold bytesCmpPrefix
      have h := ih bs
      split <;> simp <;> omega

def bytesCmpLen (x y : List UInt8) : Nat :=
  if x.length != y.length then 0 else bytesCmpPrefix x y

theorem bytesCmpLen_le (x y : List UInt8) : bytesCmpLen x y ≤ min x.length y.length := by
  unfold bytesCmpLen
  split
  · exact Nat.zero_le _
  · exact bytesCmpPrefix_le x y

def opExtraSteps (st0 : EvalState) (op : UInt8) (pushData : List UInt8) (flags : VerifyFlags) : Nat :=
  if !st0.vfExec.allTrue then 0
  else if op ≤ 0x4e then pushData.length
  else
    match op.toNat with
    | 0x63 | 0x64 | 0x69 =>
      match st0.stack with
      | x :: _ => castToBoolScanBytes x
      | [] => 0
    | 0x6b =>
      match st0.stack with
      | x :: _ => x.length
      | [] => 0
    | 0x6c =>
      match st0.altstack with
      | x :: _ => x.length
      | [] => 0
    | 0x6e =>
      match st0.stack with
      | x2 :: x1 :: _ => x1.length + x2.length
      | _ => 0
    | 0x6f =>
      match st0.stack with
      | x3 :: x2 :: x1 :: _ => x1.length + x2.length + x3.length
      | _ => 0
    | 0x70 =>
      match st0.stack with
      | _ :: _ :: x2 :: x1 :: _ => x1.length + x2.length
      | _ => 0
    | 0x71 =>
      match st0.stack with
      | _ :: _ :: _ :: _ :: x2 :: x1 :: _ => x1.length + x2.length
      | _ => 0
    | 0x73 =>
      match st0.stack with
      | x :: _ => x.length + castToBoolScanBytes x
      | _ => 0
    | 0x76 =>
      match st0.stack with
      | x :: _ => x.length
      | _ => 0
    | 0x78 =>
      match st0.stack with
      | _ :: x1 :: _ => x1.length
      | _ => 0
    | 0x7d =>
      match st0.stack with
      | x2 :: _ :: _ => x2.length
      | _ => 0
    | 0x79 | 0x7a =>
      match st0.stack with
      | top :: r =>
        if r.isEmpty then 0
        else
          match ScriptNum.decode top flags.minimalData 4 with
          | none => 0
          | some v =>
            let idx := ScriptNum.getInt v
            if idx < 0 || idx ≥ r.length then 0
            else
              let k := idx.toNat
              k + (r.getD k []).length
      | [] => 0
    | 0x87 | 0x88 =>
      match st0.stack with
      | x2 :: x1 :: _ => bytesCmpLen x1 x2
      | _ => 0
    | _ => 0

def opHashWork (st0 : EvalState) (op : UInt8) : Nat × Nat × Nat :=
  if !st0.vfExec.allTrue then (0, 0, 0)
  else
    match st0.stack with
    | x :: _ =>
      let n := op.toNat
      if n == 0xa6 then (0, x.length, 0)
      else if n == 0xa7 then (0, 0, x.length)
      else if n == 0xa8 then (x.length, 0, 0)
      else if n == 0xa9 then (x.length, 32, 0)
      else if n == 0xaa then (x.length + 32, 0, 0)
      else (0, 0, 0)
    | [] => (0, 0, 0)

def opHashCalls (st0 : EvalState) (op : UInt8) : Nat × Nat × Nat :=
  if !st0.vfExec.allTrue then (0, 0, 0)
  else
    match st0.stack with
    | _ :: _ =>
      let n := op.toNat
      if n == 0xa6 then (0, 1, 0)
      else if n == 0xa7 then (0, 0, 1)
      else if n == 0xa8 then (1, 0, 0)
      else if n == 0xa9 then (1, 1, 0)
      else if n == 0xaa then (2, 0, 0)
      else (0, 0, 0)
    | [] => (0, 0, 0)

def evalOneOpCost (st : EvalState) (op : UInt8) (pushData rest : List UInt8)
    (flags : VerifyFlags) (cc : CostChecker) (sv : SigVersion) (shc : SigHashCache) :
    CostM (Except ScriptError (EvalState × SigHashCache)) := do
  tick 1
  if pushData.length > 520 then do
    free (stateAlloc st)
    pure (.error .pushSize)
  else
    match nextOpCount sv op st.nOpCount with
    | .error e => do
      free (stateAlloc st)
      pure (.error e)
    | .ok nOpCount' =>
      if isDisabledOpcode op then do
        free (stateAlloc st)
        pure (.error .disabledOpcode)
      else if op == 0xab && sv == .base && flags.constScriptCode then do
        free (stateAlloc st)
        pure (.error .opCodeSeparator)
      else
        let st0 := { st with nOpCount := nOpCount' }
        let fExec := st0.vfExec.allTrue
        let n := op.toNat
        let bodyRes : Except ScriptError (EvalState × SigHashCache) ←
          if fExec && (n == 0xac || n == 0xad) then
            match st0.stack with
            | pk :: sig :: r => do
              let rcs ← evalChecksigCost sig pk st0.pbegincodehash st0.execdata flags cc sv shc
              match rcs with
              | .error e => pure (.error e)
              | .ok (okSig, execdata', shc') =>
                if n == 0xad then
                  if okSig then pure (.ok ({ st0 with stack := r, execdata := execdata' }, shc'))
                  else pure (.error .checkSigVerify)
                else
                  pure (.ok ({ st0 with stack := (if okSig then vchTrue else vchFalse) :: r, execdata := execdata' }, shc'))
            | _ => pure (.error .invalidStackOperation)
          else if fExec && n == 0xba then
            if sv == .base || sv == .witnessV0 then pure (.error .badOpcode)
            else
              match st0.stack with
              | pk :: numBytes :: sig :: r =>
                match ScriptNum.decode numBytes flags.minimalData 4 with
                | none => pure (.error .scriptNum)
                | some num => do
                  let rcs ← evalChecksigCost sig pk st0.pbegincodehash st0.execdata flags cc sv shc
                  match rcs with
                  | .error e => pure (.error e)
                  | .ok (okSig, execdata', shc') =>
                    let out := serialize (num + (if okSig then 1 else 0))
                    pure (.ok ({ st0 with stack := out :: r, execdata := execdata' }, shc'))
              | _ => pure (.error .invalidStackOperation)
          else if fExec && (n == 0xae || n == 0xaf) then
            if sv == .tapscript then pure (.error .tapscriptCheckMultisig)
            else
              match st0.stack with
              | [] => pure (.error .invalidStackOperation)
              | nKeysBytes :: r1 =>
                match ScriptNum.decode nKeysBytes flags.minimalData 4 with
                | none => pure (.error .scriptNum)
                | some nkInt =>
                  if nkInt < 0 || nkInt > 20 then pure (.error .pubkeyCount)
                  else
                    let nkNat := (ScriptNum.getInt nkInt).toNat
                    let nOpCount'' := st0.nOpCount + nkNat
                    if nOpCount'' > 201 then pure (.error .opCount)
                    else if r1.length < nkNat then pure (.error .invalidStackOperation)
                    else
                      let pks := r1.take nkNat
                      let afterPks := r1.drop nkNat
                      match afterPks with
                      | [] => pure (.error .invalidStackOperation)
                      | nSigsBytes :: r2 =>
                        match ScriptNum.decode nSigsBytes flags.minimalData 4 with
                        | none => pure (.error .scriptNum)
                        | some nsInt =>
                          if nsInt < 0 || nsInt > nkInt then pure (.error .sigCount)
                          else
                            let nsNat := (ScriptNum.getInt nsInt).toNat
                            if r2.length < nsNat + 1 then pure (.error .invalidStackOperation)
                            else
                              let sigs := r2.take nsNat
                              let afterSigs := r2.drop nsNat
                              let scRes ← findAndDeleteSigsCost sigs st0.pbegincodehash flags sv
                              match scRes with
                              | .error e => pure (.error e)
                              | .ok scriptCode => do
                                let msRes ← multisigLoopCost sigs pks scriptCode flags cc sv shc
                                match msRes with
                                | .error e => pure (.error e)
                                | .ok (fSuccess, shc') =>
                                  if !fSuccess && flags.nullFail && sigs.any (fun s => !s.isEmpty) then
                                    pure (.error .sigNullFail)
                                  else
                                    match afterSigs with
                                    | [] => pure (.error .invalidStackOperation)
                                    | dummy :: finalRest =>
                                      if flags.nullDummy && !dummy.isEmpty then pure (.error .sigNullDummy)
                                      else if n == 0xaf then
                                        if fSuccess then pure (.ok ({ st0 with stack := finalRest, nOpCount := nOpCount'' }, shc'))
                                        else pure (.error .checkMultisigVerify)
                                      else
                                        pure (.ok ({ st0 with stack := (if fSuccess then vchTrue else vchFalse) :: finalRest, nOpCount := nOpCount'' }, shc'))
          else if fExec && n == 0xb1 then
            if !flags.checkLockTimeVerify then pure (.ok (st0, shc))
            else
              match st0.stack with
              | [] => pure (.error .invalidStackOperation)
              | top :: _ =>
                match ScriptNum.decode top flags.minimalData 5 with
                | none => pure (.error .scriptNum)
                | some nLockTime =>
                  if nLockTime < 0 then pure (.error .negativeLocktime)
                  else do
                    let okLt ← cc.checkLockTime nLockTime
                    if !okLt then pure (.error .unsatisfiedLocktime)
                    else pure (.ok (st0, shc))
          else if fExec && n == 0xb2 then
            if !flags.checkSequenceVerify then pure (.ok (st0, shc))
            else
              match st0.stack with
              | [] => pure (.error .invalidStackOperation)
              | top :: _ =>
                match ScriptNum.decode top flags.minimalData 5 with
                | none => pure (.error .scriptNum)
                | some nSequence =>
                  if nSequence < 0 then pure (.error .negativeLocktime)
                  else if Timelock.maskInt64 nSequence Timelock.SEQUENCE_LOCKTIME_DISABLE_FLAG.toNat != 0 then
                    pure (.ok (st0, shc))
                  else do
                    let okSeq ← cc.checkSequence nSequence
                    if !okSeq then pure (.error .unsatisfiedLocktime)
                    else pure (.ok (st0, shc))
          else do
            tickStackCopy (opExtraSteps st0 op pushData flags)
            let hw := opHashWork st0 op
            let hc := opHashCalls st0 op
            tickSha256 hw.1 hc.1
            tickRipemd160 hw.2.1 hc.2.1
            tickSha1 hw.2.2 hc.2.2
            match evalOneOpBody st0 op pushData rest flags cc.toChecker sv with
            | .error e => pure (.error e)
            | .ok st1 => pure (.ok (st1, shc))
        match bodyRes with
        | .error e => do
          free (stateAlloc st)
          pure (.error e)
        | .ok (st1, shc') => do
          adjustAlloc (stateAlloc st) (stateAlloc st1)
          if st1.stack.length + st1.altstack.length > 1000 then do
            free (stateAlloc st1)
            pure (.error .stackSize)
          else
            pure (.ok ({ st1 with opcodePos := st1.opcodePos + 1 }, shc'))

def evalScriptLoopCost (rem : List UInt8) (st : EvalState) (flags : VerifyFlags)
    (cc : CostChecker) (sv : SigVersion) (shc : SigHashCache) :
    CostM (Except ScriptError (EvalState × SigHashCache)) :=
  if rem.isEmpty then pure (.ok (st, shc))
  else
    match h : getScriptOp rem with
    | .err _ => do
      free (stateAlloc st)
      pure (.error .badOpcode)
    | .ok op pushData rest =>
      have _ := getScriptOp_rest_lt h
      do
        let r ← evalOneOpCost st op pushData rest flags cc sv shc
        match r with
        | .error e => pure (.error e)
        | .ok (st', shc') => evalScriptLoopCost rest st' flags cc sv shc'
termination_by rem.length

def evalScriptCost (stack : List (List UInt8)) (script : List UInt8) (flags : VerifyFlags)
    (cc : CostChecker) (sv : SigVersion) (execdata : ExecData) (shc : SigHashCache) :
    CostM (Except ScriptError (List (List UInt8) × ExecData × SigHashCache)) := do
  if (sv == .base || sv == .witnessV0) && script.length > 10000 then
    pure (.error .scriptSize)
  else
    alloc (stackBytes stack)
    let ed0 := { execdata with codeseparatorPos := 0xffffffff, codeseparatorPosInit := true }
    let st0 : EvalState :=
      { stack := stack
        altstack := []
        vfExec := ⟨0, none⟩
        pbegincodehash := script
        nOpCount := 0
        opcodePos := 0
        execdata := ed0 }
    let r ← evalScriptLoopCost script st0 flags cc sv shc
    match r with
    | .error e => pure (.error e)
    | .ok (stEnd, shc') => do
      free (stateAlloc stEnd)
      if !stEnd.vfExec.empty then pure (.error .unbalancedConditional)
      else pure (.ok (stEnd.stack, stEnd.execdata, shc'))

def executeWitnessScriptCost (stack : List (List UInt8)) (execScript : List UInt8)
    (flags : VerifyFlags) (sv : SigVersion) (cc : CostChecker) (execdata : ExecData) :
    CostM (Except ScriptError Unit) := do
  if sv == .tapscript then
    match scanOpSuccessAux execScript with
    | none => withTempAlloc (stackBytes stack) (pure (.error .badOpcode))
    | some true =>
      if flags.discourageOpSuccess then withTempAlloc (stackBytes stack) (pure (.error .discourageOpSuccess))
      else withTempAlloc (stackBytes stack) (pure (.ok ()))
    | some false =>
      if stack.length > 1000 then withTempAlloc (stackBytes stack) (pure (.error .stackSize))
      else if stack.any (fun elem => elem.length > 520) then withTempAlloc (stackBytes stack) (pure (.error .pushSize))
      else do
        let r ← evalScriptCost stack execScript flags cc sv execdata SigHashCache.empty
        match r with
        | .error e => pure (.error e)
        | .ok (stack', _, _) =>
          if stack'.length != 1 then pure (.error .cleanStack)
          else
            match stack' with
            | [top] => if !castToBool top then pure (.error .evalFalse) else pure (.ok ())
            | _ => pure (.error .cleanStack)
  else
    if stack.any (fun elem => elem.length > 520) then withTempAlloc (stackBytes stack) (pure (.error .pushSize))
    else do
      let r ← evalScriptCost stack execScript flags cc sv execdata SigHashCache.empty
      match r with
      | .error e => pure (.error e)
      | .ok (stack', _, _) =>
        if stack'.length != 1 then pure (.error .cleanStack)
        else
          match stack' with
          | [top] => if !castToBool top then pure (.error .evalFalse) else pure (.ok ())
          | _ => pure (.error .cleanStack)

def verifyWitnessProgramCost (witness : List (List UInt8)) (witVer : Nat) (program : List UInt8)
    (flags : VerifyFlags) (cc : CostChecker) (isP2sh : Bool) : CostM (Except ScriptError Unit) :=
  let stack := witness.reverse
  let execdata : ExecData := {}
  if witVer == 0 then
    if program.length == 32 then
      match stack with
      | [] => pure (.error .witnessProgramWitnessEmpty)
      | execScript :: restStack => do
        tickSha256 execScript.length 1
        if sha256 execScript != program then
          withTempAlloc (stackBytes stack) (pure (.error .witnessProgramMismatch))
        else
          withTempAlloc (24 + execScript.length)
            (executeWitnessScriptCost restStack execScript flags .witnessV0 cc execdata)
    else if program.length == 20 then
      if stack.length != 2 then
        withTempAlloc (stackBytes stack) (pure (.error .witnessProgramMismatch))
      else
        let execScript := [0x76, 0xa9, 0x14] ++ program ++ [0x88, 0xac]
        executeWitnessScriptCost stack execScript flags .witnessV0 cc execdata
    else
      pure (.error .witnessProgramWrongLength)
  else if witVer == 1 && program.length == 32 && !isP2sh then
    if !flags.taproot then withTempAlloc (stackBytes stack) (pure (.ok ()))
    else if stack.isEmpty then pure (.error .witnessProgramWitnessEmpty)
    else do
      let (stack1, execdata1) ←
        match stack with
        | annex :: b :: rest =>
          if !annex.isEmpty && annex.getD 0 0 == 0x50 then do
            tickSha256 (serBytes annex).length 1
            pure (b :: rest, { execdata with annexInit := true, annexPresent := true, annexHash := sha256 (serBytes annex) })
          else
            pure (stack, { execdata with annexInit := true, annexPresent := false })
        | _ => pure (stack, { execdata with annexInit := true, annexPresent := false })
      match stack1 with
      | [sig] =>
        withTempAlloc (stackBytes stack) do
          let r ← cc.checkSchnorr sig program .taproot execdata1
          match r with
          | .ok _ => pure (.ok ())
          | .error e => pure (.error e)
      | control :: script :: restStack =>
        if control.length < 33 || control.length > 33 + 32 * 128 || (control.length - 33) % 32 != 0 then
          withTempAlloc (stackBytes stack) (pure (.error .taprootWrongControlSize))
        else do
          let leafVer := control.getD 0 0 &&& 0xfe
          tickSha256 (64 + 1 + (serBytes script).length) 1
          let pathLen := (control.length - 33) / 32
          tickSha256 (pathLen * (64 + 64)) pathLen
          tickSha256 128 1
          let tapleafHash := computeTapleafHash leafVer script
          let tapOk ← cc.verifyTaprootCommitment control program tapleafHash
          if !tapOk then
            withTempAlloc (stackBytes stack) (pure (.error .witnessProgramMismatch))
          else
            let execdata2 := { execdata1 with tapleafHashInit := true, tapleafHash := tapleafHash }
            if leafVer == 0xc0 then
              let execdata3 :=
                { execdata2 with
                  validationWeightLeftInit := true
                  validationWeightLeft := (witnessSerializeSize witness : Int) + 50 }
              withTempAlloc (24 + control.length + 24 + script.length)
                (executeWitnessScriptCost restStack script flags .tapscript cc execdata3)
            else if flags.discourageUpgradableTaprootVersion then
              withTempAlloc (stackBytes stack) (pure (.error .discourageUpgradableTaprootVersion))
            else
              withTempAlloc (stackBytes stack) (pure (.ok ()))
      | [] => pure (.error .witnessProgramWitnessEmpty)
  else if !isP2sh && isPayToAnchor witVer program then
    pure (.ok ())
  else
    if flags.discourageUpgradableWitnessProgram then
      pure (.error .discourageUpgradableWitnessProgram)
    else
      pure (.ok ())

def verifyWitnessStep1Cost (scriptSig scriptPubKey : List UInt8) (witness : List (List UInt8))
    (stack1 : List (List UInt8)) (flags : VerifyFlags) (cc : CostChecker) :
    CostM (Except ScriptError (Bool × List (List UInt8))) :=
  if flags.witness then
    match isWitnessProgram scriptPubKey with
    | some (wv, wp) =>
      if !scriptSig.isEmpty then pure (.error .witnessMalleated)
      else do
        let rw ← verifyWitnessProgramCost witness wv wp flags cc false
        match rw with
        | .error e => pure (.error e)
        | .ok () => pure (.ok (true, stack1.take 1))
    | none => pure (.ok (false, stack1))
  else pure (.ok (false, stack1))

def verifyWitnessStep2Cost (scriptSig scriptPubKey : List UInt8) (witness : List (List UInt8))
    (stackCopy stack2 : List (List UInt8)) (hadWitness1 : Bool) (flags : VerifyFlags)
    (cc : CostChecker) (shc1 : SigHashCache) :
    CostM (Except ScriptError (Bool × List (List UInt8))) :=
  if flags.p2sh && isPayToScriptHash scriptPubKey then
    if !isPushOnly scriptSig then pure (.error .sigPushOnly)
    else
      match stackCopy with
      | [] => pure (.error .evalFalse)
      | pubKey2 :: restCopy => do
        let r2 ← withTempAlloc (stackBytes stack2 + 24 + pubKey2.length)
          (evalScriptCost restCopy pubKey2 flags cc .base {} shc1)
        match r2 with
        | .error e => pure (.error e)
        | .ok (stackP2sh, _, _) =>
          match stackP2sh with
          | [] => pure (.error .evalFalse)
          | top2 :: _ =>
            if !castToBool top2 then pure (.error .evalFalse)
            else if flags.witness then
              match isWitnessProgram pubKey2 with
              | some (wv, wp) =>
                if scriptSig != scriptPush pubKey2 then pure (.error .witnessMalleatedP2SH)
                else do
                  let rw2 ← verifyWitnessProgramCost witness wv wp flags cc true
                  match rw2 with
                  | .error e => pure (.error e)
                  | .ok () => pure (.ok (true, stackP2sh.take 1))
              | none => pure (.ok (hadWitness1, stackP2sh))
            else pure (.ok (hadWitness1, stackP2sh))
  else pure (.ok (hadWitness1, stack2))

def verifyScriptCost (scriptSig scriptPubKey : List UInt8) (witness : List (List UInt8))
    (flags : VerifyFlags) (cc : CostChecker) : CostM (Except ScriptError Unit) := do
  if flags.sigPushOnly && !isPushOnly scriptSig then
    pure (.error .sigPushOnly)
  else
    let r0 ← evalScriptCost [] scriptSig flags cc .base {} SigHashCache.empty
    match r0 with
    | .error e => pure (.error e)
    | .ok (stack0, _, shc0) =>
      let stackCopy := stack0
      let copyBytes := if flags.p2sh then stackBytes stack0 else 0
      let r1 ← withTempAlloc copyBytes (evalScriptCost stack0 scriptPubKey flags cc .base {} shc0)
      match r1 with
      | .error e => pure (.error e)
      | .ok (stack1, _, shc1) =>
        match stack1 with
        | [] => pure (.error .evalFalse)
        | top :: _ =>
          if !castToBool top then pure (.error .evalFalse)
          else do
            let w1Res ← verifyWitnessStep1Cost scriptSig scriptPubKey witness stack1 flags cc
            match w1Res with
            | .error e => pure (.error e)
            | .ok (hadWitness1, stack2) => do
              let w2Res ← verifyWitnessStep2Cost scriptSig scriptPubKey witness stackCopy stack2 hadWitness1 flags cc shc1
              match w2Res with
              | .error e => pure (.error e)
              | .ok (hadWitness2, stack3) =>
                if flags.cleanStack && stack3.length != 1 then
                  pure (.error .cleanStack)
                else if flags.witness && !hadWitness2 && !witness.isEmpty then
                  pure (.error .witnessUnexpected)
                else
                  pure (.ok ())

def verifyScriptRealCost (tx : Tx) (nIn : Nat) (amount : Int64) (txdata : Option PrecomputedTxData)
    (scriptSig scriptPubKey : List UInt8) (witness : List (List UInt8)) (flags : VerifyFlags) :
    CostM (Except ScriptError Unit) :=
  verifyScriptCost scriptSig scriptPubKey witness flags (realCostChecker tx nIn amount txdata)

def verifyTxInputsCost (tx : Tx) (spent : List TxOut) (pre : PrecomputedTxData)
    (flags : VerifyFlags) (idx : Nat) : List (TxIn × TxOut) → CostM (Except ScriptError Unit)
  | [] => pure (.ok ())
  | (ti, so) :: rest => do
    let r ← verifyScriptRealCost tx idx so.nValue (some pre) ti.scriptSig so.scriptPubKey ti.scriptWitness flags
    match r with
    | .error e => pure (.error e)
    | .ok () => verifyTxInputsCost tx spent pre flags (idx + 1) rest

def verifyTxCost (tx : Tx) (spent : List TxOut) (flags : VerifyFlags) :
    CostM (Except ScriptError Unit) := do
  let pre ← precomputeTxDataCost tx spent false
  verifyTxInputsCost tx spent pre flags 0 (tx.vin.zip spent)

def verifyTxDoubleCost (tx : Tx) (spent : List TxOut) (policyFlags consensusFlags : VerifyFlags) :
    CostM (Except ScriptError Unit) := do
  let _ ← verifyTxCost tx spent policyFlags
  verifyTxCost tx spent consensusFlags

def verifyBlockCost (txs : List (Tx × List TxOut)) (flags : VerifyFlags) :
    CostM (Except ScriptError Unit) :=
  match txs with
  | [] => pure (.ok ())
  | (tx, spent) :: rest => do
    let r ← verifyTxCost tx spent flags
    match r with
    | .error e => pure (.error e)
    | .ok () => verifyBlockCost rest flags

theorem evalScriptLoopCost_nil (st : EvalState) (flags : VerifyFlags) (cc : CostChecker)
    (sv : SigVersion) (shc : SigHashCache) (c : Cost) :
    (evalScriptLoopCost [] st flags cc sv shc c).1 = .ok (st, shc) := by
  unfold evalScriptLoopCost; rfl

theorem evalScriptLoopCost_err {rem rest : List UInt8} {st : EvalState}
    {flags : VerifyFlags} {cc : CostChecker} {sv : SigVersion} {shc : SigHashCache}
    (hne : rem.isEmpty = false) (hgop : getScriptOp rem = .err rest) :
    evalScriptLoopCost rem st flags cc sv shc = (do free (stateAlloc st); pure (.error .badOpcode)) := by
  conv => lhs; unfold evalScriptLoopCost
  simp only [hne, Bool.false_eq_true, ↓reduceIte]
  split
  · rfl
  · next op pd r h => rw [hgop] at h; cases h

theorem evalScriptLoopCost_ok_op {rem : List UInt8} {op : UInt8} {pushData rest : List UInt8}
    {st : EvalState} {flags : VerifyFlags} {cc : CostChecker} {sv : SigVersion}
    {shc : SigHashCache}
    (hne : rem.isEmpty = false) (hgop : getScriptOp rem = .ok op pushData rest) :
    evalScriptLoopCost rem st flags cc sv shc =
      (do
        let r ← evalOneOpCost st op pushData rest flags cc sv shc
        match r with
        | .error e => pure (.error e)
        | .ok (st', shc') => evalScriptLoopCost rest st' flags cc sv shc') := by
  conv => lhs; unfold evalScriptLoopCost
  simp only [hne, Bool.false_eq_true, ↓reduceIte]
  split
  · next r h => rw [hgop] at h; cases h
  · next op' pd' rest' h =>
    rw [hgop] at h
    injection h with ho hd hr
    subst ho hd hr
    rfl

end ScriptCost
