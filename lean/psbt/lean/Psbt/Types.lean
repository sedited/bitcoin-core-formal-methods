import Common.Bytes
import Common.CompactSize
import Common.Sha256
import ConsensusSer.Types
import ConsensusSer.TxSer

namespace Psbt

open Bytes
open ConsensusSer

def PSBT_MAGIC_BYTES : List UInt8 := [0x70, 0x73, 0x62, 0x74, 0xff]
def PSBT_SEPARATOR : UInt8 := 0x00
def PSBT_HIGHEST_VERSION : UInt32 := 2
def LOCKTIME_THRESHOLD : UInt32 := 500000000
def SEQUENCE_FINAL : UInt32 := 0xffffffff
def MAX_MONEY : Int := 21000000 * 100000000
def MAX_SCRIPT_SIZE : Nat := 10000
def DEFAULT_BYTES_PER_SIGOP : Nat := 20

def SIGHASH_DEFAULT : Int := 0
def SIGHASH_ALL : Int := 1

def PSBT_GLOBAL_UNSIGNED_TX : UInt64 := 0x00
def PSBT_GLOBAL_XPUB : UInt64 := 0x01
def PSBT_GLOBAL_TX_VERSION : UInt64 := 0x02
def PSBT_GLOBAL_FALLBACK_LOCKTIME : UInt64 := 0x03
def PSBT_GLOBAL_INPUT_COUNT : UInt64 := 0x04
def PSBT_GLOBAL_OUTPUT_COUNT : UInt64 := 0x05
def PSBT_GLOBAL_TX_MODIFIABLE : UInt64 := 0x06
def PSBT_GLOBAL_VERSION : UInt64 := 0xFB
def PSBT_GLOBAL_PROPRIETARY : UInt64 := 0xFC

def PSBT_IN_NON_WITNESS_UTXO : UInt64 := 0x00
def PSBT_IN_WITNESS_UTXO : UInt64 := 0x01
def PSBT_IN_PARTIAL_SIG : UInt64 := 0x02
def PSBT_IN_SIGHASH : UInt64 := 0x03
def PSBT_IN_REDEEMSCRIPT : UInt64 := 0x04
def PSBT_IN_WITNESSSCRIPT : UInt64 := 0x05
def PSBT_IN_BIP32_DERIVATION : UInt64 := 0x06
def PSBT_IN_SCRIPTSIG : UInt64 := 0x07
def PSBT_IN_SCRIPTWITNESS : UInt64 := 0x08
def PSBT_IN_RIPEMD160 : UInt64 := 0x0A
def PSBT_IN_SHA256 : UInt64 := 0x0B
def PSBT_IN_HASH160 : UInt64 := 0x0C
def PSBT_IN_HASH256 : UInt64 := 0x0D
def PSBT_IN_PREVIOUS_TXID : UInt64 := 0x0E
def PSBT_IN_OUTPUT_INDEX : UInt64 := 0x0F
def PSBT_IN_SEQUENCE : UInt64 := 0x10
def PSBT_IN_REQUIRED_TIME_LOCKTIME : UInt64 := 0x11
def PSBT_IN_REQUIRED_HEIGHT_LOCKTIME : UInt64 := 0x12
def PSBT_IN_TAP_KEY_SIG : UInt64 := 0x13
def PSBT_IN_TAP_SCRIPT_SIG : UInt64 := 0x14
def PSBT_IN_TAP_LEAF_SCRIPT : UInt64 := 0x15
def PSBT_IN_TAP_BIP32_DERIVATION : UInt64 := 0x16
def PSBT_IN_TAP_INTERNAL_KEY : UInt64 := 0x17
def PSBT_IN_TAP_MERKLE_ROOT : UInt64 := 0x18
def PSBT_IN_PROPRIETARY : UInt64 := 0xFC

def PSBT_OUT_REDEEMSCRIPT : UInt64 := 0x00
def PSBT_OUT_WITNESSSCRIPT : UInt64 := 0x01
def PSBT_OUT_BIP32_DERIVATION : UInt64 := 0x02
def PSBT_OUT_AMOUNT : UInt64 := 0x03
def PSBT_OUT_SCRIPT : UInt64 := 0x04
def PSBT_OUT_TAP_INTERNAL_KEY : UInt64 := 0x05
def PSBT_OUT_TAP_TREE : UInt64 := 0x06
def PSBT_OUT_TAP_BIP32_DERIVATION : UInt64 := 0x07
def PSBT_OUT_PROPRIETARY : UInt64 := 0xFC

def isAllZeros (bs : List UInt8) : Bool :=
  bs.all (fun b => b == 0)

abbrev zeroHash32 : List UInt8 := Bytes.zero32

def txOutNull : TxOut := { nValue := -1, scriptPubKey := [] }

def txOutIsNull (o : TxOut) : Bool := o.nValue == -1

def txidOf (tx : Transaction) : List UInt8 :=
  Sha256.hash256 (ConsensusSer.serializeTransaction tx false)

abbrev KVEntry := List UInt8 × List UInt8
abbrev KVMap := List KVEntry

def kvLookup (m : KVMap) (k : List UInt8) : Option (List UInt8) :=
  match m with
  | [] => none
  | (k', v) :: rest => if k == k' then some v else kvLookup rest k

def kvInsert (m : KVMap) (k v : List UInt8) : KVMap :=
  match m with
  | [] => [(k, v)]
  | (k', v') :: rest =>
    if k == k' then (k', v') :: rest
    else if lexLt k k' then (k, v) :: (k', v') :: rest
    else (k', v') :: kvInsert rest k v

def kvMerge (a b : KVMap) : KVMap :=
  b.foldl (fun acc e => kvInsert acc e.1 e.2) a

def kvSorted : KVMap → Prop
  | [] => True
  | [_] => True
  | (k1, _) :: (k2, v2) :: rest => lexLt k1 k2 = true ∧ kvSorted ((k2, v2) :: rest)

def kvNoConflict (a b : KVMap) : Prop :=
  ∀ k v1 v2, kvLookup a k = some v1 → kvLookup b k = some v2 → v1 = v2

theorem lexLt_irrefl (a : List UInt8) : lexLt a a = false := by
  induction a with
  | nil => rfl
  | cons x xs ih =>
    simp only [lexLt]
    have h1 : ¬ (x < x) := Nat.lt_irrefl _
    simp [h1, ih]

theorem lexLt_asym {a b : List UInt8} (h : lexLt a b = true) : lexLt b a = false := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => simp [lexLt] at h
    | cons _ _ => rfl
  | cons x xs ih =>
    cases b with
    | nil => simp [lexLt] at h
    | cons y ys =>
      simp only [lexLt] at h ⊢
      by_cases hlt : x < y
      · have hgt : ¬ (y < x) := fun h' => Nat.lt_asymm hlt h'
        have hgt2 : y > x := hlt
        simp [hgt, hgt2]
      · simp only [hlt, ↓reduceIte] at h
        by_cases hgt : x > y
        · simp [hgt] at h
        · simp only [hgt, ↓reduceIte] at h
          have hyx : ¬ (y < x) := hgt
          have hxy : ¬ (y > x) := hlt
          simp [hyx, hxy, ih h]

theorem lexLt_total (a b : List UInt8) : a = b ∨ lexLt a b = true ∨ lexLt b a = true := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => exact Or.inl rfl
    | cons _ _ => exact Or.inr (Or.inl rfl)
  | cons x xs ih =>
    cases b with
    | nil => exact Or.inr (Or.inr rfl)
    | cons y ys =>
      by_cases hlt : x < y
      · exact Or.inr (Or.inl (by simp [lexLt, hlt]))
      · by_cases hgt : y < x
        · exact Or.inr (Or.inr (by simp [lexLt, hgt]))
        · have heq : x = y := by
            apply UInt8.toNat_inj.mp
            have h1 : ¬ (x.toNat < y.toNat) := hlt
            have h2 : ¬ (y.toNat < x.toNat) := hgt
            omega
          subst heq
          rcases ih ys with rfl | h1 | h2
          · exact Or.inl rfl
          · exact Or.inr (Or.inl (by simp [lexLt, h1]))
          · exact Or.inr (Or.inr (by simp [lexLt, h2]))

theorem lexLt_trans {a b c : List UInt8} (hab : lexLt a b = true) (hbc : lexLt b c = true) :
    lexLt a c = true := by
  induction a generalizing b c with
  | nil =>
    cases b with
    | nil => simp [lexLt] at hab
    | cons _ _ =>
      cases c with
      | nil => simp [lexLt] at hbc
      | cons _ _ => rfl
  | cons x xs ih =>
    cases b with
    | nil => simp [lexLt] at hab
    | cons y ys =>
      cases c with
      | nil => simp [lexLt] at hbc
      | cons z zs =>
        simp only [lexLt] at hab hbc ⊢
        by_cases hxy : x < y
        · by_cases hyz : y < z
          · have hxz : x < z := Nat.lt_trans hxy hyz
            simp [hxz]
          · simp only [hyz, ↓reduceIte] at hbc
            by_cases hzy : y > z
            · simp [hzy] at hbc
            · have heq : y = z := UInt8.toNat_inj.mp (by
                have h1 : ¬ (y.toNat < z.toNat) := hyz
                have h2 : ¬ (z.toNat < y.toNat) := hzy
                omega)
              subst heq
              simp [hxy]
        · simp only [hxy, ↓reduceIte] at hab
          by_cases hyx : x > y
          · simp [hyx] at hab
          · simp only [hyx, ↓reduceIte] at hab
            have heq : x = y := UInt8.toNat_inj.mp (by
              have h1 : ¬ (x.toNat < y.toNat) := hxy
              have h2 : ¬ (y.toNat < x.toNat) := hyx
              omega)
            subst heq
            by_cases hyz : x < z
            · simp [hyz]
            · simp only [hyz, ↓reduceIte] at hbc ⊢
              by_cases hzy : x > z
              · simp [hzy] at hbc
              · simp only [hzy, ↓reduceIte] at hbc ⊢
                exact ih hab hbc

theorem kvLookup_lt_none {m : KVMap} {k : List UInt8}
    (hs : kvSorted m) (hlt : ∀ e ∈ m, lexLt k e.1 = true) :
    kvLookup m k = none := by
  cases m with
  | nil => rfl
  | cons e rest =>
    rcases e with ⟨k', v'⟩
    have hke : lexLt k k' = true := hlt (k', v') (List.mem_cons_self ..)
    have hne : (k == k') = false := by
      cases h : (k == k')
      · rfl
      · exfalso
        have heq : k = k' := beq_iff_eq.mp h
        subst heq
        rw [lexLt_irrefl] at hke
        cases hke
    simp only [kvLookup, hne, Bool.false_eq_true, ↓reduceIte]
    have hs' : kvSorted rest := by
      cases rest with
      | nil => trivial
      | cons e2 r2 => exact hs.2
    exact kvLookup_lt_none hs' (fun x hx => hlt x (List.mem_cons_of_mem _ hx))

theorem kvSorted_head_lt {k v} {rest : KVMap} (hs : kvSorted ((k, v) :: rest)) :
    ∀ e ∈ rest, lexLt k e.1 = true := by
  induction rest generalizing k v with
  | nil => intro e he; cases he
  | cons e2 r2 ih =>
    rcases e2 with ⟨k2, v2⟩
    intro e he
    rcases List.mem_cons.mp he with rfl | hr
    · exact hs.1
    · exact lexLt_trans hs.1 (ih hs.2 e hr)

theorem kvSorted_tail {e : KVEntry} {rest : KVMap} (hs : kvSorted (e :: rest)) :
    kvSorted rest := by
  cases rest with
  | nil => trivial
  | cons e2 r2 => exact hs.2

theorem kvInsert_sorted {m : KVMap} (hs : kvSorted m) (k v : List UInt8) :
    kvSorted (kvInsert m k v) := by
  induction m with
  | nil => trivial
  | cons e rest ih =>
    rcases e with ⟨k', v'⟩
    simp only [kvInsert]
    split
    · exact hs
    · split
      · next hne hlt => exact ⟨hlt, hs⟩
      · next hne hnotlt =>
        have hgt : lexLt k' k = true := by
          rcases lexLt_total k k' with rfl | h1 | h2
          · simp at hne
          · exact absurd h1 hnotlt
          · exact h2
        have hsr : kvSorted (kvInsert rest k v) := ih (kvSorted_tail hs)
        cases rest with
        | nil => exact ⟨hgt, trivial⟩
        | cons e2 r2 =>
          rcases e2 with ⟨k2, v2⟩
          simp only [kvInsert] at hsr ⊢
          by_cases hkk2 : (k == k2) = true
          · simp only [hkk2, ↓reduceIte] at hsr ⊢
            exact ⟨hs.1, hsr⟩
          · simp only [hkk2, Bool.false_eq_true, ↓reduceIte] at hsr ⊢
            by_cases hlt2 : lexLt k k2 = true
            · simp only [hlt2, ↓reduceIte] at hsr ⊢
              exact ⟨hgt, hsr⟩
            · simp only [hlt2, Bool.false_eq_true, ↓reduceIte] at hsr ⊢
              exact ⟨hs.1, hsr⟩

theorem kvInsert_lookup_self {m : KVMap} (hs : kvSorted m) (k v : List UInt8) :
    kvLookup (kvInsert m k v) k =
      match kvLookup m k with
      | some v0 => some v0
      | none => some v := by
  induction m with
  | nil => simp [kvInsert, kvLookup]
  | cons e rest ih =>
    rcases e with ⟨k', v'⟩
    simp only [kvInsert, kvLookup]
    by_cases heq : (k == k') = true
    · simp [heq, kvLookup]
    · simp only [heq, Bool.false_eq_true, ↓reduceIte]
      by_cases hlt : lexLt k k' = true
      · simp only [hlt, ↓reduceIte, kvLookup, beq_self_eq_true]
        have hnone : kvLookup rest k = none := by
          apply kvLookup_lt_none (kvSorted_tail hs)
          intro x hx
          exact lexLt_trans hlt (kvSorted_head_lt hs x hx)
        simp [hnone]
      · simp only [hlt, Bool.false_eq_true, ↓reduceIte, kvLookup, heq]
        exact ih (kvSorted_tail hs)

theorem kvInsert_lookup_other {m : KVMap} {k k2 v : List UInt8} (hne : k2 ≠ k) :
    kvLookup (kvInsert m k v) k2 = kvLookup m k2 := by
  induction m with
  | nil =>
    have hb : (k2 == k) = false := beq_false_of_ne hne
    simp [kvInsert, kvLookup, hb]
  | cons e rest ih =>
    rcases e with ⟨k', v'⟩
    simp only [kvInsert]
    split
    · rfl
    · split
      · have hb : (k2 == k) = false := beq_false_of_ne hne
        simp [kvLookup, hb]
      · simp only [kvLookup]
        split
        · rfl
        · exact ih

theorem kvInsert_mem_noop {m : KVMap} (hs : kvSorted m) {k v : List UInt8}
    (h : kvLookup m k = some v) (v' : List UInt8) :
    kvInsert m k v' = m := by
  induction m with
  | nil => simp [kvLookup] at h
  | cons e rest ih =>
    rcases e with ⟨k0, v0⟩
    simp only [kvLookup] at h
    simp only [kvInsert]
    by_cases heq : (k == k0) = true
    · simp [heq]
    · simp only [heq, Bool.false_eq_true, ↓reduceIte] at h ⊢
      have hnotlt : lexLt k k0 = false := by
        cases hlt : lexLt k k0 with
        | false => rfl
        | true =>
          exfalso
          have hnone : kvLookup rest k = none := by
            apply kvLookup_lt_none (kvSorted_tail hs)
            intro x hx
            exact lexLt_trans hlt (kvSorted_head_lt hs x hx)
          rw [hnone] at h
          cases h
      simp only [hnotlt, Bool.false_eq_true, ↓reduceIte]
      rw [ih (kvSorted_tail hs) h]

theorem kvSorted_ext {a b : KVMap} (ha : kvSorted a) (hb : kvSorted b)
    (heq : ∀ k, kvLookup a k = kvLookup b k) : a = b := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => rfl
    | cons e r =>
      have h := heq e.1
      simp [kvLookup] at h
  | cons e1 r1 ih =>
    rcases e1 with ⟨k1, v1⟩
    cases b with
    | nil =>
      have h := heq k1
      simp [kvLookup] at h
    | cons e2 r2 =>
      rcases e2 with ⟨k2, v2⟩
      have hk : k1 = k2 := by
        rcases lexLt_total k1 k2 with h | h | h
        · exact h
        · exfalso
          have h1 := heq k1
          simp only [kvLookup, beq_self_eq_true, ↓reduceIte] at h1
          have hne : (k1 == k2) = false := beq_false_of_ne (fun h' => by subst h'; simp [lexLt_irrefl] at h)
          rw [hne] at h1
          simp only [Bool.false_eq_true, ↓reduceIte] at h1
          have hnone : kvLookup r2 k1 = none :=
            kvLookup_lt_none (kvSorted_tail hb) (fun x hx => lexLt_trans h (kvSorted_head_lt hb x hx))
          rw [hnone] at h1
          cases h1
        · exfalso
          have h2 := heq k2
          simp only [kvLookup, beq_self_eq_true, ↓reduceIte] at h2
          have hne : (k2 == k1) = false := beq_false_of_ne (fun h' => by subst h'; simp [lexLt_irrefl] at h)
          rw [hne] at h2
          simp only [Bool.false_eq_true, ↓reduceIte] at h2
          have hnone : kvLookup r1 k2 = none :=
            kvLookup_lt_none (kvSorted_tail ha) (fun x hx => lexLt_trans h (kvSorted_head_lt ha x hx))
          rw [hnone] at h2
          cases h2
      subst hk
      have hv : v1 = v2 := by
        have h1 := heq k1
        simp [kvLookup] at h1
        exact h1
      subst hv
      congr 1
      apply ih (kvSorted_tail ha) (kvSorted_tail hb)
      intro k
      by_cases hkk : k = k1
      · subst hkk
        rw [kvLookup_lt_none (kvSorted_tail ha) (kvSorted_head_lt ha)]
        rw [kvLookup_lt_none (kvSorted_tail hb) (kvSorted_head_lt hb)]
      · have hne : (k == k1) = false := beq_false_of_ne hkk
        have h := heq k
        simpa [kvLookup, hne] using h

theorem kvMerge_sorted {a : KVMap} (ha : kvSorted a) (b : KVMap) :
    kvSorted (kvMerge a b) := by
  unfold kvMerge
  induction b generalizing a with
  | nil => exact ha
  | cons e rest ih => exact ih (kvInsert_sorted ha e.1 e.2)

theorem kvMerge_lookup {a b : KVMap} (ha : kvSorted a) (k : List UInt8) :
    kvLookup (kvMerge a b) k =
      match kvLookup a k with
      | some v => some v
      | none => kvLookup b k := by
  unfold kvMerge
  induction b generalizing a with
  | nil =>
    simp only [List.foldl_nil]
    cases kvLookup a k <;> rfl
  | cons e rest ih =>
    rcases e with ⟨k', v'⟩
    simp only [List.foldl_cons]
    rw [ih (kvInsert_sorted ha k' v')]
    by_cases hkk : k = k'
    · subst hkk
      rw [kvInsert_lookup_self ha k v']
      cases hlu : kvLookup a k with
      | some v0 => simp
      | none => simp [kvLookup]
    · rw [kvInsert_lookup_other hkk]
      have hne : (k == k') = false := beq_false_of_ne hkk
      cases kvLookup a k <;> simp [kvLookup, hne]

theorem kvMerge_idem {a : KVMap} (ha : kvSorted a) : kvMerge a a = a := by
  apply kvSorted_ext (kvMerge_sorted ha a) ha
  intro k
  rw [kvMerge_lookup ha k]
  cases kvLookup a k <;> rfl

theorem kvMerge_preserves {a b : KVMap} (ha : kvSorted a) {k v : List UInt8}
    (h : kvLookup a k = some v) : kvLookup (kvMerge a b) k = some v := by
  rw [kvMerge_lookup ha k, h]

theorem kvMerge_comm {a b : KVMap} (ha : kvSorted a) (hb : kvSorted b)
    (hnc : kvNoConflict a b) : kvMerge a b = kvMerge b a := by
  apply kvSorted_ext (kvMerge_sorted ha b) (kvMerge_sorted hb a)
  intro k
  rw [kvMerge_lookup ha k, kvMerge_lookup hb k]
  cases h1 : kvLookup a k with
  | none =>
    cases h2 : kvLookup b k <;> rfl
  | some v1 =>
    cases h2 : kvLookup b k with
    | none => rfl
    | some v2 => exact congrArg some (hnc k v1 v2 h1 h2)

theorem kvMerge_assoc {a b c : KVMap} (ha : kvSorted a) (hb : kvSorted b) :
    kvMerge (kvMerge a b) c = kvMerge a (kvMerge b c) := by
  apply kvSorted_ext (kvMerge_sorted (kvMerge_sorted ha b) c) (kvMerge_sorted ha (kvMerge b c))
  intro k
  rw [kvMerge_lookup (kvMerge_sorted ha b) k, kvMerge_lookup ha k, kvMerge_lookup ha k,
      kvMerge_lookup hb k]
  cases kvLookup a k <;> cases kvLookup b k <;> rfl

structure PSBTInput where
  psbtVersion : UInt32
  nonWitnessUtxo : Option Transaction := none
  witnessUtxo : TxOut := txOutNull
  redeemScript : List UInt8 := []
  witnessScript : List UInt8 := []
  finalScriptSig : List UInt8 := []
  finalScriptWitness : List (List UInt8) := []
  sighashType : Option Int := none
  ripemd160Preimages : KVMap := []
  sha256Preimages : KVMap := []
  hash160Preimages : KVMap := []
  hash256Preimages : KVMap := []
  prevTxid : List UInt8 := zeroHash32
  prevOut : UInt32 := 0
  sequence : Option UInt32 := none
  timeLocktime : Option UInt32 := none
  heightLocktime : Option UInt32 := none
  tapKeySig : List UInt8 := []
  tapInternalKey : List UInt8 := zeroHash32
  tapMerkleRoot : List UInt8 := zeroHash32
  proprietary : KVMap := []
  unknown : KVMap := []
  deriving DecidableEq, Repr

structure PSBTOutput where
  psbtVersion : UInt32
  redeemScript : List UInt8 := []
  witnessScript : List UInt8 := []
  tapInternalKey : List UInt8 := zeroHash32
  amount : Int := 0
  script : List UInt8 := []
  proprietary : KVMap := []
  unknown : KVMap := []
  deriving DecidableEq, Repr

structure PartiallySignedTransaction where
  version : UInt32 := 0
  txVersion : UInt32 := 0
  fallbackLocktime : Option UInt32 := none
  txModifiable : Option UInt8 := none
  inputs : List PSBTInput := []
  outputs : List PSBTOutput := []
  proprietary : KVMap := []
  unknown : KVMap := []
  deriving DecidableEq, Repr

def PartiallySignedTransaction.getVersion (psbt : PartiallySignedTransaction) : UInt32 :=
  psbt.version

inductive PSBTRole where
  | creator
  | updater
  | signer
  | finalizer
  | extractor
  deriving DecidableEq, Repr

def PSBTRole.rank : PSBTRole → Nat
  | .creator => 0
  | .updater => 1
  | .signer => 2
  | .finalizer => 3
  | .extractor => 4

def PSBTRole.minRole (a b : PSBTRole) : PSBTRole :=
  if a.rank ≤ b.rank then a else b

structure PSBTInputAnalysis where
  hasUtxo : Bool := false
  isFinal : Bool := false
  next : PSBTRole := .extractor
  hasMissingPubkeys : Bool := false
  hasMissingSigs : Bool := false
  missingRedeemScript : List UInt8 := []
  missingWitnessScript : List UInt8 := []
  deriving DecidableEq, Repr

structure PSBTAnalysis where
  estimatedVsize : Option Nat := none
  estimatedFeerate : Option Int := none
  fee : Option Int := none
  inputs : List PSBTInputAnalysis := []
  next : PSBTRole := .creator
  error : String := ""
  deriving DecidableEq, Repr

def PSBTAnalysis.invalid (msg : String) : PSBTAnalysis :=
  { estimatedVsize := none
    estimatedFeerate := none
    fee := none
    inputs := []
    next := .creator
    error := msg }

end Psbt
