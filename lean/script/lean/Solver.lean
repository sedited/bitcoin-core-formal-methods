import Common.Bytes
import Ripemd160Sha1
import ScriptNum
import SigCache

namespace Solver

open Bytes Sha256 ScriptNum SigCache

inductive TxoutType where
  | nonstandard
  | anchor
  | pubkey
  | pubkeyhash
  | scripthash
  | multisig
  | nullData
  | witnessV0Scripthash
  | witnessV0Keyhash
  | witnessV1Taproot
  | witnessUnknown
  deriving DecidableEq, Repr

def TxoutType.toNat : TxoutType → Nat
  | .nonstandard => 0
  | .anchor => 1
  | .pubkey => 2
  | .pubkeyhash => 3
  | .scripthash => 4
  | .multisig => 5
  | .nullData => 6
  | .witnessV0Scripthash => 7
  | .witnessV0Keyhash => 8
  | .witnessV1Taproot => 9
  | .witnessUnknown => 10

def isSmallInteger (op : UInt8) : Bool :=
  0x51 ≤ op && op ≤ 0x60

def isPushdataOp (op : UInt8) : Bool :=
  op > 0x00 && op ≤ 0x4e

def getScriptNumber (op : UInt8) (data : List UInt8) (min max : Int) : Option Int :=
  let count : Option Int :=
    if isSmallInteger op then
      some ((op.toNat - 0x50 : Nat) : Int)
    else if isPushdataOp op then
      if !checkMinimalPush data op then none
      else
        match ScriptNum.decode data true 4 with
        | none => none
        | some v => some (ScriptNum.getInt v)
    else none
  match count with
  | none => none
  | some c => if c < min || c > max then none else some c

def matchPayToPubkey (s : List UInt8) : Option (List UInt8) :=
  if s.length == 67 && s.getD 0 0 == 65 && s.getD 66 0 == 0xac then
    let pk := (s.drop 1).take 65
    if validPubKeySize pk then some pk else none
  else if s.length == 35 && s.getD 0 0 == 33 && s.getD 34 0 == 0xac then
    let pk := (s.drop 1).take 33
    if validPubKeySize pk then some pk else none
  else none

def matchPayToPubkeyHash (s : List UInt8) : Option (List UInt8) :=
  if s.length == 25 && s.getD 0 0 == 0x76 && s.getD 1 0 == 0xa9 && s.getD 2 0 == 0x14 &&
     s.getD 23 0 == 0x88 && s.getD 24 0 == 0xac then
    some ((s.drop 3).take 20)
  else none

def matchMultisigLoop (s : List UInt8) (acc : List (List UInt8)) :
    Option (List (List UInt8) × UInt8 × List UInt8 × List UInt8) :=
  match h : getScriptOp s with
  | .err _ => none
  | .ok op data rest =>
    if validPubKeySize data then
      have _ := getScriptOp_rest_lt h
      matchMultisigLoop rest (acc ++ [data])
    else
      some (acc, op, data, rest)
termination_by s.length

def matchMultisig (s : List UInt8) : Option (Nat × List (List UInt8)) :=
  if s.isEmpty || s.getLastD 0 != 0xae then none
  else
    match getScriptOp s with
    | .err _ => none
    | .ok op1 data1 rest1 =>
      match getScriptNumber op1 data1 1 20 with
      | none => none
      | some req =>
        match matchMultisigLoop rest1 [] with
        | none => none
        | some (pks, op2, data2, rest2) =>
          match getScriptNumber op2 data2 req 20 with
          | none => none
          | some nKeys =>
            if pks.length != nKeys.toNat then none
            else if rest2.length != 1 then none
            else some (req.toNat, pks)

def matchMultiALoop (s : List UInt8) (acc : List (List UInt8)) : Option (List (List UInt8) × List UInt8) :=
  if _h : s.length ≥ 34 then
    if s.getD 0 0 != 32 then none
    else
      let pk := (s.drop 1).take 32
      let op := s.getD 33 0
      let expectedOp : UInt8 := if acc.isEmpty then 0xac else 0xba
      if op != expectedOp then none
      else
        matchMultiALoop (s.drop 34) (acc ++ [pk])
  else
    some (acc, s)
termination_by s.length
decreasing_by rw [List.length_drop]; omega

def matchMultiA (s : List UInt8) : Option (Nat × List (List UInt8)) :=
  if s.isEmpty || s.getD 0 0 != 32 || s.getLastD 0 != 0x9c then none
  else
    match matchMultiALoop s [] with
    | none => none
    | some (pks, rem) =>
      if pks.isEmpty || pks.length > 999 then none
      else
        match getScriptOp rem with
        | .err _ => none
        | .ok op data rest =>
          match rest with
          | [0x9c] =>
            match getScriptNumber op data 1 (pks.length : Int) with
            | none => none
            | some thres => some (thres.toNat, pks)
          | _ => none

def solver (s : List UInt8) : TxoutType × List (List UInt8) :=
  if isPayToScriptHash s then
    (.scripthash, [(s.drop 2).take 20])
  else
    match isWitnessProgram s with
    | some (wv, wp) =>
      if wv == 0 && wp.length == 20 then (.witnessV0Keyhash, [wp])
      else if wv == 0 && wp.length == 32 then (.witnessV0Scripthash, [wp])
      else if wv == 1 && wp.length == 32 then (.witnessV1Taproot, [wp])
      else if isPayToAnchor wv wp then (.anchor, [])
      else if wv != 0 then (.witnessUnknown, [[UInt8.ofNat wv], wp])
      else (.nonstandard, [])
    | none =>
      if s.length ≥ 1 && s.getD 0 0 == 0x6a && isPushOnly (s.drop 1) then
        (.nullData, [])
      else
        match matchPayToPubkey s with
        | some pk => (.pubkey, [pk])
        | none =>
          match matchPayToPubkeyHash s with
          | some pkh => (.pubkeyhash, [pkh])
          | none =>
            match matchMultisig s with
            | some (req, pks) =>
              (.multisig, [UInt8.ofNat req] :: pks ++ [[UInt8.ofNat pks.length]])
            | none => (.nonstandard, [])

inductive Destination where
  | noDest (s : List UInt8)
  | pubKey (pk : List UInt8)
  | pkHash (h20 : List UInt8)
  | scriptHash (h20 : List UInt8)
  | witnessV0KeyHash (h20 : List UInt8)
  | witnessV0ScriptHash (h32 : List UInt8)
  | witnessV1Taproot (x32 : List UInt8)
  | payToAnchor
  | witnessUnknown (ver : Nat) (prog : List UInt8)
  deriving DecidableEq, Repr

def encodeOpN (n : Nat) : UInt8 :=
  if n == 0 then 0x00 else UInt8.ofNat (0x50 + n)

def encodeScriptInt (n : Nat) : List UInt8 :=
  if n == 0 then [0x00]
  else if n ≤ 16 then [UInt8.ofNat (0x50 + n)]
  else if n ≤ 127 then [0x01, UInt8.ofNat n]
  else scriptPush (ScriptNum.serialize (n : Int))

def getScriptForRawPubKey (pk : List UInt8) : List UInt8 :=
  scriptPush pk ++ [0xac]

def getScriptForMultisig (nRequired : Nat) (keys : List (List UInt8)) : List UInt8 :=
  encodeScriptInt nRequired ++ (keys.map scriptPush).flatten ++ encodeScriptInt keys.length ++ [0xae]

def getScriptForDestination : Destination → List UInt8
  | .noDest s => s
  | .pubKey pk => scriptPush pk ++ [0xac]
  | .pkHash h => [0x76, 0xa9] ++ scriptPush h ++ [0x88, 0xac]
  | .scriptHash h => [0xa9] ++ scriptPush h ++ [0x87]
  | .witnessV0KeyHash h => [0x00] ++ scriptPush h
  | .witnessV0ScriptHash h => [0x00] ++ scriptPush h
  | .witnessV1Taproot x => [0x51] ++ scriptPush x
  | .payToAnchor => [0x51, 0x02, 0x4e, 0x73]
  | .witnessUnknown ver prog => encodeOpN ver :: scriptPush prog

theorem solver_getScriptFor_sh (h : List UInt8) (hlen : h.length = 20) :
    solver (getScriptForDestination (.scriptHash h)) = (.scripthash, [h]) := by
  unfold getScriptForDestination scriptPush solver isPayToScriptHash
  simp only [hlen, show (20 < 0x4c) = true by decide, ↓reduceIte,
    show UInt8.ofNat 20 = (0x14 : UInt8) by rfl,
    List.cons_append, List.nil_append, List.length_cons, List.length_append, List.length_nil]
  have h22 : ((0xa9 : UInt8) :: (0x14 : UInt8) :: (h ++ [0x87])).getD 22 0 = 0x87 := by
    simp [List.getD_eq_getElem?_getD, hlen]
  have htake : ((h ++ [0x87]).take 20) = h := by
    rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
  rw [h22]
  simp [htake]

theorem solver_getScriptFor_wpkh (h : List UInt8) (hlen : h.length = 20) :
    solver (getScriptForDestination (.witnessV0KeyHash h)) = (.witnessV0Keyhash, [h]) := by
  unfold getScriptForDestination scriptPush solver isPayToScriptHash isWitnessProgram
  simp [hlen]

theorem solver_getScriptFor_wsh (h : List UInt8) (hlen : h.length = 32) :
    solver (getScriptForDestination (.witnessV0ScriptHash h)) = (.witnessV0Scripthash, [h]) := by
  unfold getScriptForDestination scriptPush solver isPayToScriptHash isWitnessProgram
  simp [hlen]

theorem solver_getScriptFor_taproot (x : List UInt8) (hlen : x.length = 32) :
    solver (getScriptForDestination (.witnessV1Taproot x)) = (.witnessV1Taproot, [x]) := by
  unfold getScriptForDestination scriptPush solver isPayToScriptHash isWitnessProgram
  simp [hlen]

theorem solver_getScriptFor_anchor :
    solver (getScriptForDestination .payToAnchor) = (.anchor, []) := by
  decide

theorem solver_getScriptFor_pkh (h : List UInt8) (hlen : h.length = 20) :
    solver (getScriptForDestination (.pkHash h)) = (.pubkeyhash, [h]) := by
  unfold getScriptForDestination scriptPush solver isPayToScriptHash isWitnessProgram
    matchPayToPubkey matchPayToPubkeyHash
  simp only [hlen, show (20 < 0x4c) = true by decide, ↓reduceIte,
    show UInt8.ofNat 20 = (0x14 : UInt8) by rfl,
    List.cons_append, List.nil_append, List.length_cons, List.length_append, List.length_nil]
  have h23 : ((0x76 : UInt8) :: (0xa9 : UInt8) :: (0x14 : UInt8) :: (h ++ [0x88, 0xac])).getD 23 0 = 0x88 := by
    simp [List.getD_eq_getElem?_getD, hlen]
  have h24 : ((0x76 : UInt8) :: (0xa9 : UInt8) :: (0x14 : UInt8) :: (h ++ [0x88, 0xac])).getD 24 0 = 0xac := by
    simp [List.getD_eq_getElem?_getD, hlen]
  have htake : (h ++ [0x88, 0xac]).take 20 = h := by
    rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
  rw [h23, h24]
  simp [htake]

theorem validPubKeySize_len (pk : List UInt8) (h : validPubKeySize pk = true) :
    pk.length = 33 ∨ pk.length = 65 := by
  unfold validPubKeySize at h
  cases pk with
  | nil => cases h
  | cons b0 r =>
    simp only at h
    split at h
    · left; simpa using h
    · split at h
      · right; simpa using h
      · cases h

theorem solver_getScriptFor_rawPubKey (pk : List UInt8) (hv : validPubKeySize pk = true) :
    solver (getScriptForRawPubKey pk) = (.pubkey, [pk]) := by
  rcases validPubKeySize_len pk hv with h33 | h65
  · unfold getScriptForRawPubKey scriptPush solver isPayToScriptHash isWitnessProgram matchPayToPubkey
    have htake : (pk ++ [0xac]).take 33 = pk := by
      rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
    simp [h33, htake, hv]
  · unfold getScriptForRawPubKey scriptPush solver isPayToScriptHash isWitnessProgram matchPayToPubkey
    have htake : (pk ++ [0xac]).take 65 = pk := by
      rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
    simp [h65, htake, hv]

theorem getScriptOp_encodeScriptInt (k : Nat) (hk1 : 1 ≤ k) (hk2 : k ≤ 20) (rest : List UInt8) :
    ∃ op data, getScriptOp (encodeScriptInt k ++ rest) = .ok op data rest ∧
      getScriptNumber op data 1 20 = some (k : Int) := by
  have hcases : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨
      k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨ k = 20 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨0x51, [], by simp [encodeScriptInt, getScriptOp], by decide⟩
  · exact ⟨0x52, [], by simp [encodeScriptInt, getScriptOp], by decide⟩
  · exact ⟨0x53, [], by simp [encodeScriptInt, getScriptOp], by decide⟩
  · exact ⟨0x54, [], by simp [encodeScriptInt, getScriptOp], by decide⟩
  · exact ⟨0x55, [], by simp [encodeScriptInt, getScriptOp], by decide⟩
  · exact ⟨0x56, [], by simp [encodeScriptInt, getScriptOp], by decide⟩
  · exact ⟨0x57, [], by simp [encodeScriptInt, getScriptOp], by decide⟩
  · exact ⟨0x58, [], by simp [encodeScriptInt, getScriptOp], by decide⟩
  · exact ⟨0x59, [], by simp [encodeScriptInt, getScriptOp], by decide⟩
  · exact ⟨0x5a, [], by simp [encodeScriptInt, getScriptOp], by decide⟩
  · exact ⟨0x5b, [], by simp [encodeScriptInt, getScriptOp], by decide⟩
  · exact ⟨0x5c, [], by simp [encodeScriptInt, getScriptOp], by decide⟩
  · exact ⟨0x5d, [], by simp [encodeScriptInt, getScriptOp], by decide⟩
  · exact ⟨0x5e, [], by simp [encodeScriptInt, getScriptOp], by decide⟩
  · exact ⟨0x5f, [], by simp [encodeScriptInt, getScriptOp], by decide⟩
  · exact ⟨0x60, [], by simp [encodeScriptInt, getScriptOp], by decide⟩
  · exact ⟨0x01, [17], by simp [encodeScriptInt, getScriptOp], by decide⟩
  · exact ⟨0x01, [18], by simp [encodeScriptInt, getScriptOp], by decide⟩
  · exact ⟨0x01, [19], by simp [encodeScriptInt, getScriptOp], by decide⟩
  · exact ⟨0x01, [20], by simp [encodeScriptInt, getScriptOp], by decide⟩

theorem getScriptOp_encodeScriptInt_range (k m : Nat) (hm : 1 ≤ m) (hmk : m ≤ k) (hk : k ≤ 20)
    (rest : List UInt8) :
    ∃ op data, getScriptOp (encodeScriptInt k ++ rest) = .ok op data rest ∧
      getScriptNumber op data (m : Int) 20 = some (k : Int) := by
  obtain ⟨op, data, hgop, hnum⟩ := getScriptOp_encodeScriptInt k (by omega) hk rest
  refine ⟨op, data, hgop, ?_⟩
  unfold getScriptNumber at hnum ⊢
  generalize hx : (if isSmallInteger op = true then some ((op.toNat - 0x50 : Nat) : Int)
    else if isPushdataOp op = true then
      if (!checkMinimalPush data op) = true then none
      else match ScriptNum.decode data true 4 with | none => none | some v => some (ScriptNum.getInt v)
    else none) = c at hnum ⊢
  cases c with
  | none => cases hnum
  | some v =>
    simp only at hnum ⊢
    split at hnum
    · cases hnum
    · injection hnum with hv
      subst hv
      have hcond : (decide ((k : Int) < (m : Int)) || decide ((k : Int) > 20)) = false := by
        simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
      rw [hcond]
      rfl

theorem getScriptOp_scriptPush_validPk (pk rest : List UInt8) (hv : validPubKeySize pk = true) :
    getScriptOp (scriptPush pk ++ rest) = .ok (UInt8.ofNat pk.length) pk rest := by
  rcases validPubKeySize_len pk hv with h33 | h65
  · unfold scriptPush getScriptOp
    simp [h33]
  · unfold scriptPush getScriptOp
    simp [h65]

theorem matchMultisigLoop_keys (keys : List (List UInt8))
    (hkeys : ∀ k ∈ keys, validPubKeySize k = true)
    (tail : List UInt8) (op : UInt8) (data rest : List UInt8)
    (htail : getScriptOp tail = .ok op data rest)
    (hnv : validPubKeySize data = false)
    (acc : List (List UInt8)) :
    matchMultisigLoop ((keys.map scriptPush).flatten ++ tail) acc =
      some (acc ++ keys, op, data, rest) := by
  induction keys generalizing acc with
  | nil =>
    simp only [List.map_nil, List.flatten_nil, List.nil_append, List.append_nil]
    unfold matchMultisigLoop
    split
    · next _ h => rw [htail] at h; cases h
    · next op' d' r' h =>
      rw [htail] at h; injection h with h1 h2 h3; subst h1 h2 h3
      simp [hnv]
  | cons k ks ih =>
    simp only [List.map_cons, List.flatten_cons, List.append_assoc]
    have hvk : validPubKeySize k = true := hkeys k (by simp)
    have hks : ∀ x ∈ ks, validPubKeySize x = true := fun x hx => hkeys x (by simp [hx])
    have hgop := getScriptOp_scriptPush_validPk k ((ks.map scriptPush).flatten ++ tail) hvk
    conv => lhs; unfold matchMultisigLoop
    split
    · next _ h => rw [hgop] at h; cases h
    · next op' d' r' h =>
      rw [hgop] at h; injection h with h1 h2 h3; subst h1 h2 h3
      simp only [hvk, ↓reduceIte]
      rw [ih hks (acc ++ [k]), List.append_assoc, List.singleton_append]

theorem validPubKeySize_encodeScriptInt_false (k : Nat) (hk1 : 1 ≤ k) (hk2 : k ≤ 20)
    (op : UInt8) (data rest : List UInt8)
    (h : getScriptOp (encodeScriptInt k ++ [0xae]) = .ok op data rest) :
    validPubKeySize data = false := by
  have hcases : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨
      k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨ k = 20 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  (simp [encodeScriptInt, getScriptOp] at h; rcases h with ⟨_, rfl, _⟩; rfl)

theorem flatten_keys_length_ge (keys : List (List UInt8))
    (hkeys : ∀ k ∈ keys, validPubKeySize k = true) :
    (keys.map scriptPush).flatten.length ≥ 34 * keys.length := by
  induction keys with
  | nil => simp
  | cons k ks ih =>
    simp only [List.map_cons, List.flatten_cons, List.length_append, List.length_cons]
    have hvk := hkeys k (by simp)
    have hks := ih (fun x hx => hkeys x (by simp [hx]))
    rcases validPubKeySize_len k hvk with h33 | h65
    · have : (scriptPush k).length = 34 := by simp [scriptPush, h33]
      omega
    · have : (scriptPush k).length = 66 := by simp [scriptPush, h65]
      omega

theorem encodeScriptInt_head_ne (k : Nat) (hk1 : 1 ≤ k) (hk2 : k ≤ 20) :
    (encodeScriptInt k).length ≥ 1 ∧
    (encodeScriptInt k).getD 0 0 ≠ 0xa9 ∧
    (encodeScriptInt k).getD 0 0 ≠ 0x6a ∧
    (encodeScriptInt k).getD 0 0 ≠ 0x76 ∧
    (encodeScriptInt k).getD 0 0 ≠ 33 ∧
    (encodeScriptInt k).getD 0 0 ≠ 65 := by
  have hcases : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨
      k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨ k = 20 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  decide

theorem getD_append_left {α : Type} (a b : List α) (d : α) (ha : a.length ≥ 1) :
    (a ++ b).getD 0 d = a.getD 0 d := by
  cases a with
  | nil => simp at ha
  | cons x r => rfl

theorem solver_getScriptFor_multisig (nReq : Nat) (keys : List (List UInt8))
    (h1 : 1 ≤ nReq) (h2 : nReq ≤ keys.length) (h3 : keys.length ≤ 20)
    (hkeys : ∀ k ∈ keys, validPubKeySize k = true) :
    solver (getScriptForMultisig nReq keys) =
      (.multisig, [UInt8.ofNat nReq] :: keys ++ [[UInt8.ofNat keys.length]]) := by
  let s := getScriptForMultisig nReq keys
  have hs_def : s = encodeScriptInt nReq ++ ((keys.map scriptPush).flatten ++ (encodeScriptInt keys.length ++ [0xae])) := by
    simp [s, getScriptForMultisig, List.append_assoc]
  have hhd := encodeScriptInt_head_ne nReq h1 (by omega)
  have hhd_s : s.getD 0 0 = (encodeScriptInt nReq).getD 0 0 := by
    rw [hs_def]; exact getD_append_left _ _ _ hhd.1
  have hlen_keys := flatten_keys_length_ge keys hkeys
  have hlen_n := (encodeScriptInt_head_ne keys.length (by omega) h3).1
  have hlen_s : s.length ≥ 37 := by
    rw [hs_def]
    simp only [List.length_append, List.length_singleton]
    omega
  have hp2sh : isPayToScriptHash s = false := by
    unfold isPayToScriptHash; simp [show s.length ≠ 23 by omega]
  have hwit : isWitnessProgram s = none := by
    unfold isWitnessProgram
    by_cases hgt : s.length > 42
    · simp [hgt]
    · have hcond : (decide (s.length < 4) || decide (s.length > 42)) = false := by
        simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
      rw [hcond]
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hne : (s.getD 1 0).toNat + 2 ≠ s.length := by
        cases hkeys_ne : keys with
        | nil => simp [hkeys_ne] at h2; omega
        | cons k0 ks0 =>
          have hvk0 : validPubKeySize k0 = true := hkeys k0 (by simp [hkeys_ne])
          have hks0_nil : ks0 = [] := by
            cases ks0 with
            | nil => rfl
            | cons k1 ks1 =>
              exfalso
              have : keys.length ≥ 2 := by simp [hkeys_ne]
              have : (keys.map scriptPush).flatten.length ≥ 68 := by omega
              rw [hs_def] at hgt
              simp only [List.length_append, List.length_singleton] at hgt
              omega
          have hlen_k0 : k0.length = 33 := by
            rcases validPubKeySize_len k0 hvk0 with h33 | h65
            · exact h33
            · exfalso
              have hsp65 : (scriptPush k0).length = 66 := by simp [scriptPush, h65]
              rw [hs_def, hkeys_ne, hks0_nil] at hgt
              simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
                List.append_nil, List.length_append, List.length_singleton, hsp65] at hgt
              omega
          have hsp33 : scriptPush k0 = (33 : UInt8) :: k0 := by simp [scriptPush, hlen_k0]
          have hks1 : keys.length = 1 := by simp [hkeys_ne, hks0_nil]
          have hnr1 : nReq = 1 := by omega
          have hs_eq : s = [0x51] ++ (33 :: k0) ++ [0x51, 0xae] := by
            rw [hs_def, hnr1, hkeys_ne, hks0_nil]
            simp [encodeScriptInt, hsp33]
          have hb1v : s.getD 1 0 = 33 := by rw [hs_eq]; rfl
          have hslen37 : s.length = 37 := by rw [hs_eq]; simp [hlen_k0]
          rw [hb1v, hslen37]; decide
      split
      · rfl
      · have hbeq : ((s.getD 1 0).toNat + 2 != s.length) = true := by
          simp only [bne, beq_false_of_ne hne, Bool.not_false]
        rw [hbeq]
        rfl
  have hnull : (decide (s.length ≥ 1) && (s.getD 0 0 == 0x6a) && isPushOnly (s.drop 1)) = false := by
    rw [hhd_s]
    have hbeq : ((encodeScriptInt nReq).getD 0 0 == 0x6a) = false := beq_false_of_ne hhd.2.2.1
    rw [hbeq]
    simp
  have hpk : matchPayToPubkey s = none := by
    unfold matchPayToPubkey
    rw [hhd_s]
    have hne65 : ((encodeScriptInt nReq).getD 0 0 == 65) = false := beq_false_of_ne hhd.2.2.2.2.2
    have hne33 : ((encodeScriptInt nReq).getD 0 0 == 33) = false := beq_false_of_ne hhd.2.2.2.2.1
    rw [hne65, hne33]
    simp
  have hpkh : matchPayToPubkeyHash s = none := by
    unfold matchPayToPubkeyHash
    simp [show s.length ≠ 25 by omega]
  have hms : matchMultisig s = some (nReq, keys) := by
    unfold matchMultisig
    have hne : s.isEmpty = false := by cases hs : s <;> simp_all
    have hlast : s.getLastD 0 = 0xae := by
      have hsapp : s = (encodeScriptInt nReq ++ (keys.map scriptPush).flatten ++ encodeScriptInt keys.length) ++ [0xae] := by
        simp [s, getScriptForMultisig]
      rw [hsapp]
      have hgd : ∀ (l : List UInt8), (l ++ [0xae]).getLastD 0 = 0xae := by
        intro l
        induction l with
        | nil => rfl
        | cons x xs ih =>
          cases xs with
          | nil => rfl
          | cons y ys => exact ih
      exact hgd _
    simp only [hne, hlast, bne_self_eq_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨op1, data1, hgop1, hnum1⟩ := getScriptOp_encodeScriptInt nReq h1 (by omega)
      ((keys.map scriptPush).flatten ++ (encodeScriptInt keys.length ++ [0xae]))
    rw [hs_def, hgop1]
    simp only [hnum1]
    obtain ⟨op2, data2, hgop2, hnum2⟩ := getScriptOp_encodeScriptInt_range keys.length nReq h1 h2 h3 [0xae]
    have hnv2 := validPubKeySize_encodeScriptInt_false keys.length (by omega) h3 op2 data2 [0xae] hgop2
    rw [matchMultisigLoop_keys keys hkeys (encodeScriptInt keys.length ++ [0xae]) op2 data2 [0xae] hgop2 hnv2 []]
    simp [hnum2]
  change solver s = _
  unfold solver
  rw [hp2sh, hwit, hnull, hpk, hpkh, hms]
  rfl

end Solver
