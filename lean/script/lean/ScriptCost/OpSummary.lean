import Cost
import ScriptCost.Core
import ScriptCost.SummaryTypes

namespace ScriptCost

open Bytes Sha256 ScriptNum Timelock SigHash Secp256k1 Verify SigOps Cost

private theorem stackBytes_cons (x : List UInt8) (r : List (List UInt8)) : stackBytes (x :: r) = 24 + x.length + stackBytes r := by
  unfold stackBytes; simp only [List.foldl_cons, Nat.zero_add]
  have hf : ∀ a, r.foldl (fun acc y => acc + 24 + y.length) a = r.foldl (fun acc y => acc + (24 + y.length)) a := fun _ => by congr 1; funext u v; omega
  rw [hf, hf, foldl_add_shift (fun y => 24 + y.length) r (24 + x.length)]

private theorem stackBytes_append (a b : List (List UInt8)) : stackBytes (a ++ b) = stackBytes a + stackBytes b := by
  induction a with | nil => simp [stackBytes] | cons x r ih => simp only [List.cons_append, stackBytes_cons, ih]; omega

private theorem stackBytes_le_of_all_le (s : List (List UInt8)) (M : Nat) (h : ∀ x ∈ s, x.length ≤ M) : stackBytes s ≤ s.length * (24 + M) := by
  induction s with | nil => simp [stackBytes] | cons x r ih => rw [stackBytes_cons, List.length_cons, Nat.add_mul, Nat.one_mul]; have := h x (List.mem_cons_self ..); have := ih (fun y hy => h y (List.mem_cons_of_mem x hy)); omega

private theorem stackBytes_removeAt_le (k : Nat) (xs : List (List UInt8)) : stackBytes (removeAt k xs) ≤ stackBytes xs := by
  induction xs generalizing k with | nil => simp [removeAt] | cons x r ih => cases k with | zero => simp [removeAt, stackBytes_cons] | succ k' => simp only [removeAt, stackBytes_cons]; have := ih k'; omega

private theorem stackBytes_drop_le (k : Nat) (xs : List (List UInt8)) : stackBytes (xs.drop k) ≤ stackBytes xs := by
  have h := congrArg stackBytes (List.take_append_drop k xs); rw [stackBytes_append] at h; omega

private theorem stackPayloadBytes_cons (x : List UInt8) (r : List (List UInt8)) : stackPayloadBytes (x :: r) = x.length + stackPayloadBytes r := by
  unfold stackPayloadBytes; simp only [List.foldl_cons, Nat.zero_add]; exact foldl_add_shift (fun y : List UInt8 => y.length) r x.length

private theorem stackPayloadBytes_le_of_all_le (s : List (List UInt8)) (M : Nat) (h : ∀ x ∈ s, x.length ≤ M) : stackPayloadBytes s ≤ s.length * M := by
  induction s with | nil => simp [stackPayloadBytes] | cons x r ih => rw [stackPayloadBytes_cons, List.length_cons, Nat.add_mul, Nat.one_mul]; have := h x (List.mem_cons_self ..); have := ih (fun y hy => h y (List.mem_cons_of_mem x hy)); omega

private theorem stackBytes_eq_headers_plus_payload (s : List (List UInt8)) : stackBytes s = 24 * s.length + stackPayloadBytes s := by
  induction s with | nil => rfl | cons x r ih => rw [stackBytes_cons, stackPayloadBytes_cons, List.length_cons, ih]; omega

theorem stateAlloc_tight_of_wf {maxScLen : Nat} {st : EvalState} (hwf : StateWF maxScLen st) (hlen : st.stack.length + st.altstack.length ≤ 1000) :
    stackPayloadBytes st.stack + stackPayloadBytes st.altstack ≤ 520000 ∧ stateAlloc st ≤ 544000 := by
  have := stackPayloadBytes_le_of_all_le st.stack 520 hwf.1; have := stackPayloadBytes_le_of_all_le st.altstack 520 hwf.2.1
  have := stackBytes_eq_headers_plus_payload st.stack; have := stackBytes_eq_headers_plus_payload st.altstack
  have : st.stack.length * 520 + st.altstack.length * 520 = (st.stack.length + st.altstack.length) * 520 := by rw [Nat.add_mul]
  have := Nat.mul_le_mul_right 520 hlen; unfold stateAlloc; omega

private theorem stateAlloc_le_of_wf {maxScLen : Nat} {st : EvalState} (hwf : StateWF maxScLen st) : stateAlloc st ≤ (st.stack.length + st.altstack.length) * 544 := by
  unfold stateAlloc; have := stackBytes_le_of_all_le st.stack 520 hwf.1; have := stackBytes_le_of_all_le st.altstack 520 hwf.2.1; rw [Nat.add_mul]; omega

private theorem stateAlloc_le_statePeakCap {maxScLen : Nat} {st : EvalState} (hwf : StateWF maxScLen st) : stateAlloc st ≤ statePeakCap st := by
  unfold statePeakCap; split; · next hle => exact Nat.le_trans (stateAlloc_le_of_wf hwf) (Nat.le_trans (Nat.mul_le_mul_right 544 hle) (by decide))
  omega

private theorem ripemd160_len (m : List UInt8) : (ripemd160 m).length = 20 := by simp [ripemd160, le32bytes]
private theorem sha1_len (m : List UInt8) : (sha1 m).length = 20 := by simp [sha1, be32bytes]
private theorem hash160_len (m : List UInt8) : (hash160 m).length = 20 := ripemd160_len (sha256 m)

private theorem setVchPos_lt (vch : List UInt8) : (ScriptNum.setVchPos vch).1 < 2 ^ (8 * vch.length) := by
  induction vch with
  | nil => simp [ScriptNum.setVchPos]
  | cons b r ih => cases r with
    | nil => simp only [ScriptNum.setVchPos, List.length_singleton]; have := ScriptNum.uint8_and_7f_toNat b; omega
    | cons _ r' => simp only [ScriptNum.setVchPos, List.length_cons] at ih ⊢; have := b.toNat_lt; have := Bytes.pow8_succ (r'.length + 1); omega

private theorem decode_4_bounds {vch : List UInt8} {reqMin : Bool} {v : Int} (h : ScriptNum.decode vch reqMin 4 = some v) : -(2 ^ 32 : Int) ≤ v ∧ v ≤ 2 ^ 32 := by
  unfold ScriptNum.decode at h; split at h; · cases h
  split at h; · cases h
  next hlen _ =>
    injection h with hv; subst hv; have hlt := setVchPos_lt vch; have := Nat.pow_le_pow_right (show 1 ≤ 2 by omega) (show 8 * vch.length ≤ 32 by omega)
    cases hp : ScriptNum.setVchPos vch with | mk m neg => rw [hp] at hlt; simp only [ScriptNum.setVch, hp]; cases neg <;> simp <;> omega

private theorem encodePos_length_le_self (n : Nat) : (ScriptNum.encodePos n).length ≤ n := by
  induction n using Nat.strongRecOn with | ind n ih =>
    by_cases h0 : n = 0; · subst h0; simp [ScriptNum.encodePos_zero]
    have hn : n > 0 := Nat.pos_of_ne_zero h0; rw [ScriptNum.encodePos_pos hn, List.length_cons]; have := ih (n / 256) (Nat.div_lt_self hn (by omega)); omega

private theorem serialize_nat_length_le (n : Nat) : (ScriptNum.serialize n).length ≤ n + 1 := by
  unfold ScriptNum.serialize; split; · simp
  split; · omega
  have h1 := ScriptNum.appendSign_length_add1 (ScriptNum.encodePos (n : Int).natAbs) false; have h2 := encodePos_length_le_self (n : Int).natAbs; simp only [Int.natAbs_natCast] at h1 h2 ⊢; omega

private theorem serialize_nat_le_4 {n : Nat} (h : n ≤ 1000) : (ScriptNum.serialize n).length ≤ 4 := ScriptNum.serialize_length_4 (n : Int) (by omega) (by omega)

private theorem findAndDeleteAux_length_le (b : List UInt8) (hb : b.length > 0) (s : List UInt8) (nFound : Nat) (out : List UInt8) :
    (findAndDeleteAux b hb s nFound out).2.length ≤ out.length + s.length := by
  induction hn : s.length using Nat.strongRecOn generalizing s nFound out with | ind n ih =>
    unfold findAndDeleteAux; have hsp := stripPrefixLoop_le b hb s nFound; dsimp only; split; · simp only [List.length_append]; omega
    next op pd rest hgop =>
      have hlt_p := getScriptOp_rest_lt hgop
      have hrec := ih rest.length (by omega) rest (stripPrefixLoop b hb s nFound).1 (out ++ (stripPrefixLoop b hb s nFound).2.take ((stripPrefixLoop b hb s nFound).2.length - rest.length)) rfl
      simp only [List.length_append, List.length_take] at hrec; omega

private theorem findAndDelete_length_le (sc sub : List UInt8) : (findAndDelete sc sub).2.length ≤ sc.length := by
  unfold findAndDelete; split; · next hb => have h := findAndDeleteAux_length_le sub hb sc 0 []; simp only [List.length_nil, Nat.zero_add] at h; dsimp only; split; exact h; exact Nat.le_refl _
  exact Nat.le_refl _

private theorem removeAt_mem {α : Type} {k : Nat} {x : α} {xs : List α} (h : x ∈ removeAt k xs) : x ∈ xs := by
  induction xs generalizing k with | nil => simp [removeAt] at h | cons a r ih => cases k with | zero => exact List.mem_cons_of_mem a h | succ k' => simp only [removeAt, List.mem_cons] at h ⊢; rcases h with rfl | hr; exact Or.inl rfl; exact Or.inr (ih hr)

private theorem removeAt_length_le {α : Type} (k : Nat) (xs : List α) : (removeAt k xs).length ≤ xs.length := by
  induction xs generalizing k with | nil => simp [removeAt] | cons _ r ih => cases k with | zero => simp [removeAt] | succ k' => simp only [removeAt, List.length_cons]; have := ih k'; omega

private theorem getD_mem_of_lt {α : Type} {k : Nat} {xs : List α} {d : α} (h : k < xs.length) : xs.getD k d ∈ xs := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]; exact List.getElem_mem h

private theorem opPartition_add_totalBytes (a b : OpPartition) : (OpPartition.add a b).totalBytes = a.totalBytes + b.totalBytes := by
  unfold OpPartition.add OpPartition.totalBytes; dsimp only; omega

private theorem getScriptOp_bytes_consumed {rem : List UInt8} {op : UInt8} {pushData rest : List UInt8} (h : getScriptOp rem = .ok op pushData rest) :
    rest.length + 1 + pushData.length ≤ rem.length := by
  cases rem with
  | nil => simp [getScriptOp] at h
  | cons b r =>
    simp only [getScriptOp] at h; by_cases hle : b ≤ 0x4e
    · simp only [hle, ↓reduceIte] at h
      split at h
      · split at h; · cases h
        cases h; simp [List.length_drop, List.length_take]; omega
      · split at h
        · cases r with | nil => cases h | cons _ _ => simp only at h; split at h; · cases h
                                                      cases h; simp [List.length_drop, List.length_take]; omega
        · split at h
          · cases r with | nil => cases h | cons _ r1 => cases r1 with | nil => cases h | cons _ _ => simp only at h; split at h; · cases h
                                                                                                      cases h; simp [List.length_drop, List.length_take]; omega
          · cases r with | nil => cases h | cons _ r1 => cases r1 with | nil => cases h | cons _ r2 => cases r2 with | nil => cases h | cons _ r3 => cases r3 with
              | nil => cases h | cons _ _ => simp only at h; split at h; · cases h
                                             cases h; simp [List.length_drop, List.length_take]; omega
    · simp only [hle, ↓reduceIte] at h; cases h; simp

private theorem opPartition_single_totalBytes_le (op : UInt8) (len : Nat) : (OpPartition.single op len).totalBytes ≤ 1 + len := by
  unfold OpPartition.single OpPartition.totalBytes; cases classifyOp op <;> dsimp only <;> omega

private theorem classifyOp_gt60 (op : UInt8) (h1 : classifyOp op ≠ .push) (h2 : classifyOp op ≠ .other) : op > 0x60 :=
  (show ∀ k : UInt8, classifyOp k ≠ .push → classifyOp k ≠ .other → k > 0x60 by decide) op h1 h2

private structure CostBound (c c' d : Cost) : Prop where
  ge : c.steps ≤ c'.steps ∧ c.sha256Bytes ≤ c'.sha256Bytes ∧ c.sha256Calls ≤ c'.sha256Calls ∧ c.ripemd160Bytes ≤ c'.ripemd160Bytes ∧ c.ripemd160Calls ≤ c'.ripemd160Calls ∧
       c.sha1Bytes ≤ c'.sha1Bytes ∧ c.sha1Calls ≤ c'.sha1Calls ∧ c.ecdsaChecks ≤ c'.ecdsaChecks ∧ c.schnorrChecks ≤ c'.schnorrChecks ∧ c.findAndDeleteBytes ≤ c'.findAndDeleteBytes ∧ c.stackCopyBytes ≤ c'.stackCopyBytes
  le : c'.steps ≤ c.steps + d.steps ∧ c'.sha256Bytes ≤ c.sha256Bytes + d.sha256Bytes ∧ c'.sha256Calls ≤ c.sha256Calls + d.sha256Calls ∧ c'.ripemd160Bytes ≤ c.ripemd160Bytes + d.ripemd160Bytes ∧
       c'.ripemd160Calls ≤ c.ripemd160Calls + d.ripemd160Calls ∧ c'.sha1Bytes ≤ c.sha1Bytes + d.sha1Bytes ∧ c'.sha1Calls ≤ c.sha1Calls + d.sha1Calls ∧ c'.ecdsaChecks ≤ c.ecdsaChecks + d.ecdsaChecks ∧
       c'.schnorrChecks ≤ c.schnorrChecks + d.schnorrChecks ∧ c'.findAndDeleteBytes ≤ c.findAndDeleteBytes + d.findAndDeleteBytes ∧ c'.stackCopyBytes ≤ c.stackCopyBytes + d.stackCopyBytes
  tap_eq : c'.tapTweaks = c.tapTweaks
  pkp_eq : c'.pubkeyParses + c.ecdsaChecks + c.schnorrChecks = c.pubkeyParses + c'.ecdsaChecks + c'.schnorrChecks
  cur_eq : c'.curAllocBytes = c.curAllocBytes
  peak_eq : c'.peakAllocBytes = c.peakAllocBytes

private theorem CostBound.zero_mono (c d : Cost) : CostBound c c d :=
  ⟨⟨Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩,
   ⟨Nat.le_add_right _ _, Nat.le_add_right _ _, Nat.le_add_right _ _, Nat.le_add_right _ _, Nat.le_add_right _ _, Nat.le_add_right _ _, Nat.le_add_right _ _, Nat.le_add_right _ _, Nat.le_add_right _ _, Nat.le_add_right _ _, Nat.le_add_right _ _⟩, rfl, rfl, rfl, rfl⟩

private theorem CostBound.weaken {c c' d1 d2 : Cost} (h : CostBound c c' d1)
    (hle : d1.steps ≤ d2.steps ∧ d1.sha256Bytes ≤ d2.sha256Bytes ∧ d1.sha256Calls ≤ d2.sha256Calls ∧ d1.ripemd160Bytes ≤ d2.ripemd160Bytes ∧ d1.ripemd160Calls ≤ d2.ripemd160Calls ∧
           d1.sha1Bytes ≤ d2.sha1Bytes ∧ d1.sha1Calls ≤ d2.sha1Calls ∧ d1.ecdsaChecks ≤ d2.ecdsaChecks ∧ d1.schnorrChecks ≤ d2.schnorrChecks ∧ d1.findAndDeleteBytes ≤ d2.findAndDeleteBytes ∧ d1.stackCopyBytes ≤ d2.stackCopyBytes) :
    CostBound c c' d2 := by
  rcases h.le with ⟨_, _, _, _, _, _, _, _, _, _, _⟩; rcases hle with ⟨_, _, _, _, _, _, _, _, _, _, _⟩
  exact ⟨h.ge, ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩, h.tap_eq, h.pkp_eq, h.cur_eq, h.peak_eq⟩

private theorem CostBound.trans {c0 c1 c2 d1 d2 : Cost} (ha : CostBound c0 c1 d1) (hb : CostBound c1 c2 d2) : CostBound c0 c2 (Cost.add d1 d2) := by
  rcases ha.ge with ⟨_, _, _, _, _, _, _, _, _, _, _⟩; rcases hb.ge with ⟨_, _, _, _, _, _, _, _, _, _, _⟩
  rcases ha.le with ⟨_, _, _, _, _, _, _, _, _, _, _⟩; rcases hb.le with ⟨_, _, _, _, _, _, _, _, _, _, _⟩
  exact ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩,
    ⟨by dsimp [Cost.add]; omega, by dsimp [Cost.add]; omega, by dsimp [Cost.add]; omega, by dsimp [Cost.add]; omega, by dsimp [Cost.add]; omega, by dsimp [Cost.add]; omega,
     by dsimp [Cost.add]; omega, by dsimp [Cost.add]; omega, by dsimp [Cost.add]; omega, by dsimp [Cost.add]; omega, by dsimp [Cost.add]; omega⟩,
    hb.tap_eq.trans ha.tap_eq, by have := ha.pkp_eq; have := hb.pkp_eq; omega, hb.cur_eq.trans ha.cur_eq, hb.peak_eq.trans ha.peak_eq⟩

private theorem CostBound.of_tick (c : Cost) (n : Nat) : CostBound c (tick n c).2 { steps := n } := by
  refine ⟨⟨by simp [tick], Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩, ⟨by simp [tick], Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩, rfl, rfl, rfl, rfl⟩

private theorem CostBound.of_tickSha256 (c : Cost) (b k : Nat) : CostBound c (tickSha256 b k c).2 { sha256Bytes := b, sha256Calls := k } := by
  refine ⟨⟨Nat.le_refl _, by simp [tickSha256], by simp [tickSha256], Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩, ⟨Nat.le_refl _, by simp [tickSha256], by simp [tickSha256], Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩, rfl, rfl, rfl, rfl⟩

private theorem CostBound.of_tickEcdsa (c : Cost) (n : Nat) : CostBound c (tickEcdsa n c).2 { ecdsaChecks := n } := by
  refine ⟨⟨Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, by simp [tickEcdsa], Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩, ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, by simp [tickEcdsa], Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩, rfl, by simp [tickEcdsa]; omega, rfl, rfl⟩

private theorem CostBound.of_tickSchnorr (c : Cost) (n : Nat) : CostBound c (tickSchnorr n c).2 { schnorrChecks := n } := by
  refine ⟨⟨Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, by simp [tickSchnorr], Nat.le_refl _, Nat.le_refl _⟩, ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, by simp [tickSchnorr], Nat.le_refl _, Nat.le_refl _⟩, rfl, by simp [tickSchnorr]; omega, rfl, rfl⟩

private theorem CostBound.of_tickFindAndDelete (c : Cost) (n : Nat) : CostBound c (tickFindAndDelete n c).2 { findAndDeleteBytes := n } := by
  refine ⟨⟨Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, by simp [tickFindAndDelete], Nat.le_refl _⟩, ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, by simp [tickFindAndDelete], Nat.le_refl _⟩, rfl, rfl, rfl, rfl⟩

private theorem CostBound.of_else_ticks (c : Cost) (scp : Nat) (hw hc : Nat × Nat × Nat) :
    CostBound c ((do tickStackCopy scp; tickSha256 hw.1 hc.1; tickRipemd160 hw.2.1 hc.2.1; tickSha1 hw.2.2 hc.2.2) (tick 1 c).2).2
      { steps := 1, sha256Bytes := hw.1, sha256Calls := hc.1, ripemd160Bytes := hw.2.1, ripemd160Calls := hc.2.1, sha1Bytes := hw.2.2, sha1Calls := hc.2.2, stackCopyBytes := scp } := by
  simp only [Bind.bind, tick, tickStackCopy, tickSha256, tickRipemd160, tickSha1]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, ?_⟩, rfl, rfl, rfl, rfl⟩ <;> (dsimp only; omega)

private theorem txOutSize_mem_le_voutPayloadSize {o : TxOut} {vout : List TxOut} (h : o ∈ vout) : txOutSize o ≤ voutPayloadSize vout := by
  unfold voutPayloadSize; induction vout with | nil => cases h | cons x r ih => simp only [List.foldl_cons, Nat.zero_add]; rw [foldl_add_shift txOutSize r (txOutSize x)]; rcases List.mem_cons.mp h with rfl | hr; omega; have := ih hr; omega

private theorem sighashPerCheckCap_mono {tx : Tx} {nIn : Nat} {sv : SigVersion} {txdata : Option PrecomputedTxData} {a b : Nat} (h : a ≤ b) :
    sighashPerCheckCap tx nIn sv txdata a ≤ sighashPerCheckCap tx nIn sv txdata b := by
  have := compactSizeLen_mono h; unfold sighashPerCheckCap; cases sv <;> dsimp only <;> omega

private theorem ite_zero_le (p : Prop) [Decidable p] (a : Nat) : (if p then a else 0) ≤ a := by split <;> omega

private theorem bip143UncachedExtraBytes_le (tx : Tx) (nIn : Nat) (h : Int32) (txdata : Option PrecomputedTxData) (hv : validPrevoutHashes tx) :
    bip143UncachedExtraBytes tx nIn h txdata ≤ if bip143CacheReady txdata then singleOutHashBytes tx nIn else txBaseSize tx + 96 := by
  have hpre := precompute_bip143_input_bytes_le tx hv
  suffices ∀ cr : Bool,
      (if !isAnyoneCanPay h && !cr then (getPrevoutsBytes tx).length + 32 else 0) +
      (if !isAnyoneCanPay h && !isHashSingle h && !isHashNone h && !cr then (getSequencesBytes tx).length + 32 else 0) +
      (if !isHashSingle h && !isHashNone h && !cr then (getOutputsBytes tx).length + 32
       else if isHashSingle h && decide (nIn < tx.vout.length) then match tx.vout[nIn]? with | some to_ => (serTxOut to_).length + 32 | none => 0
       else 0) ≤ if cr then singleOutHashBytes tx nIn else txBaseSize tx + 96 from this (bip143CacheReady txdata)
  intro cr; cases cr with
  | true => simp only [Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]; split; · unfold singleOutHashBytes; cases tx.vout[nIn]? with | none => exact Nat.le_refl 0 | some to_ => simp [serTxOut_length]
            exact Nat.zero_le _
  | false =>
    simp only [Bool.not_false, Bool.and_true, Bool.false_eq_true, ↓reduceIte]
    have := ite_zero_le ((!isAnyoneCanPay h) = true) ((getPrevoutsBytes tx).length + 32)
    have := ite_zero_le ((!isAnyoneCanPay h && !isHashSingle h && !isHashNone h) = true) ((getSequencesBytes tx).length + 32)
    have : (if (!isHashSingle h && !isHashNone h) = true then (getOutputsBytes tx).length + 32 else if (isHashSingle h && decide (nIn < tx.vout.length)) = true then match tx.vout[nIn]? with | some to_ => (serTxOut to_).length + 32 | none => 0 else 0) ≤ (getOutputsBytes tx).length + 32 := by
      split; · exact Nat.le_refl _
      split; · cases hg : tx.vout[nIn]? with | none => exact Nat.zero_le _ | some to_ => dsimp only; rw [serTxOut_length, getOutputsBytes_length]; have := txOutSize_mem_le_voutPayloadSize (List.mem_of_getElem? hg); omega
      exact Nat.zero_le _
    omega

private theorem bip143UncachedExtraCalls_le (tx : Tx) (nIn : Nat) (h : Int32) (txdata : Option PrecomputedTxData) :
    bip143UncachedExtraCalls tx nIn h txdata ≤ if bip143CacheReady txdata then 2 else 6 := by
  suffices ∀ cr : Bool,
      (if !isAnyoneCanPay h && !cr then 2 else 0) + (if !isAnyoneCanPay h && !isHashSingle h && !isHashNone h && !cr then 2 else 0) +
      (if !isHashSingle h && !isHashNone h && !cr then 2 else if isHashSingle h && decide (nIn < tx.vout.length) then match tx.vout[nIn]? with | some _ => 2 | none => 0 else 0) ≤ if cr then 2 else 6 from this (bip143CacheReady txdata)
  intro cr; cases cr with
  | true => simp only [Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]; split; · cases tx.vout[nIn]? <;> simp
            exact Nat.zero_le _
  | false =>
    simp only [Bool.not_false, Bool.and_true, Bool.false_eq_true, ↓reduceIte]
    have := ite_zero_le ((!isAnyoneCanPay h) = true) 2; have := ite_zero_le ((!isAnyoneCanPay h && !isHashSingle h && !isHashNone h) = true) 2
    have : (if (!isHashSingle h && !isHashNone h) = true then 2 else if (isHashSingle h && decide (nIn < tx.vout.length)) = true then match tx.vout[nIn]? with | some _ => 2 | none => 0 else 0) ≤ 2 := by
      split; · exact Nat.le_refl _
      split; · cases tx.vout[nIn]? <;> simp
      exact Nat.zero_le _
    omega

private theorem signatureHashCost_bound (sc : List UInt8) (tx : Tx) (nIn : Nat) (h : Int32) (amount : Int64) (sv : SigVersion)
    (txdata : Option PrecomputedTxData) (shc : SigHashCache) (c : Cost) (hv : validPrevoutHashes tx) (hpre : ValidPrecomputedHashes txdata) (hsv : sv = .base ∨ sv = .witnessV0) :
    CostBound c (signatureHashCost sc tx nIn h amount sv txdata shc c).2 { sha256Bytes := sighashPerCheckCap tx nIn sv txdata sc.length, sha256Calls := if sv == .witnessV0 then (if bip143CacheReady txdata then 4 else 8) else 2 } := by
  have hc2 : 2 ≤ if sv == .witnessV0 then (if bip143CacheReady txdata then 4 else 8) else 2 := by cases sv <;> (try cases bip143CacheReady txdata) <;> decide
  have hb36 : 36 ≤ sighashPerCheckCap tx nIn sv txdata sc.length := by unfold sighashPerCheckCap; cases sv <;> dsimp only <;> omega
  unfold signatureHashCost; split; · exact CostBound.zero_mono c _
  next hnot => cases shc.load h sc with
    | some _ => apply (CostBound.of_tickSha256 c 36 2).weaken; dsimp only; omega
    | none =>
      apply (CostBound.of_tickSha256 c _ _).weaken; dsimp only
      refine ⟨Nat.le_refl _, ?_, ?_, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩
      · rcases hsv with rfl | rfl
        · have hsok : !(isHashSingle h && decide (nIn ≥ tx.vout.length)) := by simp only [show (SigVersion.base != .witnessV0) = true by decide, Bool.true_and, Bool.not_eq_true'] at hnot ⊢; exact Bool.eq_false_iff.mpr hnot
          have := legacyPreimageBody_length_le sc tx nIn h hv hsok; unfold sighashPerCheckCap preimageBody; simp only [show (SigVersion.base == .witnessV0) = false by decide, Bool.false_eq_true, ↓reduceIte]; omega
        · have := bip143UncachedExtraBytes_le tx nIn h txdata hv; have := bip143PreimageBody_length sc tx nIn h amount txdata hv hpre; unfold sighashPerCheckCap preimageBody; simp only [beq_self_eq_true, ↓reduceIte]; omega
      · rcases hsv with rfl | rfl
        · simp only [show (SigVersion.base == .witnessV0) = false by decide, Bool.false_eq_true, ↓reduceIte]; omega
        · have hex := bip143UncachedExtraCalls_le tx nIn h txdata; simp only [beq_self_eq_true, ↓reduceIte]; cases hcr : bip143CacheReady txdata <;> (simp only [hcr, Bool.false_eq_true, ↓reduceIte] at hex ⊢; omega)

private theorem signatureHashSchnorrWith_execdata (ss0 : HashWriter) (ed : ExecData) (tx : Tx)
    (inPos : Nat) (ht : UInt8) (sv : SigVersion) (pre : PrecomputedTxData) (sh : List UInt8) (ed' : ExecData)
    (h : signatureHashSchnorrWith ss0 ed tx inPos ht sv pre = some (sh, ed')) :
    ed'.validationWeightLeft = ed.validationWeightLeft ∧ (ed.outputHash.isNone = false → ed'.outputHash.isNone = false) ∧
    (((if ht == 0 then 1 else ht &&& 3) == 3 && decide (inPos < tx.vout.length)) = true → ed'.outputHash.isNone = false) := by
  unfold signatureHashSchnorrWith at h
  cases sv with
  | base | witnessV0 => cases h
  | taproot | tapscript =>
    dsimp only at h
    by_cases c1 : (!(pre.bip341Ready && pre.spentOutputsReady)) = true; · simp only [c1, ↓reduceIte] at h; cases h
    simp only [Bool.eq_false_iff.mpr c1, Bool.false_eq_true, ↓reduceIte] at h
    by_cases c2 : (!isValidSchnorrHashType ht) = true; · simp only [c2, ↓reduceIte] at h; cases h
    simp only [Bool.eq_false_iff.mpr c2, Bool.false_eq_true, ↓reduceIte] at h
    by_cases c3 : inPos ≥ tx.vin.length; · simp only [c3, ↓reduceIte] at h; cases h
    simp only [c3, ↓reduceIte] at h
    by_cases h3 : ((if ht == 0 then 1 else ht &&& 3) == 3) = true
    · simp only [h3, ↓reduceIte] at h
      by_cases c5 : inPos ≥ tx.vout.length; · simp only [c5, ↓reduceIte] at h; cases h
      simp only [c5, ↓reduceIte] at h
      cases ho : ed.outputHash with
      | some oh => simp only [ho] at h; cases h; exact ⟨rfl, fun _ => by simp [ho], fun _ => by simp [ho]⟩
      | none => simp only [ho] at h; cases hvo : tx.vout[inPos]? with
        | none => simp only [hvo] at h; cases h | some to_ => simp only [hvo] at h; cases h; exact ⟨rfl, fun _ => rfl, fun _ => rfl⟩
    · simp only [Bool.eq_false_iff.mpr h3, Bool.false_eq_true, ↓reduceIte] at h; cases h
      exact ⟨rfl, fun h1 => h1, fun h2 => by simp only [Bool.eq_false_iff.mpr h3, Bool.false_and] at h2; cases h2⟩

private theorem signatureHashSchnorrCost_bound (ed : ExecData) (tx : Tx) (inPos : Nat) (ht : UInt8) (sv : SigVersion) (pre : PrecomputedTxData) (c : Cost) (hv : validPrevoutHashes tx) :
    let res := signatureHashSchnorrCost ed tx inPos ht sv pre c
    let singleExtra := if ed.outputHash.isNone && ((if ht == 0 then 1 else ht &&& 3) == 3) && decide (inPos < tx.vout.length) then singleOutHashBytes tx inPos else 0
    CostBound c res.2 { sha256Bytes := 176 + tapSpentCap (some pre) inPos + singleExtra, sha256Calls := 2 } ∧
    (176 + tapSpentCap (some pre) inPos + singleExtra ≤ tapSighashPerCheckCap tx inPos (some pre)) ∧
    (∀ sh ed', res.1 = some (sh, ed') → ed'.validationWeightLeft = ed.validationWeightLeft ∧ (ed.outputHash.isNone = false → ed'.outputHash.isNone = false) ∧ (singleExtra > 0 → ed'.outputHash.isNone = false)) := by
  refine ⟨?_, ?_, ?_⟩
  · have hbody : ∀ extB : Nat, extB ≤ 37 →
        ((64 + 10) + (if (ht &&& 0x80) != 0x80 then 128 + 4 else match tx.vin[inPos]?, pre.spentOutputs[inPos]? with | some ti, some so => (serOutPoint ti.prevout).length + (serTxOut so).length + 4 | _, _ => 0) +
         (if (if ht == 0 then 1 else ht &&& 3) == 1 then 32 else 0) + 1 + (if ed.annexPresent then 32 else 0) +
         (if (if ht == 0 then 1 else ht &&& 3) == 3 && inPos < tx.vout.length then match ed.outputHash with | some _ => 32 | none => match tx.vout[inPos]? with | some to_ => (serTxOut to_).length + 32 | none => 0 else 0) + extB) ≤
        176 + tapSpentCap (some pre) inPos + (if ed.outputHash.isNone && ((if ht == 0 then 1 else ht &&& 3) == 3) && decide (inPos < tx.vout.length) then singleOutHashBytes tx inPos else 0) := by
      intro extB hext
      have hin : (if ((ht &&& 0x80) != 0x80) = true then 128 + 4 else match tx.vin[inPos]?, pre.spentOutputs[inPos]? with | some ti, some so => (serOutPoint ti.prevout).length + (serTxOut so).length + 4 | _, _ => 0) ≤ tapSpentCap (some pre) inPos := by
        unfold tapSpentCap; dsimp only; split; · cases pre.spentOutputs[inPos]? <;> dsimp only <;> omega
        cases hti : tx.vin[inPos]? with | none => cases pre.spentOutputs[inPos]? <;> simp | some ti => cases hso : pre.spentOutputs[inPos]? with
          | none => simp
          | some so =>
            have h1 : (serOutPoint ti.prevout).length = 36 := by simp [serOutPoint, le32bytes, hv ti (List.mem_of_getElem? hti)]
            dsimp only; rw [h1, serTxOut_length]; exact Nat.le_trans (by omega : 36 + txOutSize so + 4 ≤ 40 + txOutSize so) (Nat.le_max_right _ _)
      have := ite_zero_le (ed.annexPresent = true) 32
      have hos : (if ((if ht == 0 then 1 else ht &&& 3) == 1) = true then 32 else 0) +
          (if (((if ht == 0 then 1 else ht &&& 3) == 3) && decide (inPos < tx.vout.length)) = true then match ed.outputHash with | some _ => 32 | none => match tx.vout[inPos]? with | some to_ => (serTxOut to_).length + 32 | none => 0 else 0) ≤
          32 + (if ed.outputHash.isNone && ((if ht == 0 then 1 else ht &&& 3) == 3) && decide (inPos < tx.vout.length) then singleOutHashBytes tx inPos else 0) := by
        by_cases h3 : (((if ht == 0 then 1 else ht &&& 3) == 3) && decide (inPos < tx.vout.length)) = true
        · simp only [Bool.and_eq_true] at h3; have hne1 : ((if ht == 0 then 1 else ht &&& 3) == 1) = false := by rw [show (if ht == 0 then 1 else ht &&& 3) = 3 by simpa using h3.1]; decide
          simp only [hne1, Bool.false_eq_true, ↓reduceIte, h3.1, h3.2, Bool.and_true]
          cases ed.outputHash with | some _ => simp | none => simp only [Option.isNone_none, ↓reduceIte]; unfold singleOutHashBytes; cases tx.vout[inPos]? with | none => simp | some to_ => dsimp only; rw [serTxOut_length]; omega
        · simp only [Bool.eq_false_iff.mpr h3, Bool.false_eq_true, ↓reduceIte]; have := ite_zero_le (((if ht == 0 then 1 else ht &&& 3) == 1) = true) 32; omega
      omega
    unfold signatureHashSchnorrCost
    cases sv with
    | base | witnessV0 => exact CostBound.zero_mono c _
    | taproot | tapscript =>
      dsimp only; split; · exact CostBound.zero_mono c _
      apply (CostBound.of_tickSha256 c _ _).weaken; dsimp only
      refine ⟨Nat.le_refl _, hbody _ (by split <;> omega), ?_, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩
      by_cases h3 : (((if ht == 0 then 1 else ht &&& 3) == 3) && decide (inPos < tx.vout.length)) = true
      · simp only [h3, ↓reduceIte]; cases ed.outputHash with | some _ => dsimp only; omega | none => cases tx.vout[inPos]? <;> (dsimp only; omega)
      · simp only [Bool.eq_false_iff.mpr h3, Bool.false_eq_true, ↓reduceIte]; omega
  · have := ite_zero_le ((ed.outputHash.isNone && ((if ht == 0 then 1 else ht &&& 3) == 3) && decide (inPos < tx.vout.length)) = true) (singleOutHashBytes tx inPos)
    unfold tapSighashPerCheckCap tapSpentCap; dsimp only; cases pre.spentOutputs[inPos]? <;> dsimp only <;> omega
  · intro sh ed' h; rw [signatureHashSchnorrCost_val_eq] at h; have ⟨w1, w2, w3⟩ := signatureHashSchnorrWith_execdata _ ed tx inPos ht sv pre sh ed' h
    refine ⟨w1, w2, fun hpos => ?_⟩
    by_cases hcond : (ed.outputHash.isNone && ((if ht == 0 then 1 else ht &&& 3) == 3) && decide (inPos < tx.vout.length)) = true
    · simp only [Bool.and_eq_true] at hcond; exact w3 (by simp only [hcond.1.2, hcond.2, Bool.and_self])
    · simp only [Bool.eq_false_iff.mpr hcond, Bool.false_eq_true, ↓reduceIte] at hpos; omega

private theorem realCostChecker_checkECDSA_bound (tx : Tx) (nIn : Nat) (amount : Int64)
    (txdata : Option PrecomputedTxData) (sig pk sc : List UInt8) (sv : SigVersion) (shc : SigHashCache) (c : Cost)
    (hv : validPrevoutHashes tx) (hpre : ValidPrecomputedHashes txdata) (hsv : sv = .base ∨ sv = .witnessV0) :
    CostBound c ((realCostChecker tx nIn amount txdata).checkECDSA sig pk sc sv shc c).2
      { sha256Bytes := sighashPerCheckCap tx nIn sv txdata sc.length
        sha256Calls := if sv == .witnessV0 then (if bip143CacheReady txdata then 4 else 8) else 2, ecdsaChecks := 1 } := by
  unfold realCostChecker; dsimp only
  split; · exact CostBound.zero_mono c _
  split; · exact CostBound.zero_mono c _
  split; · exact CostBound.zero_mono c _
  have hsh := signatureHashCost_bound sc tx nIn (Int32.ofInt (sig.getLastD 0).toNat) amount sv txdata shc c hv hpre hsv
  simpa [Bind.bind, Pure.pure, Cost.add] using hsh.trans (CostBound.of_tickEcdsa _ 1)

private theorem realCostChecker_checkSchnorr_bound (tx : Tx) (nIn : Nat) (amount : Int64)
    (txdata : Option PrecomputedTxData) (sig pk : List UInt8) (sv : SigVersion) (ed : ExecData) (c : Cost) (hv : validPrevoutHashes tx) :
    let res := (realCostChecker tx nIn amount txdata).checkSchnorr sig pk sv ed c
    CostBound c res.2 { sha256Bytes := 176 + tapSpentCap txdata nIn + (if ed.outputHash.isNone then singleOutHashBytes tx nIn else 0), sha256Calls := 2, schnorrChecks := 1 } ∧
    (∀ ed', res.1 = .ok ed' → ed'.validationWeightLeft = ed.validationWeightLeft ∧ (ed.outputHash.isNone = false → ed'.outputHash.isNone = false) ∧
      (ed'.outputHash.isNone = true → res.2.sha256Bytes ≤ c.sha256Bytes + 176 + tapSpentCap txdata nIn)) := by
  unfold realCostChecker; dsimp only; split; · exact ⟨CostBound.zero_mono c _, fun _ h => by cases h⟩
  cases parseSchnorrSig sig with
  | badSize | badHashType => exact ⟨CostBound.zero_mono c _, fun _ h => by cases h⟩
  | ok sig64 ht => cases txdata with
    | none => exact ⟨CostBound.zero_mono c _, fun _ h => by cases h⟩
    | some pre =>
      simp only [Bind.bind, Pure.pure]
      have ⟨hsh, _, hwt0⟩ := signatureHashSchnorrCost_bound ed tx nIn ht sv pre c hv
      have hse_le : (if ed.outputHash.isNone && ((if ht == 0 then 1 else ht &&& 3) == 3) && decide (nIn < tx.vout.length) then singleOutHashBytes tx nIn else 0) ≤
          if ed.outputHash.isNone then singleOutHashBytes tx nIn else 0 := by
        cases h0 : ed.outputHash.isNone; · simp
        simp only [Bool.true_and, ↓reduceIte]; exact ite_zero_le _ _
      cases hres : (signatureHashSchnorrCost ed tx nIn ht sv pre c).1 with
      | none => exact ⟨by apply hsh.weaken; dsimp only; omega, fun _ h => by simp only at h; cases h⟩
      | some p =>
        rcases p with ⟨sh, ed'⟩; have ⟨w1, w2, w3⟩ := hwt0 sh ed' hres
        have hcomp : CostBound c (tickSchnorr 1 (signatureHashSchnorrCost ed tx nIn ht sv pre c).2).2
            { sha256Bytes := 176 + tapSpentCap (some pre) nIn + (if ed.outputHash.isNone then singleOutHashBytes tx nIn else 0), sha256Calls := 2, schnorrChecks := 1 } := by
          apply (hsh.trans (CostBound.of_tickSchnorr _ 1)).weaken; dsimp only [Cost.add]; omega
        by_cases hvs : Secp256k1.verifySchnorr sig64 pk sh = true
        · refine ⟨by simp only [hvs, ↓reduceIte]; exact hcomp, fun ed'' h => ?_⟩
          simp only [hvs, ↓reduceIte] at h; cases h; refine ⟨w1, w2, fun hnone => ?_⟩
          have hse0 : (if ed.outputHash.isNone && ((if ht == 0 then 1 else ht &&& 3) == 3) && decide (nIn < tx.vout.length) then singleOutHashBytes tx nIn else 0) = 0 := by
            by_cases hp : (if ed.outputHash.isNone && ((if ht == 0 then 1 else ht &&& 3) == 3) && decide (nIn < tx.vout.length) then singleOutHashBytes tx nIn else 0) > 0
            · have := w3 hp; rw [hnone] at this; cases this
            · omega
          have := hsh.le.2.1; simp only [hvs, ↓reduceIte, tickSchnorr] at this ⊢; omega
        · have hvsf := Bool.eq_false_iff.mpr hvs
          exact ⟨by simp only [hvsf, Bool.false_eq_true, ↓reduceIte]; exact hcomp, fun _ h => by simp only [hvsf, Bool.false_eq_true, ↓reduceIte] at h; cases h⟩

theorem realCostChecker_checkSchnorr_full_bounds (tx : Tx) (nIn : Nat) (amount : Int64)
    (txdata : Option PrecomputedTxData) (sig pk : List UInt8) (sv : SigVersion) (ed : ExecData) (c : Cost) (hv : validPrevoutHashes tx) :
    let res := (realCostChecker tx nIn amount txdata).checkSchnorr sig pk sv ed c
    let c' := res.2
    c'.steps = c.steps ∧ c.sha256Bytes ≤ c'.sha256Bytes ∧ c'.sha256Bytes ≤ c.sha256Bytes + tapSighashPerCheckCap tx nIn txdata ∧
    c.sha256Calls ≤ c'.sha256Calls ∧ c'.sha256Calls ≤ c.sha256Calls + 2 ∧ c'.ripemd160Bytes = c.ripemd160Bytes ∧
    c'.ripemd160Calls = c.ripemd160Calls ∧ c'.sha1Bytes = c.sha1Bytes ∧ c'.sha1Calls = c.sha1Calls ∧
    c'.ecdsaChecks = c.ecdsaChecks ∧ c.schnorrChecks ≤ c'.schnorrChecks ∧ c'.schnorrChecks ≤ c.schnorrChecks + 1 ∧
    c'.tapTweaks = c.tapTweaks ∧ c'.pubkeyParses + c.schnorrChecks = c.pubkeyParses + c'.schnorrChecks ∧
    c'.findAndDeleteBytes = c.findAndDeleteBytes ∧ c'.stackCopyBytes = c.stackCopyBytes ∧
    c'.curAllocBytes = c.curAllocBytes ∧ c'.peakAllocBytes = c.peakAllocBytes ∧
    (∀ ed', res.1 = .ok ed' → ed'.validationWeightLeft = ed.validationWeightLeft) := by
  have ⟨hb, hwt⟩ := realCostChecker_checkSchnorr_bound tx nIn amount txdata sig pk sv ed c hv
  rcases hb.ge with ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11⟩; rcases hb.le with ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11⟩
  dsimp only at l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11
  have hcap : 176 + tapSpentCap txdata nIn + (if ed.outputHash.isNone then singleOutHashBytes tx nIn else 0) ≤ tapSighashPerCheckCap tx nIn txdata := by
    have := ite_zero_le (ed.outputHash.isNone = true) (singleOutHashBytes tx nIn)
    unfold tapSighashPerCheckCap tapSpentCap; cases txdata with | none => dsimp only; omega | some pre => dsimp only; cases pre.spentOutputs[nIn]? <;> dsimp only <;> omega
  exact ⟨by omega, g2, by omega, g3, l3, by omega, by omega, by omega, by omega, by omega, g9, l9, hb.tap_eq, by have := hb.pkp_eq; omega, by omega, by omega, hb.cur_eq, hb.peak_eq, fun ed' h => (hwt ed' h).1⟩

private theorem checkSignatureEncodingCost_bound (sig : List UInt8) (flags : VerifyFlags)
    (tx : Tx) (nIn : Nat) (amount : Int64) (txdata : Option PrecomputedTxData) (c : Cost) :
    CostBound c (checkSignatureEncodingCost sig flags (realCostChecker tx nIn amount txdata) c).2 { steps := 1 } := by
  unfold checkSignatureEncodingCost realCostChecker; dsimp only; simp only [Bind.bind, Pure.pure]
  split; · exact CostBound.zero_mono c _
  split; · exact CostBound.zero_mono c _
  split; · split; · exact CostBound.of_tick c 1
           split <;> exact CostBound.of_tick c 1
  split <;> exact CostBound.zero_mono c _

private theorem evalChecksigPreTapscriptCost_bound (sig pk codeSub : List UInt8) (flags : VerifyFlags)
    (tx : Tx) (nIn : Nat) (amount : Int64) (txdata : Option PrecomputedTxData) (sv : SigVersion) (shc : SigHashCache) (c : Cost)
    (hv : validPrevoutHashes tx) (hpre : ValidPrecomputedHashes txdata) (hsv : sv = .base ∨ sv = .witnessV0) :
    CostBound c (evalChecksigPreTapscriptCost sig pk codeSub flags (realCostChecker tx nIn amount txdata) sv shc c).2
      { steps := 1, sha256Bytes := sighashPerCheckCap tx nIn sv txdata codeSub.length
        sha256Calls := if sv == .witnessV0 then (if bip143CacheReady txdata then 4 else 8) else 2
        ecdsaChecks := 1, findAndDeleteBytes := if sv == .base then codeSub.length else 0 } := by
  have htail : ∀ (sc : List UInt8) (c1 : Cost) (hle : sc.length ≤ codeSub.length) (dfad : Nat)
      (hb1 : CostBound c c1 { findAndDeleteBytes := dfad }) (hdfad : dfad ≤ if sv == .base then codeSub.length else 0),
      CostBound c
        (((do let seRes ← checkSignatureEncodingCost sig flags (realCostChecker tx nIn amount txdata)
              match seRes with
              | .error e => pure (Except.error e)
              | .ok () => match checkPubKeyEncoding pk flags sv with
                | .error e => pure (Except.error e)
                | .ok () => do
                  let (fSuccess, shc') ← (realCostChecker tx nIn amount txdata).checkECDSA sig pk sc sv shc
                  if !fSuccess && flags.nullFail && !sig.isEmpty then pure (Except.error .sigNullFail) else pure (Except.ok (fSuccess, shc'))) : CostM _) c1).2
        { steps := 1, sha256Bytes := sighashPerCheckCap tx nIn sv txdata codeSub.length
          sha256Calls := if sv == .witnessV0 then (if bip143CacheReady txdata then 4 else 8) else 2
          ecdsaChecks := 1, findAndDeleteBytes := if sv == .base then codeSub.length else 0 } := by
    intro sc c1 hle dfad hb1 hdfad; simp only [Bind.bind, Pure.pure]
    have h12 := hb1.trans (checkSignatureEncodingCost_bound sig flags tx nIn amount txdata c1)
    cases (checkSignatureEncodingCost sig flags (realCostChecker tx nIn amount txdata) c1).1 with
    | error _ => apply h12.weaken; dsimp only [Cost.add]; omega
    | ok _ => cases checkPubKeyEncoding pk flags sv with
      | error _ => apply h12.weaken; dsimp only [Cost.add]; omega
      | ok _ =>
        have hec := realCostChecker_checkECDSA_bound tx nIn amount txdata sig pk sc sv shc
          (checkSignatureEncodingCost sig flags (realCostChecker tx nIn amount txdata) c1).2 hv hpre hsv
        have hcap := sighashPerCheckCap_mono (tx := tx) (nIn := nIn) (sv := sv) (txdata := txdata) hle
        have htot : CostBound c ((realCostChecker tx nIn amount txdata).checkECDSA sig pk sc sv shc
            (checkSignatureEncodingCost sig flags (realCostChecker tx nIn amount txdata) c1).2).2
            { steps := 1, sha256Bytes := sighashPerCheckCap tx nIn sv txdata codeSub.length
              sha256Calls := if sv == .witnessV0 then (if bip143CacheReady txdata then 4 else 8) else 2
              ecdsaChecks := 1, findAndDeleteBytes := if sv == .base then codeSub.length else 0 } := by
          apply (h12.trans hec).weaken; dsimp only [Cost.add]; omega
        dsimp only; split <;> exact htot
  unfold evalChecksigPreTapscriptCost
  by_cases hb : (sv == .base) = true
  · simp only [hb, ↓reduceIte]
    have hfd := findAndDelete_length_le codeSub (scriptPush sig)
    have htf := CostBound.of_tickFindAndDelete c codeSub.length
    rw [show ∀ (m : CostM Unit) (f : Unit → CostM (Except ScriptError (Bool × SigHashCache))) (c0 : Cost), (m >>= f) c0 = f (m c0).1 (m c0).2 from fun _ _ _ => rfl]
    split; · apply htf.weaken; dsimp only; omega
    have h := htail _ _ hfd codeSub.length htf (by simp [hb]); simp only [hb, ↓reduceIte] at h; exact h
  · have hbf := Bool.eq_false_iff.mpr hb; simp only [hbf, Bool.false_eq_true, ↓reduceIte]
    have h := htail codeSub c (Nat.le_refl _) 0 (CostBound.zero_mono c _) (Nat.zero_le _); rw [hbf] at h; exact h

private theorem findAndDeleteSigsCost_bound (sigs : List (List UInt8)) (sc : List UInt8) (flags : VerifyFlags) (sv : SigVersion) (c : Cost) :
    let res := findAndDeleteSigsCost sigs sc flags sv c
    CostBound c res.2 { findAndDeleteBytes := if sv == .base then sigs.length * sc.length else 0 } ∧ (∀ sc', res.1 = .ok sc' → sc'.length ≤ sc.length) := by
  induction sigs generalizing sc c with
  | nil => exact ⟨CostBound.zero_mono c _, fun _ h => by cases h; exact Nat.le_refl _⟩
  | cons sig rest ih =>
    unfold findAndDeleteSigsCost
    by_cases hb : (sv == .base) = true
    · simp only [hb, ↓reduceIte, Bind.bind, Pure.pure, List.length_cons]
      have hfd := findAndDelete_length_le sc (scriptPush sig); have htf := CostBound.of_tickFindAndDelete c sc.length
      split
      · exact ⟨by apply htf.weaken; dsimp only; rw [Nat.add_mul, Nat.one_mul]; omega, fun _ h => by cases h⟩
      · have ⟨hrec, hlen⟩ := ih (findAndDelete sc (scriptPush sig)).2 (tickFindAndDelete sc.length c).2
        simp only [hb, ↓reduceIte] at hrec; have := Nat.mul_le_mul_left rest.length hfd
        exact ⟨by apply (htf.trans hrec).weaken; dsimp only [Cost.add]; rw [Nat.add_mul, Nat.one_mul]; omega, fun sc' h => Nat.le_trans (hlen sc' h) hfd⟩
    · simp only [Bool.eq_false_iff.mpr hb, Bool.false_eq_true, ↓reduceIte]; simpa [Bool.eq_false_iff.mpr hb] using ih sc c

private theorem multisigLoopCost_bound (sigs pks : List (List UInt8)) (scriptCode : List UInt8)
    (flags : VerifyFlags) (tx : Tx) (nIn : Nat) (amount : Int64) (txdata : Option PrecomputedTxData) (sv : SigVersion) (shc : SigHashCache) (c : Cost)
    (hv : validPrevoutHashes tx) (hpre : ValidPrecomputedHashes txdata) (hsv : sv = .base ∨ sv = .witnessV0) :
    CostBound c (multisigLoopCost sigs pks scriptCode flags (realCostChecker tx nIn amount txdata) sv shc c).2
      { steps := pks.length, sha256Bytes := pks.length * sighashPerCheckCap tx nIn sv txdata scriptCode.length
        sha256Calls := pks.length * (if sv == .witnessV0 then (if bip143CacheReady txdata then 4 else 8) else 2), ecdsaChecks := pks.length } := by
  induction pks generalizing sigs shc c with
  | nil => cases sigs <;> exact CostBound.zero_mono c _
  | cons pk restPks ih => cases sigs with
    | nil => exact CostBound.zero_mono c _
    | cons sig restSigs =>
      unfold multisigLoopCost
      by_cases hgt : (sig :: restSigs).length > (pk :: restPks).length
      · simp only [hgt, ↓reduceIte, Pure.pure]; exact CostBound.zero_mono c _
      · simp only [hgt, ↓reduceIte, Bind.bind, Pure.pure]; simp only [List.length_cons]
        have hse := checkSignatureEncodingCost_bound sig flags tx nIn amount txdata c
        have hse_up : CostBound c (checkSignatureEncodingCost sig flags (realCostChecker tx nIn amount txdata) c).2
            { steps := restPks.length + 1, sha256Bytes := (restPks.length + 1) * sighashPerCheckCap tx nIn sv txdata scriptCode.length
              sha256Calls := (restPks.length + 1) * (if sv == .witnessV0 then (if bip143CacheReady txdata then 4 else 8) else 2), ecdsaChecks := restPks.length + 1 } := by
          apply hse.weaken; dsimp only; omega
        cases (checkSignatureEncodingCost sig flags (realCostChecker tx nIn amount txdata) c).1 with
        | error _ => exact hse_up
        | ok _ => cases checkPubKeyEncoding pk flags sv with
          | error _ => exact hse_up
          | ok _ =>
            dsimp only
            have h1 := hse.trans (realCostChecker_checkECDSA_bound tx nIn amount txdata sig pk scriptCode sv shc _ hv hpre hsv)
            have hmB : sighashPerCheckCap tx nIn sv txdata scriptCode.length + restPks.length * sighashPerCheckCap tx nIn sv txdata scriptCode.length =
                (restPks.length + 1) * sighashPerCheckCap tx nIn sv txdata scriptCode.length := by rw [Nat.add_mul, Nat.one_mul]; omega
            have hmC : (if sv == .witnessV0 then (if bip143CacheReady txdata then 4 else 8) else 2) + restPks.length * (if sv == .witnessV0 then (if bip143CacheReady txdata then 4 else 8) else 2) =
                (restPks.length + 1) * (if sv == .witnessV0 then (if bip143CacheReady txdata then 4 else 8) else 2) := by rw [Nat.add_mul, Nat.one_mul]; omega
            cases hres : (realCostChecker tx nIn amount txdata).checkECDSA sig pk scriptCode sv shc
                (checkSignatureEncodingCost sig flags (realCostChecker tx nIn amount txdata) c).2 with
            | mk p c2 =>
              rcases p with ⟨fOk, shc'⟩; rw [hres] at h1; dsimp only at h1 ⊢
              cases fOk with
              | true => simp only [↓reduceIte]; apply (h1.trans (ih restSigs shc' c2)).weaken; dsimp only [Cost.add]; omega
              | false =>
                simp only [Bool.false_eq_true, ↓reduceIte]
                by_cases hgt2 : restSigs.length + 1 > restPks.length
                · simp only [hgt2, ↓reduceIte]; apply h1.weaken; dsimp only [Cost.add]; omega
                · simp only [hgt2, ↓reduceIte]; apply (h1.trans (ih (sig :: restSigs) shc' c2)).weaken; dsimp only [Cost.add]; omega

private theorem evalChecksigTapscriptCost_bound (sig pk : List UInt8) (ed : ExecData) (flags : VerifyFlags)
    (tx : Tx) (nIn : Nat) (amount : Int64) (txdata : Option PrecomputedTxData) (c : Cost) (hv : validPrevoutHashes tx) :
    let res := evalChecksigTapscriptCost sig pk ed flags (realCostChecker tx nIn amount txdata) c
    ∃ tw : Nat, tw ≤ 1 ∧ tw ≤ ed.validationWeightLeft.toNat / 50 ∧
      CostBound c res.2 { sha256Bytes := tw * (176 + tapSpentCap txdata nIn) + (if tw > 0 ∧ ed.outputHash.isNone then singleOutHashBytes tx nIn else 0), sha256Calls := 2 * tw, schnorrChecks := tw } ∧
      (∀ b ed', res.1 = .ok (b, ed') → tw + ed'.validationWeightLeft.toNat / 50 ≤ ed.validationWeightLeft.toNat / 50 ∧
        (ed.outputHash.isNone = false → ed'.outputHash.isNone = false) ∧ (ed'.outputHash.isNone = true → res.2.sha256Bytes ≤ c.sha256Bytes + tw * (176 + tapSpentCap txdata nIn))) := by
  unfold evalChecksigTapscriptCost tapscriptWeightStep; simp only [Bind.bind, Pure.pure]
  by_cases hne : (!sig.isEmpty) = true
  · simp only [hne, ↓reduceIte]
    by_cases hneg : ed.validationWeightLeft - 50 < 0
    · simp only [hneg, ↓reduceIte]; exact ⟨0, by omega, by omega, CostBound.zero_mono c _, fun _ _ h => by cases h⟩
    · simp only [hneg, ↓reduceIte]
      have hdiv : (ed.validationWeightLeft - 50).toNat / 50 + 1 = ed.validationWeightLeft.toNat / 50 := by omega
      refine ⟨1, Nat.le_refl _, by omega, ?_, ?_⟩
      · split; · exact CostBound.zero_mono c _
        split
        · have ⟨hsch, _⟩ := realCostChecker_checkSchnorr_bound tx nIn amount txdata sig pk .tapscript { ed with validationWeightLeft := ed.validationWeightLeft - 50 } c hv
          have hsch' : CostBound c ((realCostChecker tx nIn amount txdata).checkSchnorr sig pk .tapscript { ed with validationWeightLeft := ed.validationWeightLeft - 50 } c).2
              { sha256Bytes := 1 * (176 + tapSpentCap txdata nIn) + (if 1 > 0 ∧ ed.outputHash.isNone = true then singleOutHashBytes tx nIn else 0), sha256Calls := 2 * 1, schnorrChecks := 1 } := by
            apply hsch.weaken; dsimp only; simp
          cases hr : ((realCostChecker tx nIn amount txdata).checkSchnorr sig pk .tapscript { ed with validationWeightLeft := ed.validationWeightLeft - 50 } c).1 <;> (simp only [hr]; exact hsch')
        · split <;> exact CostBound.zero_mono c _
      · intro b ed' h
        by_cases hp0 : pk.isEmpty = true; · simp only [hp0, ↓reduceIte] at h; cases h
        simp only [Bool.eq_false_iff.mpr hp0, Bool.false_eq_true, ↓reduceIte] at h ⊢
        by_cases hp32 : (pk.length == 32) = true
        · simp only [hp32, ↓reduceIte] at h ⊢
          have ⟨_, hwt0⟩ := realCostChecker_checkSchnorr_bound tx nIn amount txdata sig pk .tapscript { ed with validationWeightLeft := ed.validationWeightLeft - 50 } c hv
          cases hr : ((realCostChecker tx nIn amount txdata).checkSchnorr sig pk .tapscript { ed with validationWeightLeft := ed.validationWeightLeft - 50 } c).1 with
          | error e => simp only [hr] at h; cases e <;> simp [tapscriptSchnorrResult] at h
          | ok ed2 => simp only [hr] at h; simp only [tapscriptSchnorrResult] at h; cases h; have ⟨w1, w2, w3⟩ := hwt0 ed' hr; exact ⟨by (try dsimp only at w1); rw [w1]; omega, w2, fun hnone => by have := w3 hnone; (try dsimp only); omega⟩
        · simp only [Bool.eq_false_iff.mpr hp32, Bool.false_eq_true, ↓reduceIte] at h ⊢
          by_cases hd : flags.discourageUpgradablePubKeyType = true; · simp only [hd, ↓reduceIte] at h; cases h
          simp only [Bool.eq_false_iff.mpr hd, Bool.false_eq_true, ↓reduceIte] at h ⊢; cases h; exact ⟨by dsimp only; omega, fun h => h, fun _ => by omega⟩
  · simp only [Bool.eq_false_iff.mpr hne, Bool.false_eq_true, ↓reduceIte]
    refine ⟨0, by omega, by omega, by split; exact CostBound.zero_mono c _; split; exact CostBound.zero_mono c _; split <;> exact CostBound.zero_mono c _, ?_⟩
    intro b ed' h
    by_cases hp0 : pk.isEmpty = true; · simp only [hp0, ↓reduceIte] at h; cases h
    simp only [Bool.eq_false_iff.mpr hp0, Bool.false_eq_true, ↓reduceIte] at h ⊢
    by_cases hp32 : (pk.length == 32) = true; · simp only [hp32, ↓reduceIte] at h ⊢; cases h; exact ⟨by omega, fun h => h, fun _ => by omega⟩
    simp only [Bool.eq_false_iff.mpr hp32, Bool.false_eq_true, ↓reduceIte] at h ⊢
    by_cases hd : flags.discourageUpgradablePubKeyType = true; · simp only [hd, ↓reduceIte] at h; cases h
    simp only [Bool.eq_false_iff.mpr hd, Bool.false_eq_true, ↓reduceIte] at h ⊢; cases h; exact ⟨by omega, fun h => h, fun _ => by omega⟩

private structure StateStepOK (maxScLen : Nat) (st0 st1 : EvalState) : Prop where
  stack_len_le : st1.stack.length ≤ st0.stack.length + 3
  total_len_le : st1.stack.length + st1.altstack.length ≤ st0.stack.length + st0.altstack.length + 3
  alloc_le : stateAlloc st1 ≤ stateAlloc st0 + max 1632 (25 + st0.stack.length)
  alloc_1000 : st0.stack.length + st0.altstack.length ≤ 1000 → stateAlloc st1 ≤ 1003 * 544
  alt_wf : AllItemsLe520 st1.altstack
  stk_wf : st1.stack.length + st1.altstack.length ≤ 1000 → AllItemsLe520 st1.stack
  pbc_le : st1.pbegincodehash.length ≤ maxScLen
  opcount_eq : st1.nOpCount = st0.nOpCount
  weight_eq : st1.execdata.validationWeightLeft = st0.execdata.validationWeightLeft
  outHash_eq : st1.execdata.outputHash = st0.execdata.outputHash

private theorem stateAlloc_le_peakCap_of_step {maxScLen : Nat} {st st1 : EvalState} (h : StateStepOK maxScLen st st1) :
    stateAlloc st1 ≤ statePeakCap st := by
  unfold statePeakCap; split; · next hle => exact h.alloc_1000 hle
  have := h.alloc_le; omega

private theorem allItems_cons {x : List UInt8} {xs : List (List UInt8)} (hx : x.length ≤ 520) (hxs : AllItemsLe520 xs) :
    AllItemsLe520 (x :: xs) := fun _ hy => by rcases List.mem_cons.mp hy with rfl | h; exact hx; exact hxs _ h
private theorem allItems_hd {x : List UInt8} {xs : List (List UInt8)} (h : AllItemsLe520 (x :: xs)) : x.length ≤ 520 := h x (List.mem_cons_self ..)
private theorem allItems_tl {x : List UInt8} {xs : List (List UInt8)} (h : AllItemsLe520 (x :: xs)) : AllItemsLe520 xs := fun _ hy => h _ (List.mem_cons_of_mem x hy)

private theorem stateStepOK_refl {maxScLen : Nat} {st : EvalState} (hwf : StateWF maxScLen st) : StateStepOK maxScLen st st :=
  ⟨by omega, by omega, by omega, fun h => Nat.le_trans (stateAlloc_le_of_wf hwf) (Nat.le_trans (Nat.mul_le_mul_right 544 h) (by decide)),
   hwf.2.1, fun _ => hwf.1, hwf.2.2, rfl, rfl, rfl⟩

private theorem stateStepOK_vfExec {maxScLen : Nat} {st : EvalState} {vf : ConditionStack} (hwf : StateWF maxScLen st) :
    StateStepOK maxScLen st { st with vfExec := vf } :=
  ⟨by dsimp; omega, by dsimp; omega, by dsimp [stateAlloc]; omega,
   fun h => by dsimp [stateAlloc]; exact Nat.le_trans (stateAlloc_le_of_wf hwf) (Nat.le_trans (Nat.mul_le_mul_right 544 h) (by decide)),
   hwf.2.1, fun _ => hwf.1, hwf.2.2, rfl, rfl, rfl⟩

private theorem stateStepOK_stack_update {maxScLen : Nat} {st0 : EvalState} {stk' : List (List UInt8)}
    (hwf : StateWF maxScLen st0) (hlen : stk'.length ≤ st0.stack.length + 3) (hall : AllItemsLe520 stk')
    (hbytes : stackBytes stk' ≤ stackBytes st0.stack + max 1632 (25 + st0.stack.length)) :
    StateStepOK maxScLen st0 { st0 with stack := stk' } :=
  ⟨hlen, by dsimp; omega, by dsimp [stateAlloc]; omega,
   fun hle => by have := stackBytes_le_of_all_le stk' 520 hall; have := stackBytes_le_of_all_le st0.altstack 520 hwf.2.1; dsimp [stateAlloc]; omega,
   hwf.2.1, fun _ => hall, hwf.2.2, rfl, rfl, rfl⟩

private theorem stateStepOK_equal_arm {maxScLen : Nat} {st0 st1 : EvalState} {n : Nat} (hwf : StateWF maxScLen st0)
    (h : ((match st0.stack with
          | x2 :: x1 :: r => let eq := x1 == x2; if n == 0x88 then if eq then .ok { st0 with stack := r } else .error .equalVerify else .ok { st0 with stack := (if eq then vchTrue else vchFalse) :: r }
          | _ => .error .invalidStackOperation) : Except ScriptError EvalState) = .ok st1) : StateStepOK maxScLen st0 st1 := by
  cases hs : st0.stack with | nil => simp [hs] at h | cons x2 r0 => cases r0 with | nil => simp [hs] at h | cons x1 r =>
    simp only [hs] at h; have hw := hwf.1; rw [hs] at hw; have hr := allItems_tl (allItems_tl hw)
    split at h
    · split at h; · cases h; exact stateStepOK_stack_update hwf (by simp [hs]; omega) hr (by rw [hs]; simp only [stackBytes_cons]; omega)
      cases h
    · cases h; have hbf : (if (x1 == x2) = true then vchTrue else vchFalse).length ≤ 1 := by split <;> simp [vchTrue, vchFalse]
      exact stateStepOK_stack_update hwf (by simp [hs]) (allItems_cons (by omega) hr) (by rw [hs]; simp only [stackBytes_cons]; omega)

private theorem stateStepOK_hash_arm {maxScLen : Nat} {st0 st1 : EvalState} (f : List UInt8 → List UInt8) (hf : ∀ x, (f x).length ≤ 32)
    (hwf : StateWF maxScLen st0) (h : ((match st0.stack with | [] => .error .invalidStackOperation | x :: r => .ok { st0 with stack := f x :: r }) : Except ScriptError EvalState) = .ok st1) :
    StateStepOK maxScLen st0 st1 := by
  cases hs : st0.stack with | nil => simp [hs] at h | cons x r =>
    simp only [hs] at h; cases h; have hw := hwf.1; rw [hs] at hw; have := hf x
    exact stateStepOK_stack_update hwf (by simp [hs]) (allItems_cons (by omega) (allItems_tl hw)) (by rw [hs]; simp only [stackBytes_cons]; omega)

private theorem evalOneOpFlagFree_step {maxScLen : Nat} {st0 st1 : EvalState} {n : Nat} {rest : List UInt8}
    (hwf : StateWF maxScLen st0) (hrest : rest.length ≤ maxScLen) (h : evalOneOpFlagFree st0 n rest = .ok st1) :
    StateStepOK maxScLen st0 st1 := by
  have halloc0 := stateAlloc_le_of_wf hwf
  unfold evalOneOpFlagFree at h; split at h
  · cases h; exact stateStepOK_refl hwf
  · split at h; · cases h
    cases h; exact stateStepOK_vfExec hwf
  · split at h; · cases h
    cases h; exact stateStepOK_vfExec hwf
  · cases hs : st0.stack with | nil => simp [hs] at h | cons _ r =>
      simp only [hs] at h; split at h; · cases h; have hw := hwf.1; rw [hs] at hw; exact stateStepOK_stack_update hwf (by simp [hs]; omega) (allItems_tl hw) (by rw [hs, stackBytes_cons]; omega)
      cases h
  · cases h
  · cases hs : st0.stack with | nil => simp [hs] at h | cons top r =>
      simp only [hs] at h; cases h; have hw := hwf.1; rw [hs] at hw
      have hsa : stateAlloc { st0 with stack := r, altstack := top :: st0.altstack } = stateAlloc st0 := by dsimp only [stateAlloc]; rw [hs, stackBytes_cons, stackBytes_cons]; omega
      exact ⟨by simp [hs]; omega, by simp [hs]; omega, by omega, fun hle => Nat.le_trans (by omega) (Nat.le_trans halloc0 (Nat.le_trans (Nat.mul_le_mul_right 544 hle) (by decide))), allItems_cons (allItems_hd hw) hwf.2.1, fun _ => allItems_tl hw, hwf.2.2, rfl, rfl, rfl⟩
  · cases ha : st0.altstack with | nil => simp [ha] at h | cons top rAlt =>
      simp only [ha] at h; cases h; have hw := hwf.2.1; rw [ha] at hw
      have hsa : stateAlloc { st0 with stack := top :: st0.stack, altstack := rAlt } = stateAlloc st0 := by dsimp only [stateAlloc]; rw [ha, stackBytes_cons, stackBytes_cons]; omega
      exact ⟨by simp, by simp [ha]; omega, by omega, fun hle => Nat.le_trans (by omega) (Nat.le_trans halloc0 (Nat.le_trans (Nat.mul_le_mul_right 544 hle) (by decide))), allItems_tl hw, fun _ => allItems_cons (allItems_hd hw) hwf.1, hwf.2.2, rfl, rfl, rfl⟩
  · cases hs : st0.stack with | nil => simp [hs] at h | cons _ r0 => cases r0 with | nil => simp [hs] at h | cons _ r =>
      simp only [hs] at h; cases h; have hw := hwf.1; rw [hs] at hw; exact stateStepOK_stack_update hwf (by simp [hs]; omega) (allItems_tl (allItems_tl hw)) (by rw [hs]; simp only [stackBytes_cons]; omega)
  · cases hs : st0.stack with | nil => simp [hs] at h | cons _ r0 => cases r0 with | nil => simp [hs] at h | cons _ r =>
      simp only [hs] at h; cases h; have hw := hwf.1; rw [hs] at hw
      exact stateStepOK_stack_update hwf (by simp [hs]) (allItems_cons (allItems_hd hw) (allItems_cons (allItems_hd (allItems_tl hw)) hw)) (by rw [hs]; simp only [stackBytes_cons]; have := allItems_hd hw; have := allItems_hd (allItems_tl hw); omega)
  · cases hs : st0.stack with | nil => simp [hs] at h | cons _ r0 => cases r0 with | nil => simp [hs] at h | cons _ r1 => cases r1 with | nil => simp [hs] at h | cons _ r =>
      simp only [hs] at h; cases h; have hw := hwf.1; rw [hs] at hw; have h3 := allItems_hd hw; have h2 := allItems_hd (allItems_tl hw); have h1 := allItems_hd (allItems_tl (allItems_tl hw))
      exact stateStepOK_stack_update hwf (by simp [hs]) (allItems_cons h3 (allItems_cons h2 (allItems_cons h1 hw))) (by rw [hs]; simp only [stackBytes_cons]; omega)
  · cases hs : st0.stack with | nil => simp [hs] at h | cons _ r0 => cases r0 with | nil => simp [hs] at h | cons _ r1 => cases r1 with | nil => simp [hs] at h | cons _ r2 => cases r2 with | nil => simp [hs] at h | cons _ r =>
      simp only [hs] at h; cases h; have hw := hwf.1; rw [hs] at hw; have hw2 := allItems_tl (allItems_tl hw); have h2 := allItems_hd hw2; have h1 := allItems_hd (allItems_tl hw2)
      exact stateStepOK_stack_update hwf (by simp [hs]) (allItems_cons h2 (allItems_cons h1 hw)) (by rw [hs]; simp only [stackBytes_cons]; omega)
  · cases hs : st0.stack with | nil => simp [hs] at h | cons _ r0 => cases r0 with | nil => simp [hs] at h | cons _ r1 => cases r1 with | nil => simp [hs] at h | cons _ r2 => cases r2 with | nil => simp [hs] at h | cons _ r3 => cases r3 with | nil => simp [hs] at h | cons _ r4 => cases r4 with | nil => simp [hs] at h | cons _ r =>
      simp only [hs] at h; cases h; have hw := hwf.1; rw [hs] at hw
      have w1 := allItems_tl hw; have w2 := allItems_tl w1; have w3 := allItems_tl w2; have w4 := allItems_tl w3; have w5 := allItems_tl w4
      exact stateStepOK_stack_update hwf (by simp [hs]) (allItems_cons (allItems_hd w4) (allItems_cons (allItems_hd w5) (allItems_cons (allItems_hd hw) (allItems_cons (allItems_hd w1) (allItems_cons (allItems_hd w2) (allItems_cons (allItems_hd w3) (allItems_tl w5))))))) (by rw [hs]; simp only [stackBytes_cons]; omega)
  · cases hs : st0.stack with | nil => simp [hs] at h | cons _ r0 => cases r0 with | nil => simp [hs] at h | cons _ r1 => cases r1 with | nil => simp [hs] at h | cons _ r2 => cases r2 with | nil => simp [hs] at h | cons _ r =>
      simp only [hs] at h; cases h; have hw := hwf.1; rw [hs] at hw; have w1 := allItems_tl hw; have w2 := allItems_tl w1; have w3 := allItems_tl w2
      exact stateStepOK_stack_update hwf (by simp [hs]) (allItems_cons (allItems_hd w2) (allItems_cons (allItems_hd w3) (allItems_cons (allItems_hd hw) (allItems_cons (allItems_hd w1) (allItems_tl w3))))) (by rw [hs]; simp only [stackBytes_cons]; omega)
  · cases hs : st0.stack with | nil => simp [hs] at h | cons _ r =>
      simp only [hs] at h; split at h
      · cases h; have hw := hwf.1; rw [hs] at hw; have hx := allItems_hd hw; exact stateStepOK_stack_update hwf (by simp [hs]) (allItems_cons hx hw) (by rw [hs]; simp only [stackBytes_cons]; omega)
      · cases h; exact stateStepOK_refl hwf
  · cases h; have hser := serialize_nat_length_le st0.stack.length
    have hsa : stateAlloc { st0 with stack := serialize st0.stack.length :: st0.stack } = stateAlloc st0 + 24 + (serialize st0.stack.length).length := by dsimp only [stateAlloc]; rw [stackBytes_cons]; omega
    exact ⟨by simp, by simp; omega, by omega, fun hle => by have := serialize_nat_le_4 (show st0.stack.length ≤ 1000 by omega); have := Nat.mul_le_mul_right 544 hle; omega,
      hwf.2.1, fun hle1 => allItems_cons (by have := serialize_nat_le_4 (show st0.stack.length ≤ 1000 by simp at hle1; omega); omega) hwf.1, hwf.2.2, rfl, rfl, rfl⟩
  · cases hs : st0.stack with | nil => simp [hs] at h | cons _ r => simp only [hs] at h; cases h; have hw := hwf.1; rw [hs] at hw; exact stateStepOK_stack_update hwf (by simp [hs]; omega) (allItems_tl hw) (by rw [hs, stackBytes_cons]; omega)
  · cases hs : st0.stack with | nil => simp [hs] at h | cons _ r => simp only [hs] at h; cases h; have hw := hwf.1; rw [hs] at hw; have hx := allItems_hd hw; exact stateStepOK_stack_update hwf (by simp [hs]) (allItems_cons hx hw) (by rw [hs]; simp only [stackBytes_cons]; omega)
  · cases hs : st0.stack with | nil => simp [hs] at h | cons _ r0 => cases r0 with | nil => simp [hs] at h | cons _ r => simp only [hs] at h; cases h; have hw := hwf.1; rw [hs] at hw; exact stateStepOK_stack_update hwf (by simp [hs]) (allItems_cons (allItems_hd hw) (allItems_tl (allItems_tl hw))) (by rw [hs]; simp only [stackBytes_cons]; omega)
  · cases hs : st0.stack with | nil => simp [hs] at h | cons _ r0 => cases r0 with | nil => simp [hs] at h | cons _ r => simp only [hs] at h; cases h; have hw := hwf.1; rw [hs] at hw; have h1 := allItems_hd (allItems_tl hw); exact stateStepOK_stack_update hwf (by simp [hs]) (allItems_cons h1 hw) (by rw [hs]; simp only [stackBytes_cons]; omega)
  · cases hs : st0.stack with | nil => simp [hs] at h | cons _ r0 => cases r0 with | nil => simp [hs] at h | cons _ r1 => cases r1 with | nil => simp [hs] at h | cons _ r =>
      simp only [hs] at h; cases h; have hw := hwf.1; rw [hs] at hw; have w1 := allItems_tl hw; have w2 := allItems_tl w1
      exact stateStepOK_stack_update hwf (by simp [hs]) (allItems_cons (allItems_hd w2) (allItems_cons (allItems_hd hw) (allItems_cons (allItems_hd w1) (allItems_tl w2)))) (by rw [hs]; simp only [stackBytes_cons]; omega)
  · cases hs : st0.stack with | nil => simp [hs] at h | cons _ r0 => cases r0 with | nil => simp [hs] at h | cons _ r =>
      simp only [hs] at h; cases h; have hw := hwf.1; rw [hs] at hw; have w1 := allItems_tl hw
      exact stateStepOK_stack_update hwf (by simp [hs]) (allItems_cons (allItems_hd w1) (allItems_cons (allItems_hd hw) (allItems_tl w1))) (by rw [hs]; simp only [stackBytes_cons]; omega)
  · cases hs : st0.stack with | nil => simp [hs] at h | cons _ r0 => cases r0 with | nil => simp [hs] at h | cons _ r =>
      simp only [hs] at h; cases h; have hw := hwf.1; rw [hs] at hw; have h2 := allItems_hd hw; have w1 := allItems_tl hw
      exact stateStepOK_stack_update hwf (by simp [hs]) (allItems_cons h2 (allItems_cons (allItems_hd w1) (allItems_cons h2 (allItems_tl w1)))) (by rw [hs]; simp only [stackBytes_cons]; omega)
  · cases hs : st0.stack with | nil => simp [hs] at h | cons x r =>
      simp only [hs] at h; cases h; have hw := hwf.1; rw [hs] at hw; have hx := allItems_hd hw; have := serialize_nat_le_4 (show x.length ≤ 1000 by omega)
      exact stateStepOK_stack_update hwf (by simp [hs]) (allItems_cons (by omega) hw) (by rw [hs]; simp only [stackBytes_cons]; omega)
  · exact stateStepOK_equal_arm hwf h
  · exact stateStepOK_equal_arm hwf h
  · exact stateStepOK_hash_arm ripemd160 (fun x => by rw [ripemd160_len]; omega) hwf h
  · exact stateStepOK_hash_arm sha1 (fun x => by rw [sha1_len]; omega) hwf h
  · exact stateStepOK_hash_arm sha256 (fun x => by rw [sha256_length]; omega) hwf h
  · exact stateStepOK_hash_arm hash160 (fun x => by rw [hash160_len]; omega) hwf h
  · exact stateStepOK_hash_arm hash256 (fun x => by rw [hash256_length]; omega) hwf h
  · cases h; exact ⟨by dsimp; omega, by dsimp; omega, by dsimp [stateAlloc]; omega, fun hle => by dsimp [stateAlloc]; exact Nat.le_trans halloc0 (Nat.le_trans (Nat.mul_le_mul_right 544 hle) (by decide)), hwf.2.1, fun _ => hwf.1, hrest, rfl, rfl, rfl⟩
  · cases h

private theorem evalOneOpBody_non_sig_step {maxScLen : Nat} {st0 st1 : EvalState} {op : UInt8}
    {pushData rest : List UInt8} {flags : VerifyFlags} {ch : Checker} {sv : SigVersion}
    (hwf : StateWF maxScLen st0) (hpush : pushData.length ≤ 520) (hrest : rest.length ≤ maxScLen)
    (hnsig : st0.vfExec.allTrue = true → op.toNat ≠ 0xac ∧ op.toNat ≠ 0xad ∧ op.toNat ≠ 0xba ∧ op.toNat ≠ 0xae ∧ op.toNat ≠ 0xaf)
    (h : evalOneOpBody st0 op pushData rest flags ch sv = .ok st1) : StateStepOK maxScLen st0 st1 := by
  unfold evalOneOpBody at h; dsimp only at h
  by_cases hp : (st0.vfExec.allTrue && decide (op ≤ 0x4e)) = true
  · simp only [hp, ↓reduceIte] at h; split at h; · cases h
    cases h; exact stateStepOK_stack_update hwf (by simp) (allItems_cons hpush hwf.1) (by rw [stackBytes_cons]; omega)
  simp only [Bool.eq_false_iff.mpr hp, Bool.false_eq_true, ↓reduceIte] at h
  by_cases hrun : (st0.vfExec.allTrue || (decide (0x63 ≤ op) && decide (op ≤ 0x68))) = true
  · simp only [hrun, ↓reduceIte] at h
    have hns : op.toNat ≠ 0xac ∧ op.toNat ≠ 0xad ∧ op.toNat ≠ 0xba ∧ op.toNat ≠ 0xae ∧ op.toNat ≠ 0xaf := by
      cases hfe : st0.vfExec.allTrue with | true => exact hnsig hfe | false =>
        simp only [hfe, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at hrun; have := UInt8.le_iff_toNat_le.mp hrun.2; have : (0x68 : UInt8).toNat = 0x68 := rfl; omega
    by_cases h4f : (op.toNat == 0x4f) = true
    · simp only [h4f, ↓reduceIte] at h; cases h; exact stateStepOK_stack_update hwf (by simp) (allItems_cons (by simp) hwf.1) (by rw [stackBytes_cons]; simp; omega)
    simp only [Bool.eq_false_iff.mpr h4f, Bool.false_eq_true, ↓reduceIte] at h
    by_cases h51 : (decide (0x51 ≤ op.toNat) && decide (op.toNat ≤ 0x60)) = true
    · simp only [h51, ↓reduceIte] at h; cases h; exact stateStepOK_stack_update hwf (by simp) (allItems_cons (by simp) hwf.1) (by rw [stackBytes_cons]; simp; omega)
    simp only [Bool.eq_false_iff.mpr h51, Bool.false_eq_true, ↓reduceIte] at h
    by_cases hb1 : (op.toNat == 0xb1) = true
    · simp only [hb1, ↓reduceIte] at h; split at h; · cases h; exact stateStepOK_refl hwf
      cases hs : st0.stack with | nil => simp [hs] at h | cons top _ =>
        simp only [hs] at h; cases hdec : ScriptNum.decode top flags.minimalData 5 with | none => simp [hdec] at h | some _ =>
          simp only [hdec] at h; split at h; · cases h
          split at h; · cases h
          cases h; exact stateStepOK_refl hwf
    simp only [Bool.eq_false_iff.mpr hb1, Bool.false_eq_true, ↓reduceIte] at h
    by_cases hb2 : (op.toNat == 0xb2) = true
    · simp only [hb2, ↓reduceIte] at h; split at h; · cases h; exact stateStepOK_refl hwf
      cases hs : st0.stack with | nil => simp [hs] at h | cons top _ =>
        simp only [hs] at h; cases hdec : ScriptNum.decode top flags.minimalData 5 with | none => simp [hdec] at h | some _ =>
          simp only [hdec] at h; split at h; · cases h
          split at h; · cases h; exact stateStepOK_refl hwf
          split at h; · cases h
          cases h; exact stateStepOK_refl hwf
    simp only [Bool.eq_false_iff.mpr hb2, Bool.false_eq_true, ↓reduceIte] at h
    by_cases hnop : isUpgradableNop op.toNat = true
    · simp only [hnop, ↓reduceIte] at h; split at h; · cases h
      cases h; exact stateStepOK_refl hwf
    simp only [Bool.eq_false_iff.mpr hnop, Bool.false_eq_true, ↓reduceIte] at h
    by_cases hif : (op.toNat == 0x63 || op.toNat == 0x64) = true
    · simp only [hif, ↓reduceIte] at h; split at h
      · cases hs : st0.stack with | nil => simp [hs] at h | cons top r =>
          simp only [hs] at h; split at h; · cases h
          split at h; · cases h
          cases h; have hw := hwf.1; rw [hs] at hw; have halloc0 := stateAlloc_le_of_wf hwf
          have hsa : stateAlloc { st0 with stack := r, vfExec := st0.vfExec.pushBack (if (op.toNat == 0x64) = true then !castToBool top else castToBool top) } ≤ stateAlloc st0 := by dsimp only [stateAlloc]; rw [hs, stackBytes_cons]; omega
          exact ⟨by simp [hs]; omega, by simp [hs]; omega, by omega, fun hle => Nat.le_trans hsa (Nat.le_trans halloc0 (Nat.le_trans (Nat.mul_le_mul_right 544 hle) (by decide))), hwf.2.1, fun _ => allItems_tl hw, hwf.2.2, rfl, rfl, rfl⟩
      · cases h; exact stateStepOK_vfExec hwf
    simp only [Bool.eq_false_iff.mpr hif, Bool.false_eq_true, ↓reduceIte] at h
    by_cases hpr : (op.toNat == 0x79 || op.toNat == 0x7a) = true
    · simp only [hpr, ↓reduceIte] at h
      cases hs : st0.stack with | nil => simp [hs] at h | cons top r =>
        simp only [hs] at h; split at h; · cases h
        cases hdec : ScriptNum.decode top flags.minimalData 4 with | none => rw [hdec] at h; cases h | some v =>
          rw [hdec] at h; dsimp only at h
          by_cases hbad : (decide (ScriptNum.getInt v < 0) || decide (ScriptNum.getInt v ≥ r.length)) = true; · simp [hbad] at h
          have hbadf := Bool.eq_false_iff.mpr hbad; simp only [hbadf, Bool.false_eq_true, ↓reduceIte] at h; cases h
          simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at hbadf
          have hlt : (ScriptNum.getInt v).toNat < r.length := by omega
          have hw := hwf.1; rw [hs] at hw; have hwr := allItems_tl hw; have helem := hwr _ (getD_mem_of_lt (d := []) hlt)
          have : (if (op.toNat == 0x7a) = true then removeAt (ScriptNum.getInt v).toNat r else r).length ≤ r.length := by split; exact removeAt_length_le _ r; exact Nat.le_refl _
          have : stackBytes (if (op.toNat == 0x7a) = true then removeAt (ScriptNum.getInt v).toNat r else r) ≤ stackBytes r := by split; exact stackBytes_removeAt_le _ r; exact Nat.le_refl _
          have hr'wf : AllItemsLe520 (if (op.toNat == 0x7a) = true then removeAt (ScriptNum.getInt v).toNat r else r) := by split; exact fun y hy => hwr y (removeAt_mem hy); exact hwr
          exact stateStepOK_stack_update hwf (by rw [hs]; simp only [List.length_cons]; omega) (allItems_cons helem hr'wf) (by rw [hs]; simp only [stackBytes_cons]; omega)
    simp only [Bool.eq_false_iff.mpr hpr, Bool.false_eq_true, ↓reduceIte] at h
    by_cases hun : isUnaryNumOp op.toNat = true
    · simp only [hun, ↓reduceIte] at h
      cases hs : st0.stack with | nil => simp [hs] at h | cons x r =>
        simp only [hs] at h; cases hdec : ScriptNum.decode x flags.minimalData 4 with | none => rw [hdec] at h; cases h | some bn =>
          rw [hdec] at h; cases h; have := decode_4_bounds hdec; have hw := hwf.1; rw [hs] at hw
          have hout : (serialize (match op.toNat with | 0x8b => bn + 1 | 0x8c => bn - 1 | 0x8f => -bn | 0x90 => if bn < 0 then -bn else bn | 0x91 => if bn == 0 then 1 else 0 | _ => if bn != 0 then 1 else 0)).length ≤ 5 := by apply ScriptNum.serialize_length_5 <;> (split <;> (try split) <;> omega)
          exact stateStepOK_stack_update hwf (by simp [hs]) (allItems_cons (Nat.le_trans hout (by decide)) (allItems_tl hw)) (by rw [hs]; simp only [stackBytes_cons]; exact Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_left hout 24) _) (by omega))
    simp only [Bool.eq_false_iff.mpr hun, Bool.false_eq_true, ↓reduceIte] at h
    by_cases hbin : isBinaryNumOp op.toNat = true
    · simp only [hbin, ↓reduceIte] at h
      cases hs : st0.stack with | nil => simp [hs] at h | cons x2 r0 => cases r0 with | nil => simp [hs] at h | cons x1 r =>
        simp only [hs] at h; cases hdec1 : ScriptNum.decode x1 flags.minimalData 4 with | none => rw [hdec1] at h; cases h | some bn1 =>
        cases hdec2 : ScriptNum.decode x2 flags.minimalData 4 with | none => rw [hdec1, hdec2] at h; cases h | some bn2 =>
          rw [hdec1, hdec2] at h; dsimp only at h; have := decode_4_bounds hdec1; have := decode_4_bounds hdec2
          have hw := hwf.1; rw [hs] at hw; have hr := allItems_tl (allItems_tl hw)
          by_cases h9d : (op.toNat == 0x9d) = true
          · rw [show op.toNat = 0x9d by simpa using h9d] at h
            change (if ((if (bn1 == bn2) = true then (1 : Int) else 0) != 0) = true then Except.ok { st0 with stack := r } else Except.error ScriptError.numEqualVerify) = Except.ok st1 at h
            by_cases hne : ((if (bn1 == bn2) = true then (1 : Int) else 0) != 0) = true
            · simp only [hne, ↓reduceIte] at h; cases h; exact stateStepOK_stack_update hwf (by simp [hs]; omega) hr (by rw [hs]; simp only [stackBytes_cons]; omega)
            · simp only [Bool.eq_false_iff.mpr hne, Bool.false_eq_true, ↓reduceIte] at h; cases h
          · simp only [Bool.eq_false_iff.mpr h9d, Bool.false_eq_true, ↓reduceIte] at h; cases h
            have hout : (serialize (match op.toNat with | 0x93 => bn1 + bn2 | 0x94 => bn1 - bn2 | 0x9a => if bn1 != 0 && bn2 != 0 then 1 else 0 | 0x9b => if bn1 != 0 || bn2 != 0 then 1 else 0 | 0x9c | 0x9d => if bn1 == bn2 then 1 else 0 | 0x9e => if bn1 != bn2 then 1 else 0 | 0x9f => if bn1 < bn2 then 1 else 0 | 0xa0 => if bn1 > bn2 then 1 else 0 | 0xa1 => if bn1 ≤ bn2 then 1 else 0 | 0xa2 => if bn1 ≥ bn2 then 1 else 0 | 0xa3 => if bn1 < bn2 then bn1 else bn2 | _ => if bn1 > bn2 then bn1 else bn2)).length ≤ 5 := by apply ScriptNum.serialize_length_5 <;> (split <;> (try split) <;> omega)
            exact stateStepOK_stack_update hwf (by simp [hs]) (allItems_cons (Nat.le_trans hout (by decide)) hr) (by rw [hs]; simp only [stackBytes_cons]; exact Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_left hout 24) _) (by omega))
    simp only [Bool.eq_false_iff.mpr hbin, Bool.false_eq_true, ↓reduceIte] at h
    by_cases ha5 : (op.toNat == 0xa5) = true
    · simp only [ha5, ↓reduceIte] at h
      cases hs : st0.stack with | nil => simp [hs] at h | cons x3 r0 => cases r0 with | nil => simp [hs] at h | cons x2 r1 => cases r1 with | nil => simp [hs] at h | cons x1 r =>
        simp only [hs] at h; cases hdec1 : ScriptNum.decode x1 flags.minimalData 4 with | none => rw [hdec1] at h; cases h | some bn1 =>
        cases hdec2 : ScriptNum.decode x2 flags.minimalData 4 with | none => rw [hdec1, hdec2] at h; cases h | some bn2 =>
        cases hdec3 : ScriptNum.decode x3 flags.minimalData 4 with | none => rw [hdec1, hdec2, hdec3] at h; cases h | some bn3 =>
          rw [hdec1, hdec2, hdec3] at h; cases h; have hw := hwf.1; rw [hs] at hw
          have hbf : (if (decide (bn2 ≤ bn1) && decide (bn1 < bn3)) = true then vchTrue else vchFalse).length ≤ 1 := by split <;> simp [vchTrue, vchFalse]
          exact stateStepOK_stack_update hwf (by simp [hs]) (allItems_cons (by omega) (allItems_tl (allItems_tl (allItems_tl hw)))) (by rw [hs]; simp only [stackBytes_cons]; omega)
    simp only [Bool.eq_false_iff.mpr ha5, Bool.false_eq_true, ↓reduceIte] at h
    have h1 : (op.toNat == 0xac || op.toNat == 0xad) = false := by simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]; exact ⟨hns.1, hns.2.1⟩
    have h2 : (op.toNat == 0xba) = false := beq_false_of_ne hns.2.2.1
    have h3 : (op.toNat == 0xae || op.toNat == 0xaf) = false := by simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]; exact ⟨hns.2.2.2.1, hns.2.2.2.2⟩
    simp only [h1, h2, h3, Bool.false_eq_true, ↓reduceIte] at h; exact evalOneOpFlagFree_step hwf hrest h
  · simp only [Bool.eq_false_iff.mpr hrun, Bool.false_eq_true, ↓reduceIte] at h; cases h; exact stateStepOK_refl hwf

private theorem opExtraSteps_bound (st0 : EvalState) (op : UInt8) (pushData : List UInt8) (flags : VerifyFlags) (hstk : AllItemsLe520 st0.stack) (halt : AllItemsLe520 st0.altstack) :
    let p := OpPartition.single op pushData.length
    opExtraSteps st0 op pushData flags ≤ stateStepExtra st0 + p.pushBytes + p.rollPickOps * 1520 + p.stackCopyOps * 1560 ∧
    (op ≤ 0x60 → opExtraSteps st0 op pushData flags ≤ pushData.length) := by
  have hsc : ∀ (tag : Nat), (tag = 0x63 ∨ tag = 0x64 ∨ tag = 0x69 ∨ tag = 0x6b ∨ tag = 0x6c ∨ tag = 0x6e ∨ tag = 0x6f ∨ tag = 0x70 ∨ tag = 0x71 ∨ tag = 0x73 ∨ tag = 0x76 ∨ tag = 0x78 ∨ tag = 0x7d ∨ tag = 0x87 ∨ tag = 0x88) →
      op.toNat = tag → (OpPartition.single op pushData.length).stackCopyOps = 1 := fun tag ht heq => by
    unfold OpPartition.single; rw [(show ∀ k : UInt8, (k.toNat = 0x63 ∨ k.toNat = 0x64 ∨ k.toNat = 0x69 ∨ k.toNat = 0x6b ∨ k.toNat = 0x6c ∨ k.toNat = 0x6e ∨ k.toNat = 0x6f ∨ k.toNat = 0x70 ∨ k.toNat = 0x71 ∨ k.toNat = 0x73 ∨ k.toNat = 0x76 ∨ k.toNat = 0x78 ∨ k.toNat = 0x7d ∨ k.toNat = 0x87 ∨ k.toNat = 0x88) → classifyOp k = .stackCopy by decide) op (heq ▸ ht)]
  have hrp : ∀ (tag : Nat), (tag = 0x79 ∨ tag = 0x7a) →
      op.toNat = tag → (OpPartition.single op pushData.length).rollPickOps = 1 := fun tag ht heq => by
    unfold OpPartition.single; rw [(show ∀ k : UInt8, (k.toNat = 0x79 ∨ k.toNat = 0x7a) → classifyOp k = .rollPick by decide) op (heq ▸ ht)]
  refine ⟨?_, ?_⟩
  · unfold opExtraSteps
    by_cases hfe : (!st0.vfExec.allTrue) = true; · simp only [hfe, ↓reduceIte]; exact Nat.zero_le _
    simp only [Bool.eq_false_iff.mpr hfe, Bool.false_eq_true, ↓reduceIte]
    by_cases hle : op ≤ 0x4e
    · simp only [hle, ↓reduceIte]; unfold OpPartition.single; rw [show classifyOp op = .push by unfold classifyOp; simp [hle]]; dsimp only; omega
    simp only [hle, ↓reduceIte]
    split
    · next he => have := hsc 0x63 (by omega) he; cases hs : st0.stack with | nil => exact Nat.zero_le _ | cons x _ => dsimp only; have hw := hstk; rw [hs] at hw; have := allItems_hd hw; have := castToBoolScanBytes_le x; omega
    · next he => have := hsc 0x64 (by omega) he; cases hs : st0.stack with | nil => exact Nat.zero_le _ | cons x _ => dsimp only; have hw := hstk; rw [hs] at hw; have := allItems_hd hw; have := castToBoolScanBytes_le x; omega
    · next he => have := hsc 0x69 (by omega) he; cases hs : st0.stack with | nil => exact Nat.zero_le _ | cons x _ => dsimp only; have hw := hstk; rw [hs] at hw; have := allItems_hd hw; have := castToBoolScanBytes_le x; omega
    · next he => have := hsc 0x6b (by omega) he; cases hs : st0.stack with | nil => exact Nat.zero_le _ | cons _ _ => dsimp only; have hw := hstk; rw [hs] at hw; have := allItems_hd hw; omega
    · next he => have := hsc 0x6c (by omega) he; cases hs : st0.altstack with | nil => exact Nat.zero_le _ | cons _ _ => dsimp only; have hw := halt; rw [hs] at hw; have := allItems_hd hw; omega
    · next he => have := hsc 0x6e (by omega) he; cases hs : st0.stack with | nil => exact Nat.zero_le _ | cons _ r => cases r with | nil => exact Nat.zero_le _ | cons _ _ => dsimp only; have hw := hstk; rw [hs] at hw; have := allItems_hd hw; have := allItems_hd (allItems_tl hw); omega
    · next he => have := hsc 0x6f (by omega) he; cases hs : st0.stack with | nil => exact Nat.zero_le _ | cons _ r => cases r with | nil => exact Nat.zero_le _ | cons _ r1 => cases r1 with | nil => exact Nat.zero_le _ | cons _ _ => dsimp only; have hw := hstk; rw [hs] at hw; have := allItems_hd hw; have := allItems_hd (allItems_tl hw); have := allItems_hd (allItems_tl (allItems_tl hw)); omega
    · next he => have := hsc 0x70 (by omega) he; cases hs : st0.stack with | nil => exact Nat.zero_le _ | cons _ r => cases r with | nil => exact Nat.zero_le _ | cons _ r1 => cases r1 with | nil => exact Nat.zero_le _ | cons _ r2 => cases r2 with | nil => exact Nat.zero_le _ | cons _ _ => dsimp only; have hw := hstk; rw [hs] at hw; have w2 := allItems_tl (allItems_tl hw); have := allItems_hd w2; have := allItems_hd (allItems_tl w2); omega
    · next he => have := hsc 0x71 (by omega) he; cases hs : st0.stack with | nil => exact Nat.zero_le _ | cons _ r => cases r with | nil => exact Nat.zero_le _ | cons _ r1 => cases r1 with | nil => exact Nat.zero_le _ | cons _ r2 => cases r2 with | nil => exact Nat.zero_le _ | cons _ r3 => cases r3 with | nil => exact Nat.zero_le _ | cons _ r4 => cases r4 with | nil => exact Nat.zero_le _ | cons _ _ => dsimp only; have hw := hstk; rw [hs] at hw; have w4 := allItems_tl (allItems_tl (allItems_tl (allItems_tl hw))); have := allItems_hd w4; have := allItems_hd (allItems_tl w4); omega
    · next he => have := hsc 0x73 (by omega) he; cases hs : st0.stack with | nil => exact Nat.zero_le _ | cons x _ => dsimp only; have hw := hstk; rw [hs] at hw; have := allItems_hd hw; have := castToBoolScanBytes_le x; omega
    · next he => have := hsc 0x76 (by omega) he; cases hs : st0.stack with | nil => exact Nat.zero_le _ | cons _ _ => dsimp only; have hw := hstk; rw [hs] at hw; have := allItems_hd hw; omega
    · next he => have := hsc 0x78 (by omega) he; cases hs : st0.stack with | nil => exact Nat.zero_le _ | cons _ r => cases r with | nil => exact Nat.zero_le _ | cons _ _ => dsimp only; have hw := hstk; rw [hs] at hw; have := allItems_hd (allItems_tl hw); omega
    · next he => have := hsc 0x7d (by omega) he; cases hs : st0.stack with | nil => exact Nat.zero_le _ | cons _ r => cases r with | nil => exact Nat.zero_le _ | cons _ _ => dsimp only; have hw := hstk; rw [hs] at hw; have := allItems_hd hw; omega
    · next he =>
      have := hrp 0x79 (by omega) he
      cases hs : st0.stack with | nil => exact Nat.zero_le _ | cons top r =>
        dsimp only; split; · exact Nat.zero_le _
        cases ScriptNum.decode top flags.minimalData 4 with | none => exact Nat.zero_le _ | some v =>
          dsimp only; by_cases hbad : (decide (ScriptNum.getInt v < 0) || decide (ScriptNum.getInt v ≥ r.length)) = true; · simp [hbad]
          have hbadf := Bool.eq_false_iff.mpr hbad; simp only [hbadf, Bool.false_eq_true, ↓reduceIte]
          simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at hbadf
          have hw := hstk; rw [hs] at hw; have := (allItems_tl hw) _ (getD_mem_of_lt (d := []) (show (ScriptNum.getInt v).toNat < r.length by omega))
          unfold stateStepExtra; rw [hs, List.length_cons]; split <;> omega
    · next he =>
      have := hrp 0x7a (by omega) he
      cases hs : st0.stack with | nil => exact Nat.zero_le _ | cons top r =>
        dsimp only; split; · exact Nat.zero_le _
        cases ScriptNum.decode top flags.minimalData 4 with | none => exact Nat.zero_le _ | some v =>
          dsimp only; by_cases hbad : (decide (ScriptNum.getInt v < 0) || decide (ScriptNum.getInt v ≥ r.length)) = true; · simp [hbad]
          have hbadf := Bool.eq_false_iff.mpr hbad; simp only [hbadf, Bool.false_eq_true, ↓reduceIte]
          simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at hbadf
          have hw := hstk; rw [hs] at hw; have := (allItems_tl hw) _ (getD_mem_of_lt (d := []) (show (ScriptNum.getInt v).toNat < r.length by omega))
          unfold stateStepExtra; rw [hs, List.length_cons]; split <;> omega
    · next he => have := hsc 0x87 (by omega) he; cases hs : st0.stack with | nil => exact Nat.zero_le _ | cons x2 r => cases r with | nil => exact Nat.zero_le _ | cons x1 _ => dsimp only; have hw := hstk; rw [hs] at hw; have := allItems_hd hw; have := allItems_hd (allItems_tl hw); have := bytesCmpLen_le x1 x2; omega
    · next he => have := hsc 0x88 (by omega) he; cases hs : st0.stack with | nil => exact Nat.zero_le _ | cons x2 r => cases r with | nil => exact Nat.zero_le _ | cons x1 _ => dsimp only; have hw := hstk; rw [hs] at hw; have := allItems_hd hw; have := allItems_hd (allItems_tl hw); have := bytesCmpLen_le x1 x2; omega
    · exact Nat.zero_le _
  · intro hle60; have hnat : op.toNat ≤ 0x60 := UInt8.le_iff_toNat_le.mp hle60; unfold opExtraSteps
    by_cases hfe : (!st0.vfExec.allTrue) = true; · simp only [hfe, ↓reduceIte]; exact Nat.zero_le _
    simp only [Bool.eq_false_iff.mpr hfe, Bool.false_eq_true, ↓reduceIte]
    by_cases hle : op ≤ 0x4e; · simp only [hle, ↓reduceIte]; exact Nat.le_refl _
    simp only [hle, ↓reduceIte]
    split <;> first | omega | exact Nat.zero_le _

private theorem opHash_bounds (st0 : EvalState) (op : UInt8) (pushDataLen : Nat) (hstk : AllItemsLe520 st0.stack) :
    let p := OpPartition.single op pushDataLen; let hw := opHashWork st0 op; let hc := opHashCalls st0 op
    hw.1 ≤ p.sha256Ops * 520 + p.hash160Ops * 520 + p.hash256Ops * 552 ∧ hc.1 ≤ p.sha256Ops + p.hash160Ops + 2 * p.hash256Ops ∧
    hw.2.1 ≤ p.ripemd160Ops * 520 + p.hash160Ops * 32 ∧ hc.2.1 ≤ p.ripemd160Ops + p.hash160Ops ∧
    hw.2.2 ≤ p.sha1Ops * 520 ∧ hc.2.2 ≤ p.sha1Ops ∧ (op ≤ 0x60 → hw = (0, 0, 0) ∧ hc = (0, 0, 0)) := by
  have hle60 : op ≤ 0x60 → opHashWork st0 op = (0, 0, 0) ∧ opHashCalls st0 op = (0, 0, 0) := by
    intro hle; have hnat : op.toNat ≤ 0x60 := UInt8.le_iff_toNat_le.mp hle
    have hne : ∀ m, 0xa6 ≤ m → (op.toNat == m) = false := fun m hm => beq_false_of_ne (by omega)
    unfold opHashWork opHashCalls; split; · exact ⟨rfl, rfl⟩
    cases st0.stack with | nil => exact ⟨rfl, rfl⟩ | cons _ _ => simp [hne 0xa6 (by omega), hne 0xa7 (by omega), hne 0xa8 (by omega), hne 0xa9 (by omega), hne 0xaa (by omega)]
  have hmain : (opHashWork st0 op).1 ≤ (OpPartition.single op pushDataLen).sha256Ops * 520 + (OpPartition.single op pushDataLen).hash160Ops * 520 + (OpPartition.single op pushDataLen).hash256Ops * 552 ∧
      (opHashCalls st0 op).1 ≤ (OpPartition.single op pushDataLen).sha256Ops + (OpPartition.single op pushDataLen).hash160Ops + 2 * (OpPartition.single op pushDataLen).hash256Ops ∧
      (opHashWork st0 op).2.1 ≤ (OpPartition.single op pushDataLen).ripemd160Ops * 520 + (OpPartition.single op pushDataLen).hash160Ops * 32 ∧
      (opHashCalls st0 op).2.1 ≤ (OpPartition.single op pushDataLen).ripemd160Ops + (OpPartition.single op pushDataLen).hash160Ops ∧
      (opHashWork st0 op).2.2 ≤ (OpPartition.single op pushDataLen).sha1Ops * 520 ∧ (opHashCalls st0 op).2.2 ≤ (OpPartition.single op pushDataLen).sha1Ops := by
    unfold opHashWork opHashCalls; split; · exact ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩
    cases hs : st0.stack with
    | nil => exact ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩
    | cons x _ =>
      have hx : x.length ≤ 520 := hstk x (by rw [hs]; simp); dsimp only
      by_cases h1 : (op.toNat == 0xa6) = true; · simp only [h1, ↓reduceIte]; unfold OpPartition.single; rw [(show ∀ k : UInt8, (k.toNat == 0xa6) = true → classifyOp k = .ripemd160 by decide) op h1]; exact ⟨Nat.zero_le _, Nat.zero_le _, by dsimp; omega, by dsimp; omega, Nat.zero_le _, Nat.zero_le _⟩
      simp only [Bool.eq_false_iff.mpr h1, Bool.false_eq_true, ↓reduceIte]
      by_cases h2 : (op.toNat == 0xa7) = true; · simp only [h2, ↓reduceIte]; unfold OpPartition.single; rw [(show ∀ k : UInt8, (k.toNat == 0xa7) = true → classifyOp k = .sha1 by decide) op h2]; exact ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, by dsimp; omega, by dsimp; omega⟩
      simp only [Bool.eq_false_iff.mpr h2, Bool.false_eq_true, ↓reduceIte]
      by_cases h3 : (op.toNat == 0xa8) = true; · simp only [h3, ↓reduceIte]; unfold OpPartition.single; rw [(show ∀ k : UInt8, (k.toNat == 0xa8) = true → classifyOp k = .sha256 by decide) op h3]; exact ⟨by dsimp; omega, by dsimp; omega, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩
      simp only [Bool.eq_false_iff.mpr h3, Bool.false_eq_true, ↓reduceIte]
      by_cases h4 : (op.toNat == 0xa9) = true; · simp only [h4, ↓reduceIte]; unfold OpPartition.single; rw [(show ∀ k : UInt8, (k.toNat == 0xa9) = true → classifyOp k = .hash160 by decide) op h4]; exact ⟨by dsimp; omega, by dsimp; omega, by dsimp; omega, by dsimp; omega, Nat.zero_le _, Nat.zero_le _⟩
      simp only [Bool.eq_false_iff.mpr h4, Bool.false_eq_true, ↓reduceIte]
      by_cases h5 : (op.toNat == 0xaa) = true; · simp only [h5, ↓reduceIte]; unfold OpPartition.single; rw [(show ∀ k : UInt8, (k.toNat == 0xaa) = true → classifyOp k = .hash256 by decide) op h5]; exact ⟨by dsimp; omega, by dsimp; omega, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩
      simp only [Bool.eq_false_iff.mpr h5, Bool.false_eq_true, ↓reduceIte]; exact ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩
  exact ⟨hmain.1, hmain.2.1, hmain.2.2.1, hmain.2.2.2.1, hmain.2.2.2.2.1, hmain.2.2.2.2.2, hle60⟩

private structure StepSummary (sv : SigVersion) (maxScLen base : Nat) (tx : Tx) (nIn : Nat) (txdata : Option PrecomputedTxData)
    (st : EvalState) (c : Cost) (p : OpPartition) (eb tw : Nat) (res : Except ScriptError (EvalState × SigHashCache) × Cost) : Prop where
  ge : c.steps ≤ res.2.steps ∧ c.sha256Bytes ≤ res.2.sha256Bytes ∧ c.sha256Calls ≤ res.2.sha256Calls ∧
       c.ripemd160Bytes ≤ res.2.ripemd160Bytes ∧ c.ripemd160Calls ≤ res.2.ripemd160Calls ∧
       c.sha1Bytes ≤ res.2.sha1Bytes ∧ c.sha1Calls ≤ res.2.sha1Calls ∧ c.ecdsaChecks ≤ res.2.ecdsaChecks ∧
       c.schnorrChecks ≤ res.2.schnorrChecks ∧ c.findAndDeleteBytes ≤ res.2.findAndDeleteBytes ∧ c.stackCopyBytes ≤ res.2.stackCopyBytes
  tap_eq : res.2.tapTweaks = c.tapTweaks
  pkp_eq : res.2.pubkeyParses + c.ecdsaChecks + c.schnorrChecks = c.pubkeyParses + res.2.ecdsaChecks + res.2.schnorrChecks
  peak_le : res.2.peakAllocBytes ≤ max c.peakAllocBytes (base + statePeakCap st)
  rmdC_le : res.2.ripemd160Calls ≤ c.ripemd160Calls + p.ripemd160Ops + p.hash160Ops
  rmdB_le : res.2.ripemd160Bytes ≤ c.ripemd160Bytes + p.ripemd160Ops * 520 + p.hash160Ops * 32
  s1C_le : res.2.sha1Calls ≤ c.sha1Calls + p.sha1Ops
  s1B_le : res.2.sha1Bytes ≤ c.sha1Bytes + p.sha1Ops * 520
  scp_le : res.2.stackCopyBytes ≤ c.stackCopyBytes + stateStepExtra st + p.pushBytes + p.rollPickOps * 1520 + p.stackCopyOps * 1560
  tap_no_ec : sv = .tapscript → res.2.ecdsaChecks = c.ecdsaChecks
  tap_no_fad : sv = .tapscript → res.2.findAndDeleteBytes = c.findAndDeleteBytes
  pre_no_sch : sv = .base ∨ sv = .witnessV0 → res.2.schnorrChecks = c.schnorrChecks
  w0_no_fad : sv = .witnessV0 → res.2.findAndDeleteBytes = c.findAndDeleteBytes
  tap_sch_ops : sv = .tapscript → res.2.schnorrChecks ≤ c.schnorrChecks + p.checksigOps
  tap_sch_wt : sv = .tapscript → res.2.schnorrChecks ≤ c.schnorrChecks + tw
  tap_wt_le : sv = .tapscript → tw ≤ st.execdata.validationWeightLeft.toNat / 50
  tap_wt_ops : sv = .tapscript → tw ≤ p.checksigOps
  tap_shaC_le : sv = .tapscript → res.2.sha256Calls ≤ c.sha256Calls + p.sha256Ops + p.hash160Ops + 2 * p.hash256Ops + 2 * tw
  tap_shaB_tight : sv = .tapscript → res.2.sha256Bytes ≤ c.sha256Bytes + p.sha256Ops * 520 + p.hash160Ops * 520 + p.hash256Ops * 552 + tw * (176 + tapSpentCap txdata nIn) + (if tw > 0 ∧ st.execdata.outputHash.isNone then singleOutHashBytes tx nIn else 0)
  tap_steps_le : sv = .tapscript → res.2.steps ≤ c.steps + p.totalBytes + p.otherOps
  pre_simplex : sv ≠ .tapscript → p.hashOps + p.rollPickOps + p.stackCopyOps + eb ≤ 201 - st.nOpCount
  pre_ec_le : sv ≠ .tapscript → res.2.ecdsaChecks ≤ c.ecdsaChecks + eb
  pre_eb_stk : sv ≠ .tapscript → eb ≤ st.stack.length + 3
  pre_ops_stk : sv ≠ .tapscript → p.hashOps + p.rollPickOps + p.stackCopyOps + eb ≤ st.stack.length + st.altstack.length + 4
  pre_shaC_le : sv ≠ .tapscript → res.2.sha256Calls ≤ c.sha256Calls + p.sha256Ops + p.hash160Ops + 2 * p.hash256Ops + eb * (if sv == .witnessV0 then (if bip143CacheReady txdata then 4 else 8) else 2)
  pre_shaB_le : sv ≠ .tapscript → res.2.sha256Bytes ≤ c.sha256Bytes + p.sha256Ops * 520 + p.hash160Ops * 520 + p.hash256Ops * 552 + eb * sighashPerCheckCap tx nIn sv txdata maxScLen
  pre_fad_le : sv ≠ .tapscript → res.2.findAndDeleteBytes ≤ c.findAndDeleteBytes + eb * (if sv == .base then maxScLen else 0)
  pre_steps_le : sv ≠ .tapscript → res.2.steps ≤ c.steps + p.totalBytes + eb + p.otherOps
  post : match res.1 with
    | .error _ => res.2.curAllocBytes = base
    | .ok (st', _) => res.2.curAllocBytes = base + stateAlloc st' ∧ StateWF maxScLen st' ∧ st'.stack.length + st'.altstack.length ≤ 1000 ∧
      (sv ≠ .tapscript → st.nOpCount ≤ st'.nOpCount ∧ st'.nOpCount ≤ 201 ∧ p.hashOps + p.rollPickOps + p.stackCopyOps + eb + (201 - st'.nOpCount) ≤ 201 - st.nOpCount ∧
        eb + st'.stack.length ≤ st.stack.length + 3 ∧ p.hashOps + p.rollPickOps + p.stackCopyOps + eb + (st'.stack.length + st'.altstack.length) ≤ st.stack.length + st.altstack.length + 4) ∧
      (sv = .tapscript → tw + st'.execdata.validationWeightLeft.toNat / 50 ≤ st.execdata.validationWeightLeft.toNat / 50 ∧
        (st.execdata.outputHash.isNone = false → st'.execdata.outputHash.isNone = false) ∧
        (st'.execdata.outputHash.isNone = true → res.2.sha256Bytes ≤ c.sha256Bytes + p.sha256Ops * 520 + p.hash160Ops * 520 + p.hash256Ops * 552 + tw * (176 + tapSpentCap txdata nIn)))

private def evalFinish (st : EvalState) (bodyRes : Except ScriptError (EvalState × SigHashCache)) : CostM (Except ScriptError (EvalState × SigHashCache)) :=
  match bodyRes with
  | .error e => fun c => (.error e, (free (stateAlloc st) c).2)
  | .ok (st1, shc') => fun c =>
    let c1 := (adjustAlloc (stateAlloc st) (stateAlloc st1) c).2
    if st1.stack.length + st1.altstack.length > 1000 then (.error .stackSize, (free (stateAlloc st1) c1).2) else (.ok ({ st1 with opcodePos := st1.opcodePos + 1 }, shc'), c1)

private theorem evalFinish_eq_do (st : EvalState) (r : Except ScriptError (EvalState × SigHashCache)) (c0 : Cost) :
    ((pure r >>= fun bodyRes => match bodyRes with
      | .error e => do free (stateAlloc st); pure (Except.error e)
      | .ok (st1, shc') => do
        adjustAlloc (stateAlloc st) (stateAlloc st1)
        if st1.stack.length + st1.altstack.length > 1000 then do free (stateAlloc st1); pure (Except.error .stackSize)
        else pure (Except.ok ({ st1 with opcodePos := st1.opcodePos + 1 }, shc'))) : CostM _) c0 =
    evalFinish st r c0 := by
  unfold evalFinish; cases r with
  | error _ => rfl
  | ok p => rcases p with ⟨_, _⟩; dsimp only [Bind.bind, Pure.pure]; split <;> rfl

private theorem stepSummary_of_do {sv : SigVersion} {maxScLen base : Nat} {tx : Tx} {nIn : Nat} {txdata : Option PrecomputedTxData}
    {st : EvalState} {c cBody : Cost} {p : OpPartition} {eb tw : Nat} {r : Except ScriptError (EvalState × SigHashCache)}
    (h : StepSummary sv maxScLen base tx nIn txdata st c p eb tw (evalFinish st r cBody)) :
    StepSummary sv maxScLen base tx nIn txdata st c p eb tw
      (((pure r >>= fun bodyRes => match bodyRes with
        | .error e => do free (stateAlloc st); pure (Except.error e)
        | .ok (st1, shc') => do
          adjustAlloc (stateAlloc st) (stateAlloc st1)
          if st1.stack.length + st1.altstack.length > 1000 then do free (stateAlloc st1); pure (Except.error .stackSize)
          else pure (Except.ok ({ st1 with opcodePos := st1.opcodePos + 1 }, shc'))) : CostM _) cBody) := by
  rw [evalFinish_eq_do]; exact h

private theorem finish_alloc_cost {maxScLen base : Nat} {st : EvalState} {c cBody d : Cost} {bodyRes : Except ScriptError (EvalState × SigHashCache)}
    (hb : CostBound c cBody d) (hcur : c.curAllocBytes = base + stateAlloc st)
    (hok : ∀ st1 shc', bodyRes = .ok (st1, shc') → stateAlloc st1 ≤ statePeakCap st ∧ (st1.stack.length + st1.altstack.length ≤ 1000 → StateWF maxScLen st1)) :
    let res := evalFinish st bodyRes cBody
    CostBound c { res.2 with curAllocBytes := c.curAllocBytes, peakAllocBytes := c.peakAllocBytes } d ∧
    res.2.sha256Bytes = cBody.sha256Bytes ∧ res.2.steps = cBody.steps ∧ res.2.peakAllocBytes ≤ max c.peakAllocBytes (base + statePeakCap st) ∧
    (match res.1 with
     | .error _ => res.2.curAllocBytes = base
     | .ok (st', shc') => ∃ st1, bodyRes = .ok (st1, shc') ∧ st' = { st1 with opcodePos := st1.opcodePos + 1 } ∧ res.2.curAllocBytes = base + stateAlloc st' ∧ StateWF maxScLen st' ∧ st'.stack.length + st'.altstack.length ≤ 1000) := by
  have hcurB : cBody.curAllocBytes = base + stateAlloc st := hb.cur_eq.trans hcur
  have hpkB : cBody.peakAllocBytes = c.peakAllocBytes := hb.peak_eq
  unfold evalFinish; cases hbr : bodyRes with
  | error e => dsimp only [Bind.bind, Pure.pure, free]; exact ⟨⟨hb.ge, hb.le, hb.tap_eq, hb.pkp_eq, rfl, rfl⟩, rfl, rfl, by rw [hpkB]; exact Nat.le_max_left _ _, by rw [hcurB]; omega⟩
  | ok p =>
    rcases p with ⟨st1, shc'⟩; have ⟨hsa1, hwf1⟩ := hok st1 shc' hbr
    have ha_cur := adjustAlloc_cur (stateAlloc st) (stateAlloc st1) base cBody hcurB
    have ha_pk := adjustAlloc_peak_le (stateAlloc st) (stateAlloc st1) base cBody hcurB
    have ha_eq := adjustAlloc_nonalloc_eq (stateAlloc st) (stateAlloc st1) cBody
    have ha_ceq := adjustAlloc_nonalloc_calls_eq (stateAlloc st) (stateAlloc st1) cBody
    have hcb_mk : CostBound c { (adjustAlloc (stateAlloc st) (stateAlloc st1) cBody).2 with curAllocBytes := c.curAllocBytes, peakAllocBytes := c.peakAllocBytes } d := by
      rcases hb.ge with ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11⟩; rcases hb.le with ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11⟩
      exact ⟨⟨by rw [ha_eq.1]; exact g1, by rw [ha_eq.2.1]; exact g2, by rw [ha_ceq.1]; exact g3, by rw [ha_eq.2.2.1]; exact g4, by rw [ha_ceq.2.1]; exact g5, by rw [ha_eq.2.2.2.1]; exact g6, by rw [ha_ceq.2.2]; exact g7, by rw [ha_eq.2.2.2.2.1]; exact g8, by rw [ha_eq.2.2.2.2.2.1]; exact g9, by rw [ha_eq.2.2.2.2.2.2.1]; exact g10, by rw [ha_eq.2.2.2.2.2.2.2.1]; exact g11⟩,
        ⟨by rw [ha_eq.1]; exact l1, by rw [ha_eq.2.1]; exact l2, by rw [ha_ceq.1]; exact l3, by rw [ha_eq.2.2.1]; exact l4, by rw [ha_ceq.2.1]; exact l5, by rw [ha_eq.2.2.2.1]; exact l6, by rw [ha_ceq.2.2]; exact l7, by rw [ha_eq.2.2.2.2.1]; exact l8, by rw [ha_eq.2.2.2.2.2.1]; exact l9, by rw [ha_eq.2.2.2.2.2.2.1]; exact l10, by rw [ha_eq.2.2.2.2.2.2.2.1]; exact l11⟩,
        by rw [ha_eq.2.2.2.2.2.2.2.2.1]; exact hb.tap_eq, by rw [ha_eq.2.2.2.2.2.2.2.2.2, ha_eq.2.2.2.2.1, ha_eq.2.2.2.2.2.1]; exact hb.pkp_eq, rfl, rfl⟩
    have hpk_adj : (adjustAlloc (stateAlloc st) (stateAlloc st1) cBody).2.peakAllocBytes ≤ max c.peakAllocBytes (base + statePeakCap st) := by
      rw [hpkB] at ha_pk; exact Nat.le_trans ha_pk (Nat.max_le.mpr ⟨Nat.le_max_left _ _, Nat.le_trans (Nat.add_le_add_left hsa1 base) (Nat.le_max_right _ _)⟩)
    dsimp only; split
    · dsimp only [free]; exact ⟨hcb_mk, ha_eq.2.1, ha_eq.1, hpk_adj, by rw [ha_cur]; omega⟩
    · next hnot => have hle1 : st1.stack.length + st1.altstack.length ≤ 1000 := (by omega); exact ⟨hcb_mk, ha_eq.2.1, ha_eq.1, hpk_adj, ⟨st1, rfl, rfl, ha_cur, hwf1 hle1, hle1⟩⟩

private theorem stepSummary_early_err {sv : SigVersion} {maxScLen base : Nat} {tx : Tx} {nIn : Nat} {txdata : Option PrecomputedTxData}
    {st : EvalState} {c : Cost} {e : ScriptError} (hcur : c.curAllocBytes = base + stateAlloc st) :
    StepSummary sv maxScLen base tx nIn txdata st c { otherOps := 1 } 0 0
      (.error e, { (tick 1 c).2 with curAllocBytes := (tick 1 c).2.curAllocBytes - stateAlloc st }) := by
  refine ⟨⟨by simp [tick], Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩,
    rfl, rfl, Nat.le_max_left _ _, Nat.le_add_right _ _, Nat.le_add_right _ _, Nat.le_add_right _ _, Nat.le_add_right _ _, by dsimp only [tick]; omega,
    fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => Nat.le_add_right _ _, fun _ => Nat.le_add_right _ _, fun _ => Nat.zero_le _,
    fun _ => Nat.zero_le _, fun _ => Nat.le_add_right _ _, fun _ => by dsimp only [tick]; omega, fun _ => by simp [tick, OpPartition.totalBytes],
    fun _ => by simp [OpPartition.hashOps], fun _ => Nat.le_add_right _ _, fun _ => Nat.zero_le _, fun _ => by simp [OpPartition.hashOps],
    fun _ => Nat.le_add_right _ _, fun _ => Nat.le_add_right _ _, fun _ => Nat.le_add_right _ _, fun _ => by simp [tick, OpPartition.totalBytes], by dsimp only [tick]; rw [hcur]; omega⟩

private theorem stepSummary_of_finish {sv : SigVersion} {maxScLen base : Nat} {tx : Tx} {nIn : Nat} {txdata : Option PrecomputedTxData}
    {st : EvalState} {c cBody d : Cost} {bodyRes : Except ScriptError (EvalState × SigHashCache)} {p : OpPartition} {eb tw : Nat}
    (hb : CostBound c cBody d) (hcur : c.curAllocBytes = base + stateAlloc st)
    (hrmdC : d.ripemd160Calls ≤ p.ripemd160Ops + p.hash160Ops) (hrmdB : d.ripemd160Bytes ≤ p.ripemd160Ops * 520 + p.hash160Ops * 32)
    (hs1C : d.sha1Calls ≤ p.sha1Ops) (hs1B : d.sha1Bytes ≤ p.sha1Ops * 520)
    (hscp : d.stackCopyBytes ≤ stateStepExtra st + p.pushBytes + p.rollPickOps * 1520 + p.stackCopyOps * 1560)
    (htap_ec : sv = .tapscript → d.ecdsaChecks = 0) (htap_fad : sv = .tapscript → d.findAndDeleteBytes = 0)
    (hpre_sch : sv = .base ∨ sv = .witnessV0 → d.schnorrChecks = 0) (hw0_fad : sv = .witnessV0 → d.findAndDeleteBytes = 0)
    (htap_sch_ops : sv = .tapscript → d.schnorrChecks ≤ p.checksigOps) (htap_sch_wt : sv = .tapscript → d.schnorrChecks ≤ tw)
    (htap_wt_le : sv = .tapscript → tw ≤ st.execdata.validationWeightLeft.toNat / 50) (htap_wt_ops : sv = .tapscript → tw ≤ p.checksigOps)
    (htap_shaC : sv = .tapscript → d.sha256Calls ≤ p.sha256Ops + p.hash160Ops + 2 * p.hash256Ops + 2 * tw)
    (htap_shaB : sv = .tapscript → d.sha256Bytes ≤ p.sha256Ops * 520 + p.hash160Ops * 520 + p.hash256Ops * 552 + tw * (176 + tapSpentCap txdata nIn) + (if tw > 0 ∧ st.execdata.outputHash.isNone then singleOutHashBytes tx nIn else 0))
    (htap_steps : sv = .tapscript → d.steps ≤ p.totalBytes + p.otherOps)
    (hpre_sim : sv ≠ .tapscript → p.hashOps + p.rollPickOps + p.stackCopyOps + eb ≤ 201 - st.nOpCount)
    (hpre_ec : sv ≠ .tapscript → d.ecdsaChecks ≤ eb) (hpre_eb_stk : sv ≠ .tapscript → eb ≤ st.stack.length + 3)
    (hpre_ops_stk : sv ≠ .tapscript → p.hashOps + p.rollPickOps + p.stackCopyOps + eb ≤ st.stack.length + st.altstack.length + 4)
    (hpre_shaC : sv ≠ .tapscript → d.sha256Calls ≤ p.sha256Ops + p.hash160Ops + 2 * p.hash256Ops + eb * (if sv == .witnessV0 then (if bip143CacheReady txdata then 4 else 8) else 2))
    (hpre_shaB : sv ≠ .tapscript → d.sha256Bytes ≤ p.sha256Ops * 520 + p.hash160Ops * 520 + p.hash256Ops * 552 + eb * sighashPerCheckCap tx nIn sv txdata maxScLen)
    (hpre_fad : sv ≠ .tapscript → d.findAndDeleteBytes ≤ eb * (if sv == .base then maxScLen else 0))
    (hpre_steps : sv ≠ .tapscript → d.steps ≤ p.totalBytes + eb + p.otherOps)
    (hok : ∀ st1 shc', bodyRes = .ok (st1, shc') → stateAlloc st1 ≤ statePeakCap st ∧ (st1.stack.length + st1.altstack.length ≤ 1000 → StateWF maxScLen st1) ∧
      (sv ≠ .tapscript → st.nOpCount ≤ st1.nOpCount ∧ st1.nOpCount ≤ 201 ∧ p.hashOps + p.rollPickOps + p.stackCopyOps + eb + (201 - st1.nOpCount) ≤ 201 - st.nOpCount ∧
        eb + st1.stack.length ≤ st.stack.length + 3 ∧ p.hashOps + p.rollPickOps + p.stackCopyOps + eb + (st1.stack.length + st1.altstack.length) ≤ st.stack.length + st.altstack.length + 4) ∧
      (sv = .tapscript → tw + st1.execdata.validationWeightLeft.toNat / 50 ≤ st.execdata.validationWeightLeft.toNat / 50 ∧
        (st.execdata.outputHash.isNone = false → st1.execdata.outputHash.isNone = false) ∧
        (st1.execdata.outputHash.isNone = true → cBody.sha256Bytes ≤ c.sha256Bytes + p.sha256Ops * 520 + p.hash160Ops * 520 + p.hash256Ops * 552 + tw * (176 + tapSpentCap txdata nIn)))) :
    StepSummary sv maxScLen base tx nIn txdata st c p eb tw (evalFinish st bodyRes cBody) := by
  have ⟨hf, hshaEq, _, hpk, hpost⟩ := finish_alloc_cost (maxScLen := maxScLen) hb hcur (fun st1 shc' h => ⟨(hok st1 shc' h).1, (hok st1 shc' h).2.1⟩)
  rcases hf.ge with ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11⟩; rcases hf.le with ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11⟩
  dsimp only at g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11 l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11
  refine ⟨⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11⟩, hf.tap_eq, hf.pkp_eq, hpk, by omega, by omega, by omega, by omega, by omega,
    fun ht => by have := htap_ec ht; omega, fun ht => by have := htap_fad ht; omega, fun hp => by have := hpre_sch hp; omega, fun hw => by have := hw0_fad hw; omega,
    fun ht => by have := htap_sch_ops ht; omega, fun ht => by have := htap_sch_wt ht; omega, htap_wt_le, htap_wt_ops,
    fun ht => by have := htap_shaC ht; omega, fun ht => by have := htap_shaB ht; omega, fun ht => by have := htap_steps ht; omega,
    hpre_sim, fun hnt => by have := hpre_ec hnt; omega, hpre_eb_stk, hpre_ops_stk, fun hnt => by have := hpre_shaC hnt; omega,
    fun hnt => by have := hpre_shaB hnt; omega, fun hnt => by have := hpre_fad hnt; omega, fun hnt => by have := hpre_steps hnt; omega, ?_⟩
  cases hfin : (evalFinish st bodyRes cBody).1 with
  | error e => rw [hfin] at hpost; exact hpost
  | ok q =>
    rcases q with ⟨st', shc'⟩; rw [hfin] at hpost; dsimp only at hpost; rcases hpost with ⟨st1, hbr, rfl, hcur', hwf', hle'⟩
    have ho := hok st1 shc' hbr
    exact ⟨hcur', hwf', hle', ho.2.2.1, fun ht => ⟨(ho.2.2.2 ht).1, (ho.2.2.2 ht).2.1, fun hn => by rw [hshaEq]; exact (ho.2.2.2 ht).2.2 hn⟩⟩

private theorem stepSummary_tick_err {sv : SigVersion} {maxScLen base : Nat} {tx : Tx} {nIn : Nat} {txdata : Option PrecomputedTxData}
    {st : EvalState} {c : Cost} {p : OpPartition} {e : ScriptError}
    (hcur : c.curAllocBytes = base + stateAlloc st) (hp_pos : 1 ≤ p.totalBytes) (hp_zero : p.hashOps + p.rollPickOps + p.stackCopyOps = 0) :
    StepSummary sv maxScLen base tx nIn txdata st c p 0 0 (evalFinish st (.error e) (tick 1 c).2) :=
  stepSummary_of_finish (CostBound.of_tick c 1) hcur (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => Nat.zero_le _) (fun _ => Nat.zero_le _) (fun _ => Nat.zero_le _)
    (fun _ => Nat.zero_le _) (fun _ => Nat.zero_le _) (fun _ => Nat.zero_le _) (fun _ => by dsimp; omega) (fun _ => by omega)
    (fun _ => Nat.le_refl _) (fun _ => Nat.zero_le _) (fun _ => by omega) (fun _ => Nat.zero_le _) (fun _ => Nat.zero_le _)
    (fun _ => Nat.zero_le _) (fun _ => by dsimp; omega) (fun _ _ h => by cases h)

private theorem stepSummary_other_timelock {sv : SigVersion} {maxScLen base : Nat} {tx : Tx} {nIn : Nat} {txdata : Option PrecomputedTxData}
    {st st0 : EvalState} {c cBody : Cost} {bodyRes : Except ScriptError (EvalState × SigHashCache)} {p : OpPartition}
    (hb : CostBound c cBody { steps := 2 }) (hcur : c.curAllocBytes = base + stateAlloc st) (hwf : StateWF maxScLen st)
    (hst0 : st0 = { st with nOpCount := st0.nOpCount }) (hnoc : sv ≠ .tapscript → st.nOpCount ≤ st0.nOpCount ∧ st0.nOpCount ≤ 201)
    (hp_eq : p = { otherOps := 1 }) (hok : ∀ st1 shc', bodyRes = .ok (st1, shc') → st1 = st0) :
    StepSummary sv maxScLen base tx nIn txdata st c p 0 0 (evalFinish st bodyRes cBody) := by
  refine stepSummary_of_finish hb hcur (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => Nat.zero_le _) (fun _ => Nat.zero_le _) (fun _ => Nat.zero_le _)
    (fun _ => Nat.zero_le _) (fun _ => Nat.zero_le _) (fun _ => Nat.zero_le _) (fun _ => by rw [hp_eq]; decide)
    (fun _ => by rw [hp_eq]; simp [OpPartition.hashOps]) (fun _ => Nat.le_refl _) (fun _ => Nat.zero_le _)
    (fun _ => by rw [hp_eq]; simp [OpPartition.hashOps]) (fun _ => Nat.zero_le _) (fun _ => Nat.zero_le _)
    (fun _ => Nat.zero_le _) (fun _ => by rw [hp_eq]; decide) ?_
  intro st1 shc' hbr; have hst1 := hok st1 shc' hbr; subst hst1
  have hwf0 : StateWF maxScLen st1 := by rw [hst0]; exact hwf
  have halloc : stateAlloc st1 = stateAlloc st := by rw [hst0]; rfl
  refine ⟨by rw [halloc]; exact stateAlloc_le_statePeakCap hwf, fun _ => hwf0,
    fun hnt => ⟨(hnoc hnt).1, (hnoc hnt).2, by rw [hp_eq]; simp [OpPartition.hashOps]; have := (hnoc hnt).1; omega, by rw [hst0]; dsimp only; omega, by rw [hp_eq, hst0]; simp [OpPartition.hashOps]⟩,
    fun _ => ⟨by rw [hst0]; dsimp only; omega, fun h => by rw [hst0]; exact h, fun _ => by have := hb.le.2.1; dsimp only at this; omega⟩⟩

private theorem costM_bind_step {α β : Type} (m : CostM α) (f : α → CostM β) (c0 : Cost) :
    (m >>= f) c0 = f (m c0).1 (m c0).2 := rfl

private theorem evalChecksigCost_tap_eq (sig pk pb : List UInt8) (ed : ExecData)
    (flags : VerifyFlags) (cc : CostChecker) (shc : SigHashCache) (c : Cost) :
    let r := evalChecksigTapscriptCost sig pk ed flags cc c
    evalChecksigCost sig pk pb ed flags cc .tapscript shc c =
      (match r.1 with | .error e => .error e | .ok (b, ed') => .ok (b, ed', shc), r.2) := by
  unfold evalChecksigCost; simp only [Bind.bind, Pure.pure]
  cases (evalChecksigTapscriptCost sig pk ed flags cc c).1 with | error _ => rfl | ok p => rcases p with ⟨_, _⟩; rfl

private theorem evalChecksigCost_pre_eq (sig pk pb : List UInt8) (ed : ExecData)
    (flags : VerifyFlags) (cc : CostChecker) (sv : SigVersion) (shc : SigHashCache) (c : Cost)
    (hsv : sv = .base ∨ sv = .witnessV0) :
    let r := evalChecksigPreTapscriptCost sig pk pb flags cc sv shc c
    evalChecksigCost sig pk pb ed flags cc sv shc c =
      (match r.1 with | .error e => .error e | .ok (b, shc') => .ok (b, ed, shc'), r.2) := by
  unfold evalChecksigCost; rcases hsv with rfl | rfl <;> (simp only [Bind.bind, Pure.pure]; cases (evalChecksigPreTapscriptCost sig pk pb flags cc _ shc c).1 with | error _ => rfl | ok p => rcases p with ⟨_, _⟩; rfl)

private theorem stepSummary_tap_checksig {maxScLen base : Nat} {tx : Tx} {nIn : Nat} {txdata : Option PrecomputedTxData}
    {st : EvalState} {c cBody : Cost} {bodyRes : Except ScriptError (EvalState × SigHashCache)} {p : OpPartition} {tw : Nat}
    (hp_eq : p = { checksigOps := 1 }) (htw1 : tw ≤ 1) (htw_le : tw ≤ st.execdata.validationWeightLeft.toNat / 50)
    (htot : CostBound c cBody (Cost.add { steps := 1 }
      { sha256Bytes := tw * (176 + tapSpentCap txdata nIn) + (if tw > 0 ∧ st.execdata.outputHash.isNone then singleOutHashBytes tx nIn else 0)
        sha256Calls := 2 * tw, schnorrChecks := tw }))
    (hcur : c.curAllocBytes = base + stateAlloc st)
    (hok : ∀ st1 shc', bodyRes = .ok (st1, shc') →
      stateAlloc st1 ≤ statePeakCap st ∧ StateWF maxScLen st1 ∧
      tw + st1.execdata.validationWeightLeft.toNat / 50 ≤ st.execdata.validationWeightLeft.toNat / 50 ∧
      (st.execdata.outputHash.isNone = false → st1.execdata.outputHash.isNone = false) ∧
      (st1.execdata.outputHash.isNone = true → cBody.sha256Bytes ≤ c.sha256Bytes + tw * (176 + tapSpentCap txdata nIn))) :
    StepSummary .tapscript maxScLen base tx nIn txdata st c p 0 tw (evalFinish st bodyRes cBody) :=
  stepSummary_of_finish htot hcur
    (by simp [Cost.add]) (by simp [Cost.add]) (by simp [Cost.add]) (by simp [Cost.add]) (by simp [Cost.add])
    (fun _ => by simp [Cost.add]) (fun _ => by simp [Cost.add]) (fun h => by rcases h with h | h <;> cases h) (fun h => by cases h)
    (fun _ => by rw [hp_eq]; dsimp [Cost.add]; omega) (fun _ => by dsimp [Cost.add]; omega) (fun _ => htw_le)
    (fun _ => by rw [hp_eq]; dsimp; omega) (fun _ => by rw [hp_eq]; dsimp [Cost.add]; omega)
    (fun _ => by rw [hp_eq]; dsimp [Cost.add]; omega) (fun _ => by rw [hp_eq]; dsimp [Cost.add, OpPartition.totalBytes]; omega)
    (fun h => (h rfl).elim) (fun h => (h rfl).elim) (fun h => (h rfl).elim) (fun h => (h rfl).elim)
    (fun h => (h rfl).elim) (fun h => (h rfl).elim) (fun h => (h rfl).elim) (fun h => (h rfl).elim)
    (fun st1 shc' h => by
      have ⟨h1, h2, h3, h4, h5⟩ := hok st1 shc' h
      exact ⟨h1, fun _ => h2, fun hnt => (hnt rfl).elim, fun _ => ⟨h3, h4, fun hn => by have := h5 hn; rw [hp_eq]; dsimp; omega⟩⟩)

private theorem stepSummary_pre_checksig {sv : SigVersion} {maxScLen base : Nat} {tx : Tx} {nIn : Nat} {txdata : Option PrecomputedTxData}
    {st : EvalState} {c cBody : Cost} {bodyRes : Except ScriptError (EvalState × SigHashCache)} {p : OpPartition}
    (htap : sv ≠ .tapscript) (hp_eq : p = { checksigOps := 1 }) (h201 : st.nOpCount + 1 ≤ 201) (hpbc : st.pbegincodehash.length ≤ maxScLen)
    (htot : CostBound c cBody (Cost.add { steps := 1 }
      { steps := 1, sha256Bytes := sighashPerCheckCap tx nIn sv txdata st.pbegincodehash.length
        sha256Calls := if sv == .witnessV0 then (if bip143CacheReady txdata then 4 else 8) else 2
        ecdsaChecks := 1, findAndDeleteBytes := if sv == .base then st.pbegincodehash.length else 0 }))
    (hcur : c.curAllocBytes = base + stateAlloc st)
    (hok : ∀ st1 shc', bodyRes = .ok (st1, shc') →
      stateAlloc st1 ≤ statePeakCap st ∧ StateWF maxScLen st1 ∧ st1.nOpCount = st.nOpCount + 1 ∧
      st1.stack.length + 1 ≤ st.stack.length ∧ st1.altstack.length = st.altstack.length) :
    StepSummary sv maxScLen base tx nIn txdata st c p 1 0 (evalFinish st bodyRes cBody) := by
  have hcap := sighashPerCheckCap_mono (tx := tx) (nIn := nIn) (sv := sv) (txdata := txdata) hpbc
  exact stepSummary_of_finish htot hcur
    (by simp [Cost.add]) (by simp [Cost.add]) (by simp [Cost.add]) (by simp [Cost.add]) (by simp [Cost.add])
    (fun ht => (htap ht).elim) (fun ht => (htap ht).elim) (fun _ => by simp [Cost.add]) (fun hw => by rw [hw]; simp [Cost.add])
    (fun ht => (htap ht).elim) (fun ht => (htap ht).elim) (fun ht => (htap ht).elim) (fun ht => (htap ht).elim)
    (fun ht => (htap ht).elim) (fun ht => (htap ht).elim) (fun ht => (htap ht).elim)
    (fun _ => by rw [hp_eq]; simp [OpPartition.hashOps]; omega) (fun _ => by simp [Cost.add]) (fun _ => by omega)
    (fun _ => by rw [hp_eq]; simp [OpPartition.hashOps]) (fun _ => by rw [hp_eq]; dsimp [Cost.add]; omega)
    (fun _ => by rw [hp_eq]; dsimp [Cost.add]; omega) (fun _ => by dsimp [Cost.add]; split <;> omega)
    (fun _ => by rw [hp_eq]; dsimp [Cost.add, OpPartition.totalBytes]; omega)
    (fun st1 shc' h => by
      have ⟨h1, h2, h3, h4, h5⟩ := hok st1 shc' h
      exact ⟨h1, fun _ => h2, fun _ => ⟨by omega, by omega, by rw [hp_eq]; simp [OpPartition.hashOps]; omega, by omega, by rw [hp_eq]; simp [OpPartition.hashOps]; omega⟩, fun ht => (htap ht).elim⟩)

private theorem stepSummary_pre_multisig {sv : SigVersion} {maxScLen base : Nat} {tx : Tx} {nIn : Nat} {txdata : Option PrecomputedTxData}
    {st : EvalState} {c cBody d : Cost} {bodyRes : Except ScriptError (EvalState × SigHashCache)} {p : OpPartition} {nk : Nat}
    (htap : sv ≠ .tapscript) (hp_eq : p = { checkmultisigOps := 1 }) (h201 : st.nOpCount + 1 + nk ≤ 201) (hstk : nk ≤ st.stack.length)
    (htot : CostBound c cBody d) (hcur : c.curAllocBytes = base + stateAlloc st)
    (hd_z : d.ripemd160Calls = 0 ∧ d.ripemd160Bytes = 0 ∧ d.sha1Calls = 0 ∧ d.sha1Bytes = 0 ∧ d.stackCopyBytes = 0 ∧ d.schnorrChecks = 0)
    (hd_b : d.ecdsaChecks ≤ nk ∧ d.steps ≤ 1 + nk ∧ d.sha256Calls ≤ nk * (if sv == .witnessV0 then (if bip143CacheReady txdata then 4 else 8) else 2) ∧
      d.sha256Bytes ≤ nk * sighashPerCheckCap tx nIn sv txdata maxScLen ∧ d.findAndDeleteBytes ≤ nk * (if sv == .base then maxScLen else 0) ∧
      (sv = .witnessV0 → d.findAndDeleteBytes = 0))
    (hok : ∀ st1 shc', bodyRes = .ok (st1, shc') →
      stateAlloc st1 ≤ statePeakCap st ∧ StateWF maxScLen st1 ∧ st1.nOpCount = st.nOpCount + 1 + nk ∧
      nk + st1.stack.length ≤ st.stack.length + 3 ∧ st1.altstack.length = st.altstack.length) :
    StepSummary sv maxScLen base tx nIn txdata st c p nk 0 (evalFinish st bodyRes cBody) :=
  stepSummary_of_finish htot hcur
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (fun ht => (htap ht).elim) (fun ht => (htap ht).elim) (fun _ => hd_z.2.2.2.2.2) hd_b.2.2.2.2.2
    (fun ht => (htap ht).elim) (fun ht => (htap ht).elim) (fun ht => (htap ht).elim) (fun ht => (htap ht).elim)
    (fun ht => (htap ht).elim) (fun ht => (htap ht).elim) (fun ht => (htap ht).elim)
    (fun _ => by rw [hp_eq]; simp [OpPartition.hashOps]; omega) (fun _ => hd_b.1) (fun _ => by omega)
    (fun _ => by rw [hp_eq]; simp [OpPartition.hashOps]; omega) (fun _ => by rw [hp_eq]; dsimp; omega)
    (fun _ => by rw [hp_eq]; dsimp; omega) (fun _ => hd_b.2.2.2.2.1)
    (fun _ => by rw [hp_eq]; dsimp [OpPartition.totalBytes]; omega)
    (fun st1 shc' h => by
      have ⟨h1, h2, h3, h4, h5⟩ := hok st1 shc' h
      exact ⟨h1, fun _ => h2, fun _ => ⟨by omega, by omega, by rw [hp_eq]; simp [OpPartition.hashOps]; omega, h4, by rw [hp_eq]; simp [OpPartition.hashOps]; omega⟩, fun ht => (htap ht).elim⟩)

private theorem evalOneOpCost_step (st : EvalState) (op : UInt8) (pushData rest : List UInt8)
    (flags : VerifyFlags) (tx : Tx) (nIn : Nat) (amount : Int64) (txdata : Option PrecomputedTxData)
    (sv : SigVersion) (shc : SigHashCache) (c : Cost) (base maxScLen : Nat)
    (hv : validPrevoutHashes tx) (hpre : ValidPrecomputedHashes txdata)
    (hsv : sv = .base ∨ sv = .witnessV0 ∨ sv = .tapscript)
    (hwf : StateWF maxScLen st) (hrest : rest.length ≤ maxScLen)
    (hop : sv ≠ .tapscript → st.nOpCount ≤ 201) (hcur : c.curAllocBytes = base + stateAlloc st) :
    ∃ (p : OpPartition) (eb tw : Nat), p.totalBytes ≤ 1 + pushData.length ∧
      StepSummary sv maxScLen base tx nIn txdata st c p eb tw
        (evalOneOpCost st op pushData rest flags (realCostChecker tx nIn amount txdata) sv shc c) := by
  by_cases hpush : pushData.length > 520
  · unfold evalOneOpCost; simp only [hpush, ↓reduceIte, Bind.bind, Pure.pure, free]
    exact ⟨{ otherOps := 1 }, 0, 0, by simp [OpPartition.totalBytes], stepSummary_early_err hcur⟩
  have hpush_le : pushData.length ≤ 520 := by omega
  cases hnoc : nextOpCount sv op st.nOpCount with
  | error _ =>
    unfold evalOneOpCost; simp only [hpush, hnoc, ↓reduceIte, Bind.bind, Pure.pure, free]
    exact ⟨{ otherOps := 1 }, 0, 0, by simp [OpPartition.totalBytes], stepSummary_early_err hcur⟩
  | ok nOpCount' =>
    by_cases hdis : isDisabledOpcode op = true
    · unfold evalOneOpCost; simp only [hpush, hnoc, hdis, ↓reduceIte, Bind.bind, Pure.pure, free]
      exact ⟨{ otherOps := 1 }, 0, 0, by simp [OpPartition.totalBytes], stepSummary_early_err hcur⟩
    have hdisf := Bool.eq_false_iff.mpr hdis
    by_cases hcs : (op == 0xab && sv == .base && flags.constScriptCode) = true
    · unfold evalOneOpCost; simp only [hpush, hnoc, hdisf, hcs, Bool.false_eq_true, ↓reduceIte, Bind.bind, Pure.pure, free]
      exact ⟨{ otherOps := 1 }, 0, 0, by simp [OpPartition.totalBytes], stepSummary_early_err hcur⟩
    have hcsf := Bool.eq_false_iff.mpr hcs
    have hnoc_info : sv ≠ .tapscript → st.nOpCount ≤ nOpCount' ∧ nOpCount' ≤ 201 ∧ (op > 0x60 → nOpCount' = st.nOpCount + 1) := by
      intro hnt; have hbw : (sv == .base || sv == .witnessV0) = true := by rcases hsv with rfl | rfl | rfl; decide; decide; exact (hnt rfl).elim
      unfold nextOpCount at hnoc; simp only [hbw, ↓reduceIte] at hnoc
      by_cases hgt : op > 0x60
      · simp only [hgt, ↓reduceIte] at hnoc; split at hnoc; · cases hnoc
        cases hnoc; exact ⟨by omega, by omega, fun _ => rfl⟩
      · simp only [hgt, ↓reduceIte] at hnoc; cases hnoc; exact ⟨Nat.le_refl _, hop hnt, fun h => (hgt h).elim⟩
    let st0 : EvalState := { st with nOpCount := nOpCount' }
    have hwf0 : StateWF maxScLen st0 := hwf
    have htick := CostBound.of_tick c 1
    let p := OpPartition.single op pushData.length
    have hp_bytes : p.totalBytes ≤ 1 + pushData.length := opPartition_single_totalBytes_le op pushData.length
    have hp_pos : 1 ≤ p.totalBytes := by unfold p OpPartition.single OpPartition.totalBytes; cases classifyOp op <;> dsimp only <;> omega
    have hsal := stateAlloc_le_statePeakCap hwf
    unfold evalOneOpCost; rw [costM_bind_step]; simp only [hpush, hnoc, hdisf, hcsf, Bool.false_eq_true, ↓reduceIte]
    by_cases hcs1 : (st.vfExec.allTrue && (op.toNat == 0xac || op.toNat == 0xad)) = true
    · simp only [hcs1, ↓reduceIte]
      have hcat : classifyOp op = .checksig := (show ∀ k : UInt8, (k.toNat == 0xac || k.toNat == 0xad) = true → classifyOp k = .checksig by decide) op ((Bool.and_eq_true _ _).mp hcs1).2
      have hgt60 : op > 0x60 := classifyOp_gt60 op (by rw [hcat]; decide) (by rw [hcat]; decide)
      have hp_eq : p = { checksigOps := 1 } := by unfold p OpPartition.single; rw [hcat]
      have hp_z : p.hashOps + p.rollPickOps + p.stackCopyOps = 0 := by rw [hp_eq]; decide
      cases hs : st.stack with
      | nil => dsimp only; exact ⟨p, 0, 0, hp_bytes, stepSummary_of_do (stepSummary_tick_err hcur hp_pos hp_z)⟩
      | cons pk r0 => cases r0 with
        | nil => dsimp only; exact ⟨p, 0, 0, hp_bytes, stepSummary_of_do (stepSummary_tick_err hcur hp_pos hp_z)⟩
        | cons sig r =>
          dsimp only; rw [costM_bind_step]
          have hw := hwf.1; rw [hs] at hw; have hwr := allItems_tl (allItems_tl hw)
          have hstk_len : st.stack.length = r.length + 2 := by rw [hs]; simp
          by_cases htap : sv = .tapscript
          · subst htap; rw [evalChecksigCost_tap_eq]; dsimp only
            obtain ⟨tw, htw1, htw_le, htb, hwt_ok⟩ := evalChecksigTapscriptCost_bound sig pk st.execdata flags tx nIn amount txdata (tick 1 c).2 hv
            have htot := htick.trans htb; refine ⟨p, 0, tw, hp_bytes, ?_⟩
            cases hrcs : (evalChecksigTapscriptCost sig pk st.execdata flags (realCostChecker tx nIn amount txdata) (tick 1 c).2).1 with
            | error e => dsimp only; exact stepSummary_of_do (stepSummary_tap_checksig hp_eq htw1 htw_le htot hcur (fun _ _ h => by cases h))
            | ok q =>
              rcases q with ⟨okSig, ed'⟩; dsimp only
              have ⟨w1, w2, w3⟩ := hwt_ok okSig ed' hrcs
              have hsha : ed'.outputHash.isNone = true → (evalChecksigTapscriptCost sig pk st.execdata flags (realCostChecker tx nIn amount txdata) (tick 1 c).2).2.sha256Bytes ≤ c.sha256Bytes + tw * (176 + tapSpentCap txdata nIn) :=
                fun hn => by simpa [tick] using w3 hn
              by_cases had : (op.toNat == 0xad) = true
              · simp only [had, ↓reduceIte]; cases okSig with
                | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact stepSummary_of_do (stepSummary_tap_checksig hp_eq htw1 htw_le htot hcur (fun _ _ h => by cases h))
                | true =>
                  simp only [↓reduceIte]; exact stepSummary_of_do (stepSummary_tap_checksig hp_eq htw1 htw_le htot hcur (fun st1 shc' h => by
                    cases h; exact ⟨Nat.le_trans (show stateAlloc { st0 with stack := r, execdata := ed' } ≤ stateAlloc st by dsimp [stateAlloc, st0]; rw [hs]; simp only [stackBytes_cons]; omega) hsal, ⟨hwr, hwf.2.1, hwf.2.2⟩, w1, w2, hsha⟩))
              · simp only [Bool.eq_false_iff.mpr had, Bool.false_eq_true, ↓reduceIte]
                have hbf : (if okSig = true then vchTrue else vchFalse).length ≤ 1 := by cases okSig <;> simp [vchTrue, vchFalse]
                exact stepSummary_of_do (stepSummary_tap_checksig hp_eq htw1 htw_le htot hcur (fun st1 shc' h => by
                  cases h; exact ⟨Nat.le_trans (show stateAlloc { st0 with stack := (if okSig = true then vchTrue else vchFalse) :: r, execdata := ed' } ≤ stateAlloc st by dsimp [stateAlloc, st0]; rw [hs]; simp only [stackBytes_cons]; omega) hsal, ⟨allItems_cons (by omega) hwr, hwf.2.1, hwf.2.2⟩, w1, w2, hsha⟩))
          · have hpre_sv : sv = .base ∨ sv = .witnessV0 := by rcases hsv with rfl | rfl | rfl; exact Or.inl rfl; exact Or.inr rfl; exact (htap rfl).elim
            rw [evalChecksigCost_pre_eq _ _ _ _ _ _ _ _ _ hpre_sv]; dsimp only
            have htot := htick.trans (evalChecksigPreTapscriptCost_bound sig pk st.pbegincodehash flags tx nIn amount txdata sv shc (tick 1 c).2 hv hpre hpre_sv)
            have hnoc1 := hnoc_info htap; have hne1 := hnoc1.2.2 hgt60; have h201 : st.nOpCount + 1 ≤ 201 := by omega
            refine ⟨p, 1, 0, hp_bytes, ?_⟩
            cases hrcs : (evalChecksigPreTapscriptCost sig pk st.pbegincodehash flags (realCostChecker tx nIn amount txdata) sv shc (tick 1 c).2).1 with
            | error e => dsimp only; exact stepSummary_of_do (stepSummary_pre_checksig htap hp_eq h201 hwf.2.2 htot hcur (fun _ _ h => by cases h))
            | ok q =>
              rcases q with ⟨okSig, shc1⟩; dsimp only
              by_cases had : (op.toNat == 0xad) = true
              · simp only [had, ↓reduceIte]; cases okSig with
                | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact stepSummary_of_do (stepSummary_pre_checksig htap hp_eq h201 hwf.2.2 htot hcur (fun _ _ h => by cases h))
                | true =>
                  simp only [↓reduceIte]; exact stepSummary_of_do (stepSummary_pre_checksig htap hp_eq h201 hwf.2.2 htot hcur (fun st1 shc' h => by
                    cases h; exact ⟨Nat.le_trans (show stateAlloc { st0 with stack := r } ≤ stateAlloc st by dsimp [stateAlloc, st0]; rw [hs]; simp only [stackBytes_cons]; omega) hsal, ⟨hwr, hwf.2.1, hwf.2.2⟩, hne1, by dsimp; omega, rfl⟩))
              · simp only [Bool.eq_false_iff.mpr had, Bool.false_eq_true, ↓reduceIte]
                have hbf : (if okSig = true then vchTrue else vchFalse).length ≤ 1 := by cases okSig <;> simp [vchTrue, vchFalse]
                exact stepSummary_of_do (stepSummary_pre_checksig htap hp_eq h201 hwf.2.2 htot hcur (fun st1 shc' h => by
                  cases h; exact ⟨Nat.le_trans (show stateAlloc { st0 with stack := (if okSig = true then vchTrue else vchFalse) :: r } ≤ stateAlloc st by dsimp [stateAlloc, st0]; rw [hs]; simp only [stackBytes_cons]; omega) hsal, ⟨allItems_cons (by omega) hwr, hwf.2.1, hwf.2.2⟩, hne1, by simp; omega, rfl⟩))
    simp only [Bool.eq_false_iff.mpr hcs1, Bool.false_eq_true, ↓reduceIte]
    by_cases hcsa : (st.vfExec.allTrue && (op.toNat == 0xba)) = true
    · simp only [hcsa, ↓reduceIte]
      have hcat : classifyOp op = .checksig := (show ∀ k : UInt8, (k.toNat == 0xba) = true → classifyOp k = .checksig by decide) op ((Bool.and_eq_true _ _).mp hcsa).2
      have hp_eq : p = { checksigOps := 1 } := by unfold p OpPartition.single; rw [hcat]
      have hp_z : p.hashOps + p.rollPickOps + p.stackCopyOps = 0 := by rw [hp_eq]; decide
      by_cases hpre_sv : (sv == .base || sv == .witnessV0) = true
      · simp only [hpre_sv, ↓reduceIte]; exact ⟨p, 0, 0, hp_bytes, stepSummary_of_do (stepSummary_tick_err hcur hp_pos hp_z)⟩
      simp only [Bool.eq_false_iff.mpr hpre_sv, Bool.false_eq_true, ↓reduceIte]
      have htap : sv = .tapscript := by rcases hsv with rfl | rfl | rfl; simp at hpre_sv; simp at hpre_sv; rfl
      subst htap
      cases hs : st.stack with
      | nil => dsimp only; exact ⟨p, 0, 0, hp_bytes, stepSummary_of_do (stepSummary_tick_err hcur hp_pos hp_z)⟩
      | cons pk r0 => cases r0 with
        | nil => dsimp only; exact ⟨p, 0, 0, hp_bytes, stepSummary_of_do (stepSummary_tick_err hcur hp_pos hp_z)⟩
        | cons numBytes r1 => cases r1 with
          | nil => dsimp only; exact ⟨p, 0, 0, hp_bytes, stepSummary_of_do (stepSummary_tick_err hcur hp_pos hp_z)⟩
          | cons sig r =>
            dsimp only; cases hdec : ScriptNum.decode numBytes flags.minimalData 4 with
            | none => dsimp only; exact ⟨p, 0, 0, hp_bytes, stepSummary_of_do (stepSummary_tick_err hcur hp_pos hp_z)⟩
            | some num =>
              dsimp only; rw [costM_bind_step, evalChecksigCost_tap_eq]; dsimp only
              have := decode_4_bounds hdec
              obtain ⟨tw, htw1, htw_le, htb, hwt_ok⟩ := evalChecksigTapscriptCost_bound sig pk st.execdata flags tx nIn amount txdata (tick 1 c).2 hv
              have htot := htick.trans htb; refine ⟨p, 0, tw, hp_bytes, ?_⟩
              cases hrcs : (evalChecksigTapscriptCost sig pk st.execdata flags (realCostChecker tx nIn amount txdata) (tick 1 c).2).1 with
              | error e => dsimp only; exact stepSummary_of_do (stepSummary_tap_checksig hp_eq htw1 htw_le htot hcur (fun _ _ h => by cases h))
              | ok q =>
                rcases q with ⟨okSig, ed'⟩; dsimp only
                have ⟨w1, w2, w3⟩ := hwt_ok okSig ed' hrcs
                have hw := hwf.1; rw [hs] at hw; have hwr := allItems_tl (allItems_tl (allItems_tl hw))
                have hout : (serialize (num + if okSig = true then 1 else 0)).length ≤ 5 := by apply ScriptNum.serialize_length_5 <;> (split <;> omega)
                exact stepSummary_of_do (stepSummary_tap_checksig hp_eq htw1 htw_le htot hcur (fun st1 shc' h => by
                  cases h; exact ⟨Nat.le_trans (show stateAlloc { st0 with stack := serialize (num + if okSig = true then 1 else 0) :: r, execdata := ed' } ≤ stateAlloc st by dsimp [stateAlloc, st0]; rw [hs]; simp only [stackBytes_cons]; omega) hsal, ⟨allItems_cons (by omega) hwr, hwf.2.1, hwf.2.2⟩, w1, w2, fun hn => by simpa [tick] using w3 hn⟩))
    simp only [Bool.eq_false_iff.mpr hcsa, Bool.false_eq_true, ↓reduceIte]
    by_cases hms : (st.vfExec.allTrue && (op.toNat == 0xae || op.toNat == 0xaf)) = true
    · simp only [hms, ↓reduceIte]
      have hcat : classifyOp op = .checkmultisig := (show ∀ k : UInt8, (k.toNat == 0xae || k.toNat == 0xaf) = true → classifyOp k = .checkmultisig by decide) op ((Bool.and_eq_true _ _).mp hms).2
      have hgt60 : op > 0x60 := classifyOp_gt60 op (by rw [hcat]; decide) (by rw [hcat]; decide)
      have hp_eq : p = { checkmultisigOps := 1 } := by unfold p OpPartition.single; rw [hcat]
      have hp_z : p.hashOps + p.rollPickOps + p.stackCopyOps = 0 := by rw [hp_eq]; decide
      by_cases htap_b : (sv == .tapscript) = true
      · simp only [htap_b, ↓reduceIte]; exact ⟨p, 0, 0, hp_bytes, stepSummary_of_do (stepSummary_tick_err hcur hp_pos hp_z)⟩
      simp only [Bool.eq_false_iff.mpr htap_b, Bool.false_eq_true, ↓reduceIte]
      have hnt : sv ≠ .tapscript := fun h => by subst h; simp at htap_b
      have hpre_sv : sv = .base ∨ sv = .witnessV0 := by rcases hsv with rfl | rfl | rfl; exact Or.inl rfl; exact Or.inr rfl; exact (hnt rfl).elim
      have hnoc1 := hnoc_info hnt; have hne1 := hnoc1.2.2 hgt60
      cases hs : st.stack with
      | nil => dsimp only; exact ⟨p, 0, 0, hp_bytes, stepSummary_of_do (stepSummary_tick_err hcur hp_pos hp_z)⟩
      | cons nKeysBytes r1 =>
        dsimp only; cases ScriptNum.decode nKeysBytes flags.minimalData 4 with
        | none => dsimp only; exact ⟨p, 0, 0, hp_bytes, stepSummary_of_do (stepSummary_tick_err hcur hp_pos hp_z)⟩
        | some nkInt =>
          dsimp only; by_cases hnk_bad : (decide (nkInt < 0) || decide (nkInt > 20)) = true
          · simp only [hnk_bad, ↓reduceIte]; exact ⟨p, 0, 0, hp_bytes, stepSummary_of_do (stepSummary_tick_err hcur hp_pos hp_z)⟩
          simp only [Bool.eq_false_iff.mpr hnk_bad, Bool.false_eq_true, ↓reduceIte]
          by_cases hoc_gt : nOpCount' + (ScriptNum.getInt nkInt).toNat > 201
          · simp only [hoc_gt, ↓reduceIte]; exact ⟨p, 0, 0, hp_bytes, stepSummary_of_do (stepSummary_tick_err hcur hp_pos hp_z)⟩
          simp only [hoc_gt, ↓reduceIte]
          by_cases hr1_lt : r1.length < (ScriptNum.getInt nkInt).toNat
          · simp only [hr1_lt, ↓reduceIte]; exact ⟨p, 0, 0, hp_bytes, stepSummary_of_do (stepSummary_tick_err hcur hp_pos hp_z)⟩
          simp only [hr1_lt, ↓reduceIte]
          cases hafterP : r1.drop (ScriptNum.getInt nkInt).toNat with
          | nil => dsimp only; exact ⟨p, 0, 0, hp_bytes, stepSummary_of_do (stepSummary_tick_err hcur hp_pos hp_z)⟩
          | cons nSigsBytes r2 =>
            dsimp only; cases ScriptNum.decode nSigsBytes flags.minimalData 4 with
            | none => dsimp only; exact ⟨p, 0, 0, hp_bytes, stepSummary_of_do (stepSummary_tick_err hcur hp_pos hp_z)⟩
            | some nsInt =>
              dsimp only; by_cases hns_bad : (decide (nsInt < 0) || decide (nsInt > nkInt)) = true
              · simp only [hns_bad, ↓reduceIte]; exact ⟨p, 0, 0, hp_bytes, stepSummary_of_do (stepSummary_tick_err hcur hp_pos hp_z)⟩
              simp only [Bool.eq_false_iff.mpr hns_bad, Bool.false_eq_true, ↓reduceIte]
              by_cases hr2_bad : r2.length < (ScriptNum.getInt nsInt).toNat + 1
              · simp only [hr2_bad, ↓reduceIte]; exact ⟨p, 0, 0, hp_bytes, stepSummary_of_do (stepSummary_tick_err hcur hp_pos hp_z)⟩
              simp only [hr2_bad, ↓reduceIte]; rw [costM_bind_step]
              let nkNat := (ScriptNum.getInt nkInt).toNat; let nsNat := (ScriptNum.getInt nsInt).toNat
              have hns_le_nk : nsNat ≤ nkNat := by
                have h1 := Bool.eq_false_iff.mpr hnk_bad; have h2 := Bool.eq_false_iff.mpr hns_bad
                simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at h1 h2
                dsimp only [nkNat, nsNat]; unfold ScriptNum.getInt ScriptNum.int32Max ScriptNum.int32Min; split <;> (try split) <;> (try split) <;> (try split) <;> omega
              have hr1_len : r1.length = nkNat + (1 + r2.length) := by have := congrArg List.length hafterP; rw [List.length_drop, List.length_cons] at this; omega
              have hstk_len : st.stack.length = 1 + nkNat + 1 + r2.length := by rw [hs, List.length_cons]; omega
              have hpks_len : (r1.take nkNat).length = nkNat := by rw [List.length_take]; omega
              have hsigs_len : (r2.take nsNat).length = nsNat := by rw [List.length_take]; omega
              have h201 : st.nOpCount + 1 + nkNat ≤ 201 := by omega
              have ⟨hfd_b, hfd_len⟩ := findAndDeleteSigsCost_bound (r2.take nsNat) st.pbegincodehash flags sv (tick 1 c).2
              have h1 := htick.trans hfd_b
              have hfd_cap : (if sv == .base then (r2.take nsNat).length * st.pbegincodehash.length else 0) ≤ nkNat * (if sv == .base then maxScLen else 0) := by
                split; · rw [hsigs_len]; exact Nat.mul_le_mul hns_le_nk hwf.2.2
                simp
              refine ⟨p, nkNat, 0, hp_bytes, ?_⟩
              cases hsc : (findAndDeleteSigsCost (r2.take nsNat) st.pbegincodehash flags sv (tick 1 c).2).1 with
              | error e =>
                dsimp only
                exact stepSummary_of_do (stepSummary_pre_multisig hnt hp_eq h201 (by omega) h1 hcur (by simp [Cost.add])
                  ⟨by simp [Cost.add], by dsimp [Cost.add]; omega, by simp [Cost.add], by simp [Cost.add], by dsimp [Cost.add]; exact Nat.le_trans (by omega) hfd_cap, fun hw => by rw [hw]; simp [Cost.add]⟩ (fun _ _ h => by cases h))
              | ok scriptCode =>
                dsimp only; rw [costM_bind_step]
                have hsc_le := Nat.le_trans (hfd_len scriptCode hsc) hwf.2.2
                have hml := multisigLoopCost_bound (r2.take nsNat) (r1.take nkNat) scriptCode flags tx nIn amount txdata sv shc
                  (findAndDeleteSigsCost (r2.take nsNat) st.pbegincodehash flags sv (tick 1 c).2).2 hv hpre hpre_sv
                have htot := h1.trans hml
                have hmul_cap := Nat.mul_le_mul_left nkNat (sighashPerCheckCap_mono (tx := tx) (nIn := nIn) (sv := sv) (txdata := txdata) hsc_le)
                let dms := Cost.add (Cost.add { steps := 1 } { findAndDeleteBytes := if sv == .base then (r2.take nsNat).length * st.pbegincodehash.length else 0 })
                  { steps := (r1.take nkNat).length, sha256Bytes := (r1.take nkNat).length * sighashPerCheckCap tx nIn sv txdata scriptCode.length,
                    sha256Calls := (r1.take nkNat).length * (if sv == .witnessV0 then (if bip143CacheReady txdata then 4 else 8) else 2), ecdsaChecks := (r1.take nkNat).length }
                have hdb : dms.ecdsaChecks ≤ nkNat ∧ dms.steps ≤ 1 + nkNat ∧
                    dms.sha256Calls ≤ nkNat * (if sv == .witnessV0 then (if bip143CacheReady txdata then 4 else 8) else 2) ∧
                    dms.sha256Bytes ≤ nkNat * sighashPerCheckCap tx nIn sv txdata maxScLen ∧
                    dms.findAndDeleteBytes ≤ nkNat * (if sv == .base then maxScLen else 0) ∧ (sv = .witnessV0 → dms.findAndDeleteBytes = 0) :=
                  ⟨by dsimp [dms, Cost.add]; rw [hpks_len]; omega, by dsimp [dms, Cost.add]; rw [hpks_len]; omega, by dsimp [dms, Cost.add]; rw [hpks_len]; omega,
                   by dsimp [dms, Cost.add]; rw [hpks_len]; omega, by dsimp [dms, Cost.add]; exact Nat.le_trans (by omega) hfd_cap, fun hw => by dsimp [dms, Cost.add]; rw [hw]; simp⟩
                have hms_ok := fun (bodyRes : Except ScriptError (EvalState × SigHashCache)) hok =>
                  stepSummary_of_do (stepSummary_pre_multisig (bodyRes := bodyRes) hnt hp_eq h201 (by omega) htot hcur (by simp [Cost.add]) hdb hok)
                cases hmsr : (multisigLoopCost (r2.take nsNat) (r1.take nkNat) scriptCode flags (realCostChecker tx nIn amount txdata) sv shc
                    (findAndDeleteSigsCost (r2.take nsNat) st.pbegincodehash flags sv (tick 1 c).2).2).1 with
                | error e => dsimp only; exact hms_ok _ (fun _ _ h => by cases h)
                | ok q =>
                  rcases q with ⟨fSuccess, shc1⟩; dsimp only
                  by_cases hnf : (!fSuccess && flags.nullFail && (r2.take (ScriptNum.getInt nsInt).toNat).any (fun s => !s.isEmpty)) = true
                  · simp only [hnf, ↓reduceIte]; exact hms_ok _ (fun _ _ h => by cases h)
                  simp only [Bool.eq_false_iff.mpr hnf, Bool.false_eq_true, ↓reduceIte]
                  cases hafterS : r2.drop nsNat with
                  | nil => dsimp only; exact hms_ok _ (fun _ _ h => by cases h)
                  | cons dummy finalRest =>
                    dsimp only
                    by_cases hnd : (flags.nullDummy && !dummy.isEmpty) = true
                    · simp only [hnd, ↓reduceIte]; exact hms_ok _ (fun _ _ h => by cases h)
                    simp only [Bool.eq_false_iff.mpr hnd, Bool.false_eq_true, ↓reduceIte]
                    have hr2_len : r2.length = nsNat + 1 + finalRest.length := by have := congrArg List.length hafterS; rw [List.length_drop, List.length_cons] at this; omega
                    have hsb_le : stackBytes finalRest + 72 ≤ stackBytes st.stack := by
                      have h1 := stackBytes_drop_le nsNat r2; rw [hafterS, stackBytes_cons] at h1
                      have h2 := stackBytes_drop_le nkNat r1; rw [hafterP, stackBytes_cons] at h2
                      rw [hs, stackBytes_cons]; omega
                    have hfr_wf : AllItemsLe520 finalRest := fun y hy => by
                      have hy1 : y ∈ r2.drop nsNat := by rw [hafterS]; exact List.mem_cons_of_mem dummy hy
                      have hy2 : y ∈ r1.drop nkNat := by rw [hafterP]; exact List.mem_cons_of_mem nSigsBytes (List.mem_of_mem_drop hy1)
                      exact hwf.1 y (by rw [hs]; exact List.mem_cons_of_mem nKeysBytes (List.mem_of_mem_drop hy2))
                    by_cases haf : (op.toNat == 0xaf) = true
                    · simp only [haf, ↓reduceIte]; cases fSuccess with
                      | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact hms_ok _ (fun _ _ h => by cases h)
                      | true =>
                        simp only [↓reduceIte]
                        exact hms_ok _ (fun st1 shc' h => by cases h; exact ⟨Nat.le_trans (show stateAlloc { st0 with stack := finalRest, nOpCount := nOpCount' + nkNat } ≤ stateAlloc st by dsimp [stateAlloc, st0]; omega) hsal, ⟨hfr_wf, hwf.2.1, hwf.2.2⟩, by dsimp [nkNat]; omega, by dsimp; omega, rfl⟩)
                    · simp only [Bool.eq_false_iff.mpr haf, Bool.false_eq_true, ↓reduceIte]
                      have hbf : (if fSuccess = true then vchTrue else vchFalse).length ≤ 1 := by cases fSuccess <;> simp [vchTrue, vchFalse]
                      exact hms_ok _ (fun st1 shc' h => by cases h; exact ⟨Nat.le_trans (show stateAlloc { st0 with stack := (if fSuccess = true then vchTrue else vchFalse) :: finalRest, nOpCount := nOpCount' + nkNat } ≤ stateAlloc st by dsimp [stateAlloc, st0]; rw [stackBytes_cons]; omega) hsal, ⟨allItems_cons (by omega) hfr_wf, hwf.2.1, hwf.2.2⟩, by dsimp [nkNat]; omega, by simp; omega, rfl⟩)
    simp only [Bool.eq_false_iff.mpr hms, Bool.false_eq_true, ↓reduceIte]
    have htick2 : CostBound c (tick 1 c).2 { steps := 2 } := by apply htick.weaken; dsimp only; omega
    by_cases hcltv : (st.vfExec.allTrue && (op.toNat == 0xb1)) = true
    · simp only [hcltv, ↓reduceIte]
      have hp_eq : p = { otherOps := 1 } := by unfold p OpPartition.single; rw [(show ∀ k : UInt8, (k.toNat == 0xb1) = true → classifyOp k = .other by decide) op ((Bool.and_eq_true _ _).mp hcltv).2]
      have htl := fun (r : Except ScriptError (EvalState × SigHashCache)) h => stepSummary_of_do (stepSummary_other_timelock (tx := tx) (nIn := nIn) (txdata := txdata) (st0 := st0) (bodyRes := r) htick2 hcur hwf rfl (fun h => ⟨(hnoc_info h).1, (hnoc_info h).2.1⟩) hp_eq h)
      refine ⟨p, 0, 0, hp_bytes, ?_⟩
      by_cases hf : (!flags.checkLockTimeVerify) = true; · simp only [hf, ↓reduceIte]; exact htl _ (fun _ _ h => by cases h; rfl)
      simp only [Bool.eq_false_iff.mpr hf, Bool.false_eq_true, ↓reduceIte]
      cases hs : st.stack with
      | nil => dsimp only; exact htl _ (fun _ _ h => by cases h)
      | cons top tail =>
        dsimp only; cases ScriptNum.decode top flags.minimalData 5 with
        | none => dsimp only; exact htl _ (fun _ _ h => by cases h)
        | some nLT =>
          dsimp only; by_cases hneg : nLT < 0; · simp only [hneg, ↓reduceIte]; exact htl _ (fun _ _ h => by cases h)
          simp only [hneg, ↓reduceIte]; rw [costM_bind_step]; unfold realCostChecker; dsimp only [Bind.bind, Pure.pure]
          have htl2 : CostBound c (tick 1 (tick 1 c).2).2 { steps := 2 } := (CostBound.of_tick c 1).trans (CostBound.of_tick (tick 1 c).2 1)
          cases tx.vin[nIn]? with
          | none => simp only [Bool.not_false, ↓reduceIte]; exact stepSummary_other_timelock (st0 := st0) (bodyRes := .error .unsatisfiedLocktime) htl2 hcur hwf rfl (fun h => ⟨(hnoc_info h).1, (hnoc_info h).2.1⟩) hp_eq (fun _ _ h => by cases h)
          | some ti =>
            dsimp only
            by_cases hc : checkLockTime tx.nLockTime ti.nSequence nLT = true
            · simp only [hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte]; exact stepSummary_of_do (stepSummary_other_timelock (st0 := st0) (bodyRes := .ok ({ st with stack := top :: tail, nOpCount := nOpCount' }, shc)) htl2 hcur hwf rfl (fun h => ⟨(hnoc_info h).1, (hnoc_info h).2.1⟩) hp_eq (fun _ _ h => by cases h; dsimp [st0]; rw [hs]))
            · simp only [Bool.eq_false_iff.mpr hc, Bool.not_false, ↓reduceIte]; exact stepSummary_other_timelock (st0 := st0) (bodyRes := .error .unsatisfiedLocktime) htl2 hcur hwf rfl (fun h => ⟨(hnoc_info h).1, (hnoc_info h).2.1⟩) hp_eq (fun _ _ h => by cases h)
    simp only [Bool.eq_false_iff.mpr hcltv, Bool.false_eq_true, ↓reduceIte]
    by_cases hcsv : (st.vfExec.allTrue && (op.toNat == 0xb2)) = true
    · simp only [hcsv, ↓reduceIte]
      have hp_eq : p = { otherOps := 1 } := by unfold p OpPartition.single; rw [(show ∀ k : UInt8, (k.toNat == 0xb2) = true → classifyOp k = .other by decide) op ((Bool.and_eq_true _ _).mp hcsv).2]
      have htl := fun (r : Except ScriptError (EvalState × SigHashCache)) h => stepSummary_of_do (stepSummary_other_timelock (tx := tx) (nIn := nIn) (txdata := txdata) (st0 := st0) (bodyRes := r) htick2 hcur hwf rfl (fun h => ⟨(hnoc_info h).1, (hnoc_info h).2.1⟩) hp_eq h)
      refine ⟨p, 0, 0, hp_bytes, ?_⟩
      by_cases hf : (!flags.checkSequenceVerify) = true; · simp only [hf, ↓reduceIte]; exact htl _ (fun _ _ h => by cases h; rfl)
      simp only [Bool.eq_false_iff.mpr hf, Bool.false_eq_true, ↓reduceIte]
      cases hs : st.stack with
      | nil => dsimp only; exact htl _ (fun _ _ h => by cases h)
      | cons top tail =>
        dsimp only; cases ScriptNum.decode top flags.minimalData 5 with
        | none => dsimp only; exact htl _ (fun _ _ h => by cases h)
        | some nSeq =>
          dsimp only; by_cases hneg : nSeq < 0; · simp only [hneg, ↓reduceIte]; exact htl _ (fun _ _ h => by cases h)
          simp only [hneg, ↓reduceIte]
          by_cases hdis_s : (Timelock.maskInt64 nSeq Timelock.SEQUENCE_LOCKTIME_DISABLE_FLAG.toNat != 0) = true
          · simp only [hdis_s, ↓reduceIte]; exact htl _ (fun _ _ h => by cases h; dsimp [st0]; rw [hs])
          simp only [Bool.eq_false_iff.mpr hdis_s, Bool.false_eq_true, ↓reduceIte]; rw [costM_bind_step]; unfold realCostChecker; dsimp only [Bind.bind, Pure.pure]
          have htl2 : CostBound c (tick 1 (tick 1 c).2).2 { steps := 2 } := (CostBound.of_tick c 1).trans (CostBound.of_tick (tick 1 c).2 1)
          cases tx.vin[nIn]? with
          | none => simp only [Bool.not_false, ↓reduceIte]; exact stepSummary_other_timelock (st0 := st0) (bodyRes := .error .unsatisfiedLocktime) htl2 hcur hwf rfl (fun h => ⟨(hnoc_info h).1, (hnoc_info h).2.1⟩) hp_eq (fun _ _ h => by cases h)
          | some ti =>
            dsimp only
            by_cases hc : checkSequence tx.version ti.nSequence nSeq = true
            · simp only [hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte]; exact stepSummary_of_do (stepSummary_other_timelock (st0 := st0) (bodyRes := .ok ({ st with stack := top :: tail, nOpCount := nOpCount' }, shc)) htl2 hcur hwf rfl (fun h => ⟨(hnoc_info h).1, (hnoc_info h).2.1⟩) hp_eq (fun _ _ h => by cases h; dsimp [st0]; rw [hs]))
            · simp only [Bool.eq_false_iff.mpr hc, Bool.not_false, ↓reduceIte]; exact stepSummary_other_timelock (st0 := st0) (bodyRes := .error .unsatisfiedLocktime) htl2 hcur hwf rfl (fun h => ⟨(hnoc_info h).1, (hnoc_info h).2.1⟩) hp_eq (fun _ _ h => by cases h)
    simp only [Bool.eq_false_iff.mpr hcsv, Bool.false_eq_true, ↓reduceIte]
    have hnsig : st0.vfExec.allTrue = true → op.toNat ≠ 0xac ∧ op.toNat ≠ 0xad ∧ op.toNat ≠ 0xba ∧ op.toNat ≠ 0xae ∧ op.toNat ≠ 0xaf := by
      intro hfe; dsimp only [st0] at hfe; simp only [hfe, Bool.true_and, Bool.or_eq_true, beq_iff_eq, not_or] at hcs1 hcsa hms; exact ⟨hcs1.1, hcs1.2, hcsa, hms.1, hms.2⟩
    have hex := (opExtraSteps_bound st0 op pushData flags hwf.1 hwf.2.1).1
    have hhb := opHash_bounds st0 op pushData.length hwf.1
    have hp_le1 : p.hashOps + p.rollPickOps + p.stackCopyOps ≤ 1 := by unfold p OpPartition.single OpPartition.hashOps; cases classifyOp op <;> dsimp only <;> omega
    have hsim_op : sv ≠ .tapscript → p.hashOps + p.rollPickOps + p.stackCopyOps + (201 - nOpCount') ≤ 201 - st.nOpCount := by
      intro hnt; have ⟨hle, h201, hgt⟩ := hnoc_info hnt
      by_cases hc1 : classifyOp op = .push; · unfold p OpPartition.single OpPartition.hashOps; rw [hc1]; dsimp; omega
      by_cases hc2 : classifyOp op = .other; · unfold p OpPartition.single OpPartition.hashOps; rw [hc2]; dsimp; omega
      have := hgt (classifyOp_gt60 op hc1 hc2); omega
    simp only [costM_bind_step]
    have h0 := CostBound.of_else_ticks c (opExtraSteps st0 op pushData flags) (opHashWork st0 op) (opHashCalls st0 op)
    simp only [costM_bind_step] at h0
    have hfin_else := fun (bodyRes : Except ScriptError (EvalState × SigHashCache)) hok =>
      stepSummary_of_do (stepSummary_of_finish (maxScLen := maxScLen) (tx := tx) (nIn := nIn) (txdata := txdata) (p := p) (eb := 0) (tw := 0) (bodyRes := bodyRes) h0 hcur hhb.2.2.2.1 hhb.2.2.1 hhb.2.2.2.2.2.1 hhb.2.2.2.2.1 hex
        (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => Nat.zero_le _) (fun _ => Nat.zero_le _) (fun _ => Nat.zero_le _) (fun _ => Nat.zero_le _)
        (fun _ => Nat.le_trans hhb.2.1 (Nat.le_add_right _ _)) (fun _ => Nat.le_trans hhb.1 (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))
        (fun _ => Nat.le_trans hp_pos (Nat.le_add_right _ _)) (fun hnt => by have := hsim_op hnt; omega) (fun _ => Nat.le_refl _) (fun _ => Nat.zero_le _) (fun _ => by omega)
        (fun _ => Nat.le_trans hhb.2.1 (Nat.le_add_right _ _)) (fun _ => Nat.le_trans hhb.1 (Nat.le_add_right _ _)) (fun _ => Nat.zero_le _) (fun _ => Nat.le_trans hp_pos (by omega)) hok)
    refine ⟨p, 0, 0, hp_bytes, ?_⟩
    cases hev : evalOneOpBody st0 op pushData rest flags (realCostChecker tx nIn amount txdata).toChecker sv with
    | error e => dsimp only; exact hfin_else _ (fun _ _ h => by cases h)
    | ok st1' =>
      dsimp only; have hstep := evalOneOpBody_non_sig_step hwf0 hpush_le hrest hnsig hev; have hpk1 := stateAlloc_le_peakCap_of_step hstep
      exact hfin_else _ (fun st1 shc' h => by
        cases h; exact ⟨hpk1, fun hle => ⟨hstep.stk_wf hle, hstep.alt_wf, hstep.pbc_le⟩,
          fun hnt => ⟨by rw [hstep.opcount_eq]; exact (hnoc_info hnt).1, by rw [hstep.opcount_eq]; exact (hnoc_info hnt).2.1,
            by rw [hstep.opcount_eq]; have := hsim_op hnt; omega, by have := hstep.stack_len_le; dsimp [st0] at this; omega, by have := hstep.total_len_le; dsimp [st0] at this; omega⟩,
          fun _ => ⟨by rw [hstep.weight_eq]; dsimp [st0]; omega, fun h => by rw [hstep.outHash_eq]; exact h,
            fun _ => by have h1 := h0.le.2.1; have h2 := hhb.1; dsimp only [st0, p] at h1 h2 ⊢; omega⟩⟩)

private theorem evalScriptLoopCost_partition_aux (rem : List UInt8) (st : EvalState)
    (flags : VerifyFlags) (tx : Tx) (nIn : Nat) (amount : Int64) (txdata : Option PrecomputedTxData)
    (sv : SigVersion) (shc : SigHashCache) (c : Cost) (base maxScLen : Nat)
    (hv : validPrevoutHashes tx) (hpre : ValidPrecomputedHashes txdata)
    (hsv : sv = .base ∨ sv = .witnessV0 ∨ sv = .tapscript)
    (hwf : StateWF maxScLen st) (hrem : rem.length ≤ maxScLen)
    (hop : sv ≠ .tapscript → st.nOpCount ≤ 201) (hcur : c.curAllocBytes = base + stateAlloc st) :
    let res := evalScriptLoopCost rem st flags (realCostChecker tx nIn amount txdata) sv shc c
    ∃ (part : OpPartition) (eb tw : Nat),
      LoopPartitionSummary sv rem.length maxScLen base tx nIn txdata st c part eb tw res ∧
      (sv = .tapscript → res.2.sha256Bytes ≤ c.sha256Bytes + part.sha256Ops * 520 + part.hash160Ops * 520 + part.hash256Ops * 552 +
        tw * (176 + tapSpentCap txdata nIn) + (if tw > 0 ∧ st.execdata.outputHash.isNone then singleOutHashBytes tx nIn else 0)) ∧
      (sv = .tapscript → match res.1 with
        | .error _ => True
        | .ok (stEnd, _) =>
          (st.execdata.outputHash.isNone = false → stEnd.execdata.outputHash.isNone = false) ∧
          (stEnd.execdata.outputHash.isNone = true → res.2.sha256Bytes ≤ c.sha256Bytes + part.sha256Ops * 520 + part.hash160Ops * 520 + part.hash256Ops * 552 + tw * (176 + tapSpentCap txdata nIn))) ∧
      (sv ≠ .tapscript → match res.1 with
        | .error _ => eb ≤ st.stack.length + 3 * rem.length ∧ part.hashOps + part.rollPickOps + part.stackCopyOps + eb ≤ st.stack.length + st.altstack.length + 4 * rem.length
        | .ok (stEnd, _) => eb + stEnd.stack.length ≤ st.stack.length + 3 * rem.length ∧ part.hashOps + part.rollPickOps + part.stackCopyOps + eb + (stEnd.stack.length + stEnd.altstack.length) ≤ st.stack.length + st.altstack.length + 4 * rem.length) := by
  have htight_to_cap : ∀ (tw : Nat) (b : Bool),
      tw * (176 + tapSpentCap txdata nIn) + (if tw > 0 ∧ b = true then singleOutHashBytes tx nIn else 0) ≤ tw * tapSighashPerCheckCap tx nIn txdata := by
    intro tw b; unfold tapSighashPerCheckCap tapSpentCap; cases tw with
    | zero => simp
    | succ tw' =>
      have h1 : (if tw' + 1 > 0 ∧ b = true then singleOutHashBytes tx nIn else 0) ≤ (tw' + 1) * max 32 (singleOutHashBytes tx nIn) := by
        split; · exact Nat.le_trans (Nat.le_max_right 32 _) (Nat.le_mul_of_pos_left _ (by omega))
        exact Nat.zero_le _
      cases txdata with
      | none => dsimp only; have := Nat.mul_add (tw' + 1) (176 + 132) (max 32 (singleOutHashBytes tx nIn)); omega
      | some pre => dsimp only; cases pre.spentOutputs[nIn]? with
        | none => dsimp only; have := Nat.mul_add (tw' + 1) (176 + 132) (max 32 (singleOutHashBytes tx nIn)); omega
        | some so => dsimp only; have := Nat.mul_add (tw' + 1) (176 + max 132 (40 + txOutSize so)) (max 32 (singleOutHashBytes tx nIn)); omega
  induction hn : rem.length using Nat.strongRecOn generalizing rem st shc c with
  | ind n ih =>
    subst hn; cases rem with
    | nil =>
      rw [show evalScriptLoopCost [] st flags (realCostChecker tx nIn amount txdata) sv shc c = (.ok (st, shc), c) by unfold evalScriptLoopCost; rfl]
      refine ⟨OpPartition.zero, 0, 0,
        ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _,
         rfl, rfl, Nat.le_max_left _ _, ⟨hcur, hwf, fun hnt => ⟨Nat.le_refl _, hop hnt⟩, fun _ => Nat.le_refl _, fun h => h⟩,
         fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, Nat.le_add_right _ _, Nat.le_add_right _ _, Nat.le_add_right _ _, Nat.le_add_right _ _,
         by dsimp; omega, fun _ => Nat.le_add_right _ _, fun _ => Nat.le_add_right _ _, fun _ => Nat.zero_le _, fun _ => Nat.le_refl _,
         fun _ => Nat.le_add_right _ _, fun _ => Nat.le_add_right _ _, fun _ => Nat.le_add_right _ _, fun _ => Nat.zero_le _, fun _ => Nat.le_add_right _ _,
         fun _ => Nat.zero_le _, fun _ => Nat.le_add_right _ _, fun _ => Nat.le_add_right _ _, fun _ => Nat.le_add_right _ _, fun _ => Nat.le_add_right _ _⟩,
        fun _ => by simp [OpPartition.zero], fun _ => ⟨fun h => h, fun _ => by simp [OpPartition.zero]⟩, fun _ => by simp [OpPartition.zero, OpPartition.hashOps]⟩
    | cons b r =>
      have hne : (b :: r).isEmpty = false := rfl
      cases hgop : getScriptOp (b :: r) with
      | err rest =>
        rw [evalScriptLoopCost_err hne hgop]; dsimp only [Bind.bind, Pure.pure, free]
        refine ⟨OpPartition.zero, 0, 0,
          ⟨Nat.zero_le _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _,
           rfl, rfl, Nat.le_max_left _ _, by dsimp; rw [hcur]; omega, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl,
           Nat.le_add_right _ _, Nat.le_add_right _ _, Nat.le_add_right _ _, Nat.le_add_right _ _, by dsimp; omega,
           fun _ => Nat.le_add_right _ _, fun _ => Nat.le_add_right _ _, fun _ => Nat.zero_le _, fun _ => Nat.le_refl _,
           fun _ => Nat.le_add_right _ _, fun _ => Nat.le_add_right _ _, fun _ => Nat.le_add_right _ _, fun _ => Nat.zero_le _, fun _ => Nat.le_add_right _ _,
           fun _ => Nat.zero_le _, fun _ => Nat.le_add_right _ _, fun _ => Nat.le_add_right _ _, fun _ => Nat.le_add_right _ _, fun _ => Nat.le_add_right _ _⟩,
          fun _ => by simp [OpPartition.zero], fun _ => trivial, fun _ => ⟨Nat.zero_le _, by simp [OpPartition.zero, OpPartition.hashOps]⟩⟩
      | ok op pushData rest =>
        rw [evalScriptLoopCost_ok_op hne hgop]; simp only [Bind.bind, Pure.pure]
        have hbytes := getScriptOp_bytes_consumed hgop; have hlt := getScriptOp_rest_lt hgop; have hrest_le : rest.length ≤ maxScLen := by omega
        obtain ⟨p1, eb1, tw1, hp1_bytes, hs1⟩ := evalOneOpCost_step st op pushData rest flags tx nIn amount txdata sv shc c base maxScLen hv hpre hsv hwf hrest_le hop hcur
        cases hr1 : (evalOneOpCost st op pushData rest flags (realCostChecker tx nIn amount txdata) sv shc c).1 with
        | error e =>
          dsimp only; have hpost1 := hs1.post; rw [hr1] at hpost1
          refine ⟨p1, eb1, tw1,
            ⟨by omega, hs1.ge.1, hs1.ge.2.1, hs1.ge.2.2.1, hs1.ge.2.2.2.1, hs1.ge.2.2.2.2.1, hs1.ge.2.2.2.2.2.1, hs1.ge.2.2.2.2.2.2.1,
             hs1.ge.2.2.2.2.2.2.2.1, hs1.ge.2.2.2.2.2.2.2.2.1, hs1.ge.2.2.2.2.2.2.2.2.2.1, hs1.ge.2.2.2.2.2.2.2.2.2.2,
             hs1.tap_eq, hs1.pkp_eq, hs1.peak_le, hpost1, hs1.tap_no_ec, hs1.tap_no_fad, hs1.pre_no_sch, hs1.w0_no_fad,
             hs1.rmdC_le, hs1.rmdB_le, hs1.s1C_le, hs1.s1B_le, hs1.scp_le, hs1.tap_sch_ops, hs1.tap_sch_wt, hs1.tap_wt_le, hs1.tap_wt_ops,
             hs1.tap_shaC_le, fun ht => Nat.le_trans (hs1.tap_shaB_tight ht) (by have := htight_to_cap tw1 st.execdata.outputHash.isNone; omega),
             hs1.tap_steps_le, hs1.pre_simplex, hs1.pre_ec_le, fun hnt => by have := hs1.pre_eb_stk hnt; omega,
             hs1.pre_shaC_le, hs1.pre_shaB_le, hs1.pre_fad_le, hs1.pre_steps_le⟩,
            hs1.tap_shaB_tight, fun _ => trivial, fun hnt => ⟨by have := hs1.pre_eb_stk hnt; omega, by have := hs1.pre_ops_stk hnt; omega⟩⟩
        | ok q =>
          rcases q with ⟨st', shc'⟩; dsimp only; have hpost1 := hs1.post; rw [hr1] at hpost1
          rcases hpost1 with ⟨hcur', hwf', hstk', hpre', htap'⟩
          have hcap' : statePeakCap st' ≤ statePeakCap st := by unfold statePeakCap; simp only [hstk', ↓reduceIte]; split <;> omega
          have hse' : stateStepExtra st' = 0 := by unfold stateStepExtra; simp only [hstk', ↓reduceIte]
          obtain ⟨p2, eb2, tw2, hs2, htight2, hoh2, hstk_eb2⟩ := ih rest.length hlt rest st' shc' _ hwf' hrest_le (fun hnt => (hpre' hnt).2.1) hcur' rfl
          have hadd_tot := opPartition_add_totalBytes p1 p2
          have htight_comb : sv = .tapscript →
              (evalScriptLoopCost rest st' flags (realCostChecker tx nIn amount txdata) sv shc'
                (evalOneOpCost st op pushData rest flags (realCostChecker tx nIn amount txdata) sv shc c).2).2.sha256Bytes ≤
              c.sha256Bytes + (OpPartition.add p1 p2).sha256Ops * 520 + (OpPartition.add p1 p2).hash160Ops * 520 + (OpPartition.add p1 p2).hash256Ops * 552 +
                (tw1 + tw2) * (176 + tapSpentCap txdata nIn) + (if tw1 + tw2 > 0 ∧ st.execdata.outputHash.isNone then singleOutHashBytes tx nIn else 0) := by
            intro ht; have ht1 := hs1.tap_shaB_tight ht; have ht2 := htight2 ht; have ⟨_, hoh_mono, hoh_none⟩ := htap' ht
            dsimp [OpPartition.add]; rw [Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.add_mul]
            cases hst_oh : st.execdata.outputHash.isNone with
            | false => have hst'_oh := hoh_mono hst_oh; simp only [hst_oh, Bool.false_eq_true, and_false, ↓reduceIte] at ht1 ⊢; simp only [hst'_oh, Bool.false_eq_true, and_false, ↓reduceIte] at ht2; omega
            | true => cases hst'_oh : st'.execdata.outputHash.isNone with
              | false =>
                simp only [hst_oh, and_true] at ht1 ⊢; simp only [hst'_oh, Bool.false_eq_true, and_false, ↓reduceIte] at ht2
                by_cases htw1 : tw1 > 0
                · have htw12 : tw1 + tw2 > 0 := (by omega); simp only [htw1, htw12, ↓reduceIte] at ht1 ⊢; omega
                simp only [htw1, ↓reduceIte] at ht1; split <;> omega
              | true =>
                have ht1' := hoh_none hst'_oh; simp only [hst'_oh, and_true] at ht2; simp only [and_true]
                by_cases htw2 : tw2 > 0
                · have htw12 : tw1 + tw2 > 0 := (by omega); simp only [htw2, htw12, ↓reduceIte] at ht2 ⊢; omega
                simp only [htw2, ↓reduceIte] at ht2; split <;> omega
          have hstk_comb : sv ≠ .tapscript →
              match (evalScriptLoopCost rest st' flags (realCostChecker tx nIn amount txdata) sv shc'
                (evalOneOpCost st op pushData rest flags (realCostChecker tx nIn amount txdata) sv shc c).2).1 with
              | .error _ => eb1 + eb2 ≤ st.stack.length + 3 * (b :: r).length ∧ (OpPartition.add p1 p2).hashOps + (OpPartition.add p1 p2).rollPickOps + (OpPartition.add p1 p2).stackCopyOps + (eb1 + eb2) ≤ st.stack.length + st.altstack.length + 4 * (b :: r).length
              | .ok (stEnd, _) => eb1 + eb2 + stEnd.stack.length ≤ st.stack.length + 3 * (b :: r).length ∧ (OpPartition.add p1 p2).hashOps + (OpPartition.add p1 p2).rollPickOps + (OpPartition.add p1 p2).stackCopyOps + (eb1 + eb2) + (stEnd.stack.length + stEnd.altstack.length) ≤ st.stack.length + st.altstack.length + 4 * (b :: r).length := by
            intro hnt; have ⟨_, _, _, he1, ho1⟩ := hpre' hnt; have he2 := hstk_eb2 hnt
            cases hr2 : (evalScriptLoopCost rest st' flags (realCostChecker tx nIn amount txdata) sv shc' _).1 with
            | error _ => rw [hr2] at he2; dsimp [OpPartition.add, OpPartition.hashOps] at he1 ho1 he2 ⊢; simp only [List.length_cons] at hbytes ⊢; exact ⟨by omega, by omega⟩
            | ok pEnd => rcases pEnd with ⟨_, _⟩; rw [hr2] at he2; dsimp [OpPartition.add, OpPartition.hashOps] at he1 ho1 he2 ⊢; simp only [List.length_cons] at hbytes ⊢; exact ⟨by omega, by omega⟩
          refine ⟨OpPartition.add p1 p2, eb1 + eb2, tw1 + tw2, ?_, htight_comb, ?_, hstk_comb⟩
          · refine ⟨by have := hs2.bytes_le; omega,
              Nat.le_trans hs1.ge.1 hs2.steps_ge, Nat.le_trans hs1.ge.2.1 hs2.sha256Bytes_ge, Nat.le_trans hs1.ge.2.2.1 hs2.sha256Calls_ge,
              Nat.le_trans hs1.ge.2.2.2.1 hs2.ripemd160Bytes_ge, Nat.le_trans hs1.ge.2.2.2.2.1 hs2.ripemd160Calls_ge,
              Nat.le_trans hs1.ge.2.2.2.2.2.1 hs2.sha1Bytes_ge, Nat.le_trans hs1.ge.2.2.2.2.2.2.1 hs2.sha1Calls_ge,
              Nat.le_trans hs1.ge.2.2.2.2.2.2.2.1 hs2.ecdsaChecks_ge, Nat.le_trans hs1.ge.2.2.2.2.2.2.2.2.1 hs2.schnorrChecks_ge,
              Nat.le_trans hs1.ge.2.2.2.2.2.2.2.2.2.1 hs2.findAndDeleteBytes_ge, Nat.le_trans hs1.ge.2.2.2.2.2.2.2.2.2.2 hs2.stackCopyBytes_ge,
              hs2.tapTweaks_eq.trans hs1.tap_eq, by have := hs1.pkp_eq; have := hs2.pubkeyParses_eq; omega, by have := hs1.peak_le; have := hs2.peakAlloc_le; omega, ?_,
              fun ht => (hs2.tap_no_ecdsa ht).trans (hs1.tap_no_ec ht), fun ht => (hs2.tap_no_fad ht).trans (hs1.tap_no_fad ht),
              fun hp => (hs2.pre_no_schnorr hp).trans (hs1.pre_no_sch hp), fun hw => (hs2.w0_no_fad hw).trans (hs1.w0_no_fad hw),
              by have := hs1.rmdC_le; have := hs2.ripemd160Calls_le; dsimp [OpPartition.add]; omega,
              by have := hs1.rmdB_le; have := hs2.ripemd160Bytes_le; dsimp [OpPartition.add]; rw [Nat.add_mul, Nat.add_mul]; omega,
              by have := hs1.s1C_le; have := hs2.sha1Calls_le; dsimp [OpPartition.add]; omega,
              by have := hs1.s1B_le; have := hs2.sha1Bytes_le; dsimp [OpPartition.add]; rw [Nat.add_mul]; omega,
              by have := hs1.scp_le; have := hs2.stackCopyBytes_le; rw [hse'] at this; dsimp [OpPartition.add]; rw [Nat.add_mul, Nat.add_mul]; omega,
              fun ht => by have := hs1.tap_sch_ops ht; have := hs2.tap_schnorr_le_ops ht; dsimp [OpPartition.add]; omega,
              fun ht => by have := hs1.tap_sch_wt ht; have := hs2.tap_schnorr_le_weight ht; omega,
              fun ht => by have := (htap' ht).1; have := hs2.tap_weight_le ht; omega,
              fun ht => by have := hs1.tap_wt_ops ht; have := hs2.tap_weight_le_ops ht; dsimp [OpPartition.add]; omega,
              fun ht => by have := hs1.tap_shaC_le ht; have := hs2.tap_sha256Calls_le ht; dsimp [OpPartition.add]; omega,
              fun ht => Nat.le_trans (htight_comb ht) (by have := htight_to_cap (tw1 + tw2) st.execdata.outputHash.isNone; omega),
              fun ht => by have := hs1.tap_steps_le ht; have := hs2.tap_steps_le ht; rw [hadd_tot]; dsimp [OpPartition.add]; omega,
              fun hnt => by have := (hpre' hnt).2.2.1; have := hs2.pre_opcount_simplex hnt; dsimp [OpPartition.add, OpPartition.hashOps] at *; omega,
              fun hnt => by have := hs1.pre_ec_le hnt; have := hs2.pre_ecdsa_le hnt; omega,
              fun hnt => by have hc := hstk_comb hnt; cases hr2 : (evalScriptLoopCost rest st' flags (realCostChecker tx nIn amount txdata) sv shc' _).1 with | error _ => rw [hr2] at hc; omega | ok pEnd => rcases pEnd with ⟨_, _⟩; rw [hr2] at hc; omega,
              fun hnt => by have := hs1.pre_shaC_le hnt; have := hs2.pre_sha256Calls_le hnt; dsimp [OpPartition.add]; rw [Nat.add_mul]; omega,
              fun hnt => by have := hs1.pre_shaB_le hnt; have := hs2.pre_sha256Bytes_le hnt; dsimp [OpPartition.add]; rw [Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.add_mul]; omega,
              fun hnt => by have := hs1.pre_fad_le hnt; have := hs2.pre_fad_le hnt; rw [Nat.add_mul]; omega,
              fun hnt => by have := hs1.pre_steps_le hnt; have := hs2.pre_steps_le hnt; rw [hadd_tot]; dsimp [OpPartition.add]; omega⟩
            have hp2 := hs2.post_state
            cases hr2 : (evalScriptLoopCost rest st' flags (realCostChecker tx nIn amount txdata) sv shc' _).1 with
            | error _ => rw [hr2] at hp2; exact hp2
            | ok pEnd => rcases pEnd with ⟨_, _⟩; rw [hr2] at hp2; rcases hp2 with ⟨hcurE, hwfE, hnocE, hwtE, hstkE⟩
                         exact ⟨hcurE, hwfE, fun hnt => ⟨Nat.le_trans (hpre' hnt).1 (hnocE hnt).1, (hnocE hnt).2⟩, fun ht => by have := (htap' ht).1; have := hwtE ht; omega, fun _ => hstkE hstk'⟩
          · intro ht; have ho2 := hoh2 ht
            cases hr2 : (evalScriptLoopCost rest st' flags (realCostChecker tx nIn amount txdata) sv shc' _).1 with
            | error _ => trivial
            | ok pEnd =>
              rcases pEnd with ⟨_, _⟩; rw [hr2] at ho2; have ⟨_, hoh1_mono, hoh1_none⟩ := htap' ht
              refine ⟨fun hf => ho2.1 (hoh1_mono hf), fun hne_end => ?_⟩
              have hst'_none : st'.execdata.outputHash.isNone = true := by cases h : st'.execdata.outputHash.isNone with | true => rfl | false => have := ho2.1 h; rw [hne_end] at this; cases this
              have := hoh1_none hst'_none; have := ho2.2 hne_end; dsimp [OpPartition.add]; rw [Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.add_mul]; omega

theorem evalScriptLoopCost_tight_partition_bounds (rem : List UInt8) (st : EvalState)
    (flags : VerifyFlags) (tx : Tx) (nIn : Nat) (amount : Int64) (txdata : Option PrecomputedTxData)
    (sv : SigVersion) (shc : SigHashCache) (c : Cost) (base maxScLen : Nat)
    (hv : validPrevoutHashes tx) (hpre : ValidPrecomputedHashes txdata)
    (hsv : sv = .base ∨ sv = .witnessV0 ∨ sv = .tapscript)
    (hwf : StateWF maxScLen st) (hrem : rem.length ≤ maxScLen)
    (hop : sv ≠ .tapscript → st.nOpCount ≤ 201) (hcur : c.curAllocBytes = base + stateAlloc st) :
    let res := evalScriptLoopCost rem st flags (realCostChecker tx nIn amount txdata) sv shc c
    ∃ (part : OpPartition) (eb tw : Nat),
      LoopPartitionSummary sv rem.length maxScLen base tx nIn txdata st c part eb tw res ∧
      (sv = .tapscript → res.2.sha256Bytes ≤ c.sha256Bytes + part.sha256Ops * 520 + part.hash160Ops * 520 + part.hash256Ops * 552 +
        tw * (176 + tapSpentCap txdata nIn) + (if tw > 0 ∧ st.execdata.outputHash.isNone then singleOutHashBytes tx nIn else 0)) ∧
      (sv ≠ .tapscript → part.hashOps + part.rollPickOps + part.stackCopyOps + eb ≤ st.stack.length + st.altstack.length + 4 * rem.length) := by
  obtain ⟨part, eb, tw, hs, htight, _, hstk⟩ := evalScriptLoopCost_partition_aux rem st flags tx nIn amount txdata sv shc c base maxScLen hv hpre hsv hwf hrem hop hcur
  refine ⟨part, eb, tw, hs, htight, fun hnt => ?_⟩
  have hc := hstk hnt; cases hr : (evalScriptLoopCost rem st flags (realCostChecker tx nIn amount txdata) sv shc c).1 with
  | error _ => rw [hr] at hc; exact hc.2 | ok pEnd => rcases pEnd with ⟨_, _⟩; rw [hr] at hc; omega

theorem evalScriptLoopCost_partition_bounds : LoopPartitionProp := by
  intro rem st flags tx nIn amount txdata sv shc c base maxScLen hv hpre hsv hwf hrem hop hcur
  obtain ⟨part, eb, tw, hs, _, _⟩ := evalScriptLoopCost_tight_partition_bounds rem st flags tx nIn amount txdata sv shc c base maxScLen hv hpre hsv hwf hrem hop hcur
  exact ⟨part, eb, tw, hs⟩

private def PushOnlyStepProp (maxScLen base pushLen : Nat) (st : EvalState) (c : Cost)
    (res : Except ScriptError (EvalState × SigHashCache) × Cost) : Prop :=
  let c' := res.2
  c'.steps = c.steps + 1 ∧ c'.stackCopyBytes ≤ c.stackCopyBytes + pushLen ∧ c'.sha256Bytes = c.sha256Bytes ∧ c'.sha256Calls = c.sha256Calls ∧
  c'.ripemd160Bytes = c.ripemd160Bytes ∧ c'.ripemd160Calls = c.ripemd160Calls ∧ c'.sha1Bytes = c.sha1Bytes ∧ c'.sha1Calls = c.sha1Calls ∧
  c'.ecdsaChecks = c.ecdsaChecks ∧ c'.schnorrChecks = c.schnorrChecks ∧ c'.tapTweaks = c.tapTweaks ∧ c'.pubkeyParses = c.pubkeyParses ∧
  c'.findAndDeleteBytes = c.findAndDeleteBytes ∧ c'.peakAllocBytes ≤ max c.peakAllocBytes (base + statePeakCap st) ∧
  match res.1 with
  | .error _ => c'.curAllocBytes = base
  | .ok (st', _) => c'.curAllocBytes = base + stateAlloc st' ∧ StateWF maxScLen st' ∧ st'.nOpCount = st.nOpCount ∧ st'.stack.length + st'.altstack.length ≤ 1000

private theorem evalOneOpCost_pushOnly_step (st : EvalState) (op : UInt8) (pushData rest : List UInt8)
    (flags : VerifyFlags) (tx : Tx) (nIn : Nat) (amount : Int64) (txdata : Option PrecomputedTxData) (shc : SigHashCache) (c : Cost)
    (base maxScLen : Nat) (hle60 : op ≤ 0x60) (hwf : StateWF maxScLen st) (hrest : rest.length ≤ maxScLen) (hcur : c.curAllocBytes = base + stateAlloc st) :
    PushOnlyStepProp maxScLen base pushData.length st c (evalOneOpCost st op pushData rest flags (realCostChecker tx nIn amount txdata) .base shc c) := by
  have hnat : op.toNat ≤ 0x60 := UInt8.le_iff_toNat_le.mp hle60
  have hng : ¬ (op > 0x60) := fun hgt => by have := UInt8.lt_iff_toNat_lt.mp hgt; have : (0x60 : UInt8).toNat = 0x60 := rfl; omega
  have hnoc : nextOpCount .base op st.nOpCount = .ok st.nOpCount := by unfold nextOpCount; simp only [show (SigVersion.base == .base || SigVersion.base == .witnessV0) = true by decide, hng, ↓reduceIte]
  by_cases hpush : pushData.length > 520
  · unfold evalOneOpCost PushOnlyStepProp; simp only [hpush, ↓reduceIte, Bind.bind, Pure.pure, free, tick]
    exact ⟨trivial, Nat.le_add_right _ _, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, Nat.le_max_left _ _, by rw [hcur]; omega⟩
  by_cases hdis : isDisabledOpcode op = true
  · unfold evalOneOpCost PushOnlyStepProp; simp only [hpush, hnoc, hdis, ↓reduceIte, Bind.bind, Pure.pure, free, tick]
    exact ⟨trivial, Nat.le_add_right _ _, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, Nat.le_max_left _ _, by rw [hcur]; omega⟩
  have hdisf := Bool.eq_false_iff.mpr hdis
  have hne_ab : (op == 0xab) = false := beq_false_of_ne (fun h => by subst h; have : (0xab : UInt8).toNat = 0xab := rfl; omega)
  have hcsf : (op == 0xab && SigVersion.base == .base && flags.constScriptCode) = false := by simp [hne_ab]
  have hne : ∀ m, 0xac ≤ m → (op.toNat == m) = false := fun m hm => beq_false_of_ne (by omega)
  have hex := (opExtraSteps_bound st op pushData flags hwf.1 hwf.2.1).2 hle60
  have ⟨hhw, hhc⟩ := (opHash_bounds st op pushData.length hwf.1).2.2.2.2.2.2 hle60
  have hnsig : st.vfExec.allTrue = true → op.toNat ≠ 0xac ∧ op.toNat ≠ 0xad ∧ op.toNat ≠ 0xba ∧ op.toNat ≠ 0xae ∧ op.toNat ≠ 0xaf := fun _ => by omega
  unfold evalOneOpCost; rw [costM_bind_step]
  simp only [hpush, hnoc, hdisf, hcsf, hne 0xac (by omega), hne 0xad (by omega), hne 0xba (by omega), hne 0xae (by omega), hne 0xaf (by omega), hne 0xb1 (by omega), hne 0xb2 (by omega), Bool.or_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
  simp only [costM_bind_step]
  let cBody := (tickSha1 (opHashWork st op).2.2 (opHashCalls st op).2.2 (tickRipemd160 (opHashWork st op).2.1 (opHashCalls st op).2.1 (tickSha256 (opHashWork st op).1 (opHashCalls st op).1 (tickStackCopy (opExtraSteps st op pushData flags) (tick 1 c).2).2).2).2).2
  have h0 := CostBound.of_else_ticks c (opExtraSteps st op pushData flags) (opHashWork st op) (opHashCalls st op)
  simp only [costM_bind_step] at h0
  have hcb : CostBound c cBody { steps := 1, stackCopyBytes := pushData.length } := h0.weaken (by rw [hhw, hhc]; dsimp only; omega)
  have hsteps_eq : cBody.steps = c.steps + 1 := by dsimp [cBody]; simp [tick, tickStackCopy, tickSha256, tickRipemd160, tickSha1]
  have hpo_do : ∀ (r : Except ScriptError (EvalState × SigHashCache)) (c0 : Cost),
      PushOnlyStepProp maxScLen base pushData.length st c (evalFinish st r c0) →
      PushOnlyStepProp maxScLen base pushData.length st c
        (((pure r >>= fun bodyRes => match bodyRes with
          | .error e => do free (stateAlloc st); pure (Except.error e)
          | .ok (st1, shc') => do adjustAlloc (stateAlloc st) (stateAlloc st1)
                                  if st1.stack.length + st1.altstack.length > 1000 then do free (stateAlloc st1); pure (Except.error .stackSize)
                                  else pure (Except.ok ({ st1 with opcodePos := st1.opcodePos + 1 }, shc'))) : CostM _) c0) := by
    intro r c0 h; rw [evalFinish_eq_do]; exact h
  cases hev : evalOneOpBody st op pushData rest flags (realCostChecker tx nIn amount txdata).toChecker .base with
  | error e =>
    dsimp only; apply hpo_do _ cBody; unfold PushOnlyStepProp; dsimp only
    have ⟨hf, _, hstEq, hpk, hpost⟩ := finish_alloc_cost (maxScLen := maxScLen) (bodyRes := .error e) hcb hcur (fun _ _ h => by cases h)
    rcases hf.ge with ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11⟩; rcases hf.le with ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11⟩
    dsimp only at g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11 l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11
    exact ⟨by rw [hstEq, hsteps_eq], l11, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, hf.tap_eq, by have := hf.pkp_eq; dsimp only at this; omega, by omega, hpk, hpost⟩
  | ok st1' =>
    dsimp only; apply hpo_do _ cBody; unfold PushOnlyStepProp; dsimp only
    have hstep := evalOneOpBody_non_sig_step hwf (by omega) hrest hnsig hev
    have ⟨hf, _, hstEq, hpk, hpost⟩ := finish_alloc_cost (maxScLen := maxScLen) (bodyRes := .ok (st1', shc)) hcb hcur (fun st1 shc' h => by cases h; exact ⟨stateAlloc_le_peakCap_of_step hstep, fun hle => ⟨hstep.stk_wf hle, hstep.alt_wf, hstep.pbc_le⟩⟩)
    rcases hf.ge with ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11⟩; rcases hf.le with ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11⟩
    dsimp only at g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11 l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11
    refine ⟨by rw [hstEq, hsteps_eq], l11, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, hf.tap_eq, by have := hf.pkp_eq; dsimp only at this; omega, by omega, hpk, ?_⟩
    cases hfin : (evalFinish st (.ok (st1', shc)) _).1 with
    | error _ => rw [hfin] at hpost; exact hpost
    | ok q => rcases q with ⟨_, _⟩; rw [hfin] at hpost; dsimp only at hpost; rcases hpost with ⟨_, hbr, rfl, hcur', hwf', hle'⟩; cases hbr; exact ⟨hcur', hwf', hstep.opcount_eq, hle'⟩

theorem evalScriptLoopCost_pushOnly_summary : PushOnlyLoopProp := by
  intro rem st flags tx nIn amount txdata shc c base maxScLen hv hpre hpo hwf hrem hop hcur
  unfold isPushOnly at hpo
  induction hn : rem.length using Nat.strongRecOn generalizing rem st shc c with
  | ind n ih =>
    subst hn; cases rem with
    | nil =>
      rw [show evalScriptLoopCost [] st flags (realCostChecker tx nIn amount txdata) .base shc c = (.ok (st, shc), c) by unfold evalScriptLoopCost; rfl]
      exact ⟨Nat.le_add_right _ _, Nat.le_add_right _ _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, Nat.le_max_left _ _, ⟨hcur, hwf, rfl, fun h => h⟩⟩
    | cons b r =>
      unfold isPushOnlyAux at hpo; simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte] at hpo
      cases hgop : getScriptOp (b :: r) with
      | err _ => rw [hgop] at hpo; cases hpo
      | ok op pushData rest =>
        rw [hgop] at hpo; by_cases hgt : op > 0x60; · simp only [hgt, ↓reduceIte] at hpo; cases hpo
        simp only [hgt, ↓reduceIte] at hpo
        have hle60 : op ≤ 0x60 := UInt8.le_iff_toNat_le.mpr (by have : ¬ op.toNat > (0x60 : UInt8).toNat := fun h => hgt (UInt8.lt_iff_toNat_lt.mpr h); omega)
        rw [evalScriptLoopCost_ok_op (by rfl) hgop]; simp only [Bind.bind, Pure.pure]
        have hbytes := getScriptOp_bytes_consumed hgop; have hlt := getScriptOp_rest_lt hgop; have hrest_le : rest.length ≤ maxScLen := by omega
        rcases evalOneOpCost_pushOnly_step st op pushData rest flags tx nIn amount txdata shc c base maxScLen hle60 hwf hrest_le hcur with
          ⟨s1, sc1, sb1, sbc1, rmb1, rmc1, s1b1, s1c1, ec1, sch1, tt1, pkp1, fd1, pk1, post1⟩
        cases hr1 : (evalOneOpCost st op pushData rest flags (realCostChecker tx nIn amount txdata) .base shc c).1 with
        | error _ => rw [hr1] at post1; dsimp only; exact ⟨by omega, by omega, sb1, sbc1, rmb1, rmc1, s1b1, s1c1, ec1, sch1, tt1, pkp1, fd1, pk1, post1⟩
        | ok q =>
          rcases q with ⟨st', shc'⟩; rw [hr1] at post1; dsimp only at post1 ⊢; rcases post1 with ⟨hcur', hwf', hnoc', hstk'⟩
          have hcap' : statePeakCap st' ≤ statePeakCap st := by unfold statePeakCap; simp only [hstk', ↓reduceIte]; split <;> omega
          rcases ih rest.length hlt rest st' shc' _ hpo hwf' hrest_le (by omega) hcur' rfl with
            ⟨s2, sc2, sb2, sbc2, rmb2, rmc2, s1b2, s1c2, ec2, sch2, tt2, pkp2, fd2, pk2, post2⟩
          refine ⟨by omega, by omega, sb2.trans sb1, sbc2.trans sbc1, rmb2.trans rmb1, rmc2.trans rmc1, s1b2.trans s1b1, s1c2.trans s1c1,
            ec2.trans ec1, sch2.trans sch1, tt2.trans tt1, pkp2.trans pkp1, fd2.trans fd1, by omega, ?_⟩
          cases hr2 : (evalScriptLoopCost rest st' flags (realCostChecker tx nIn amount txdata) .base shc' _).1 with
          | error _ => rw [hr2] at post2; exact post2
          | ok pEnd => rcases pEnd with ⟨_, _⟩; rw [hr2] at post2; rcases post2 with ⟨hcurE, hwfE, hnocE, hstkE⟩; exact ⟨hcurE, hwfE, hnocE.trans hnoc', fun _ => hstkE hstk'⟩

theorem evalScriptCost_partition_bounds (stack : List (List UInt8)) (script : List UInt8)
    (flags : VerifyFlags) (tx : Tx) (nIn : Nat) (amount : Int64) (txdata : Option PrecomputedTxData)
    (sv : SigVersion) (execdata : ExecData) (shc : SigHashCache) (c : Cost)
    (hv : validPrevoutHashes tx) (hpre : ValidPrecomputedHashes txdata)
    (hsv : sv = .base ∨ sv = .witnessV0 ∨ sv = .tapscript) (hitems : AllItemsLe520 stack) :
    let res := evalScriptCost stack script flags (realCostChecker tx nIn amount txdata) sv execdata shc c
    let c' := res.2
    let st0 : EvalState := { stack := stack, altstack := [], vfExec := ⟨0, none⟩, pbegincodehash := script, nOpCount := 0, opcodePos := 0, execdata := { execdata with codeseparatorPos := 0xffffffff, codeseparatorPosInit := true } }
    ∃ (part : OpPartition) (eb tw : Nat),
      part.totalBytes ≤ script.length ∧ c.steps ≤ c'.steps ∧ c.sha256Bytes ≤ c'.sha256Bytes ∧ c.sha256Calls ≤ c'.sha256Calls ∧
      c.ripemd160Bytes ≤ c'.ripemd160Bytes ∧ c.ripemd160Calls ≤ c'.ripemd160Calls ∧ c.sha1Bytes ≤ c'.sha1Bytes ∧ c.sha1Calls ≤ c'.sha1Calls ∧
      c.ecdsaChecks ≤ c'.ecdsaChecks ∧ c.schnorrChecks ≤ c'.schnorrChecks ∧ c.findAndDeleteBytes ≤ c'.findAndDeleteBytes ∧ c.stackCopyBytes ≤ c'.stackCopyBytes ∧
      c'.tapTweaks = c.tapTweaks ∧ c'.pubkeyParses + c.ecdsaChecks + c.schnorrChecks = c.pubkeyParses + c'.ecdsaChecks + c'.schnorrChecks ∧
      c'.curAllocBytes = c.curAllocBytes ∧ c'.peakAllocBytes ≤ max c.peakAllocBytes (c.curAllocBytes + statePeakCap st0) ∧
      (sv = .tapscript → c'.ecdsaChecks = c.ecdsaChecks ∧ c'.findAndDeleteBytes = c.findAndDeleteBytes) ∧
      (sv = .base ∨ sv = .witnessV0 → c'.schnorrChecks = c.schnorrChecks) ∧ (sv = .witnessV0 → c'.findAndDeleteBytes = c.findAndDeleteBytes) ∧
      c'.ripemd160Calls ≤ c.ripemd160Calls + part.ripemd160Ops + part.hash160Ops ∧ c'.ripemd160Bytes ≤ c.ripemd160Bytes + part.ripemd160Ops * 520 + part.hash160Ops * 32 ∧
      c'.sha1Calls ≤ c.sha1Calls + part.sha1Ops ∧ c'.sha1Bytes ≤ c.sha1Bytes + part.sha1Ops * 520 ∧
      c'.stackCopyBytes ≤ c.stackCopyBytes + stateStepExtra st0 + part.pushBytes + part.rollPickOps * 1520 + part.stackCopyOps * 1560 ∧
      (sv = .tapscript → c'.schnorrChecks ≤ c.schnorrChecks + part.checksigOps ∧ c'.schnorrChecks ≤ c.schnorrChecks + tw ∧
        tw ≤ execdata.validationWeightLeft.toNat / 50 ∧ tw ≤ part.checksigOps ∧
        c'.sha256Calls ≤ c.sha256Calls + part.sha256Ops + part.hash160Ops + 2 * part.hash256Ops + 2 * tw ∧
        c'.sha256Bytes ≤ c.sha256Bytes + part.sha256Ops * 520 + part.hash160Ops * 520 + part.hash256Ops * 552 + tw * (176 + tapSpentCap txdata nIn) + (if tw > 0 ∧ execdata.outputHash.isNone then singleOutHashBytes tx nIn else 0) ∧
        c'.steps ≤ c.steps + part.totalBytes + part.otherOps) ∧
      (sv ≠ .tapscript → part.hashOps + part.rollPickOps + part.stackCopyOps + eb ≤ 201 ∧
        part.hashOps + part.rollPickOps + part.stackCopyOps + eb ≤ stack.length + 4 * script.length ∧
        c'.ecdsaChecks ≤ c.ecdsaChecks + eb ∧ eb ≤ stack.length + 4 * script.length ∧
        c'.sha256Calls ≤ c.sha256Calls + part.sha256Ops + part.hash160Ops + 2 * part.hash256Ops + eb * (if sv == .witnessV0 then (if bip143CacheReady txdata then 4 else 8) else 2) ∧
        c'.sha256Bytes ≤ c.sha256Bytes + part.sha256Ops * 520 + part.hash160Ops * 520 + part.hash256Ops * 552 + eb * sighashPerCheckCap tx nIn sv txdata script.length ∧
        c'.findAndDeleteBytes ≤ c.findAndDeleteBytes + eb * (if sv == .base then script.length else 0) ∧
        c'.steps ≤ c.steps + part.totalBytes + eb + part.otherOps) ∧
      (∀ stack' ed' shc', res.1 = .ok (stack', ed', shc') → AllItemsLe520 stack' ∧ (stack.length ≤ 1000 → stack'.length ≤ 1000)) := by
  by_cases hsz : ((sv == .base || sv == .witnessV0) && decide (script.length > 10000)) = true
  · unfold evalScriptCost; simp only [hsz, ↓reduceIte, Pure.pure]
    exact ⟨OpPartition.zero, 0, 0, Nat.zero_le _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _,
      Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, trivial, trivial, trivial, Nat.le_max_left _ _, fun _ => ⟨trivial, trivial⟩, fun _ => trivial, fun _ => trivial,
      Nat.le_add_right _ _, Nat.le_add_right _ _, Nat.le_add_right _ _, Nat.le_add_right _ _, by dsimp only [OpPartition.zero]; omega,
      fun _ => ⟨Nat.le_add_right _ _, Nat.le_add_right _ _, Nat.zero_le _, Nat.le_refl _, Nat.le_add_right _ _, by simp [OpPartition.zero], Nat.le_add_right _ _⟩,
      fun _ => ⟨Nat.zero_le _, by simp [OpPartition.zero, OpPartition.hashOps], Nat.le_add_right _ _, Nat.zero_le _, Nat.le_add_right _ _, Nat.le_add_right _ _, Nat.le_add_right _ _, Nat.le_add_right _ _⟩,
      fun _ _ _ h => by cases h⟩
  have hszf := Bool.eq_false_iff.mpr hsz
  let st0 : EvalState := { stack := stack, altstack := [], vfExec := ⟨0, none⟩, pbegincodehash := script, nOpCount := 0, opcodePos := 0, execdata := { execdata with codeseparatorPos := 0xffffffff, codeseparatorPosInit := true } }
  have hwf0 : StateWF script.length st0 := ⟨hitems, fun _ hx => (nomatch hx), Nat.le_refl _⟩
  have halloc0 : stateAlloc st0 = stackBytes stack := by simp [stateAlloc, st0, stackBytes]
  have hsb_cap : stackBytes stack ≤ statePeakCap st0 := by rw [← halloc0]; exact stateAlloc_le_statePeakCap hwf0
  let c0 : Cost := { c with curAllocBytes := c.curAllocBytes + stackBytes stack, peakAllocBytes := max c.peakAllocBytes (c.curAllocBytes + stackBytes stack) }
  obtain ⟨part, eb, tw, hs, htight, hstk⟩ := evalScriptLoopCost_tight_partition_bounds script st0 flags tx nIn amount txdata sv shc c0 c.curAllocBytes script.length hv hpre hsv hwf0 (Nat.le_refl _) (fun _ => Nat.zero_le _) (by dsimp [c0]; rw [halloc0])
  have hpk_le : (evalScriptLoopCost script st0 flags (realCostChecker tx nIn amount txdata) sv shc c0).2.peakAllocBytes ≤ max c.peakAllocBytes (c.curAllocBytes + statePeakCap st0) := by
    have h1 := hs.peakAlloc_le; dsimp only [c0] at h1
    exact Nat.le_trans h1 (Nat.max_le.mpr ⟨by have := hsb_cap; omega, Nat.le_max_right _ _⟩)
  have hpost := hs.post_state
  have hceq : (evalScriptCost stack script flags (realCostChecker tx nIn amount txdata) sv execdata shc c).2 =
      { (evalScriptLoopCost script st0 flags (realCostChecker tx nIn amount txdata) sv shc c0).2 with curAllocBytes := c.curAllocBytes } := by
    unfold evalScriptCost; simp only [hszf, Bool.false_eq_true, ↓reduceIte, Bind.bind, Pure.pure, alloc]
    cases hr : (evalScriptLoopCost script st0 flags (realCostChecker tx nIn amount txdata) sv shc c0).1 with
    | error e => rw [hr] at hpost; dsimp only at hpost ⊢; cases h2 : (evalScriptLoopCost script st0 flags (realCostChecker tx nIn amount txdata) sv shc c0).2; rw [h2] at hpost; dsimp only at hpost; subst hpost; rfl
    | ok p =>
      rcases p with ⟨stEnd, shc'⟩; rw [hr] at hpost; dsimp only [free] at hpost ⊢
      have hcurE := hpost.1; dsimp only [c0, st0] at hcurE; split <;> (dsimp only; congr 1; omega)
  have hrok : ∀ stack' ed' shc', (evalScriptCost stack script flags (realCostChecker tx nIn amount txdata) sv execdata shc c).1 = .ok (stack', ed', shc') →
      AllItemsLe520 stack' ∧ (stack.length ≤ 1000 → stack'.length ≤ 1000) := by
    intro stack' ed' shc' h; unfold evalScriptCost at h; simp only [hszf, Bool.false_eq_true, ↓reduceIte, Bind.bind, Pure.pure, alloc] at h
    cases hr : (evalScriptLoopCost script st0 flags (realCostChecker tx nIn amount txdata) sv shc c0).1 with
    | error _ => rw [hr] at h; cases h
    | ok p =>
      rcases p with ⟨stEnd, shc''⟩; rw [hr] at h hpost; dsimp only at h hpost
      split at h; · cases h
      cases h; exact ⟨hpost.2.1.1, fun hle => by have := hpost.2.2.2.2 (by simp [st0]; exact hle); omega⟩
  dsimp only; refine ⟨part, eb, tw, ?_⟩
  rw [hceq]; dsimp only [c0, st0] at hs htight hstk hpk_le ⊢
  exact ⟨hs.bytes_le, hs.steps_ge, hs.sha256Bytes_ge, hs.sha256Calls_ge, hs.ripemd160Bytes_ge, hs.ripemd160Calls_ge,
    hs.sha1Bytes_ge, hs.sha1Calls_ge, hs.ecdsaChecks_ge, hs.schnorrChecks_ge, hs.findAndDeleteBytes_ge, hs.stackCopyBytes_ge,
    hs.tapTweaks_eq, hs.pubkeyParses_eq, rfl, hpk_le, fun ht => ⟨hs.tap_no_ecdsa ht, hs.tap_no_fad ht⟩, hs.pre_no_schnorr, hs.w0_no_fad,
    hs.ripemd160Calls_le, hs.ripemd160Bytes_le, hs.sha1Calls_le, hs.sha1Bytes_le, hs.stackCopyBytes_le,
    fun ht => ⟨hs.tap_schnorr_le_ops ht, hs.tap_schnorr_le_weight ht, hs.tap_weight_le ht, hs.tap_weight_le_ops ht, hs.tap_sha256Calls_le ht, htight ht, hs.tap_steps_le ht⟩,
    fun hnt => ⟨hs.pre_opcount_simplex hnt, by have := hstk hnt; simp at this; exact this, hs.pre_ecdsa_le hnt, hs.pre_ecdsa_le_stack hnt, hs.pre_sha256Calls_le hnt, hs.pre_sha256Bytes_le hnt, hs.pre_fad_le hnt, hs.pre_steps_le hnt⟩, hrok⟩

theorem evalScriptCost_pushOnly_summary (stack : List (List UInt8)) (script : List UInt8)
    (flags : VerifyFlags) (tx : Tx) (nIn : Nat) (amount : Int64) (txdata : Option PrecomputedTxData) (execdata : ExecData) (shc : SigHashCache) (c : Cost)
    (hv : validPrevoutHashes tx) (hpre : ValidPrecomputedHashes txdata) (hpo : isPushOnly script = true) (hitems : AllItemsLe520 stack) :
    let res := evalScriptCost stack script flags (realCostChecker tx nIn amount txdata) .base execdata shc c
    let c' := res.2
    let st0 : EvalState := { stack := stack, altstack := [], vfExec := ⟨0, none⟩, pbegincodehash := script, nOpCount := 0, opcodePos := 0, execdata := { execdata with codeseparatorPos := 0xffffffff, codeseparatorPosInit := true } }
    c'.steps ≤ c.steps + script.length ∧ c'.stackCopyBytes ≤ c.stackCopyBytes + script.length ∧ c'.sha256Bytes = c.sha256Bytes ∧ c'.sha256Calls = c.sha256Calls ∧
    c'.ripemd160Bytes = c.ripemd160Bytes ∧ c'.ripemd160Calls = c.ripemd160Calls ∧ c'.sha1Bytes = c.sha1Bytes ∧ c'.sha1Calls = c.sha1Calls ∧
    c'.ecdsaChecks = c.ecdsaChecks ∧ c'.schnorrChecks = c.schnorrChecks ∧ c'.tapTweaks = c.tapTweaks ∧ c'.pubkeyParses = c.pubkeyParses ∧
    c'.findAndDeleteBytes = c.findAndDeleteBytes ∧ c'.curAllocBytes = c.curAllocBytes ∧ c'.peakAllocBytes ≤ max c.peakAllocBytes (c.curAllocBytes + statePeakCap st0) ∧
    (∀ stack' ed' shc', res.1 = .ok (stack', ed', shc') → AllItemsLe520 stack' ∧ (stack.length ≤ 1000 → stack'.length ≤ 1000)) := by
  unfold evalScriptCost; simp only [Bind.bind, Pure.pure]
  by_cases hsz : ((SigVersion.base == .base || SigVersion.base == .witnessV0) && decide (script.length > 10000)) = true
  · simp only [hsz, ↓reduceIte]; exact ⟨Nat.le_add_right _ _, Nat.le_add_right _ _, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, Nat.le_max_left _ _, fun _ _ _ h => by cases h⟩
  simp only [Bool.eq_false_iff.mpr hsz, Bool.false_eq_true, ↓reduceIte, alloc]
  let st0 : EvalState := { stack := stack, altstack := [], vfExec := ⟨0, none⟩, pbegincodehash := script, nOpCount := 0, opcodePos := 0, execdata := { execdata with codeseparatorPos := 0xffffffff, codeseparatorPosInit := true } }
  have hwf0 : StateWF script.length st0 := ⟨hitems, fun _ hx => (nomatch hx), Nat.le_refl _⟩
  have halloc0 : stateAlloc st0 = stackBytes stack := by simp [stateAlloc, st0, stackBytes]
  have hsb_cap : stackBytes stack ≤ statePeakCap st0 := by rw [← halloc0]; exact stateAlloc_le_statePeakCap hwf0
  let c0 : Cost := { c with curAllocBytes := c.curAllocBytes + stackBytes stack, peakAllocBytes := max c.peakAllocBytes (c.curAllocBytes + stackBytes stack) }
  rcases evalScriptLoopCost_pushOnly_summary script st0 flags tx nIn amount txdata shc c0 c.curAllocBytes script.length hv hpre hpo hwf0 (Nat.le_refl _) (Nat.zero_le _) (by dsimp [c0]; rw [halloc0]) with
    ⟨hs, hsc, hsb, hsbc, hrmb, hrmc, hs1b, hs1c, hec, hsch, htt, hpkp, hfd, hpk, hpost⟩
  have hpk_le : (evalScriptLoopCost script st0 flags (realCostChecker tx nIn amount txdata) .base shc c0).2.peakAllocBytes ≤ max c.peakAllocBytes (c.curAllocBytes + statePeakCap st0) := by
    dsimp only [c0] at hpk; exact Nat.le_trans hpk (Nat.max_le.mpr ⟨by have := hsb_cap; omega, Nat.le_max_right _ _⟩)
  cases hr : (evalScriptLoopCost script st0 flags (realCostChecker tx nIn amount txdata) .base shc c0).1 with
  | error _ => rw [hr] at hpost; dsimp only [c0, st0] at hs hsc hsb hsbc hrmb hrmc hs1b hs1c hec hsch htt hpkp hfd hpk_le hpost ⊢; exact ⟨hs, hsc, hsb, hsbc, hrmb, hrmc, hs1b, hs1c, hec, hsch, htt, hpkp, hfd, hpost, hpk_le, fun _ _ _ h => by cases h⟩
  | ok p =>
    rcases p with ⟨stEnd, shc'⟩; rw [hr] at hpost; dsimp only [free, c0, st0] at hs hsc hsb hsbc hrmb hrmc hs1b hs1c hec hsch htt hpkp hfd hpk_le hpost ⊢
    split
    · exact ⟨hs, hsc, hsb, hsbc, hrmb, hrmc, hs1b, hs1c, hec, hsch, htt, hpkp, hfd, by dsimp only; omega, hpk_le, fun _ _ _ h => by cases h⟩
    · exact ⟨hs, hsc, hsb, hsbc, hrmb, hrmc, hs1b, hs1c, hec, hsch, htt, hpkp, hfd, by dsimp only; omega, hpk_le, fun _ _ _ h => by cases h; exact ⟨hpost.2.1.1, fun hle => by have := hpost.2.2.2 (by simp; exact hle); omega⟩⟩

structure PreTapScriptSigopRun where
  sv : SigVersion
  ecdsaDelta : Nat
  findAndDeleteDelta : Nat
  sigopBudget : Nat
  maxScLen : Nat

def PreTapScriptSigopRun.Valid (r : PreTapScriptSigopRun) : Prop :=
  (r.sv = .base ∨ r.sv = .witnessV0) ∧ r.maxScLen ≤ 10000 ∧ r.ecdsaDelta ≤ r.sigopBudget ∧
  r.findAndDeleteDelta ≤ r.sigopBudget * (if r.sv == .base then r.maxScLen else 0) ∧ (r.sv = .witnessV0 → r.findAndDeleteDelta = 0)

theorem preTapScriptSigopRun_of_summary {rem : List UInt8} {st : EvalState} {tx : Tx} {nIn : Nat} {txdata : Option PrecomputedTxData}
    {sv : SigVersion} {c : Cost} {base maxScLen : Nat} {part : OpPartition} {eb tw : Nat} {res : Except ScriptError (EvalState × SigHashCache) × Cost}
    (hsv : sv = .base ∨ sv = .witnessV0) (hlen : maxScLen ≤ 10000) (hs : LoopPartitionSummary sv rem.length maxScLen base tx nIn txdata st c part eb tw res) :
    PreTapScriptSigopRun.Valid ⟨sv, res.2.ecdsaChecks - c.ecdsaChecks, res.2.findAndDeleteBytes - c.findAndDeleteBytes, eb, maxScLen⟩ := by
  have hnt : sv ≠ .tapscript := by rcases hsv with rfl | rfl <;> decide
  have := hs.pre_ecdsa_le hnt; have := hs.pre_fad_le hnt; dsimp only [PreTapScriptSigopRun.Valid]
  exact ⟨hsv, hlen, by omega, by omega, fun hw => by have := hs.w0_no_fad hw; omega⟩

theorem bip54_findAndDelete_ecdsa_bound (runs : List PreTapScriptSigopRun)
    (hvalid : ∀ r ∈ runs, r.Valid) (hbip54 : (runs.map (·.sigopBudget)).sum ≤ 2500) :
    (runs.map (·.ecdsaDelta)).sum ≤ 2500 ∧ (runs.map (·.findAndDeleteDelta)).sum ≤ 2500 * 10000 ∧
    ((∀ r ∈ runs, r.sv = .witnessV0) → (runs.map (·.findAndDeleteDelta)).sum = 0) := by
  have haux : ∀ rs : List PreTapScriptSigopRun, (∀ r ∈ rs, r.Valid) →
      (rs.map (·.ecdsaDelta)).sum ≤ (rs.map (·.sigopBudget)).sum ∧ (rs.map (·.findAndDeleteDelta)).sum ≤ (rs.map (·.sigopBudget)).sum * 10000 ∧
      ((∀ r ∈ rs, r.sv = .witnessV0) → (rs.map (·.findAndDeleteDelta)).sum = 0) := by
    intro rs; induction rs with
    | nil => intro _; simp
    | cons r rest ih =>
      intro hv; rcases hv r (List.mem_cons_self ..) with ⟨_, hlen, hec, hfd, hw0⟩
      have hrest := ih (fun x hx => hv x (List.mem_cons_of_mem r hx))
      have hfd10k := Nat.le_trans hfd (Nat.mul_le_mul_left r.sigopBudget (by split <;> omega))
      simp only [List.map_cons, List.sum_cons, Nat.add_mul]
      refine ⟨by omega, by omega, fun hall => by have := hw0 (hall r (List.mem_cons_self ..)); have := hrest.2.2 (fun x hx => hall x (List.mem_cons_of_mem r hx)); omega⟩
  have ⟨h1, h2, h3⟩ := haux runs hvalid
  exact ⟨Nat.le_trans h1 hbip54, Nat.le_trans h2 (Nat.mul_le_mul_right 10000 hbip54), h3⟩

end ScriptCost
