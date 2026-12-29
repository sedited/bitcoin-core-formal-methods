import Common.SipHash
import SipHash.Ops

namespace SipProof

open Bytes Common.SipHash

theorem init_eq (k0 k1 : UInt64) :
    SipHashState.new k0 k1 = initStateFromKeyBytes (le64bytes k0 ++ le64bytes k1) := by
  have h1 : (le64bytes k0 ++ le64bytes k1).take 8 = le64bytes k0 := by simp [le64bytes]
  have h2 : ((le64bytes k0 ++ le64bytes k1).drop 8).take 8 = le64bytes k1 := by simp [le64bytes]
  simp only [initStateFromKeyBytes, h1, h2, le64_le64bytes]

theorem words_append_le : ∀ (n : Nat) (m x : List UInt8), 8 * n ≤ m.length →
    msgBlockWords n (m ++ x) = msgBlockWords n m
  | 0, _, _, _ => rfl
  | n + 1, m, x, h => by
    simp only [msgBlockWords]
    rw [List.take_append_of_le_length (by omega), List.drop_append_of_le_length (by omega),
      words_append_le n (m.drop 8) x (by simp; omega)]

theorem words_succ : ∀ (n : Nat) (m : List UInt8), 8 * (n + 1) ≤ m.length →
    msgBlockWords (n + 1) m = msgBlockWords n m ++ [le64 ((m.drop (8 * n)).take 8)]
  | 0, m, _ => by simp [msgBlockWords]
  | n + 1, m, h => by
    have e : (m.drop 8).drop (8 * n) = m.drop (8 * (n + 1)) := by
      rw [List.drop_drop]
      congr 1
      omega
    rw [msgBlockWords, words_succ n (m.drop 8) (by simp; omega), msgBlockWords, e]
    rfl

def Rel (h : CSipHasher) (v0 : SipHashState) (m : List UInt8) : Prop :=
  h.m_count.toNat = m.length % 256 ∧ h.m_tmp = le64 (m.drop (8 * (m.length / 8))) ∧
    h.m_state = (msgBlockWords (m.length / 8) m).foldl (compressRounds 2) v0

theorem rel_new (k0 k1 : UInt64) :
    Rel (CSipHasher.new k0 k1) (initStateFromKeyBytes (le64bytes k0 ++ le64bytes k1)) [] := by
  refine ⟨rfl, rfl, ?_⟩
  simp only [CSipHasher.new, init_eq, List.length_nil, Nat.zero_div, msgBlockWords, List.foldl_nil]

theorem and7 (c : UInt8) : (c &&& 7).toNat = c.toNat % 8 := by
  rw [UInt8.toNat_and]
  exact Nat.and_two_pow_sub_one_eq_mod c.toNat 3

theorem tmp_step (t : UInt64) (b c : UInt8) (p : List UInt8) (hp : p.length = c.toNat % 8)
    (ht : t = le64 p) : t ||| (b.toUInt64 <<< (8 * (c % 8)).toUInt64) = le64 (p ++ [b]) := by
  have hpl : p.length ≤ 7 := by omega
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_or, ht, toNat_le64 p (by omega), toNat_le64 (p ++ [b]) (by simp; omega), leNat_append]
  have hb := b.toNat_lt
  have hs : (8 * (c % 8)).toUInt64.toNat = 8 * p.length := by
    simp only [UInt8.toNat_toUInt64, UInt8.toNat_mul, UInt8.toNat_mod]
    have : c.toNat % 8 < 8 := Nat.mod_lt _ (by omega)
    simp only [show (8 : UInt8).toNat = 8 from rfl]
    omega
  rw [UInt64.toNat_shiftLeft, hs, UInt8.toNat_toUInt64, Nat.shiftLeft_eq]
  have h64 : 8 * p.length % 64 = 8 * p.length := Nat.mod_eq_of_lt (by omega)
  rw [h64]
  have hlt : b.toNat * 2 ^ (8 * p.length) < 2 ^ 64 := by
    have : 2 ^ (8 * p.length) ≤ 2 ^ 56 := Nat.pow_le_pow_right (by omega) (by omega)
    calc b.toNat * 2 ^ (8 * p.length) < 256 * 2 ^ 56 := Nat.mul_lt_mul_of_lt_of_le hb this (Nat.two_pow_pos _)
      _ = 2 ^ 64 := by decide
  rw [Nat.mod_eq_of_lt hlt, or_shift_eq_add _ _ _ (leNat_lt p)]
  simp [leNat]

theorem rel_byte (s : SipHashState) (t : UInt64) (c : UInt8) (v0 : SipHashState) (m : List UInt8) (b : UInt8)
    (hr : Rel ⟨s, t, c⟩ v0 m) :
    let t' := t ||| (b.toUInt64 <<< (8 * (c % 8)).toUInt64)
    let c' := c + 1
    (if c' &&& 7 = 0 then Rel ⟨compress2 s t', 0, c'⟩ v0 (m ++ [b]) else Rel ⟨s, t', c'⟩ v0 (m ++ [b])) := by
  obtain ⟨hc, ht, hs⟩ := hr
  simp only at hc ht hs
  intro t' c'
  have hpl : (m.drop (8 * (m.length / 8))).length = c.toNat % 8 := by simp; omega
  have ht' : t' = le64 (m.drop (8 * (m.length / 8)) ++ [b]) := tmp_step t b c _ hpl ht
  have hc' : c'.toNat = (m.length + 1) % 256 := by
    simp only [c', UInt8.toNat_add, hc, show (1 : UInt8).toNat = 1 from rfl]
    omega
  have hd : (m ++ [b]).drop (8 * (m.length / 8)) = m.drop (8 * (m.length / 8)) ++ [b] :=
    List.drop_append_of_le_length (by omega)
  have hw : msgBlockWords (m.length / 8) (m ++ [b]) = msgBlockWords (m.length / 8) m := words_append_le _ _ _ (by omega)
  by_cases h8 : (m.length + 1) % 8 = 0
  · have hz : c' &&& 7 = 0 := by
      apply UInt8.toNat_inj.mp
      rw [and7, hc']
      simp only [show (0 : UInt8).toNat = 0 from rfl]
      omega
    rw [ite_eq_left hz]
    have hq : (m ++ [b]).length / 8 = m.length / 8 + 1 := by simp; omega
    refine ⟨?_, ?_, ?_⟩
    · simp only [hc', List.length_append, List.length_cons, List.length_nil]
    · simp only [List.length_append]
      rw [List.drop_eq_nil_of_le (by simp; omega)]
      rfl
    · simp only
      rw [hq, words_succ _ _ (by simp; omega), hd, hw, List.foldl_append, ← compressRounds_two, hs]
      simp only [List.foldl_cons, List.foldl_nil]
      congr 1
      rw [ht', List.take_of_length_le (by simp; omega)]
  · have hnz : ¬ (c' &&& 7 = 0) := by
      intro hz
      have := congrArg UInt8.toNat hz
      rw [and7, hc'] at this
      simp only [show (0 : UInt8).toNat = 0 from rfl] at this
      omega
    rw [ite_eq_right hnz]
    have hq : (m ++ [b]).length / 8 = m.length / 8 := by simp; omega
    refine ⟨?_, ?_, ?_⟩
    · simp only [hc', List.length_append, List.length_cons, List.length_nil]
    · simp only [hq, hd, ht']
    · simp only [hq, hw, hs]

theorem rel_write : ∀ (data : List UInt8) (h : CSipHasher) (v0 : SipHashState) (m : List UInt8),
    Rel h v0 m → Rel (h.write data) v0 (m ++ data)
  | [], h, v0, m, hr => by simpa [CSipHasher.write, writeLoop] using hr
  | b :: data, ⟨s, t, c⟩, v0, m, hr => by
    have hb := rel_byte s t c v0 m b hr
    simp only at hb
    have e : m ++ b :: data = (m ++ [b]) ++ data := by simp
    rw [e]
    unfold CSipHasher.write
    simp only [writeLoop]
    split
    · next hz =>
      rw [ite_eq_left hz] at hb
      exact rel_write data _ v0 _ hb
    · next hz =>
      rw [ite_eq_right hz] at hb
      exact rel_write data _ v0 _ hb

theorem rel_u64 (h h' : CSipHasher) (v0 : SipHashState) (m : List UInt8) (x : UInt64) (hr : Rel h v0 m)
    (hw : h.writeU64 x = some h') : m.length % 8 = 0 ∧ Rel h' v0 (m ++ le64bytes x) := by
  obtain ⟨hc, ht, hs⟩ := hr
  unfold CSipHasher.writeU64 at hw
  split at hw
  · next h0 =>
    cases hw
    have h8 : m.length % 8 = 0 := by
      have := congrArg UInt8.toNat h0
      simp only [UInt8.toNat_mod, hc, show (8 : UInt8).toNat = 8 from rfl,
        show (0 : UInt8).toNat = 0 from rfl] at this
      omega
    have hl : (le64bytes x).length = 8 := rfl
    refine ⟨h8, ?_, ?_, ?_⟩
    · simp only [UInt8.toNat_add, hc, List.length_append, hl, show (8 : UInt8).toNat = 8 from rfl]
      omega
    · simp only [ht, List.length_append, hl]
      rw [List.drop_eq_nil_of_le (by omega), List.drop_eq_nil_of_le (by simp; omega)]
    · simp only [List.length_append, hl]
      rw [show (m.length + 8) / 8 = m.length / 8 + 1 by omega, words_succ _ _ (by simp; omega),
        words_append_le _ _ _ (by omega), List.foldl_append, ← compressRounds_two, hs,
        List.drop_append_of_le_length (by omega), List.drop_eq_nil_of_le (by omega)]
      simp only [List.foldl_cons, List.foldl_nil]
      simp only [List.nil_append, List.take_of_length_le (Nat.le_of_eq hl), le64_le64bytes]
  · cases hw

theorem lastWord_eq (h : CSipHasher) (v0 : SipHashState) (m : List UInt8) (hr : Rel h v0 m) :
    h.m_tmp ||| (h.m_count.toUInt64 <<< 56) = le64 (lastBlockWord m) := by
  obtain ⟨hc, ht, _⟩ := hr
  obtain ⟨p, hp⟩ : ∃ p, m.drop (8 * (m.length / 8)) = p := ⟨_, rfl⟩
  rw [hp] at ht
  have hpl : p.length = m.length % 8 := by rw [← hp]; simp; omega
  apply UInt64.toNat_inj.mp
  have hlw : (lastBlockWord m).length = 8 := by
    simp only [lastBlockWord, hp, List.length_append, hpl, List.length_replicate, List.length_cons, List.length_nil]
    omega
  rw [UInt64.toNat_or, ht, toNat_le64 p (by omega), toNat_le64 _ (by omega), UInt64.toNat_shiftLeft,
    UInt8.toNat_toUInt64, hc]
  simp only [show (56 : UInt64).toNat % 64 = 56 from rfl, Nat.shiftLeft_eq]
  have hlt : m.length % 256 * 2 ^ 56 < 2 ^ 64 := by
    have : m.length % 256 < 256 := Nat.mod_lt _ (by omega)
    calc m.length % 256 * 2 ^ 56 < 256 * 2 ^ 56 := Nat.mul_lt_mul_of_pos_right this (Nat.two_pow_pos _)
      _ = 2 ^ 64 := by decide
  rw [Nat.mod_eq_of_lt hlt]
  have hpl56 : leNat p < 2 ^ 56 := by
    have := leNat_lt p
    have : 2 ^ (8 * p.length) ≤ 2 ^ 56 := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  rw [or_shift_eq_add _ _ _ hpl56]
  simp only [lastBlockWord, hp, leNat_append, leNat_replicate_zero, List.length_append, List.length_replicate, leNat]
  rw [hpl, show 8 * (m.length % 8 + (7 - m.length % 8)) = 56 by omega]
  simp only [UInt8.toNat_ofNat', Nat.mul_zero, Nat.add_zero]

theorem rel_finalize (h : CSipHasher) (v0 : SipHashState) (m : List UInt8) (hr : Rel h v0 m) :
    h.finalize = finishRounds 4 ((msgWords m).foldl (compressRounds 2) v0) := by
  have hl := lastWord_eq h v0 m hr
  obtain ⟨_, _, hs⟩ := hr
  unfold CSipHasher.finalize
  rw [← finishRounds_four, ← compressRounds_two, hs, hl, msgWords, List.foldl_append]
  rfl

theorem rel_run : ∀ (ops : List Op) (h h' : CSipHasher) (v0 : SipHashState) (m : List UInt8),
    Rel h v0 m → runOps h ops = some h' → Rel h' v0 (m ++ opsBytes ops)
  | [], h, h', v0, m, hr, e => by cases e; simpa [opsBytes] using hr
  | .u64 x :: ops, h, h', v0, m, hr, e => by
    simp only [runOps] at e
    cases hw : h.writeU64 x with
    | none => rw [hw] at e; cases e
    | some h1 =>
      rw [hw] at e
      have := (rel_u64 h h1 v0 m x hr hw).2
      have r := rel_run ops h1 h' v0 _ this e
      simpa [opsBytes, Op.toBytes] using r
  | .bytes b :: ops, h, h', v0, m, hr, e => by
    simp only [runOps] at e
    have r := rel_run ops _ h' v0 _ (rel_write b h v0 m hr) e
    simpa [opsBytes, Op.toBytes] using r

theorem run_aligned : ∀ (ops : List Op) (h : CSipHasher) (v0 : SipHashState) (m : List UInt8),
    Rel h v0 m → Aligned m.length ops → (runOps h ops).isSome
  | [], _, _, _, _, _ => rfl
  | .u64 x :: ops, h, v0, m, hr, ha => by
    obtain ⟨ha0, ha1⟩ := ha
    obtain ⟨hc, ht, hs⟩ := hr
    have h0 : h.m_count % 8 = 0 := by
      apply UInt8.toNat_inj.mp
      simp only [UInt8.toNat_mod, hc, show (8 : UInt8).toNat = 8 from rfl, show (0 : UInt8).toNat = 0 from rfl]
      omega
    have hw : h.writeU64 x = some ⟨compress2 h.m_state x, h.m_tmp, h.m_count + 8⟩ := by
      simp [CSipHasher.writeU64, h0]
    simp only [runOps, hw, Option.bind_some]
    have hr1 := (rel_u64 h _ v0 m x ⟨hc, ht, hs⟩ hw).2
    exact run_aligned ops _ v0 _ hr1 (by simpa [le64bytes] using ha1)
  | .bytes b :: ops, h, v0, m, hr, ha => by
    simp only [runOps]
    exact run_aligned ops _ v0 _ (rel_write b h v0 m hr) (by simpa [Aligned] using ha)

theorem CSipHasher_eq_siphash24 (k0 k1 : UInt64) (ops : List Op) (h : CSipHasher)
    (hr : runOps (CSipHasher.new k0 k1) ops = some h) :
    h.finalize = siphash24 (le64bytes k0 ++ le64bytes k1) (opsBytes ops) := by
  have r := rel_run ops _ h _ [] (rel_new k0 k1) hr
  rw [rel_finalize h _ _ r]
  rfl

theorem CSipHasher_aligned_some (k0 k1 : UInt64) (ops : List Op) (ha : Aligned 0 ops) :
    (runOps (CSipHasher.new k0 k1) ops).isSome :=
  run_aligned ops _ _ [] (rel_new k0 k1) ha

theorem CSipHasher_write_eq_siphash24 (k0 k1 : UInt64) (m : List UInt8) :
    ((CSipHasher.new k0 k1).write m).finalize = siphash24 (le64bytes k0 ++ le64bytes k1) m := by
  have r := rel_write m _ _ [] (rel_new k0 k1)
  rw [rel_finalize _ _ _ r]
  rfl

theorem words4 (val : List UInt8) :
    msgBlockWords 4 val = [getUint64LE val 0, getUint64LE val 1, getUint64LE val 2, getUint64LE val 3] := by
  simp [msgBlockWords, getUint64LE, List.drop_drop]

theorem PresaltedSipHasher_eq (k0 k1 : UInt64) (val : List UInt8) (hv : val.length = 32) :
    (PresaltedSipHasher.new k0 k1).call val = ((CSipHasher.new k0 k1).write val).finalize := by
  have r := rel_write val _ _ [] (rel_new k0 k1)
  have hl := lastWord_eq _ _ _ r
  obtain ⟨_, _, hs⟩ := r
  have hw : le64 (lastBlockWord ([] ++ val)) = (32 : UInt64) <<< 56 := by
    have hd : val.drop (8 * (val.length / 8)) = [] := List.drop_eq_nil_of_le (by omega)
    rw [List.nil_append]
    unfold lastBlockWord
    rw [hd, hv]
    rfl
  have hws : msgBlockWords (([] ++ val).length / 8) ([] ++ val) = msgBlockWords 4 val := by
    rw [List.nil_append, hv]
  unfold CSipHasher.finalize PresaltedSipHasher.call PresaltedSipHasher.new
  rw [hl, hw]
  simp only [← finishRounds_four, ← compressRounds_two, init_eq, hs, hws, words4, List.foldl_cons, List.foldl_nil]

theorem PresaltedSipHasher_extra_eq (k0 k1 : UInt64) (val : List UInt8) (extra : UInt32) (hv : val.length = 32) :
    (PresaltedSipHasher.new k0 k1).callExtra val extra =
      (((CSipHasher.new k0 k1).write val).write (le32bytes extra)).finalize := by
  have r := rel_write (le32bytes extra) _ _ _ (rel_write val _ _ [] (rel_new k0 k1))
  have hl := lastWord_eq _ _ _ r
  obtain ⟨_, _, hs⟩ := r
  have hl4 : (le32bytes extra).length = 4 := rfl
  have hlen : ([] ++ val ++ le32bytes extra).length = 36 := by simp [hv, hl4]
  have hw : le64 (lastBlockWord ([] ++ val ++ le32bytes extra)) = ((36 : UInt64) <<< 56) ||| extra.toUInt64 := by
    have hd : ([] ++ val ++ le32bytes extra).drop (8 * (([] ++ val ++ le32bytes extra).length / 8)) =
        le32bytes extra := by
      rw [hlen, show 8 * (36 / 8) = 32 from rfl, List.nil_append, List.drop_append_of_le_length (by omega),
        List.drop_eq_nil_of_le (by omega), List.nil_append]
    unfold lastBlockWord
    rw [hd, hlen]
    apply UInt64.toNat_inj.mp
    rw [toNat_le64 _ (by simp [hl4]), UInt64.toNat_or, UInt32.toNat_toUInt64]
    simp only [leNat_append, leNat_replicate_zero, le32bytes_leNat, hl4, leNat]
    have := extra.toNat_lt
    rw [show ((36 : UInt64) <<< 56).toNat = 36 * 2 ^ 56 from rfl, Nat.or_comm, or_shift_eq_add _ _ _ (by omega)]
    simp only [List.length_append, List.length_replicate, hl4, UInt8.toNat_ofNat']
  have hws : msgBlockWords (([] ++ val ++ le32bytes extra).length / 8) ([] ++ val ++ le32bytes extra) = msgBlockWords 4 val := by
    rw [hlen, show 36 / 8 = 4 from rfl, List.nil_append, words_append_le 4 _ _ (by omega)]
  unfold CSipHasher.finalize PresaltedSipHasher.callExtra PresaltedSipHasher.new
  rw [hl, hw]
  simp only [← finishRounds_four, ← compressRounds_two, init_eq, hs, hws, words4, List.foldl_cons, List.foldl_nil]

theorem PresaltedSipHasher_eq_siphash24 (k0 k1 : UInt64) (val : List UInt8) (hv : val.length = 32) :
    (PresaltedSipHasher.new k0 k1).call val = siphash24 (le64bytes k0 ++ le64bytes k1) val := by
  rw [PresaltedSipHasher_eq k0 k1 val hv, CSipHasher_write_eq_siphash24]

theorem PresaltedSipHasher_extra_eq_siphash24 (k0 k1 : UInt64) (val : List UInt8) (extra : UInt32)
    (hv : val.length = 32) :
    (PresaltedSipHasher.new k0 k1).callExtra val extra =
      siphash24 (le64bytes k0 ++ le64bytes k1) (val ++ le32bytes extra) := by
  rw [PresaltedSipHasher_extra_eq k0 k1 val extra hv]
  have r := rel_write (le32bytes extra) _ _ _ (rel_write val _ _ [] (rel_new k0 k1))
  rw [rel_finalize _ _ _ r]
  rfl

theorem SipHasher13UJ_Hash_eq (h : SipHasher13UJ) (hash : List UInt8) :
    h.hash hash = (h.writeJumbo hash).finalize := rfl

theorem SipHasher13UJ_HashExtra_eq (h : SipHasher13UJ) (hash : List UInt8) (extra : UInt64) :
    h.hashExtra hash extra = ((h.writeJumbo hash).write extra).finalize := rfl

theorem Compress1Jumbo_generalizes (s : SipHashState) (d0 : UInt64) :
    compress1Jumbo s (le64bytes d0 ++ List.replicate 24 0) = compress1 s d0 := by
  have g0 : getUint64LE (le64bytes d0 ++ List.replicate 24 0) 0 = d0 := by
    unfold getUint64LE
    rw [show (0 : Nat) * 8 = 0 from rfl, List.drop_zero, List.take_append_of_le_length (by simp [le64bytes]),
      List.take_of_length_le (by simp [le64bytes]), le64_le64bytes]
  have z : ∀ i, 1 ≤ i → i ≤ 3 → getUint64LE (le64bytes d0 ++ List.replicate 24 0) i = 0 := by
    intro i h1 h3
    unfold getUint64LE
    rw [List.drop_append, List.drop_eq_nil_of_le (by simp [le64bytes]; omega), List.nil_append,
      List.drop_replicate, List.take_replicate]
    unfold le64
    rw [leNat_replicate_zero]
    rfl
  simp only [compress1Jumbo, compress1, g0, z 1 (by omega) (by omega), z 2 (by omega) (by omega),
    z 3 (by omega) (by omega), UInt64.xor_zero]

def siphash13U (k0 k1 : UInt64) (words : List UInt64) : UInt64 :=
  finishRoundsWith FINALIZER_UNPADDED 3
    (words.foldl (compressRounds 1) (initStateFromKeyBytes (le64bytes k0 ++ le64bytes k1)))

theorem SipHasher13UJ_write_foldl_eq_siphash13U (k0 k1 : UInt64) (words : List UInt64) :
    (words.foldl SipHasher13UJ.write (SipHasher13UJ.new k0 k1)).finalize =
    siphash13U k0 k1 words := by
  have hst : ∀ (h : SipHasher13UJ) (ws : List UInt64),
      (ws.foldl SipHasher13UJ.write h).m_state = ws.foldl (compressRounds 1) h.m_state := by
    intro h ws
    induction ws generalizing h with
    | nil => rfl
    | cons w rest ih =>
      simp only [List.foldl_cons, SipHasher13UJ.write]
      rw [ih]
      rfl
  unfold SipHasher13UJ.finalize siphash13U
  rw [finalize3U_eq_with, hst, SipHasher13UJ.new, init_eq]

theorem SipHasher13UJ_write_injective (x : UInt64) (h1 h2 : SipHasher13UJ)
    (heq : h1.write x = h2.write x) : h1 = h2 := by
  cases h1 with
  | mk s1 =>
    cases h2 with
    | mk s2 =>
      simp only [SipHasher13UJ.write, SipHasher13UJ.mk.injEq] at heq ⊢
      exact compress1_injective x s1 s2 heq

theorem SipHasher13UJ_writeJumbo_injective (b : List UInt8) (h1 h2 : SipHasher13UJ)
    (heq : h1.writeJumbo b = h2.writeJumbo b) : h1 = h2 := by
  cases h1 with
  | mk s1 =>
    cases h2 with
    | mk s2 =>
      simp only [SipHasher13UJ.writeJumbo, SipHasher13UJ.mk.injEq] at heq ⊢
      exact compress1Jumbo_injective b s1 s2 heq

theorem SipHasher13UJ_writeJumbo_take32 (h : SipHasher13UJ) (a b : List UInt8)
    (ht : a.take 32 = b.take 32) : h.writeJumbo a = h.writeJumbo b := by
  unfold SipHasher13UJ.writeJumbo
  rw [compress1Jumbo_take32 h.m_state a b ht]

theorem SipHasher13UJ_writeJumbo_eq_write_of_zero_tail (h : SipHasher13UJ) (d0 : UInt64) :
    h.writeJumbo (le64bytes d0 ++ List.replicate 24 0) = h.write d0 := by
  unfold SipHasher13UJ.writeJumbo SipHasher13UJ.write
  rw [Compress1Jumbo_generalizes]

theorem SipHasher13UJ_hash_take32 (h : SipHasher13UJ) (a b : List UInt8)
    (ht : a.take 32 = b.take 32) : h.hash a = h.hash b := by
  unfold SipHasher13UJ.hash
  rw [compress1Jumbo_take32 h.m_state a b ht]

theorem SipHasher13UJ_hashExtra_take32 (h : SipHasher13UJ) (a b : List UInt8) (extra : UInt64)
    (ht : a.take 32 = b.take 32) : h.hashExtra a extra = h.hashExtra b extra := by
  unfold SipHasher13UJ.hashExtra
  rw [compress1Jumbo_take32 h.m_state a b ht]

theorem SipHasher13UJ_hash_zero_tail_eq_siphash13U (k0 k1 d0 : UInt64) :
    (SipHasher13UJ.new k0 k1).hash (le64bytes d0 ++ List.replicate 24 0) =
    siphash13U k0 k1 [d0] := by
  rw [SipHasher13UJ_Hash_eq, SipHasher13UJ_writeJumbo_eq_write_of_zero_tail]
  exact SipHasher13UJ_write_foldl_eq_siphash13U k0 k1 [d0]

theorem SipHasher13UJ_hashExtra_zero_tail_eq_siphash13U (k0 k1 d0 extra : UInt64) :
    (SipHasher13UJ.new k0 k1).hashExtra (le64bytes d0 ++ List.replicate 24 0) extra =
    siphash13U k0 k1 [d0, extra] := by
  rw [SipHasher13UJ_HashExtra_eq, SipHasher13UJ_writeJumbo_eq_write_of_zero_tail]
  exact SipHasher13UJ_write_foldl_eq_siphash13U k0 k1 [d0, extra]

end SipProof
