import CTime.Base
import MagGen.RngImpl

namespace CTime

open Libsecp

def w1_L (comp : Comp) (hash : Sha) (data : List UInt8) (len bufsize chunk_len : UInt64) :
    TM (Sha256.St × List UInt8 × List UInt8 × UInt64 × UInt64) := do
  emit (.br (decide (bufsize ≠ 0 ∧ len ≥ chunk_len)))
  if bufsize ≠ 0 ∧ len ≥ chunk_len then do
    emit (.leak [bufsize.toNat, chunk_len.toNat])
    emit (.leak [1])
    lift (do
      let buf ← memcpy hash.buf bufsize.toNat data chunk_len.toNat
      let data := data.drop chunk_len.toNat
      let len := len - chunk_len
      let s ← comp hash.s buf 1
      pure (s, buf, data, len, (0 : UInt64)))
  else pure (hash.s, hash.buf, data, len, bufsize)

def w2_L (comp : Comp) (s : Sha256.St) (data : List UInt8) (len : UInt64) :
    TM (Sha256.St × List UInt8 × UInt64) := do
  emit (.br (decide (len ≥ 64)))
  if len ≥ 64 then do
    emit (.leak [(len / 64).toNat])
    lift (do
      let n_blocks := len / 64
      let advance := n_blocks * 64
      let s ← comp s data n_blocks
      pure (s, data.drop advance.toNat, len - advance))
  else pure (s, data, len)

def w3_L (buf : List UInt8) (bufsize : UInt64) (data : List UInt8) (len : UInt64) : TM (List UInt8) := do
  emit (.br (decide (len ≠ 0)))
  if len ≠ 0 then do
    emit (.leak [bufsize.toNat, len.toNat])
    lift (memcpy buf bufsize.toNat data len.toNat)
  else pure buf

def sha256_write_L (chk : Bool) (comp : Comp) (hash : Sha) (data : List UInt8) : TM Sha := do
  let len : UInt64 := UInt64.ofNat data.length
  let bufsize := hash.bytes &&& 0x3F
  let bytes := hash.bytes + len
  lift (vcheck chk (bytes ≥ len))
  let chunk_len := 64 - bufsize
  let (s, buf, data, len, bufsize) ← w1_L comp hash data len bufsize chunk_len
  let (s, data, len) ← w2_L comp s data len
  let buf ← w3_L buf bufsize data len
  pure ⟨s, buf, bytes⟩

def c1 (bytes len : UInt64) : Bool := decide ((bytes &&& 0x3F) ≠ 0 ∧ len ≥ 64 - (bytes &&& 0x3F))

def len1 (bytes len : UInt64) : UInt64 := if c1 bytes len then len - (64 - (bytes &&& 0x3F)) else len

def bs1 (bytes len : UInt64) : UInt64 := if c1 bytes len then 0 else bytes &&& 0x3F

def len2 (bytes len : UInt64) : UInt64 :=
  if len1 bytes len ≥ 64 then len1 bytes len - len1 bytes len / 64 * 64 else len1 bytes len

def wt1 (bytes len : UInt64) : List Ev :=
  .br (c1 bytes len) :: (if c1 bytes len then [.leak [(bytes &&& 0x3F).toNat, (64 - (bytes &&& 0x3F)).toNat],
    .leak [1]] else [])

def wt2 (len : UInt64) : List Ev := .br (decide (len ≥ 64)) :: (if len ≥ 64 then [.leak [(len / 64).toNat]] else [])

def wt3 (bufsize len : UInt64) : List Ev :=
  .br (decide (len ≠ 0)) :: (if len ≠ 0 then [.leak [bufsize.toNat, len.toNat]] else [])

def writeTrace (bytes : UInt64) (n : Nat) : List Ev :=
  wt1 bytes (UInt64.ofNat n) ++ (wt2 (len1 bytes (UInt64.ofNat n)) ++
    (wt3 (bs1 bytes (UInt64.ofNat n)) (len2 bytes (UInt64.ofNat n)) ++ []))

theorem trq_w1 (comp : Comp) (hash : Sha) (data : List UInt8) (len : UInt64) :
    TrQ (w1_L comp hash data len (hash.bytes &&& 0x3F) (64 - (hash.bytes &&& 0x3F))) (wt1 hash.bytes len)
      (fun p => p.2.2.2.1 = len1 hash.bytes len ∧ p.2.2.2.2 = bs1 hash.bytes len) := by
  unfold w1_L wt1
  by_cases h : (hash.bytes &&& 0x3F) ≠ 0 ∧ len ≥ 64 - (hash.bytes &&& 0x3F)
  · have hc : c1 hash.bytes len = true := by simp only [c1, decide_eq_true_eq]; exact h
    rw [ite_eq_left h]
    refine trq_bind' _ _ _ _ _ (fun _ => True) _ (trq_of_tr _ _ (tr_emit _)) (fun _ _ =>
      trq_bind' _ _ _ _ _ (fun _ => True) _ (trq_of_tr _ _ (tr_emit _)) (fun _ _ =>
        trq_bind' _ _ _ _ _ (fun _ => True) _ (trq_of_tr _ _ (tr_emit _)) (fun _ _ =>
          trq_lift _ _ ?_) rfl) rfl) ?_
    · intro a e
      obtain ⟨buf, -, hb2⟩ := Option.bind_eq_some_iff.mp e
      obtain ⟨s, -, hb3⟩ := Option.bind_eq_some_iff.mp hb2
      cases hb3
      simp only [len1, bs1, hc, ite_true, and_self]
    · simp [h, hc]
  · have hc : c1 hash.bytes len = false := by simp only [c1, decide_eq_false_iff_not]; exact h
    rw [ite_eq_right h]
    refine trq_bind' _ _ _ _ _ (fun _ => True) _ (trq_of_tr _ _ (tr_emit _)) (fun _ _ =>
      trq_pure _ _ _ rfl ?_) ?_
    · simp only [len1, bs1, hc, Bool.false_eq_true, ite_false, and_self]
    · simp [h, hc]

theorem trq_w2 (comp : Comp) (s : Sha256.St) (data : List UInt8) (len : UInt64) :
    TrQ (w2_L comp s data len) (wt2 len)
      (fun p => p.2.2 = if len ≥ 64 then len - len / 64 * 64 else len) := by
  unfold w2_L wt2
  by_cases h : len ≥ 64
  · rw [ite_eq_left h]
    refine trq_bind' _ _ _ _ _ (fun _ => True) _ (trq_of_tr _ _ (tr_emit _)) (fun _ _ =>
      trq_bind' _ _ _ _ _ (fun _ => True) _ (trq_of_tr _ _ (tr_emit _)) (fun _ _ =>
        trq_lift _ _ ?_) rfl) ?_
    · intro a e
      obtain ⟨s', -, hb2⟩ := Option.bind_eq_some_iff.mp e
      cases hb2
      simp [h]
    · simp [h]
  · rw [ite_eq_right h]
    refine trq_bind' _ _ _ _ _ (fun _ => True) _ (trq_of_tr _ _ (tr_emit _)) (fun _ _ =>
      trq_pure _ _ _ rfl ?_) ?_
    · simp [h]
    · simp [h]

theorem tr_w3 (buf : List UInt8) (bufsize : UInt64) (data : List UInt8) (len : UInt64) :
    Tr (w3_L buf bufsize data len) (wt3 bufsize len) := by
  unfold w3_L wt3
  by_cases h : len ≠ 0
  · rw [ite_eq_left h]
    exact tr_bind' _ _ _ _ _ (tr_emit _) (fun _ => tr_bind' _ _ _ _ _ (tr_emit _) (fun _ => tr_lift _) rfl)
      (by simp [h])
  · rw [ite_eq_right h]
    exact tr_bind' _ _ _ _ _ (tr_emit _) (fun _ => tr_pure _) (by simp [h])

theorem trq_write (chk : Bool) (comp : Comp) (hash : Sha) (data : List UInt8) :
    TrQ (sha256_write_L chk comp hash data) (writeTrace hash.bytes data.length)
      (fun h' => h'.bytes = hash.bytes + UInt64.ofNat data.length) := by
  unfold sha256_write_L writeTrace
  refine trq_bind' _ _ _ _ _ (fun _ => True) _ (trq_of_tr _ _ (tr_lift _)) (fun _ _ => ?_) (List.nil_append _)
  refine trq_bind' _ _ _ _ _ _ _ (trq_w1 comp hash data _) (fun p hp => ?_) rfl
  obtain ⟨s, buf, d, l, b⟩ := p
  obtain ⟨hl, hb⟩ := hp
  simp only at hl hb
  subst hl hb
  refine trq_bind' _ _ _ _ _ _ _ (trq_w2 comp s d _) (fun p hp => ?_) rfl
  obtain ⟨s2, d2, l2⟩ := p
  simp only at hp
  have hl2 : l2 = len2 hash.bytes (UInt64.ofNat data.length) := hp
  rw [hl2]
  exact trq_bind' _ _ _ _ _ (fun _ => True) _ (trq_of_tr _ _ (tr_w3 _ _ _ _)) (fun _ _ => trq_pure _ _ _ rfl rfl) rfl

theorem res_w23 (comp : Comp) (s : Sha256.St) (buf d : List UInt8) (l b bytes : UInt64) :
    res (do
      let (s, data, len) ← w2_L comp s d l
      let buf ← w3_L buf b data len
      pure (⟨s, buf, bytes⟩ : Sha)) = ((if l ≥ 64 then do
      let n_blocks := l / 64
      let advance := n_blocks * 64
      let s ← comp s d n_blocks
      pure (s, d.drop advance.toNat, l - advance)
    else pure (s, d, l)) >>= fun (s, data, len) => do
      let buf ← if len ≠ 0 then memcpy buf b.toNat data len.toNat else pure buf
      pure ⟨s, buf, bytes⟩) := by
  unfold w2_L w3_L
  by_cases h : l ≥ 64
  · rcases hc : comp s d (l / 64) with _ | s2
    · simp [h, hc, res_bind, res_emit, res_lift]
    · by_cases h2 : l - l / 64 * 64 = 0
      · simp [h, hc, h2, res_bind, res_emit, res_lift, res_pure]
      · simp [h, hc, h2, res_bind, res_emit, res_lift, res_pure]
  · by_cases h2 : l = 0
    · simp [h2, res_bind, res_emit, res_pure]
    · simp [h, h2, res_bind, res_emit, res_lift, res_pure]

theorem res_write (chk : Bool) (comp : Comp) (hash : Sha) (data : List UInt8) :
    res (sha256_write_L chk comp hash data) = sha256_write chk comp hash data := by
  unfold sha256_write_L sha256_write
  dsimp only
  rw [res_bind, res_lift]
  rcases vcheck chk (hash.bytes + UInt64.ofNat data.length ≥ UInt64.ofNat data.length) with _ | u
  · rfl
  rw [Option.bind_some, opt_some_bind, res_bind]
  unfold w1_L
  rw [res_bind, res_emit, Option.bind_some]
  by_cases h : (hash.bytes &&& 0x3F) ≠ 0 ∧ UInt64.ofNat data.length ≥ 64 - (hash.bytes &&& 0x3F)
  · rw [ite_eq_left h, ite_eq_left h, res_bind, res_emit, Option.bind_some, res_bind, res_emit, Option.bind_some,
      res_lift]
    rcases memcpy hash.buf (hash.bytes &&& 0x3F).toNat data (64 - (hash.bytes &&& 0x3F)).toNat with _ | buf
    · simp
    rcases hc : comp hash.s buf 1 with _ | s
    · simp [hc]
    simp only [hc, Option.bind_some, opt_some_bind, Option.pure_def]
    exact res_w23 comp s buf (List.drop (64 - (hash.bytes &&& 0x3F)).toNat data)
      (UInt64.ofNat data.length - (64 - (hash.bytes &&& 0x3F))) 0 (hash.bytes + UInt64.ofNat data.length)
  · rw [ite_eq_right h, ite_eq_right h]
    exact res_w23 comp hash.s hash.buf data (UInt64.ofNat data.length) (hash.bytes &&& 0x3F)
      (hash.bytes + UInt64.ofNat data.length)

end CTime
