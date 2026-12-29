import CTime.Hmac
import Sign.Impl

namespace CTime

open Libsecp MagGen

def rfc6979_initialize_L (chk : Bool) (key : List UInt8) : TM Rfc := do
  let v := List.replicate 32 0x01
  let k := List.replicate 32 0x00
  let k ← hmac_kv_L chk k v [[0x00], key]
  let v ← hmac_kv_L chk k v []
  let k ← hmac_kv_L chk k v [[0x01], key]
  let v ← hmac_kv_L chk k v []
  pure ⟨v, k, false⟩

def initTrace (n : Nat) : List Ev :=
  kvTrace 32 32 [1, n] ++ (kvTrace 32 32 [] ++ (kvTrace 32 32 [1, n] ++ (kvTrace 32 32 [] ++ [])))

theorem res_rinit (chk : Bool) (key : List UInt8) : res (rfc6979_initialize_L chk key) = rfc6979_initialize chk key := by
  unfold rfc6979_initialize_L rfc6979_initialize
  simp only [res_bind, res_kv, res_pure]
  rcases hmac_kv chk (List.replicate 32 0) (List.replicate 32 1) [[0], key] with _ | k1
  · rfl
  simp only [Option.bind_some, opt_some_bind]
  rcases hmac_kv chk k1 (List.replicate 32 1) [] with _ | v1
  · rfl
  simp only [Option.bind_some, opt_some_bind]
  rcases hmac_kv chk k1 v1 [[1], key] with _ | k2
  · rfl
  simp only [Option.bind_some, opt_some_bind]
  rcases hmac_kv chk k2 v1 [] with _ | v2 <;> rfl

theorem trq_rinit (chk : Bool) (key : List UInt8) :
    TrQ (rfc6979_initialize_L chk key) (initTrace key.length)
      (fun r => r.v.length = 32 ∧ r.k.length = 32 ∧ r.retry = false) := by
  unfold rfc6979_initialize_L initTrace
  refine trq_bind' _ _ _ _ _ _ _ (trq_kv chk _ _ _) (fun k1 h1 => ?_) rfl
  refine trq_bind' _ _ _ _ _ _ _ (trq_kv chk _ _ _) (fun v1 h2 => ?_) (by rw [h1]; rfl)
  refine trq_bind' _ _ _ _ _ _ _ (trq_kv chk _ _ _) (fun k2 h3 => ?_) (by rw [h1, h2]; rfl)
  exact trq_bind' _ _ _ _ _ _ _ (trq_kv chk _ _ _) (fun v2 h4 => trq_pure _ _ _ rfl ⟨h4, h3, rfl⟩)
    (by rw [h2, h3]; rfl)

def gen_loop_L (chk : Bool) (k : List UInt8) : Nat → List UInt8 → Nat → List UInt8 → TM (List UInt8 × List UInt8)
  | 0, v, _, out => pure (v, out)
  | fuel + 1, v, outlen, out => do
    emit (.br (decide (outlen > 0)))
    if outlen > 0 then do
      let v ← hmac_kv_L chk k v []
      emit (.br (decide (outlen > 32)))
      let now := if outlen > 32 then 32 else outlen
      gen_loop_L chk k fuel v (outlen - now) (out ++ v.take now)
    else pure (v, out)

def genLoopTrace (kl : Nat) : Nat → Nat → List Ev
  | 0, _ => []
  | fuel + 1, outlen =>
    if outlen > 0 then [.br true] ++ (kvTrace kl 32 [] ++ ([.br (decide (outlen > 32))] ++
      genLoopTrace kl fuel (outlen - if outlen > 32 then 32 else outlen)))
    else [.br false] ++ []

theorem res_gen_loop (chk : Bool) (k : List UInt8) : ∀ fuel v outlen out,
    res (gen_loop_L chk k fuel v outlen out) = gen_loop chk k fuel v outlen out
  | 0, _, _, _ => rfl
  | fuel + 1, v, outlen, out => by
    rw [gen_loop_L, gen_loop, res_bind, res_emit, Option.bind_some]
    by_cases h : outlen > 0
    · rw [ite_eq_left h, ite_eq_left h, res_bind, res_kv]
      rcases hmac_kv chk k v [] with _ | v'
      · rfl
      rw [Option.bind_some, opt_some_bind, res_bind, res_emit, Option.bind_some]
      exact res_gen_loop chk k fuel v' _ _
    · rw [ite_eq_right h, ite_eq_right h]
      rfl

theorem trq_gen_loop (chk : Bool) (k : List UInt8) : ∀ fuel v outlen out, v.length = 32 →
    TrQ (gen_loop_L chk k fuel v outlen out) (genLoopTrace k.length fuel outlen) (fun p => p.1.length = 32)
  | 0, _, _, _, hv => trq_pure _ _ _ rfl hv
  | fuel + 1, v, outlen, out, hv => by
    rw [gen_loop_L, genLoopTrace]
    by_cases h : outlen > 0
    · rw [ite_eq_left h, ite_eq_left h, show decide (outlen > 0) = true from decide_eq_true h]
      refine trq_bind' _ _ _ _ _ (fun _ => True) _ (trq_of_tr _ _ (tr_emit _)) (fun _ _ => ?_) rfl
      refine trq_bind' _ _ _ _ _ _ _ (trq_kv chk k v []) (fun v' hv' => ?_) (by rw [hv]; rfl)
      exact trq_bind' _ _ _ _ _ (fun _ => True) _ (trq_of_tr _ _ (tr_emit _)) (fun _ _ =>
        trq_gen_loop chk k fuel v' _ _ hv') rfl
    · rw [ite_eq_right h, ite_eq_right h, show decide (outlen > 0) = false from decide_eq_false h]
      exact trq_bind' _ _ _ _ _ (fun _ => True) _ (trq_of_tr _ _ (tr_emit _)) (fun _ _ => trq_pure _ _ _ rfl hv) rfl

def retry_L (chk : Bool) (rng : Rfc) : TM (List UInt8 × List UInt8) :=
  if rng.retry then do
    let k ← hmac_kv_L chk rng.k rng.v [[0x00]]
    let v ← hmac_kv_L chk k rng.v []
    pure (k, v)
  else pure (rng.k, rng.v)

def rfc6979_generate_L (chk : Bool) (rng : Rfc) (outlen : Nat) : TM (List UInt8 × Rfc) := do
  emit (.br rng.retry)
  let (k, v) ← retry_L chk rng
  let (v, out) ← gen_loop_L chk k outlen v outlen []
  pure (out, ⟨v, k, true⟩)

def generateTrace (retry : Bool) (outlen : Nat) : List Ev :=
  [.br retry] ++ ((if retry then kvTrace 32 32 [1] ++ (kvTrace 32 32 [] ++ []) else []) ++
    (genLoopTrace 32 outlen outlen ++ []))

theorem res_generate (chk : Bool) (rng : Rfc) (outlen : Nat) :
    res (rfc6979_generate_L chk rng outlen) = rfc6979_generate chk rng outlen := by
  unfold rfc6979_generate_L rfc6979_generate retry_L
  cases hr : rng.retry
  · simp [res_bind, res_emit, res_gen_loop, res_pure]
  · simp only [ite_true, res_bind, res_emit, res_kv, Option.bind_some]
    rcases hmac_kv chk rng.k rng.v [[0]] with _ | k
    · rfl
    simp only [Option.bind_some, opt_some_bind]
    rcases hmac_kv chk k rng.v [] with _ | v
    · rfl
    simp [res_gen_loop, res_pure]

theorem trq_generate (chk : Bool) (rng : Rfc) (outlen : Nat) (hv : rng.v.length = 32) (hk : rng.k.length = 32) :
    TrQ (rfc6979_generate_L chk rng outlen) (generateTrace rng.retry outlen)
      (fun p => p.2.v.length = 32 ∧ p.2.k.length = 32 ∧ p.2.retry = true) := by
  unfold rfc6979_generate_L generateTrace
  refine trq_bind' _ _ _ _ _ (fun _ => True) _ (trq_of_tr _ _ (tr_emit _)) (fun _ _ => ?_) rfl
  have hq : TrQ (retry_L chk rng) (if rng.retry then kvTrace 32 32 [1] ++ (kvTrace 32 32 [] ++ []) else [])
      (fun p => p.1.length = 32 ∧ p.2.length = 32) := by
    unfold retry_L
    cases rng.retry
    · exact trq_pure _ _ _ rfl ⟨hk, hv⟩
    · simp only [ite_true]
      refine trq_bind' _ _ _ _ _ _ _ (trq_kv chk _ _ _) (fun k1 h1 => ?_) (by rw [hk, hv]; rfl)
      exact trq_bind' _ _ _ _ _ _ _ (trq_kv chk _ _ _) (fun v1 h2 => trq_pure _ _ _ rfl ⟨h1, h2⟩)
        (by rw [h1, hv]; rfl)
  refine trq_bind' _ _ _ _ _ _ _ hq (fun p hp => ?_) rfl
  obtain ⟨k, v⟩ := p
  obtain ⟨hk', hv'⟩ := hp
  simp only at hk' hv'
  have := trq_gen_loop chk k outlen v outlen [] hv'
  rw [hk'] at this
  exact trq_bind' _ _ _ _ _ _ _ this (fun p hp => trq_pure _ _ _ rfl ⟨hp, hk', rfl⟩) rfl

def gen_n_L (chk : Bool) : Nat → Rfc → TM (List UInt8 × Rfc)
  | 0, rng => do
    emit (.br true)
    let r ← rfc6979_generate_L chk rng 32
    emit (.br false)
    pure r
  | c + 1, rng => do
    emit (.br true)
    let (_, rng) ← rfc6979_generate_L chk rng 32
    gen_n_L chk c rng

def genNTrace : Nat → Bool → List Ev
  | 0, retry => [.br true] ++ (generateTrace retry 32 ++ ([.br false] ++ []))
  | c + 1, retry => [.br true] ++ (generateTrace retry 32 ++ genNTrace c true)

theorem res_gen_n (chk : Bool) : ∀ c rng, res (gen_n_L chk c rng) = Sign.gen_n chk c rng
  | 0, rng => by
    rw [gen_n_L, Sign.gen_n, res_bind, res_emit, Option.bind_some, res_bind, res_generate]
    rcases rfc6979_generate chk rng 32 with _ | r <;> rfl
  | c + 1, rng => by
    rw [gen_n_L, Sign.gen_n, res_bind, res_emit, Option.bind_some, res_bind, res_generate]
    rcases rfc6979_generate chk rng 32 with _ | ⟨o, r⟩
    · rfl
    rw [Option.bind_some, opt_some_bind]
    exact res_gen_n chk c r

theorem tr_gen_n (chk : Bool) : ∀ c rng, rng.v.length = 32 → rng.k.length = 32 →
    Tr (gen_n_L chk c rng) (genNTrace c rng.retry)
  | 0, rng, hv, hk => by
    rw [gen_n_L, genNTrace]
    exact tr_bind' _ _ _ _ _ (tr_emit _) (fun _ => tr_bind' _ _ _ _ _ (tr_of_trq _ _ _ (trq_generate chk rng 32 hv hk))
      (fun _ => tr_bind' _ _ _ _ _ (tr_emit _) (fun _ => tr_pure _) rfl) rfl) rfl
  | c + 1, rng, hv, hk => by
    rw [gen_n_L, genNTrace]
    refine tr_of_trq _ _ (fun _ => True) (trq_bind' _ _ _ _ _ (fun _ => True) _ (trq_of_tr _ _ (tr_emit _))
      (fun _ _ => trq_bind' _ _ _ _ _ _ _ (trq_generate chk rng 32 hv hk) (fun p hp => ?_) rfl) rfl)
    obtain ⟨o, r⟩ := p
    obtain ⟨h1, h2, h3⟩ := hp
    simp only at h1 h2 h3
    have := tr_gen_n chk c r h1 h2
    rw [h3] at this
    exact trq_of_tr _ _ this

def nonce_function_rfc6979_L (chk : Bool) (msg32 key32 : List UInt8) (algo16 data : Option (List UInt8))
    (counter : UInt32) : TM (Int × List UInt8) := do
  let (msg, _) ← lift (Scalar.set_b32 chk (Top.at32 msg32 0))
  let msgmod32 ← lift (Scalar.get_b32 chk msg)
  emit (.br data.isSome)
  emit (.br algo16.isSome)
  let keydata := key32.take 32 ++ msgmod32 ++ (match data with | some d => d.take 32 | none => []) ++
    (match algo16 with | some a => a.take 16 | none => [])
  let rng ← rfc6979_initialize_L chk keydata
  let (nonce32, _) ← gen_n_L chk counter.toNat rng
  pure (1, nonce32)

def keyLen (key32 : List UInt8) (algo16 data : Option (List UInt8)) : Nat :=
  (key32.take 32).length + 32 + (match data with | some d => (d.take 32).length | none => 0) +
    (match algo16 with | some a => (a.take 16).length | none => 0)

def nonceTrace (key32 : List UInt8) (algo16 data : Option (List UInt8)) (counter : UInt32) : List Ev :=
  [] ++ ([] ++ ([.br data.isSome] ++ ([.br algo16.isSome] ++ (initTrace (keyLen key32 algo16 data) ++
    (genNTrace counter.toNat false ++ [])))))

theorem get_b32_len (chk : Bool) (a : Scalar.Sc) (m : List UInt8) (h : Scalar.get_b32 chk a = some m) :
    m.length = 32 := by
  unfold Scalar.get_b32 at h
  obtain ⟨u, -, h2⟩ := Option.bind_eq_some_iff.mp h
  cases h2
  simp [Field.write_be64]

theorem res_nonce (chk : Bool) (msg32 key32 : List UInt8) (algo16 data : Option (List UInt8)) (counter : UInt32) :
    res (nonce_function_rfc6979_L chk msg32 key32 algo16 data counter) =
      Sign.nonce_function_rfc6979 chk msg32 key32 algo16 data counter := by
  unfold nonce_function_rfc6979_L Sign.nonce_function_rfc6979
  rw [res_bind, res_lift]
  rcases Scalar.set_b32 chk (Top.at32 msg32 0) with _ | ⟨msg, o⟩
  · rfl
  rw [Option.bind_some, opt_some_bind]
  dsimp only
  rw [res_bind, res_lift]
  rcases Scalar.get_b32 chk msg with _ | mm
  · rfl
  rw [Option.bind_some, opt_some_bind, res_bind, res_emit, Option.bind_some, res_bind, res_emit, Option.bind_some,
    res_bind, res_rinit]
  rcases rfc6979_initialize chk _ with _ | rng
  · rfl
  rw [Option.bind_some, opt_some_bind, res_bind, res_gen_n]
  rcases Sign.gen_n chk counter.toNat rng with _ | ⟨n, r⟩ <;> rfl

theorem trq_nonce (chk : Bool) (msg32 key32 : List UInt8) (algo16 data : Option (List UInt8)) (counter : UInt32) :
    TrQ (nonce_function_rfc6979_L chk msg32 key32 algo16 data counter) (nonceTrace key32 algo16 data counter)
      (fun p => p.1 = 1) := by
  unfold nonce_function_rfc6979_L nonceTrace
  refine trq_bind' _ _ _ _ _ (fun _ => True) _ (trq_of_tr _ _ (tr_lift _)) (fun p _ => ?_) rfl
  obtain ⟨msg, o⟩ := p
  refine trq_bind' _ _ _ _ _ (fun m => m.length = 32) _ (trq_lift _ _ (get_b32_len chk msg)) (fun mm hm => ?_) rfl
  refine trq_bind' _ _ _ _ _ (fun _ => True) _ (trq_of_tr _ _ (tr_emit _)) (fun _ _ =>
    trq_bind' _ _ _ _ _ (fun _ => True) _ (trq_of_tr _ _ (tr_emit _)) (fun _ _ => ?_) rfl) rfl
  have hl : (key32.take 32 ++ mm ++ (match data with | some d => d.take 32 | none => []) ++
      (match algo16 with | some a => a.take 16 | none => [])).length = keyLen key32 algo16 data := by
    unfold keyLen
    cases data <;> cases algo16 <;> simp [hm] <;> omega
  refine trq_bind' _ _ _ _ _ _ _ (trq_rinit chk _) (fun rng hr => ?_) (by rw [hl])
  obtain ⟨h1, h2, h3⟩ := hr
  have := tr_gen_n chk counter.toNat rng h1 h2
  rw [h3] at this
  exact trq_bind' _ _ _ _ _ _ _ (trq_of_tr _ _ this) (fun _ _ => trq_pure _ _ _ rfl rfl) rfl

end CTime
