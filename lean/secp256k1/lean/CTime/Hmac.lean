import CTime.Sha

namespace CTime

open Libsecp MagGen

def padLen (bytes : UInt64) : Nat := (pad.take (1 + ((119 - bytes % 64) % 64)).toNat).length

def sha256_finalize_L (chk : Bool) (comp : Comp) (hash : Sha) : TM (List UInt8 × Sha) := do
  lift (vcheck chk (hash.bytes < (1 : UInt64) <<< 61))
  let sizedesc := write_be32 (hash.bytes >>> 29).toUInt32 ++ write_be32 (hash.bytes <<< 3).toUInt32
  let hash ← sha256_write_L chk comp hash (pad.take (1 + ((119 - hash.bytes % 64) % 64)).toNat)
  let hash ← sha256_write_L chk comp hash sizedesc
  let s := hash.s
  let out := write_be32 s.a ++ write_be32 s.b ++ write_be32 s.c ++ write_be32 s.d ++ write_be32 s.e ++
    write_be32 s.f ++ write_be32 s.g ++ write_be32 s.h
  pure (out, { hash with s := ⟨0, 0, 0, 0, 0, 0, 0, 0⟩ })

def finTrace (bytes : UInt64) : List Ev :=
  writeTrace bytes (padLen bytes) ++ (writeTrace (bytes + UInt64.ofNat (padLen bytes)) 8 ++ [])

theorem res_finalize (chk : Bool) (comp : Comp) (hash : Sha) :
    res (sha256_finalize_L chk comp hash) = sha256_finalize chk comp hash := by
  unfold sha256_finalize_L sha256_finalize
  rw [res_bind, res_lift]
  rcases vcheck chk (hash.bytes < (1 : UInt64) <<< 61) with _ | u
  · rfl
  rw [Option.bind_some, opt_some_bind, res_bind, res_write]
  rcases sha256_write chk comp hash (pad.take (1 + ((119 - hash.bytes % 64) % 64)).toNat) with _ | h1
  · rfl
  rw [Option.bind_some, opt_some_bind, res_bind, res_write]
  rcases sha256_write chk comp h1 _ with _ | h2
  · rfl
  rfl

theorem write_be32_len (x : UInt32) : (write_be32 x).length = 4 := rfl

theorem trq_finalize (chk : Bool) (comp : Comp) (hash : Sha) :
    TrQ (sha256_finalize_L chk comp hash) (finTrace hash.bytes) (fun p => p.1.length = 32) := by
  unfold sha256_finalize_L finTrace
  refine trq_bind' _ _ _ _ _ (fun _ => True) _ (trq_of_tr _ _ (tr_lift _)) (fun _ _ => ?_) (List.nil_append _)
  refine trq_bind' _ _ _ _ _ _ _ (trq_write chk comp hash _) (fun h1 e1 => ?_) rfl
  exact trq_bind' _ _ _ _ _ _ _ (trq_write chk comp h1 _) (fun _ _ => trq_pure _ _ _ rfl (by simp [write_be32]))
    (by rw [e1]; simp [padLen, write_be32])

def hkey_L (chk : Bool) (key : List UInt8) : TM (List UInt8) :=
  if key.length ≤ 64 then pure (key ++ List.replicate (64 - key.length) 0) else do
    let sha := sha256_initialize freshSha
    let sha ← sha256_write_L chk sha256_transform sha key
    let (d, _) ← sha256_finalize_L chk sha256_transform sha
    pure (d ++ List.replicate 32 0)

def hkeyTrace (n : Nat) : List Ev :=
  if n ≤ 64 then [] else writeTrace 0 n ++ (finTrace (0 + UInt64.ofNat n) ++ [])

theorem trq_hkey (chk : Bool) (key : List UInt8) :
    TrQ (hkey_L chk key) (hkeyTrace key.length) (fun r => r.length = 64) := by
  unfold hkey_L hkeyTrace
  by_cases h : key.length ≤ 64
  · rw [ite_eq_left h, ite_eq_left h]
    exact trq_pure _ _ _ rfl (by simp; omega)
  · rw [ite_eq_right h, ite_eq_right h]
    refine trq_bind' _ _ _ _ _ _ _ (trq_write chk sha256_transform (sha256_initialize freshSha) key)
      (fun h1 e1 => ?_) rfl
    rw [show (sha256_initialize freshSha).bytes = 0 from rfl] at e1
    refine trq_bind' _ _ _ _ _ _ _ (trq_finalize chk sha256_transform h1) (fun p hp => ?_) (by rw [e1])
    obtain ⟨d, s⟩ := p
    exact trq_pure _ _ _ rfl (by simp only at hp; simp [hp])

def hmac_initialize_L (chk : Bool) (key : List UInt8) : TM Hmac := do
  emit (.br (decide (key.length ≤ 64)))
  let rkey ← hkey_L chk key
  let outer := sha256_initialize freshSha
  let rkey := xorKey rkey 0x5c
  let outer ← sha256_write_L chk sha256_transform outer rkey
  let inner := sha256_initialize freshSha
  let rkey := xorKey rkey (0x5c ^^^ 0x36)
  let inner ← sha256_write_L chk sha256_transform inner rkey
  pure ⟨inner, outer⟩

def hinitTrace (n : Nat) : List Ev :=
  [.br (decide (n ≤ 64))] ++ (hkeyTrace n ++ (writeTrace 0 64 ++ (writeTrace 0 64 ++ [])))

theorem trq_hinit (chk : Bool) (key : List UInt8) :
    TrQ (hmac_initialize_L chk key) (hinitTrace key.length) (fun h => h.inner.bytes = 64 ∧ h.outer.bytes = 64) := by
  unfold hmac_initialize_L hinitTrace
  refine trq_bind' _ _ _ _ _ (fun _ => True) _ (trq_of_tr _ _ (tr_emit _)) (fun _ _ => ?_) rfl
  refine trq_bind' _ _ _ _ _ _ _ (trq_hkey chk key) (fun rk hk => ?_) rfl
  have l1 : (xorKey rk 0x5c).length = 64 := by simp [xorKey, hk]
  have l2 : (xorKey (xorKey rk 0x5c) (0x5c ^^^ 0x36)).length = 64 := by simp [xorKey, hk]
  refine trq_bind' _ _ _ _ _ _ _ (trq_write chk sha256_transform _ _) (fun o eo => ?_) (by rw [l1]; rfl)
  refine trq_bind' _ _ _ _ _ _ _ (trq_write chk sha256_transform _ _) (fun i ei => ?_) (by rw [l2]; rfl)
  exact trq_pure _ _ _ rfl ⟨by rw [ei, l2]; rfl, by rw [eo, l1]; rfl⟩

theorem res_hkey (chk : Bool) (key : List UInt8) : res (hkey_L chk key) = (if key.length ≤ 64 then
    pure (key ++ List.replicate (64 - key.length) 0) else do
      let sha := sha256_initialize freshSha
      let sha ← sha256_write chk sha256_transform sha key
      let (d, _) ← sha256_finalize chk sha256_transform sha
      pure (d ++ List.replicate 32 0)) := by
  unfold hkey_L
  by_cases h : key.length ≤ 64
  · rw [ite_eq_left h, ite_eq_left h]; rfl
  · rw [ite_eq_right h, ite_eq_right h]
    simp [res_bind, res_write, res_finalize, res_pure]

theorem res_hinit (chk : Bool) (key : List UInt8) : res (hmac_initialize_L chk key) = hmac_initialize chk key := by
  unfold hmac_initialize_L hmac_initialize
  rw [res_bind, res_emit, Option.bind_some, res_bind, res_hkey]
  by_cases h : key.length ≤ 64
  · simp [h, res_bind, res_write, res_pure]
  · simp [h, res_bind, res_write, res_pure, Option.bind_assoc]

def hmac_write_L (chk : Bool) (h : Hmac) (data : List UInt8) : TM Hmac := do
  let inner ← sha256_write_L chk sha256_transform h.inner data
  pure { h with inner := inner }

theorem res_hwrite (chk : Bool) (h : Hmac) (data : List UInt8) : res (hmac_write_L chk h data) = hmac_write chk h data := by
  unfold hmac_write_L hmac_write
  rw [res_bind, res_write]
  rcases sha256_write chk sha256_transform h.inner data with _ | i <;> rfl

theorem trq_hwrite (chk : Bool) (h : Hmac) (data : List UInt8) :
    TrQ (hmac_write_L chk h data) (writeTrace h.inner.bytes data.length ++ [])
      (fun h' => h'.inner.bytes = h.inner.bytes + UInt64.ofNat data.length ∧ h'.outer = h.outer) := by
  unfold hmac_write_L
  exact trq_bind' _ _ _ _ _ _ _ (trq_write chk sha256_transform _ _) (fun i ei => trq_pure _ _ _ rfl ⟨ei, rfl⟩) rfl

def hmac_finalize_L (chk : Bool) (h : Hmac) : TM (List UInt8) := do
  let (temp, _) ← sha256_finalize_L chk sha256_transform h.inner
  let outer ← sha256_write_L chk sha256_transform h.outer temp
  let (out, _) ← sha256_finalize_L chk sha256_transform outer
  pure out

def hfinTrace (ib ob : UInt64) : List Ev :=
  finTrace ib ++ (writeTrace ob 32 ++ (finTrace (ob + UInt64.ofNat 32) ++ []))

theorem res_hfin (chk : Bool) (h : Hmac) : res (hmac_finalize_L chk h) = hmac_finalize chk h := by
  unfold hmac_finalize_L hmac_finalize
  rw [res_bind, res_finalize]
  rcases sha256_finalize chk sha256_transform h.inner with _ | ⟨t, s⟩
  · rfl
  rw [Option.bind_some, opt_some_bind]
  dsimp only
  rw [res_bind, res_write]
  rcases sha256_write chk sha256_transform h.outer t with _ | o
  · rfl
  rw [Option.bind_some, opt_some_bind, res_bind, res_finalize]
  rcases sha256_finalize chk sha256_transform o with _ | ⟨u, s'⟩ <;> rfl

theorem trq_hfin (chk : Bool) (h : Hmac) :
    TrQ (hmac_finalize_L chk h) (hfinTrace h.inner.bytes h.outer.bytes) (fun out => out.length = 32) := by
  unfold hmac_finalize_L hfinTrace
  refine trq_bind' _ _ _ _ _ _ _ (trq_finalize chk sha256_transform h.inner) (fun p hp => ?_) rfl
  obtain ⟨t, s⟩ := p
  simp only at hp
  refine trq_bind' _ _ _ _ _ _ _ (trq_write chk sha256_transform h.outer t) (fun o eo => ?_) (by rw [hp])
  refine trq_bind' _ _ _ _ _ _ _ (trq_finalize chk sha256_transform o) (fun p hp2 => ?_) (by rw [eo, hp])
  obtain ⟨u, s'⟩ := p
  exact trq_pure _ _ _ rfl hp2

def hfold_L (chk : Bool) : List (List UInt8) → Hmac → TM Hmac
  | [], h => pure h
  | d :: ds, h => do
    let h ← hmac_write_L chk h d
    hfold_L chk ds h

def hfoldTrace (ib : UInt64) : List Nat → List Ev
  | [] => []
  | n :: ns => (writeTrace ib n ++ []) ++ hfoldTrace (ib + UInt64.ofNat n) ns

def bytesAfter (ib : UInt64) : List Nat → UInt64
  | [] => ib
  | n :: ns => bytesAfter (ib + UInt64.ofNat n) ns

theorem res_hfold (chk : Bool) : ∀ ds h, res (hfold_L chk ds h) = ds.foldlM (fun h d => hmac_write chk h d) h
  | [], _ => rfl
  | d :: ds, h => by
    rw [hfold_L, List.foldlM_cons, res_bind, res_hwrite]
    rcases hmac_write chk h d with _ | h'
    · rfl
    rw [Option.bind_some, opt_some_bind]
    exact res_hfold chk ds h'

theorem trq_hfold (chk : Bool) : ∀ ds h, TrQ (hfold_L chk ds h) (hfoldTrace h.inner.bytes (ds.map List.length))
    (fun h' => h'.inner.bytes = bytesAfter h.inner.bytes (ds.map List.length) ∧ h'.outer = h.outer)
  | [], h => trq_pure _ _ _ rfl ⟨rfl, rfl⟩
  | d :: ds, h => by
    rw [hfold_L]
    refine trq_bind' _ _ _ _ _ _ _ (trq_hwrite chk h d) (fun h1 e1 => ?_) rfl
    obtain ⟨e1, e2⟩ := e1
    have := trq_hfold chk ds h1
    rw [e1, e2] at this
    exact this

def hmac_kv_L (chk : Bool) (k v : List UInt8) (extra : List (List UInt8)) : TM (List UInt8) := do
  let h ← hmac_initialize_L chk k
  let h ← hmac_write_L chk h v
  let h ← hfold_L chk extra h
  hmac_finalize_L chk h

def kvTrace (kl vl : Nat) (el : List Nat) : List Ev :=
  hinitTrace kl ++ ((writeTrace 64 vl ++ []) ++ (hfoldTrace (64 + UInt64.ofNat vl) el ++
    hfinTrace (bytesAfter (64 + UInt64.ofNat vl) el) 64))

theorem res_kv (chk : Bool) (k v : List UInt8) (extra : List (List UInt8)) :
    res (hmac_kv_L chk k v extra) = hmac_kv chk k v extra := by
  unfold hmac_kv_L hmac_kv
  rw [res_bind, res_hinit]
  rcases hmac_initialize chk k with _ | h1
  · rfl
  rw [Option.bind_some, opt_some_bind, res_bind, res_hwrite]
  rcases hmac_write chk h1 v with _ | h2
  · rfl
  rw [Option.bind_some, opt_some_bind, res_bind, res_hfold]
  rcases extra.foldlM (fun h d => hmac_write chk h d) h2 with _ | h3
  · rfl
  rw [Option.bind_some, opt_some_bind, res_hfin]

theorem trq_kv (chk : Bool) (k v : List UInt8) (extra : List (List UInt8)) :
    TrQ (hmac_kv_L chk k v extra) (kvTrace k.length v.length (extra.map List.length)) (fun out => out.length = 32) := by
  unfold hmac_kv_L kvTrace
  refine trq_bind' _ _ _ _ _ _ _ (trq_hinit chk k) (fun h1 e1 => ?_) rfl
  obtain ⟨ei, eo⟩ := e1
  refine trq_bind' _ _ _ _ _ _ _ (trq_hwrite chk h1 v) (fun h2 e2 => ?_) (by rw [ei])
  obtain ⟨ei2, eo2⟩ := e2
  refine trq_bind' _ _ _ _ _ _ _ (trq_hfold chk extra h2) (fun h3 e3 => ?_) (by rw [ei2, ei])
  obtain ⟨ei3, eo3⟩ := e3
  have := trq_hfin chk h3
  rw [ei3, eo3, eo2, eo, ei2, ei] at this
  exact this

end CTime
