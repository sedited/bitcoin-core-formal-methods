import Common.Sha256
import Sha512

namespace Hmac

def xorBlock (blk : List UInt8) (b : UInt8) : List UInt8 :=
  blk.map (· ^^^ b)

def keyBlock256 (key : List UInt8) : List UInt8 :=
  let k0 := if key.length ≤ 64 then key else Sha256.sha256 key
  k0 ++ List.replicate (64 - k0.length) 0

def keyBlock512 (key : List UInt8) : List UInt8 :=
  let k0 := if key.length ≤ 128 then key else Sha512.sha512 key
  k0 ++ List.replicate (128 - k0.length) 0

def hmacSha256Spec (key msg : List UInt8) : List UInt8 :=
  let k' := keyBlock256 key
  Sha256.sha256 (xorBlock k' 0x5c ++ Sha256.sha256 (xorBlock k' 0x36 ++ msg))

def hmacSha512Spec (key msg : List UInt8) : List UInt8 :=
  let k' := keyBlock512 key
  Sha512.sha512 (xorBlock k' 0x5c ++ Sha512.sha512 (xorBlock k' 0x36 ++ msg))

structure CHMAC_SHA256 where
  outer : Sha256.HashWriter
  inner : Sha256.HashWriter
  deriving DecidableEq, Repr

def CHMAC_SHA256.init (key : List UInt8) : CHMAC_SHA256 :=
  let rkey := keyBlock256 key
  let outer := Sha256.HashWriter.empty.write (xorBlock rkey 0x5c)
  let inner := Sha256.HashWriter.empty.write (xorBlock rkey 0x36)
  ⟨outer, inner⟩

def CHMAC_SHA256.write (h : CHMAC_SHA256) (data : List UInt8) : CHMAC_SHA256 :=
  ⟨h.outer, h.inner.write data⟩

def CHMAC_SHA256.finalize (h : CHMAC_SHA256) : List UInt8 :=
  (h.outer.write h.inner.getSha256).getSha256

structure CHMAC_SHA512 where
  outer : Sha512.CSHA512
  inner : Sha512.CSHA512
  deriving DecidableEq, Repr

def CHMAC_SHA512.init (key : List UInt8) : CHMAC_SHA512 :=
  let rkey := keyBlock512 key
  let outer := Sha512.CSHA512.init.write (xorBlock rkey 0x5c)
  let inner := Sha512.CSHA512.init.write (xorBlock rkey 0x36)
  ⟨outer, inner⟩

def CHMAC_SHA512.write (h : CHMAC_SHA512) (data : List UInt8) : CHMAC_SHA512 :=
  ⟨h.outer, h.inner.write data⟩

def CHMAC_SHA512.finalize (h : CHMAC_SHA512) : List UInt8 :=
  (h.outer.write h.inner.finalize).finalize

theorem xor_pad_cancel (b : UInt8) : (b ^^^ 0x5c) ^^^ (0x5c ^^^ 0x36) = b ^^^ 0x36 := by
  apply UInt8.eq_of_toBitVec_eq
  ext i hi
  simp only [UInt8.toBitVec_xor, BitVec.getElem_xor]
  cases b.toBitVec[i] <;> cases (0x5c : UInt8).toBitVec[i] <;> cases (0x36 : UInt8).toBitVec[i] <;> rfl

theorem xorBlock_length (blk : List UInt8) (b : UInt8) : (xorBlock blk b).length = blk.length :=
  List.length_map _

theorem keyBlock256_length (key : List UInt8) : (keyBlock256 key).length = 64 := by
  unfold keyBlock256
  split
  · simp only [List.length_append, List.length_replicate]; omega
  · have h := Sha256.sha256_length key
    simp only [List.length_append, List.length_replicate, h]

theorem keyBlock512_length (key : List UInt8) : (keyBlock512 key).length = 128 := by
  unfold keyBlock512
  split
  · simp only [List.length_append, List.length_replicate]; omega
  · have h := Sha512.sha512_length key
    simp only [List.length_append, List.length_replicate, h]

theorem keyBlock256_long_key (key : List UInt8) (h : key.length > 64) :
    keyBlock256 key = keyBlock256 (Sha256.sha256 key) := by
  have h1 : ¬ key.length ≤ 64 := by omega
  have h2 : (Sha256.sha256 key).length ≤ 64 := by rw [Sha256.sha256_length]; omega
  simp [keyBlock256, h1, h2]

theorem keyBlock512_long_key (key : List UInt8) (h : key.length > 128) :
    keyBlock512 key = keyBlock512 (Sha512.sha512 key) := by
  have h1 : ¬ key.length ≤ 128 := by omega
  have h2 : (Sha512.sha512 key).length ≤ 128 := by rw [Sha512.sha512_length]; omega
  simp [keyBlock512, h1, h2]

theorem hashWriter_write_nil (hw : Sha256.HashWriter) (hbuf : hw.buf.length < 64) :
    hw.write [] = hw := by
  cases hw with
  | mk st buf bytes =>
    simp only at hbuf
    have hdiv : buf.length / 64 = 0 := Nat.div_eq_of_lt hbuf
    simp [Sha256.HashWriter.write, Sha256.processFullBlocks, hdiv, Sha256.hashBlocks, Sha256.blocks]

theorem hashWriter_write_append (hw : Sha256.HashWriter) (hbuf : hw.buf.length < 64) (a b : List UInt8) :
    (hw.write a).write b = hw.write (a ++ b) := by
  cases hw with
  | mk st buf bytes =>
    simp only [Sha256.HashWriter.write, Sha256.processFullBlocks]
    let c1 := buf ++ a
    let p := c1.length / 64 * 64
    have hp_mod : (c1.take p).length % 64 = 0 := by rw [List.length_take]; omega
    have htake_len : (c1.take p).length = p := by rw [List.length_take]; omega
    let c2 := c1.drop p ++ b
    let q := c2.length / 64 * 64
    have hc_eq : buf ++ (a ++ b) = c1.take p ++ c2 := by
      simp only [c1, c2, ← List.append_assoc, List.take_append_drop]
    have htot : (buf ++ (a ++ b)).length / 64 * 64 = p + q := by
      rw [hc_eq, List.length_append, htake_len]
      omega
    have htake_eq : (buf ++ (a ++ b)).take (p + q) = c1.take p ++ c2.take q := by
      rw [hc_eq, List.take_append, htake_len, List.take_take]
      simp [Nat.min_eq_right (Nat.le_add_right p q), Nat.add_sub_cancel_left]
    have hdrop_eq : (buf ++ (a ++ b)).drop (p + q) = c2.drop q := by
      rw [hc_eq, List.drop_append, htake_len]
      have hnil : (c1.take p).drop (p + q) = [] :=
        List.drop_eq_nil_of_le (by rw [htake_len]; omega)
      simp [hnil, Nat.add_sub_cancel_left]
    have hst_eq : Sha256.hashBlocks (Sha256.hashBlocks st (c1.take p)) (c2.take q) =
        Sha256.hashBlocks st ((buf ++ (a ++ b)).take ((buf ++ (a ++ b)).length / 64 * 64)) := by
      rw [htot, htake_eq, Sha256.hashBlocks_append st (c1.take p) (c2.take q) hp_mod]
    have hrem_eq : c2.drop q = (buf ++ (a ++ b)).drop ((buf ++ (a ++ b)).length / 64 * 64) := by
      rw [htot, hdrop_eq]
    have hbytes_eq : bytes + a.length + b.length = bytes + (a ++ b).length := by
      simp [List.length_append, Nat.add_assoc]
    have hst_eq' : Sha256.hashBlocks (Sha256.hashBlocks st (c1.take (c1.length / 64 * 64)))
        (c2.take (c2.length / 64 * 64)) =
        Sha256.hashBlocks st ((buf ++ (a ++ b)).take ((buf ++ (a ++ b)).length / 64 * 64)) := hst_eq
    have hrem_eq' : c2.drop (c2.length / 64 * 64) =
        (buf ++ (a ++ b)).drop ((buf ++ (a ++ b)).length / 64 * 64) := hrem_eq
    simp only [c1, c2] at hst_eq' hrem_eq'
    congr 1

theorem CHMAC_SHA256.finalize_length (h : CHMAC_SHA256) : h.finalize.length = 32 :=
  Sha256.digest_length _

theorem CHMAC_SHA512.finalize_length (h : CHMAC_SHA512) : h.finalize.length = 64 :=
  Sha512.digest_length _

theorem CHMAC_SHA256.write_nil (h : CHMAC_SHA256) (hbuf : h.inner.buf.length < 64) :
    h.write [] = h := by
  cases h with
  | mk outer inner =>
    simp only [CHMAC_SHA256.write]
    rw [hashWriter_write_nil inner hbuf]

theorem CHMAC_SHA256.write_append (h : CHMAC_SHA256) (hbuf : h.inner.buf.length < 64) (a b : List UInt8) :
    (h.write a).write b = h.write (a ++ b) := by
  cases h with
  | mk outer inner =>
    simp only [CHMAC_SHA256.write]
    rw [hashWriter_write_append inner hbuf a b]

theorem CHMAC_SHA512.write_nil (h : CHMAC_SHA512) (hbuf : h.inner.buf.length < 128) :
    h.write [] = h := by
  cases h with
  | mk outer inner =>
    simp only [CHMAC_SHA512.write]
    rw [Sha512.CSHA512.write_nil inner hbuf]

theorem CHMAC_SHA512.write_append (h : CHMAC_SHA512) (hbuf : h.inner.buf.length < 128) (a b : List UInt8) :
    (h.write a).write b = h.write (a ++ b) := by
  cases h with
  | mk outer inner =>
    simp only [CHMAC_SHA512.write]
    rw [Sha512.CSHA512.write_append inner hbuf a b]

def CHMAC_SHA256.Valid (h : CHMAC_SHA256) (key msg : List UInt8) : Prop :=
  h.outer.Valid (xorBlock (keyBlock256 key) 0x5c) ∧
  h.inner.Valid (xorBlock (keyBlock256 key) 0x36 ++ msg)

theorem CHMAC_SHA256.init_valid (key : List UInt8) :
    (CHMAC_SHA256.init key).Valid key [] := by
  refine ⟨?_, ?_⟩
  · simpa [CHMAC_SHA256.init] using Sha256.HashWriter.write_valid Sha256.HashWriter.empty_valid (xorBlock (keyBlock256 key) 0x5c)
  · simpa [CHMAC_SHA256.init] using Sha256.HashWriter.write_valid Sha256.HashWriter.empty_valid (xorBlock (keyBlock256 key) 0x36)

theorem CHMAC_SHA256.write_valid {h : CHMAC_SHA256} {key msg : List UInt8}
    (hv : h.Valid key msg) (data : List UInt8) :
    (h.write data).Valid key (msg ++ data) := by
  rcases hv with ⟨ho, hi⟩
  refine ⟨ho, ?_⟩
  simpa [CHMAC_SHA256.write, List.append_assoc] using Sha256.HashWriter.write_valid hi data

theorem CHMAC_SHA256.finalize_valid {h : CHMAC_SHA256} {key msg : List UInt8}
    (hv : h.Valid key msg) :
    h.finalize = hmacSha256Spec key msg := by
  rcases hv with ⟨ho, hi⟩
  unfold finalize hmacSha256Spec
  have hinner : h.inner.getSha256 = Sha256.sha256 (xorBlock (keyBlock256 key) 0x36 ++ msg) :=
    Sha256.HashWriter.getSha256_valid hi
  rw [hinner]
  exact Sha256.HashWriter.getSha256_valid (Sha256.HashWriter.write_valid ho _)

theorem CHMAC_SHA256.finalize_eq_rfc2104 (key msg : List UInt8) :
    ((CHMAC_SHA256.init key).write msg).finalize = hmacSha256Spec key msg := by
  have hv := CHMAC_SHA256.write_valid (CHMAC_SHA256.init_valid key) msg
  simpa using CHMAC_SHA256.finalize_valid hv

theorem CHMAC_SHA256.finalize_chunks_eq_rfc2104 (key : List UInt8) (chunks : List (List UInt8)) :
    (chunks.foldl CHMAC_SHA256.write (CHMAC_SHA256.init key)).finalize = hmacSha256Spec key chunks.flatten := by
  suffices ∀ h msg, h.Valid key msg → (chunks.foldl CHMAC_SHA256.write h).Valid key (msg ++ chunks.flatten) by
    have hv := this (CHMAC_SHA256.init key) [] (CHMAC_SHA256.init_valid key)
    simpa using CHMAC_SHA256.finalize_valid hv
  induction chunks with
  | nil => intro h msg hv; simpa using hv
  | cons c cs ih =>
    intro h msg hv
    simp only [List.foldl_cons, List.flatten_cons, ← List.append_assoc]
    exact ih (h.write c) (msg ++ c) (CHMAC_SHA256.write_valid hv c)

theorem CHMAC_SHA256.long_key_equiv (key msg : List UInt8) (hk : key.length > 64) :
    ((CHMAC_SHA256.init key).write msg).finalize =
    ((CHMAC_SHA256.init (Sha256.sha256 key)).write msg).finalize := by
  rw [CHMAC_SHA256.finalize_eq_rfc2104, CHMAC_SHA256.finalize_eq_rfc2104]
  simp only [hmacSha256Spec, keyBlock256_long_key key hk]

def CHMAC_SHA512.Valid (h : CHMAC_SHA512) (key msg : List UInt8) : Prop :=
  h.outer.Valid (xorBlock (keyBlock512 key) 0x5c) ∧
  h.inner.Valid (xorBlock (keyBlock512 key) 0x36 ++ msg)

theorem CHMAC_SHA512.init_valid (key : List UInt8) :
    (CHMAC_SHA512.init key).Valid key [] := by
  refine ⟨?_, ?_⟩
  · simpa [CHMAC_SHA512.init] using Sha512.CSHA512.write_valid Sha512.CSHA512.init_valid (xorBlock (keyBlock512 key) 0x5c)
  · simpa [CHMAC_SHA512.init] using Sha512.CSHA512.write_valid Sha512.CSHA512.init_valid (xorBlock (keyBlock512 key) 0x36)

theorem CHMAC_SHA512.write_valid {h : CHMAC_SHA512} {key msg : List UInt8}
    (hv : h.Valid key msg) (data : List UInt8) :
    (h.write data).Valid key (msg ++ data) := by
  rcases hv with ⟨ho, hi⟩
  refine ⟨ho, ?_⟩
  simpa [CHMAC_SHA512.write, List.append_assoc] using Sha512.CSHA512.write_valid hi data

theorem CHMAC_SHA512.finalize_valid {h : CHMAC_SHA512} {key msg : List UInt8}
    (hv : h.Valid key msg) :
    h.finalize = hmacSha512Spec key msg := by
  rcases hv with ⟨ho, hi⟩
  unfold finalize hmacSha512Spec
  have hinner : h.inner.finalize = Sha512.sha512 (xorBlock (keyBlock512 key) 0x36 ++ msg) :=
    Sha512.CSHA512.finalize_valid hi
  rw [hinner]
  exact Sha512.CSHA512.finalize_valid (Sha512.CSHA512.write_valid ho _)

theorem CHMAC_SHA512.finalize_eq_rfc2104 (key msg : List UInt8) :
    ((CHMAC_SHA512.init key).write msg).finalize = hmacSha512Spec key msg := by
  have hv := CHMAC_SHA512.write_valid (CHMAC_SHA512.init_valid key) msg
  simpa using CHMAC_SHA512.finalize_valid hv

theorem CHMAC_SHA512.finalize_chunks_eq_rfc2104 (key : List UInt8) (chunks : List (List UInt8)) :
    (chunks.foldl CHMAC_SHA512.write (CHMAC_SHA512.init key)).finalize = hmacSha512Spec key chunks.flatten := by
  suffices ∀ h msg, h.Valid key msg → (chunks.foldl CHMAC_SHA512.write h).Valid key (msg ++ chunks.flatten) by
    have hv := this (CHMAC_SHA512.init key) [] (CHMAC_SHA512.init_valid key)
    simpa using CHMAC_SHA512.finalize_valid hv
  induction chunks with
  | nil => intro h msg hv; simpa using hv
  | cons c cs ih =>
    intro h msg hv
    simp only [List.foldl_cons, List.flatten_cons, ← List.append_assoc]
    exact ih (h.write c) (msg ++ c) (CHMAC_SHA512.write_valid hv c)

theorem CHMAC_SHA512.long_key_equiv (key msg : List UInt8) (hk : key.length > 128) :
    ((CHMAC_SHA512.init key).write msg).finalize =
    ((CHMAC_SHA512.init (Sha512.sha512 key)).write msg).finalize := by
  rw [CHMAC_SHA512.finalize_eq_rfc2104, CHMAC_SHA512.finalize_eq_rfc2104]
  simp only [hmacSha512Spec, keyBlock512_long_key key hk]

end Hmac
