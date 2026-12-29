import Common.Bytes
import Common.Sha256
import Ripemd160Sha1
import Secp256k1
import Base64
import Address

namespace StrEncodings

def messageMagic : List UInt8 :=
  [0x42, 0x69, 0x74, 0x63, 0x6f, 0x69, 0x6e, 0x20,
   0x53, 0x69, 0x67, 0x6e, 0x65, 0x64, 0x20,
   0x4d, 0x65, 0x73, 0x73, 0x61, 0x67, 0x65, 0x3a, 0x0a]

def messagePreimage (msg : List UInt8) : List UInt8 :=
  Bytes.serBytes messageMagic ++ Bytes.serBytes msg

def messageHash (msg : List UInt8) : List UInt8 :=
  Sha256.hash256 (messagePreimage msg)

def recoverCompact (hash32 sig : List UInt8) : Option (List UInt8) :=
  if sig.length != 65 then none
  else
    let hdr := sig.getD 0 0
    let recid := ((hdr - 27) &&& 3).toNat
    let compressed := ((hdr - 27) &&& 4) != 0
    let r := Secp256k1.beNat ((sig.drop 1).take 32)
    let s := Secp256k1.beNat (sig.drop 33)
    if r == 0 || r ≥ Secp256k1.n || s == 0 || s ≥ Secp256k1.n then none
    else
      let x := if recid ≥ 2 then r + Secp256k1.n else r
      if x ≥ Secp256k1.p then none
      else
        let rhs := ((x * x) % Secp256k1.p * x % Secp256k1.p + 7) % Secp256k1.p
        match Secp256k1.fSqrt rhs with
        | none => none
        | some y0 =>
          let y := if (y0 % 2 == 1) == (recid % 2 == 1) then y0 else (Secp256k1.p - y0) % Secp256k1.p
          let R := Secp256k1.Point.affine x y
          let z := Secp256k1.beNat hash32 % Secp256k1.n
          let rn := Secp256k1.sInv r
          let u1 := (Secp256k1.n - (rn * z) % Secp256k1.n) % Secp256k1.n
          let u2 := (rn * s) % Secp256k1.n
          match Secp256k1.pointAdd (Secp256k1.scalarMul u2 R) (Secp256k1.scalarMul u1 Secp256k1.G) with
          | .inf => none
          | .affine qx qy =>
            if compressed then
              some ((if qy % 2 == 1 then 0x03 else 0x02) :: Secp256k1.natToBe32 qx)
            else
              some (0x04 :: Secp256k1.natToBe32 qx ++ Secp256k1.natToBe32 qy)

def hmacBytes (key data : List UInt8) : List UInt8 :=
  (Sha256.hmacSha256 (ByteArray.mk key.toArray) (ByteArray.mk data.toArray)).toList

def rfc6979Init (keydata : List UInt8) : List UInt8 × List UInt8 :=
  let v0 := List.replicate 32 0x01
  let k0 := List.replicate 32 0x00
  let k1 := hmacBytes k0 (v0 ++ [0x00] ++ keydata)
  let v1 := hmacBytes k1 v0
  let k2 := hmacBytes k1 (v1 ++ [0x01] ++ keydata)
  let v2 := hmacBytes k2 v1
  (k2, v2)

def rfc6979Step (k v : List UInt8) (retry : Bool) : List UInt8 × List UInt8 :=
  if retry then
    let k1 := hmacBytes k (v ++ [0x00])
    let v1 := hmacBytes k1 v
    let v2 := hmacBytes k1 v1
    (k1, v2)
  else
    let v1 := hmacBytes k v
    (k, v1)

def trySignWithNonce (seckey msgMod compressed : Nat) (nonce : Nat) : Option (List UInt8) :=
  if nonce == 0 || nonce ≥ Secp256k1.n then none
  else
    match Secp256k1.scalarMul nonce Secp256k1.G with
    | .inf => none
    | .affine rx ry =>
      let overflow := if rx ≥ Secp256k1.n then 1 else 0
      let r := rx % Secp256k1.n
      let recid0 := overflow * 2 + (ry % 2)
      let num := (r * seckey + msgMod) % Secp256k1.n
      let s0 := (Secp256k1.sInv nonce * num) % Secp256k1.n
      if r == 0 || s0 == 0 then none
      else
        let isHigh := s0 > Secp256k1.halfN
        let s := if isHigh then Secp256k1.n - s0 else s0
        let recid := if isHigh then recid0 ^^^ 1 else recid0
        let hdr := UInt8.ofNat (27 + recid + (if compressed != 0 then 4 else 0))
        some (hdr :: Secp256k1.natToBe32 r ++ Secp256k1.natToBe32 s)

def signCompactLoop (seckey msgMod compressed : Nat) (k v : List UInt8) (retry : Bool) :
    Nat → Option (List UInt8)
  | 0 => none
  | fuel + 1 =>
    let (k', v') := rfc6979Step k v retry
    match trySignWithNonce seckey msgMod compressed (Secp256k1.beNat v') with
    | some sig => some sig
    | none => signCompactLoop seckey msgMod compressed k' v' true fuel

def signCompact (privkey32 : List UInt8) (compressed : Bool) (hash32 : List UInt8) (maxTries : Nat := 16) :
    Option (List UInt8) :=
  if privkey32.length != 32 || hash32.length != 32 then none
  else
    let sec := Secp256k1.beNat privkey32
    if sec == 0 || sec ≥ Secp256k1.n then none
    else
      let msgMod := Secp256k1.beNat hash32 % Secp256k1.n
      let keydata := privkey32 ++ Secp256k1.natToBe32 msgMod
      let (k0, v0) := rfc6979Init keydata
      signCompactLoop sec msgMod (if compressed then 1 else 0) k0 v0 false maxTries

def messageSign (privkey32 : List UInt8) (compressed : Bool) (msg : List UInt8) :
    Option (List UInt8) :=
  match signCompact privkey32 compressed (messageHash msg) with
  | none => none
  | some sigBytes => some (encodeBase64 sigBytes)

inductive MessageVerificationResult where
  | ERR_INVALID_ADDRESS
  | ERR_ADDRESS_NO_KEY
  | ERR_MALFORMED_SIGNATURE
  | ERR_PUBKEY_NOT_RECOVERED
  | ERR_NOT_SIGNED
  | OK
  deriving DecidableEq, Repr

def MessageVerificationResult.toUInt8 : MessageVerificationResult → UInt8
  | .ERR_INVALID_ADDRESS => 0
  | .ERR_ADDRESS_NO_KEY => 1
  | .ERR_MALFORMED_SIGNATURE => 2
  | .ERR_PUBKEY_NOT_RECOVERED => 3
  | .ERR_NOT_SIGNED => 4
  | .OK => 5

def messageVerify (addr sig msg : List UInt8) : MessageVerificationResult :=
  match decodeDestination addr with
  | .invalid => .ERR_INVALID_ADDRESS
  | .nonKey => .ERR_ADDRESS_NO_KEY
  | .pkHash expectedHash =>
    match decodeBase64 sig with
    | none => .ERR_MALFORMED_SIGNATURE
    | some sigBytes =>
      match recoverCompact (messageHash msg) sigBytes with
      | none => .ERR_PUBKEY_NOT_RECOVERED
      | some pubkeyBytes =>
        if Sha256.hash160 pubkeyBytes == expectedHash then .OK
        else .ERR_NOT_SIGNED

theorem messageHash_length (msg : List UInt8) : (messageHash msg).length = 32 := by
  unfold messageHash Sha256.hash256 Sha256.sha256 Sha256.digest Bytes.be32bytes
  simp

private theorem compactSize_prefix_len (n1 n2 : Nat) (s1 s2 : List UInt8)
    (h1 : s1.length = n1) (h2 : s2.length = n2)
    (heq : Bytes.compactSize n1 ++ s1 = Bytes.compactSize n2 ++ s2) :
    n1 = n2 ∧ s1 = s2 := by
  have hlen : ∀ n, (Bytes.compactSize n).length = Bytes.compactSizeLen n := by
    intro n; unfold Bytes.compactSize Bytes.compactSizeLen
    split
    · rfl
    · split
      · rfl
      · split <;> rfl
  have hhead : (Bytes.compactSize n1 ++ s1).head? = (Bytes.compactSize n2 ++ s2).head? :=
    congrArg List.head? heq
  have hn : n1 = n2 := by
    unfold Bytes.compactSize at heq hhead
    by_cases a1 : n1 < 253 <;> by_cases b1 : n2 < 253
    · simp only [a1, b1, ite_true, List.singleton_append, List.cons.injEq] at heq
      have ht := congrArg UInt8.toNat heq.1
      simp only [UInt8.toNat_ofNat'] at ht
      omega
    · simp only [a1, b1, ite_true, ite_false] at hhead
      split at hhead
      · simp only [List.cons_append, List.head?_cons, Option.some.injEq] at hhead
        have ht := congrArg UInt8.toNat hhead
        simp only [UInt8.toNat_ofNat', show (253 : UInt8).toNat = 253 from rfl] at ht; omega
      · split at hhead
        · simp only [List.cons_append, List.head?_cons, Option.some.injEq] at hhead
          have ht := congrArg UInt8.toNat hhead
          simp only [UInt8.toNat_ofNat', show (254 : UInt8).toNat = 254 from rfl] at ht; omega
        · simp only [List.cons_append, List.head?_cons, Option.some.injEq] at hhead
          have ht := congrArg UInt8.toNat hhead
          simp only [UInt8.toNat_ofNat', show (255 : UInt8).toNat = 255 from rfl] at ht; omega
    · simp only [a1, b1, ite_true, ite_false] at hhead
      split at hhead
      · simp only [List.cons_append, List.head?_cons, Option.some.injEq] at hhead
        have ht := congrArg UInt8.toNat hhead
        simp only [UInt8.toNat_ofNat', show (253 : UInt8).toNat = 253 from rfl] at ht; omega
      · split at hhead
        · simp only [List.cons_append, List.head?_cons, Option.some.injEq] at hhead
          have ht := congrArg UInt8.toNat hhead
          simp only [UInt8.toNat_ofNat', show (254 : UInt8).toNat = 254 from rfl] at ht; omega
        · simp only [List.cons_append, List.head?_cons, Option.some.injEq] at hhead
          have ht := congrArg UInt8.toNat hhead
          simp only [UInt8.toNat_ofNat', show (255 : UInt8).toNat = 255 from rfl] at ht; omega
    · simp only [a1, b1, ite_false] at heq hhead
      by_cases a2 : n1 ≤ 0xffff <;> by_cases b2 : n2 ≤ 0xffff
      · simp only [a2, b2, ite_true, Bytes.le16bytes, List.cons_append, List.nil_append, List.cons.injEq] at heq
        have hlo := congrArg UInt8.toNat heq.2.1
        have hhi := congrArg UInt8.toNat heq.2.2.1
        simp only [UInt16.toNat_toUInt8, UInt16.toNat_shiftRight, UInt16.toNat_ofNat',
          Nat.shiftRight_eq_div_pow, show (8 : UInt16).toNat % 16 = 8 from rfl] at hlo hhi
        omega
      · simp only [a2, b2, ite_true, ite_false] at hhead
        split at hhead <;> simp at hhead
      · simp only [a2, b2, ite_true, ite_false] at hhead
        split at hhead <;> simp at hhead
      · simp only [a2, b2, ite_false] at heq hhead
        by_cases a3 : n1 ≤ 0xffffffff <;> by_cases b3 : n2 ≤ 0xffffffff
        · simp only [a3, b3, ite_true, Bytes.le32bytes, List.cons_append, List.nil_append, List.cons.injEq] at heq
          have hb0 := congrArg UInt8.toNat heq.2.1
          have hb1 := congrArg UInt8.toNat heq.2.2.1
          have hb2 := congrArg UInt8.toNat heq.2.2.2.1
          have hb3 := congrArg UInt8.toNat heq.2.2.2.2.1
          simp only [UInt32.toNat_toUInt8, UInt32.toNat_shiftRight, UInt32.toNat_ofNat',
            Nat.shiftRight_eq_div_pow,
            show (8 : UInt32).toNat % 32 = 8 from rfl,
            show (16 : UInt32).toNat % 32 = 16 from rfl,
            show (24 : UInt32).toNat % 32 = 24 from rfl] at hb0 hb1 hb2 hb3
          omega
        · simp only [a3, b3, ite_true, ite_false] at hhead
          simp at hhead
        · simp only [a3, b3, ite_true, ite_false] at hhead
          simp at hhead
        · simp only [a3, b3, ite_false] at heq
          have htot := congrArg List.length heq
          simp only [List.length_append, List.length_cons, Bytes.le64bytes, List.length_nil] at htot
          omega
  subst hn
  exact ⟨rfl, List.append_cancel_left heq⟩

theorem messagePreimage_injective (m1 m2 : List UInt8)
    (h : messagePreimage m1 = messagePreimage m2) : m1 = m2 := by
  unfold messagePreimage at h
  have hser := List.append_cancel_left h
  unfold Bytes.serBytes at hser
  exact (compactSize_prefix_len m1.length m2.length m1 m2 rfl rfl hser).2

theorem messagePreimage_prefix (msg : List UInt8) :
    (messagePreimage msg).take 25 = 0x18 :: messageMagic := by
  unfold messagePreimage Bytes.serBytes
  have hm : messageMagic.length = 24 := rfl
  have hcs : Bytes.compactSize 24 = [0x18] := by decide
  rw [hm, hcs]
  have hlen : ([0x18] ++ messageMagic).length = 25 := by simp [hm]
  rw [← hlen, List.take_left]
  rfl

theorem recoverCompact_bad_size (hash32 sig : List UInt8) (h : sig.length ≠ 65) :
    recoverCompact hash32 sig = none := by
  unfold recoverCompact
  have hne : (sig.length != 65) = true := by simp [bne, h]
  simp [hne]

theorem recoverCompact_zero_rs (hash32 sig : List UInt8)
    (h : Secp256k1.beNat ((sig.drop 1).take 32) = 0 ∨ Secp256k1.beNat (sig.drop 33) = 0) :
    recoverCompact hash32 sig = none := by
  unfold recoverCompact
  split
  · rfl
  · rcases h with hr | hs
    · rw [hr]; simp
    · rw [hs]; simp

theorem recoverCompact_overflow_rs (hash32 sig : List UInt8)
    (h : Secp256k1.beNat ((sig.drop 1).take 32) ≥ Secp256k1.n ∨
      Secp256k1.beNat (sig.drop 33) ≥ Secp256k1.n) :
    recoverCompact hash32 sig = none := by
  unfold recoverCompact
  split
  · rfl
  · rcases h with hr | hs
    · have hc : decide (Secp256k1.beNat ((sig.drop 1).take 32) ≥ Secp256k1.n) = true := decide_eq_true hr
      simp only [hc, Bool.or_true, Bool.true_or, ite_true]
    · have hc : decide (Secp256k1.beNat (sig.drop 33) ≥ Secp256k1.n) = true := decide_eq_true hs
      simp only [hc, Bool.or_true, ite_true]

theorem trySignWithNonce_shape (seckey msgMod compressed nonce : Nat) (sig : List UInt8)
    (h : trySignWithNonce seckey msgMod compressed nonce = some sig) :
    sig.length = 65 ∧ 27 ≤ (sig.getD 0 0).toNat ∧ (sig.getD 0 0).toNat ≤ 34 := by
  unfold trySignWithNonce at h
  split at h
  · cases h
  · split at h
    · cases h
    · rename_i rx ry _
      dsimp only at h
      split at h
      · cases h
      · cases h
        let r0 := (if rx ≥ Secp256k1.n then 1 else 0) * 2 + ry % 2
        have hr0 : r0 < 4 := by
          dsimp only [r0]
          split <;> omega
        have hr1 : (r0 ^^^ 1) < 4 := by
          have : r0 = 0 ∨ r0 = 1 ∨ r0 = 2 ∨ r0 = 3 := by omega
          rcases this with h0 | h0 | h0 | h0 <;> rw [h0] <;> decide
        let recVal := if (Secp256k1.sInv nonce * ((rx % Secp256k1.n * seckey + msgMod) % Secp256k1.n) % Secp256k1.n) > Secp256k1.halfN then r0 ^^^ 1 else r0
        have hrec : recVal < 4 := by
          dsimp only [recVal]
          split
          · exact hr1
          · exact hr0
        let compOff := if (compressed != 0) = true then 4 else 0
        have hcomp : compOff = 0 ∨ compOff = 4 := by
          dsimp only [compOff]
          split <;> simp
        refine ⟨?_, ?_, ?_⟩
        · simp [Secp256k1.natToBe32_length]
        · change 27 ≤ (UInt8.ofNat (27 + recVal + compOff)).toNat
          simp only [UInt8.toNat_ofNat']
          rcases hcomp with hc | hc <;> rw [hc] <;> omega
        · change (UInt8.ofNat (27 + recVal + compOff)).toNat ≤ 34
          simp only [UInt8.toNat_ofNat']
          rcases hcomp with hc | hc <;> rw [hc] <;> omega

private theorem signCompactLoop_shape (seckey msgMod compressed : Nat) (k v : List UInt8)
    (retry : Bool) (fuel : Nat) (sig : List UInt8)
    (h : signCompactLoop seckey msgMod compressed k v retry fuel = some sig) :
    sig.length = 65 ∧ 27 ≤ (sig.getD 0 0).toNat ∧ (sig.getD 0 0).toNat ≤ 34 := by
  induction fuel generalizing k v retry with
  | zero => cases h
  | succ fuel ih =>
    unfold signCompactLoop at h
    dsimp only at h
    cases ht : trySignWithNonce seckey msgMod compressed (Secp256k1.beNat (rfc6979Step k v retry).2) with
    | some s =>
      rw [ht] at h
      cases h
      exact trySignWithNonce_shape _ _ _ _ _ ht
    | none =>
      rw [ht] at h
      exact ih _ _ true h

theorem signCompact_shape (privkey32 hash32 sig : List UInt8) (compressed : Bool) (maxTries : Nat)
    (h : signCompact privkey32 compressed hash32 maxTries = some sig) :
    sig.length = 65 ∧ 27 ≤ (sig.getD 0 0).toNat ∧ (sig.getD 0 0).toNat ≤ 34 := by
  unfold signCompact at h
  split at h
  · cases h
  · dsimp only at h
    split at h
    · cases h
    · exact signCompactLoop_shape _ _ _ _ _ _ _ _ h

theorem messageSign_produces_valid_base64 (privkey32 msg sig : List UInt8) (compressed : Bool)
    (h : messageSign privkey32 compressed msg = some sig) :
    ∃ sb, decodeBase64 sig = some sb ∧ sb.length = 65 ∧
      27 ≤ (sb.getD 0 0).toNat ∧ (sb.getD 0 0).toNat ≤ 34 := by
  unfold messageSign at h
  cases hs : signCompact privkey32 compressed (messageHash msg) with
  | none => rw [hs] at h; cases h
  | some sb =>
    rw [hs] at h
    cases h
    have hsh := signCompact_shape privkey32 (messageHash msg) sb compressed 16 hs
    exact ⟨sb, decodeBase64_encodeBase64 sb, hsh⟩

theorem messageVerify_invalid_address (addr sig msg : List UInt8)
    (h : decodeDestination addr = .invalid) :
    messageVerify addr sig msg = .ERR_INVALID_ADDRESS := by
  simp [messageVerify, h]

theorem messageVerify_no_key (addr sig msg : List UInt8)
    (h : decodeDestination addr = .nonKey) :
    messageVerify addr sig msg = .ERR_ADDRESS_NO_KEY := by
  simp [messageVerify, h]

theorem messageVerify_malformed_sig (addr sig msg expectedHash : List UInt8)
    (ha : decodeDestination addr = .pkHash expectedHash)
    (hs : decodeBase64 sig = none) :
    messageVerify addr sig msg = .ERR_MALFORMED_SIGNATURE := by
  simp [messageVerify, ha, hs]

theorem messageVerify_bad_sig_len (addr sig msg expectedHash sb : List UInt8)
    (ha : decodeDestination addr = .pkHash expectedHash)
    (hs : decodeBase64 sig = some sb)
    (hlen : sb.length ≠ 65) :
    messageVerify addr sig msg = .ERR_PUBKEY_NOT_RECOVERED := by
  simp [messageVerify, ha, hs, recoverCompact_bad_size (messageHash msg) sb hlen]

theorem messageVerify_ok_iff (addr sig msg : List UInt8) :
    messageVerify addr sig msg = .OK ↔
      ∃ expectedHash sb pub,
        decodeDestination addr = .pkHash expectedHash ∧
        decodeBase64 sig = some sb ∧
        recoverCompact (messageHash msg) sb = some pub ∧
        Sha256.hash160 pub = expectedHash := by
  unfold messageVerify
  cases ha : decodeDestination addr with
  | invalid => simp
  | nonKey => simp
  | pkHash expectedHash =>
    cases hs : decodeBase64 sig with
    | none => simp
    | some sb =>
      cases hr : recoverCompact (messageHash msg) sb with
      | none =>
        simp only [hr]
        constructor
        · intro h; cases h
        · rintro ⟨_, _, _, _, hs', hrc, _⟩; cases hs'; rw [hr] at hrc; cases hrc
      | some pub =>
        simp only [hr]
        by_cases heq : Sha256.hash160 pub = expectedHash
        · simp only [heq, beq_self_eq_true, ite_true, true_iff]
          exact ⟨expectedHash, sb, pub, rfl, rfl, hr, heq⟩
        · have hbf : (Sha256.hash160 pub == expectedHash) = false := beq_false_of_ne heq
          simp only [hbf, Bool.false_eq_true, ite_false]
          constructor
          · intro h; cases h
          · rintro ⟨eh, sb', pub', ha', hs', hr', heq'⟩
            cases ha'; cases hs'; rw [hr] at hr'; cases hr'
            exact absurd heq' heq

theorem messageVerify_of_recover (msg sb pub : List UInt8)
    (hrec : recoverCompact (messageHash msg) sb = some pub) :
    messageVerify (encodeP2PKH (Sha256.hash160 pub)) (encodeBase64 sb) msg = .OK := by
  have h160len : (Sha256.hash160 pub).length = 20 := by
    unfold Sha256.hash160 Sha256.ripemd160 Bytes.le32bytes
    simp
  rw [messageVerify_ok_iff]
  exact ⟨Sha256.hash160 pub, sb, pub, decodeDestination_encodeP2PKH _ h160len,
    decodeBase64_encodeBase64 sb, hrec, rfl⟩

theorem messageHash_eq_hash256_framed (msg : List UInt8) :
    messageHash msg =
      Sha256.hash256 (Bytes.serBytes messageMagic ++ Bytes.compactSize msg.length ++ msg) := by
  unfold messageHash messagePreimage Bytes.serBytes
  simp only [List.append_assoc]

theorem messageHash_eq_sha256d_framed (msg : List UInt8) :
    messageHash msg =
      Sha256.sha256d ((0x18 :: messageMagic) ++ Bytes.compactSize msg.length ++ msg) := by
  unfold messageHash messagePreimage Bytes.serBytes Sha256.sha256d
  have hmagic : Bytes.compactSize messageMagic.length ++ messageMagic = 0x18 :: messageMagic := by
    decide
  rw [hmagic, List.append_assoc]

theorem messageHash_streaming_eq (msg : List UInt8) :
    ((Sha256.HashWriter.empty.write (Bytes.serBytes messageMagic)).write (Bytes.serBytes msg)).getHash =
      messageHash msg := by
  have h1 := Sha256.HashWriter.write_valid Sha256.HashWriter.empty_valid (Bytes.serBytes messageMagic)
  simp only [List.nil_append] at h1
  have h2 := Sha256.HashWriter.write_valid h1 (Bytes.serBytes msg)
  rw [Sha256.HashWriter.getHash_valid h2]
  rfl

theorem messageHash_domain_separated (msg : List UInt8) :
    ∃ pre,
      messageHash msg = Sha256.hash256 pre ∧
      pre.take 25 = 0x18 :: messageMagic ∧
      pre.drop 25 = Bytes.compactSize msg.length ++ msg := by
  refine ⟨messagePreimage msg, rfl, messagePreimage_prefix msg, ?_⟩
  unfold messagePreimage Bytes.serBytes
  have hmagic : Bytes.compactSize messageMagic.length ++ messageMagic = 0x18 :: messageMagic := by
    decide
  rw [hmagic]
  have hlen : (0x18 :: messageMagic).length = 25 := rfl
  rw [← hlen, List.drop_left]

theorem messageHash_injective_of_collision_free (m1 m2 : List UInt8)
    (hcr : Sha256.hash256 (messagePreimage m1) = Sha256.hash256 (messagePreimage m2) →
      messagePreimage m1 = messagePreimage m2)
    (heq : messageHash m1 = messageHash m2) :
    m1 = m2 :=
  messagePreimage_injective m1 m2 (hcr heq)

def encodePubKeyBytes (compressed : Bool) (qx qy : Nat) : List UInt8 :=
  if compressed then
    (if qy % 2 == 1 then 0x03 else 0x02) :: Secp256k1.natToBe32 qx
  else
    0x04 :: Secp256k1.natToBe32 qx ++ Secp256k1.natToBe32 qy

def OnCurve : Secp256k1.Point → Prop
  | .inf => True
  | .affine x y =>
    x < Secp256k1.p ∧ y < Secp256k1.p ∧
    (y * y) % Secp256k1.p = ((x * x) % Secp256k1.p * x % Secp256k1.p + 7) % Secp256k1.p

def pointNeg : Secp256k1.Point → Secp256k1.Point
  | .inf => .inf
  | .affine x y => .affine x ((Secp256k1.p - y % Secp256k1.p) % Secp256k1.p)

structure Secp256k1ECGroupLaws : Prop where
  scalarMul_onCurve : ∀ (k : Nat) (P : Secp256k1.Point),
    OnCurve P → OnCurve (Secp256k1.scalarMul k P)
  onCurve_y_ne_zero : ∀ (x y : Nat), OnCurve (.affine x y) → y ≠ 0
  fSqrt_of_sq : ∀ (y : Nat), y < Secp256k1.p →
    ∃ y0, Secp256k1.fSqrt ((y * y) % Secp256k1.p) = some y0 ∧
      y0 < Secp256k1.p ∧ (y0 = y ∨ y0 = (Secp256k1.p - y) % Secp256k1.p)
  sInv_mul_mod : ∀ (a : Nat), 0 < a → a < Secp256k1.n →
    (Secp256k1.sInv a * a) % Secp256k1.n = 1
  scalarMul_neg : ∀ (k : Nat) (P : Secp256k1.Point),
    OnCurve P →
    Secp256k1.scalarMul k (pointNeg P) =
      Secp256k1.scalarMul ((Secp256k1.n - k % Secp256k1.n) % Secp256k1.n) P
  scalarMul_mul : ∀ (a b : Nat) (P : Secp256k1.Point),
    OnCurve P →
    Secp256k1.scalarMul a (Secp256k1.scalarMul b P) =
      Secp256k1.scalarMul ((a * b) % Secp256k1.n) P
  scalarMul_add : ∀ (a b : Nat) (P : Secp256k1.Point),
    OnCurve P →
    Secp256k1.pointAdd (Secp256k1.scalarMul a P) (Secp256k1.scalarMul b P) =
      Secp256k1.scalarMul ((a + b) % Secp256k1.n) P

private theorem onCurve_G : OnCurve Secp256k1.G := by
  unfold OnCurve Secp256k1.G
  decide

private theorem secp256k1_p_lt_2n : Secp256k1.p < 2 * Secp256k1.n := by decide

private theorem secp256k1_p_odd : Secp256k1.p % 2 = 1 := by decide

private theorem secp256k1_n_pos : 0 < Secp256k1.n := by decide

private theorem ecdsa_recovery_from_group_laws (hlaw : Secp256k1ECGroupLaws)
    (sec nonce z rx ry qx qy : Nat)
    (hsecN : sec < Secp256k1.n)
    (hnonce0 : 0 < nonce) (hnonceN : nonce < Secp256k1.n)
    (hR : Secp256k1.scalarMul nonce Secp256k1.G = .affine rx ry)
    (hQ : Secp256k1.scalarMul sec Secp256k1.G = .affine qx qy)
    (hr_ne : rx % Secp256k1.n ≠ 0)
    (hs0_ne : (Secp256k1.sInv nonce * ((rx % Secp256k1.n * sec + z) % Secp256k1.n)) % Secp256k1.n ≠ 0) :
    let r := rx % Secp256k1.n
    let s0 := (Secp256k1.sInv nonce * ((r * sec + z) % Secp256k1.n)) % Secp256k1.n
    let isHigh := s0 > Secp256k1.halfN
    let s := if isHigh then Secp256k1.n - s0 else s0
    let recid :=
      if isHigh then ((if rx ≥ Secp256k1.n then 1 else 0) * 2 + ry % 2) ^^^ 1
      else (if rx ≥ Secp256k1.n then 1 else 0) * 2 + ry % 2
    let x := if recid ≥ 2 then r + Secp256k1.n else r
    x < Secp256k1.p ∧
    ∃ y0,
      Secp256k1.fSqrt (((x * x) % Secp256k1.p * x % Secp256k1.p + 7) % Secp256k1.p) = some y0 ∧
      let y := if (y0 % 2 == 1) == (recid % 2 == 1) then y0 else (Secp256k1.p - y0) % Secp256k1.p
      let rn := Secp256k1.sInv r
      let u1 := (Secp256k1.n - (rn * z) % Secp256k1.n) % Secp256k1.n
      let u2 := (rn * s) % Secp256k1.n
      Secp256k1.pointAdd (Secp256k1.scalarMul u2 (.affine x y)) (Secp256k1.scalarMul u1 Secp256k1.G) =
        .affine qx qy := by
  have hRon : OnCurve (.affine rx ry) := by
    rw [← hR]
    exact hlaw.scalarMul_onCurve nonce Secp256k1.G onCurve_G
  rcases hRon with ⟨hrx_lt_p, hry_lt_p, hcurve⟩
  have hry_ne0 : ry ≠ 0 := hlaw.onCurve_y_ne_zero rx ry ⟨hrx_lt_p, hry_lt_p, hcurve⟩
  let r := rx % Secp256k1.n
  let s0 := (Secp256k1.sInv nonce * ((r * sec + z) % Secp256k1.n)) % Secp256k1.n
  let recid0 := (if rx ≥ Secp256k1.n then 1 else 0) * 2 + ry % 2
  let recid := if s0 > Secp256k1.halfN then recid0 ^^^ 1 else recid0
  let s := if s0 > Secp256k1.halfN then Secp256k1.n - s0 else s0
  let x := if recid ≥ 2 then r + Secp256k1.n else r
  have hp2n := secp256k1_p_lt_2n
  have hpodd := secp256k1_p_odd
  have hn_pos := secp256k1_n_pos
  have hr_lt_n : r < Secp256k1.n := Nat.mod_lt rx hn_pos
  have hr_pos : 0 < r := by omega
  have hs0_lt_n : s0 < Secp256k1.n := Nat.mod_lt _ hn_pos
  have hrec_ge2_iff : recid ≥ 2 ↔ rx ≥ Secp256k1.n := by
    have hbit : ∀ (ov par : Nat), ov < 2 → par < 2 → ∀ (hi : Bool),
        (if hi then (ov * 2 + par) ^^^ 1 else ov * 2 + par) ≥ 2 ↔ ov = 1 := by
      intro ov par hov hpar hi
      have h1 : ov = 0 ∨ ov = 1 := by omega
      have h2 : par = 0 ∨ par = 1 := by omega
      rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;> cases hi <;> decide
    have hov : (if rx ≥ Secp256k1.n then 1 else 0) < 2 := by split <;> omega
    have hpar : ry % 2 < 2 := Nat.mod_lt ry (by omega)
    have hinst := hbit (if rx ≥ Secp256k1.n then 1 else 0) (ry % 2) hov hpar (decide (s0 > Secp256k1.halfN))
    have heq_rec : (if decide (s0 > Secp256k1.halfN) = true then
        ((if rx ≥ Secp256k1.n then 1 else 0) * 2 + ry % 2) ^^^ 1
        else (if rx ≥ Secp256k1.n then 1 else 0) * 2 + ry % 2) = recid := by
      simp only [recid, recid0, decide_eq_true_eq]
    rw [heq_rec] at hinst
    rw [hinst]
    split <;> omega
  have hx_eq_rx : x = rx := by
    dsimp only [x]
    by_cases hge : rx ≥ Secp256k1.n
    · have hrec2 : recid ≥ 2 := hrec_ge2_iff.mpr hge
      simp only [hrec2, ↓reduceIte]
      have hmod : rx % Secp256k1.n = rx - Secp256k1.n := by
        rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)]
      dsimp only [r]
      omega
    · have hrec2 : ¬ (recid ≥ 2) := fun h => hge (hrec_ge2_iff.mp h)
      simp only [hrec2, ↓reduceIte]
      exact Nat.mod_eq_of_lt (by omega)
  have hrec_par : recid % 2 = if s0 > Secp256k1.halfN then 1 - ry % 2 else ry % 2 := by
    have hbit : ∀ (ov par : Nat), ov < 2 → par < 2 → ∀ (hi : Bool),
        (if hi then (ov * 2 + par) ^^^ 1 else ov * 2 + par) % 2 =
          if hi then 1 - par else par := by
      intro ov par hov hpar hi
      have h1 : ov = 0 ∨ ov = 1 := by omega
      have h2 : par = 0 ∨ par = 1 := by omega
      rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;> cases hi <;> decide
    have hov : (if rx ≥ Secp256k1.n then 1 else 0) < 2 := by split <;> omega
    have hpar : ry % 2 < 2 := Nat.mod_lt ry (by omega)
    have hinst := hbit (if rx ≥ Secp256k1.n then 1 else 0) (ry % 2) hov hpar (decide (s0 > Secp256k1.halfN))
    simpa [recid, recid0] using hinst
  refine ⟨by change x < Secp256k1.p; rw [hx_eq_rx]; exact hrx_lt_p, ?_⟩
  obtain ⟨y0, hsqrt0, hy0_lt_p, hy0_cases⟩ := hlaw.fSqrt_of_sq ry hry_lt_p
  refine ⟨y0, ?_, ?_⟩
  · change Secp256k1.fSqrt (((x * x) % Secp256k1.p * x % Secp256k1.p + 7) % Secp256k1.p) = some y0
    rw [hx_eq_rx, ← hcurve]
    exact hsqrt0
  · let y := if (y0 % 2 == 1) == (recid % 2 == 1) then y0 else (Secp256k1.p - y0) % Secp256k1.p
    have hsub_ry : (Secp256k1.p - ry) % Secp256k1.p = Secp256k1.p - ry :=
      Nat.mod_eq_of_lt (by omega)
    have hsub_par : (Secp256k1.p - ry) % 2 = 1 - ry % 2 := by omega
    have hsub_inv : (Secp256k1.p - (Secp256k1.p - ry)) % Secp256k1.p = ry := by
      rw [Nat.sub_sub_self (by omega)]
      exact Nat.mod_eq_of_lt hry_lt_p
    have hy_eq : y = if s0 > Secp256k1.halfN then (Secp256k1.p - ry) % Secp256k1.p else ry := by
      dsimp only [y]
      rcases hy0_cases with hy0_eq | hy0_neg
      · rw [hy0_eq]
        by_cases hhi : s0 > Secp256k1.halfN
        · have hrp : recid % 2 = 1 - ry % 2 := by rw [hrec_par]; simp only [hhi, ↓reduceIte]
          have hneq : ((ry % 2 == 1) == (recid % 2 == 1)) = false := by
            rw [hrp]
            have : ry % 2 = 0 ∨ ry % 2 = 1 := by omega
            rcases this with h0 | h0 <;> simp [h0]
          simp [hhi, hneq]
        · have hrp : recid % 2 = ry % 2 := by rw [hrec_par]; simp only [hhi, ↓reduceIte]
          simp [hhi, hrp]
      · rw [hy0_neg, hsub_ry]
        by_cases hhi : s0 > Secp256k1.halfN
        · have hrp : recid % 2 = 1 - ry % 2 := by rw [hrec_par]; simp only [hhi, ↓reduceIte]
          simp [hhi, hsub_par, hrp]
        · have hrp : recid % 2 = ry % 2 := by rw [hrec_par]; simp only [hhi, ↓reduceIte]
          have hneq : (((Secp256k1.p - ry) % 2 == 1) == (recid % 2 == 1)) = false := by
            rw [hsub_par, hrp]
            have : ry % 2 = 0 ∨ ry % 2 = 1 := by omega
            rcases this with h0 | h0 <;> simp [h0]
          simp [hhi, hneq, hsub_inv]
    have hR_rec : Secp256k1.Point.affine x y =
        if s0 > Secp256k1.halfN then pointNeg (Secp256k1.scalarMul nonce Secp256k1.G)
        else Secp256k1.scalarMul nonce Secp256k1.G := by
      rw [hx_eq_rx, hy_eq, hR]
      by_cases hhi : s0 > Secp256k1.halfN
      · simp only [hhi, ↓reduceIte, pointNeg, Nat.mod_eq_of_lt hry_lt_p]
      · simp only [hhi, ↓reduceIte]
    let rn := Secp256k1.sInv r
    let u1 := (Secp256k1.n - (rn * z) % Secp256k1.n) % Secp256k1.n
    let u2 := (rn * s) % Secp256k1.n
    have hcoeff_s0 : ((rn * s0 % Secp256k1.n) * nonce) % Secp256k1.n =
        (sec + rn * z) % Secp256k1.n := by
      have hinv_k : (Secp256k1.sInv nonce * nonce) % Secp256k1.n = 1 :=
        hlaw.sInv_mul_mod nonce hnonce0 hnonceN
      have hinv_r : (rn * r) % Secp256k1.n = 1 :=
        hlaw.sInv_mul_mod r hr_pos hr_lt_n
      calc ((rn * s0 % Secp256k1.n) * nonce) % Secp256k1.n
          = (rn * (Secp256k1.sInv nonce * ((r * sec + z) % Secp256k1.n) % Secp256k1.n) * nonce) % Secp256k1.n := by
            rw [Nat.mod_mul_mod]
        _ = (rn * (Secp256k1.sInv nonce * (r * sec + z)) * nonce) % Secp256k1.n := by
            simp only [Nat.mul_mod, Nat.mod_mod]
        _ = ((Secp256k1.sInv nonce * nonce) * (rn * (r * sec + z))) % Secp256k1.n := by
            congr 1; ac_rfl
        _ = ((Secp256k1.sInv nonce * nonce) % Secp256k1.n * (rn * (r * sec + z))) % Secp256k1.n := by
            rw [Nat.mod_mul_mod]
        _ = (rn * (r * sec + z)) % Secp256k1.n := by
            rw [hinv_k, Nat.one_mul]
        _ = ((rn * r) * sec + rn * z) % Secp256k1.n := by
            rw [Nat.mul_add, ← Nat.mul_assoc]
        _ = ((rn * r) % Secp256k1.n * sec + rn * z) % Secp256k1.n := by
            simp only [Nat.add_mod, Nat.mul_mod, Nat.mod_mod]
        _ = (sec + rn * z) % Secp256k1.n := by
            rw [hinv_r, Nat.one_mul]
    have hmul_u2R : Secp256k1.scalarMul u2 (.affine x y) =
        Secp256k1.scalarMul ((sec + rn * z) % Secp256k1.n) Secp256k1.G := by
      rw [hR_rec]
      by_cases hhi : s0 > Secp256k1.halfN
      · simp only [hhi, ↓reduceIte]
        have hs_eq : s = Secp256k1.n - s0 := by simp [s, hhi]
        have hRon' : OnCurve (Secp256k1.scalarMul nonce Secp256k1.G) :=
          hlaw.scalarMul_onCurve nonce Secp256k1.G onCurve_G
        rw [hlaw.scalarMul_neg u2 _ hRon', hlaw.scalarMul_mul _ nonce Secp256k1.G onCurve_G]
        have hneg_u2 : (Secp256k1.n - u2 % Secp256k1.n) % Secp256k1.n = (rn * s0) % Secp256k1.n := by
          have hu2_mod : u2 % Secp256k1.n = (rn * (Secp256k1.n - s0)) % Secp256k1.n := by
            dsimp only [u2]; rw [hs_eq, Nat.mod_mod]
          rw [hu2_mod]
          have hsum_zero : ((rn * (Secp256k1.n - s0)) % Secp256k1.n + (rn * s0) % Secp256k1.n) % Secp256k1.n = 0 := by
            rw [← Nat.add_mod, ← Nat.mul_add, Nat.sub_add_cancel (by omega), Nat.mul_mod_left]
          have ha_lt : (rn * (Secp256k1.n - s0)) % Secp256k1.n < Secp256k1.n := Nat.mod_lt _ hn_pos
          have hb_lt : (rn * s0) % Secp256k1.n < Secp256k1.n := Nat.mod_lt _ hn_pos
          by_cases ha0 : (rn * (Secp256k1.n - s0)) % Secp256k1.n = 0
          · rw [ha0, Nat.sub_zero, Nat.mod_self]
            rw [ha0, Nat.zero_add, Nat.mod_eq_of_lt hb_lt] at hsum_zero
            exact hsum_zero.symm
          · have hsum_eq : (rn * (Secp256k1.n - s0)) % Secp256k1.n + (rn * s0) % Secp256k1.n = Secp256k1.n := by
              have hlt2n : (rn * (Secp256k1.n - s0)) % Secp256k1.n + (rn * s0) % Secp256k1.n < 2 * Secp256k1.n := by omega
              have hge_n : (rn * (Secp256k1.n - s0)) % Secp256k1.n + (rn * s0) % Secp256k1.n ≥ Secp256k1.n := by
                cases Nat.lt_or_ge ((rn * (Secp256k1.n - s0)) % Secp256k1.n + (rn * s0) % Secp256k1.n) Secp256k1.n with
                | inl hlt => rw [Nat.mod_eq_of_lt hlt] at hsum_zero; omega
                | inr hge => exact hge
              rw [Nat.mod_eq_sub_mod hge_n, Nat.mod_eq_of_lt (by omega)] at hsum_zero
              omega
            rw [Nat.mod_eq_of_lt (by omega)]
            omega
        rw [hneg_u2, hcoeff_s0]
      · simp only [hhi, ↓reduceIte]
        have hs_eq : s = s0 := by simp [s, hhi]
        rw [hlaw.scalarMul_mul u2 nonce Secp256k1.G onCurve_G]
        have hu2_eq : u2 = (rn * s0) % Secp256k1.n := by dsimp only [u2]; rw [hs_eq]
        rw [hu2_eq, hcoeff_s0]
    have hsum_sec : (((sec + rn * z) % Secp256k1.n) + u1) % Secp256k1.n = sec := by
      have hlt_rz : (rn * z) % Secp256k1.n < Secp256k1.n := Nat.mod_lt _ hn_pos
      calc (((sec + rn * z) % Secp256k1.n) + u1) % Secp256k1.n
          = (sec + rn * z + (Secp256k1.n - (rn * z) % Secp256k1.n)) % Secp256k1.n := by
            dsimp only [u1]
            rw [Nat.mod_add_mod, Nat.add_mod_mod]
        _ = (sec + ((rn * z) % Secp256k1.n + (Secp256k1.n - (rn * z) % Secp256k1.n))) % Secp256k1.n := by
            rw [Nat.add_assoc]
            conv => lhs; rw [Nat.add_mod, Nat.add_mod (rn * z)]
            conv => rhs; rw [Nat.add_mod, Nat.add_mod ((rn * z) % Secp256k1.n), Nat.mod_mod]
        _ = (sec + Secp256k1.n) % Secp256k1.n := by
            rw [Nat.add_sub_of_le (by omega)]
        _ = sec % Secp256k1.n := Nat.add_mod_right sec Secp256k1.n
        _ = sec := Nat.mod_eq_of_lt hsecN
    change Secp256k1.pointAdd (Secp256k1.scalarMul u2 (.affine x y)) (Secp256k1.scalarMul u1 Secp256k1.G) = .affine qx qy
    rw [hmul_u2R, hlaw.scalarMul_add _ u1 Secp256k1.G onCurve_G, hsum_sec, hQ]

private theorem beNat_natToBe32_prefix (x : Nat) :
    ∀ k, k ≤ 32 →
      Secp256k1.beNat ((List.range k).map fun i => UInt8.ofNat ((x / 2 ^ (8 * (31 - i))) % 256)) =
        (x / 2 ^ (8 * (32 - k))) % 2 ^ (8 * k) := by
  intro k
  induction k with
  | zero =>
    intro _
    simp [Secp256k1.beNat, Nat.mod_one]
  | succ k ih =>
    intro hk
    rw [List.range_succ, List.map_append, List.map_singleton]
    unfold Secp256k1.beNat
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
    have hprev :
        List.foldl (fun acc (b : UInt8) => acc * 256 + b.toNat) 0
          ((List.range k).map fun i => UInt8.ofNat ((x / 2 ^ (8 * (31 - i))) % 256)) =
        (x / 2 ^ (8 * (32 - k))) % 2 ^ (8 * k) := ih (by omega)
    rw [hprev]
    have hmod_byte : (UInt8.ofNat ((x / 2 ^ (8 * (31 - k))) % 256)).toNat =
        (x / 2 ^ (8 * (31 - k))) % 256 := by
      simp [UInt8.toNat_ofNat']
    rw [hmod_byte]
    have hshift : 2 ^ (8 * (32 - k)) = 2 ^ (8 * (31 - k)) * 256 := by
      have hexp : 8 * (32 - k) = 8 * (31 - k) + 8 := by omega
      rw [hexp, Nat.pow_add]
    have hpow : 2 ^ (8 * (k + 1)) = 2 ^ (8 * k) * 256 := by
      have hexp : 8 * (k + 1) = 8 * k + 8 := by omega
      rw [hexp, Nat.pow_add]
    have hdiv : x / 2 ^ (8 * (32 - k)) = (x / 2 ^ (8 * (31 - k))) / 256 := by
      rw [hshift, Nat.div_div_eq_div_mul]
    have h32 : 32 - (k + 1) = 31 - k := by omega
    rw [hdiv, h32, hpow]
    have haux : ∀ q M : Nat, 0 < M → (q / 256 % M) * 256 + q % 256 = q % (M * 256) := by
      intro q M hM
      have hdm1 := Nat.div_add_mod q 256
      have hdm2 := Nat.div_add_mod (q / 256) M
      have hlt : (q / 256 % M) * 256 + q % 256 < M * 256 := by
        have hlt1 : q / 256 % M < M := Nat.mod_lt _ hM
        have hlt2 : q % 256 < 256 := Nat.mod_lt _ (by omega)
        have hmul : (q / 256 % M + 1) * 256 ≤ M * 256 := Nat.mul_le_mul_right 256 hlt1
        omega
      have hq : q = M * 256 * (q / 256 / M) + ((q / 256 % M) * 256 + q % 256) := by
        calc q = 256 * (q / 256) + q % 256 := hdm1.symm
          _ = 256 * (M * (q / 256 / M) + q / 256 % M) + q % 256 := by rw [hdm2]
          _ = M * 256 * (q / 256 / M) + ((q / 256 % M) * 256 + q % 256) := by
            rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm 256 M, Nat.mul_comm 256 (q / 256 % M),
                Nat.add_assoc]
      conv => rhs; rw [hq, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
    exact haux (x / 2 ^ (8 * (31 - k))) (2 ^ (8 * k)) (Nat.pow_pos (by omega))

private theorem beNat_natToBe32 (x : Nat) (hx : x < 2 ^ 256) :
    Secp256k1.beNat (Secp256k1.natToBe32 x) = x := by
  unfold Secp256k1.natToBe32
  rw [beNat_natToBe32_prefix x 32 (Nat.le_refl 32)]
  simp only [Nat.sub_self, Nat.mul_zero, Nat.pow_zero, Nat.div_one]
  exact Nat.mod_eq_of_lt hx

private theorem header_unpack (recid : Nat) (hrec : recid < 4) (compressed : Bool) :
    let hdr := UInt8.ofNat (27 + recid + (if compressed then 4 else 0))
    ((hdr - 27) &&& 3).toNat = recid ∧
    (((hdr - 27) &&& 4) != 0) = compressed := by
  have : ∀ (k : Fin 4) (c : Bool),
      let hdr := UInt8.ofNat (27 + k.val + (if c then 4 else 0))
      ((hdr - 27) &&& 3).toNat = k.val ∧
      (((hdr - 27) &&& 4) != 0) = c := by decide
  exact this ⟨recid, hrec⟩ compressed

private theorem secp256k1_n_lt_pow256 : Secp256k1.n < 2 ^ 256 := by decide

theorem trySignWithNonce_low_s_and_fields (seckey msgMod nonce : Nat) (compressed : Bool)
    (sb : List UInt8)
    (h : trySignWithNonce seckey msgMod (if compressed then 1 else 0) nonce = some sb) :
    let hdr := sb.getD 0 0
    let r := Secp256k1.beNat ((sb.drop 1).take 32)
    let s := Secp256k1.beNat (sb.drop 33)
    sb.length = 65 ∧
    (((hdr - 27) &&& 4) != 0) = compressed ∧
    0 < r ∧ r < Secp256k1.n ∧
    0 < s ∧ s ≤ Secp256k1.halfN := by
  unfold trySignWithNonce at h
  split at h
  · cases h
  · split at h
    · cases h
    · rename_i rx ry _
      dsimp only at h
      split at h
      · cases h
      · rename_i hne0
        cases h
        let r := rx % Secp256k1.n
        let s0 := (Secp256k1.sInv nonce * ((r * seckey + msgMod) % Secp256k1.n)) % Secp256k1.n
        have hr_ne : r ≠ 0 := by
          intro hr0; apply hne0; simp [r, hr0]
        have hs0_ne : s0 ≠ 0 := by
          intro hs0; apply hne0; simp [s0, r, hs0]
        have hn_pos : 0 < Secp256k1.n := by decide
        have hr_lt : r < Secp256k1.n := Nat.mod_lt rx hn_pos
        have hs0_lt : s0 < Secp256k1.n := Nat.mod_lt _ hn_pos
        have hr_lt256 : r < 2 ^ 256 := Nat.lt_trans hr_lt secp256k1_n_lt_pow256
        let s := if s0 > Secp256k1.halfN then Secp256k1.n - s0 else s0
        have hs_pos : 0 < s := by
          dsimp only [s]
          split <;> omega
        have hs_le_half : s ≤ Secp256k1.halfN := by
          dsimp only [s]
          have hhalf : Secp256k1.n = 2 * Secp256k1.halfN + 1 := by decide
          split <;> omega
        have hs_lt_n : s < Secp256k1.n := by
          have hhalf_lt : Secp256k1.halfN < Secp256k1.n := by decide
          omega
        have hs_lt256 : s < 2 ^ 256 := Nat.lt_trans hs_lt_n secp256k1_n_lt_pow256
        let recid0 := (if rx ≥ Secp256k1.n then 1 else 0) * 2 + ry % 2
        let recid := if s0 > Secp256k1.halfN then recid0 ^^^ 1 else recid0
        have hr0_lt : recid0 < 4 := by dsimp only [recid0]; split <;> omega
        have hrec_lt : recid < 4 := by
          dsimp only [recid]
          split
          · have hk : recid0 = 0 ∨ recid0 = 1 ∨ recid0 = 2 ∨ recid0 = 3 := by omega
            rcases hk with h0 | h0 | h0 | h0 <;> rw [h0] <;> decide
          · exact hr0_lt
        have hcomp_eq : (if ((if compressed then 1 else 0) != 0) then 4 else 0) =
            (if compressed then 4 else 0) := by cases compressed <;> rfl
        let hdr := UInt8.ofNat (27 + recid + (if ((if compressed then 1 else 0) != 0) then 4 else 0))
        have hr_slice : ((hdr :: Secp256k1.natToBe32 r ++ Secp256k1.natToBe32 s).drop 1).take 32 =
            Secp256k1.natToBe32 r := by
          simp [List.take_left', Secp256k1.natToBe32_length]
        have hs_slice : (hdr :: Secp256k1.natToBe32 r ++ Secp256k1.natToBe32 s).drop 33 =
            Secp256k1.natToBe32 s := by
          simp only [List.cons_append]
          change (Secp256k1.natToBe32 r ++ Secp256k1.natToBe32 s).drop 32 = Secp256k1.natToBe32 s
          rw [← Secp256k1.natToBe32_length r, List.drop_left]
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
        · simp [Secp256k1.natToBe32_length]
        · change (((hdr :: Secp256k1.natToBe32 r ++ Secp256k1.natToBe32 s).getD 0 0 - 27) &&& 4 != 0) = compressed
          simp only [List.cons_append, List.getD_cons_zero, hdr, hcomp_eq]
          exact (header_unpack recid hrec_lt compressed).2
        · change 0 < Secp256k1.beNat (((hdr :: Secp256k1.natToBe32 r ++ Secp256k1.natToBe32 s).drop 1).take 32)
          rw [hr_slice, beNat_natToBe32 r hr_lt256]; omega
        · change Secp256k1.beNat (((hdr :: Secp256k1.natToBe32 r ++ Secp256k1.natToBe32 s).drop 1).take 32) < Secp256k1.n
          rw [hr_slice, beNat_natToBe32 r hr_lt256]; exact hr_lt
        · change 0 < Secp256k1.beNat ((hdr :: Secp256k1.natToBe32 r ++ Secp256k1.natToBe32 s).drop 33)
          rw [hs_slice, beNat_natToBe32 s hs_lt256]; exact hs_pos
        · change Secp256k1.beNat ((hdr :: Secp256k1.natToBe32 r ++ Secp256k1.natToBe32 s).drop 33) ≤ Secp256k1.halfN
          rw [hs_slice, beNat_natToBe32 s hs_lt256]; exact hs_le_half

private theorem signCompactLoop_low_s_and_fields (seckey msgMod : Nat) (compressed : Bool)
    (k v : List UInt8) (retry : Bool) (fuel : Nat) (sb : List UInt8)
    (h : signCompactLoop seckey msgMod (if compressed then 1 else 0) k v retry fuel = some sb) :
    let hdr := sb.getD 0 0
    let r := Secp256k1.beNat ((sb.drop 1).take 32)
    let s := Secp256k1.beNat (sb.drop 33)
    sb.length = 65 ∧
    (((hdr - 27) &&& 4) != 0) = compressed ∧
    0 < r ∧ r < Secp256k1.n ∧
    0 < s ∧ s ≤ Secp256k1.halfN := by
  induction fuel generalizing k v retry with
  | zero => cases h
  | succ fuel ih =>
    unfold signCompactLoop at h
    dsimp only at h
    cases ht : trySignWithNonce seckey msgMod (if compressed then 1 else 0)
        (Secp256k1.beNat (rfc6979Step k v retry).2) with
    | some sb' =>
      rw [ht] at h
      cases h
      exact trySignWithNonce_low_s_and_fields seckey msgMod _ compressed sb ht
    | none =>
      rw [ht] at h
      exact ih _ _ true h

theorem messageSign_low_s (privkey32 msg sig : List UInt8) (compressed : Bool)
    (h : messageSign privkey32 compressed msg = some sig) :
    ∃ sb,
      decodeBase64 sig = some sb ∧
      sb.length = 65 ∧
      (((sb.getD 0 0 - 27) &&& 4) != 0) = compressed ∧
      0 < Secp256k1.beNat ((sb.drop 1).take 32) ∧
      Secp256k1.beNat ((sb.drop 1).take 32) < Secp256k1.n ∧
      0 < Secp256k1.beNat (sb.drop 33) ∧
      Secp256k1.beNat (sb.drop 33) ≤ Secp256k1.halfN := by
  unfold messageSign at h
  cases hs : signCompact privkey32 compressed (messageHash msg) with
  | none => rw [hs] at h; cases h
  | some sb =>
    rw [hs] at h
    cases h
    unfold signCompact at hs
    split at hs
    · cases hs
    · dsimp only at hs
      split at hs
      · cases hs
      · have hf := signCompactLoop_low_s_and_fields _ _ compressed _ _ _ _ sb hs
        exact ⟨sb, decodeBase64_encodeBase64 sb, hf⟩

theorem messageSign_bad_privkey_len (privkey32 msg : List UInt8) (compressed : Bool)
    (hlen : privkey32.length ≠ 32) :
    messageSign privkey32 compressed msg = none := by
  have hne : (privkey32.length != 32) = true := by simp [bne, hlen]
  simp [messageSign, signCompact, hne]

theorem messageSign_invalid_seckey (privkey32 msg : List UInt8) (compressed : Bool)
    (hbad : Secp256k1.beNat privkey32 = 0 ∨ Secp256k1.beNat privkey32 ≥ Secp256k1.n) :
    messageSign privkey32 compressed msg = none := by
  have hsc : signCompact privkey32 compressed (messageHash msg) = none := by
    unfold signCompact
    split
    · rfl
    · rcases hbad with h0 | hge
      · simp [h0]
      · have hc : decide (Secp256k1.beNat privkey32 ≥ Secp256k1.n) = true := decide_eq_true hge
        simp [hc]
  simp [messageSign, hsc]

theorem trySignWithNonce_recovers_under_law
    (hlaw : Secp256k1ECGroupLaws)
    (sec nonce qx qy : Nat) (hash32 sb : List UInt8) (compressed : Bool)
    (hsec0 : 0 < sec) (hsecN : sec < Secp256k1.n)
    (hpub : Secp256k1.scalarMul sec Secp256k1.G = .affine qx qy)
    (hsign : trySignWithNonce sec (Secp256k1.beNat hash32 % Secp256k1.n) (if compressed then 1 else 0) nonce = some sb) :
    recoverCompact hash32 sb = some (encodePubKeyBytes compressed qx qy) := by
  unfold trySignWithNonce at hsign
  split at hsign
  · cases hsign
  · rename_i hnonce_ok
    have hnonce0 : 0 < nonce := by
      cases nonce with
      | zero => simp at hnonce_ok
      | succ _ => omega
    have hnonceN : nonce < Secp256k1.n := by
      cases Nat.lt_or_ge nonce Secp256k1.n with
      | inl hlt => exact hlt
      | inr hge =>
        exfalso
        have h1 : decide (nonce ≥ Secp256k1.n) = true := decide_eq_true hge
        simp [h1] at hnonce_ok
    cases hsm : Secp256k1.scalarMul nonce Secp256k1.G with
    | inf => simp [hsm] at hsign
    | affine rx ry =>
      simp only [hsm] at hsign
      split at hsign
      · cases hsign
      · rename_i hne0
        cases hsign
        let z := Secp256k1.beNat hash32 % Secp256k1.n
        let r := rx % Secp256k1.n
        let s0 := (Secp256k1.sInv nonce * ((r * sec + z) % Secp256k1.n)) % Secp256k1.n
        have hr_ne : r ≠ 0 := by
          intro hr0; apply hne0
          have h1 : (rx % Secp256k1.n == 0) = true := beq_iff_eq.mpr hr0
          simp only [h1, Bool.true_or]
        have hs0_ne : s0 ≠ 0 := by
          intro hs0; apply hne0
          have h1 : (Secp256k1.sInv nonce * ((rx % Secp256k1.n * sec + Secp256k1.beNat hash32 % Secp256k1.n) % Secp256k1.n) % Secp256k1.n == 0) = true :=
            beq_iff_eq.mpr hs0
          simp only [h1, Bool.or_true]
        let s := if s0 > Secp256k1.halfN then Secp256k1.n - s0 else s0
        let recid0 := (if rx ≥ Secp256k1.n then 1 else 0) * 2 + ry % 2
        let recid := if s0 > Secp256k1.halfN then recid0 ^^^ 1 else recid0
        have hlaw_inst := ecdsa_recovery_from_group_laws hlaw sec nonce z rx ry qx qy hsecN hnonce0 hnonceN hsm hpub hr_ne hs0_ne
        rcases hlaw_inst with ⟨hx_lt_p, y0, hsqrt, hpt⟩
        have hx_lt_p' : (if recid ≥ 2 then r + Secp256k1.n else r) < Secp256k1.p := hx_lt_p
        have hsqrt' :
            Secp256k1.fSqrt
              ((((if recid ≥ 2 then r + Secp256k1.n else r) *
                  (if recid ≥ 2 then r + Secp256k1.n else r)) % Secp256k1.p *
                (if recid ≥ 2 then r + Secp256k1.n else r) % Secp256k1.p + 7) % Secp256k1.p) =
            some y0 := hsqrt
        have hpt' :
            Secp256k1.pointAdd
              (Secp256k1.scalarMul (Secp256k1.sInv r * s % Secp256k1.n)
                (.affine (if recid ≥ 2 then r + Secp256k1.n else r)
                  (if (y0 % 2 == 1) == (recid % 2 == 1) then y0 else (Secp256k1.p - y0) % Secp256k1.p)))
              (Secp256k1.scalarMul
                ((Secp256k1.n - Secp256k1.sInv r * (Secp256k1.beNat hash32 % Secp256k1.n) % Secp256k1.n) % Secp256k1.n)
                Secp256k1.G) =
            .affine qx qy := hpt
        have hrec0_lt : recid0 < 4 := by dsimp only [recid0]; split <;> omega
        have hrec_lt : recid < 4 := by
          dsimp only [recid]
          split
          · have hk : recid0 = 0 ∨ recid0 = 1 ∨ recid0 = 2 ∨ recid0 = 3 := by omega
            rcases hk with h0 | h0 | h0 | h0 <;> rw [h0] <;> decide
          · exact hrec0_lt
        have hcomp_eq : (if ((if compressed then 1 else 0) != 0) then 4 else 0) =
            (if compressed then 4 else 0) := by cases compressed <;> rfl
        have hhdr := header_unpack recid hrec_lt compressed
        have hn_pos : 0 < Secp256k1.n := by decide
        have hr_lt : r < Secp256k1.n := Nat.mod_lt rx hn_pos
        have hs0_lt : s0 < Secp256k1.n := Nat.mod_lt _ hn_pos
        have hs_pos : 0 < s := by dsimp only [s]; split <;> omega
        have hs_lt : s < Secp256k1.n := by dsimp only [s]; split <;> omega
        have hr_lt256 : r < 2 ^ 256 := Nat.lt_trans hr_lt secp256k1_n_lt_pow256
        have hs_lt256 : s < 2 ^ 256 := Nat.lt_trans hs_lt secp256k1_n_lt_pow256
        let hdr := UInt8.ofNat (27 + recid + (if compressed then 4 else 0))
        have hhdr1 : ((hdr - 27) &&& 3).toNat = recid := hhdr.1
        have hhdr2 : (((hdr - 27) &&& 4) != 0) = compressed := hhdr.2
        have hsb_eq :
            UInt8.ofNat (27 + recid + (if ((if compressed then 1 else 0) != 0) then 4 else 0)) ::
              Secp256k1.natToBe32 r ++ Secp256k1.natToBe32 s =
            hdr :: (Secp256k1.natToBe32 r ++ Secp256k1.natToBe32 s) := by
          rw [hcomp_eq]
          rfl
        change recoverCompact hash32
          (UInt8.ofNat (27 + recid + (if ((if compressed then 1 else 0) != 0) then 4 else 0)) ::
            Secp256k1.natToBe32 r ++ Secp256k1.natToBe32 s) = some (encodePubKeyBytes compressed qx qy)
        rw [hsb_eq]
        unfold recoverCompact
        have hlen65 : (hdr :: (Secp256k1.natToBe32 r ++ Secp256k1.natToBe32 s)).length = 65 := by
          simp [Secp256k1.natToBe32_length]
        have hr_ext : ((hdr :: (Secp256k1.natToBe32 r ++ Secp256k1.natToBe32 s)).drop 1).take 32 =
            Secp256k1.natToBe32 r := by
          simp [List.take_left', Secp256k1.natToBe32_length]
        have hs_ext : (hdr :: (Secp256k1.natToBe32 r ++ Secp256k1.natToBe32 s)).drop 33 =
            Secp256k1.natToBe32 s := by
          change (Secp256k1.natToBe32 r ++ Secp256k1.natToBe32 s).drop 32 = Secp256k1.natToBe32 s
          rw [← Secp256k1.natToBe32_length r, List.drop_left]
        have hgood_rs : (r == 0 || decide (r ≥ Secp256k1.n) || s == 0 || decide (s ≥ Secp256k1.n)) = false := by
          have h1 : (r == 0) = false := beq_false_of_ne hr_ne
          have h2 : decide (r ≥ Secp256k1.n) = false := decide_eq_false (by omega)
          have h3 : (s == 0) = false := beq_false_of_ne (by omega)
          have h4 : decide (s ≥ Secp256k1.n) = false := decide_eq_false (by omega)
          simp [h1, h2, h3, h4]
        have hx_not_ge : ¬ ((if recid ≥ 2 then r + Secp256k1.n else r) ≥ Secp256k1.p) := by omega
        simp only [hlen65, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
          List.getD_cons_zero, hhdr1, hhdr2, hr_ext, hs_ext,
          beNat_natToBe32 r hr_lt256, beNat_natToBe32 s hs_lt256, hgood_rs, hx_not_ge, hsqrt', hpt']
        unfold encodePubKeyBytes
        cases compressed <;> rfl

private theorem signCompactLoop_recovers_under_law
    (hlaw : Secp256k1ECGroupLaws)
    (sec qx qy : Nat) (hash32 : List UInt8) (compressed : Bool)
    (k v : List UInt8) (retry : Bool) (fuel : Nat) (sb : List UInt8)
    (hsec0 : 0 < sec) (hsecN : sec < Secp256k1.n)
    (hpub : Secp256k1.scalarMul sec Secp256k1.G = .affine qx qy)
    (hsign : signCompactLoop sec (Secp256k1.beNat hash32 % Secp256k1.n)
      (if compressed then 1 else 0) k v retry fuel = some sb) :
    recoverCompact hash32 sb = some (encodePubKeyBytes compressed qx qy) := by
  induction fuel generalizing k v retry with
  | zero => cases hsign
  | succ fuel ih =>
    unfold signCompactLoop at hsign
    dsimp only at hsign
    cases ht : trySignWithNonce sec (Secp256k1.beNat hash32 % Secp256k1.n)
        (if compressed then 1 else 0) (Secp256k1.beNat (rfc6979Step k v retry).2) with
    | some sb' =>
      rw [ht] at hsign
      cases hsign
      exact trySignWithNonce_recovers_under_law hlaw sec _ qx qy hash32 sb compressed hsec0 hsecN hpub ht
    | none =>
      rw [ht] at hsign
      exact ih _ _ true hsign

theorem signCompact_recovers_under_law
    (hlaw : Secp256k1ECGroupLaws)
    (privkey32 hash32 sb : List UInt8) (compressed : Bool) (maxTries qx qy : Nat)
    (hpub : Secp256k1.scalarMul (Secp256k1.beNat privkey32) Secp256k1.G = .affine qx qy)
    (hsign : signCompact privkey32 compressed hash32 maxTries = some sb) :
    recoverCompact hash32 sb = some (encodePubKeyBytes compressed qx qy) := by
  unfold signCompact at hsign
  split at hsign
  · cases hsign
  · dsimp only at hsign
    split at hsign
    · cases hsign
    · rename_i _ hsec_ok
      have hsec0 : 0 < Secp256k1.beNat privkey32 := by
        cases h : Secp256k1.beNat privkey32 with
        | zero => simp [h] at hsec_ok
        | succ _ => omega
      have hsecN : Secp256k1.beNat privkey32 < Secp256k1.n := by
        cases Nat.lt_or_ge (Secp256k1.beNat privkey32) Secp256k1.n with
        | inl hlt => exact hlt
        | inr hge =>
          exfalso
          have h1 : decide (Secp256k1.beNat privkey32 ≥ Secp256k1.n) = true := decide_eq_true hge
          simp [h1] at hsec_ok
      exact signCompactLoop_recovers_under_law hlaw (Secp256k1.beNat privkey32) qx qy hash32
        compressed _ _ false maxTries sb hsec0 hsecN hpub hsign

theorem messageSign_verify_roundtrip
    (hlaw : Secp256k1ECGroupLaws)
    (privkey32 msg sig : List UInt8) (compressed : Bool) (qx qy : Nat)
    (hpub : Secp256k1.scalarMul (Secp256k1.beNat privkey32) Secp256k1.G = .affine qx qy)
    (hsign : messageSign privkey32 compressed msg = some sig) :
    messageVerify (encodeP2PKH (Sha256.hash160 (encodePubKeyBytes compressed qx qy))) sig msg = .OK := by
  unfold messageSign at hsign
  cases hs : signCompact privkey32 compressed (messageHash msg) with
  | none => rw [hs] at hsign; cases hsign
  | some sb =>
    rw [hs] at hsign
    cases hsign
    have hrec := signCompact_recovers_under_law hlaw privkey32 (messageHash msg) sb compressed 16 qx qy hpub hs
    exact messageVerify_of_recover msg sb (encodePubKeyBytes compressed qx qy) hrec

end StrEncodings
