import NetSer.Types
import NetSer.NetAddr
import ConsensusSer.CompactSize
import ConsensusSer.TxSer

namespace NetSer

open Bytes
open Common.CompactSize (readBytes)
open ConsensusSer (writeCompactSize readCompactSize readUInt32LE readUInt64LE
  readBytes_append readBytes_some readUInt32LE_le32bytes readUInt64LE_le64bytes
  compactSize_roundtrip compactSize_canonical)

/-! ### 1. Big-endian 16-bit port serialization (`be16bytes` / `readUInt16BE`) -/

theorem be16bytes_length (p : UInt16) : (be16bytes p).length = 2 := rfl

theorem readUInt16BE_be16bytes (p : UInt16) (rest : List UInt8) :
    readUInt16BE (be16bytes p ++ rest) = some (p, rest) := by
  simp only [be16bytes, List.cons_append, List.nil_append, readUInt16BE, Option.some.injEq,
    Prod.mk.injEq, and_true]
  apply UInt16.toNat_inj.mp
  have hp := p.toNat_lt
  have hshift : ((p >>> 8).toUInt8.toUInt16 <<< 8).toNat = (p.toNat / 256) * 256 := by
    simp only [UInt16.toNat_shiftLeft, UInt8.toNat_toUInt16, UInt16.toNat_toUInt8,
      UInt16.toNat_shiftRight, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq,
      show (8 : UInt16).toNat % 16 = 8 from rfl]
    omega
  have hlo : p.toUInt8.toUInt16.toNat = p.toNat % 256 := by
    simp only [UInt8.toNat_toUInt16, UInt16.toNat_toUInt8]
  rw [UInt16.toNat_or, hshift, hlo, Nat.or_comm]
  have hor := Bytes.or_shift_eq_add (p.toNat % 256) (p.toNat / 256) 8 (by omega)
  simp only [Nat.reducePow] at hor
  rw [hor]
  omega

theorem readUInt16BE_some {bs rest : List UInt8} {p : UInt16}
    (h : readUInt16BE bs = some (p, rest)) :
    bs = be16bytes p ++ rest := by
  match bs with
  | [] | [_] => simp [readUInt16BE] at h
  | b0 :: b1 :: rest' =>
    simp only [readUInt16BE, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨hp, hrest⟩
    subst hrest
    have h0 := b0.toNat_lt
    have h1 := b1.toNat_lt
    have hpNat : p.toNat = b0.toNat * 256 + b1.toNat := by
      rw [← hp, UInt16.toNat_or]
      have hhi : (b0.toUInt16 <<< 8).toNat = b0.toNat * 256 := by
        simp only [UInt16.toNat_shiftLeft, UInt8.toNat_toUInt16, Nat.shiftLeft_eq,
          show (8 : UInt16).toNat % 16 = 8 from rfl]
        omega
      rw [hhi, UInt8.toNat_toUInt16, Nat.or_comm]
      have hor := Bytes.or_shift_eq_add b1.toNat b0.toNat 8 (by omega)
      simp only [Nat.reducePow] at hor
      rw [hor]
      omega
    simp only [be16bytes, List.cons_append, List.nil_append, List.cons.injEq, and_true]
    constructor <;> apply UInt8.toNat_inj.mp <;>
      simp only [UInt16.toNat_toUInt8, UInt16.toNat_shiftRight, Nat.shiftRight_eq_div_pow, hpNat,
        show (8 : UInt16).toNat % 16 = 8 from rfl] <;>
      omega

/-! ### 2. Prefix helpers and disjointness of embedded IPv6 prefixes -/

theorem hasPrefix_eq_true_iff (xs pref : List UInt8) :
    hasPrefix xs pref = true ↔ pref.length ≤ xs.length ∧ xs.take pref.length = pref := by
  simp [hasPrefix]

theorem hasPrefix_append_self (pref xs : List UInt8) :
    hasPrefix (pref ++ xs) pref = true := by
  simp [hasPrefix]

private theorem hasPrefix_recon {xs pref : List UInt8} (h : hasPrefix xs pref = true) :
    pref ++ xs.drop pref.length = xs := by
  have htake := ((hasPrefix_eq_true_iff xs pref).mp h).2
  calc pref ++ xs.drop pref.length
      = xs.take pref.length ++ xs.drop pref.length := by rw [htake]
    _ = xs := List.take_append_drop pref.length xs

private theorem hasPrefix_disjoint_at {xs pref1 pref2 : List UInt8} (i : Nat)
    (hi1 : i < pref1.length) (hi2 : i < pref2.length)
    (hne : pref1[i] ≠ pref2[i])
    (h1 : hasPrefix xs pref1 = true) :
    hasPrefix xs pref2 = false := by
  rw [hasPrefix_eq_true_iff] at h1
  rcases h1 with ⟨hlen1, htake1⟩
  cases h2 : hasPrefix xs pref2 with
  | false => rfl
  | true =>
    exfalso
    rw [hasPrefix_eq_true_iff] at h2
    rcases h2 with ⟨hlen2, htake2⟩
    have hx1 : xs[i]'(by omega) = pref1[i] := by
      have := congrArg (fun l => l[i]?) htake1
      simp [hi1, show i < xs.length by omega] at this
      exact this
    have hx2 : xs[i]'(by omega) = pref2[i] := by
      have := congrArg (fun l => l[i]?) htake2
      simp [hi2, show i < xs.length by omega] at this
      exact this
    exact hne (hx1.symm.trans hx2)

theorem hasPrefix_internal_false_of_ipv4 {xs : List UInt8}
    (h : hasPrefix xs IPV4_IN_IPV6_PREFIX = true) :
    hasPrefix xs INTERNAL_IN_IPV6_PREFIX = false :=
  hasPrefix_disjoint_at 0 (by decide) (by decide) (by decide) h

theorem hasPrefix_internal_false_of_torv2 {xs : List UInt8}
    (h : hasPrefix xs TORV2_IN_IPV6_PREFIX = true) :
    hasPrefix xs INTERNAL_IN_IPV6_PREFIX = false :=
  hasPrefix_disjoint_at 1 (by decide) (by decide) (by decide) h

theorem hasPrefix_ipv4_false_of_torv2 {xs : List UInt8}
    (h : hasPrefix xs TORV2_IN_IPV6_PREFIX = true) :
    hasPrefix xs IPV4_IN_IPV6_PREFIX = false :=
  hasPrefix_disjoint_at 0 (by decide) (by decide) (by decide) h

theorem hasPrefix_torv2_false_of_ipv4 {xs : List UInt8}
    (h : hasPrefix xs IPV4_IN_IPV6_PREFIX = true) :
    hasPrefix xs TORV2_IN_IPV6_PREFIX = false :=
  hasPrefix_disjoint_at 0 (by decide) (by decide) (by decide) h

theorem hasPrefix_ipv4_false_of_internal {xs : List UInt8}
    (h : hasPrefix xs INTERNAL_IN_IPV6_PREFIX = true) :
    hasPrefix xs IPV4_IN_IPV6_PREFIX = false :=
  hasPrefix_disjoint_at 0 (by decide) (by decide) (by decide) h

theorem hasPrefix_torv2_false_of_internal {xs : List UInt8}
    (h : hasPrefix xs INTERNAL_IN_IPV6_PREFIX = true) :
    hasPrefix xs TORV2_IN_IPV6_PREFIX = false :=
  hasPrefix_disjoint_at 1 (by decide) (by decide) (by decide) h

theorem netAddr_invalid_not_valid : NetAddr.invalid.isValid = false := by
  decide

theorem netAddr_invalid_wellFormed : NetAddr.invalid.WellFormed := by
  refine ⟨by decide, by decide, by decide, by decide⟩

/-! ### Local transparent mirror of `NetAddr.unserializeV2` for symbolic reasoning -/

private def decodeBIP155NetLocal (netId : UInt8) (addrSize : Nat) : Option (Option Network) :=
  if netId == BIP155_IPV4 then
    if addrSize == ADDR_IPV4_SIZE then some (some .ipv4) else none
  else if netId == BIP155_IPV6 then
    if addrSize == ADDR_IPV6_SIZE then some (some .ipv6) else none
  else if netId == BIP155_TORV3 then
    if addrSize == ADDR_TORV3_SIZE then some (some .onion) else none
  else if netId == BIP155_I2P then
    if addrSize == ADDR_I2P_SIZE then some (some .i2p) else none
  else if netId == BIP155_CJDNS then
    if addrSize == ADDR_CJDNS_SIZE then some (some .cjdns) else none
  else
    some none

private def unserializeV2Local (bs : List UInt8) : Option (NetAddr × List UInt8) := do
  let (netBytes, bs) ← readBytes bs 1
  let netId := netBytes.headD 0
  let (addrSizeU64, bs) ← readCompactSize bs true
  let addrSize := addrSizeU64.toNat
  if addrSize > MAX_ADDRV2_SIZE then
    none
  else
    match decodeBIP155NetLocal netId addrSize with
    | none => none
    | some none =>
      let (_, rest) ← readBytes bs addrSize
      some (NetAddr.invalid, rest)
    | some (some net) =>
      let (payload, rest) ← readBytes bs addrSize
      if net != .ipv6 then
        some ({ net, addr := payload }, rest)
      else if hasPrefix payload INTERNAL_IN_IPV6_PREFIX then
        some ({ net := .internal, addr := payload.drop INTERNAL_IN_IPV6_PREFIX.length }, rest)
      else if hasPrefix payload IPV4_IN_IPV6_PREFIX || hasPrefix payload TORV2_IN_IPV6_PREFIX then
        some (NetAddr.invalid, rest)
      else
        some ({ net := .ipv6, addr := payload }, rest)

private theorem unserializeV2_eq_local (bs : List UInt8) :
    NetAddr.unserializeV2 bs = unserializeV2Local bs := rfl

private theorem readBytes_cons_one (b : UInt8) (rest : List UInt8) :
    readBytes (b :: rest) 1 = some ([b], rest) := by
  unfold readBytes
  simp

private theorem readBytes_exact {a rest : List UInt8} {n : Nat} (hlen : a.length = n) :
    readBytes (a ++ rest) n = some (a, rest) := by
  subst hlen
  exact readBytes_append a rest

/-! ### 3. BIP155 `ADDRV2` roundtrip bijection on all founding networks -/

theorem netAddr_v2_roundtrip_ipv4 (a : NetAddr) (rest : List UInt8)
    (hnet : a.net = .ipv4) (hlen : a.addr.length = ADDR_IPV4_SIZE) :
    NetAddr.unserializeV2 (a.serializeV2 ++ rest) = some (a, rest) := by
  rw [unserializeV2_eq_local]
  rcases a with ⟨net, addr⟩
  simp only at hnet hlen
  subst hnet
  simp only [NetAddr.serializeV2, hlen, List.cons_append, List.append_assoc,
    unserializeV2Local, readBytes_cons_one, Option.bind_eq_bind, Option.bind_some,
    List.headD_cons]
  rw [compactSize_roundtrip (UInt64.ofNat ADDR_IPV4_SIZE) (addr ++ rest) true
    (by intro _; decide)]
  have hsz : (UInt64.ofNat ADDR_IPV4_SIZE).toNat = ADDR_IPV4_SIZE := by decide
  have hdec : decodeBIP155NetLocal BIP155_IPV4 ADDR_IPV4_SIZE = some (some .ipv4) := by decide
  simp only [Option.bind_some, hsz, hdec, readBytes_exact hlen]
  rfl

theorem netAddr_v2_roundtrip_ipv6 (a : NetAddr) (rest : List UInt8)
    (hnet : a.net = .ipv6) (hlen : a.addr.length = ADDR_IPV6_SIZE)
    (h4 : hasPrefix a.addr IPV4_IN_IPV6_PREFIX = false)
    (htor : hasPrefix a.addr TORV2_IN_IPV6_PREFIX = false)
    (hint : hasPrefix a.addr INTERNAL_IN_IPV6_PREFIX = false) :
    NetAddr.unserializeV2 (a.serializeV2 ++ rest) = some (a, rest) := by
  rw [unserializeV2_eq_local]
  rcases a with ⟨net, addr⟩
  simp only at hnet hlen h4 htor hint
  subst hnet
  simp only [NetAddr.serializeV2, hlen, List.cons_append, List.append_assoc,
    unserializeV2Local, readBytes_cons_one, Option.bind_eq_bind, Option.bind_some,
    List.headD_cons]
  rw [compactSize_roundtrip (UInt64.ofNat ADDR_IPV6_SIZE) (addr ++ rest) true
    (by intro _; decide)]
  have hsz : (UInt64.ofNat ADDR_IPV6_SIZE).toNat = ADDR_IPV6_SIZE := by decide
  have hdec : decodeBIP155NetLocal BIP155_IPV6 ADDR_IPV6_SIZE = some (some .ipv6) := by decide
  simp only [Option.bind_some, hsz, hdec, readBytes_exact hlen,
    h4, htor, hint, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
  rfl

theorem netAddr_v2_roundtrip_onion (a : NetAddr) (rest : List UInt8)
    (hnet : a.net = .onion) (hlen : a.addr.length = ADDR_TORV3_SIZE) :
    NetAddr.unserializeV2 (a.serializeV2 ++ rest) = some (a, rest) := by
  rw [unserializeV2_eq_local]
  rcases a with ⟨net, addr⟩
  simp only at hnet hlen
  subst hnet
  simp only [NetAddr.serializeV2, hlen, List.cons_append, List.append_assoc,
    unserializeV2Local, readBytes_cons_one, Option.bind_eq_bind, Option.bind_some,
    List.headD_cons]
  rw [compactSize_roundtrip (UInt64.ofNat ADDR_TORV3_SIZE) (addr ++ rest) true
    (by intro _; decide)]
  have hsz : (UInt64.ofNat ADDR_TORV3_SIZE).toNat = ADDR_TORV3_SIZE := by decide
  have hdec : decodeBIP155NetLocal BIP155_TORV3 ADDR_TORV3_SIZE = some (some .onion) := by decide
  simp only [Option.bind_some, hsz, hdec, readBytes_exact hlen]
  rfl

theorem netAddr_v2_roundtrip_i2p (a : NetAddr) (rest : List UInt8)
    (hnet : a.net = .i2p) (hlen : a.addr.length = ADDR_I2P_SIZE) :
    NetAddr.unserializeV2 (a.serializeV2 ++ rest) = some (a, rest) := by
  rw [unserializeV2_eq_local]
  rcases a with ⟨net, addr⟩
  simp only at hnet hlen
  subst hnet
  simp only [NetAddr.serializeV2, hlen, List.cons_append, List.append_assoc,
    unserializeV2Local, readBytes_cons_one, Option.bind_eq_bind, Option.bind_some,
    List.headD_cons]
  rw [compactSize_roundtrip (UInt64.ofNat ADDR_I2P_SIZE) (addr ++ rest) true
    (by intro _; decide)]
  have hsz : (UInt64.ofNat ADDR_I2P_SIZE).toNat = ADDR_I2P_SIZE := by decide
  have hdec : decodeBIP155NetLocal BIP155_I2P ADDR_I2P_SIZE = some (some .i2p) := by decide
  simp only [Option.bind_some, hsz, hdec, readBytes_exact hlen]
  rfl

theorem netAddr_v2_roundtrip_cjdns (a : NetAddr) (rest : List UInt8)
    (hnet : a.net = .cjdns) (hlen : a.addr.length = ADDR_CJDNS_SIZE) :
    NetAddr.unserializeV2 (a.serializeV2 ++ rest) = some (a, rest) := by
  rw [unserializeV2_eq_local]
  rcases a with ⟨net, addr⟩
  simp only at hnet hlen
  subst hnet
  simp only [NetAddr.serializeV2, hlen, List.cons_append, List.append_assoc,
    unserializeV2Local, readBytes_cons_one, Option.bind_eq_bind, Option.bind_some,
    List.headD_cons]
  rw [compactSize_roundtrip (UInt64.ofNat ADDR_CJDNS_SIZE) (addr ++ rest) true
    (by intro _; decide)]
  have hsz : (UInt64.ofNat ADDR_CJDNS_SIZE).toNat = ADDR_CJDNS_SIZE := by decide
  have hdec : decodeBIP155NetLocal BIP155_CJDNS ADDR_CJDNS_SIZE = some (some .cjdns) := by decide
  simp only [Option.bind_some, hsz, hdec, readBytes_exact hlen]
  rfl

theorem netAddr_v2_roundtrip_internal (a : NetAddr) (rest : List UInt8)
    (hnet : a.net = .internal) (hlen : a.addr.length = ADDR_INTERNAL_SIZE) :
    NetAddr.unserializeV2 (a.serializeV2 ++ rest) = some (a, rest) := by
  rw [unserializeV2_eq_local]
  rcases a with ⟨net, addr⟩
  simp only at hnet hlen
  subst hnet
  have hpayLen : (INTERNAL_IN_IPV6_PREFIX ++ addr).length = ADDR_IPV6_SIZE := by
    simp [INTERNAL_IN_IPV6_PREFIX, ADDR_IPV6_SIZE, ADDR_INTERNAL_SIZE, hlen]
  simp only [NetAddr.serializeV2, NetAddr.serializeV1, List.cons_append, List.append_assoc,
    unserializeV2Local, readBytes_cons_one, Option.bind_eq_bind, Option.bind_some,
    List.headD_cons]
  rw [compactSize_roundtrip (UInt64.ofNat ADDR_IPV6_SIZE)
    (INTERNAL_IN_IPV6_PREFIX ++ (addr ++ rest)) true (by intro _; decide)]
  have hle : ¬ ((UInt64.ofNat ADDR_IPV6_SIZE).toNat > MAX_ADDRV2_SIZE) := by decide
  have hsz : (UInt64.ofNat ADDR_IPV6_SIZE).toNat = ADDR_IPV6_SIZE := by decide
  have hdec : decodeBIP155NetLocal BIP155_IPV6 ADDR_IPV6_SIZE = some (some .ipv6) := by decide
  rw [Option.bind_some, ite_eq_right hle, hsz, hdec]
  dsimp only
  rw [← List.append_assoc, readBytes_exact hpayLen, Option.bind_some]
  simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hasPrefix_append_self,
    List.drop_left]

/-- Unified BIP155 `ADDRV2` roundtrip theorem for every well-formed `NetAddr`. -/
theorem netAddr_v2_roundtrip (a : NetAddr) (rest : List UInt8) (hwf : a.WellFormed) :
    NetAddr.unserializeV2 (a.serializeV2 ++ rest) = some (a, rest) := by
  cases hnet : a.net with
  | ipv4 =>
    simp only [NetAddr.WellFormed, hnet] at hwf
    exact netAddr_v2_roundtrip_ipv4 a rest hnet hwf
  | ipv6 =>
    simp only [NetAddr.WellFormed, hnet] at hwf
    exact netAddr_v2_roundtrip_ipv6 a rest hnet hwf.1 hwf.2.1 hwf.2.2.1 hwf.2.2.2
  | onion =>
    simp only [NetAddr.WellFormed, hnet] at hwf
    exact netAddr_v2_roundtrip_onion a rest hnet hwf
  | i2p =>
    simp only [NetAddr.WellFormed, hnet] at hwf
    exact netAddr_v2_roundtrip_i2p a rest hnet hwf
  | cjdns =>
    simp only [NetAddr.WellFormed, hnet] at hwf
    exact netAddr_v2_roundtrip_cjdns a rest hnet hwf
  | internal =>
    simp only [NetAddr.WellFormed, hnet] at hwf
    exact netAddr_v2_roundtrip_internal a rest hnet hwf
  | unroutable =>
    simp only [NetAddr.WellFormed, hnet] at hwf

private theorem decodeBIP155NetLocal_some_some {netId : UInt8} {addrSize : Nat} {net : Network}
    (h : decodeBIP155NetLocal netId addrSize = some (some net)) :
    (net = .ipv4 ∧ netId = BIP155_IPV4 ∧ addrSize = ADDR_IPV4_SIZE) ∨
    (net = .ipv6 ∧ netId = BIP155_IPV6 ∧ addrSize = ADDR_IPV6_SIZE) ∨
    (net = .onion ∧ netId = BIP155_TORV3 ∧ addrSize = ADDR_TORV3_SIZE) ∨
    (net = .i2p ∧ netId = BIP155_I2P ∧ addrSize = ADDR_I2P_SIZE) ∨
    (net = .cjdns ∧ netId = BIP155_CJDNS ∧ addrSize = ADDR_CJDNS_SIZE) := by
  unfold decodeBIP155NetLocal at h
  split at h
  · next h1 =>
    split at h
    · next hs =>
      cases h
      exact Or.inl ⟨rfl, beq_iff_eq.mp h1, beq_iff_eq.mp hs⟩
    · cases h
  · split at h
    · next h2 =>
      split at h
      · next hs =>
        cases h
        exact Or.inr (Or.inl ⟨rfl, beq_iff_eq.mp h2, beq_iff_eq.mp hs⟩)
      · cases h
    · split at h
      · next h3 =>
        split at h
        · next hs =>
          cases h
          exact Or.inr (Or.inr (Or.inl ⟨rfl, beq_iff_eq.mp h3, beq_iff_eq.mp hs⟩))
        · cases h
      · split at h
        · next h4 =>
          split at h
          · next hs =>
            cases h
            exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, beq_iff_eq.mp h4, beq_iff_eq.mp hs⟩)))
          · cases h
        · split at h
          · next h5 =>
            split at h
            · next hs =>
              cases h
              exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, beq_iff_eq.mp h5, beq_iff_eq.mp hs⟩)))
            · cases h
          · cases h

/-- Every `NetAddr` decoded by `NetAddr.unserializeV2` satisfies `NetAddr.WellFormed`. -/
theorem netAddr_v2_unserialize_wellFormed {bs rest : List UInt8} {a : NetAddr}
    (h : NetAddr.unserializeV2 bs = some (a, rest)) :
    a.WellFormed := by
  rw [unserializeV2_eq_local] at h
  unfold unserializeV2Local at h
  cases hrb1 : readBytes bs 1 with
  | none => simp [hrb1] at h
  | some p1 =>
    rcases p1 with ⟨netBytes, bs1⟩
    simp only [hrb1, Option.bind_eq_bind, Option.bind_some] at h
    rcases readBytes_some hrb1 with ⟨_, hnetLen⟩
    match netBytes, hnetLen with
    | [netId], _ =>
      simp only [List.headD_cons] at h
      cases hcs : readCompactSize bs1 true with
      | none => simp [hcs] at h
      | some p2 =>
        rcases p2 with ⟨addrSizeU64, bs2⟩
        simp only [hcs, Option.bind_some] at h
        split at h
        · cases h
        · cases hdec : decodeBIP155NetLocal netId addrSizeU64.toNat with
          | none => rw [hdec] at h; cases h
          | some optNet =>
            rw [hdec] at h
            cases optNet with
            | none =>
              simp only at h
              cases hrb2 : readBytes bs2 addrSizeU64.toNat with
              | none => simp [hrb2] at h
              | some p3 =>
                simp only [hrb2, Option.bind_some, Option.some.injEq, Prod.mk.injEq] at h
                rcases h with ⟨ha, _⟩
                subst ha
                exact netAddr_invalid_wellFormed
            | some net =>
              simp only at h
              cases hrb2 : readBytes bs2 addrSizeU64.toNat with
              | none => simp [hrb2] at h
              | some p3 =>
                rcases p3 with ⟨payload, rest'⟩
                simp only [hrb2, Option.bind_some] at h
                rcases readBytes_some hrb2 with ⟨_, hpayLen⟩
                rcases decodeBIP155NetLocal_some_some hdec with
                  ⟨rfl, _, hsz⟩ | ⟨rfl, _, hsz⟩ | ⟨rfl, _, hsz⟩ | ⟨rfl, _, hsz⟩ | ⟨rfl, _, hsz⟩
                · simp only [bne_iff_ne, ne_eq, reduceCtorEq, not_false_eq_true, ↓reduceIte,
                    Option.some.injEq, Prod.mk.injEq] at h
                  rcases h with ⟨ha, _⟩; subst ha
                  simp only [NetAddr.WellFormed]; omega
                · simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at h
                  cases hint : hasPrefix payload INTERNAL_IN_IPV6_PREFIX with
                  | true =>
                    simp only [hint, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
                    rcases h with ⟨ha, _⟩; subst ha
                    simp only [NetAddr.WellFormed, List.length_drop, INTERNAL_IN_IPV6_PREFIX,
                      ADDR_IPV6_SIZE, ADDR_INTERNAL_SIZE] at hsz ⊢
                    simp [hpayLen, hsz]
                  | false =>
                    simp only [hint, Bool.false_eq_true, ↓reduceIte] at h
                    cases hbad : (hasPrefix payload IPV4_IN_IPV6_PREFIX ||
                        hasPrefix payload TORV2_IN_IPV6_PREFIX) with
                    | true =>
                      simp only [hbad, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
                      rcases h with ⟨ha, _⟩; subst ha
                      exact netAddr_invalid_wellFormed
                    | false =>
                      simp only [hbad, Bool.false_eq_true, ↓reduceIte, Option.some.injEq,
                        Prod.mk.injEq] at h
                      rcases h with ⟨ha, _⟩; subst ha
                      rw [Bool.or_eq_false_iff] at hbad
                      exact ⟨hpayLen.trans hsz, hbad.1, hbad.2, hint⟩
                · simp only [bne_iff_ne, ne_eq, reduceCtorEq, not_false_eq_true, ↓reduceIte,
                    Option.some.injEq, Prod.mk.injEq] at h
                  rcases h with ⟨ha, _⟩; subst ha
                  simp only [NetAddr.WellFormed]; omega
                · simp only [bne_iff_ne, ne_eq, reduceCtorEq, not_false_eq_true, ↓reduceIte,
                    Option.some.injEq, Prod.mk.injEq] at h
                  rcases h with ⟨ha, _⟩; subst ha
                  simp only [NetAddr.WellFormed]; omega
                · simp only [bne_iff_ne, ne_eq, reduceCtorEq, not_false_eq_true, ↓reduceIte,
                    Option.some.injEq, Prod.mk.injEq] at h
                  rcases h with ⟨ha, _⟩; subst ha
                  simp only [NetAddr.WellFormed]; omega

/-- Canonical wire encoding uniqueness for `NetAddr.unserializeV2`:
    every stream decoding to a non-invalid address begins with its unique `serializeV2` bytes. -/
theorem netAddr_v2_canonical_of_ne_invalid {bs rest : List UInt8} {a : NetAddr}
    (h : NetAddr.unserializeV2 bs = some (a, rest)) (hne : a ≠ NetAddr.invalid) :
    bs = a.serializeV2 ++ rest := by
  rw [unserializeV2_eq_local] at h
  unfold unserializeV2Local at h
  cases hrb1 : readBytes bs 1 with
  | none => simp [hrb1] at h
  | some p1 =>
    rcases p1 with ⟨netBytes, bs1⟩
    simp only [hrb1, Option.bind_eq_bind, Option.bind_some] at h
    rcases readBytes_some hrb1 with ⟨hbs, hnetLen⟩
    match netBytes, hnetLen with
    | [netId], _ =>
      simp only [List.headD_cons, List.singleton_append] at h hbs
      cases hcs : readCompactSize bs1 true with
      | none => simp [hcs] at h
      | some p2 =>
        rcases p2 with ⟨addrSizeU64, bs2⟩
        simp only [hcs, Option.bind_some] at h
        have hbs1 := compactSize_canonical bs1 true addrSizeU64 bs2 hcs
        split at h
        · cases h
        · cases hdec : decodeBIP155NetLocal netId addrSizeU64.toNat with
          | none => rw [hdec] at h; cases h
          | some optNet =>
            rw [hdec] at h
            cases optNet with
            | none =>
              simp only at h
              cases hrb2 : readBytes bs2 addrSizeU64.toNat with
              | none => simp [hrb2] at h
              | some p3 =>
                simp only [hrb2, Option.bind_some, Option.some.injEq, Prod.mk.injEq] at h
                exact False.elim (hne h.1.symm)
            | some net =>
              simp only at h
              cases hrb2 : readBytes bs2 addrSizeU64.toNat with
              | none => simp [hrb2] at h
              | some p3 =>
                rcases p3 with ⟨payload, rest'⟩
                simp only [hrb2, Option.bind_some] at h
                rcases readBytes_some hrb2 with ⟨hbs2, hpayLen⟩
                have hu64 : UInt64.ofNat payload.length = addrSizeU64 := by
                  rw [hpayLen]; exact UInt64.ofNat_toNat
                rcases decodeBIP155NetLocal_some_some hdec with
                  ⟨rfl, rfl, hsz⟩ | ⟨rfl, rfl, hsz⟩ | ⟨rfl, rfl, hsz⟩ | ⟨rfl, rfl, hsz⟩ | ⟨rfl, rfl, hsz⟩
                · simp only [bne_iff_ne, ne_eq, reduceCtorEq, not_false_eq_true, ↓reduceIte,
                    Option.some.injEq, Prod.mk.injEq] at h
                  rcases h with ⟨ha, hrest⟩; subst ha; subst hrest
                  simp only [NetAddr.serializeV2, hu64, List.cons_append, List.append_assoc]
                  rw [hbs, hbs1, hbs2]
                · simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at h
                  cases hint : hasPrefix payload INTERNAL_IN_IPV6_PREFIX with
                  | true =>
                    simp only [hint, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
                    rcases h with ⟨ha, hrest⟩; subst ha; subst hrest
                    have hrecon := hasPrefix_recon hint
                    have hu64' : UInt64.ofNat ADDR_IPV6_SIZE = addrSizeU64 := by
                      rw [← hsz]; exact UInt64.ofNat_toNat
                    simp only [NetAddr.serializeV2, NetAddr.serializeV1, hu64', hrecon,
                      List.cons_append, List.append_assoc]
                    rw [hbs, hbs1, hbs2]
                  | false =>
                    simp only [hint, Bool.false_eq_true, ↓reduceIte] at h
                    cases hbad : (hasPrefix payload IPV4_IN_IPV6_PREFIX ||
                        hasPrefix payload TORV2_IN_IPV6_PREFIX) with
                    | true =>
                      simp only [hbad, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
                      exact False.elim (hne h.1.symm)
                    | false =>
                      simp only [hbad, Bool.false_eq_true, ↓reduceIte, Option.some.injEq,
                        Prod.mk.injEq] at h
                      rcases h with ⟨ha, hrest⟩; subst ha; subst hrest
                      simp only [NetAddr.serializeV2, hu64, List.cons_append, List.append_assoc]
                      rw [hbs, hbs1, hbs2]
                · simp only [bne_iff_ne, ne_eq, reduceCtorEq, not_false_eq_true, ↓reduceIte,
                    Option.some.injEq, Prod.mk.injEq] at h
                  rcases h with ⟨ha, hrest⟩; subst ha; subst hrest
                  simp only [NetAddr.serializeV2, hu64, List.cons_append, List.append_assoc]
                  rw [hbs, hbs1, hbs2]
                · simp only [bne_iff_ne, ne_eq, reduceCtorEq, not_false_eq_true, ↓reduceIte,
                    Option.some.injEq, Prod.mk.injEq] at h
                  rcases h with ⟨ha, hrest⟩; subst ha; subst hrest
                  simp only [NetAddr.serializeV2, hu64, List.cons_append, List.append_assoc]
                  rw [hbs, hbs1, hbs2]
                · simp only [bne_iff_ne, ne_eq, reduceCtorEq, not_false_eq_true, ↓reduceIte,
                    Option.some.injEq, Prod.mk.injEq] at h
                  rcases h with ⟨ha, hrest⟩; subst ha; subst hrest
                  simp only [NetAddr.serializeV2, hu64, List.cons_append, List.append_assoc]
                  rw [hbs, hbs1, hbs2]

theorem netAddr_v2_canonical_of_valid {bs rest : List UInt8} {a : NetAddr}
    (h : NetAddr.unserializeV2 bs = some (a, rest)) (hval : a.isValid = true) :
    bs = a.serializeV2 ++ rest := by
  apply netAddr_v2_canonical_of_ne_invalid h
  intro heq
  subst heq
  rw [netAddr_invalid_not_valid] at hval
  cases hval

/-! ### 4. `ADDRV1` compatibility & IPv4-mapped IPv6 normalization -/

theorem netAddr_v1_length (a : NetAddr) (hwf : a.WellFormed) :
    a.serializeV1.length = 16 := by
  cases hnet : a.net with
  | ipv4 =>
    simp only [NetAddr.WellFormed, hnet] at hwf
    simp [NetAddr.serializeV1, hnet, IPV4_IN_IPV6_PREFIX, hwf, ADDR_IPV4_SIZE]
  | ipv6 =>
    simp only [NetAddr.WellFormed, hnet] at hwf
    simp [NetAddr.serializeV1, hnet, hwf.1, ADDR_IPV6_SIZE]
  | internal =>
    simp only [NetAddr.WellFormed, hnet] at hwf
    simp [NetAddr.serializeV1, hnet, INTERNAL_IN_IPV6_PREFIX, hwf, ADDR_INTERNAL_SIZE]
  | onion =>
    simp [NetAddr.serializeV1, hnet, V1_SERIALIZATION_SIZE, ADDR_IPV6_SIZE]
  | i2p =>
    simp [NetAddr.serializeV1, hnet, V1_SERIALIZATION_SIZE, ADDR_IPV6_SIZE]
  | cjdns =>
    simp [NetAddr.serializeV1, hnet, V1_SERIALIZATION_SIZE, ADDR_IPV6_SIZE]
  | unroutable =>
    simp only [NetAddr.WellFormed, hnet] at hwf

theorem netAddr_v1_roundtrip_ipv4 (a : NetAddr) (rest : List UInt8)
    (hnet : a.net = .ipv4) (hlen : a.addr.length = ADDR_IPV4_SIZE) :
    NetAddr.unserializeV1 (a.serializeV1 ++ rest) = some (a, rest) := by
  rcases a with ⟨net, addr⟩
  simp only at hnet hlen
  subst hnet
  have h16 : (IPV4_IN_IPV6_PREFIX ++ addr).length = V1_SERIALIZATION_SIZE := by
    simp [IPV4_IN_IPV6_PREFIX, V1_SERIALIZATION_SIZE, ADDR_IPV6_SIZE, ADDR_IPV4_SIZE, hlen]
  simp only [NetAddr.serializeV1, NetAddr.unserializeV1]
  rw [readBytes_exact h16]
  simp [hasPrefix_append_self]

theorem netAddr_v1_roundtrip_ipv6 (a : NetAddr) (rest : List UInt8)
    (hnet : a.net = .ipv6) (hlen : a.addr.length = ADDR_IPV6_SIZE)
    (h4 : hasPrefix a.addr IPV4_IN_IPV6_PREFIX = false)
    (htor : hasPrefix a.addr TORV2_IN_IPV6_PREFIX = false)
    (hint : hasPrefix a.addr INTERNAL_IN_IPV6_PREFIX = false) :
    NetAddr.unserializeV1 (a.serializeV1 ++ rest) = some (a, rest) := by
  rcases a with ⟨net, addr⟩
  simp only at hnet hlen h4 htor hint
  subst hnet
  have h16 : addr.length = V1_SERIALIZATION_SIZE := hlen
  simp only [NetAddr.serializeV1, NetAddr.unserializeV1]
  rw [readBytes_exact h16]
  simp [h4, htor, hint]

theorem netAddr_v1_roundtrip_internal (a : NetAddr) (rest : List UInt8)
    (hnet : a.net = .internal) (hlen : a.addr.length = ADDR_INTERNAL_SIZE) :
    NetAddr.unserializeV1 (a.serializeV1 ++ rest) = some (a, rest) := by
  rcases a with ⟨net, addr⟩
  simp only at hnet hlen
  subst hnet
  have h16 : (INTERNAL_IN_IPV6_PREFIX ++ addr).length = V1_SERIALIZATION_SIZE := by
    simp [INTERNAL_IN_IPV6_PREFIX, V1_SERIALIZATION_SIZE, ADDR_IPV6_SIZE, ADDR_INTERNAL_SIZE, hlen]
  have hint : hasPrefix (INTERNAL_IN_IPV6_PREFIX ++ addr) INTERNAL_IN_IPV6_PREFIX = true :=
    hasPrefix_append_self _ _
  have h4 : hasPrefix (INTERNAL_IN_IPV6_PREFIX ++ addr) IPV4_IN_IPV6_PREFIX = false :=
    hasPrefix_ipv4_false_of_internal hint
  have htor : hasPrefix (INTERNAL_IN_IPV6_PREFIX ++ addr) TORV2_IN_IPV6_PREFIX = false :=
    hasPrefix_torv2_false_of_internal hint
  simp only [NetAddr.serializeV1, NetAddr.unserializeV1]
  rw [readBytes_exact h16]
  simp [h4, htor, hint]

/-- Unified `ADDRV1` roundtrip for every well-formed V1-compatible address. -/
theorem netAddr_v1_roundtrip_of_compatible (a : NetAddr) (rest : List UInt8)
    (hwf : a.WellFormed) (hcompat : a.isCompatibleV1 = true) :
    NetAddr.unserializeV1 (a.serializeV1 ++ rest) = some (a, rest) := by
  cases hnet : a.net with
  | ipv4 =>
    simp only [NetAddr.WellFormed, hnet] at hwf
    exact netAddr_v1_roundtrip_ipv4 a rest hnet hwf
  | ipv6 =>
    simp only [NetAddr.WellFormed, hnet] at hwf
    exact netAddr_v1_roundtrip_ipv6 a rest hnet hwf.1 hwf.2.1 hwf.2.2.1 hwf.2.2.2
  | internal =>
    simp only [NetAddr.WellFormed, hnet] at hwf
    exact netAddr_v1_roundtrip_internal a rest hnet hwf
  | onion | i2p | cjdns | unroutable =>
    simp [NetAddr.isCompatibleV1, hnet] at hcompat

/-- IPv4-mapped IPv6 addresses in ADDRV1 normalize to `Network.ipv4` with the 4-byte suffix. -/
theorem netAddr_v1_ipv4_in_ipv6_normalizes (ipv4 rest : List UInt8)
    (hlen : ipv4.length = ADDR_IPV4_SIZE) :
    NetAddr.unserializeV1 (IPV4_IN_IPV6_PREFIX ++ ipv4 ++ rest) =
      some ({ net := .ipv4, addr := ipv4 }, rest) :=
  netAddr_v1_roundtrip_ipv4 { net := .ipv4, addr := ipv4 } rest rfl hlen

/-- Deprecated TORv2-in-IPv6 addresses in ADDRV1 decode to `NetAddr.invalid` (`isValid = false`). -/
theorem netAddr_v1_torv2_in_ipv6_invalid (payload rest : List UInt8)
    (hlen : payload.length = 10) :
    NetAddr.unserializeV1 (TORV2_IN_IPV6_PREFIX ++ payload ++ rest) =
      some (NetAddr.invalid, rest) ∧ NetAddr.invalid.isValid = false := by
  refine ⟨?_, netAddr_invalid_not_valid⟩
  have h16 : (TORV2_IN_IPV6_PREFIX ++ payload).length = V1_SERIALIZATION_SIZE := by
    simp [TORV2_IN_IPV6_PREFIX, V1_SERIALIZATION_SIZE, ADDR_IPV6_SIZE, hlen]
  have htor : hasPrefix (TORV2_IN_IPV6_PREFIX ++ payload) TORV2_IN_IPV6_PREFIX = true :=
    hasPrefix_append_self _ _
  have h4 : hasPrefix (TORV2_IN_IPV6_PREFIX ++ payload) IPV4_IN_IPV6_PREFIX = false :=
    hasPrefix_ipv4_false_of_torv2 htor
  unfold NetAddr.unserializeV1
  rw [readBytes_exact h16]
  simp [h4, htor]

/-- Every `NetAddr` decoded by `NetAddr.unserializeV1` is well-formed and V1-compatible. -/
theorem netAddr_v1_unserialize_wellFormed {bs rest : List UInt8} {a : NetAddr}
    (h : NetAddr.unserializeV1 bs = some (a, rest)) :
    a.WellFormed ∧ a.isCompatibleV1 = true := by
  unfold NetAddr.unserializeV1 at h
  cases hrb : readBytes bs V1_SERIALIZATION_SIZE with
  | none => simp [hrb] at h
  | some p =>
    rcases p with ⟨raw, rest'⟩
    simp only [hrb, Option.bind_eq_bind, Option.bind_some] at h
    rcases readBytes_some hrb with ⟨_, hrawLen⟩
    cases h4 : hasPrefix raw IPV4_IN_IPV6_PREFIX with
    | true =>
      simp only [h4, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨ha, _⟩; subst ha
      refine ⟨?_, rfl⟩
      simp [NetAddr.WellFormed, hrawLen, V1_SERIALIZATION_SIZE, ADDR_IPV6_SIZE,
        IPV4_IN_IPV6_PREFIX, ADDR_IPV4_SIZE]
    | false =>
      simp only [h4, Bool.false_eq_true, ↓reduceIte] at h
      cases htor : hasPrefix raw TORV2_IN_IPV6_PREFIX with
      | true =>
        simp only [htor, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨ha, _⟩; subst ha
        exact ⟨netAddr_invalid_wellFormed, rfl⟩
      | false =>
        simp only [htor, Bool.false_eq_true, ↓reduceIte] at h
        cases hint : hasPrefix raw INTERNAL_IN_IPV6_PREFIX with
        | true =>
          simp only [hint, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨ha, _⟩; subst ha
          refine ⟨?_, rfl⟩
          simp [NetAddr.WellFormed, hrawLen, V1_SERIALIZATION_SIZE, ADDR_IPV6_SIZE,
            INTERNAL_IN_IPV6_PREFIX, ADDR_INTERNAL_SIZE]
        | false =>
          simp only [hint, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨ha, _⟩; subst ha
          exact ⟨⟨hrawLen, h4, htor, hint⟩, rfl⟩

/-- Canonical wire encoding uniqueness for `NetAddr.unserializeV1` on non-invalid outputs. -/
theorem netAddr_v1_canonical_of_ne_invalid {bs rest : List UInt8} {a : NetAddr}
    (h : NetAddr.unserializeV1 bs = some (a, rest)) (hne : a ≠ NetAddr.invalid) :
    bs = a.serializeV1 ++ rest := by
  unfold NetAddr.unserializeV1 at h
  cases hrb : readBytes bs V1_SERIALIZATION_SIZE with
  | none => simp [hrb] at h
  | some p =>
    rcases p with ⟨raw, rest'⟩
    simp only [hrb, Option.bind_eq_bind, Option.bind_some] at h
    rcases readBytes_some hrb with ⟨hbs, _⟩
    cases h4 : hasPrefix raw IPV4_IN_IPV6_PREFIX with
    | true =>
      simp only [h4, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨ha, hrest⟩; subst ha; subst hrest
      simp [NetAddr.serializeV1, hasPrefix_recon h4, hbs]
    | false =>
      simp only [h4, Bool.false_eq_true, ↓reduceIte] at h
      cases htor : hasPrefix raw TORV2_IN_IPV6_PREFIX with
      | true =>
        simp only [htor, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
        exact False.elim (hne h.1.symm)
      | false =>
        simp only [htor, Bool.false_eq_true, ↓reduceIte] at h
        cases hint : hasPrefix raw INTERNAL_IN_IPV6_PREFIX with
        | true =>
          simp only [hint, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨ha, hrest⟩; subst ha; subst hrest
          simp [NetAddr.serializeV1, hasPrefix_recon hint, hbs]
        | false =>
          simp only [hint, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨ha, hrest⟩; subst ha; subst hrest
          simp [NetAddr.serializeV1, hbs]

/-! ### 5. Strict rejection of wrong lengths & forward-compatible handling of `TORV2` / unknown networks -/

private theorem readCompactSize_true_le_max {bs rest : List UInt8} {n : UInt64}
    (h : readCompactSize bs true = some (n, rest)) :
    n.toNat ≤ ConsensusSer.MAX_SIZE := by
  unfold readCompactSize at h
  split at h
  · cases h
  · split at h
    · cases h
    · next hnot =>
      simp only [Bool.true_and, decide_eq_true_eq] at hnot
      injection h with hp; injection hp with h1 _
      subst h1; omega

/-- For ANY BIP155 network ID, an encoded address size strictly exceeding `MAX_ADDRV2_SIZE` (512)
    is strictly rejected (`none`). -/
theorem netAddr_v2_rejects_gt_512 (netId : UInt8) (addrSize : UInt64) (tail : List UInt8)
    (hgt : addrSize.toNat > MAX_ADDRV2_SIZE) :
    NetAddr.unserializeV2 ([netId] ++ writeCompactSize addrSize ++ tail) = none := by
  rw [unserializeV2_eq_local]
  simp only [List.cons_append, List.nil_append, unserializeV2Local,
    readBytes_cons_one, Option.bind_eq_bind, Option.bind_some, List.headD_cons]
  by_cases hmax : addrSize.toNat ≤ ConsensusSer.MAX_SIZE
  · rw [compactSize_roundtrip addrSize tail true (fun _ => hmax)]
    simp [hgt]
  · cases hcs : readCompactSize (writeCompactSize addrSize ++ tail) true with
    | none => simp
    | some p =>
      rcases p with ⟨n, rest'⟩
      exfalso
      have hn := readCompactSize_true_le_max hcs
      have hcan := compactSize_canonical _ true n rest' hcs
      have hfalse : readCompactSize (writeCompactSize addrSize ++ tail) false = some (n, rest') := by
        rw [hcan]
        exact compactSize_roundtrip n rest' false (by intro hc; cases hc)
      have hsame : readCompactSize (writeCompactSize addrSize ++ tail) false = some (addrSize, tail) :=
        compactSize_roundtrip addrSize tail false (by intro hc; cases hc)
      rw [hsame] at hfalse
      injection hfalse with hp; injection hp with hne _
      subst hne
      exact hmax hn

/-- Strict rejection of wrong payload lengths for all five BIP155 founding networks
    (`IPV4`: 4, `IPV6`: 16, `TORV3`: 32, `I2P`: 32, `CJDNS`: 16). -/
theorem netAddr_v2_rejects_wrong_len_founding (netId : UInt8) (addrSize : UInt64)
    (tail : List UInt8)
    (hwrong :
      (netId = BIP155_IPV4 ∧ addrSize.toNat ≠ ADDR_IPV4_SIZE) ∨
      (netId = BIP155_IPV6 ∧ addrSize.toNat ≠ ADDR_IPV6_SIZE) ∨
      (netId = BIP155_TORV3 ∧ addrSize.toNat ≠ ADDR_TORV3_SIZE) ∨
      (netId = BIP155_I2P ∧ addrSize.toNat ≠ ADDR_I2P_SIZE) ∨
      (netId = BIP155_CJDNS ∧ addrSize.toNat ≠ ADDR_CJDNS_SIZE)) :
    NetAddr.unserializeV2 ([netId] ++ writeCompactSize addrSize ++ tail) = none := by
  by_cases hgt : addrSize.toNat > MAX_ADDRV2_SIZE
  · exact netAddr_v2_rejects_gt_512 netId addrSize tail hgt
  · have hmax : addrSize.toNat ≤ ConsensusSer.MAX_SIZE := by
      have : MAX_ADDRV2_SIZE ≤ ConsensusSer.MAX_SIZE := by decide
      omega
    rw [unserializeV2_eq_local]
    simp only [List.cons_append, List.nil_append, unserializeV2Local,
      readBytes_cons_one, Option.bind_eq_bind, Option.bind_some, List.headD_cons]
    rw [compactSize_roundtrip addrSize tail true (fun _ => hmax)]
    simp only [Option.bind_some, ite_eq_right hgt]
    have hnone : decodeBIP155NetLocal netId addrSize.toNat = none := by
      rcases hwrong with ⟨rfl, hne⟩ | ⟨rfl, hne⟩ | ⟨rfl, hne⟩ | ⟨rfl, hne⟩ | ⟨rfl, hne⟩
      · have hbeq : (addrSize.toNat == ADDR_IPV4_SIZE) = false := beq_false_of_ne hne
        simp [decodeBIP155NetLocal, hbeq]
      · have hbeq : (addrSize.toNat == ADDR_IPV6_SIZE) = false := beq_false_of_ne hne
        have h1 : (BIP155_IPV6 == BIP155_IPV4) = false := by decide
        simp [decodeBIP155NetLocal, h1, hbeq]
      · have hbeq : (addrSize.toNat == ADDR_TORV3_SIZE) = false := beq_false_of_ne hne
        have h1 : (BIP155_TORV3 == BIP155_IPV4) = false := by decide
        have h2 : (BIP155_TORV3 == BIP155_IPV6) = false := by decide
        simp [decodeBIP155NetLocal, h1, h2, hbeq]
      · have hbeq : (addrSize.toNat == ADDR_I2P_SIZE) = false := beq_false_of_ne hne
        have h1 : (BIP155_I2P == BIP155_IPV4) = false := by decide
        have h2 : (BIP155_I2P == BIP155_IPV6) = false := by decide
        have h3 : (BIP155_I2P == BIP155_TORV3) = false := by decide
        simp [decodeBIP155NetLocal, h1, h2, h3, hbeq]
      · have hbeq : (addrSize.toNat == ADDR_CJDNS_SIZE) = false := beq_false_of_ne hne
        have h1 : (BIP155_CJDNS == BIP155_IPV4) = false := by decide
        have h2 : (BIP155_CJDNS == BIP155_IPV6) = false := by decide
        have h3 : (BIP155_CJDNS == BIP155_TORV3) = false := by decide
        have h4 : (BIP155_CJDNS == BIP155_I2P) = false := by decide
        simp [decodeBIP155NetLocal, h1, h2, h3, h4, hbeq]
    rw [hnone]

/-- Forward-compatible handling of deprecated `BIP155_TORV2` (3) and unknown BIP155 network IDs:
    any payload of length ≤ `MAX_ADDRV2_SIZE` (512) is skipped and decoded as `NetAddr.invalid`
    with `isValid = false`. -/
theorem netAddr_v2_unknown_or_torv2_skips_invalid (netId : UInt8) (payload rest : List UInt8)
    (hunknown : netId ≠ BIP155_IPV4 ∧ netId ≠ BIP155_IPV6 ∧ netId ≠ BIP155_TORV3 ∧
      netId ≠ BIP155_I2P ∧ netId ≠ BIP155_CJDNS)
    (hlen : payload.length ≤ MAX_ADDRV2_SIZE) :
    NetAddr.unserializeV2
      ([netId] ++ writeCompactSize payload.length.toUInt64 ++ payload ++ rest) =
      some (NetAddr.invalid, rest) ∧ NetAddr.invalid.isValid = false := by
  refine ⟨?_, netAddr_invalid_not_valid⟩
  rw [unserializeV2_eq_local]
  have htoNat : payload.length.toUInt64.toNat = payload.length := by
    change (UInt64.ofNat payload.length).toNat = payload.length
    rw [UInt64.toNat_ofNat']
    have : MAX_ADDRV2_SIZE < 2 ^ 64 := by decide
    exact Nat.mod_eq_of_lt (by omega)
  have hmax : payload.length.toUInt64.toNat ≤ ConsensusSer.MAX_SIZE := by
    have : MAX_ADDRV2_SIZE ≤ ConsensusSer.MAX_SIZE := by decide
    omega
  have hle : ¬ (payload.length.toUInt64.toNat > MAX_ADDRV2_SIZE) := by omega
  have hdec : decodeBIP155NetLocal netId payload.length = some none := by
    rcases hunknown with ⟨h1, h2, h3, h4, h5⟩
    simp [decodeBIP155NetLocal, beq_false_of_ne h1, beq_false_of_ne h2,
      beq_false_of_ne h3, beq_false_of_ne h4, beq_false_of_ne h5]
  simp only [List.cons_append, List.nil_append, List.append_assoc, unserializeV2Local,
    readBytes_cons_one, Option.bind_eq_bind, Option.bind_some, List.headD_cons]
  rw [compactSize_roundtrip payload.length.toUInt64 (payload ++ rest) true (fun _ => hmax)]
  rw [Option.bind_some, ite_eq_right hle, htoNat, hdec]
  dsimp only
  rw [readBytes_append]
  rfl

/-- Specific corollary for deprecated `BIP155_TORV2` (network ID 3). -/
theorem netAddr_v2_torv2_skips_invalid (payload rest : List UInt8)
    (hlen : payload.length ≤ MAX_ADDRV2_SIZE) :
    NetAddr.unserializeV2
      ([BIP155_TORV2] ++ writeCompactSize payload.length.toUInt64 ++ payload ++ rest) =
      some (NetAddr.invalid, rest) ∧ NetAddr.invalid.isValid = false :=
  netAddr_v2_unknown_or_torv2_skips_invalid BIP155_TORV2 payload rest
    ⟨by decide, by decide, by decide, by decide, by decide⟩ hlen

/-- `BIP155_IPV6` carrying an embedded `IPV4_IN_IPV6_PREFIX` or `TORV2_IN_IPV6_PREFIX`
    decodes to `NetAddr.invalid` (`isValid = false`). -/
theorem netAddr_v2_ipv4_in_ipv6_invalid (payload rest : List UInt8)
    (hlen : payload.length = ADDR_IPV6_SIZE)
    (hpref : hasPrefix payload IPV4_IN_IPV6_PREFIX = true ∨
      hasPrefix payload TORV2_IN_IPV6_PREFIX = true) :
    NetAddr.unserializeV2
      ([BIP155_IPV6] ++ writeCompactSize (UInt64.ofNat ADDR_IPV6_SIZE) ++ payload ++ rest) =
      some (NetAddr.invalid, rest) ∧ NetAddr.invalid.isValid = false := by
  refine ⟨?_, netAddr_invalid_not_valid⟩
  rw [unserializeV2_eq_local]
  have hle : ¬ ((UInt64.ofNat ADDR_IPV6_SIZE).toNat > MAX_ADDRV2_SIZE) := by decide
  have hsz : (UInt64.ofNat ADDR_IPV6_SIZE).toNat = ADDR_IPV6_SIZE := by decide
  have hdec : decodeBIP155NetLocal BIP155_IPV6 ADDR_IPV6_SIZE = some (some .ipv6) := by decide
  have hint : hasPrefix payload INTERNAL_IN_IPV6_PREFIX = false := by
    rcases hpref with h4 | htor
    · exact hasPrefix_internal_false_of_ipv4 h4
    · exact hasPrefix_internal_false_of_torv2 htor
  have hbad : (hasPrefix payload IPV4_IN_IPV6_PREFIX ||
      hasPrefix payload TORV2_IN_IPV6_PREFIX) = true := by
    rcases hpref with h4 | htor
    · simp [h4]
    · simp [htor]
  simp only [List.cons_append, List.nil_append, List.append_assoc, unserializeV2Local,
    readBytes_cons_one, Option.bind_eq_bind, Option.bind_some, List.headD_cons]
  rw [compactSize_roundtrip (UInt64.ofNat ADDR_IPV6_SIZE) (payload ++ rest) true
    (by intro _; decide)]
  rw [Option.bind_some, ite_eq_right hle, hsz, hdec]
  dsimp only
  rw [readBytes_exact hlen, Option.bind_some]
  simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hint, hbad]

/-! ### 6. `Service` and `Address` roundtrips (`v2 = true/false`, `withTime = true/false`) -/

theorem service_v2_roundtrip (s : Service) (rest : List UInt8) (hwf : s.WellFormed) :
    Service.unserialize (s.serialize true ++ rest) true = some (s, rest) := by
  rcases s with ⟨addr, port⟩
  simp only [Service.serialize, Service.unserialize, ↓reduceIte, List.append_assoc]
  rw [netAddr_v2_roundtrip addr (be16bytes port ++ rest) hwf]
  simp only [Option.bind_eq_bind, Option.bind_some, readUInt16BE_be16bytes]

theorem service_v1_roundtrip (s : Service) (rest : List UInt8)
    (hwf : s.WellFormed) (hcompat : s.addr.isCompatibleV1 = true) :
    Service.unserialize (s.serialize false ++ rest) false = some (s, rest) := by
  rcases s with ⟨addr, port⟩
  simp only [Service.serialize, Service.unserialize, Bool.false_eq_true, ↓reduceIte,
    List.append_assoc]
  rw [netAddr_v1_roundtrip_of_compatible addr (be16bytes port ++ rest) hwf hcompat]
  simp only [Option.bind_eq_bind, Option.bind_some, readUInt16BE_be16bytes]

theorem address_v2_roundtrip (a : Address) (withTime : Bool) (rest : List UInt8)
    (hwf : a.WellFormed) :
    Address.unserialize (a.serialize true withTime ++ rest) true withTime =
      some (if withTime then a else { a with time := 0 }, rest) := by
  rcases a with ⟨service, services, time⟩
  cases withTime with
  | true =>
    simp only [Address.serialize, Address.unserialize, ↓reduceIte, List.append_assoc]
    rw [readUInt32LE_le32bytes]
    simp only [Option.bind_eq_bind, Option.bind_some]
    rw [compactSize_roundtrip services (service.serialize true ++ rest) false
      (by intro h; cases h)]
    simp only [Option.bind_some]
    rw [service_v2_roundtrip service rest hwf]
    rfl
  | false =>
    simp only [Address.serialize, Address.unserialize, Bool.false_eq_true, ↓reduceIte,
      List.nil_append, List.append_assoc]
    simp only [Option.bind_eq_bind, Option.bind_some]
    rw [compactSize_roundtrip services (service.serialize true ++ rest) false
      (by intro h; cases h)]
    simp only [Option.bind_some]
    rw [service_v2_roundtrip service rest hwf]
    rfl

theorem address_v2_roundtrip_withTime (a : Address) (rest : List UInt8) (hwf : a.WellFormed) :
    Address.unserialize (a.serialize true true ++ rest) true true = some (a, rest) :=
  address_v2_roundtrip a true rest hwf

theorem address_v2_roundtrip_noTime (a : Address) (rest : List UInt8) (hwf : a.WellFormed) :
    Address.unserialize (a.serialize true false ++ rest) true false =
      some ({ a with time := 0 }, rest) :=
  address_v2_roundtrip a false rest hwf

theorem address_v1_roundtrip (a : Address) (withTime : Bool) (rest : List UInt8)
    (hwf : a.WellFormed) (hcompat : a.service.addr.isCompatibleV1 = true) :
    Address.unserialize (a.serialize false withTime ++ rest) false withTime =
      some (if withTime then a else { a with time := 0 }, rest) := by
  rcases a with ⟨service, services, time⟩
  cases withTime with
  | true =>
    simp only [Address.serialize, Address.unserialize, Bool.false_eq_true, ↓reduceIte,
      List.append_assoc]
    rw [readUInt32LE_le32bytes]
    simp only [Option.bind_eq_bind, Option.bind_some]
    rw [readUInt64LE_le64bytes]
    simp only [Option.bind_some]
    rw [service_v1_roundtrip service rest hwf hcompat]
    rfl
  | false =>
    simp only [Address.serialize, Address.unserialize, Bool.false_eq_true, ↓reduceIte,
      List.nil_append, List.append_assoc]
    simp only [Option.bind_eq_bind, Option.bind_some]
    rw [readUInt64LE_le64bytes]
    simp only [Option.bind_some]
    rw [service_v1_roundtrip service rest hwf hcompat]
    rfl

theorem address_v1_roundtrip_withTime (a : Address) (rest : List UInt8)
    (hwf : a.WellFormed) (hcompat : a.service.addr.isCompatibleV1 = true) :
    Address.unserialize (a.serialize false true ++ rest) false true = some (a, rest) :=
  address_v1_roundtrip a true rest hwf hcompat

theorem address_v1_roundtrip_noTime (a : Address) (rest : List UInt8)
    (hwf : a.WellFormed) (hcompat : a.service.addr.isCompatibleV1 = true) :
    Address.unserialize (a.serialize false false ++ rest) false false =
      some ({ a with time := 0 }, rest) :=
  address_v1_roundtrip a false rest hwf hcompat

theorem netAddr_wellFormed_expectedSize (a : NetAddr) (hwf : a.WellFormed) :
    NetAddr.expectedSize a.net = some a.addr.length := by
  cases hnet : a.net <;> simp [NetAddr.WellFormed, NetAddr.expectedSize, hnet] at hwf ⊢
  · exact hwf.symm
  · exact hwf.1.symm
  · exact hwf.symm
  · exact hwf.symm
  · exact hwf.symm
  · exact hwf.symm

theorem netAddr_rfc3849_not_valid (a : NetAddr) (h : a.isRFC3849 = true) :
    a.isValid = false := by
  have hnet : a.net = .ipv6 := by
    unfold NetAddr.isRFC3849 at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    exact h.1
  simp [NetAddr.isValid, hnet, h]

theorem netAddr_rfc9637_not_valid (a : NetAddr) (h : a.isRFC9637 = true) :
    a.isValid = false := by
  have hnet : a.net = .ipv6 := by
    unfold NetAddr.isRFC9637 at h
    match haddr : a.addr with
    | b0 :: b1 :: b2 :: _ =>
      simp only [haddr, Bool.and_eq_true, beq_iff_eq] at h
      exact h.1.1.1
    | [] | [_] | [_, _] => simp [haddr] at h
  simp [NetAddr.isValid, hnet, h]

theorem netAddr_bip155NetworkId_head (a : NetAddr) (hwf : a.WellFormed) :
    a.serializeV2.head? = some (NetAddr.bip155NetworkId a.net) := by
  cases hnet : a.net <;>
    simp [NetAddr.WellFormed, NetAddr.serializeV2, NetAddr.bip155NetworkId, hnet] at hwf ⊢

end NetSer
