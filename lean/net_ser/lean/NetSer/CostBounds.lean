import NetSer.Types
import NetSer.NetAddr
import NetSer.Envelope
import ConsensusSer.CompactSize
import ConsensusSer.TxSer

namespace NetSer

/-! ### Exported P2P wire size & allocation ceiling constants (`lean-cost-bounds-v1`) -/

/-- Worst-case consumed byte length of a `MAX_ADDR_TO_SEND` (1,000) `ADDRV2` message,
    including worst-case 512-byte unknown-network entries (`3 + 1000 * 531`). -/
def ADDRV2_1000_MAX_BYTES : Nat := 531003

/-- Maximum number of inventory items in a single `inv`/`getdata`/`notfound` message
    (`MAX_INV_SZ` in `src/net_processing.h`). -/
def MAX_INV_SZ : Nat := 50000

/-! ### Wire message helpers for `ADDRV2` and `INV` vectors -/

/-- Serialize a P2P `addrv2` message payload (`std::vector<CAddress>` with `ADDRV2_FORMAT`
    and timestamps). -/
def serializeAddrV2Msg (addrs : List Address) : List UInt8 :=
  ConsensusSer.writeCompactSize (UInt64.ofNat addrs.length) ++
    ConsensusSer.serializeList (fun a => a.serialize true true) addrs

/-- Unserialize a P2P `addrv2` message payload bounded by `MAX_ADDR_TO_SEND` (1,000),
    accepting unknown BIP155 network entries up to `MAX_ADDRV2_SIZE` (512) bytes. -/
def unserializeAddrV2Msg (bs : List UInt8) : Option (List Address × List UInt8) := do
  let (count, bs) ← ConsensusSer.readCompactSize bs true
  if count.toNat > MAX_ADDR_TO_SEND then none
  else ConsensusSer.readList count.toNat (fun s => Address.unserialize s true true) bs

/-- Serialize a P2P `inv` / `getdata` / `notfound` message payload (`std::vector<CInv>`). -/
def serializeInvMsg (invs : List Inv) : List UInt8 :=
  ConsensusSer.writeCompactSize (UInt64.ofNat invs.length) ++
    ConsensusSer.serializeList Inv.serialize invs

/-! ### Internal CompactSize and list length helpers -/

private theorem writeCompactSize_length_eq_1 {n : UInt64} (h : n.toNat < 253) :
    (ConsensusSer.writeCompactSize n).length = 1 := by
  unfold ConsensusSer.writeCompactSize
  have hlt : n < 253 := UInt64.lt_iff_toNat_lt.mpr h
  simp [hlt]

private theorem writeCompactSize_length_le_3 {n : UInt64} (h : n.toNat ≤ 0xffff) :
    (ConsensusSer.writeCompactSize n).length ≤ 3 := by
  unfold ConsensusSer.writeCompactSize
  by_cases h1 : n < 253
  · simp [h1]
  · have h2 : n ≤ 0xffff := UInt64.le_iff_toNat_le.mpr h
    simp [h1, h2, Bytes.le16bytes]

private theorem writeCompactSize_length_eq_3 {n : UInt64}
    (hlo : 253 ≤ n.toNat) (hhi : n.toNat ≤ 0xffff) :
    (ConsensusSer.writeCompactSize n).length = 3 := by
  unfold ConsensusSer.writeCompactSize
  have h1 : ¬ (n < 253) := by
    rw [UInt64.lt_iff_toNat_lt]
    change ¬ (n.toNat < 253)
    omega
  have h2 : n ≤ 0xffff := UInt64.le_iff_toNat_le.mpr hhi
  simp [h1, h2, Bytes.le16bytes]

private theorem readUInt16BE_some {bs rest : List UInt8} {p : UInt16}
    (h : readUInt16BE bs = some (p, rest)) :
    bs.length = rest.length + 2 := by
  cases bs with
  | nil => simp [readUInt16BE] at h
  | cons b0 tl =>
    cases tl with
    | nil => simp [readUInt16BE] at h
    | cons b1 rest' =>
      simp only [readUInt16BE, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨_, rfl⟩
      simp

private theorem serializeList_length_le_mul {α : Type} {f : α → List UInt8} {k : Nat}
    {P : α → Prop} (hmax : ∀ x, P x → (f x).length ≤ k) :
    ∀ xs : List α, (∀ x ∈ xs, P x) → (ConsensusSer.serializeList f xs).length ≤ k * xs.length
  | [], _ => by simp [ConsensusSer.serializeList]
  | x :: xs, hxs => by
    simp only [ConsensusSer.serializeList, List.length_append, List.length_cons,
      Nat.mul_add, Nat.mul_one]
    have hx := hmax x (hxs x (List.mem_cons_self ..))
    have hrest := serializeList_length_le_mul hmax xs
      (fun y hy => hxs y (List.mem_cons_of_mem x hy))
    omega

private theorem serializeList_length_eq_mul {α : Type} {f : α → List UInt8} {k : Nat}
    {P : α → Prop} (hexact : ∀ x, P x → (f x).length = k) :
    ∀ xs : List α, (∀ x ∈ xs, P x) → (ConsensusSer.serializeList f xs).length = k * xs.length
  | [], _ => by simp [ConsensusSer.serializeList]
  | x :: xs, hxs => by
    simp only [ConsensusSer.serializeList, List.length_append, List.length_cons,
      Nat.mul_add, Nat.mul_one]
    have hx := hexact x (hxs x (List.mem_cons_self ..))
    have hrest := serializeList_length_eq_mul hexact xs
      (fun y hy => hxs y (List.mem_cons_of_mem x hy))
    omega

private theorem readList_consumed_le_mul {α : Type}
    {g : List UInt8 → Option (α × List UInt8)} {k : Nat}
    (hg : ∀ bs rest x, g bs = some (x, rest) →
      rest.length ≤ bs.length ∧ bs.length - rest.length ≤ k) :
    ∀ (n : Nat) (bs rest : List UInt8) (xs : List α),
      ConsensusSer.readList n g bs = some (xs, rest) →
      rest.length ≤ bs.length ∧ bs.length - rest.length ≤ k * n
  | 0, bs, rest, xs, h => by
    simp only [ConsensusSer.readList, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨_, rfl⟩
    simp
  | n + 1, bs, rest, xs, h => by
    unfold ConsensusSer.readList at h
    cases hx : g bs with
    | none => simp [hx] at h
    | some p1 =>
      rcases p1 with ⟨x, bs1⟩
      simp only [hx, Option.bind_eq_bind, Option.bind_some] at h
      cases hxs : ConsensusSer.readList n g bs1 with
      | none => simp [hxs] at h
      | some p2 =>
        rcases p2 with ⟨xs', bs2⟩
        simp only [hxs, Option.bind_some, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨_, rfl⟩
        rcases hg bs bs1 x hx with ⟨hle1, hdiff1⟩
        rcases readList_consumed_le_mul hg n bs1 bs2 xs' hxs with ⟨hle2, hdiff2⟩
        rw [Nat.mul_succ]
        omega

/-! ### 1. Per-`NetAddr` & per-`Address` wire ceilings -/

/-- Every well-formed `NetAddr` serializes to exactly 16 bytes in ADDRv1 format. -/
theorem netAddr_v1_exact_16 (a : NetAddr) (hwf : a.WellFormed) :
    a.serializeV1.length = 16 := by
  cases hnet : a.net with
  | unroutable =>
    simp [NetAddr.WellFormed, hnet] at hwf
  | ipv4 =>
    simp only [NetAddr.WellFormed, hnet, ADDR_IPV4_SIZE] at hwf
    simp [NetAddr.serializeV1, hnet, IPV4_IN_IPV6_PREFIX, hwf]
  | ipv6 =>
    simp only [NetAddr.WellFormed, hnet, ADDR_IPV6_SIZE] at hwf
    simp [NetAddr.serializeV1, hnet, hwf.1]
  | onion =>
    simp [NetAddr.serializeV1, hnet, V1_SERIALIZATION_SIZE, ADDR_IPV6_SIZE]
  | i2p =>
    simp [NetAddr.serializeV1, hnet, V1_SERIALIZATION_SIZE, ADDR_IPV6_SIZE]
  | cjdns =>
    simp [NetAddr.serializeV1, hnet, V1_SERIALIZATION_SIZE, ADDR_IPV6_SIZE]
  | internal =>
    simp only [NetAddr.WellFormed, hnet, ADDR_INTERNAL_SIZE] at hwf
    simp [NetAddr.serializeV1, hnet, INTERNAL_IN_IPV6_PREFIX, hwf]

/-- Every well-formed known `NetAddr` (`ipv4`/`ipv6`/`onion`/`i2p`/`cjdns`/`internal`)
    serializes to at most 34 bytes (`1 + 1 + 32`) in BIP155 ADDRv2 format. -/
theorem netAddr_v2_wire_le_34 (a : NetAddr) (hwf : a.WellFormed) :
    a.serializeV2.length ≤ 34 := by
  have hv1 := netAddr_v1_exact_16 a hwf
  cases hnet : a.net with
  | unroutable =>
    simp [NetAddr.WellFormed, hnet] at hwf
  | ipv4 =>
    simp only [NetAddr.WellFormed, hnet, ADDR_IPV4_SIZE] at hwf
    simp only [NetAddr.serializeV2, hnet, List.length_cons, List.length_append, hwf]
    have hcs : (ConsensusSer.writeCompactSize (UInt64.ofNat 4)).length = 1 :=
      writeCompactSize_length_eq_1 (by decide)
    omega
  | ipv6 =>
    simp only [NetAddr.WellFormed, hnet, ADDR_IPV6_SIZE] at hwf
    simp only [NetAddr.serializeV2, hnet, List.length_cons, List.length_append, hwf.1]
    have hcs : (ConsensusSer.writeCompactSize (UInt64.ofNat 16)).length = 1 :=
      writeCompactSize_length_eq_1 (by decide)
    omega
  | onion =>
    simp only [NetAddr.WellFormed, hnet, ADDR_TORV3_SIZE] at hwf
    simp only [NetAddr.serializeV2, hnet, List.length_cons, List.length_append, hwf]
    have hcs : (ConsensusSer.writeCompactSize (UInt64.ofNat 32)).length = 1 :=
      writeCompactSize_length_eq_1 (by decide)
    omega
  | i2p =>
    simp only [NetAddr.WellFormed, hnet, ADDR_I2P_SIZE] at hwf
    simp only [NetAddr.serializeV2, hnet, List.length_cons, List.length_append, hwf]
    have hcs : (ConsensusSer.writeCompactSize (UInt64.ofNat 32)).length = 1 :=
      writeCompactSize_length_eq_1 (by decide)
    omega
  | cjdns =>
    simp only [NetAddr.WellFormed, hnet, ADDR_CJDNS_SIZE] at hwf
    simp only [NetAddr.serializeV2, hnet, List.length_cons, List.length_append, hwf]
    have hcs : (ConsensusSer.writeCompactSize (UInt64.ofNat 16)).length = 1 :=
      writeCompactSize_length_eq_1 (by decide)
    omega
  | internal =>
    simp only [NetAddr.serializeV2, hnet, List.length_cons, List.length_append, ADDR_IPV6_SIZE]
    have hcs : (ConsensusSer.writeCompactSize (UInt64.ofNat 16)).length = 1 :=
      writeCompactSize_length_eq_1 (by decide)
    rw [hv1]
    omega

/-- Any raw BIP155 `NetAddr` accepted by `NetAddr.unserializeV2` (including unknown
    networks up to `MAX_ADDRV2_SIZE = 512`) consumes at most `1 + 3 + 512 = 516` bytes. -/
theorem netAddr_v2_unserialize_consumed_le_516 (bs rest : List UInt8) (a : NetAddr)
    (h : NetAddr.unserializeV2 bs = some (a, rest)) :
    rest.length ≤ bs.length ∧ bs.length - rest.length ≤ 516 := by
  unfold NetAddr.unserializeV2 at h
  cases h1 : Common.CompactSize.readBytes bs 1 with
  | none => simp [h1] at h
  | some p1 =>
    rcases p1 with ⟨netBytes, bs1⟩
    simp only [h1, Option.bind_eq_bind, Option.bind_some] at h
    cases h2 : ConsensusSer.readCompactSize bs1 true with
    | none => simp [h2] at h
    | some p2 =>
      rcases p2 with ⟨addrSizeU64, bs2⟩
      simp only [h2, Option.bind_some] at h
      by_cases hgt : addrSizeU64.toNat > MAX_ADDRV2_SIZE
      · simp [hgt] at h
      · simp only [hgt, ↓reduceIte] at h
        have hle512 : addrSizeU64.toNat ≤ 512 := by
          unfold MAX_ADDRV2_SIZE at hgt
          omega
        rcases ConsensusSer.readBytes_some h1 with ⟨hbs, hlen1⟩
        have hbs1 := ConsensusSer.compactSize_canonical bs1 true addrSizeU64 bs2 h2
        have hcs_le : (ConsensusSer.writeCompactSize addrSizeU64).length ≤ 3 :=
          writeCompactSize_length_le_3 (by omega)
        have hbs_len : bs.length =
            1 + (ConsensusSer.writeCompactSize addrSizeU64).length + bs2.length := by
          rw [hbs, hbs1]
          simp [List.length_append, hlen1]
          omega
        split at h
        · cases h
        · cases h3 : Common.CompactSize.readBytes bs2 addrSizeU64.toNat with
          | none => simp [h3] at h
          | some p3 =>
            rcases p3 with ⟨payload, rest'⟩
            simp only [h3, Option.bind_some, Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨_, rfl⟩
            rcases ConsensusSer.readBytes_some h3 with ⟨hbs2, hlen3⟩
            have hbs2_len : bs2.length = addrSizeU64.toNat + rest'.length := by
              rw [hbs2, List.length_append, hlen3]
            omega
        · cases h3 : Common.CompactSize.readBytes bs2 addrSizeU64.toNat with
          | none => simp [h3] at h
          | some p3 =>
            rcases p3 with ⟨payload, rest'⟩
            simp only [h3, Option.bind_some] at h
            have hrest_eq : rest' = rest := by
              split at h
              · simp only [Option.some.injEq, Prod.mk.injEq] at h; exact h.2
              · split at h
                · simp only [Option.some.injEq, Prod.mk.injEq] at h; exact h.2
                · split at h
                  · simp only [Option.some.injEq, Prod.mk.injEq] at h; exact h.2
                  · simp only [Option.some.injEq, Prod.mk.injEq] at h; exact h.2
            subst hrest_eq
            rcases ConsensusSer.readBytes_some h3 with ⟨hbs2, hlen3⟩
            have hbs2_len : bs2.length = addrSizeU64.toNat + rest'.length := by
              rw [hbs2, List.length_append, hlen3]
            omega

/-- Every well-formed `Address` serializes to exactly 30 bytes (`4 + 8 + 16 + 2`)
    in ADDRv1 format with timestamp. -/
theorem address_v1_exact_30 (a : Address) (hwf : a.WellFormed) :
    (a.serialize false true).length = 30 := by
  unfold Address.serialize Service.serialize
  simp only [↓reduceIte, Bool.false_eq_true, List.length_append,
    show ∀ x : UInt32, (Bytes.le32bytes x).length = 4 from fun _ => rfl,
    show ∀ x : UInt64, (Bytes.le64bytes x).length = 8 from fun _ => rfl,
    show ∀ p : UInt16, (be16bytes p).length = 2 from fun _ => rfl]
  have hv1 := netAddr_v1_exact_16 a.service.addr hwf
  omega

/-- Every well-formed known `Address` serializes to at most 49 bytes (`4 + 9 + 34 + 2`)
    in BIP155 ADDRv2 format with timestamp. -/
theorem address_v2_known_le_49 (a : Address) (hwf : a.WellFormed) :
    (a.serialize true true).length ≤ 49 := by
  unfold Address.serialize Service.serialize
  simp only [↓reduceIte, List.length_append,
    show ∀ x : UInt32, (Bytes.le32bytes x).length = 4 from fun _ => rfl,
    show ∀ p : UInt16, (be16bytes p).length = 2 from fun _ => rfl]
  have hcs := ConsensusSer.compactSize_len_le_9 a.services
  have hv2 := netAddr_v2_wire_le_34 a.service.addr hwf
  omega

/-- Any raw BIP155 `CAddress` (with timestamp, up to 9-byte `CompactSize` services,
    up to 516-byte unknown-network address, and 2-byte big-endian port) accepted by
    `Address.unserialize` consumes at most `4 + 9 + 516 + 2 = 531` bytes. -/
theorem address_v2_any_consumed_le_531 (bs rest : List UInt8) (a : Address)
    (h : Address.unserialize bs true true = some (a, rest)) :
    rest.length ≤ bs.length ∧ bs.length - rest.length ≤ 531 := by
  unfold Address.unserialize Service.unserialize at h
  simp only [↓reduceIte] at h
  cases htime : ConsensusSer.readUInt32LE bs with
  | none => simp [htime] at h
  | some p1 =>
    rcases p1 with ⟨time, bs1⟩
    simp only [htime, Option.bind_eq_bind, Option.bind_some] at h
    cases hsvc : ConsensusSer.readCompactSize bs1 false with
    | none => simp [hsvc] at h
    | some p2 =>
      rcases p2 with ⟨services, bs2⟩
      simp only [hsvc, Option.bind_some] at h
      cases haddr : NetAddr.unserializeV2 bs2 with
      | none => simp [haddr] at h
      | some p3 =>
        rcases p3 with ⟨addr, bs3⟩
        simp only [haddr, Option.bind_some] at h
        cases hport : readUInt16BE bs3 with
        | none => simp [hport] at h
        | some p4 =>
          rcases p4 with ⟨port, rest'⟩
          simp only [hport, Option.bind_some, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨_, rfl⟩
          have hbs := ConsensusSer.readUInt32LE_some htime
          have hbs_len : bs.length = 4 + bs1.length := by
            rw [hbs, List.length_append]
            rfl
          have hbs1 := ConsensusSer.compactSize_canonical bs1 false services bs2 hsvc
          have hcs_le := ConsensusSer.compactSize_len_le_9 services
          have hbs1_len : bs1.length =
              (ConsensusSer.writeCompactSize services).length + bs2.length := by
            rw [hbs1, List.length_append]
          rcases netAddr_v2_unserialize_consumed_le_516 bs2 bs3 addr haddr with ⟨hle3, hdiff3⟩
          have hbs3_len := readUInt16BE_some hport
          omega

/-- A `MAX_ADDR_TO_SEND` (1,000) `ADDRV2` message of well-formed known addresses
    serializes to at most `3 + 1000 * 49 = 49,003` bytes (`< MAX_PROTOCOL_MESSAGE_LENGTH`). -/
theorem addrv2_1000_known_msg_le (addrs : List Address)
    (hlen : addrs.length ≤ MAX_ADDR_TO_SEND)
    (hwf : ∀ a ∈ addrs, a.WellFormed) :
    (serializeAddrV2Msg addrs).length ≤ 49003 ∧
    (serializeAddrV2Msg addrs).length < MAX_PROTOCOL_MESSAGE_LENGTH := by
  unfold serializeAddrV2Msg
  rw [List.length_append]
  have hnat : (UInt64.ofNat addrs.length).toNat = addrs.length := by
    rw [UInt64.toNat_ofNat']
    exact Nat.mod_eq_of_lt (by unfold MAX_ADDR_TO_SEND at hlen; omega)
  have hcs : (ConsensusSer.writeCompactSize (UInt64.ofNat addrs.length)).length ≤ 3 :=
    writeCompactSize_length_le_3 (by unfold MAX_ADDR_TO_SEND at hlen; omega)
  have hbody := serializeList_length_le_mul
    (P := Address.WellFormed) (f := fun a => a.serialize true true) (k := 49)
    address_v2_known_le_49 addrs hwf
  unfold MAX_ADDR_TO_SEND MAX_PROTOCOL_MESSAGE_LENGTH at *
  omega

/-- Any raw `ADDRV2` message accepted by `unserializeAddrV2Msg` (up to `MAX_ADDR_TO_SEND = 1,000`
    entries, even with worst-case 512-byte unknown-network addresses) consumes at most
    `3 + 1000 * 531 = 531,003` bytes (`< MAX_PROTOCOL_MESSAGE_LENGTH`). -/
theorem addrv2_1000_raw_consumed_le (bs rest : List UInt8) (addrs : List Address)
    (h : unserializeAddrV2Msg bs = some (addrs, rest)) :
    rest.length ≤ bs.length ∧
    bs.length - rest.length ≤ 531003 ∧
    bs.length - rest.length < MAX_PROTOCOL_MESSAGE_LENGTH := by
  unfold unserializeAddrV2Msg at h
  cases hcnt : ConsensusSer.readCompactSize bs true with
  | none => simp [hcnt] at h
  | some p1 =>
    rcases p1 with ⟨count, bs1⟩
    simp only [hcnt, Option.bind_eq_bind, Option.bind_some] at h
    by_cases hgt : count.toNat > MAX_ADDR_TO_SEND
    · simp [hgt] at h
    · simp only [hgt, ↓reduceIte] at h
      have hcnt_le : count.toNat ≤ MAX_ADDR_TO_SEND := by omega
      have hbs := ConsensusSer.compactSize_canonical bs true count bs1 hcnt
      have hcs : (ConsensusSer.writeCompactSize count).length ≤ 3 :=
        writeCompactSize_length_le_3 (by unfold MAX_ADDR_TO_SEND at hcnt_le; omega)
      have hbs_len : bs.length = (ConsensusSer.writeCompactSize count).length + bs1.length := by
        rw [hbs, List.length_append]
      rcases readList_consumed_le_mul
        (g := fun s => Address.unserialize s true true) (k := 531)
        address_v2_any_consumed_le_531 count.toNat bs1 rest addrs h with ⟨hle1, hdiff1⟩
      unfold MAX_ADDR_TO_SEND MAX_PROTOCOL_MESSAGE_LENGTH at *
      omega

/-- Combined `MAX_ADDR_TO_SEND` (1,000) `ADDRV2` message ceiling:
    valid known addresses fit in `49,003` bytes, worst-case 512-byte unknown-network
    entries fit in `531,003` bytes, and both are strictly below `MAX_PROTOCOL_MESSAGE_LENGTH`. -/
theorem addrv2_1000_msg_le :
    (∀ addrs : List Address, addrs.length ≤ MAX_ADDR_TO_SEND →
      (∀ a ∈ addrs, a.WellFormed) →
      (serializeAddrV2Msg addrs).length ≤ 49003) ∧
    (∀ bs rest : List UInt8, ∀ addrs : List Address,
      unserializeAddrV2Msg bs = some (addrs, rest) →
      rest.length ≤ bs.length ∧ bs.length - rest.length ≤ 531003) ∧
    ADDRV2_1000_MAX_BYTES < MAX_PROTOCOL_MESSAGE_LENGTH := by
  refine ⟨fun addrs hlen hwf => (addrv2_1000_known_msg_le addrs hlen hwf).1, ?_, ?_⟩
  · intro bs rest addrs h
    have hres := addrv2_1000_raw_consumed_le bs rest addrs h
    exact ⟨hres.1, hres.2.1⟩
  · unfold ADDRV2_1000_MAX_BYTES MAX_PROTOCOL_MESSAGE_LENGTH
    omega

/-! ### 2. Envelope & locator exact ceilings -/

/-- Every well-formed V1 P2P `MessageHeader` serializes to exactly 24 bytes. -/
theorem messageHeader_exact_24 (h : MessageHeader) (hwf : h.WellFormed) :
    h.serialize.length = 24 := by
  rcases hwf with ⟨hmagic, htype, hcsum⟩
  unfold MessageHeader.serialize
  simp only [List.length_append, hmagic, htype, hcsum,
    show ∀ x : UInt32, (Bytes.le32bytes x).length = 4 from fun _ => rfl]
  rfl

/-- Every well-formed `Inv` entry serializes to exactly 36 bytes (`4 + 32`). -/
theorem inv_exact_36 (inv : Inv) (hwf : inv.WellFormed) :
    inv.serialize.length = 36 := by
  unfold Inv.WellFormed HASH_SIZE at hwf
  unfold Inv.serialize
  simp only [List.length_append, hwf,
    show ∀ x : UInt32, (Bytes.le32bytes x).length = 4 from fun _ => rfl]

/-- A `MAX_INV_SZ` (50,000) `CInv` message serializes to exactly `3 + 50000 * 36 = 1,800,003`
    bytes, strictly below `MAX_PROTOCOL_MESSAGE_LENGTH` (`4,000,000`). -/
theorem inv_50000_msg_exact (invs : List Inv)
    (hlen : invs.length = MAX_INV_SZ)
    (hwf : ∀ inv ∈ invs, inv.WellFormed) :
    (serializeInvMsg invs).length = 1800003 ∧
    (serializeInvMsg invs).length < MAX_PROTOCOL_MESSAGE_LENGTH := by
  unfold serializeInvMsg
  rw [List.length_append]
  have hnat : (UInt64.ofNat invs.length).toNat = 50000 := by
    rw [hlen, MAX_INV_SZ, UInt64.toNat_ofNat']
  have hcs : (ConsensusSer.writeCompactSize (UInt64.ofNat invs.length)).length = 3 :=
    writeCompactSize_length_eq_3 (by omega) (by omega)
  have hbody := serializeList_length_eq_mul
    (P := Inv.WellFormed) (f := Inv.serialize) (k := 36)
    inv_exact_36 invs hwf
  unfold MAX_INV_SZ MAX_PROTOCOL_MESSAGE_LENGTH at *
  omega

/-- Any `CInv` message with at most `MAX_INV_SZ` (50,000) well-formed entries fits in
    at most `1,800,003` bytes (`< MAX_PROTOCOL_MESSAGE_LENGTH`). -/
theorem inv_msg_le_1800003 (invs : List Inv)
    (hlen : invs.length ≤ MAX_INV_SZ)
    (hwf : ∀ inv ∈ invs, inv.WellFormed) :
    (serializeInvMsg invs).length ≤ 1800003 ∧
    (serializeInvMsg invs).length < MAX_PROTOCOL_MESSAGE_LENGTH := by
  unfold serializeInvMsg
  rw [List.length_append]
  have hnat : (UInt64.ofNat invs.length).toNat = invs.length := by
    rw [UInt64.toNat_ofNat']
    exact Nat.mod_eq_of_lt (by unfold MAX_INV_SZ at hlen; omega)
  have hcs : (ConsensusSer.writeCompactSize (UInt64.ofNat invs.length)).length ≤ 3 :=
    writeCompactSize_length_le_3 (by unfold MAX_INV_SZ at hlen; omega)
  have hbody := serializeList_length_eq_mul
    (P := Inv.WellFormed) (f := Inv.serialize) (k := 36)
    inv_exact_36 invs hwf
  unfold MAX_INV_SZ MAX_PROTOCOL_MESSAGE_LENGTH at *
  omega

/-- Every well-formed `BlockLocator` within `MAX_LOCATOR_SZ` (`101`) serializes to
    at most `4 + 1 + 101 * 32 = 3,237` bytes. -/
theorem blockLocator_101_le_3237 (loc : BlockLocator)
    (hwf : loc.WellFormed) (hlim : loc.isWithinLimit = true) :
    loc.serialize.length ≤ 3237 := by
  have hlen : loc.vHave.length ≤ MAX_LOCATOR_SZ := by
    unfold BlockLocator.isWithinLimit at hlim
    exact decide_eq_true_eq.mp hlim
  unfold BlockLocator.serialize
  simp only [List.length_append,
    show ∀ x : UInt32, (Bytes.le32bytes x).length = 4 from fun _ => rfl]
  have hnat : (UInt64.ofNat loc.vHave.length).toNat = loc.vHave.length := by
    rw [UInt64.toNat_ofNat']
    exact Nat.mod_eq_of_lt (by unfold MAX_LOCATOR_SZ at hlen; omega)
  have hcs : (ConsensusSer.writeCompactSize (UInt64.ofNat loc.vHave.length)).length = 1 :=
    writeCompactSize_length_eq_1 (by unfold MAX_LOCATOR_SZ at hlen; omega)
  have hbody := serializeList_length_eq_mul
    (P := fun h : List UInt8 => h.length = HASH_SIZE) (f := id) (k := 32)
    (fun h hh => hh) loc.vHave hwf.2
  unfold MAX_LOCATOR_SZ at hlen
  omega

theorem netAddr_v2_unserialize_consumed_bound (bs rest : List UInt8) (a : NetAddr)
    (h : NetAddr.unserializeV2 bs = some (a, rest)) :
    bs.length - rest.length ≤ 516 :=
  (netAddr_v2_unserialize_consumed_le_516 bs rest a h).2

theorem address_v2_any_consumed_bound (bs rest : List UInt8) (a : Address)
    (h : Address.unserialize bs true true = some (a, rest)) :
    bs.length - rest.length ≤ 531 :=
  (address_v2_any_consumed_le_531 bs rest a h).2

theorem addrv2_1000_known_msg_bound (addrs : List Address)
    (h : addrs.length ≤ MAX_ADDR_TO_SEND ∧ ∀ a ∈ addrs, a.WellFormed) :
    (serializeAddrV2Msg addrs).length ≤ 49003 :=
  (addrv2_1000_known_msg_le addrs h.1 h.2).1

theorem addrv2_1000_raw_consumed_bound (bs rest : List UInt8) (addrs : List Address)
    (h : unserializeAddrV2Msg bs = some (addrs, rest)) :
    bs.length - rest.length ≤ 531003 :=
  (addrv2_1000_raw_consumed_le bs rest addrs h).2.1

theorem blockLocator_101_bound (loc : BlockLocator)
    (h : loc.WellFormed ∧ loc.isWithinLimit = true) :
    loc.serialize.length ≤ 3237 :=
  blockLocator_101_le_3237 loc h.1 h.2

theorem inv_msg_bound (invs : List Inv)
    (h : invs.length ≤ MAX_INV_SZ ∧ ∀ inv ∈ invs, inv.WellFormed) :
    (serializeInvMsg invs).length ≤ 1800003 :=
  (inv_msg_le_1800003 invs h.1 h.2).1

end NetSer
