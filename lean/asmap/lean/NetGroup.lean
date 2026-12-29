import Asmap

open Asmap

namespace NetGroup

inductive NetKind where
  | unroutable
  | ipv4
  | ipv6
  | onion
  | i2p
  | cjdns
  | internal
  deriving DecidableEq, Repr, BEq

def netKindCode : NetKind → UInt8
  | .unroutable => 0
  | .ipv4 => 1
  | .ipv6 => 2
  | .onion => 3
  | .i2p => 4
  | .cjdns => 5
  | .internal => 6

def decodeNetKind (c : UInt8) : Option NetKind :=
  match c with
  | 0 => some .unroutable
  | 1 => some .ipv4
  | 2 => some .ipv6
  | 3 => some .onion
  | 4 => some .i2p
  | 5 => some .cjdns
  | 6 => some .internal
  | _ => none

structure NetAddr where
  net : NetKind
  bytes : ByteArray

def byteAt (b : ByteArray) (i : Nat) : UInt8 :=
  if h : i < b.size then b[i] else 0

def hasPrefixAux (b : ByteArray) (i : Nat) : List UInt8 → Bool
  | [] => true
  | x :: xs =>
    if h : i < b.size then
      if b[i] == x then hasPrefixAux b (i + 1) xs else false
    else false

def hasPrefix (b : ByteArray) (pre : List UInt8) : Bool :=
  hasPrefixAux b 0 pre

def isAllZero (b : ByteArray) (n : Nat) : Bool :=
  b.size == n && (List.range n).all (fun i => byteAt b i == 0)

def isIPv6Loopback (b : ByteArray) : Bool :=
  b.size == 16 &&
  (List.range 15).all (fun i => byteAt b i == 0) &&
  byteAt b 15 == 1

def isRFC1918 (a : NetAddr) : Bool :=
  a.net == .ipv4 &&
  (byteAt a.bytes 0 == 10 ||
   (byteAt a.bytes 0 == 192 && byteAt a.bytes 1 == 168) ||
   (byteAt a.bytes 0 == 172 && byteAt a.bytes 1 ≥ 16 && byteAt a.bytes 1 ≤ 31))

def isRFC2544 (a : NetAddr) : Bool :=
  a.net == .ipv4 && byteAt a.bytes 0 == 198 &&
  (byteAt a.bytes 1 == 18 || byteAt a.bytes 1 == 19)

def isRFC3927 (a : NetAddr) : Bool :=
  a.net == .ipv4 && hasPrefix a.bytes [169, 254]

def isRFC6598 (a : NetAddr) : Bool :=
  a.net == .ipv4 && byteAt a.bytes 0 == 100 &&
  byteAt a.bytes 1 ≥ 64 && byteAt a.bytes 1 ≤ 127

def isRFC5737 (a : NetAddr) : Bool :=
  a.net == .ipv4 &&
  (hasPrefix a.bytes [192, 0, 2] ||
   hasPrefix a.bytes [198, 51, 100] ||
   hasPrefix a.bytes [203, 0, 113])

def isRFC3849 (a : NetAddr) : Bool :=
  a.net == .ipv6 && hasPrefix a.bytes [0x20, 0x01, 0x0d, 0xb8]

def isRFC9637 (a : NetAddr) : Bool :=
  a.net == .ipv6 && hasPrefix a.bytes [0x3f, 0xff] &&
  (byteAt a.bytes 2 &&& 0xf0) == 0x00

def isRFC3964 (a : NetAddr) : Bool :=
  a.net == .ipv6 && hasPrefix a.bytes [0x20, 0x02]

def isRFC6052 (a : NetAddr) : Bool :=
  a.net == .ipv6 && hasPrefix a.bytes [0x00, 0x64, 0xff, 0x9b, 0, 0, 0, 0, 0, 0, 0, 0]

def isRFC4380 (a : NetAddr) : Bool :=
  a.net == .ipv6 && hasPrefix a.bytes [0x20, 0x01, 0x00, 0x00]

def isRFC4862 (a : NetAddr) : Bool :=
  a.net == .ipv6 && hasPrefix a.bytes [0xfe, 0x80, 0, 0, 0, 0, 0, 0]

def isRFC4193 (a : NetAddr) : Bool :=
  a.net == .ipv6 && (byteAt a.bytes 0 &&& 0xfe) == 0xfc

def isRFC6145 (a : NetAddr) : Bool :=
  a.net == .ipv6 && hasPrefix a.bytes [0, 0, 0, 0, 0, 0, 0, 0, 0xff, 0xff, 0, 0]

def isRFC4843 (a : NetAddr) : Bool :=
  a.net == .ipv6 && hasPrefix a.bytes [0x20, 0x01, 0x00] &&
  (byteAt a.bytes 3 &&& 0xf0) == 0x10

def isRFC7343 (a : NetAddr) : Bool :=
  a.net == .ipv6 && hasPrefix a.bytes [0x20, 0x01, 0x00] &&
  (byteAt a.bytes 3 &&& 0xf0) == 0x20

def isHeNet (a : NetAddr) : Bool :=
  a.net == .ipv6 && hasPrefix a.bytes [0x20, 0x01, 0x04, 0x70]

def isLocal (a : NetAddr) : Bool :=
  (a.net == .ipv4 && (byteAt a.bytes 0 == 127 || byteAt a.bytes 0 == 0)) ||
  (a.net == .ipv6 && isIPv6Loopback a.bytes)

def isValid (a : NetAddr) : Bool :=
  a.net != .unroutable &&
  !(a.net == .ipv6 && isAllZero a.bytes 16) &&
  !(a.net == .cjdns && byteAt a.bytes 0 != 0xfc) &&
  !isRFC3849 a &&
  !isRFC9637 a &&
  a.net != .internal &&
  !(a.net == .ipv4 &&
    (isAllZero a.bytes 4 ||
     (byteAt a.bytes 0 == 0xff && byteAt a.bytes 1 == 0xff &&
      byteAt a.bytes 2 == 0xff && byteAt a.bytes 3 == 0xff)))

def isRoutable (a : NetAddr) : Bool :=
  isValid a &&
  !(isRFC1918 a || isRFC2544 a || isRFC3927 a || isRFC4862 a ||
    isRFC6598 a || isRFC5737 a || isRFC4193 a || isRFC4843 a ||
    isRFC7343 a || isLocal a || a.net == .internal)

def hasLinkedIPv4 (a : NetAddr) : Bool :=
  isRoutable a && (a.net == .ipv4 || isRFC6145 a || isRFC6052 a || isRFC3964 a || isRFC4380 a)

def getLinkedIPv4Bytes (a : NetAddr) : List UInt8 :=
  if a.net == .ipv4 then
    [byteAt a.bytes 0, byteAt a.bytes 1, byteAt a.bytes 2, byteAt a.bytes 3]
  else if isRFC6052 a || isRFC6145 a then
    [byteAt a.bytes 12, byteAt a.bytes 13, byteAt a.bytes 14, byteAt a.bytes 15]
  else if isRFC3964 a then
    [byteAt a.bytes 2, byteAt a.bytes 3, byteAt a.bytes 4, byteAt a.bytes 5]
  else
    [~~~(byteAt a.bytes 12), ~~~(byteAt a.bytes 13), ~~~(byteAt a.bytes 14), ~~~(byteAt a.bytes 15)]

def getNetClass (a : NetAddr) : UInt8 :=
  if a.net == .internal then 6
  else if !isRoutable a then 0
  else if hasLinkedIPv4 a then 1
  else netKindCode a.net

def usingAsmap (asmap : ByteArray) : Bool :=
  asmap.size > 0

def ipv4InIpv6Prefix : List UInt8 :=
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0xff, 0xff]

def getMappedAS (asmap : ByteArray) (a : NetAddr) : UInt32 :=
  let nc := getNetClass a
  if !usingAsmap asmap || (nc != 1 && nc != 2) then
    0
  else
    let ip16 : ByteArray :=
      if hasLinkedIPv4 a then
        ByteArray.mk (ipv4InIpv6Prefix ++ getLinkedIPv4Bytes a).toArray
      else
        a.bytes
    match interpret asmap ip16 with
    | some asn => asn
    | none => 0

def encodeAsnLE (asn : UInt32) : List UInt8 :=
  [asn.toUInt8, (asn >>> 8).toUInt8, (asn >>> 16).toUInt8, (asn >>> 24).toUInt8]

def maskLast4 (b : UInt8) : UInt8 :=
  b ||| 0x0f

def getGroup (asmap : ByteArray) (a : NetAddr) : List UInt8 :=
  let asn := getMappedAS asmap a
  if asn != 0 then
    2 :: encodeAsnLE asn
  else
    let nc := getNetClass a
    if isLocal a then
      [nc]
    else if a.net == .internal then
      nc :: (List.range 10).map (fun i => byteAt a.bytes i)
    else if !isRoutable a then
      [nc]
    else if hasLinkedIPv4 a then
      match getLinkedIPv4Bytes a with
      | b0 :: b1 :: _ => [nc, b0, b1]
      | _ => [nc]
    else if a.net == .onion || a.net == .i2p then
      [nc, maskLast4 (byteAt a.bytes 0)]
    else if a.net == .cjdns then
      [nc, byteAt a.bytes 0, maskLast4 (byteAt a.bytes 1)]
    else if isHeNet a then
      [nc, byteAt a.bytes 0, byteAt a.bytes 1, byteAt a.bytes 2, byteAt a.bytes 3, maskLast4 (byteAt a.bytes 4)]
    else
      [nc, byteAt a.bytes 0, byteAt a.bytes 1, byteAt a.bytes 2, byteAt a.bytes 3]

theorem usingAsmap_iff (asmap : ByteArray) :
    usingAsmap asmap = true ↔ asmap.size > 0 := by
  unfold usingAsmap
  simp

theorem getMappedAS_when_not_usingAsmap (asmap : ByteArray) (a : NetAddr)
    (h : usingAsmap asmap = false) :
    getMappedAS asmap a = 0 := by
  unfold getMappedAS
  simp [h]

theorem getMappedAS_empty (a : NetAddr) : getMappedAS ByteArray.empty a = 0 :=
  getMappedAS_when_not_usingAsmap ByteArray.empty a rfl

theorem getMappedAS_non_clearnet (asmap : ByteArray) (a : NetAddr)
    (h1 : getNetClass a ≠ 1) (h2 : getNetClass a ≠ 2) :
    getMappedAS asmap a = 0 := by
  unfold getMappedAS
  have hne1 : (getNetClass a != 1) = true := bne_iff_ne.mpr h1
  have hne2 : (getNetClass a != 2) = true := bne_iff_ne.mpr h2
  simp [hne1, hne2]

theorem getGroup_mapped_format (asmap : ByteArray) (a : NetAddr)
    (h : getMappedAS asmap a ≠ 0) :
    getGroup asmap a = 2 :: encodeAsnLE (getMappedAS asmap a) ∧ (getGroup asmap a).length = 5 := by
  unfold getGroup
  have hne : (getMappedAS asmap a != 0) = true := bne_iff_ne.mpr h
  simp [hne, encodeAsnLE]

theorem getGroup_same_as_same_group (asmap : ByteArray) (a b : NetAddr)
    (h1 : getMappedAS asmap a ≠ 0) (h2 : getMappedAS asmap a = getMappedAS asmap b) :
    getGroup asmap a = getGroup asmap b := by
  have hb : getMappedAS asmap b ≠ 0 := by rw [← h2]; exact h1
  rw [(getGroup_mapped_format asmap a h1).1, (getGroup_mapped_format asmap b hb).1, h2]

theorem hasLinkedIPv4_implies_routable (a : NetAddr) (h : hasLinkedIPv4 a = true) :
    isRoutable a = true := by
  unfold hasLinkedIPv4 at h
  simp only [Bool.and_eq_true] at h
  exact h.1

theorem isRoutable_implies_not_internal (a : NetAddr) (h : isRoutable a = true) :
    (a.net == .internal) = false := by
  unfold isRoutable isValid at h
  cases hn : a.net <;> simp_all

theorem isRoutable_implies_not_local (a : NetAddr) (h : isRoutable a = true) :
    isLocal a = false := by
  unfold isRoutable at h
  cases hl : isLocal a <;> simp_all

theorem hasLinkedIPv4_netClass (a : NetAddr) (h : hasLinkedIPv4 a = true) :
    getNetClass a = 1 := by
  have hr := hasLinkedIPv4_implies_routable a h
  have hi := isRoutable_implies_not_internal a hr
  unfold getNetClass
  simp [hi, hr, h]

theorem getGroup_linked_ipv4_equiv (asmap : ByteArray) (a b : NetAddr)
    (ha : hasLinkedIPv4 a = true) (hb : hasLinkedIPv4 b = true)
    (heq : getLinkedIPv4Bytes a = getLinkedIPv4Bytes b) :
    getMappedAS asmap a = getMappedAS asmap b ∧ getGroup asmap a = getGroup asmap b := by
  have nca := hasLinkedIPv4_netClass a ha
  have ncb := hasLinkedIPv4_netClass b hb
  have hasEq : getMappedAS asmap a = getMappedAS asmap b := by
    unfold getMappedAS
    simp [nca, ncb, ha, hb, heq]
  refine ⟨hasEq, ?_⟩
  by_cases h0 : getMappedAS asmap a = 0
  · have hb0 : getMappedAS asmap b = 0 := by rw [← hasEq]; exact h0
    have hra := hasLinkedIPv4_implies_routable a ha
    have hrb := hasLinkedIPv4_implies_routable b hb
    have hia := isRoutable_implies_not_internal a hra
    have hib := isRoutable_implies_not_internal b hrb
    have hla := isRoutable_implies_not_local a hra
    have hlb := isRoutable_implies_not_local b hrb
    unfold getGroup
    simp [h0, hb0, nca, ncb, hra, hrb, hia, hib, hla, hlb, ha, hb, heq]
  · exact getGroup_same_as_same_group asmap a b h0 hasEq

theorem getGroup_unmapped_head (asmap : ByteArray) (a : NetAddr)
    (h : getMappedAS asmap a = 0) :
    (getGroup asmap a).head? = some (getNetClass a) := by
  unfold getGroup
  simp only [h, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  by_cases h1 : isLocal a = true
  · simp [h1]
  · simp only [h1]
    by_cases h2 : (a.net == .internal) = true
    · simp [h2]
    · simp only [h2]
      by_cases h3 : (!isRoutable a) = true
      · simp [h3]
      · simp only [h3]
        by_cases h4 : hasLinkedIPv4 a = true
        · simp only [h4, ↓reduceIte]
          cases getLinkedIPv4Bytes a with
          | nil => rfl
          | cons b0 rest =>
            cases rest with
            | nil => rfl
            | cons b1 _ => rfl
        · simp only [h4]
          by_cases h5 : (a.net == .onion || a.net == .i2p) = true
          · simp [h5]
          · simp only [h5]
            by_cases h6 : (a.net == .cjdns) = true
            · simp [h6]
            · simp only [h6]
              by_cases h7 : isHeNet a = true
              · simp [h7]
              · simp [h7]

theorem getGroup_unmapped_network_isolation (asmap : ByteArray) (a b : NetAddr)
    (ha : getMappedAS asmap a = 0) (hb : getMappedAS asmap b = 0)
    (heq : getGroup asmap a = getGroup asmap b) :
    getNetClass a = getNetClass b := by
  have h1 := getGroup_unmapped_head asmap a ha
  have h2 := getGroup_unmapped_head asmap b hb
  rw [heq] at h1
  rw [h1] at h2
  exact Option.some.inj h2

theorem getGroup_non_clearnet_isolation (asmap : ByteArray) (a b : NetAddr)
    (ha1 : getNetClass a ≠ 1) (ha2 : getNetClass a ≠ 2)
    (heq : getGroup asmap a = getGroup asmap b) :
    getNetClass a = getNetClass b := by
  have ha0 := getMappedAS_non_clearnet asmap a ha1 ha2
  by_cases hb0 : getMappedAS asmap b = 0
  · exact getGroup_unmapped_network_isolation asmap a b ha0 hb0 heq
  · have hfa := getGroup_unmapped_head asmap a ha0
    have hfb := (getGroup_mapped_format asmap b hb0).1
    rw [heq, hfb] at hfa
    simp only [List.head?_cons, Option.some.injEq] at hfa
    exact absurd hfa.symm ha2

theorem getGroup_internal_format (asmap : ByteArray) (a : NetAddr)
    (hint : a.net = .internal) :
    (getGroup asmap a).length = 11 ∧ (getGroup asmap a).head? = some 6 := by
  have heqI : (a.net == .internal) = true := by rw [hint]; decide
  have hne4 : (a.net == .ipv4) = false := by rw [hint]; decide
  have hne6 : (a.net == .ipv6) = false := by rw [hint]; decide
  have hnc : getNetClass a = 6 := by
    unfold getNetClass
    simp [heqI]
  have has0 : getMappedAS asmap a = 0 := by
    apply getMappedAS_non_clearnet asmap a
    · rw [hnc]; decide
    · rw [hnc]; decide
  have hloc : isLocal a = false := by
    unfold isLocal
    simp [hne4, hne6]
  unfold getGroup
  simp [has0, hnc, hloc, heqI]

theorem getGroup_unroutable (asmap : ByteArray) (a : NetAddr)
    (hu : a.net = .unroutable) :
    getMappedAS asmap a = 0 ∧ getGroup asmap a = [0] := by
  have hneU : (a.net != .unroutable) = false := by rw [hu]; decide
  have hneI : (a.net == .internal) = false := by rw [hu]; decide
  have hne4 : (a.net == .ipv4) = false := by rw [hu]; decide
  have hne6 : (a.net == .ipv6) = false := by rw [hu]; decide
  have hv : isValid a = false := by
    unfold isValid
    simp [hneU]
  have hnr : isRoutable a = false := by
    unfold isRoutable
    simp [hv]
  have hnc : getNetClass a = 0 := by
    unfold getNetClass
    simp [hneI, hnr]
  have has0 : getMappedAS asmap a = 0 := by
    apply getMappedAS_non_clearnet asmap a
    · rw [hnc]; decide
    · rw [hnc]; decide
  have hloc : isLocal a = false := by
    unfold isLocal
    simp [hne4, hne6]
  refine ⟨has0, ?_⟩
  unfold getGroup
  simp [has0, hnc, hloc, hneI, hnr]

theorem maskLast4_low_nibble (b : UInt8) :
    (maskLast4 b &&& 0x0f) = 0x0f := by
  unfold maskLast4
  apply UInt8.toBitVec_inj.mp
  apply BitVec.eq_of_getElem_eq
  intro i hi
  simp only [UInt8.toBitVec_and, UInt8.toBitVec_or, BitVec.getElem_and, BitVec.getElem_or]
  cases b.toBitVec[i] <;> cases (UInt8.toBitVec 0x0f)[i] <;> rfl

theorem getMappedAS_usingAsmap_ipv4 (asmap : ByteArray) (a : NetAddr)
    (hu : usingAsmap asmap = true) (hv4 : hasLinkedIPv4 a = true) :
    getMappedAS asmap a =
      (interpret asmap (ByteArray.mk (ipv4InIpv6Prefix ++ getLinkedIPv4Bytes a).toArray)).getD 0 := by
  have hnc := hasLinkedIPv4_netClass a hv4
  unfold getMappedAS
  simp only [hu, Bool.not_true, hnc, bne_self_eq_false, Bool.false_and, Bool.false_or,
    Bool.false_eq_true, ↓reduceIte, hv4]
  cases interpret asmap (ByteArray.mk (ipv4InIpv6Prefix ++ getLinkedIPv4Bytes a).toArray) <;> rfl

theorem getMappedAS_usingAsmap_ipv6 (asmap : ByteArray) (a : NetAddr)
    (hu : usingAsmap asmap = true) (hnc : getNetClass a = 2) :
    getMappedAS asmap a = (interpret asmap a.bytes).getD 0 := by
  have hno4 : hasLinkedIPv4 a = false := by
    cases h : hasLinkedIPv4 a with
    | false => rfl
    | true =>
      have h1 := hasLinkedIPv4_netClass a h
      rw [h1] at hnc
      cases hnc
  unfold getMappedAS
  simp only [hu, Bool.not_true, hnc, bne_self_eq_false, Bool.and_false, Bool.false_or,
    Bool.false_eq_true, ↓reduceIte, hno4]
  cases interpret asmap a.bytes <;> rfl

theorem getGroup_usingAsmap_dispatches_interpret_ipv4 (asmap : ByteArray) (a : NetAddr) (asn : UInt32)
    (hu : usingAsmap asmap = true) (hv4 : hasLinkedIPv4 a = true)
    (hi : interpret asmap (ByteArray.mk (ipv4InIpv6Prefix ++ getLinkedIPv4Bytes a).toArray) = some asn)
    (hnz : asn ≠ 0) :
    getGroup asmap a = 2 :: encodeAsnLE asn := by
  have hasEq : getMappedAS asmap a = asn := by
    rw [getMappedAS_usingAsmap_ipv4 asmap a hu hv4, hi]
    rfl
  have hne : getMappedAS asmap a ≠ 0 := by rw [hasEq]; exact hnz
  rw [(getGroup_mapped_format asmap a hne).1, hasEq]

theorem getGroup_usingAsmap_dispatches_interpret_ipv6 (asmap : ByteArray) (a : NetAddr) (asn : UInt32)
    (hu : usingAsmap asmap = true) (hnc : getNetClass a = 2)
    (hi : interpret asmap a.bytes = some asn) (hnz : asn ≠ 0) :
    getGroup asmap a = 2 :: encodeAsnLE asn := by
  have hasEq : getMappedAS asmap a = asn := by
    rw [getMappedAS_usingAsmap_ipv6 asmap a hu hnc, hi]
    rfl
  have hne : getMappedAS asmap a ≠ 0 := by rw [hasEq]; exact hnz
  rw [(getGroup_mapped_format asmap a hne).1, hasEq]

theorem getGroup_unmapped_ipv4_slash16 (asmap : ByteArray) (a : NetAddr)
    (has0 : getMappedAS asmap a = 0) (hv4 : hasLinkedIPv4 a = true) :
    getGroup asmap a = 1 :: (getLinkedIPv4Bytes a).take 2 := by
  have hnc := hasLinkedIPv4_netClass a hv4
  have hr := hasLinkedIPv4_implies_routable a hv4
  have hi := isRoutable_implies_not_internal a hr
  have hl := isRoutable_implies_not_local a hr
  have h4 : ∃ b0 b1 b2 b3, getLinkedIPv4Bytes a = [b0, b1, b2, b3] := by
    unfold getLinkedIPv4Bytes
    by_cases h1 : (a.net == .ipv4) = true
    · simp only [h1, ↓reduceIte]; exact ⟨_, _, _, _, rfl⟩
    · simp only [h1, Bool.false_eq_true, ↓reduceIte]
      by_cases h2 : (isRFC6052 a || isRFC6145 a) = true
      · simp only [h2, ↓reduceIte]; exact ⟨_, _, _, _, rfl⟩
      · simp only [h2, Bool.false_eq_true, ↓reduceIte]
        by_cases h3 : isRFC3964 a = true
        · simp only [h3, ↓reduceIte]; exact ⟨_, _, _, _, rfl⟩
        · simp only [h3, Bool.false_eq_true, ↓reduceIte]; exact ⟨_, _, _, _, rfl⟩
  rcases h4 with ⟨b0, b1, b2, b3, hbytes⟩
  unfold getGroup
  simp [has0, hnc, hl, hi, hr, hv4, hbytes]

theorem getGroup_unmapped_ipv6_slash32 (asmap : ByteArray) (a : NetAddr)
    (has0 : getMappedAS asmap a = 0) (hnet : a.net = .ipv6) (hr : isRoutable a = true)
    (hno4 : hasLinkedIPv4 a = false) (hnoHe : isHeNet a = false) :
    getGroup asmap a = [2, byteAt a.bytes 0, byteAt a.bytes 1, byteAt a.bytes 2, byteAt a.bytes 3] := by
  have hi : (a.net == .internal) = false := by rw [hnet]; decide
  have ho : (a.net == .onion) = false := by rw [hnet]; decide
  have hi2p : (a.net == .i2p) = false := by rw [hnet]; decide
  have hcjd : (a.net == .cjdns) = false := by rw [hnet]; decide
  have hl := isRoutable_implies_not_local a hr
  have hnc : getNetClass a = 2 := by
    unfold getNetClass
    rw [hi, hr, hno4, hnet]
    rfl
  unfold getGroup
  simp [has0, hnc, hl, hi, hr, hno4, ho, hi2p, hcjd, hnoHe]

theorem getGroup_not_usingAsmap_ipv4_slash16 (asmap : ByteArray) (a : NetAddr)
    (hu : usingAsmap asmap = false) (hv4 : hasLinkedIPv4 a = true) :
    getGroup asmap a = 1 :: (getLinkedIPv4Bytes a).take 2 :=
  getGroup_unmapped_ipv4_slash16 asmap a (getMappedAS_when_not_usingAsmap asmap a hu) hv4

theorem getGroup_not_usingAsmap_ipv6_slash32 (asmap : ByteArray) (a : NetAddr)
    (hu : usingAsmap asmap = false) (hnet : a.net = .ipv6) (hr : isRoutable a = true)
    (hno4 : hasLinkedIPv4 a = false) (hnoHe : isHeNet a = false) :
    getGroup asmap a = [2, byteAt a.bytes 0, byteAt a.bytes 1, byteAt a.bytes 2, byteAt a.bytes 3] :=
  getGroup_unmapped_ipv6_slash32 asmap a (getMappedAS_when_not_usingAsmap asmap a hu) hnet hr hno4 hnoHe

theorem getGroup_usingAsmap_fallback_ipv4 (asmap : ByteArray) (a : NetAddr)
    (hu : usingAsmap asmap = true) (hv4 : hasLinkedIPv4 a = true)
    (hmiss : interpret asmap (ByteArray.mk (ipv4InIpv6Prefix ++ getLinkedIPv4Bytes a).toArray) = none ∨
             interpret asmap (ByteArray.mk (ipv4InIpv6Prefix ++ getLinkedIPv4Bytes a).toArray) = some 0) :
    getGroup asmap a = 1 :: (getLinkedIPv4Bytes a).take 2 := by
  have has0 : getMappedAS asmap a = 0 := by
    rw [getMappedAS_usingAsmap_ipv4 asmap a hu hv4]
    rcases hmiss with h | h <;> rw [h] <;> rfl
  exact getGroup_unmapped_ipv4_slash16 asmap a has0 hv4

theorem getGroup_usingAsmap_fallback_ipv6 (asmap : ByteArray) (a : NetAddr)
    (hu : usingAsmap asmap = true) (hnet : a.net = .ipv6) (hr : isRoutable a = true)
    (hno4 : hasLinkedIPv4 a = false) (hnoHe : isHeNet a = false)
    (hmiss : interpret asmap a.bytes = none ∨ interpret asmap a.bytes = some 0) :
    getGroup asmap a = [2, byteAt a.bytes 0, byteAt a.bytes 1, byteAt a.bytes 2, byteAt a.bytes 3] := by
  have hi : (a.net == .internal) = false := by rw [hnet]; decide
  have hnc : getNetClass a = 2 := by
    unfold getNetClass
    rw [hi, hr, hno4, hnet]
    rfl
  have has0 : getMappedAS asmap a = 0 := by
    rw [getMappedAS_usingAsmap_ipv6 asmap a hu hnc]
    rcases hmiss with h | h <;> rw [h] <;> rfl
  exact getGroup_unmapped_ipv6_slash32 asmap a has0 hnet hr hno4 hnoHe

theorem getGroup_usingAsmap_fallback_heNet (asmap : ByteArray) (a : NetAddr)
    (hu : usingAsmap asmap = true) (hnet : a.net = .ipv6) (hr : isRoutable a = true)
    (hno4 : hasLinkedIPv4 a = false) (hhe : isHeNet a = true)
    (hmiss : interpret asmap a.bytes = none ∨ interpret asmap a.bytes = some 0) :
    getGroup asmap a =
      [2, byteAt a.bytes 0, byteAt a.bytes 1, byteAt a.bytes 2, byteAt a.bytes 3, maskLast4 (byteAt a.bytes 4)] := by
  have hi : (a.net == .internal) = false := by rw [hnet]; decide
  have ho : (a.net == .onion) = false := by rw [hnet]; decide
  have hi2p : (a.net == .i2p) = false := by rw [hnet]; decide
  have hcjd : (a.net == .cjdns) = false := by rw [hnet]; decide
  have hl := isRoutable_implies_not_local a hr
  have hnc : getNetClass a = 2 := by
    unfold getNetClass
    rw [hi, hr, hno4, hnet]
    rfl
  have has0 : getMappedAS asmap a = 0 := by
    rw [getMappedAS_usingAsmap_ipv6 asmap a hu hnc]
    rcases hmiss with h | h <;> rw [h] <;> rfl
  unfold getGroup
  simp [has0, hnc, hl, hi, hr, hno4, ho, hi2p, hcjd, hhe]

theorem getGroup_onion_format (asmap : ByteArray) (a : NetAddr)
    (hnet : a.net = .onion) (hr : isRoutable a = true) :
    getMappedAS asmap a = 0 ∧ getGroup asmap a = [3, maskLast4 (byteAt a.bytes 0)] := by
  have hi : (a.net == .internal) = false := by rw [hnet]; decide
  have h4 : (a.net == .ipv4) = false := by rw [hnet]; decide
  have h6 : (a.net == .ipv6) = false := by rw [hnet]; decide
  have ho : (a.net == .onion) = true := by rw [hnet]; decide
  have hl := isRoutable_implies_not_local a hr
  have hno4 : hasLinkedIPv4 a = false := by
    unfold hasLinkedIPv4 isRFC6145 isRFC6052 isRFC3964 isRFC4380
    simp [h4, h6]
  have hnc : getNetClass a = 3 := by
    unfold getNetClass
    rw [hi, hr, hno4, hnet]
    rfl
  have has0 : getMappedAS asmap a = 0 := by
    apply getMappedAS_non_clearnet asmap a <;> rw [hnc] <;> decide
  refine ⟨has0, ?_⟩
  unfold getGroup
  simp [has0, hnc, hl, hi, hr, hno4, ho]

theorem getGroup_i2p_format (asmap : ByteArray) (a : NetAddr)
    (hnet : a.net = .i2p) (hr : isRoutable a = true) :
    getMappedAS asmap a = 0 ∧ getGroup asmap a = [4, maskLast4 (byteAt a.bytes 0)] := by
  have hi : (a.net == .internal) = false := by rw [hnet]; decide
  have h4 : (a.net == .ipv4) = false := by rw [hnet]; decide
  have h6 : (a.net == .ipv6) = false := by rw [hnet]; decide
  have ho : (a.net == .onion) = false := by rw [hnet]; decide
  have hi2p : (a.net == .i2p) = true := by rw [hnet]; decide
  have hl := isRoutable_implies_not_local a hr
  have hno4 : hasLinkedIPv4 a = false := by
    unfold hasLinkedIPv4 isRFC6145 isRFC6052 isRFC3964 isRFC4380
    simp [h4, h6]
  have hnc : getNetClass a = 4 := by
    unfold getNetClass
    rw [hi, hr, hno4, hnet]
    rfl
  have has0 : getMappedAS asmap a = 0 := by
    apply getMappedAS_non_clearnet asmap a <;> rw [hnc] <;> decide
  refine ⟨has0, ?_⟩
  unfold getGroup
  simp [has0, hnc, hl, hi, hr, hno4, ho, hi2p]

theorem getGroup_cjdns_format (asmap : ByteArray) (a : NetAddr)
    (hnet : a.net = .cjdns) (hr : isRoutable a = true) :
    getMappedAS asmap a = 0 ∧ getGroup asmap a = [5, byteAt a.bytes 0, maskLast4 (byteAt a.bytes 1)] := by
  have hi : (a.net == .internal) = false := by rw [hnet]; decide
  have h4 : (a.net == .ipv4) = false := by rw [hnet]; decide
  have h6 : (a.net == .ipv6) = false := by rw [hnet]; decide
  have ho : (a.net == .onion) = false := by rw [hnet]; decide
  have hi2p : (a.net == .i2p) = false := by rw [hnet]; decide
  have hcjd : (a.net == .cjdns) = true := by rw [hnet]; decide
  have hl := isRoutable_implies_not_local a hr
  have hno4 : hasLinkedIPv4 a = false := by
    unfold hasLinkedIPv4 isRFC6145 isRFC6052 isRFC3964 isRFC4380
    simp [h4, h6]
  have hnc : getNetClass a = 5 := by
    unfold getNetClass
    rw [hi, hr, hno4, hnet]
    rfl
  have has0 : getMappedAS asmap a = 0 := by
    apply getMappedAS_non_clearnet asmap a <;> rw [hnc] <;> decide
  refine ⟨has0, ?_⟩
  unfold getGroup
  simp [has0, hnc, hl, hi, hr, hno4, ho, hi2p, hcjd]

theorem getGroup_not_routable_format (asmap : ByteArray) (a : NetAddr)
    (hnr : isRoutable a = false) (hni : a.net ≠ .internal) :
    getMappedAS asmap a = 0 ∧ getGroup asmap a = [0] := by
  have hi : (a.net == .internal) = false := by
    cases hn : a.net with
    | internal => exact absurd hn hni
    | unroutable | ipv4 | ipv6 | onion | i2p | cjdns => decide
  have hnc : getNetClass a = 0 := by
    unfold getNetClass
    simp [hi, hnr]
  have has0 : getMappedAS asmap a = 0 := by
    apply getMappedAS_non_clearnet asmap a <;> rw [hnc] <;> decide
  refine ⟨has0, ?_⟩
  unfold getGroup
  by_cases hl : isLocal a = true
  · simp [has0, hnc, hl]
  · simp [has0, hnc, hl, hi, hnr]

end NetGroup
