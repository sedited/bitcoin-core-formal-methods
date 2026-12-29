import Common.Bytes
import Ripemd160Sha1
import SigHash
import Secp256k1
import SigCache
import Solver

namespace Descriptor

open Bytes Sha256 SigHash Secp256k1 SigCache Solver

def INPUT_CHARSET : String :=
  "0123456789()[],'/*abcdefgh@:$%{}IJKLMNOPQRSTUVWXYZ&+-.;<=>?!^_|~ijklmnopqrstuvwxyzABCDEFGH`#\"\\ "

def CHECKSUM_CHARSET : String :=
  "qpzry9x8gf2tvdw0s3jn54khce6mua7l"

def inputCharsetList : List Char := INPUT_CHARSET.toList

def checksumCharsetList : List Char := CHECKSUM_CHARSET.toList

def findCharIdxAux (c : Char) : List Char → Nat → Option Nat
  | [], _ => none
  | x :: xs, i => if x == c then some i else findCharIdxAux c xs (i + 1)

def inputCharsetPos (c : Char) : Option Nat :=
  findCharIdxAux c inputCharsetList 0

def checksumChar (idx : Nat) : Char :=
  checksumCharsetList.getD (idx % 32) 'q'

def gXor (c0 : UInt64) : UInt64 :=
  let a := if (c0 &&& 1) != 0 then (0xf5dee51989 : UInt64) else 0
  let b := if (c0 &&& 2) != 0 then (0xa9fdca3312 : UInt64) else 0
  let c := if (c0 &&& 4) != 0 then (0x1bab10e32d : UInt64) else 0
  let d := if (c0 &&& 8) != 0 then (0x3706b1677a : UInt64) else 0
  let e := if (c0 &&& 16) != 0 then (0x644d626ffd : UInt64) else 0
  a ^^^ b ^^^ c ^^^ d ^^^ e

def polyMod (c : UInt64) (val : UInt64) : UInt64 :=
  (((c &&& 0x7ffffffff) <<< 5) ^^^ val) ^^^ gXor (c >>> 35)

def polyModSymbols (c : UInt64) (syms : List UInt64) : UInt64 :=
  syms.foldl polyMod c

def charsToSymbolsAux : List Char → Nat → Nat → Option (List UInt64)
  | [], cls, clscount => if clscount > 0 then some [UInt64.ofNat cls] else some []
  | ch :: rest, cls, clscount =>
    match inputCharsetPos ch with
    | none => none
    | some pos =>
      let sym := UInt64.ofNat (pos &&& 31)
      let cls' := cls * 3 + (pos >>> 5)
      let cc' := clscount + 1
      if cc' == 3 then
        match charsToSymbolsAux rest 0 0 with
        | none => none
        | some tl => some (sym :: UInt64.ofNat cls' :: tl)
      else
        match charsToSymbolsAux rest cls' cc' with
        | none => none
        | some tl => some (sym :: tl)

def charsToSymbols (cs : List Char) : Option (List UInt64) :=
  charsToSymbolsAux cs 0 0

def checksumFromVal (c : UInt64) : List Char :=
  (List.range 8).map fun j => checksumChar ((c >>> UInt64.ofNat (5 * (7 - j))) &&& 31).toNat

def descriptorChecksumChars (cs : List Char) : Option (List Char) :=
  match charsToSymbols cs with
  | none => none
  | some syms =>
    let c0 := polyModSymbols 1 (syms ++ List.replicate 8 0)
    let c1 := c0 ^^^ 1
    some (checksumFromVal c1)

def descriptorChecksum (s : String) : String :=
  match descriptorChecksumChars s.toList with
  | none => ""
  | some cs => String.ofList cs

def getDescriptorChecksum (s : String) : String :=
  let cs := s.toList
  match findCharIdxAux '#' cs 0 with
  | none => descriptorChecksum s
  | some idx =>
    let bStr := String.ofList (cs.take idx)
    let cList := cs.drop (idx + 1)
    match findCharIdxAux '#' cList 0 with
    | some _ => ""
    | none =>
      let cStr := String.ofList cList
      let chk := descriptorChecksum bStr
      if cStr.length == 8 && !chk.isEmpty && cStr == chk then chk else ""

def addChecksum (s : String) : String :=
  s ++ "#" ++ descriptorChecksum s

def Is40Bit (x : UInt64) : Prop := x.toNat < 2 ^ 40

theorem u64_ext {a b : UInt64} (h : a.toNat = b.toNat) : a = b := by
  apply UInt64.eq_of_toBitVec_eq
  apply BitVec.eq_of_toNat_eq
  exact h

theorem u64_xor_comm (a b : UInt64) : a ^^^ b = b ^^^ a := by
  apply UInt64.eq_of_toBitVec_eq; simp [BitVec.xor_comm]

theorem u64_xor_assoc (a b c : UInt64) : (a ^^^ b) ^^^ c = a ^^^ (b ^^^ c) := by
  apply UInt64.eq_of_toBitVec_eq; simp [BitVec.xor_assoc]

theorem u64_xor_self (a : UInt64) : a ^^^ a = 0 := by
  apply UInt64.eq_of_toBitVec_eq; simp

theorem u64_xor_zero (a : UInt64) : a ^^^ 0 = a := by
  apply UInt64.eq_of_toBitVec_eq; simp

theorem u64_zero_xor (a : UInt64) : 0 ^^^ a = a := by
  apply UInt64.eq_of_toBitVec_eq; simp

theorem u64_xor_cancel_right {a b c : UInt64} (h : a ^^^ c = b ^^^ c) : a = b := by
  have := congrArg (· ^^^ c) h
  rw [u64_xor_assoc, u64_xor_assoc, u64_xor_self, u64_xor_zero, u64_xor_zero] at this
  exact this

theorem u64_and_xor_distrib (a b m : UInt64) : (a ^^^ b) &&& m = (a &&& m) ^^^ (b &&& m) := by
  apply UInt64.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  simp only [UInt64.toBitVec_and, UInt64.toBitVec_xor, BitVec.getLsbD_and, BitVec.getLsbD_xor]
  cases a.toBitVec.getLsbD i <;> cases b.toBitVec.getLsbD i <;> cases m.toBitVec.getLsbD i <;> rfl

theorem u64_shl_xor_distrib (a b k : UInt64) : (a ^^^ b) <<< k = (a <<< k) ^^^ (b <<< k) := by
  apply u64_ext
  apply Nat.eq_of_testBit_eq
  intro i
  rw [UInt64.toNat_shiftLeft, UInt64.toNat_xor, UInt64.toNat_xor, UInt64.toNat_shiftLeft, UInt64.toNat_shiftLeft]
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_xor, Nat.testBit_shiftLeft]
  by_cases hi : i < 64
  · simp only [hi, decide_true, Bool.true_and]
    by_cases hs : k.toNat % 64 ≤ i
    · simp [hs]
    · simp [hs]
  · simp [hi]

theorem u64_shr_xor_distrib (a b k : UInt64) : (a ^^^ b) >>> k = (a >>> k) ^^^ (b >>> k) := by
  apply u64_ext
  apply Nat.eq_of_testBit_eq
  intro i
  rw [UInt64.toNat_shiftRight, UInt64.toNat_xor, UInt64.toNat_xor, UInt64.toNat_shiftRight, UInt64.toNat_shiftRight]
  simp only [Nat.testBit_xor, Nat.testBit_shiftRight]

theorem nat_and_pow2 (x k : Nat) : x &&& (2 ^ k) = 0 ∨ x &&& (2 ^ k) = 2 ^ k := by
  by_cases ht : x.testBit k = true
  · right
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and, Nat.testBit_two_pow]
    by_cases hi : k = i
    · subst hi; simp [ht]
    · simp [hi]
  · left
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and, Nat.testBit_two_pow, Nat.zero_testBit]
    by_cases hi : k = i
    · subst hi; simp [ht]
    · simp [hi]

theorem u64_and_single_bit (x m : UInt64) (hm : m = 1 ∨ m = 2 ∨ m = 4 ∨ m = 8 ∨ m = 16) :
    x &&& m = 0 ∨ x &&& m = m := by
  have hk : ∃ k : Nat, m.toNat = 2 ^ k := by
    rcases hm with rfl | rfl | rfl | rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨3, rfl⟩
    · exact ⟨4, rfl⟩
  rcases hk with ⟨k, hmk⟩
  rcases nat_and_pow2 x.toNat k with hz | hEq
  · left
    apply u64_ext
    rw [UInt64.toNat_and, hmk, hz]; rfl
  · right
    apply u64_ext
    rw [UInt64.toNat_and, hmk, hEq]

theorem xor_single_bit_ite (a b m val : UInt64)
    (hm : m = 1 ∨ m = 2 ∨ m = 4 ∨ m = 8 ∨ m = 16) :
    (if ((a ^^^ b) &&& m) != 0 then val else 0) =
      (if (a &&& m) != 0 then val else 0) ^^^ (if (b &&& m) != 0 then val else 0) := by
  rw [u64_and_xor_distrib]
  have hmne : (m != 0) = true := by rcases hm with rfl | rfl | rfl | rfl | rfl <;> decide
  rcases u64_and_single_bit a m hm with ha | ha <;>
  rcases u64_and_single_bit b m hm with hb | hb
  · rw [ha, hb, u64_xor_zero]; simp
  · rw [ha, hb, u64_zero_xor, hmne]; simp
  · rw [ha, hb, u64_xor_zero, hmne]; simp
  · rw [ha, hb, u64_xor_self, hmne]; simp

theorem gXor_xor (a b : UInt64) : gXor (a ^^^ b) = gXor a ^^^ gXor b := by
  unfold gXor
  rw [xor_single_bit_ite a b 1 _ (Or.inl rfl),
      xor_single_bit_ite a b 2 _ (Or.inr (Or.inl rfl)),
      xor_single_bit_ite a b 4 _ (Or.inr (Or.inr (Or.inl rfl))),
      xor_single_bit_ite a b 8 _ (Or.inr (Or.inr (Or.inr (Or.inl rfl)))),
      xor_single_bit_ite a b 16 _ (Or.inr (Or.inr (Or.inr (Or.inr rfl))))]
  have rearrange : ∀ a1 a2 b1 b2 c1 c2 d1 d2 e1 e2 : UInt64,
      (a1 ^^^ a2) ^^^ (b1 ^^^ b2) ^^^ (c1 ^^^ c2) ^^^ (d1 ^^^ d2) ^^^ (e1 ^^^ e2) =
      (a1 ^^^ b1 ^^^ c1 ^^^ d1 ^^^ e1) ^^^ (a2 ^^^ b2 ^^^ c2 ^^^ d2 ^^^ e2) := by
    intro a1 a2 b1 b2 c1 c2 d1 d2 e1 e2
    apply u64_ext
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [UInt64.toNat_xor, Nat.testBit_xor]
    cases a1.toNat.testBit i <;> cases a2.toNat.testBit i <;>
    cases b1.toNat.testBit i <;> cases b2.toNat.testBit i <;>
    cases c1.toNat.testBit i <;> cases c2.toNat.testBit i <;>
    cases d1.toNat.testBit i <;> cases d2.toNat.testBit i <;>
    cases e1.toNat.testBit i <;> cases e2.toNat.testBit i <;> rfl
  exact rearrange _ _ _ _ _ _ _ _ _ _

theorem polyMod_xor (c1 c2 v1 v2 : UInt64) :
    polyMod (c1 ^^^ c2) (v1 ^^^ v2) = polyMod c1 v1 ^^^ polyMod c2 v2 := by
  unfold polyMod
  rw [u64_shr_xor_distrib, u64_and_xor_distrib, u64_shl_xor_distrib, gXor_xor]
  apply u64_ext
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [UInt64.toNat_xor, Nat.testBit_xor]
  cases (((c1 &&& 0x7ffffffff) <<< 5).toNat.testBit i) <;>
  cases (((c2 &&& 0x7ffffffff) <<< 5).toNat.testBit i) <;>
  cases v1.toNat.testBit i <;> cases v2.toNat.testBit i <;>
  cases (gXor (c1 >>> 35)).toNat.testBit i <;> cases (gXor (c2 >>> 35)).toNat.testBit i <;> rfl

theorem gXor_is40Bit (c0 : UInt64) : Is40Bit (gXor c0) := by
  have h1 : ∀ a b : UInt64, a.toNat < 2 ^ 40 → b.toNat < 2 ^ 40 → (a ^^^ b).toNat < 2 ^ 40 := by
    intro a b ha hb
    rw [UInt64.toNat_xor]
    exact Nat.xor_lt_two_pow ha hb
  unfold Is40Bit gXor
  apply h1; apply h1; apply h1; apply h1
  · split <;> decide
  · split <;> decide
  · split <;> decide
  · split <;> decide
  · split <;> decide

theorem polyMod_is40Bit (c val : UInt64) (hv : val.toNat < 32) : Is40Bit (polyMod c val) := by
  unfold Is40Bit polyMod
  have h1 : (((c &&& 0x7ffffffff) <<< 5)).toNat < 2 ^ 40 := by
    have ha : (c &&& 0x7ffffffff).toNat < 2 ^ 35 := by
      rw [UInt64.toNat_and]
      have hlt : (0x7ffffffff : UInt64).toNat < 2 ^ 35 := by decide
      exact Nat.lt_of_le_of_lt Nat.and_le_right hlt
    rw [UInt64.toNat_shiftLeft]
    have hmod : (5 : UInt64).toNat % 64 = 5 := by decide
    rw [hmod]
    have hpow : (c &&& 0x7ffffffff).toNat <<< 5 < 2 ^ 40 := by
      rw [Nat.shiftLeft_eq]
      omega
    exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) hpow
  have h2 : (((c &&& 0x7ffffffff) <<< 5) ^^^ val).toNat < 2 ^ 40 := by
    rw [UInt64.toNat_xor]
    exact Nat.xor_lt_two_pow h1 (by omega)
  have h3 := gXor_is40Bit (c >>> 35)
  unfold Is40Bit at h3
  rw [UInt64.toNat_xor]
  exact Nat.xor_lt_two_pow h2 h3

theorem polyModSymbols_is40Bit (c : UInt64) (syms : List UInt64)
    (hc : Is40Bit c) (hs : ∀ v ∈ syms, v.toNat < 32) :
    Is40Bit (polyModSymbols c syms) := by
  induction syms generalizing c with
  | nil => exact hc
  | cons v vs ih =>
    simp only [polyModSymbols, List.foldl_cons]
    exact ih (polyMod c v) (polyMod_is40Bit c v (hs v (by simp))) (fun x hx => hs x (by simp [hx]))

theorem gXor_low5_zero_iff : ∀ a : Fin 32, (gXor (UInt64.ofNat a.val) &&& 31 = 0) ↔ a.val = 0 := by
  decide

theorem shl5_and31_zero (x : UInt64) : (x <<< 5) &&& 31 = 0 := by
  apply u64_ext
  apply Nat.eq_of_testBit_eq
  intro i
  rw [UInt64.toNat_and, UInt64.toNat_shiftLeft]
  have h5 : (5 : UInt64).toNat % 64 = 5 := by decide
  have h31 : (31 : UInt64).toNat = 2 ^ 5 - 1 := by decide
  have h0n : (0 : UInt64).toNat = 0 := rfl
  rw [h5, h31, h0n, Nat.testBit_and, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft, Nat.zero_testBit]
  by_cases hi : i < 5
  · have hnot : ¬ (5 ≤ i) := by omega
    simp [hnot]
  · have hlt : 2 ^ 5 - 1 < 2 ^ i := by
      have : 2 ^ 5 ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    rw [Nat.testBit_lt_two_pow hlt, Bool.and_false]

theorem u64_ofNat_toNat_self (x : UInt64) : UInt64.ofNat x.toNat = x := by
  apply u64_ext
  rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt x.toNat_lt]

theorem polyMod_zero_injective {c : UInt64} (h40 : Is40Bit c) (hz : polyMod c 0 = 0) : c = 0 := by
  have hc0lt : (c >>> 35).toNat < 32 := by
    rw [UInt64.toNat_shiftRight]
    have hm : (35 : UInt64).toNat % 64 = 35 := by decide
    rw [hm, Nat.shiftRight_eq_div_pow]
    unfold Is40Bit at h40
    omega
  have hlow : polyMod c 0 &&& 31 = 0 := by rw [hz]; rfl
  unfold polyMod at hlow hz
  rw [u64_xor_zero, u64_and_xor_distrib, shl5_and31_zero, u64_zero_xor] at hlow
  have hc0_eq : c >>> 35 = UInt64.ofNat (c >>> 35).toNat := (u64_ofNat_toNat_self _).symm
  rw [hc0_eq] at hlow
  have hc0z : (c >>> 35).toNat = 0 := (gXor_low5_zero_iff ⟨(c >>> 35).toNat, hc0lt⟩).mp hlow
  have hc0_zero : c >>> 35 = 0 := by rw [hc0_eq, hc0z]; rfl
  rw [hc0_zero, u64_xor_zero] at hz
  have hgz : gXor 0 = 0 := by decide
  rw [hgz, u64_xor_zero] at hz
  have hlo : (c &&& 0x7ffffffff).toNat < 2 ^ 35 := by
    rw [UInt64.toNat_and]
    have hlt : (0x7ffffffff : UInt64).toNat < 2 ^ 35 := by decide
    exact Nat.lt_of_le_of_lt Nat.and_le_right hlt
  have hshl_nat : ((c &&& 0x7ffffffff) <<< 5).toNat = 0 := by rw [hz]; rfl
  rw [UInt64.toNat_shiftLeft] at hshl_nat
  have hm5 : (5 : UInt64).toNat % 64 = 5 := by decide
  rw [hm5, Nat.shiftLeft_eq] at hshl_nat
  have hloz : (c &&& 0x7ffffffff).toNat = 0 := by
    have : (c &&& 0x7ffffffff).toNat * 2 ^ 5 < 2 ^ 64 := by omega
    rw [Nat.mod_eq_of_lt this] at hshl_nat
    omega
  have hc_div : c.toNat / 2 ^ 35 = 0 := by
    rw [UInt64.toNat_shiftRight] at hc0z
    have hm35 : (35 : UInt64).toNat % 64 = 35 := by decide
    rw [hm35, Nat.shiftRight_eq_div_pow] at hc0z
    exact hc0z
  have hc_mod : c.toNat % 2 ^ 35 = 0 := by
    rw [UInt64.toNat_and] at hloz
    have hmask : (0x7ffffffff : UInt64).toNat = 2 ^ 35 - 1 := by decide
    rw [hmask, Nat.and_two_pow_sub_one_eq_mod] at hloz
    exact hloz
  have hcn : c.toNat = 0 := by omega
  exact u64_ext hcn

theorem polyModSymbols_same_ne {c1 c2 : UInt64} (h1 : Is40Bit c1) (h2 : Is40Bit c2)
    (hne : c1 ≠ c2) (syms : List UInt64) (hs : ∀ v ∈ syms, v.toNat < 32) :
    polyModSymbols c1 syms ≠ polyModSymbols c2 syms := by
  induction syms generalizing c1 c2 with
  | nil => exact hne
  | cons v vs ih =>
    simp only [polyModSymbols, List.foldl_cons]
    have hv := hs v (by simp)
    have h1' := polyMod_is40Bit c1 v hv
    have h2' := polyMod_is40Bit c2 v hv
    have hne' : polyMod c1 v ≠ polyMod c2 v := by
      intro heq
      have hxor : polyMod (c1 ^^^ c2) 0 = 0 := by
        have := polyMod_xor c1 c2 v v
        rw [u64_xor_self, heq, u64_xor_self] at this
        exact this
      have h40x : Is40Bit (c1 ^^^ c2) := by
        unfold Is40Bit at h1 h2 ⊢
        rw [UInt64.toNat_xor]
        exact Nat.xor_lt_two_pow h1 h2
      have hcz := polyMod_zero_injective h40x hxor
      have heq12 : c1 = c2 := by
        have := congrArg (· ^^^ c2) hcz
        rw [u64_xor_assoc, u64_xor_self, u64_xor_zero, u64_zero_xor] at this
        exact this
      exact hne heq12
    exact ih h1' h2' hne' (fun x hx => hs x (by simp [hx]))

theorem polyMod_small_zero (d : UInt64) (hd : d.toNat < 2 ^ 35) :
    polyMod d 0 = d <<< 5 := by
  unfold polyMod
  have hshr : d >>> 35 = 0 := by
    apply u64_ext
    rw [UInt64.toNat_shiftRight]
    have hm : (35 : UInt64).toNat % 64 = 35 := by decide
    rw [hm, Nat.shiftRight_eq_div_pow]
    exact Nat.div_eq_of_lt hd
  have hand : d &&& 0x7ffffffff = d := by
    apply u64_ext
    rw [UInt64.toNat_and]
    have hmask : (0x7ffffffff : UInt64).toNat = 2 ^ 35 - 1 := by decide
    rw [hmask, Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_eq_of_lt hd
  have hgz : gXor 0 = 0 := by decide
  rw [hshr, hand, hgz, u64_xor_zero, u64_xor_zero]

theorem polyMod_small_val (d v : UInt64) (hd : d.toNat < 2 ^ 35) :
    polyMod d v = (d <<< 5) ^^^ v := by
  unfold polyMod
  have hshr : d >>> 35 = 0 := by
    apply u64_ext
    rw [UInt64.toNat_shiftRight]
    have hm : (35 : UInt64).toNat % 64 = 35 := by decide
    rw [hm, Nat.shiftRight_eq_div_pow]
    exact Nat.div_eq_of_lt hd
  have hand : d &&& 0x7ffffffff = d := by
    apply u64_ext
    rw [UInt64.toNat_and]
    have hmask : (0x7ffffffff : UInt64).toNat = 2 ^ 35 - 1 := by decide
    rw [hmask, Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_eq_of_lt hd
  have hgz : gXor 0 = 0 := by decide
  rw [hshr, hand, hgz, u64_xor_zero]

theorem shl5_xor_lt32_ne_zero (x v : UInt64) (hv_lt : v.toNat < 32) (hv_ne : v ≠ 0) :
    (x <<< 5) ^^^ v ≠ 0 := by
  intro hz
  have hand := congrArg (· &&& 31) hz
  rw [u64_and_xor_distrib, shl5_and31_zero, u64_zero_xor] at hand
  have hv31 : v &&& 31 = v := by
    apply u64_ext
    rw [UInt64.toNat_and]
    have hmask : (31 : UInt64).toNat = 2 ^ 5 - 1 := by decide
    rw [hmask, Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_eq_of_lt hv_lt
  rw [hv31] at hand
  exact hv_ne hand

theorem shl5_lt_2_35 {x : UInt64} (hx : x.toNat < 2 ^ 30) : (x <<< 5).toNat < 2 ^ 35 := by
  rw [UInt64.toNat_shiftLeft]
  have hm : (5 : UInt64).toNat % 64 = 5 := by decide
  rw [hm, Nat.shiftLeft_eq]
  have hlt : x.toNat * 2 ^ 5 < 2 ^ 35 := by omega
  exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) hlt

theorem polyMod_two_errors_ne (c : UInt64) (a1 a2 b1 b2 : UInt64) (mid : List UInt64)
    (ha1 : a1.toNat < 32) (ha2 : a2.toNat < 32) (hb1 : b1.toNat < 32) (hb2 : b2.toNat < 32)
    (hmid_len : mid.length ≤ 2) (hb_ne : b1 ≠ b2) :
    polyModSymbols c (a1 :: mid ++ [b1]) ≠ polyModSymbols c (a2 :: mid ++ [b2]) := by
  have hd_lt : (a1 ^^^ a2).toNat < 32 := by
    rw [UInt64.toNat_xor]; exact Nat.xor_lt_two_pow (n := 5) (by omega) (by omega)
  have hdb_lt : (b1 ^^^ b2).toNat < 32 := by
    rw [UInt64.toNat_xor]; exact Nat.xor_lt_two_pow (n := 5) (by omega) (by omega)
  have hdb_ne : b1 ^^^ b2 ≠ 0 := by
    intro hz
    have := congrArg (· ^^^ b2) hz
    rw [u64_xor_assoc, u64_xor_self, u64_xor_zero, u64_zero_xor] at this
    exact hb_ne this
  have hxor_step : ∀ (x y z : UInt64), polyMod x z ^^^ polyMod y z = polyMod (x ^^^ y) 0 := by
    intro x y z
    rw [← polyMod_xor, u64_xor_self]
  have hstep1 : polyMod c a1 ^^^ polyMod c a2 = a1 ^^^ a2 := by
    rw [← polyMod_xor, u64_xor_self]
    unfold polyMod
    have h0 : (0 : UInt64) >>> 35 = 0 := by decide
    have h1 : (0 : UInt64) &&& 0x7ffffffff = 0 := by decide
    have h2 : (0 : UInt64) <<< 5 = 0 := by decide
    have h3 : gXor 0 = 0 := by decide
    rw [h0, h1, h2, h3, u64_zero_xor, u64_xor_zero]
  intro heq
  cases mid with
  | nil =>
    simp only [polyModSymbols, List.cons_append, List.nil_append, List.foldl_cons, List.foldl_nil] at heq
    have hdiff := congrArg (· ^^^ polyMod (polyMod c a2) b2) heq
    rw [u64_xor_self, ← polyMod_xor, hstep1, polyMod_small_val (a1 ^^^ a2) (b1 ^^^ b2) (by omega)] at hdiff
    exact shl5_xor_lt32_ne_zero (a1 ^^^ a2) (b1 ^^^ b2) hdb_lt hdb_ne hdiff
  | cons m0 r0 =>
    cases r0 with
    | nil =>
      simp only [polyModSymbols, List.cons_append, List.nil_append, List.foldl_cons, List.foldl_nil] at heq
      have hdiff := congrArg (· ^^^ polyMod (polyMod (polyMod c a2) m0) b2) heq
      rw [u64_xor_self, ← polyMod_xor, hxor_step, hstep1,
          polyMod_small_zero (a1 ^^^ a2) (by omega),
          polyMod_small_val ((a1 ^^^ a2) <<< 5) (b1 ^^^ b2) (shl5_lt_2_35 (by omega))] at hdiff
      exact shl5_xor_lt32_ne_zero ((a1 ^^^ a2) <<< 5) (b1 ^^^ b2) hdb_lt hdb_ne hdiff
    | cons m1 r1 =>
      cases r1 with
      | nil =>
        simp only [polyModSymbols, List.cons_append, List.nil_append, List.foldl_cons, List.foldl_nil] at heq
        have hdiff := congrArg (· ^^^ polyMod (polyMod (polyMod (polyMod c a2) m0) m1) b2) heq
        have hsh1 : ((a1 ^^^ a2) <<< 5).toNat < 2 ^ 30 := by
          rw [UInt64.toNat_shiftLeft]
          have hm : (5 : UInt64).toNat % 64 = 5 := by decide
          rw [hm, Nat.shiftLeft_eq]
          have : (a1 ^^^ a2).toNat * 2 ^ 5 < 2 ^ 30 := by omega
          exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) this
        rw [u64_xor_self, ← polyMod_xor, hxor_step, hxor_step, hstep1,
            polyMod_small_zero (a1 ^^^ a2) (by omega),
            polyMod_small_zero ((a1 ^^^ a2) <<< 5) (by omega),
            polyMod_small_val (((a1 ^^^ a2) <<< 5) <<< 5) (b1 ^^^ b2) (shl5_lt_2_35 hsh1)] at hdiff
        exact shl5_xor_lt32_ne_zero (((a1 ^^^ a2) <<< 5) <<< 5) (b1 ^^^ b2) hdb_lt hdb_ne hdiff
      | cons _ _ => simp at hmid_len

theorem checksumChar_inj : ∀ a b : Fin 32, checksumChar a.val = checksumChar b.val → a = b := by
  decide

theorem checksumFromVal_inj {x y : UInt64} (hx : Is40Bit x) (hy : Is40Bit y)
    (heq : checksumFromVal x = checksumFromVal y) : x = y := by
  have hchunk : ∀ j : Nat, j < 8 → ((x >>> UInt64.ofNat (5 * (7 - j))) &&& 31).toNat =
      ((y >>> UInt64.ofNat (5 * (7 - j))) &&& 31).toNat := by
    intro j hj
    have hget : (checksumFromVal x)[j]? = (checksumFromVal y)[j]? := by rw [heq]
    simp only [checksumFromVal, List.getElem?_map, List.getElem?_range hj, Option.map_some,
      Option.some.injEq] at hget
    have hlt1 : ((x >>> UInt64.ofNat (5 * (7 - j))) &&& 31).toNat < 32 := by
      rw [UInt64.toNat_and]
      have h31 : (31 : UInt64).toNat < 32 := by decide
      exact Nat.lt_of_le_of_lt Nat.and_le_right h31
    have hlt2 : ((y >>> UInt64.ofNat (5 * (7 - j))) &&& 31).toNat < 32 := by
      rw [UInt64.toNat_and]
      have h31 : (31 : UInt64).toNat < 32 := by decide
      exact Nat.lt_of_le_of_lt Nat.and_le_right h31
    have hfin := checksumChar_inj ⟨_, hlt1⟩ ⟨_, hlt2⟩ hget
    exact congrArg (@Fin.val 32) hfin
  have hbit : ∀ k : Nat, k < 40 → x.toNat.testBit k = y.toNat.testBit k := by
    intro k hk
    let j := 7 - k / 5
    have hj : j < 8 := by omega
    have h5j : 5 * (7 - j) = 5 * (k / 5) := by omega
    have hr : k % 5 < 5 := Nat.mod_lt k (by omega)
    have hck := hchunk j hj
    rw [h5j] at hck
    have hsh : ∀ z : UInt64, ((z >>> UInt64.ofNat (5 * (k / 5))) &&& 31).toNat.testBit (k % 5) = z.toNat.testBit k := by
      intro z
      rw [UInt64.toNat_and, UInt64.toNat_shiftRight]
      have h31 : (31 : UInt64).toNat = 2 ^ 5 - 1 := by decide
      have hm : (UInt64.ofNat (5 * (k / 5))).toNat % 64 = 5 * (k / 5) := by
        rw [UInt64.toNat_ofNat']; omega
      rw [h31, hm, Nat.and_two_pow_sub_one_eq_mod, Nat.testBit_mod_two_pow,
          show decide (k % 5 < 5) = true by simp [hr], Bool.true_and, Nat.testBit_shiftRight]
      have hk_eq : 5 * (k / 5) + k % 5 = k := by omega
      rw [hk_eq]
    rw [← hsh x, ← hsh y, hck]
  apply u64_ext
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < 40
  · exact hbit k hk
  · unfold Is40Bit at hx hy
    have hx0 : x.toNat < 2 ^ k := Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega) (by omega))
    have hy0 : y.toNat < 2 ^ k := Nat.lt_of_lt_of_le hy (Nat.pow_le_pow_right (by omega) (by omega))
    rw [Nat.testBit_lt_two_pow hx0, Nat.testBit_lt_two_pow hy0]

theorem inputCharsetPos_lt (c : Char) (p : Nat) (h : inputCharsetPos c = some p) : p < 96 := by
  have haux : ∀ (l : List Char) (i : Nat), findCharIdxAux c l i = some p → p < i + l.length := by
    intro l
    induction l with
    | nil => intro i hf; cases hf
    | cons x xs ih =>
      intro i hf
      unfold findCharIdxAux at hf
      split at hf
      · injection hf with heq; subst heq; simp
      · have := ih (i + 1) hf; simp; omega
  have hlen : inputCharsetList.length = 95 := by decide
  have := haux inputCharsetList 0 h
  omega

theorem inputCharsetPos_inj {c1 c2 : Char} {p : Nat}
    (h1 : inputCharsetPos c1 = some p) (h2 : inputCharsetPos c2 = some p) : c1 = c2 := by
  have haux : ∀ (l : List Char) (i : Nat) (c : Char),
      findCharIdxAux c l i = some p → i ≤ p ∧ l[p - i]? = some c := by
    intro l
    induction l with
    | nil => intro i c hf; cases hf
    | cons x xs ih =>
      intro i c hf
      unfold findCharIdxAux at hf
      split at hf
      · next heq =>
        injection hf with hp; subst hp
        have hxc : x = c := by simpa using heq
        subst hxc
        simp
      · have ⟨hle, hget⟩ := ih (i + 1) c hf
        refine ⟨by omega, ?_⟩
        have hsub : p - i = (p - (i + 1)) + 1 := by omega
        rw [hsub]; exact hget
  have ⟨_, hg1⟩ := haux inputCharsetList 0 c1 h1
  have ⟨_, hg2⟩ := haux inputCharsetList 0 c2 h2
  rw [hg1] at hg2
  exact Option.some.inj hg2

theorem charsToSymbolsAux_nil_zero : charsToSymbolsAux [] 0 0 = some [] := rfl

theorem charsToSymbolsAux_nil_pos (cls cc : Nat) (h : cc > 0) :
    charsToSymbolsAux [] cls cc = some [UInt64.ofNat cls] := by
  change (if cc > 0 then some [UInt64.ofNat cls] else some []) = some [UInt64.ofNat cls]
  simp [h]

theorem charsToSymbolsAux_cons_some (ch : Char) (rest : List Char) (cls cc pos : Nat)
    (hp : inputCharsetPos ch = some pos) :
    charsToSymbolsAux (ch :: rest) cls cc =
      if cc + 1 == 3 then
        match charsToSymbolsAux rest 0 0 with
        | none => none
        | some tl => some (UInt64.ofNat (pos &&& 31) :: UInt64.ofNat (cls * 3 + (pos >>> 5)) :: tl)
      else
        match charsToSymbolsAux rest (cls * 3 + (pos >>> 5)) (cc + 1) with
        | none => none
        | some tl => some (UInt64.ofNat (pos &&& 31) :: tl) := by
  change (match inputCharsetPos ch with
    | none => none
    | some p =>
      if cc + 1 == 3 then
        match charsToSymbolsAux rest 0 0 with
        | none => none
        | some tl => some (UInt64.ofNat (p &&& 31) :: UInt64.ofNat (cls * 3 + (p >>> 5)) :: tl)
      else
        match charsToSymbolsAux rest (cls * 3 + (p >>> 5)) (cc + 1) with
        | none => none
        | some tl => some (UInt64.ofNat (p &&& 31) :: tl)) = _
  rw [hp]

theorem charsToSymbolsAux_some_lt32 (cs : List Char) (cls cc : Nat) (syms : List UInt64)
    (hcls : cls < 3 ^ cc) (hcc : cc ≤ 2)
    (h : charsToSymbolsAux cs cls cc = some syms) :
    ∀ v ∈ syms, v.toNat < 32 := by
  induction cs generalizing cls cc syms with
  | nil =>
    change (if cc > 0 then some [UInt64.ofNat cls] else some []) = some syms at h
    split at h
    · injection h with hs; subst hs
      intro v hv
      simp only [List.mem_singleton] at hv
      subst hv
      have hpow : 3 ^ cc ≤ 9 := by
        have : cc = 0 ∨ cc = 1 ∨ cc = 2 := by omega
        rcases this with rfl | rfl | rfl <;> decide
      have : (UInt64.ofNat cls).toNat = cls := by rw [UInt64.toNat_ofNat']; omega
      omega
    · injection h with hs; subst hs
      intro v hv; cases hv
  | cons ch rest ih =>
    cases hp : inputCharsetPos ch with
    | none =>
      change (match inputCharsetPos ch with
        | none => none
        | some p =>
          if cc + 1 == 3 then
            match charsToSymbolsAux rest 0 0 with
            | none => none
            | some tl => some (UInt64.ofNat (p &&& 31) :: UInt64.ofNat (cls * 3 + (p >>> 5)) :: tl)
          else
            match charsToSymbolsAux rest (cls * 3 + (p >>> 5)) (cc + 1) with
            | none => none
            | some tl => some (UInt64.ofNat (p &&& 31) :: tl)) = some syms at h
      rw [hp] at h; cases h
    | some pos =>
      rw [charsToSymbolsAux_cons_some ch rest cls cc pos hp] at h
      have hplt := inputCharsetPos_lt ch pos hp
      have hdiv : pos >>> 5 < 3 := by
        rw [Nat.shiftRight_eq_div_pow]; omega
      have hmod : (UInt64.ofNat (pos &&& 31)).toNat < 32 := by
        have hm : pos &&& 31 = pos % 32 := Nat.and_two_pow_sub_one_eq_mod pos 5
        rw [hm]
        have : pos % 32 < 32 := Nat.mod_lt pos (by omega)
        rw [UInt64.toNat_ofNat']; omega
      split at h
      · next h3 =>
        have hcc2 : cc = 2 := by simp at h3; omega
        cases hr : charsToSymbolsAux rest 0 0 with
        | none => rw [hr] at h; cases h
        | some tl =>
          rw [hr] at h
          injection h with hEq; subst hEq
          have htl := ih 0 0 tl (by decide) (by decide) hr
          intro v hv
          simp only [List.mem_cons] at hv
          rcases hv with rfl | rfl | hmem
          · exact hmod
          · have hcls9 : cls < 9 := by rw [hcc2] at hcls; exact hcls
            have hcls27 : cls * 3 + (pos >>> 5) < 27 := by omega
            rw [UInt64.toNat_ofNat']; omega
          · exact htl v hmem
      · next hn3 =>
        have hcc1 : cc + 1 ≤ 2 := by simp at hn3; omega
        have hcls' : cls * 3 + (pos >>> 5) < 3 ^ (cc + 1) := by
          rw [Nat.pow_succ]; omega
        cases hr : charsToSymbolsAux rest (cls * 3 + (pos >>> 5)) (cc + 1) with
        | none => rw [hr] at h; cases h
        | some tl =>
          rw [hr] at h
          injection h with hEq; subst hEq
          have htl := ih _ _ tl hcls' hcc1 hr
          intro v hv
          simp only [List.mem_cons] at hv
          rcases hv with rfl | hmem
          · exact hmod
          · exact htl v hmem

theorem charsToSymbolsAux_valid (cs : List Char) (cls cc : Nat)
    (hv : ∀ c ∈ cs, (inputCharsetPos c).isSome = true) :
    (charsToSymbolsAux cs cls cc).isSome = true := by
  induction cs generalizing cls cc with
  | nil =>
    change (if cc > 0 then some [UInt64.ofNat cls] else some []).isSome = true
    split <;> rfl
  | cons ch rest ih =>
    have hch := hv ch (by simp)
    cases hp : inputCharsetPos ch with
    | none => rw [hp] at hch; cases hch
    | some pos =>
      rw [charsToSymbolsAux_cons_some ch rest cls cc pos hp]
      have hrest : ∀ c ∈ rest, (inputCharsetPos c).isSome = true := fun c hc => hv c (by simp [hc])
      split
      · have hih := ih 0 0 hrest
        cases hr : charsToSymbolsAux rest 0 0 with
        | none => rw [hr] at hih; cases hih
        | some tl => rfl
      · have hih := ih (cls * 3 + (pos >>> 5)) (cc + 1) hrest
        cases hr : charsToSymbolsAux rest (cls * 3 + (pos >>> 5)) (cc + 1) with
        | none => rw [hr] at hih; cases hih
        | some tl => rfl

theorem descriptorChecksum_length_eq_8 (s : String)
    (hv : ∀ c ∈ s.toList, (inputCharsetPos c).isSome = true) :
    (descriptorChecksum s).length = 8 := by
  unfold descriptorChecksum descriptorChecksumChars charsToSymbols
  have hsome := charsToSymbolsAux_valid s.toList 0 0 hv
  cases h : charsToSymbolsAux s.toList 0 0 with
  | none => rw [h] at hsome; cases hsome
  | some syms =>
    simp [checksumFromVal]

theorem checksumChar_mem_charset (i : Nat) : checksumChar i ∈ checksumCharsetList := by
  have hmod : i % 32 < 32 := Nat.mod_lt i (by omega)
  have h : ∀ k : Fin 32, checksumCharsetList.getD k.val 'q' ∈ checksumCharsetList := by decide
  exact h ⟨i % 32, hmod⟩

theorem descriptorChecksum_charset_valid (s : String)
    (hv : ∀ c ∈ s.toList, (inputCharsetPos c).isSome = true) :
    ∀ ch ∈ (descriptorChecksum s).toList, ch ∈ checksumCharsetList := by
  unfold descriptorChecksum descriptorChecksumChars charsToSymbols
  have hsome := charsToSymbolsAux_valid s.toList 0 0 hv
  cases h : charsToSymbolsAux s.toList 0 0 with
  | none => rw [h] at hsome; cases hsome
  | some syms =>
    simp only [String.toList_ofList, checksumFromVal, List.mem_map]
    rintro ch ⟨j, _, rfl⟩
    exact checksumChar_mem_charset _

theorem ofNat_ne_of_lt {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (hne : a ≠ b) :
    UInt64.ofNat a ≠ UInt64.ofNat b := by
  intro h
  have hn := congrArg UInt64.toNat h
  rw [UInt64.toNat_ofNat', UInt64.toNat_ofNat', Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hn
  exact hne hn

theorem charsToSymbolsAux_split_diff (suf : List Char) (c1 c2 : Char) (cls cc p1 p2 : Nat)
    (hcc : cc ≤ 2) (hcls : cls < 3 ^ cc)
    (hc1 : inputCharsetPos c1 = some p1) (hc2 : inputCharsetPos c2 = some p2) (hne : p1 ≠ p2)
    (hsuf : ∀ c ∈ suf, (inputCharsetPos c).isSome = true) :
    ∃ (a1 a2 : UInt64) (mid : List UInt64) (b1 b2 : UInt64) (tail : List UInt64),
      (charsToSymbolsAux (c1 :: suf) cls cc = some (a1 :: mid ++ [b1] ++ tail) ∧
       charsToSymbolsAux (c2 :: suf) cls cc = some (a2 :: mid ++ [b2] ++ tail) ∧
       mid.length ≤ 2 ∧ b1 ≠ b2) ∨
      (charsToSymbolsAux (c1 :: suf) cls cc = some (a1 :: tail) ∧
       charsToSymbolsAux (c2 :: suf) cls cc = some (a2 :: tail) ∧
       a1 ≠ a2) := by
  have hp1lt := inputCharsetPos_lt c1 p1 hc1
  have hp2lt := inputCharsetPos_lt c2 p2 hc2
  let s1 := UInt64.ofNat (p1 &&& 31)
  let s2 := UInt64.ofNat (p2 &&& 31)
  let g1 := p1 >>> 5
  let g2 := p2 >>> 5
  have hm1 : p1 &&& 31 = p1 % 32 := Nat.and_two_pow_sub_one_eq_mod p1 5
  have hm2 : p2 &&& 31 = p2 % 32 := Nat.and_two_pow_sub_one_eq_mod p2 5
  have hd1 : g1 = p1 / 32 := Nat.shiftRight_eq_div_pow p1 5
  have hd2 : g2 = p2 / 32 := Nat.shiftRight_eq_div_pow p2 5
  have hg1lt : g1 < 3 := by omega
  have hg2lt : g2 < 3 := by omega
  have hne_pair : s1 ≠ s2 ∨ g1 ≠ g2 := by
    by_cases hg : g1 = g2
    · left
      have hmod_ne : p1 % 32 ≠ p2 % 32 := by omega
      exact ofNat_ne_of_lt (by rw [hm1]; omega) (by rw [hm2]; omega) (by rw [hm1, hm2]; exact hmod_ne)
    · right; exact hg
  have hcc_cases : cc = 2 ∨ cc = 1 ∨ cc = 0 := by omega
  rcases hcc_cases with rfl | rfl | rfl
  · have hcls9 : cls < 9 := hcls
    have htl := charsToSymbolsAux_valid suf 0 0 hsuf
    cases htr : charsToSymbolsAux suf 0 0 with
    | none => rw [htr] at htl; cases htl
    | some tl =>
      have he1 : charsToSymbolsAux (c1 :: suf) cls 2 =
          some (s1 :: UInt64.ofNat (cls * 3 + g1) :: tl) := by
        rw [charsToSymbolsAux_cons_some c1 suf cls 2 p1 hc1, htr]; rfl
      have he2 : charsToSymbolsAux (c2 :: suf) cls 2 =
          some (s2 :: UInt64.ofNat (cls * 3 + g2) :: tl) := by
        rw [charsToSymbolsAux_cons_some c2 suf cls 2 p2 hc2, htr]; rfl
      by_cases hg : g1 = g2
      · rcases hne_pair with hsne | hgne
        · refine ⟨s1, s2, [], 0, 0, UInt64.ofNat (cls * 3 + g1) :: tl, Or.inr ⟨he1, ?_, hsne⟩⟩
          rw [← hg] at he2; exact he2
        · exact absurd hg hgne
      · have hbne := ofNat_ne_of_lt (a := cls * 3 + g1) (b := cls * 3 + g2) (by omega) (by omega) (by omega)
        exact ⟨s1, s2, [], UInt64.ofNat (cls * 3 + g1), UInt64.ofNat (cls * 3 + g2), tl,
          Or.inl ⟨he1, he2, by decide, hbne⟩⟩
  · have hcls3 : cls < 3 := hcls
    cases suf with
    | nil =>
      have he1 : charsToSymbolsAux [c1] cls 1 = some [s1, UInt64.ofNat (cls * 3 + g1)] := by
        rw [charsToSymbolsAux_cons_some c1 [] cls 1 p1 hc1]
        simp only [show (1 + 1 == 3) = false by decide, Bool.false_eq_true, ↓reduceIte,
          charsToSymbolsAux_nil_pos _ 2 (by decide)]; rfl
      have he2 : charsToSymbolsAux [c2] cls 1 = some [s2, UInt64.ofNat (cls * 3 + g2)] := by
        rw [charsToSymbolsAux_cons_some c2 [] cls 1 p2 hc2]
        simp only [show (1 + 1 == 3) = false by decide, Bool.false_eq_true, ↓reduceIte,
          charsToSymbolsAux_nil_pos _ 2 (by decide)]; rfl
      by_cases hg : g1 = g2
      · rcases hne_pair with hsne | hgne
        · refine ⟨s1, s2, [], 0, 0, [UInt64.ofNat (cls * 3 + g1)], Or.inr ⟨he1, ?_, hsne⟩⟩
          rw [← hg] at he2; exact he2
        · exact absurd hg hgne
      · have hbne := ofNat_ne_of_lt (a := cls * 3 + g1) (b := cls * 3 + g2) (by omega) (by omega) (by omega)
        exact ⟨s1, s2, [], UInt64.ofNat (cls * 3 + g1), UInt64.ofNat (cls * 3 + g2), [],
          Or.inl ⟨he1, he2, by decide, hbne⟩⟩
    | cons d0 rest =>
      have hd0v := hsuf d0 (by simp)
      cases hpd0 : inputCharsetPos d0 with
      | none => rw [hpd0] at hd0v; cases hd0v
      | some pd0 =>
        have hpd0lt := inputCharsetPos_lt d0 pd0 hpd0
        have hd0div : pd0 >>> 5 < 3 := by rw [Nat.shiftRight_eq_div_pow]; omega
        have htl := charsToSymbolsAux_valid rest 0 0 (fun c hc => hsuf c (by simp [hc]))
        cases htr : charsToSymbolsAux rest 0 0 with
        | none => rw [htr] at htl; cases htl
        | some tl =>
          have he1 : charsToSymbolsAux (c1 :: d0 :: rest) cls 1 =
              some (s1 :: UInt64.ofNat (pd0 &&& 31) :: UInt64.ofNat ((cls * 3 + g1) * 3 + (pd0 >>> 5)) :: tl) := by
            rw [charsToSymbolsAux_cons_some c1 (d0 :: rest) cls 1 p1 hc1]
            simp only [show (1 + 1 == 3) = false by decide, Bool.false_eq_true, ↓reduceIte]
            rw [charsToSymbolsAux_cons_some d0 rest _ 2 pd0 hpd0, htr]; rfl
          have he2 : charsToSymbolsAux (c2 :: d0 :: rest) cls 1 =
              some (s2 :: UInt64.ofNat (pd0 &&& 31) :: UInt64.ofNat ((cls * 3 + g2) * 3 + (pd0 >>> 5)) :: tl) := by
            rw [charsToSymbolsAux_cons_some c2 (d0 :: rest) cls 1 p2 hc2]
            simp only [show (1 + 1 == 3) = false by decide, Bool.false_eq_true, ↓reduceIte]
            rw [charsToSymbolsAux_cons_some d0 rest _ 2 pd0 hpd0, htr]; rfl
          by_cases hg : g1 = g2
          · rcases hne_pair with hsne | hgne
            · refine ⟨s1, s2, [], 0, 0,
                UInt64.ofNat (pd0 &&& 31) :: UInt64.ofNat ((cls * 3 + g1) * 3 + (pd0 >>> 5)) :: tl,
                Or.inr ⟨he1, ?_, hsne⟩⟩
              rw [← hg] at he2; exact he2
            · exact absurd hg hgne
          · have hbne := ofNat_ne_of_lt
              (a := (cls * 3 + g1) * 3 + (pd0 >>> 5))
              (b := (cls * 3 + g2) * 3 + (pd0 >>> 5)) (by omega) (by omega) (by omega)
            exact ⟨s1, s2, [UInt64.ofNat (pd0 &&& 31)],
              UInt64.ofNat ((cls * 3 + g1) * 3 + (pd0 >>> 5)),
              UInt64.ofNat ((cls * 3 + g2) * 3 + (pd0 >>> 5)), tl,
              Or.inl ⟨he1, he2, by simp, hbne⟩⟩
  · have hcls0 : cls = 0 := by simp at hcls; omega
    subst hcls0
    cases suf with
    | nil =>
      have he1 : charsToSymbolsAux [c1] 0 0 = some [s1, UInt64.ofNat (0 * 3 + g1)] := by
        rw [charsToSymbolsAux_cons_some c1 [] 0 0 p1 hc1]
        simp only [show (0 + 1 == 3) = false by decide, Bool.false_eq_true, ↓reduceIte,
          charsToSymbolsAux_nil_pos _ 1 (by decide)]; rfl
      have he2 : charsToSymbolsAux [c2] 0 0 = some [s2, UInt64.ofNat (0 * 3 + g2)] := by
        rw [charsToSymbolsAux_cons_some c2 [] 0 0 p2 hc2]
        simp only [show (0 + 1 == 3) = false by decide, Bool.false_eq_true, ↓reduceIte,
          charsToSymbolsAux_nil_pos _ 1 (by decide)]; rfl
      by_cases hg : g1 = g2
      · rcases hne_pair with hsne | hgne
        · refine ⟨s1, s2, [], 0, 0, [UInt64.ofNat (0 * 3 + g1)], Or.inr ⟨he1, ?_, hsne⟩⟩
          rw [← hg] at he2; exact he2
        · exact absurd hg hgne
      · have hbne := ofNat_ne_of_lt (a := 0 * 3 + g1) (b := 0 * 3 + g2) (by omega) (by omega) (by omega)
        exact ⟨s1, s2, [], UInt64.ofNat (0 * 3 + g1), UInt64.ofNat (0 * 3 + g2), [],
          Or.inl ⟨he1, he2, by decide, hbne⟩⟩
    | cons d0 rest0 =>
      have hd0v := hsuf d0 (by simp)
      cases hpd0 : inputCharsetPos d0 with
      | none => rw [hpd0] at hd0v; cases hd0v
      | some pd0 =>
        have hpd0lt := inputCharsetPos_lt d0 pd0 hpd0
        have hd0div : pd0 >>> 5 < 3 := by rw [Nat.shiftRight_eq_div_pow]; omega
        cases rest0 with
        | nil =>
          have he1 : charsToSymbolsAux [c1, d0] 0 0 =
              some [s1, UInt64.ofNat (pd0 &&& 31), UInt64.ofNat ((0 * 3 + g1) * 3 + (pd0 >>> 5))] := by
            rw [charsToSymbolsAux_cons_some c1 [d0] 0 0 p1 hc1]
            simp only [show (0 + 1 == 3) = false by decide, Bool.false_eq_true, ↓reduceIte]
            rw [charsToSymbolsAux_cons_some d0 [] _ 1 pd0 hpd0]
            simp only [show (1 + 1 == 3) = false by decide, Bool.false_eq_true, ↓reduceIte,
              charsToSymbolsAux_nil_pos _ 2 (by decide)]; rfl
          have he2 : charsToSymbolsAux [c2, d0] 0 0 =
              some [s2, UInt64.ofNat (pd0 &&& 31), UInt64.ofNat ((0 * 3 + g2) * 3 + (pd0 >>> 5))] := by
            rw [charsToSymbolsAux_cons_some c2 [d0] 0 0 p2 hc2]
            simp only [show (0 + 1 == 3) = false by decide, Bool.false_eq_true, ↓reduceIte]
            rw [charsToSymbolsAux_cons_some d0 [] _ 1 pd0 hpd0]
            simp only [show (1 + 1 == 3) = false by decide, Bool.false_eq_true, ↓reduceIte,
              charsToSymbolsAux_nil_pos _ 2 (by decide)]; rfl
          by_cases hg : g1 = g2
          · rcases hne_pair with hsne | hgne
            · refine ⟨s1, s2, [], 0, 0,
                [UInt64.ofNat (pd0 &&& 31), UInt64.ofNat ((0 * 3 + g1) * 3 + (pd0 >>> 5))],
                Or.inr ⟨he1, ?_, hsne⟩⟩
              rw [← hg] at he2; exact he2
            · exact absurd hg hgne
          · have hbne := ofNat_ne_of_lt
              (a := (0 * 3 + g1) * 3 + (pd0 >>> 5))
              (b := (0 * 3 + g2) * 3 + (pd0 >>> 5)) (by omega) (by omega) (by omega)
            exact ⟨s1, s2, [UInt64.ofNat (pd0 &&& 31)],
              UInt64.ofNat ((0 * 3 + g1) * 3 + (pd0 >>> 5)),
              UInt64.ofNat ((0 * 3 + g2) * 3 + (pd0 >>> 5)), [],
              Or.inl ⟨he1, he2, by simp, hbne⟩⟩
        | cons d1 rest1 =>
          have hd1v := hsuf d1 (by simp)
          cases hpd1 : inputCharsetPos d1 with
          | none => rw [hpd1] at hd1v; cases hd1v
          | some pd1 =>
            have hpd1lt := inputCharsetPos_lt d1 pd1 hpd1
            have hd1div : pd1 >>> 5 < 3 := by rw [Nat.shiftRight_eq_div_pow]; omega
            have htl := charsToSymbolsAux_valid rest1 0 0 (fun c hc => hsuf c (by simp [hc]))
            cases htr : charsToSymbolsAux rest1 0 0 with
            | none => rw [htr] at htl; cases htl
            | some tl =>
              have he1 : charsToSymbolsAux (c1 :: d0 :: d1 :: rest1) 0 0 =
                  some (s1 :: UInt64.ofNat (pd0 &&& 31) :: UInt64.ofNat (pd1 &&& 31) ::
                    UInt64.ofNat (((0 * 3 + g1) * 3 + (pd0 >>> 5)) * 3 + (pd1 >>> 5)) :: tl) := by
                rw [charsToSymbolsAux_cons_some c1 (d0 :: d1 :: rest1) 0 0 p1 hc1]
                simp only [show (0 + 1 == 3) = false by decide, Bool.false_eq_true, ↓reduceIte]
                rw [charsToSymbolsAux_cons_some d0 (d1 :: rest1) _ 1 pd0 hpd0]
                simp only [show (1 + 1 == 3) = false by decide, Bool.false_eq_true, ↓reduceIte]
                rw [charsToSymbolsAux_cons_some d1 rest1 _ 2 pd1 hpd1, htr]; rfl
              have he2 : charsToSymbolsAux (c2 :: d0 :: d1 :: rest1) 0 0 =
                  some (s2 :: UInt64.ofNat (pd0 &&& 31) :: UInt64.ofNat (pd1 &&& 31) ::
                    UInt64.ofNat (((0 * 3 + g2) * 3 + (pd0 >>> 5)) * 3 + (pd1 >>> 5)) :: tl) := by
                rw [charsToSymbolsAux_cons_some c2 (d0 :: d1 :: rest1) 0 0 p2 hc2]
                simp only [show (0 + 1 == 3) = false by decide, Bool.false_eq_true, ↓reduceIte]
                rw [charsToSymbolsAux_cons_some d0 (d1 :: rest1) _ 1 pd0 hpd0]
                simp only [show (1 + 1 == 3) = false by decide, Bool.false_eq_true, ↓reduceIte]
                rw [charsToSymbolsAux_cons_some d1 rest1 _ 2 pd1 hpd1, htr]; rfl
              by_cases hg : g1 = g2
              · rcases hne_pair with hsne | hgne
                · refine ⟨s1, s2, [], 0, 0,
                    UInt64.ofNat (pd0 &&& 31) :: UInt64.ofNat (pd1 &&& 31) ::
                    UInt64.ofNat (((0 * 3 + g1) * 3 + (pd0 >>> 5)) * 3 + (pd1 >>> 5)) :: tl,
                    Or.inr ⟨he1, ?_, hsne⟩⟩
                  rw [← hg] at he2; exact he2
                · exact absurd hg hgne
              · have hbne := ofNat_ne_of_lt
                  (a := ((0 * 3 + g1) * 3 + (pd0 >>> 5)) * 3 + (pd1 >>> 5))
                  (b := ((0 * 3 + g2) * 3 + (pd0 >>> 5)) * 3 + (pd1 >>> 5)) (by omega) (by omega) (by omega)
                exact ⟨s1, s2, [UInt64.ofNat (pd0 &&& 31), UInt64.ofNat (pd1 &&& 31)],
                  UInt64.ofNat (((0 * 3 + g1) * 3 + (pd0 >>> 5)) * 3 + (pd1 >>> 5)),
                  UInt64.ofNat (((0 * 3 + g2) * 3 + (pd0 >>> 5)) * 3 + (pd1 >>> 5)), tl,
                  Or.inl ⟨he1, he2, by simp, hbne⟩⟩

theorem charsToSymbolsAux_prefix_split (pre suf1 suf2 : List Char) (cls cc : Nat)
    (hcc : cc ≤ 2) (hcls : cls < 3 ^ cc)
    (hpre : ∀ c ∈ pre, (inputCharsetPos c).isSome = true) :
    ∃ (prefSyms : List UInt64) (cls' cc' : Nat),
      cc' ≤ 2 ∧ cls' < 3 ^ cc' ∧
      (∀ v ∈ prefSyms, v.toNat < 32) ∧
      (∀ s1, charsToSymbolsAux suf1 cls' cc' = some s1 →
        charsToSymbolsAux (pre ++ suf1) cls cc = some (prefSyms ++ s1)) ∧
      (∀ s2, charsToSymbolsAux suf2 cls' cc' = some s2 →
        charsToSymbolsAux (pre ++ suf2) cls cc = some (prefSyms ++ s2)) := by
  induction pre generalizing cls cc with
  | nil =>
    exact ⟨[], cls, cc, hcc, hcls, (fun _ h => by cases h), (fun _ h => h), (fun _ h => h)⟩
  | cons ch rest ih =>
    have hchv := hpre ch (by simp)
    cases hp : inputCharsetPos ch with
    | none => rw [hp] at hchv; cases hchv
    | some pos =>
      have hplt := inputCharsetPos_lt ch pos hp
      have hmod : (UInt64.ofNat (pos &&& 31)).toNat < 32 := by
        have hm : pos &&& 31 = pos % 32 := Nat.and_two_pow_sub_one_eq_mod pos 5
        rw [hm]; have : pos % 32 < 32 := Nat.mod_lt pos (by omega)
        rw [UInt64.toNat_ofNat']; omega
      have hdiv : pos >>> 5 < 3 := by rw [Nat.shiftRight_eq_div_pow]; omega
      have hrest : ∀ c ∈ rest, (inputCharsetPos c).isSome = true := fun c hc => hpre c (by simp [hc])
      by_cases hcc2 : cc = 2
      · subst hcc2
        obtain ⟨ps, cls', cc', hcc', hcls', hps, hs1, hs2⟩ := ih 0 0 (by decide) (by decide) hrest
        have hcls9 : cls < 9 := hcls
        have hcls27_nat : cls * 3 + (pos >>> 5) < 32 := by omega
        have hcls27 : (UInt64.ofNat (cls * 3 + (pos >>> 5))).toNat < 32 := by
          rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; exact hcls27_nat
        refine ⟨UInt64.ofNat (pos &&& 31) :: UInt64.ofNat (cls * 3 + (pos >>> 5)) :: ps,
          cls', cc', hcc', hcls', ?_, ?_, ?_⟩
        · intro v hv
          simp only [List.mem_cons] at hv
          rcases hv with rfl | rfl | hm
          · exact hmod
          · exact hcls27
          · exact hps v hm
        · intro s1 h1
          simp only [List.cons_append]
          rw [charsToSymbolsAux_cons_some ch (rest ++ suf1) cls 2 pos hp, hs1 s1 h1]
          rfl
        · intro s2 h2
          simp only [List.cons_append]
          rw [charsToSymbolsAux_cons_some ch (rest ++ suf2) cls 2 pos hp, hs2 s2 h2]
          rfl
      · have hcc1 : cc + 1 ≤ 2 := by omega
        have hcls1 : cls * 3 + (pos >>> 5) < 3 ^ (cc + 1) := by rw [Nat.pow_succ]; omega
        obtain ⟨ps, cls', cc', hcc', hcls', hps, hs1, hs2⟩ :=
          ih (cls * 3 + (pos >>> 5)) (cc + 1) hcc1 hcls1 hrest
        have hne3 : ((cc + 1) == 3) = false := by simp; omega
        refine ⟨UInt64.ofNat (pos &&& 31) :: ps, cls', cc', hcc', hcls', ?_, ?_, ?_⟩
        · intro v hv
          simp only [List.mem_cons] at hv
          rcases hv with rfl | hm
          · exact hmod
          · exact hps v hm
        · intro s1 h1
          simp only [List.cons_append]
          rw [charsToSymbolsAux_cons_some ch (rest ++ suf1) cls cc pos hp, hne3]
          simp only [Bool.false_eq_true, ↓reduceIte, hs1 s1 h1]
        · intro s2 h2
          simp only [List.cons_append]
          rw [charsToSymbolsAux_cons_some ch (rest ++ suf2) cls cc pos hp, hne3]
          simp only [Bool.false_eq_true, ↓reduceIte, hs2 s2 h2]

theorem polyModSymbols_append (c : UInt64) (a b : List UInt64) :
    polyModSymbols c (a ++ b) = polyModSymbols (polyModSymbols c a) b := by
  simp [polyModSymbols, List.foldl_append]

theorem polyMod_ne_of_val_ne (c a1 a2 : UInt64) (hne : a1 ≠ a2) :
    polyMod c a1 ≠ polyMod c a2 := by
  intro heq
  unfold polyMod at heq
  have h1 := u64_xor_cancel_right heq
  have h2 := congrArg (fun x => ((c &&& 0x7ffffffff) <<< 5) ^^^ x) h1
  rw [← u64_xor_assoc, u64_xor_self, u64_zero_xor, ← u64_xor_assoc, u64_xor_self, u64_zero_xor] at h2
  exact hne h2

theorem descriptorChecksum_detects_single_char_error (pre suf : List Char) (c1 c2 : Char)
    (hne : c1 ≠ c2)
    (hpre : ∀ c ∈ pre, (inputCharsetPos c).isSome = true)
    (hsuf : ∀ c ∈ suf, (inputCharsetPos c).isSome = true)
    (hc1v : (inputCharsetPos c1).isSome = true)
    (hc2v : (inputCharsetPos c2).isSome = true) :
    descriptorChecksum (String.ofList (pre ++ c1 :: suf)) ≠
      descriptorChecksum (String.ofList (pre ++ c2 :: suf)) := by
  cases hp1 : inputCharsetPos c1 with
  | none => rw [hp1] at hc1v; cases hc1v
  | some p1 =>
    cases hp2 : inputCharsetPos c2 with
    | none => rw [hp2] at hc2v; cases hc2v
    | some p2 =>
      have hpne : p1 ≠ p2 := by
        intro heq; subst heq; exact hne (inputCharsetPos_inj hp1 hp2)
      obtain ⟨prefSyms, cls', cc', hcc', hcls', hpref32, hpre1, hpre2⟩ :=
        charsToSymbolsAux_prefix_split pre (c1 :: suf) (c2 :: suf) 0 0 (by decide) (by decide) hpre
      obtain ⟨a1, a2, mid, b1, b2, tail, hcases⟩ :=
        charsToSymbolsAux_split_diff suf c1 c2 cls' cc' p1 p2 hcc' hcls' hp1 hp2 hpne hsuf
      have h1_40 : Is40Bit (1 : UInt64) := by unfold Is40Bit; decide
      have hrep32 : ∀ v ∈ List.replicate 8 (0 : UInt64), v.toNat < 32 := by
        intro v hv; simp only [List.mem_replicate] at hv; rw [hv.2]; decide
      have hpref40 := polyModSymbols_is40Bit 1 prefSyms h1_40 hpref32
      let cPref := polyModSymbols 1 prefSyms
      rcases hcases with ⟨hs1, hs2, hmidlen, hbne⟩ | ⟨hs1, hs2, hane⟩
      · have hfull1 := hpre1 _ hs1
        have hfull2 := hpre2 _ hs2
        have h32_1 := charsToSymbolsAux_some_lt32 (c1 :: suf) cls' cc' _ hcls' hcc' hs1
        have h32_2 := charsToSymbolsAux_some_lt32 (c2 :: suf) cls' cc' _ hcls' hcc' hs2
        have ha1_32 : a1.toNat < 32 := h32_1 a1 (by simp)
        have ha2_32 : a2.toNat < 32 := h32_2 a2 (by simp)
        have hb1_32 : b1.toNat < 32 := h32_1 b1 (by simp)
        have hb2_32 : b2.toNat < 32 := h32_2 b2 (by simp)
        have hmid_32 : ∀ v ∈ mid, v.toNat < 32 := fun v hv => h32_1 v (by simp [hv])
        have htail_32 : ∀ v ∈ tail, v.toNat < 32 := fun v hv => h32_1 v (by simp [hv])
        have hne_mid := polyMod_two_errors_ne cPref a1 a2 b1 b2 mid ha1_32 ha2_32 hb1_32 hb2_32 hmidlen hbne
        have h40_1 : Is40Bit (polyModSymbols cPref (a1 :: mid ++ [b1])) :=
          polyModSymbols_is40Bit cPref _ hpref40 (fun v hv => by
            simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hv
            rcases hv with (rfl | hm) | rfl
            · exact ha1_32
            · exact hmid_32 v hm
            · exact hb1_32)
        have h40_2 : Is40Bit (polyModSymbols cPref (a2 :: mid ++ [b2])) :=
          polyModSymbols_is40Bit cPref _ hpref40 (fun v hv => by
            simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hv
            rcases hv with (rfl | hm) | rfl
            · exact ha2_32
            · exact hmid_32 v hm
            · exact hb2_32)
        have htr32 : ∀ v ∈ tail ++ List.replicate 8 0, v.toNat < 32 := fun v hv => by
          simp only [List.mem_append] at hv
          rcases hv with h1 | h2
          · exact htail_32 v h1
          · exact hrep32 v h2
        have hne_final := polyModSymbols_same_ne h40_1 h40_2 hne_mid (tail ++ List.replicate 8 0) htr32
        have h40_f1 := polyModSymbols_is40Bit _ _ h40_1 htr32
        have h40_f2 := polyModSymbols_is40Bit _ _ h40_2 htr32
        have h40_x1 : Is40Bit (polyModSymbols (polyModSymbols cPref (a1 :: mid ++ [b1])) (tail ++ List.replicate 8 0) ^^^ 1) := by
          unfold Is40Bit at h40_f1 ⊢; rw [UInt64.toNat_xor]; exact Nat.xor_lt_two_pow h40_f1 (by decide)
        have h40_x2 : Is40Bit (polyModSymbols (polyModSymbols cPref (a2 :: mid ++ [b2])) (tail ++ List.replicate 8 0) ^^^ 1) := by
          unfold Is40Bit at h40_f2 ⊢; rw [UInt64.toNat_xor]; exact Nat.xor_lt_two_pow h40_f2 (by decide)
        intro heq
        unfold descriptorChecksum descriptorChecksumChars charsToSymbols at heq
        simp only [String.toList_ofList, hfull1, hfull2] at heq
        have hcs : checksumFromVal (polyModSymbols 1 (prefSyms ++ (a1 :: mid ++ [b1] ++ tail) ++ List.replicate 8 0) ^^^ 1) =
            checksumFromVal (polyModSymbols 1 (prefSyms ++ (a2 :: mid ++ [b2] ++ tail) ++ List.replicate 8 0) ^^^ 1) := by
          have := congrArg String.toList heq
          simpa [String.toList_ofList] using this
        have hpm1 : polyModSymbols 1 (prefSyms ++ (a1 :: mid ++ [b1] ++ tail) ++ List.replicate 8 0) =
            polyModSymbols (polyModSymbols cPref (a1 :: mid ++ [b1])) (tail ++ List.replicate 8 0) := by
          have hassoc : prefSyms ++ (a1 :: mid ++ [b1] ++ tail) ++ List.replicate 8 0 =
              prefSyms ++ ((a1 :: mid ++ [b1]) ++ (tail ++ List.replicate 8 0)) := by simp [List.append_assoc]
          rw [hassoc, polyModSymbols_append, polyModSymbols_append]
        have hpm2 : polyModSymbols 1 (prefSyms ++ (a2 :: mid ++ [b2] ++ tail) ++ List.replicate 8 0) =
            polyModSymbols (polyModSymbols cPref (a2 :: mid ++ [b2])) (tail ++ List.replicate 8 0) := by
          have hassoc : prefSyms ++ (a2 :: mid ++ [b2] ++ tail) ++ List.replicate 8 0 =
              prefSyms ++ ((a2 :: mid ++ [b2]) ++ (tail ++ List.replicate 8 0)) := by simp [List.append_assoc]
          rw [hassoc, polyModSymbols_append, polyModSymbols_append]
        rw [hpm1, hpm2] at hcs
        have hval := checksumFromVal_inj h40_x1 h40_x2 hcs
        exact hne_final (u64_xor_cancel_right hval)
      · have hfull1 := hpre1 _ hs1
        have hfull2 := hpre2 _ hs2
        have h32_1 := charsToSymbolsAux_some_lt32 (c1 :: suf) cls' cc' _ hcls' hcc' hs1
        have h32_2 := charsToSymbolsAux_some_lt32 (c2 :: suf) cls' cc' _ hcls' hcc' hs2
        have ha1_32 : a1.toNat < 32 := h32_1 a1 (by simp)
        have ha2_32 : a2.toNat < 32 := h32_2 a2 (by simp)
        have htail_32 : ∀ v ∈ tail, v.toNat < 32 := fun v hv => h32_1 v (by simp [hv])
        have hne_a := polyMod_ne_of_val_ne cPref a1 a2 hane
        have h40_1 := polyMod_is40Bit cPref a1 ha1_32
        have h40_2 := polyMod_is40Bit cPref a2 ha2_32
        have htr32 : ∀ v ∈ tail ++ List.replicate 8 0, v.toNat < 32 := fun v hv => by
          simp only [List.mem_append] at hv
          rcases hv with h1 | h2
          · exact htail_32 v h1
          · exact hrep32 v h2
        have hne_final := polyModSymbols_same_ne h40_1 h40_2 hne_a (tail ++ List.replicate 8 0) htr32
        have h40_f1 := polyModSymbols_is40Bit _ _ h40_1 htr32
        have h40_f2 := polyModSymbols_is40Bit _ _ h40_2 htr32
        have h40_x1 : Is40Bit (polyModSymbols (polyMod cPref a1) (tail ++ List.replicate 8 0) ^^^ 1) := by
          unfold Is40Bit at h40_f1 ⊢; rw [UInt64.toNat_xor]; exact Nat.xor_lt_two_pow h40_f1 (by decide)
        have h40_x2 : Is40Bit (polyModSymbols (polyMod cPref a2) (tail ++ List.replicate 8 0) ^^^ 1) := by
          unfold Is40Bit at h40_f2 ⊢; rw [UInt64.toNat_xor]; exact Nat.xor_lt_two_pow h40_f2 (by decide)
        intro heq
        unfold descriptorChecksum descriptorChecksumChars charsToSymbols at heq
        simp only [String.toList_ofList, hfull1, hfull2] at heq
        have hcs : checksumFromVal (polyModSymbols 1 (prefSyms ++ (a1 :: tail) ++ List.replicate 8 0) ^^^ 1) =
            checksumFromVal (polyModSymbols 1 (prefSyms ++ (a2 :: tail) ++ List.replicate 8 0) ^^^ 1) := by
          have := congrArg String.toList heq
          simpa [String.toList_ofList] using this
        have hassoc1 : prefSyms ++ (a1 :: tail) ++ List.replicate 8 0 =
            prefSyms ++ (a1 :: (tail ++ List.replicate 8 0)) := by simp [List.append_assoc]
        have hassoc2 : prefSyms ++ (a2 :: tail) ++ List.replicate 8 0 =
            prefSyms ++ (a2 :: (tail ++ List.replicate 8 0)) := by simp [List.append_assoc]
        rw [hassoc1, hassoc2, polyModSymbols_append, polyModSymbols_append] at hcs
        have hfold1 : polyModSymbols cPref (a1 :: (tail ++ List.replicate 8 0)) =
            polyModSymbols (polyMod cPref a1) (tail ++ List.replicate 8 0) := rfl
        have hfold2 : polyModSymbols cPref (a2 :: (tail ++ List.replicate 8 0)) =
            polyModSymbols (polyMod cPref a2) (tail ++ List.replicate 8 0) := rfl
        rw [hfold1, hfold2] at hcs
        have hval := checksumFromVal_inj h40_x1 h40_x2 hcs
        exact hne_final (u64_xor_cancel_right hval)

def hexNib (c : Char) : Option Nat :=
  let n := c.toNat
  if 48 ≤ n && n ≤ 57 then some (n - 48)
  else if 97 ≤ n && n ≤ 102 then some (n - 87)
  else if 65 ≤ n && n ≤ 70 then some (n - 55)
  else none

def hexToBytesAux : List Char → Option (List UInt8)
  | [] => some []
  | c1 :: c2 :: rest =>
    match hexNib c1, hexNib c2, hexToBytesAux rest with
    | some h, some l, some tl => some (UInt8.ofNat (h * 16 + l) :: tl)
    | _, _, _ => none
  | [_] => none

def hexToBytes (s : String) : Option (List UInt8) :=
  hexToBytesAux s.toList

def nibHex (n : Nat) : Char :=
  let d := n % 16
  if d < 10 then Char.ofNat (48 + d) else Char.ofNat (87 + d)

def bytesToHex (bs : List UInt8) : String :=
  String.ofList (bs.flatMap fun b => [nibHex (b.toNat / 16), nibHex (b.toNat % 16)])

def insertSortedBytes (x : List UInt8) : List (List UInt8) → List (List UInt8)
  | [] => [x]
  | y :: ys => if lexLt x y then x :: y :: ys else y :: insertSortedBytes x ys

def sortBytes : List (List UInt8) → List (List UInt8)
  | [] => []
  | x :: xs => insertSortedBytes x (sortBytes xs)

theorem insertSortedBytes_length (x : List UInt8) (xs : List (List UInt8)) :
    (insertSortedBytes x xs).length = xs.length + 1 := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    unfold insertSortedBytes
    split <;> simp [ih]

theorem sortBytes_length (xs : List (List UInt8)) : (sortBytes xs).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons x rest ih => simp [sortBytes, insertSortedBytes_length, ih]

theorem insertSortedBytes_mem (x z : List UInt8) (xs : List (List UInt8)) :
    z ∈ insertSortedBytes x xs ↔ z = x ∨ z ∈ xs := by
  induction xs with
  | nil => simp [insertSortedBytes]
  | cons y ys ih =>
    unfold insertSortedBytes
    split
    · simp
    · simp only [List.mem_cons, ih]
      constructor
      · rintro (rfl | rfl | h)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr h)
      · rintro (rfl | rfl | h)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr h)

theorem sortBytes_mem (z : List UInt8) (xs : List (List UInt8)) :
    z ∈ sortBytes xs ↔ z ∈ xs := by
  induction xs with
  | nil => simp [sortBytes]
  | cons x rest ih =>
    simp only [sortBytes, insertSortedBytes_mem, List.mem_cons, ih]

inductive ParseCtx where
  | top
  | p2sh
  | p2wpkh
  | p2wsh
  | p2tr
  deriving DecidableEq, Repr

inductive TapTree where
  | leaf (script : List UInt8) (repr : String)
  | branch (l r : TapTree)
  deriving DecidableEq, Repr

inductive Desc where
  | pk (pk : List UInt8)
  | pkXOnly (xpk : List UInt8)
  | pkh (pk : List UInt8)
  | wpkh (pk : List UInt8)
  | sh (sub : Desc)
  | wsh (sub : Desc)
  | multi (k : Nat) (pks : List (List UInt8))
  | sortedmulti (k : Nat) (pks : List (List UInt8))
  | tr (internalKey : List UInt8) (tree : Option TapTree)
  | raw (script : List UInt8)
  | addr (dest : Destination)
  | combo (pk : List UInt8)
  deriving DecidableEq, Repr

def tapTreeToString : TapTree → String
  | .leaf _ s => s
  | .branch l r => "{" ++ tapTreeToString l ++ "," ++ tapTreeToString r ++ "}"

def descToString : Desc → String
  | .pk pk => "pk(" ++ bytesToHex pk ++ ")"
  | .pkXOnly xpk => "pk(" ++ bytesToHex xpk ++ ")"
  | .pkh pk => "pkh(" ++ bytesToHex pk ++ ")"
  | .wpkh pk => "wpkh(" ++ bytesToHex pk ++ ")"
  | .sh sub => "sh(" ++ descToString sub ++ ")"
  | .wsh sub => "wsh(" ++ descToString sub ++ ")"
  | .multi k pks => "multi(" ++ toString k ++ (pks.foldl (fun acc pk => acc ++ "," ++ bytesToHex pk) "") ++ ")"
  | .sortedmulti k pks => "sortedmulti(" ++ toString k ++ (pks.foldl (fun acc pk => acc ++ "," ++ bytesToHex pk) "") ++ ")"
  | .tr ik none => "tr(" ++ bytesToHex ik ++ ")"
  | .tr ik (some t) => "tr(" ++ bytesToHex ik ++ "," ++ tapTreeToString t ++ ")"
  | .raw s => "raw(" ++ bytesToHex s ++ ")"
  | .addr _ => "addr()"
  | .combo pk => "combo(" ++ bytesToHex pk ++ ")"

def descToStringWithChecksum (d : Desc) : String :=
  addChecksum (descToString d)

def toXOnlyBytes (pk : List UInt8) : List UInt8 :=
  if pk.length == 33 then pk.drop 1 else pk

def tapTreeMerkleRoot : TapTree → List UInt8
  | .leaf s _ => computeTapleafHash 0xc0 s
  | .branch l r => computeTapbranchHash (tapTreeMerkleRoot l) (tapTreeMerkleRoot r)

def expandDesc : Desc → List (List UInt8)
  | .pk pk => [getScriptForRawPubKey pk]
  | .pkXOnly xpk => [scriptPush xpk ++ [0xac]]
  | .pkh pk => [getScriptForDestination (.pkHash (hash160 pk))]
  | .wpkh pk => [getScriptForDestination (.witnessV0KeyHash (hash160 pk))]
  | .sh sub =>
    match expandDesc sub with
    | [s] => [getScriptForDestination (.scriptHash (hash160 s))]
    | _ => []
  | .wsh sub =>
    match expandDesc sub with
    | [s] => [getScriptForDestination (.witnessV0ScriptHash (sha256 s))]
    | _ => []
  | .multi k pks => [getScriptForMultisig k pks]
  | .sortedmulti k pks => [getScriptForMultisig k (sortBytes pks)]
  | .tr ik tree =>
    let xpk := toXOnlyBytes ik
    let mr : Option (List UInt8) := tree.map tapTreeMerkleRoot
    match createTapTweak xpk mr with
    | some (qx, _) => [getScriptForDestination (.witnessV1Taproot qx)]
    | none => []
  | .raw s => [s]
  | .addr dest => [getScriptForDestination dest]
  | .combo pk =>
    let p2pk := getScriptForRawPubKey pk
    let p2pkh := getScriptForDestination (.pkHash (hash160 pk))
    if pk.length == 33 && (pk.getD 0 0 == 0x02 || pk.getD 0 0 == 0x03) then
      let p2wpkh := getScriptForDestination (.witnessV0KeyHash (hash160 pk))
      let p2shWpkh := getScriptForDestination (.scriptHash (hash160 p2wpkh))
      [p2pk, p2pkh, p2wpkh, p2shWpkh]
    else
      [p2pk, p2pkh]

def stripFunc (name s : String) : Option String :=
  let pref := name ++ "("
  if s.startsWith pref && s.endsWith ")" then
    let cs := s.toList
    let inner := (cs.drop pref.length).dropLast
    some (String.ofList inner)
  else none

def splitTopCommasAux : List Char → Nat → Nat → List Char → List String → List String
  | [], _, _, cur, acc => acc ++ [String.ofList cur.reverse]
  | c :: rest, dp, db, cur, acc =>
    if c == ',' && dp == 0 && db == 0 then
      splitTopCommasAux rest dp db [] (acc ++ [String.ofList cur.reverse])
    else
      let dp' := if c == '(' then dp + 1 else if c == ')' then dp - 1 else dp
      let db' := if c == '{' then db + 1 else if c == '}' then db - 1 else db
      splitTopCommasAux rest dp' db' (c :: cur) acc

def splitTopCommas (s : String) : List String :=
  splitTopCommasAux s.toList 0 0 [] []

def parseHexPubkey (s : String) (ctx : ParseCtx) : Option (List UInt8) :=
  match hexToBytes s with
  | none => none
  | some bs =>
    match ctx with
    | .p2tr =>
      if bs.length == 32 then
        if (liftX bs).isSome then some bs else none
      else if bs.length == 33 && (bs.getD 0 0 == 0x02 || bs.getD 0 0 == 0x03) then
        if (parsePubKey bs).isSome then some bs else none
      else none
    | .p2wpkh | .p2wsh =>
      if bs.length == 33 && (bs.getD 0 0 == 0x02 || bs.getD 0 0 == 0x03) then
        if (parsePubKey bs).isSome then some bs else none
      else none
    | .top | .p2sh =>
      if (bs.length == 33 && (bs.getD 0 0 == 0x02 || bs.getD 0 0 == 0x03)) ||
         (bs.length == 65 && bs.getD 0 0 == 0x04) then
        if (parsePubKey bs).isSome then some bs else none
      else none

def parseNatStrict (s : String) : Option Nat :=
  let cs := s.toList
  if cs.isEmpty then none
  else if cs.all (fun c => 48 ≤ c.toNat && c.toNat ≤ 57) then
    some (cs.foldl (fun acc c => acc * 10 + (c.toNat - 48)) 0)
  else none

def parseAllPubkeys (ss : List String) (ctx : ParseCtx) : Option (List (List UInt8)) :=
  match ss with
  | [] => some []
  | s :: rest =>
    match parseHexPubkey s ctx, parseAllPubkeys rest ctx with
    | some pk, some pks => some (pk :: pks)
    | _, _ => none

def parseTapTreeAux (fuel : Nat) (s : String) : Option TapTree :=
  match fuel with
  | 0 => none
  | fuel' + 1 =>
    if s.startsWith "{" && s.endsWith "}" then
      let inner := String.ofList ((s.toList.drop 1).dropLast)
      match splitTopCommas inner with
      | [ls, rs] =>
        match parseTapTreeAux fuel' ls, parseTapTreeAux fuel' rs with
        | some l, some r => some (.branch l r)
        | _, _ => none
      | _ => none
    else
      match stripFunc "pk" s with
      | some inner =>
        match parseHexPubkey inner .p2tr with
        | some pk =>
          let xpk := toXOnlyBytes pk
          some (.leaf (scriptPush xpk ++ [0xac]) ("pk(" ++ bytesToHex pk ++ ")"))
        | none => none
      | none => none

def parseDescAux (fuel : Nat) (s : String) (ctx : ParseCtx) : Option Desc :=
  match fuel with
  | 0 => none
  | fuel' + 1 =>
    match stripFunc "pk" s with
    | some inner =>
      match parseHexPubkey inner ctx with
      | some pk =>
        if ctx == .p2tr then some (.pkXOnly (toXOnlyBytes pk))
        else some (.pk pk)
      | none => none
    | none =>
      match stripFunc "pkh" s with
      | some inner =>
        if ctx == .p2tr then none
        else
          match parseHexPubkey inner ctx with
          | some pk => some (.pkh pk)
          | none => none
      | none =>
        match stripFunc "wpkh" s with
        | some inner =>
          if ctx != .top && ctx != .p2sh then none
          else
            match parseHexPubkey inner .p2wpkh with
            | some pk => some (.wpkh pk)
            | none => none
        | none =>
          match stripFunc "sh" s with
          | some inner =>
            if ctx != .top then none
            else
              match parseDescAux fuel' inner .p2sh with
              | some sub => some (.sh sub)
              | none => none
          | none =>
            match stripFunc "wsh" s with
            | some inner =>
              if ctx != .top && ctx != .p2sh then none
              else
                match parseDescAux fuel' inner .p2wsh with
                | some sub => some (.wsh sub)
                | none => none
            | none =>
              match stripFunc "combo" s with
              | some inner =>
                if ctx != .top then none
                else
                  match parseHexPubkey inner .top with
                  | some pk => some (.combo pk)
                  | none => none
              | none =>
                match stripFunc "raw" s with
                | some inner =>
                  if ctx != .top || inner.isEmpty then none
                  else
                    match hexToBytes inner with
                    | some bs => some (.raw bs)
                    | none => none
                | none =>
                  let multiOpt :=
                    match stripFunc "multi" s with
                    | some inner => some (false, inner)
                    | none =>
                      match stripFunc "sortedmulti" s with
                      | some inner => some (true, inner)
                      | none => none
                  match multiOpt with
                  | some (isSorted, inner) =>
                    if ctx != .top && ctx != .p2sh && ctx != .p2wsh then none
                    else
                      match splitTopCommas inner with
                      | kStr :: pkStrs =>
                        match parseNatStrict kStr, parseAllPubkeys pkStrs ctx with
                        | some k, some pks =>
                          let nKeys := pks.length
                          let scriptSize := pks.foldl (fun acc pk => acc + pk.length + 1) 0
                          if nKeys == 0 || nKeys > 20 || k < 1 || k > nKeys then none
                          else if ctx == .top && nKeys > 3 then none
                          else if ctx == .p2sh && scriptSize + 3 > 520 then none
                          else if isSorted then some (.sortedmulti k pks) else some (.multi k pks)
                        | _, _ => none
                      | _ => none
                  | none =>
                    match stripFunc "tr" s with
                    | some inner =>
                      if ctx != .top then none
                      else
                        match splitTopCommas inner with
                        | [ikStr] =>
                          match parseHexPubkey ikStr .p2tr with
                          | some ik => some (.tr ik none)
                          | none => none
                        | [ikStr, treeStr] =>
                          match parseHexPubkey ikStr .p2tr, parseTapTreeAux fuel' treeStr with
                          | some ik, some tree => some (.tr ik (some tree))
                          | _, _ => none
                        | _ => none
                    | none => none

def parseDescriptor (s : String) : Option Desc :=
  let cs := s.toList
  let body :=
    match findCharIdxAux '#' cs 0 with
    | none => some s
    | some idx =>
      let bStr := String.ofList (cs.take idx)
      let cStr := String.ofList (cs.drop (idx + 1))
      if cStr.length == 8 && cStr == descriptorChecksum bStr then some bStr else none
  match body with
  | none => none
  | some b => parseDescAux (b.length + 1) b .top

theorem sha256_len (m : List UInt8) : (sha256 m).length = 32 := by
  simp [sha256, digest, be32bytes]

theorem hash160_len (m : List UInt8) : (hash160 m).length = 20 := by
  simp [hash160, ripemd160, le32bytes]

theorem expand_pk_solver (pk : List UInt8) (hv : validPubKeySize pk = true) :
    ∀ s ∈ expandDesc (.pk pk), solver s = (.pubkey, [pk]) := by
  intro s hs
  simp only [expandDesc, List.mem_singleton] at hs
  subst hs
  exact solver_getScriptFor_rawPubKey pk hv

theorem expand_pkh_solver (pk : List UInt8) :
    ∀ s ∈ expandDesc (.pkh pk), solver s = (.pubkeyhash, [hash160 pk]) := by
  intro s hs
  simp only [expandDesc, List.mem_singleton] at hs
  subst hs
  exact solver_getScriptFor_pkh (hash160 pk) (hash160_len pk)

theorem expand_wpkh_solver (pk : List UInt8) :
    ∀ s ∈ expandDesc (.wpkh pk), solver s = (.witnessV0Keyhash, [hash160 pk]) := by
  intro s hs
  simp only [expandDesc, List.mem_singleton] at hs
  subst hs
  exact solver_getScriptFor_wpkh (hash160 pk) (hash160_len pk)

theorem expand_sh_solver (sub : Desc) :
    ∀ s ∈ expandDesc (.sh sub), ∃ h, h.length = 20 ∧ solver s = (.scripthash, [h]) := by
  intro s hs
  unfold expandDesc at hs
  cases he : expandDesc sub with
  | nil => simp [he] at hs
  | cons inner rest =>
    cases rest with
    | nil =>
      simp only [he, List.mem_singleton] at hs
      subst hs
      exact ⟨hash160 inner, hash160_len inner, solver_getScriptFor_sh (hash160 inner) (hash160_len inner)⟩
    | cons _ _ => simp [he] at hs

theorem expand_wsh_solver (sub : Desc) :
    ∀ s ∈ expandDesc (.wsh sub), ∃ h, h.length = 32 ∧ solver s = (.witnessV0Scripthash, [h]) := by
  intro s hs
  unfold expandDesc at hs
  cases he : expandDesc sub with
  | nil => simp [he] at hs
  | cons inner rest =>
    cases rest with
    | nil =>
      simp only [he, List.mem_singleton] at hs
      subst hs
      exact ⟨sha256 inner, sha256_len inner, solver_getScriptFor_wsh (sha256 inner) (sha256_len inner)⟩
    | cons _ _ => simp [he] at hs

theorem createTapTweak_len (ik : List UInt8) (mr : Option (List UInt8)) (qx : List UInt8) (par : Bool)
    (h : createTapTweak ik mr = some (qx, par)) : qx.length = 32 := by
  unfold createTapTweak at h
  cases hlx : liftX ik with
  | none => rw [hlx] at h; cases h
  | some P =>
    rw [hlx] at h
    dsimp only at h
    split at h
    · cases h
    · cases hpa : pointAdd P (scalarMul (beNat (computeTapTweakHash ik mr)) G) with
      | inf => rw [hpa] at h; cases h
      | affine x y =>
        rw [hpa] at h
        injection h with hp
        have hqx : natToBe32 x = qx := congrArg Prod.fst hp
        rw [← hqx]
        exact natToBe32_length x

theorem expand_tr_solver (ik : List UInt8) (tree : Option TapTree) :
    ∀ s ∈ expandDesc (.tr ik tree), ∃ qx, qx.length = 32 ∧ solver s = (.witnessV1Taproot, [qx]) := by
  intro s hs
  unfold expandDesc at hs
  dsimp only at hs
  cases ht : createTapTweak (toXOnlyBytes ik) (tree.map tapTreeMerkleRoot) with
  | none => rw [ht] at hs; cases hs
  | some qp =>
    rcases qp with ⟨qx, par⟩
    rw [ht] at hs
    simp only [List.mem_singleton] at hs
    subst hs
    have hlen := createTapTweak_len _ _ qx par ht
    exact ⟨qx, hlen, solver_getScriptFor_taproot qx hlen⟩

theorem expand_multi_solver (k : Nat) (pks : List (List UInt8))
    (h1 : 1 ≤ k) (h2 : k ≤ pks.length) (h3 : pks.length ≤ 20)
    (hpks : ∀ pk ∈ pks, validPubKeySize pk = true) :
    ∀ s ∈ expandDesc (.multi k pks),
      solver s = (.multisig, [UInt8.ofNat k] :: pks ++ [[UInt8.ofNat pks.length]]) := by
  intro s hs
  simp only [expandDesc, List.mem_singleton] at hs
  subst hs
  exact solver_getScriptFor_multisig k pks h1 h2 h3 hpks

theorem expand_sortedmulti_solver (k : Nat) (pks : List (List UInt8))
    (h1 : 1 ≤ k) (h2 : k ≤ pks.length) (h3 : pks.length ≤ 20)
    (hpks : ∀ pk ∈ pks, validPubKeySize pk = true) :
    ∀ s ∈ expandDesc (.sortedmulti k pks),
      solver s = (.multisig, [UInt8.ofNat k] :: sortBytes pks ++ [[UInt8.ofNat pks.length]]) := by
  intro s hs
  simp only [expandDesc, List.mem_singleton] at hs
  subst hs
  have hlen := sortBytes_length pks
  have hsk : ∀ pk ∈ sortBytes pks, validPubKeySize pk = true := fun pk hpk =>
    hpks pk ((sortBytes_mem pk pks).mp hpk)
  have hres := solver_getScriptFor_multisig k (sortBytes pks) h1 (by omega) (by omega) hsk
  simpa [hlen] using hres

end Descriptor
