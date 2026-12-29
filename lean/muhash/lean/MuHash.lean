import Common.Sha256
import Common.ChaCha20
import Num3072

open Num3072

namespace MuHash

def toNum3072 (data : List UInt8) : Nat :=
  fromBytes (ChaCha20.keystream384 (Sha256.sha256 data))

structure MuHashState where
  num : Nat
  den : Nat
  deriving Repr, DecidableEq

def empty : MuHashState :=
  { num := setToOne, den := setToOne }

def singleton (data : List UInt8) : MuHashState :=
  { num := toNum3072 data, den := setToOne }

def insert (st : MuHashState) (data : List UInt8) : MuHashState :=
  { num := multiply st.num (toNum3072 data), den := st.den }

def remove (st : MuHashState) (data : List UInt8) : MuHashState :=
  { num := st.num, den := multiply st.den (toNum3072 data) }

def mulAssign (a b : MuHashState) : MuHashState :=
  { num := multiply a.num b.num, den := multiply a.den b.den }

def divAssign (a b : MuHashState) : MuHashState :=
  { num := multiply a.num b.den, den := multiply a.den b.num }

def finalize (st : MuHashState) : MuHashState × List UInt8 :=
  let q := Num3072.divide st.num st.den
  ({ num := q, den := setToOne }, Sha256.sha256 (toBytes q))

def finalizeHash (st : MuHashState) : List UInt8 :=
  (finalize st).2

def serializeState (st : MuHashState) : List UInt8 :=
  toBytes st.num ++ toBytes st.den

def deserializeState (bs : List UInt8) : MuHashState :=
  { num := fromBytes (bs.take 384), den := fromBytes (bs.drop 384) }

theorem serializeState_length (st : MuHashState) : (serializeState st).length = 768 := by
  unfold serializeState
  rw [List.length_append, toBytes_length, toBytes_length]

theorem deserializeState_serializeState (st : MuHashState) :
    deserializeState (serializeState st) = { num := st.num % MOD3072, den := st.den % MOD3072 } := by
  unfold deserializeState serializeState
  have hlen : (toBytes st.num).length = 384 := toBytes_length st.num
  rw [List.take_append_of_le_length (by omega),
      List.take_of_length_le (by omega),
      List.drop_append_of_le_length (by omega),
      List.drop_of_length_le (by omega),
      List.nil_append,
      fromBytes_toBytes, fromBytes_toBytes]

theorem toNum3072_lt_mod3072 (data : List UInt8) : toNum3072 data < MOD3072 :=
  fromBytes_lt_mod3072 _

theorem insert_comm (st : MuHashState) (x y : List UInt8) :
    insert (insert st x) y = insert (insert st y) x := by
  unfold insert
  simp only [MuHashState.mk.injEq, and_true]
  rw [multiply_assoc, multiply_comm (toNum3072 x) (toNum3072 y), ← multiply_assoc]

theorem remove_comm (st : MuHashState) (x y : List UInt8) :
    remove (remove st x) y = remove (remove st y) x := by
  unfold remove
  simp only [MuHashState.mk.injEq, true_and]
  rw [multiply_assoc, multiply_comm (toNum3072 x) (toNum3072 y), ← multiply_assoc]

theorem insert_remove_comm (st : MuHashState) (x y : List UInt8) :
    insert (remove st y) x = remove (insert st x) y := by
  cases st
  unfold insert remove
  rfl

theorem mulAssign_comm (a b : MuHashState) : mulAssign a b = mulAssign b a := by
  unfold mulAssign
  rw [multiply_comm a.num b.num, multiply_comm a.den b.den]

theorem mulAssign_assoc (a b c : MuHashState) :
    mulAssign (mulAssign a b) c = mulAssign a (mulAssign b c) := by
  unfold mulAssign
  rw [multiply_assoc a.num b.num c.num, multiply_assoc a.den b.den c.den]

theorem mulAssign_empty_right (a : MuHashState) (hn : a.num < P) (hd : a.den < P) :
    mulAssign a empty = a := by
  unfold mulAssign empty
  rw [multiply_one_right a.num hn, multiply_one_right a.den hd]

theorem mulAssign_empty_left (a : MuHashState) (hn : a.num < P) (hd : a.den < P) :
    mulAssign empty a = a := by
  rw [mulAssign_comm]
  exact mulAssign_empty_right a hn hd

theorem gcd_mod_iff (a m : Nat) : Nat.gcd (a % m) m = Nat.gcd a m := by
  symm
  rw [Nat.gcd_comm, Nat.gcd_rec, Nat.gcd_comm]

theorem coprime_of_gcd_mod (a m : Nat) (h : Nat.gcd (a % m) m = 1) : Nat.Coprime a m := by
  unfold Nat.Coprime
  rw [← gcd_mod_iff]
  exact h

theorem gcd_mod_of_coprime (a m : Nat) (h : Nat.Coprime a m) : Nat.gcd (a % m) m = 1 := by
  rw [gcd_mod_iff]
  exact h

theorem modInv_mul_eq (a b : Nat) (ha : Nat.gcd (a % P) P = 1) (hb : Nat.gcd (b % P) P = 1) :
    modInv (a * b) = (modInv a * modInv b) % P := by
  have hab : Nat.gcd ((a * b) % P) P = 1 :=
    gcd_mod_of_coprime (a * b) P ((coprime_of_gcd_mod a P ha).mul_left (coprime_of_gcd_mod b P hb))
  have h1 : (a * b * modInv (a * b)) % P = 1 := mul_modInv_eq_one (a * b) hab
  have h2 : (a * b * ((modInv a * modInv b) % P)) % P = 1 := by
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
    have hrearr : a * b * (modInv a * modInv b) = (a * modInv a) * (b * modInv b) := by
      calc a * b * (modInv a * modInv b)
          = a * (b * (modInv a * modInv b)) := Nat.mul_assoc _ _ _
        _ = a * (modInv a * (b * modInv b)) := by rw [Nat.mul_left_comm b]
        _ = (a * modInv a) * (b * modInv b) := (Nat.mul_assoc _ _ _).symm
    rw [hrearr, Nat.mul_mod, mul_modInv_eq_one a ha, mul_modInv_eq_one b hb]
    simp [Nat.mod_eq_of_lt one_lt_P]
  have hleft : (modInv (a * b) * ((a * b) * ((modInv a * modInv b) % P))) % P = modInv (a * b) := by
    rw [Nat.mul_mod, h2, Nat.mul_one, Nat.mod_mod, Nat.mod_eq_of_lt (modInv_lt_P _)]
  have hright : (modInv (a * b) * ((a * b) * ((modInv a * modInv b) % P))) % P = (modInv a * modInv b) % P := by
    rw [← Nat.mul_assoc, Nat.mul_comm (modInv (a * b)) (a * b), Nat.mul_mod, h1, Nat.one_mul, Nat.mod_mod, Nat.mod_mod]
  rw [← hleft, hright]

theorem cancel_quot_val (num den v : Nat)
    (hn : num < MOD3072) (hd : den < MOD3072) (hv : v < MOD3072)
    (hgv : Nat.gcd (v % P) P = 1) (hgd : Nat.gcd (den % P) P = 1) :
    Num3072.divide (multiply num v) (multiply den v) = Num3072.divide num den := by
  unfold Num3072.divide multiply
  rw [Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt hd, Nat.mod_eq_of_lt hv]
  have h1 : (num * v) % P % P = (num * v) % P := Nat.mod_mod _ _
  rw [h1]
  have hlt1 : (num * v) % P < MOD3072 :=
    Nat.lt_trans (Nat.mod_lt _ P_pos) P_lt_mod3072
  have hlt2 : modInv ((den * v) % P) < MOD3072 :=
    Nat.lt_trans (modInv_lt_P _) P_lt_mod3072
  have hlt3 : num % P < MOD3072 := Nat.lt_trans (Nat.mod_lt _ P_pos) P_lt_mod3072
  have hlt4 : modInv den < MOD3072 := Nat.lt_trans (modInv_lt_P _) P_lt_mod3072
  rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2, Nat.mod_eq_of_lt hlt3, Nat.mod_eq_of_lt hlt4]
  have hinvMod : modInv ((den * v) % P) = modInv (den * v) := by
    unfold modInv
    simp
  rw [hinvMod, modInv_mul_eq den v hgd hgv]
  rw [Nat.mul_mod, Nat.mod_mod, Nat.mod_mod, ← Nat.mul_mod]
  have hrearr : num * v * (modInv den * modInv v) =
      (num * modInv den) * (v * modInv v) := by
    calc num * v * (modInv den * modInv v)
        = num * (v * (modInv den * modInv v)) := Nat.mul_assoc _ _ _
      _ = num * (modInv den * (v * modInv v)) := by rw [Nat.mul_left_comm v]
      _ = (num * modInv den) * (v * modInv v) := (Nat.mul_assoc _ _ _).symm
  rw [hrearr, Nat.mul_mod (num * modInv den), mul_modInv_eq_one v hgv,
      Nat.mul_one, Nat.mod_mod]
  rw [Nat.mul_mod num, Nat.mod_eq_of_lt (modInv_lt_P den)]

theorem insert_remove_cancel_quot (st : MuHashState) (x : List UInt8)
    (hn : st.num < MOD3072) (hd : st.den < MOD3072)
    (hdx : Nat.gcd (toNum3072 x % P) P = 1) (hdd : Nat.gcd (st.den % P) P = 1) :
    Num3072.divide (remove (insert st x) x).num (remove (insert st x) x).den =
    Num3072.divide st.num st.den := by
  cases st with
  | mk num den =>
    exact cancel_quot_val num den (toNum3072 x) hn hd (toNum3072_lt_mod3072 x) hdx hdd

theorem insert_remove_cancel_finalize (st : MuHashState) (x : List UInt8)
    (hn : st.num < MOD3072) (hd : st.den < MOD3072)
    (hdx : Nat.gcd (toNum3072 x % P) P = 1) (hdd : Nat.gcd (st.den % P) P = 1) :
    finalizeHash (remove (insert st x) x) = finalizeHash st := by
  unfold finalizeHash finalize
  dsimp only
  rw [insert_remove_cancel_quot st x hn hd hdx hdd]

theorem finalize_idempotent (st : MuHashState) :
    (finalize (finalize st).1).2 = (finalize st).2 := by
  unfold finalize
  dsimp only
  rw [divide_one_right, Nat.mod_eq_of_lt (divide_lt_P st.num st.den)]

theorem divAssign_self_finalize (st : MuHashState)
    (hn : st.num < MOD3072) (hd : st.den < MOD3072)
    (hgn : Nat.gcd (st.num % P) P = 1) (hgd : Nat.gcd (st.den % P) P = 1) :
    finalizeHash (divAssign st st) = finalizeHash empty := by
  unfold finalizeHash finalize divAssign empty
  dsimp only
  rw [multiply_comm st.den st.num]
  have hcop : Nat.gcd (multiply st.num st.den % P) P = 1 := by
    unfold multiply
    rw [Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt hd, Nat.mod_mod]
    exact gcd_mod_of_coprime (st.num * st.den) P
      ((coprime_of_gcd_mod st.num P hgn).mul_left (coprime_of_gcd_mod st.den P hgd))
  rw [divide_self_eq_one _ hcop, divide_one_right]
  unfold setToOne
  rw [Nat.mod_eq_of_lt one_lt_P]

end MuHash
