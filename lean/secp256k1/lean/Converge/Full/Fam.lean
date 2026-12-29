import Converge.Full.D

namespace Converge.Full

open Converge

def E : Nat → List Edge
  | 0 => U0
  | 2 => U2
  | 4 => U4
  | 6 => U6
  | 8 => U8
  | 10 => U10
  | 12 => U12
  | _ => marker

theorem e0 : E 0 = U0 := rfl
theorem e2 : E 2 = U2 := rfl
theorem e4 : E 4 = U4 := rfl
theorem e6 : E 6 = U6 := rfl
theorem e8 : E 8 = U8 := rfl
theorem e10 : E 10 = U10 := rfl
theorem e12 : E 12 = U12 := rfl

theorem eodd (p : Nat) (hp : p % 2 = 1) : E p = marker := by
  unfold E
  split <;> first | rfl | omega

def YN : Nat → Nat
  | 0 => 1099511628876
  | 2 => 1071001559480
  | 4 => 1075472146392
  | 6 => 1081030852565
  | 8 => 1074592671042
  | 10 => 1072149559700
  | 12 => 1078805029764
  | _ => 0

def aN : Nat := 860533261511

def F (M : Int) : Fam := ⟨2, 14, E, (aN : Int), 1099511627776, M⟩

def BXv : Int := 1795009548006

def BYv : Int := 1099511628876

def bxv : Int := 455312709416

def byv : Int := 700481091410

end Converge.Full
