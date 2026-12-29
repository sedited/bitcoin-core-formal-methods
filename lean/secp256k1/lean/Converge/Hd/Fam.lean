import Converge.Hd.D0
import Converge.Hd.D1
import Converge.Hd.D2
import Converge.Hd.D3
import Converge.Hd.D4
import Converge.Hd.D5

namespace Converge.Hd

open Converge

def E : Nat → List Edge
  | 0 => U0
  | 1 => U1
  | 2 => U2
  | 3 => U3
  | 4 => U4
  | 5 => U5
  | 6 => U6
  | 7 => U7
  | 8 => U8
  | 9 => U9
  | 10 => U10
  | 11 => U11
  | 12 => U12
  | 13 => U13
  | 14 => U14
  | 15 => U15
  | 16 => U16
  | 17 => U17
  | 18 => U18
  | 19 => U19
  | 20 => U20
  | 21 => U21
  | 22 => U22
  | 23 => U23
  | 24 => U24
  | 25 => U25
  | 26 => U26
  | 27 => U27
  | 28 => U28
  | 29 => U29
  | 30 => U30
  | 31 => U31
  | 32 => U32
  | 33 => U33
  | 34 => U34
  | 35 => U35
  | 36 => U36
  | 37 => U37
  | 38 => U38
  | 39 => U39
  | 40 => U40
  | 41 => U41
  | 42 => U42
  | 43 => U43
  | 44 => U44
  | 45 => U45
  | 46 => U46
  | 47 => U47
  | 48 => U48
  | 49 => U49
  | 50 => U50
  | 51 => U51
  | 52 => U52
  | 53 => U53
  | _ => []

theorem e0 : E 0 = U0 := rfl
theorem e1 : E 1 = U1 := rfl
theorem e2 : E 2 = U2 := rfl
theorem e3 : E 3 = U3 := rfl
theorem e4 : E 4 = U4 := rfl
theorem e5 : E 5 = U5 := rfl
theorem e6 : E 6 = U6 := rfl
theorem e7 : E 7 = U7 := rfl
theorem e8 : E 8 = U8 := rfl
theorem e9 : E 9 = U9 := rfl
theorem e10 : E 10 = U10 := rfl
theorem e11 : E 11 = U11 := rfl
theorem e12 : E 12 = U12 := rfl
theorem e13 : E 13 = U13 := rfl
theorem e14 : E 14 = U14 := rfl
theorem e15 : E 15 = U15 := rfl
theorem e16 : E 16 = U16 := rfl
theorem e17 : E 17 = U17 := rfl
theorem e18 : E 18 = U18 := rfl
theorem e19 : E 19 = U19 := rfl
theorem e20 : E 20 = U20 := rfl
theorem e21 : E 21 = U21 := rfl
theorem e22 : E 22 = U22 := rfl
theorem e23 : E 23 = U23 := rfl
theorem e24 : E 24 = U24 := rfl
theorem e25 : E 25 = U25 := rfl
theorem e26 : E 26 = U26 := rfl
theorem e27 : E 27 = U27 := rfl
theorem e28 : E 28 = U28 := rfl
theorem e29 : E 29 = U29 := rfl
theorem e30 : E 30 = U30 := rfl
theorem e31 : E 31 = U31 := rfl
theorem e32 : E 32 = U32 := rfl
theorem e33 : E 33 = U33 := rfl
theorem e34 : E 34 = U34 := rfl
theorem e35 : E 35 = U35 := rfl
theorem e36 : E 36 = U36 := rfl
theorem e37 : E 37 = U37 := rfl
theorem e38 : E 38 = U38 := rfl
theorem e39 : E 39 = U39 := rfl
theorem e40 : E 40 = U40 := rfl
theorem e41 : E 41 = U41 := rfl
theorem e42 : E 42 = U42 := rfl
theorem e43 : E 43 = U43 := rfl
theorem e44 : E 44 = U44 := rfl
theorem e45 : E 45 = U45 := rfl
theorem e46 : E 46 = U46 := rfl
theorem e47 : E 47 = U47 := rfl
theorem e48 : E 48 = U48 := rfl
theorem e49 : E 49 = U49 := rfl
theorem e50 : E 50 = U50 := rfl
theorem e51 : E 51 = U51 := rfl
theorem e52 : E 52 = U52 := rfl
theorem e53 : E 53 = U53 := rfl

def YN : Nat → Nat
  | 0 => 1196450384738
  | 1 => 1196151932618
  | 2 => 1201694629727
  | 3 => 1196642788698
  | 4 => 1205374100224
  | 5 => 1196890200539
  | 6 => 1199699954720
  | 7 => 1197063243140
  | 8 => 1198846331379
  | 9 => 1194801926587
  | 10 => 1208270518810
  | 11 => 1195900199526
  | 12 => 1205991861143
  | 13 => 1199559281629
  | 14 => 1201772472485
  | 15 => 1196181260902
  | 16 => 1196115343471
  | 17 => 1203156324444
  | 18 => 1192628689919
  | 19 => 1207317624711
  | 20 => 1192996324806
  | 21 => 1201634441206
  | 22 => 1193657903431
  | 23 => 1195977420533
  | 24 => 1194172360477
  | 25 => 1204217415367
  | 26 => 1197828789788
  | 27 => 1204525684184
  | 28 => 1201496123598
  | 29 => 1202250288782
  | 30 => 1195835292467
  | 31 => 1198043989552
  | 32 => 1203645927297
  | 33 => 1192404144871
  | 34 => 1209264282824
  | 35 => 1192046799720
  | 36 => 1203571939181
  | 37 => 1195657023723
  | 38 => 1197906335408
  | 39 => 1195624905443
  | 40 => 1200177907913
  | 41 => 1199760157120
  | 42 => 1200608650721
  | 43 => 1203433698463
  | 44 => 1200788672684
  | 45 => 1197768064983
  | 46 => 1198520324572
  | 47 => 1201940561788
  | 48 => 1194327067046
  | 49 => 1209767446827
  | 50 => 1193973897935
  | 51 => 1205512557822
  | 52 => 1197624868959
  | 53 => 1199837872323
  | _ => 0

def aN : Nat := 813802370537

def MN : Nat := 115792089237316195423570985008687907853269984665640564039457584007908834671663

def F : Fam := ⟨1, 54, E, (aN : Int), 1099511627776, (MN : Int)⟩

def BXv : Int := 1634496793459

def BYv : Int := 1209767446827

def bxv : Int := 509564564245

def byv : Int := 849274273742

end Converge.Hd
