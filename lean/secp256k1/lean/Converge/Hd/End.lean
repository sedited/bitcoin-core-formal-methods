import Converge.Hd.Fam

namespace Converge.Hd

open Converge

theorem fin : finAll 590 1 54 MN aN 1099511627776 YN 590 = true := by decide +kernel

theorem start : startOK 1099511627776 (MN : Int) U0 = true := by decide +kernel

end Converge.Hd
