import Group.Rep
import Scalar.Inv

namespace Ecmult

open Field Spec Group Scalar

def EcmultContract (ecmult : Bool → Gej → Sc → Sc → Option Gej) : Prop :=
  ∀ (chk : Bool) (a : Gej) (na ng : Sc), GejOK a → JOn 7 a → sval na < n → sval ng < n →
    ∃ r, ecmult chk a na ng = some r ∧ GejOK r ∧ JOn 7 r ∧ toPtJ 7 r = sval na • toPtJ 7 a + sval ng • G

end Ecmult
