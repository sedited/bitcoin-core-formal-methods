---- MODULE MCMempoolRef ----
EXTENDS MempoolRef

TxsMC == 1..6
InMC == [t \in 1..6 |-> CASE t = 1 -> {"g1"} [] t = 2 -> {"o1"} [] t = 3 -> {"p1"} [] t = 4 -> {"o1"}
                          [] t = 5 -> {"g2"} [] t = 6 -> {"g2"}]
OutMC == [t \in 1..6 |-> CASE t = 1 -> {"o1", "p1"} [] t = 2 -> {"o2"} [] t = 3 -> {"o3"} [] t = 4 -> {"o4"}
                           [] t = 5 -> {"o5"} [] t = 6 -> {"o6"}]
GenesisMC == {"g1", "g2"}
BlocksMC == 0..2
ParMC == [b \in 0..2 |-> CASE b = 0 -> -1 [] b = 1 -> 0 [] b = 2 -> 0]
BTxMC == [b \in 0..2 |-> CASE b = 0 -> <<>> [] b = 1 -> <<1>> [] b = 2 -> <<5>>]
PackagesMC == {<<1, 2>>}
FeeRef == [t \in 1..6 |-> CASE t = 1 -> 1 [] t = 2 -> 1 [] t = 3 -> 3 [] t = 4 -> 3 [] t = 5 -> 17 [] t = 6 -> 17]
SizeRef == [t \in 1..6 |-> CASE t = 4 -> 2 [] t = 5 -> 17 [] t = 6 -> 17 [] OTHER -> 1]
TrucRef == {1, 2, 3, 4, 5}
DustRef == {}

RankRef == [t \in 1..6 |-> t]
====
