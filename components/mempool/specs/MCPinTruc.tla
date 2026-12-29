------------------------------ MODULE MCPinTruc ------------------------------
EXTENDS ClusterMempool

TxsMC == 1..4
InMC == [t \in 1..4 |-> CASE t = 1 -> {"g1"} [] t = 2 -> {"o1"} [] t = 3 -> {"g1"} [] t = 4 -> {"g1"}]
OutMC == [t \in 1..4 |-> {CASE t = 1 -> "o1" [] t = 2 -> "o2" [] t = 3 -> "o3" [] t = 4 -> "o4"}]
GenesisMC == {"g1"}
BlocksMC == 0..1
ParMC == [b \in 0..1 |-> IF b = 0 THEN -1 ELSE 0]
BTxMC == [b \in 0..1 |-> IF b = 0 THEN <<>> ELSE <<1>>]
PackagesMC == {}
FeePinTruc == [t \in 1..4 |-> CASE t = 1 -> 1 [] t = 2 -> 3 [] t = 3 -> 3 [] t = 4 -> 6]
SizePinTruc == [t \in 1..4 |-> CASE t = 4 -> 3 [] OTHER -> 1]
TrucPinTruc == {1, 2, 3, 4}
DustPinTruc == {}
HonestMC == {3}
PinFree == PinFreeFor(HonestMC, FALSE)
RankPinTruc == [t \in 1..4 |-> t]
=============================================================================
