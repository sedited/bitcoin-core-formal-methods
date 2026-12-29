------------------------------ MODULE MCPin ------------------------------
EXTENDS ClusterMempool

TxsMC == 1..4
InMC == [t \in 1..4 |-> CASE t = 1 -> {"g1"} [] t = 2 -> {"o1"} [] t = 3 -> {"g1"} [] t = 4 -> {"g1"}]
OutMC == [t \in 1..4 |-> {CASE t = 1 -> "o1" [] t = 2 -> "o2" [] t = 3 -> "o3" [] t = 4 -> "o4"}]
GenesisMC == {"g1"}
BlocksMC == 0..1
ParMC == [b \in 0..1 |-> IF b = 0 THEN -1 ELSE 0]
BTxMC == [b \in 0..1 |-> IF b = 0 THEN <<>> ELSE <<1>>]
PackagesMC == {}
FeePin == [t \in 1..4 |-> CASE t = 1 -> 1 [] t = 2 -> 3 [] t = 3 -> 3 [] t = 4 -> 6]
SizePin == [t \in 1..4 |-> CASE t = 2 -> 2 [] t = 4 -> 3 [] OTHER -> 1]
TrucPin == {}
DustPin == {}
HonestMC == {3, 4}
PinFree == PinFreeFor(HonestMC, FALSE)
PinFreeBig == PinFreeFor(HonestMC, TRUE)
RankPin == [t \in 1..4 |-> t]
=============================================================================
