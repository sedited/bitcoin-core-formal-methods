---- MODULE MiniMiner_If ----
EXTENDS Integers, FiniteSets, Util

CONSTANTS Txs

VARIABLES absMp, absDeps, absFee, absSize, absReady, absInBlock, absRem, absIncOrder

absVars == <<absMp, absDeps, absFee, absSize, absReady, absInBlock, absRem, absIncOrder>>

CeilDivK(num) == (num + 999) \div 1000

AbsBumpFeeForTarget(targetPerK, ancSz, ancFee, selfSz, selfFee) ==
    Max(CeilDivK(targetPerK * ancSz) - ancFee, CeilDivK(targetPerK * selfSz) - selfFee)

AbsNeedsBump(tx, inBlk) ==
    tx \in absMp /\ tx \notin inBlk

AbsInit ==
    /\ absMp = {}
    /\ absDeps = {}
    /\ absFee = [t \in Txs |-> 0]
    /\ absSize = [t \in Txs |-> 0]
    /\ absReady = TRUE
    /\ absInBlock = {}
    /\ absRem = {}
    /\ absIncOrder = [t \in Txs |-> -1]

AbsTypeOK ==
    /\ absMp \subseteq Txs
    /\ absDeps \subseteq absMp \X absMp
    /\ absFee \in [Txs -> Int]
    /\ absSize \in [Txs -> Nat]
    /\ absReady \in BOOLEAN
    /\ absInBlock \subseteq absMp
    /\ absRem \subseteq absMp
    /\ absIncOrder \in [Txs -> Int]

AbsDisjointSelected ==
    absInBlock \cap absRem = {}

AbsTopologicalSelected ==
    \A t \in absInBlock : \A p \in absMp :
        (<<p, t>> \in absDeps /\ (p \in absInBlock \/ p \in absRem)) => p \in absInBlock

AbsOrderTopological ==
    \A t \in absInBlock : \A p \in absInBlock :
        <<p, t>> \in absDeps => absIncOrder[p] <= absIncOrder[t]

AbsAddTx ==
    /\ absMp \subseteq absMp'
    /\ absMp # absMp'
    /\ absMp' \subseteq Txs
    /\ absDeps \subseteq absDeps'
    /\ absDeps' \subseteq absMp' \X absMp'
    /\ \A t \in absMp : absFee'[t] = absFee[t] /\ absSize'[t] = absSize[t]
    /\ \A t \in absMp' \ absMp : absFee'[t] \in Int /\ absSize'[t] \in Nat \ {0}
    /\ UNCHANGED <<absReady, absInBlock, absRem, absIncOrder>>

AbsInitSession ==
    /\ absRem' \subseteq absMp
    /\ absReady' \in BOOLEAN
    /\ absInBlock' = {}
    /\ absIncOrder' = [t \in Txs |-> -1]
    /\ UNCHANGED <<absMp, absDeps, absFee, absSize>>

AbsStepSelect ==
    /\ absRem # {}
    /\ LET pkg == absInBlock' \ absInBlock
       IN /\ pkg # {}
          /\ pkg \subseteq absRem
          /\ absInBlock' = absInBlock \cup pkg
          /\ absRem' = absRem \ pkg
          /\ \E seq \in 0..Cardinality(Txs) :
               absIncOrder' = [t \in Txs |-> IF t \in pkg THEN seq ELSE absIncOrder[t]]
    /\ UNCHANGED <<absMp, absDeps, absFee, absSize, absReady>>

AbsFinish ==
    /\ absReady' = FALSE
    /\ UNCHANGED <<absMp, absDeps, absFee, absSize, absInBlock, absRem, absIncOrder>>

AbsNext ==
    \/ AbsAddTx
    \/ AbsInitSession
    \/ AbsStepSelect
    \/ AbsFinish

AbsSpec == AbsInit /\ [][AbsNext]_absVars

====
