---- MODULE ClusterLinearize_If ----
EXTENDS Integers, Sequences, FiniteSets, Util, FeeFrac

CONSTANTS MaxTx, FeeDomain, SizeDomain

VARIABLES
    absUsed,
    absTotalFee,
    absTotalSize,
    absChunkCount,
    absOptimal,
    absLastCmp

absVars == <<absUsed, absTotalFee, absTotalSize, absChunkCount, absOptimal, absLastCmp>>

TX == 0..(MaxTx - 1)

CanAddTx(U) == Cardinality(U) < MaxTx

CanRemoveTx(U, t) == t \in U

IsDiagNonDegrading(c) == c \in {0, 1}

AbsInit ==
    /\ absUsed = {}
    /\ absTotalFee = 0
    /\ absTotalSize = 0
    /\ absChunkCount = 0
    /\ absOptimal = TRUE
    /\ absLastCmp = 0

AbsTypeOK ==
    /\ absUsed \subseteq TX
    /\ absTotalFee >= 0
    /\ absTotalSize >= 0
    /\ absChunkCount \in 0..Cardinality(absUsed)
    /\ absOptimal \in BOOLEAN
    /\ absLastCmp \in {-1, 0, 1, 2}

AbsTotalsConsistent ==
    /\ (absUsed = {} <=> absTotalSize = 0)
    /\ (absUsed = {} => absTotalFee = 0 /\ absChunkCount = 0)
    /\ (absUsed # {} => absChunkCount >= 1)

AbsAddTx ==
    /\ CanAddTx(absUsed)
    /\ \E t \in TX \ absUsed, f \in FeeDomain, s \in SizeDomain :
        /\ absUsed' = absUsed \cup {t}
        /\ absTotalFee' = absTotalFee + f
        /\ absTotalSize' = absTotalSize + s
        /\ absChunkCount' \in 1..(Cardinality(absUsed) + 1)
        /\ absOptimal' = FALSE
        /\ absLastCmp' \in {-1, 0, 1, 2}

AbsAddDep ==
    /\ absUsed # {}
    /\ absChunkCount' \in 1..Cardinality(absUsed)
    /\ absOptimal' = FALSE
    /\ absLastCmp' \in {-1, 0, 1, 2}
    /\ UNCHANGED <<absUsed, absTotalFee, absTotalSize>>

AbsRemoveTx ==
    /\ \E T \in (SUBSET absUsed) \ {{}} :
        /\ \A t \in T : CanRemoveTx(absUsed, t)
        /\ absUsed' = absUsed \ T
        /\ absTotalFee' \in 0..absTotalFee
        /\ absTotalSize' \in 0..(absTotalSize - 1)
        /\ absChunkCount' \in (IF absUsed' = {} THEN {0} ELSE 1..Cardinality(absUsed'))
        /\ absOptimal' = FALSE
        /\ absLastCmp' \in {-1, 0, 1, 2}

AbsOptimize ==
    /\ absUsed # {}
    /\ absChunkCount' \in 1..Cardinality(absUsed)
    /\ absOptimal' \in BOOLEAN
    /\ absLastCmp' \in {0, 1}
    /\ UNCHANGED <<absUsed, absTotalFee, absTotalSize>>

AbsNext ==
    \/ AbsAddTx
    \/ AbsAddDep
    \/ AbsRemoveTx
    \/ AbsOptimize

AbsSpec == AbsInit /\ [][AbsNext]_absVars

====
