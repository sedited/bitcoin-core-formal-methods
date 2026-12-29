---- MODULE CmpctBlock_If ----
EXTENDS Naturals, FiniteSets

CONSTANTS Peers, MaxInflight

VARIABLES absHave, absInflight, absPbPeers, absPunished, absWrong

absVars == <<absHave, absInflight, absPbPeers, absPunished, absWrong>>

EqualWorkFallback(eqWork, req) == eqWork /\ req

CanUseCmpctRecon(hasData, eqWork, req, isHB) ==
    ~hasData /\ ~eqWork /\ (req \/ isHB)

InitOutcomeAction(status, isFirst, fallbackOn, failedBenignOn) ==
    CASE status = "INVALID" -> "punish"
      [] status = "FAILED" ->
           IF ~failedBenignOn THEN "punish"
           ELSE IF isFirst /\ fallbackOn THEN "fallback"
           ELSE "drop"
      [] OTHER -> "ok"

FillOutcomeAction(status, isFirst, fallbackOn, failedBenignOn) ==
    CASE status = "INVALID" -> "punish"
      [] status = "FAILED" ->
           IF ~failedBenignOn THEN "punish"
           ELSE IF isFirst /\ fallbackOn THEN "fallback"
           ELSE "drop"
      [] OTHER -> "ok"

ExtraPoolNextIdx(curIdx, cap) ==
    IF cap = 0 THEN 0 ELSE (curIdx + 1) % cap

AbsInit ==
    /\ absHave = FALSE
    /\ absInflight = {}
    /\ absPbPeers = {}
    /\ absPunished = {}
    /\ absWrong = FALSE

AbsTypeOK ==
    /\ absHave \in BOOLEAN
    /\ absInflight \subseteq Peers
    /\ absPbPeers \subseteq absInflight
    /\ absPunished \subseteq Peers
    /\ absWrong \in BOOLEAN

AbsInflightBound == Cardinality(absInflight) <= MaxInflight

AbsNoWrongBlock == ~absWrong

AbsHaveClearsInflight == absHave => absInflight = {}

AbsRequest(p) ==
    /\ ~absHave
    /\ absInflight = {}
    /\ absInflight' = {p}
    /\ UNCHANGED <<absHave, absPbPeers, absPunished, absWrong>>

AbsFetch(p) ==
    /\ ~absHave
    /\ absInflight' = {p}
    /\ absPbPeers' = {}
    /\ UNCHANGED <<absHave, absPunished, absWrong>>

AbsRecvCmpct(p) ==
    /\ ~absHave
    /\ \/ (/\ absHave' = TRUE
           /\ absInflight' = {}
           /\ absPbPeers' = {}
           /\ UNCHANGED <<absPunished, absWrong>>)
       \/ (/\ absInflight' = absInflight \cup {p}
           /\ absPbPeers' = absPbPeers \cup {p}
           /\ Cardinality(absInflight') <= MaxInflight
           /\ UNCHANGED <<absHave, absPunished, absWrong>>)
       \/ (/\ absInflight' = absInflight \ {p}
           /\ absPbPeers' = absPbPeers \ {p}
           /\ (absPunished' = absPunished \/ absPunished' = absPunished \cup {p})
           /\ UNCHANGED <<absHave, absWrong>>)
       \/ UNCHANGED absVars

AbsRecvBlockTxn(p) ==
    \/ (/\ absHave' = TRUE
        /\ absInflight' = {}
        /\ absPbPeers' = {}
        /\ UNCHANGED <<absPunished, absWrong>>)
    \/ (/\ absInflight' = absInflight \ {p}
        /\ absPbPeers' = absPbPeers \ {p}
        /\ (absPunished' = absPunished \/ absPunished' = absPunished \cup {p})
        /\ UNCHANGED <<absHave, absWrong>>)
    \/ UNCHANGED absVars

AbsRecvBlock(p) ==
    \/ (/\ absHave' = TRUE
        /\ absInflight' = {}
        /\ absPbPeers' = {}
        /\ UNCHANGED <<absPunished, absWrong>>)
    \/ (/\ absInflight' = absInflight \ {p}
        /\ absPbPeers' = absPbPeers \ {p}
        /\ (absPunished' = absPunished \/ absPunished' = absPunished \cup {p})
        /\ UNCHANGED <<absHave, absWrong>>)
    \/ (/\ absWrong' = TRUE
        /\ absInflight' = absInflight \ {p}
        /\ absPbPeers' = absPbPeers \ {p}
        /\ UNCHANGED <<absHave, absPunished>>)
    \/ UNCHANGED absVars

AbsNext ==
    \E p \in Peers :
        AbsRequest(p) \/ AbsFetch(p) \/ AbsRecvCmpct(p) \/ AbsRecvBlockTxn(p) \/ AbsRecvBlock(p)

AbsSpec == AbsInit /\ [][AbsNext]_absVars

====
