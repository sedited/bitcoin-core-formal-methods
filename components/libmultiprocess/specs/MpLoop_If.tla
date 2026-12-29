---- MODULE MpLoop_If ----
EXTENDS Naturals

CONSTANTS HasClientRef

VARIABLES absEl, absConn, absPAlive, absQAlive, absRAlive, absHasErr

absVars == <<absEl, absConn, absPAlive, absQAlive, absRAlive, absHasErr>>

CanServeSync(el) == el = "run"

IsLoopDead(el) == el \in {"exiting", "returned", "destroyed", "unwound"}

AllObjectsCleaned(pAlive, qAlive, rAlive) == ~pAlive /\ ~qAlive /\ ~rAlive

AbsInit ==
    /\ absEl = "run"
    /\ absConn = "up"
    /\ absPAlive = TRUE
    /\ absQAlive = TRUE
    /\ absRAlive = HasClientRef
    /\ absHasErr = FALSE

AbsTypeOK ==
    /\ absEl \in {"run", "disc", "exiting", "returned", "destroyed", "unwound"}
    /\ absConn \in {"up", "gone"}
    /\ absPAlive \in BOOLEAN
    /\ absQAlive \in BOOLEAN
    /\ absRAlive \in BOOLEAN
    /\ absHasErr \in BOOLEAN

AbsNoError == ~absHasErr

AbsDiscStart ==
    /\ absEl = "run" /\ absConn = "up" /\ absPAlive
    /\ absPAlive' = FALSE
    /\ absEl' = "disc"
    /\ UNCHANGED <<absConn, absQAlive, absRAlive, absHasErr>>

AbsDiscFinish ==
    /\ absEl = "disc"
    /\ absConn' = "gone"
    /\ absEl' = "run"
    /\ UNCHANGED <<absPAlive, absQAlive, absRAlive, absHasErr>>

AbsDropR ==
    /\ absRAlive /\ CanServeSync(absEl)
    /\ absRAlive' = FALSE
    /\ UNCHANGED <<absEl, absConn, absPAlive, absQAlive, absHasErr>>

AbsDropQ ==
    /\ absQAlive /\ CanServeSync(absEl)
    /\ absQAlive' = FALSE
    /\ IF absConn = "up" /\ absPAlive
          THEN absPAlive' = FALSE /\ absEl' = "disc"
          ELSE UNCHANGED <<absPAlive, absEl>>
    /\ UNCHANGED <<absConn, absRAlive, absHasErr>>

AbsLoopStep ==
    /\ \/ (absEl = "run" /\ absConn = "gone" /\ AllObjectsCleaned(absPAlive, absQAlive, absRAlive) /\ absEl' = "exiting")
       \/ (absEl = "exiting" /\ absEl' = "returned")
       \/ (absEl = "returned" /\ absEl' = "destroyed")
    /\ UNCHANGED <<absConn, absPAlive, absQAlive, absRAlive, absHasErr>>

AbsNext ==
    \/ AbsDiscStart
    \/ AbsDiscFinish
    \/ AbsDropR
    \/ AbsDropQ
    \/ AbsLoopStep

AbsSpec == AbsInit /\ [][AbsNext]_absVars

====
