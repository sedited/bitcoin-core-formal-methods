---- MODULE MpThreadMap_If ----
EXTENDS Naturals

VARIABLES absConn, absOwner, absXFreed, absHasErr

absVars == <<absConn, absOwner, absXFreed, absHasErr>>

CanStartConnDelete(conn) == conn = "up"

EntryOwnedByMap(owner) == owner = "map"

EntryCleaned(conn, owner, freed) == conn = "gone" => (owner # "map" /\ (owner = "EL" => freed))

AbsInit ==
    /\ absConn = "up"
    /\ absOwner = "map"
    /\ absXFreed = FALSE
    /\ absHasErr = FALSE

AbsTypeOK ==
    /\ absConn \in {"up", "dtor", "gone"}
    /\ absOwner \in {"map", "T", "EL"}
    /\ absXFreed \in BOOLEAN
    /\ absHasErr \in BOOLEAN

AbsNoError == ~absHasErr

AbsStartDelete ==
    /\ CanStartConnDelete(absConn)
    /\ absConn' = "dtor"
    /\ UNCHANGED <<absOwner, absXFreed, absHasErr>>

AbsElTakeAndFree ==
    /\ absConn = "dtor" /\ EntryOwnedByMap(absOwner)
    /\ absOwner' = "EL"
    /\ absXFreed' = TRUE
    /\ UNCHANGED <<absConn, absHasErr>>

AbsThreadTake ==
    /\ EntryOwnedByMap(absOwner)
    /\ absOwner' = "T"
    /\ UNCHANGED <<absConn, absXFreed, absHasErr>>

AbsThreadFree ==
    /\ absOwner = "T" /\ ~absXFreed
    /\ absXFreed' = TRUE
    /\ UNCHANGED <<absConn, absOwner, absHasErr>>

AbsFinishDelete ==
    /\ absConn = "dtor"
    /\ absConn' = "gone"
    /\ UNCHANGED <<absOwner, absXFreed, absHasErr>>

AbsNext ==
    \/ AbsStartDelete
    \/ AbsElTakeAndFree
    \/ AbsThreadTake
    \/ AbsThreadFree
    \/ AbsFinishDelete

AbsSpec == AbsInit /\ [][AbsNext]_absVars

====
