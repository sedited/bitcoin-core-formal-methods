---- MODULE HTTPServer_If ----
EXTENDS Naturals, FiniteSets

CONSTANTS Clients, MaxConn, QDepth

VARIABLES absConn, absQLen, absRunning, absInterrupted, absStopAcc

absVars == <<absConn, absQLen, absRunning, absInterrupted, absStopAcc>>

CanAcceptConn(openCount, stopAcc) == ~stopAcc /\ openCount < MaxConn

QueueAccepts(qlen, running, interrupted) == qlen < QDepth /\ running /\ ~interrupted

KeepAliveAfterReply(reqClose, threw, fixThrowClose) ==
    IF threw /\ fixThrowClose THEN FALSE ELSE ~reqClose

PostInterruptAccepts(running, interrupted) == running /\ ~interrupted

AbsOpenCount == Cardinality({c \in Clients : absConn[c] = "open"})

AbsInit ==
    /\ absConn = [c \in Clients |-> "none"]
    /\ absQLen = 0
    /\ absRunning = TRUE
    /\ absInterrupted = FALSE
    /\ absStopAcc = FALSE

AbsTypeOK ==
    /\ absConn \in [Clients -> {"none", "open", "gone"}]
    /\ absQLen \in 0..QDepth
    /\ absRunning \in BOOLEAN
    /\ absInterrupted \in BOOLEAN
    /\ absStopAcc \in BOOLEAN

AbsConnLimit == AbsOpenCount <= MaxConn

AbsOpen ==
    /\ ~absStopAcc
    /\ \E A \in SUBSET {c \in Clients : absConn[c] = "none"} :
         /\ A # {}
         /\ AbsOpenCount + Cardinality(A) <= MaxConn
         /\ absConn' = [c \in Clients |-> IF c \in A THEN "open" ELSE absConn[c]]
    /\ UNCHANGED <<absQLen, absRunning, absInterrupted, absStopAcc>>

AbsClose ==
    /\ \E D \in SUBSET {c \in Clients : absConn[c] = "open"} :
         /\ D # {}
         /\ absConn' = [c \in Clients |-> IF c \in D THEN "gone" ELSE absConn[c]]
    /\ UNCHANGED <<absQLen, absRunning, absInterrupted, absStopAcc>>

AbsEnqueue ==
    /\ QueueAccepts(absQLen, absRunning, absInterrupted)
    /\ absQLen' = absQLen + 1
    /\ UNCHANGED <<absConn, absRunning, absInterrupted, absStopAcc>>

AbsDequeue ==
    /\ absQLen > 0
    /\ absQLen' = absQLen - 1
    /\ UNCHANGED <<absConn, absRunning, absInterrupted, absStopAcc>>

AbsInterrupt ==
    /\ absRunning /\ ~absInterrupted
    /\ absInterrupted' = TRUE
    /\ UNCHANGED <<absConn, absQLen, absRunning, absStopAcc>>

AbsStop ==
    /\ absRunning /\ absInterrupted
    /\ absRunning' = FALSE
    /\ UNCHANGED <<absConn, absQLen, absInterrupted, absStopAcc>>

AbsJoin ==
    /\ ~absRunning /\ absInterrupted /\ absQLen = 0
    /\ absInterrupted' = FALSE
    /\ UNCHANGED <<absConn, absQLen, absRunning, absStopAcc>>

AbsStopAcc ==
    /\ ~absStopAcc
    /\ absStopAcc' = TRUE
    /\ UNCHANGED <<absConn, absQLen, absRunning, absInterrupted>>

AbsNext ==
    \/ AbsOpen
    \/ AbsClose
    \/ AbsEnqueue
    \/ AbsDequeue
    \/ AbsInterrupt
    \/ AbsStop
    \/ AbsJoin
    \/ AbsStopAcc

AbsSpec == AbsInit /\ [][AbsNext]_absVars

====
