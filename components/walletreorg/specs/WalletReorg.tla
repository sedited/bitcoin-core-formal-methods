---- MODULE WalletReorg ----
EXTENDS Integers, Sequences, FiniteSets, Util, BlockTree

CONSTANTS
    MaxReloads,
    Mut

VARIABLES
    tip,
    txState,
    txHeight,
    txnActive,
    durableKv,
    stagedKv,
    expectKv,
    reloads,
    lastOp,
    obs

vars == <<tip, txState, txHeight, txnActive, durableKv, stagedKv,
          expectKv, reloads, lastOp, obs>>

TXS == {0, 1, 2}
KEYS == {0, 1}
VALS == {1, 2}
STATES == {"NONE", "INACTIVE", "IN_MEMPOOL", "CONFIRMED", "CONFLICTED", "ABANDONED"}
EmptyOp == [kind |-> "init", a |-> 0, b |-> 0]

BlockTx(b) == IF b = 1 THEN 0 ELSE IF b = 2 THEN 1 ELSE 2

Tx0Spent(st) == st[1] \in {"CONFIRMED", "IN_MEMPOOL", "INACTIVE"}

TrustedBal(st) ==
    LET b0 == IF st[0] = "CONFIRMED" /\ ~Tx0Spent(st) THEN 10 ELSE 0
        b1 == IF st[1] = "CONFIRMED" \/ (st[1] = "IN_MEMPOOL" /\ st[0] = "CONFIRMED") THEN 6 ELSE 0
        b2 == IF st[2] = "CONFIRMED" THEN 7 ELSE 0
    IN b0 + b1 + b2

UntrustedBal(st) ==
    LET u0 == IF st[0] = "IN_MEMPOOL" /\ ~Tx0Spent(st) THEN 10 ELSE 0
        u1 == IF st[1] = "IN_MEMPOOL" /\ st[0] # "CONFIRMED" THEN 6 ELSE 0
        u2 == IF st[2] = "IN_MEMPOOL" THEN 7 ELSE 0
    IN u0 + u1 + u2

Obs(st, act, stg, dur) == [tb |-> TrustedBal(st), ub |-> UntrustedBal(st), kv |-> IF act THEN stg ELSE dur]
SetObs == obs' = Obs(txState', txnActive', stagedKv', durableKv')

Init ==
    /\ tip = 0
    /\ txState = [t \in TXS |-> "NONE"]
    /\ txHeight = [t \in TXS |-> -1]
    /\ txnActive = FALSE
    /\ durableKv = [k \in KEYS |-> 0]
    /\ stagedKv = [k \in KEYS |-> 0]
    /\ expectKv = [k \in KEYS |-> 0]
    /\ reloads = 0
    /\ lastOp = EmptyOp
    /\ obs = Obs(txState, txnActive, stagedKv, durableKv)

AddMempool ==
    /\ ~txnActive
    /\ \E t \in TXS :
        /\ (t = 0 => txState[0] \notin {"CONFIRMED", "IN_MEMPOOL"} /\ txState[2] \notin {"CONFIRMED", "IN_MEMPOOL"})
        /\ (t = 1 => txState[1] \notin {"CONFIRMED", "IN_MEMPOOL"} /\ txState[0] \in {"CONFIRMED", "IN_MEMPOOL"})
        /\ (t = 2 => txState[2] \notin {"CONFIRMED", "IN_MEMPOOL"} /\ txState[0] \notin {"CONFIRMED", "IN_MEMPOOL"})
        /\ txState' = [txState EXCEPT ![t] = "IN_MEMPOOL"]
        /\ txHeight' = [txHeight EXCEPT ![t] = -1]
        /\ lastOp' = [kind |-> "add_mempool", a |-> t, b |-> 0]
        /\ UNCHANGED <<tip, txnActive, durableKv, stagedKv, expectKv, reloads>>
    /\ SetObs

EvictMempool ==
    /\ ~txnActive
    /\ \E t \in TXS :
        /\ txState[t] = "IN_MEMPOOL"
        /\ LET drop1 == (t = 0 /\ txState[1] = "IN_MEMPOOL")
           IN /\ txState' = [x \in TXS |->
                    IF x = t \/ (drop1 /\ x = 1) THEN "INACTIVE" ELSE txState[x]]
              /\ txHeight' = [x \in TXS |->
                    IF x = t \/ (drop1 /\ x = 1) THEN -1 ELSE txHeight[x]]
              /\ lastOp' = [kind |-> "evict_mempool", a |-> t, b |-> 0]
              /\ UNCHANGED <<tip, txnActive, durableKv, stagedKv, expectKv, reloads>>
    /\ SetObs

ConnectBlock ==
    /\ ~txnActive
    /\ \E b \in 1..(N - 1) :
        /\ Par[b] = tip
        /\ LET ct == BlockTx(b)
               h == Height[b]
               markConf2 == (ct = 0 /\ txState[2] # "NONE" /\ Mut # "no_mark_conflicted")
               markConf0 == (ct = 2 /\ txState[0] # "NONE" /\ Mut # "no_mark_conflicted")
               markConf1 == (ct = 2 /\ txState[0] # "NONE" /\ txState[1] # "NONE"
                             /\ Mut # "no_mark_conflicted" /\ Mut # "no_recursive_conflict")
               clearMem2 == (ct = 0 /\ txState[2] = "IN_MEMPOOL" /\ Mut = "no_mark_conflicted")
               clearMem0 == (ct = 2 /\ txState[0] = "IN_MEMPOOL" /\ Mut = "no_mark_conflicted")
               clearMem1 == (ct = 2 /\ txState[1] = "IN_MEMPOOL" /\ (Mut = "no_mark_conflicted" \/ Mut = "no_recursive_conflict"))
           IN /\ tip' = b
              /\ txState' = [x \in TXS |->
                    IF x = ct THEN "CONFIRMED"
                    ELSE IF (x = 2 /\ markConf2) \/ (x = 0 /\ markConf0) \/ (x = 1 /\ markConf1) THEN "CONFLICTED"
                    ELSE IF (x = 2 /\ clearMem2) \/ (x = 0 /\ clearMem0) \/ (x = 1 /\ clearMem1) THEN "INACTIVE"
                    ELSE txState[x]]
              /\ txHeight' = [x \in TXS |->
                    IF x = ct THEN h
                    ELSE IF (x = 2 /\ markConf2) \/ (x = 0 /\ markConf0) \/ (x = 1 /\ markConf1) THEN h
                    ELSE IF (x = 2 /\ clearMem2) \/ (x = 0 /\ clearMem0) \/ (x = 1 /\ clearMem1) THEN -1
                    ELSE txHeight[x]]
              /\ lastOp' = [kind |-> "connect", a |-> b, b |-> 0]
              /\ UNCHANGED <<txnActive, durableKv, stagedKv, expectKv, reloads>>
    /\ SetObs

DisconnectBlock ==
    /\ ~txnActive
    /\ tip # 0
    /\ LET dt == BlockTx(tip)
           h == Height[tip]
           drop1 == (dt = 0 /\ txState[1] = "IN_MEMPOOL")
           unconf(x) ==
               txState[x] = "CONFLICTED" /\ txHeight[x] >= h /\ Mut # "no_unconflict_on_disconnect"
       IN /\ tip' = Par[tip]
          /\ txState' = [x \in TXS |->
                IF x = dt \/ (drop1 /\ x = 1) THEN "INACTIVE"
                ELSE IF unconf(x) THEN "INACTIVE"
                ELSE txState[x]]
          /\ txHeight' = [x \in TXS |->
                IF x = dt \/ (drop1 /\ x = 1) \/ unconf(x) THEN -1
                ELSE txHeight[x]]
          /\ lastOp' = [kind |-> "disconnect", a |-> tip, b |-> 0]
          /\ UNCHANGED <<txnActive, durableKv, stagedKv, expectKv, reloads>>
    /\ SetObs

AbandonTx ==
    /\ ~txnActive
    /\ \E t \in TXS :
        /\ txState[t] # "NONE"
        /\ LET ok == txState[t] \in {"INACTIVE", "ABANDONED"}
               prop1 == (ok /\ t = 0 /\ txState[1] = "INACTIVE" /\ Mut # "no_recursive_abandon")
           IN /\ txState' = [x \in TXS |->
                    IF (ok /\ x = t) \/ (prop1 /\ x = 1) THEN "ABANDONED" ELSE txState[x]]
              /\ lastOp' = [kind |-> "abandon", a |-> t, b |-> IF ok THEN 1 ELSE 0]
              /\ UNCHANGED <<tip, txHeight, txnActive, durableKv, stagedKv, expectKv, reloads>>
    /\ SetObs

TxnBegin ==
    /\ ~txnActive
    /\ txnActive' = TRUE
    /\ stagedKv' = durableKv
    /\ lastOp' = [kind |-> "txn_begin", a |-> 0, b |-> 0]
    /\ UNCHANGED <<tip, txState, txHeight, durableKv, expectKv, reloads>>
    /\ SetObs

BatchWrite ==
    /\ \E k \in KEYS, v \in VALS :
        /\ IF txnActive THEN
               /\ stagedKv' = [stagedKv EXCEPT ![k] = v]
               /\ durableKv' = durableKv
               /\ expectKv' = expectKv
           ELSE
               /\ durableKv' = [durableKv EXCEPT ![k] = v]
               /\ stagedKv' = [durableKv EXCEPT ![k] = v]
               /\ expectKv' = [durableKv EXCEPT ![k] = v]
        /\ lastOp' = [kind |-> "batch_write", a |-> k, b |-> v]
        /\ UNCHANGED <<tip, txState, txHeight, txnActive, reloads>>
    /\ SetObs

TxnCommit ==
    /\ txnActive
    /\ LET nDur == IF Mut = "commit_drops_writes" THEN durableKv ELSE stagedKv
       IN /\ txnActive' = FALSE
          /\ durableKv' = nDur
          /\ stagedKv' = nDur
          /\ expectKv' = stagedKv
          /\ lastOp' = [kind |-> "txn_commit", a |-> 0, b |-> 0]
          /\ UNCHANGED <<tip, txState, txHeight, reloads>>
    /\ SetObs

TxnAbort ==
    /\ txnActive
    /\ LET nDur == IF Mut = "abort_keeps_writes" THEN stagedKv ELSE durableKv
       IN /\ txnActive' = FALSE
          /\ durableKv' = nDur
          /\ stagedKv' = nDur
          /\ expectKv' = durableKv
          /\ lastOp' = [kind |-> "txn_abort", a |-> 0, b |-> 0]
          /\ UNCHANGED <<tip, txState, txHeight, reloads>>
    /\ SetObs

ReloadWallet ==
    /\ reloads < MaxReloads
    /\ LET nDur == IF txnActive /\ Mut = "reload_leaks_uncommitted" THEN stagedKv ELSE durableKv
       IN /\ txnActive' = FALSE
          /\ durableKv' = nDur
          /\ stagedKv' = nDur
          /\ expectKv' = durableKv
          /\ reloads' = reloads + 1
          /\ lastOp' = [kind |-> "reload", a |-> 0, b |-> 0]
          /\ UNCHANGED <<tip, txState, txHeight>>
    /\ SetObs

Next ==
    \/ AddMempool
    \/ ConnectBlock
    \/ DisconnectBlock
    \/ EvictMempool
    \/ AbandonTx
    \/ TxnBegin
    \/ BatchWrite
    \/ TxnCommit
    \/ TxnAbort
    \/ ReloadWallet

Spec == Init /\ [][Next]_vars

TypeOK ==
    /\ tip \in 0..(N - 1)
    /\ DOMAIN txState = TXS
    /\ \A t \in TXS : txState[t] \in STATES
    /\ DOMAIN txHeight = TXS
    /\ \A t \in TXS : txHeight[t] \in {-1, 1, 2}
    /\ txnActive \in BOOLEAN
    /\ DOMAIN durableKv = KEYS
    /\ DOMAIN stagedKv = KEYS
    /\ DOMAIN expectKv = KEYS
    /\ \A k \in KEYS :
        /\ durableKv[k] \in ({0} \cup VALS)
        /\ stagedKv[k] \in ({0} \cup VALS)
        /\ expectKv[k] \in ({0} \cup VALS)
    /\ reloads \in 0..MaxReloads
    /\ obs = Obs(txState, txnActive, stagedKv, durableKv)

ConfirmedMatchesChain ==
    /\ (txState[0] = "CONFIRMED") <=> (1 \in AOS[tip])
    /\ (txState[1] = "CONFIRMED") <=> (2 \in AOS[tip])
    /\ (txState[2] = "CONFIRMED") <=> (3 \in AOS[tip])
    /\ \A t \in TXS :
        txState[t] = "CONFIRMED" =>
            txHeight[t] = (IF t = 1 THEN 2 ELSE 1)

ConflictedConsistent ==
    /\ (txState[0] = "CONFIRMED" /\ txState[2] # "NONE") => txState[2] = "CONFLICTED"
    /\ (txState[2] = "CONFIRMED" /\ txState[0] # "NONE") => txState[0] = "CONFLICTED"
    /\ (txState[2] = "CONFIRMED" /\ txState[0] # "NONE" /\ txState[1] # "NONE") => txState[1] = "CONFLICTED"
    /\ (txState[2] = "CONFLICTED") => (txState[0] = "CONFIRMED" /\ txHeight[2] = 1)
    /\ (txState[0] = "CONFLICTED") => (txState[2] = "CONFIRMED" /\ txHeight[0] = 1)
    /\ (txState[1] = "CONFLICTED") => (txState[2] = "CONFIRMED" /\ txHeight[1] = 1)

AbandonConsistent ==
    /\ \A t \in TXS : txState[t] = "ABANDONED" => txHeight[t] = -1
    /\ (txState[0] = "ABANDONED" /\ txState[1] # "NONE") => txState[1] = "ABANDONED"

BalanceConsistent ==
    /\ TrustedBal(txState) >= 0
    /\ UntrustedBal(txState) >= 0
    /\ TrustedBal(txState) <= 10
    /\ ~(txState[0] = "CONFIRMED" /\ txState[2] = "CONFIRMED")
    /\ (txState[0] = "CONFIRMED" /\ txState[1] = "ABANDONED") => TrustedBal(txState) = 10

TxnAtomicity ==
    /\ durableKv = expectKv

NoConflictedOrAbandonedBalance ==
    /\ TrustedBal(txState) + UntrustedBal(txState) <= 10
    /\ obs.tb > 0 => (txState[0] = "CONFIRMED" \/ txState[1] = "CONFIRMED" \/ txState[2] = "CONFIRMED")
    /\ obs.ub > 0 => \E t \in TXS : txState[t] = "IN_MEMPOOL"
    /\ (txState[0] \in {"NONE", "INACTIVE", "CONFLICTED", "ABANDONED"} /\ txState[1] # "CONFIRMED" /\ txState[2] # "CONFIRMED") => obs.tb = 0
    /\ (txState[0] = "CONFLICTED" \/ txState[0] = "ABANDONED") => txState[1] \notin {"CONFIRMED", "IN_MEMPOOL"}

ConflictAndMempoolExclusive ==
    /\ ~((txState[0] \in {"CONFIRMED", "IN_MEMPOOL"}) /\ (txState[2] \in {"CONFIRMED", "IN_MEMPOOL"}))
    /\ ~((txState[1] \in {"CONFIRMED", "IN_MEMPOOL"}) /\ (txState[2] \in {"CONFIRMED", "IN_MEMPOOL"}))
    /\ txState[1] \in {"CONFIRMED", "IN_MEMPOOL"} => txState[0] \in {"CONFIRMED", "IN_MEMPOOL"}
    /\ txState[1] = "CONFIRMED" => txState[0] = "CONFIRMED"
    /\ \A t \in TXS :
        txState[t] \in {"INACTIVE", "NONE", "IN_MEMPOOL", "ABANDONED"} => txHeight[t] = -1

ReorgRestoresExactState ==
    /\ \A t \in TXS :
        txState[t] = "CONFLICTED" => (txHeight[t] > 0 /\ txHeight[t] <= Height[tip])
    /\ \A t \in TXS :
        txState[t] = "CONFIRMED" => (txHeight[t] > 0 /\ txHeight[t] <= Height[tip])
    /\ tip = 0 =>
        /\ \A t \in TXS : txState[t] \notin {"CONFIRMED", "CONFLICTED"}
        /\ obs.tb = 0

OpOutcomeConsistent ==
    /\ lastOp.kind = "evict_mempool" =>
        /\ txState[lastOp.a] = "INACTIVE"
        /\ (lastOp.a = 0 => txState[1] # "IN_MEMPOOL")
    /\ (lastOp.kind = "abandon" /\ lastOp.b = 1) =>
        txState[lastOp.a] = "ABANDONED"
    /\ (lastOp.kind = "abandon" /\ lastOp.b = 0) =>
        txState[lastOp.a] \in {"CONFIRMED", "IN_MEMPOOL", "CONFLICTED"}
    /\ lastOp.kind = "reload" =>
        /\ ~txnActive
        /\ durableKv = stagedKv
        /\ obs.tb = TrustedBal(txState)
        /\ obs.ub = UntrustedBal(txState)

WNoReorgConflictCleared ==
    ~(lastOp.kind = "disconnect" /\ ((lastOp.a = 1 /\ txState[2] = "INACTIVE") \/ (lastOp.a = 3 /\ txState[0] = "INACTIVE")))

WNoCrashRollback ==
    ~(lastOp.kind = "reload" /\ durableKv # [k \in KEYS |-> 0])

WNoAbandonRestoresSpendable ==
    ~(txState[0] = "CONFIRMED" /\ txState[1] = "ABANDONED" /\ TrustedBal(txState) = 10)

====
