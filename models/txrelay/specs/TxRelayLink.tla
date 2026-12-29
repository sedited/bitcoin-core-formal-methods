---------------------------- MODULE TxRelayLink ----------------------------
EXTENDS TxRelay

VARIABLE lbl

LinkInit == Init /\ lbl = <<"init">>

Pend(n) == {c \in OrphIds(n) : Par[c] \in mp[n]}

Ann(n, c) == {o[2] : o \in {e \in orph[n] : e[1] = c}}

Busy(n, m) == \E c \in Pend(n) : m \in Ann(n, c)

LReconsider(n, c) == Reconsider(n, c) /\ lbl' = <<"recon", n, c>>

LInject(n, t) == Inject(n, t) /\ lbl' = <<"inj", n, t>>

InvTag(n, t) == IF Mut = "ann_ret_false" THEN "new" ELSE IF Have(n, t) THEN "have" ELSE "new"

LRecv(m, n, x) ==
    /\ ~Busy(n, m)
    /\ Recv(m, n, x)
    /\ lbl' = IF x.k = "inv" THEN <<"recv", m, n, x.k, x.t, InvTag(n, x.t)>> ELSE <<"recv", m, n, x.k, x.t>>

LSendMsgs(n, m) == SendMsgs(n, m) /\ lbl' = <<"send", n, m>>

LAdvInv(a, n, t) == ~Busy(n, a) /\ AdvInv(a, n, t) /\ lbl' = <<"recv", a, n, "inv", t, InvTag(n, t)>>

LAdvTx(a, n, t) == ~Busy(n, a) /\ AdvTx(a, n, t) /\ lbl' = <<"recv", a, n, "tx", t>>

LAdvNotfound(a, n, t) == ~Busy(n, a) /\ AdvNotfound(a, n, t) /\ lbl' = <<"recv", a, n, "notfound", t>>

LConfirmBlock(n, t) == ConfirmBlock(n, t) /\ lbl' = <<"block", n, t>>

LAdvGetData(a, n, t) == ~Busy(n, a) /\ AdvGetData(a, n, t) /\ lbl' = <<"advgd", a, n, t, IF CanServe(n, a, t) THEN "tx" ELSE "notfound">>

LTick == Tick /\ lbl' = <<"tick">>

LinkNext ==
    \/ \E n \in H, c \in Txs : LReconsider(n, c)
    \/ \E n \in H, t \in Txs : LInject(n, t) \/ LConfirmBlock(n, t)
    \/ \E l \in HL, x \in Msg : LRecv(l[1], l[2], x)
    \/ \E l \in HP : LSendMsgs(l[1], l[2])
    \/ \E a \in A, n \in H, t \in Txs : LAdvInv(a, n, t) \/ LAdvTx(a, n, t) \/ LAdvNotfound(a, n, t) \/ LAdvGetData(a, n, t)
    \/ LTick

LinkSpec == LinkInit /\ [][LinkNext]_<<vars, lbl>>

=============================================================================
