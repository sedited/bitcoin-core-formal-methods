---------------------------- MODULE HeadersSyncLink ----------------------------
EXTENDS HeadersSync

CONSTANT ClearUnkOn

VARIABLES ev, unk

UnkNext(raw, st) == IF ClearUnkOn /\ raw \in st THEN Genesis ELSE raw

DeliverUnk(d0, msg, u0, st) ==
    LET c == IsCont(d0, msg)
        m == c.msg
        raw == IF m # <<>> /\ Parent(m[1]) \notin Known(c.d.stored) THEN Last(m) ELSE u0
    IN UnkNext(raw, st)

LInit == Init /\ ev = [a |-> "init", m |-> <<>>] /\ unk = Genesis

LReply(o) ==
    /\ HonestReply(o)
    /\ LET loc == Head(ask)
           k == IF loc[2] + M <= hlen THEN M ELSE hlen - loc[2]
           d0 == [D EXCEPT !.ask = Tail(@)]
       IN unk' = IF k <= 0 THEN UnkNext(unk, stored')
                 ELSE DeliverUnk(d0, [i \in 1..k |-> <<"H", loc[2] + i>>], unk, stored')
    /\ ev' = [a |-> "reply", m |-> <<>>]

LAnn(o) ==
    /\ Announce(o)
    /\ unk' = IF AnnMode = "headers" /\ SentSendHeaders /\ sent >= hlen
              THEN DeliverUnk(D, <<<<"H", hlen + 1>>>>, unk, stored')
              ELSE UnkNext(<<"H", hlen + 1>>, stored')
    /\ ev' = [a |-> "ann", m |-> <<>>]

LExpire == Expire /\ ev' = [a |-> "expire", m |-> <<>>] /\ unk' = UnkNext(unk, stored')
LAdvEmpty == AdvEmpty /\ ev' = [a |-> "advempty", m |-> <<>>] /\ unk' = UnkNext(unk, stored')
LAdv(b, s, k, o) ==
    /\ Mode = "adv"
    /\ s + k - 1 <= BLen(b)
    /\ LET msg == [i \in 1..k |-> Canon(b, s + i - 1)]
       IN /\ Set(Deliver(D, msg, o))
          /\ unk' = DeliverUnk(D, msg, unk, stored')
          /\ ev' = [a |-> "adv", m |-> msg]
    /\ UNCHANGED <<hlen, sent>>

LTypeOK == TypeOK /\ unk \in Hdrs

LNext ==
    \/ \E o \in 0..(P - 1) : LReply(o) \/ LAnn(o)
    \/ LExpire
    \/ \E b \in {"H", "L", "F"}, s \in 1..NL, k \in 1..M, o \in 0..(P - 1) : LAdv(b, s, k, o)
    \/ LAdvEmpty
LSpec == LInit /\ [][LNext]_<<vars, ev, unk>>
=============================================================================
