---- MODULE Miniscript ----
EXTENDS Integers, Sequences, FiniteSets

CONSTANTS
    Mode,
    CtxSet,
    MaxNodes,
    Mut,
    FixIllTypedStack,
    FixThreshSat

VARIABLES
    ctx,
    nodes,
    parseOk,
    checked,
    obs,
    satDone,
    availKeys,
    availHashes,
    availLocks,
    satObs

vars == <<ctx, nodes, parseOk, checked, obs, satDone, availKeys, availHashes, availLocks, satObs>>

AllProps == {"z", "o", "n", "d", "u", "e", "f", "s", "m", "x", "g", "h", "i", "j", "k"}
TLProps == {"g", "h", "i", "j"}
TLAll == {"g", "h", "i", "j", "k"}
Bases == {"", "B", "V", "K", "W"}
Contexts == {"P2WSH", "TAPSCRIPT"}
Locks == {"rel_h", "rel_t", "abs_h", "abs_t"}

MaxScriptSize(c) == IF c = "TAPSCRIPT" THEN 329482 ELSE 3600
SigSize(c) == IF c = "TAPSCRIPT" THEN 66 ELSE 73
PkSize(c) == IF c = "TAPSCRIPT" THEN 33 ELSE 34

MaxIntInvalid == [v |-> FALSE, n |-> 0]
MaxIntVal(x) == [v |-> TRUE, n |-> x]
MaxIntAdd(a, b) == IF ~a.v \/ ~b.v THEN MaxIntInvalid ELSE MaxIntVal(a.n + b.n)
MaxIntOr(a, b) ==
    IF ~a.v THEN b
    ELSE IF ~b.v THEN a
    ELSE MaxIntVal(IF a.n >= b.n THEN a.n ELSE b.n)

SatInvalid == [v |-> FALSE, nd |-> 0, ex |-> 0]
SatVal(nd, ex) == [v |-> TRUE, nd |-> nd, ex |-> ex]
SatEmpty == SatVal(0, 0)
SatPush == SatVal(-1, 0)
SatIf == SatVal(1, 1)
SatBin == SatVal(1, 1)
SatDup == SatVal(-1, 0)
SatIfDup(nz) == IF nz THEN SatVal(-1, 0) ELSE SatVal(0, 0)
SatEq == SatVal(1, 1)
SatSize == SatVal(-1, 0)
SatCheckSig == SatVal(1, 1)
SatVerify == SatVal(1, 1)

Max2(a, b) == IF a >= b THEN a ELSE b
Min2(a, b) == IF a <= b THEN a ELSE b

RECURSIVE SumRange(_, _, _)
SumRange(f, lo, hi) == IF lo > hi THEN 0 ELSE f[lo] + SumRange(f, lo + 1, hi)

SatOr(a, b) ==
    IF ~a.v THEN b
    ELSE IF ~b.v THEN a
    ELSE SatVal(Max2(a.nd, b.nd), Max2(a.ex, b.ex))

SatAdd(a, b) ==
    IF ~a.v \/ ~b.v THEN SatInvalid
    ELSE SatVal(a.nd + b.nd, Max2(b.ex, b.nd + a.ex))

HasProp(t, p) == p \in t.props
HasAll(t, ps) == ps \subseteq t.props
IsType(t, b) == t.base = b
IsBKW(t) == t.base \in {"B", "K", "W"}

TLConflict(p1, p2) ==
    \/ ("g" \in p1 /\ "h" \in p2)
    \/ ("h" \in p1 /\ "g" \in p2)
    \/ ("i" \in p1 /\ "j" \in p2)
    \/ ("j" \in p1 /\ "i" \in p2)

SanitizeType(b, ps) ==
    IF b = "" THEN [base |-> "", props |-> {}]
    ELSE [base |-> b, props |-> ps]

SeqKeySet(ks) == {ks[i] : i \in 1..Len(ks)}
SeqHasDup(ks) == Cardinality(SeqKeySet(ks)) < Len(ks)

PadStackKeys == {101}
PadExecKeys == {201}
PadOpsKeys == {10}

RECURSIVE ThreshTypeLoop(_, _, _, _, _, _, _, _, _)
ThreshTypeLoop(infos, i, k, allE, allM, args, numS, accTL, accK) ==
    IF i > Len(infos) THEN
        LET n == Len(infos)
            ps == {"d", "u"}
                \cup (IF args = 0 THEN {"z"} ELSE {})
                \cup (IF args = 1 THEN {"o"} ELSE {})
                \cup (IF allE /\ numS = n THEN {"e"} ELSE {})
                \cup (IF allE /\ allM /\ numS >= n - k THEN {"m"} ELSE {})
                \cup (IF numS >= n - k + 1 THEN {"s"} ELSE {})
                \cup accTL
                \cup (IF accK THEN {"k"} ELSE {})
        IN SanitizeType("B", ps)
    ELSE
        LET t == infos[i]
            reqBase == IF i = 1 THEN "B" ELSE "W"
        IN IF t.base /= reqBase \/ ~HasAll(t, {"d", "u"}) THEN SanitizeType("", {})
           ELSE
               LET nAllE == allE /\ HasProp(t, "e")
                   nAllM == allM /\ HasProp(t, "m")
                   nNumS == numS + (IF HasProp(t, "s") THEN 1 ELSE 0)
                   nArgs == args + (IF HasProp(t, "z") THEN 0 ELSE IF HasProp(t, "o") THEN 1 ELSE 2)
                   nAccTL == accTL \cup (t.props \cap TLProps)
                   checkMix ==
                       IF Mut = "skip_tl_mix" THEN FALSE
                       ELSE IF Mut = "thresh_tl_k1" THEN TRUE
                       ELSE k > 1
                   nAccK == accK /\ HasProp(t, "k") /\ (~checkMix \/ ~TLConflict(accTL, t.props))
               IN ThreshTypeLoop(infos, i + 1, k, nAllE, nAllM, nArgs, nNumS, nAccTL, nAccK)

RECURSIVE ThreshOpsDP(_, _, _)
ThreshOpsDP(infos, i, sats) ==
    IF i > Len(infos) THEN sats
    ELSE
        LET sub == infos[i]
            m == Len(sats)
            nxt == [j \in 1..(m + 1) |->
                IF j = 1 THEN MaxIntAdd(sats[1], sub.opsDsat)
                ELSE IF j = m + 1 THEN MaxIntAdd(sats[m], sub.opsSat)
                ELSE MaxIntOr(MaxIntAdd(sats[j], sub.opsDsat), MaxIntAdd(sats[j - 1], sub.opsSat))]
        IN ThreshOpsDP(infos, i + 1, nxt)

RECURSIVE ThreshSSDP(_, _, _)
ThreshSSDP(infos, i, sats) ==
    IF i > Len(infos) THEN sats
    ELSE
        LET sub == infos[i]
            add == IF i > 1 THEN SatBin ELSE SatEmpty
            m == Len(sats)
            nxt == [j \in 1..(m + 1) |->
                IF j = 1 THEN SatAdd(SatAdd(sats[1], sub.ssDsat), add)
                ELSE IF j = m + 1 THEN SatAdd(SatAdd(sats[m], sub.ssSat), add)
                ELSE SatAdd(SatOr(SatAdd(sats[j], sub.ssDsat), SatAdd(sats[j - 1], sub.ssSat)), add)]
        IN ThreshSSDP(infos, i + 1, nxt)

RECURSIVE ThreshWSDP(_, _, _)
ThreshWSDP(infos, i, sats) ==
    IF i > Len(infos) THEN sats
    ELSE
        LET sub == infos[i]
            m == Len(sats)
            nxt == [j \in 1..(m + 1) |->
                IF j = 1 THEN MaxIntAdd(sats[1], sub.wsDsat)
                ELSE IF j = m + 1 THEN MaxIntAdd(sats[m], sub.wsSat)
                ELSE MaxIntOr(MaxIntAdd(sats[j], sub.wsDsat), MaxIntAdd(sats[j - 1], sub.wsSat))]
        IN ThreshWSDP(infos, i + 1, nxt)

RECURSIVE SumStaticOps(_, _)
SumStaticOps(infos, i) ==
    IF i > Len(infos) THEN 0
    ELSE infos[i].staticOps + 1 + SumStaticOps(infos, i + 1)

RECURSIVE SumScriptLen(_, _)
SumScriptLen(infos, i) ==
    IF i > Len(infos) THEN 0
    ELSE infos[i].scriptLen + SumScriptLen(infos, i + 1)

RECURSIVE MergeKeys(_, _, _, _)
MergeKeys(infos, i, ks, dup) ==
    IF i > Len(infos) THEN [keySet |-> ks, hasDup |-> dup]
    ELSE
        LET sub == infos[i]
            ndup == dup \/ sub.hasDup \/ ((ks \cap sub.keySet) /= {})
        IN MergeKeys(infos, i + 1, ks \cup sub.keySet, ndup)

ComputeTypeOf(nd, subs, c) ==
    LET f == nd.frag
        k == nd.k
        x == IF Len(subs) >= 1 THEN subs[1] ELSE [base |-> "", props |-> {}]
        y == IF Len(subs) >= 2 THEN subs[2] ELSE [base |-> "", props |-> {}]
        z == IF Len(subs) >= 3 THEN subs[3] ELSE [base |-> "", props |-> {}]
    IN IF f = "PK_K" THEN SanitizeType("K", {"o", "n", "u", "d", "e", "m", "s", "x", "k"})
       ELSE IF f = "PK_H" THEN SanitizeType("K", {"n", "u", "d", "e", "m", "s", "x", "k"})
       ELSE IF f = "PK" THEN SanitizeType("B", {"o", "n", "u", "d", "e", "m", "s", "k"})
       ELSE IF f = "OLDER" THEN SanitizeType("B", {"z", "f", "m", "x", "k"} \cup (IF k = 2 THEN {"g"} ELSE {"h"}))
       ELSE IF f = "AFTER" THEN SanitizeType("B", {"z", "f", "m", "x", "k"} \cup (IF k = 4 THEN {"i"} ELSE {"j"}))
       ELSE IF f = "NDV_TL" THEN
           SanitizeType("B", {"o", "n", "u", "d", "e", "m", "x", "k"}
               \cup (IF k = 1 THEN {"h"} ELSE IF k = 2 THEN {"g"} ELSE IF k = 3 THEN {"j"} ELSE {"i"}))
       ELSE IF f \in {"SHA256", "RIPEMD160", "HASH256", "HASH160"} THEN SanitizeType("B", {"o", "n", "u", "d", "m", "k"})
       ELSE IF f = "JUST_1" THEN SanitizeType("B", {"z", "u", "f", "m", "x", "k"})
       ELSE IF f = "JUST_0" THEN SanitizeType("B", {"z", "u", "d", "e", "m", "s", "x", "k"})
       ELSE IF f = "MULTI" THEN SanitizeType("B", {"n", "u", "d", "e", "m", "s", "k"})
       ELSE IF f = "MULTI_A" THEN SanitizeType("B", {"u", "d", "e", "m", "s", "k"})
       ELSE IF f = "PAD_OPS" THEN SanitizeType("B", {"o", "n", "d", "u", "e", "m", "s", "x", "k"})
       ELSE IF f = "PAD_STACK" THEN SanitizeType("B", {"n", "f", "m", "s", "u", "k"})
       ELSE IF f = "PAD_EXEC" THEN SanitizeType("B", {"n", "f", "m", "s", "u", "k"})
       ELSE IF f = "WRAP_A" THEN
           SanitizeType(IF IsType(x, "B") THEN "W" ELSE "",
               (x.props \cap (TLAll \cup {"u", "d", "f", "e", "m", "s"})) \cup {"x"})
       ELSE IF f = "WRAP_S" THEN
           SanitizeType(IF IsType(x, "B") /\ HasProp(x, "o") THEN "W" ELSE "",
               x.props \cap (TLAll \cup {"u", "d", "f", "e", "m", "s", "x"}))
       ELSE IF f = "WRAP_C" THEN
           SanitizeType(IF IsType(x, "K") THEN "B" ELSE "",
               (x.props \cap (TLAll \cup {"o", "n", "d", "f", "e", "m"})) \cup {"u", "s"})
       ELSE IF f = "WRAP_D" THEN
           SanitizeType(IF IsType(x, "V") /\ HasProp(x, "z") THEN "B" ELSE "",
               (IF HasProp(x, "z") THEN {"o"} ELSE {})
               \cup (IF HasProp(x, "f") THEN {"e"} ELSE {})
               \cup (x.props \cap (TLAll \cup {"m", "s"}))
               \cup (IF c = "TAPSCRIPT" \/ Mut = "wrap_d_u_p2wsh" THEN {"u"} ELSE {})
               \cup {"n", "d", "x"})
       ELSE IF f = "WRAP_V" THEN
           SanitizeType(IF IsType(x, "B") THEN "V" ELSE "",
               (x.props \cap (TLAll \cup {"z", "o", "n", "m", "s"})) \cup {"f", "x"})
       ELSE IF f = "WRAP_J" THEN
           SanitizeType(IF IsType(x, "B") /\ HasProp(x, "n") THEN "B" ELSE "",
               (IF HasProp(x, "f") THEN {"e"} ELSE {})
               \cup (x.props \cap (TLAll \cup {"o", "u", "m", "s"}))
               \cup {"n", "d", "x"})
       ELSE IF f = "WRAP_N" THEN
           SanitizeType(IF IsType(x, "B") THEN "B" ELSE "",
               (x.props \cap (TLAll \cup {"z", "o", "n", "d", "f", "e", "m", "s"})) \cup {"u", "x"})
       ELSE IF f = "AND_V" THEN
           SanitizeType(IF IsType(x, "V") /\ y.base \in {"K", "V", "B"} THEN y.base ELSE "",
               (IF HasProp(x, "n") \/ (HasProp(x, "z") /\ HasProp(y, "n")) THEN {"n"} ELSE {})
               \cup (IF (HasProp(x, "o") /\ HasProp(y, "z")) \/ (HasProp(x, "z") /\ HasProp(y, "o")) THEN {"o"} ELSE {})
               \cup (x.props \cap y.props \cap {"m", "z"})
               \cup ((x.props \cup y.props) \cap ({"s"} \cup TLProps))
               \cup (IF HasProp(y, "f") \/ HasProp(x, "s") THEN {"f"} ELSE {})
               \cup (y.props \cap {"u", "x"})
               \cup (IF HasProp(x, "k") /\ HasProp(y, "k") /\ (Mut = "skip_tl_mix" \/ ~TLConflict(x.props, y.props)) THEN {"k"} ELSE {}))
       ELSE IF f = "AND_B" THEN
           SanitizeType(IF IsType(x, "B") /\ IsType(y, "W") THEN "B" ELSE "",
               (IF (HasProp(x, "o") /\ HasProp(y, "z")) \/ (HasProp(x, "z") /\ HasProp(y, "o")) THEN {"o"} ELSE {})
               \cup (IF HasProp(x, "n") \/ (HasProp(x, "z") /\ HasProp(y, "n")) THEN {"n"} ELSE {})
               \cup (IF HasProp(x, "e") /\ HasProp(y, "e") /\ (Mut = "and_b_no_s_e" \/ (HasProp(x, "s") /\ HasProp(y, "s"))) THEN {"e"} ELSE {})
               \cup (x.props \cap y.props \cap {"d", "z", "m"})
               \cup (IF (HasProp(x, "f") /\ HasProp(y, "f")) \/ HasAll(x, {"s", "f"}) \/ HasAll(y, {"s", "f"}) THEN {"f"} ELSE {})
               \cup ((x.props \cup y.props) \cap ({"s"} \cup TLProps))
               \cup {"u", "x"}
               \cup (IF HasProp(x, "k") /\ HasProp(y, "k") /\ (Mut = "skip_tl_mix" \/ ~TLConflict(x.props, y.props)) THEN {"k"} ELSE {}))
       ELSE IF f = "OR_B" THEN
           SanitizeType(IF IsType(x, "B") /\ HasProp(x, "d") /\ IsType(y, "W") /\ HasProp(y, "d") THEN "B" ELSE "",
               (IF (HasProp(x, "o") /\ HasProp(y, "z")) \/ (HasProp(x, "z") /\ HasProp(y, "o")) THEN {"o"} ELSE {})
               \cup (IF HasProp(x, "m") /\ HasProp(y, "m") /\ (HasProp(x, "s") \/ HasProp(y, "s"))
                        /\ (Mut = "or_b_no_e_m" \/ (HasProp(x, "e") /\ HasProp(y, "e"))) THEN {"m"} ELSE {})
               \cup (x.props \cap y.props \cap {"z", "s", "e", "k"})
               \cup {"d", "u", "x"}
               \cup ((x.props \cup y.props) \cap TLProps))
       ELSE IF f = "OR_D" THEN
           SanitizeType(IF IsType(x, "B") /\ HasAll(x, {"d", "u"}) /\ IsType(y, "B") THEN "B" ELSE "",
               (IF HasProp(x, "o") /\ HasProp(y, "z") THEN {"o"} ELSE {})
               \cup (IF HasProp(x, "m") /\ HasProp(y, "m") /\ HasProp(x, "e") /\ (HasProp(x, "s") \/ HasProp(y, "s")) THEN {"m"} ELSE {})
               \cup (x.props \cap y.props \cap {"z", "s", "k"})
               \cup (y.props \cap {"u", "f", "d", "e"})
               \cup {"x"}
               \cup ((x.props \cup y.props) \cap TLProps))
       ELSE IF f = "OR_C" THEN
           SanitizeType(IF IsType(x, "B") /\ HasAll(x, {"d", "u"}) /\ IsType(y, "V") THEN "V" ELSE "",
               (IF HasProp(x, "o") /\ HasProp(y, "z") THEN {"o"} ELSE {})
               \cup (IF HasProp(x, "m") /\ HasProp(y, "m") /\ HasProp(x, "e") /\ (HasProp(x, "s") \/ HasProp(y, "s")) THEN {"m"} ELSE {})
               \cup (x.props \cap y.props \cap {"z", "s", "k"})
               \cup {"f", "x"}
               \cup ((x.props \cup y.props) \cap TLProps))
       ELSE IF f = "OR_I" THEN
           SanitizeType(IF x.base = y.base /\ x.base \in {"V", "B", "K"} THEN x.base ELSE "",
               (x.props \cap y.props \cap {"u", "f", "s", "k"})
               \cup (IF HasProp(x, "z") /\ HasProp(y, "z") THEN {"o"} ELSE {})
               \cup (IF (HasProp(x, "e") /\ HasProp(y, "f")) \/ (HasProp(x, "f") /\ HasProp(y, "e")) THEN {"e"} ELSE {})
               \cup (IF HasProp(x, "m") /\ HasProp(y, "m") /\ (HasProp(x, "s") \/ HasProp(y, "s")) THEN {"m"} ELSE {})
               \cup ((x.props \cup y.props) \cap ({"d"} \cup TLProps))
               \cup {"x"})
       ELSE IF f = "ANDOR" THEN
           SanitizeType(IF IsType(x, "B") /\ HasAll(x, {"d", "u"}) /\ y.base = z.base /\ y.base \in {"B", "K", "V"} THEN y.base ELSE "",
               (x.props \cap y.props \cap z.props \cap {"z"})
               \cup (IF (HasProp(x, "o") /\ HasProp(y, "z") /\ HasProp(z, "z")) \/ (HasProp(x, "z") /\ HasProp(y, "o") /\ HasProp(z, "o")) THEN {"o"} ELSE {})
               \cup (y.props \cap z.props \cap {"u"})
               \cup (IF HasProp(z, "f") /\ (HasProp(x, "s") \/ HasProp(y, "f")) THEN {"f"} ELSE {})
               \cup (z.props \cap {"d"})
               \cup (IF HasProp(z, "e") /\ (HasProp(x, "s") \/ HasProp(y, "f")) THEN {"e"} ELSE {})
               \cup (IF HasProp(x, "m") /\ HasProp(y, "m") /\ HasProp(z, "m") /\ HasProp(x, "e") /\ (HasProp(x, "s") \/ HasProp(y, "s") \/ HasProp(z, "s")) THEN {"m"} ELSE {})
               \cup (IF HasProp(z, "s") /\ (HasProp(x, "s") \/ HasProp(y, "s")) THEN {"s"} ELSE {})
               \cup {"x"}
               \cup ((x.props \cup y.props \cup z.props) \cap TLProps)
               \cup (IF HasProp(x, "k") /\ HasProp(y, "k") /\ HasProp(z, "k") /\ (Mut = "skip_tl_mix" \/ ~TLConflict(x.props, y.props)) THEN {"k"} ELSE {}))
       ELSE IF f = "THRESH" THEN
           ThreshTypeLoop(subs, 1, k, TRUE, TRUE, 0, 0, {}, TRUE)
       ELSE SanitizeType("", {})

ComputeOpsOf(nd, subs) ==
    LET f == nd.frag
        k == nd.k
        nk == Len(nd.keys)
        x == IF Len(subs) >= 1 THEN subs[1] ELSE [staticOps |-> 0, opsSat |-> MaxIntInvalid, opsDsat |-> MaxIntInvalid, props |-> {}]
        y == IF Len(subs) >= 2 THEN subs[2] ELSE [staticOps |-> 0, opsSat |-> MaxIntInvalid, opsDsat |-> MaxIntInvalid, props |-> {}]
        z == IF Len(subs) >= 3 THEN subs[3] ELSE [staticOps |-> 0, opsSat |-> MaxIntInvalid, opsDsat |-> MaxIntInvalid, props |-> {}]
    IN IF f = "JUST_1" THEN [c |-> 0, s |-> MaxIntVal(0), d |-> MaxIntInvalid]
       ELSE IF f = "JUST_0" THEN [c |-> 0, s |-> MaxIntInvalid, d |-> MaxIntVal(0)]
       ELSE IF f = "PK_K" THEN [c |-> 0, s |-> MaxIntVal(0), d |-> MaxIntVal(0)]
       ELSE IF f = "PK_H" THEN [c |-> 3, s |-> MaxIntVal(0), d |-> MaxIntVal(0)]
       ELSE IF f = "PK" THEN [c |-> 1, s |-> MaxIntVal(0), d |-> MaxIntVal(0)]
       ELSE IF f \in {"OLDER", "AFTER"} THEN [c |-> 1, s |-> MaxIntVal(0), d |-> MaxIntInvalid]
       ELSE IF f = "NDV_TL" THEN [c |-> 6, s |-> MaxIntVal(0), d |-> MaxIntVal(0)]
       ELSE IF f \in {"SHA256", "RIPEMD160", "HASH256", "HASH160"} THEN [c |-> 4, s |-> MaxIntVal(0), d |-> MaxIntInvalid]
       ELSE IF f = "MULTI" THEN [c |-> 1, s |-> MaxIntVal(nk), d |-> MaxIntVal(nk)]
       ELSE IF f = "MULTI_A" THEN [c |-> nk + 1, s |-> MaxIntVal(0), d |-> MaxIntVal(0)]
       ELSE IF f = "PAD_OPS" THEN [c |-> 200, s |-> MaxIntVal(0), d |-> MaxIntVal(0)]
       ELSE IF f = "PAD_STACK" THEN [c |-> 100, s |-> MaxIntVal(0), d |-> MaxIntInvalid]
       ELSE IF f = "PAD_EXEC" THEN [c |-> 999, s |-> MaxIntVal(0), d |-> MaxIntInvalid]
       ELSE IF f = "AND_V" THEN [c |-> x.staticOps + y.staticOps, s |-> MaxIntAdd(x.opsSat, y.opsSat), d |-> MaxIntInvalid]
       ELSE IF f = "AND_B" THEN [c |-> 1 + x.staticOps + y.staticOps, s |-> MaxIntAdd(x.opsSat, y.opsSat), d |-> MaxIntAdd(x.opsDsat, y.opsDsat)]
       ELSE IF f = "OR_B" THEN [c |-> 1 + x.staticOps + y.staticOps, s |-> MaxIntOr(MaxIntAdd(x.opsSat, y.opsDsat), MaxIntAdd(y.opsSat, x.opsDsat)), d |-> MaxIntAdd(x.opsDsat, y.opsDsat)]
       ELSE IF f = "OR_D" THEN [c |-> 3 + x.staticOps + y.staticOps, s |-> MaxIntOr(x.opsSat, MaxIntAdd(y.opsSat, x.opsDsat)), d |-> MaxIntAdd(x.opsDsat, y.opsDsat)]
       ELSE IF f = "OR_C" THEN [c |-> 2 + x.staticOps + y.staticOps, s |-> MaxIntOr(x.opsSat, MaxIntAdd(y.opsSat, x.opsDsat)), d |-> MaxIntInvalid]
       ELSE IF f = "OR_I" THEN [c |-> 3 + x.staticOps + y.staticOps, s |-> MaxIntOr(x.opsSat, y.opsSat), d |-> MaxIntOr(x.opsDsat, y.opsDsat)]
       ELSE IF f = "ANDOR" THEN [c |-> 3 + x.staticOps + y.staticOps + z.staticOps, s |-> MaxIntOr(MaxIntAdd(y.opsSat, x.opsSat), MaxIntAdd(x.opsDsat, z.opsSat)), d |-> MaxIntAdd(x.opsDsat, z.opsDsat)]
       ELSE IF f \in {"WRAP_S", "WRAP_C", "WRAP_N"} THEN [c |-> 1 + x.staticOps, s |-> x.opsSat, d |-> x.opsDsat]
       ELSE IF f = "WRAP_A" THEN [c |-> 2 + x.staticOps, s |-> x.opsSat, d |-> x.opsDsat]
       ELSE IF f = "WRAP_D" THEN [c |-> 3 + x.staticOps, s |-> x.opsSat, d |-> MaxIntVal(0)]
       ELSE IF f = "WRAP_J" THEN [c |-> 4 + x.staticOps, s |-> x.opsSat, d |-> MaxIntVal(0)]
       ELSE IF f = "WRAP_V" THEN
           [c |-> x.staticOps + (IF Mut = "wrap_v_always_op" \/ HasProp(x, "x") THEN 1 ELSE 0), s |-> x.opsSat, d |-> MaxIntInvalid]
       ELSE IF f = "THRESH" THEN
           LET dp == ThreshOpsDP(subs, 1, <<MaxIntVal(0)>>)
           IN [c |-> SumStaticOps(subs, 1), s |-> dp[k + 1], d |-> dp[1]]
       ELSE [c |-> 0, s |-> MaxIntInvalid, d |-> MaxIntInvalid]

ComputeSSOf(nd, subs) ==
    LET f == nd.frag
        k == nd.k
        nk == Len(nd.keys)
        x == IF Len(subs) >= 1 THEN subs[1] ELSE [ssSat |-> SatInvalid, ssDsat |-> SatInvalid]
        y == IF Len(subs) >= 2 THEN subs[2] ELSE [ssSat |-> SatInvalid, ssDsat |-> SatInvalid]
        z == IF Len(subs) >= 3 THEN subs[3] ELSE [ssSat |-> SatInvalid, ssDsat |-> SatInvalid]
    IN IF f = "JUST_0" THEN [s |-> SatInvalid, d |-> SatPush]
       ELSE IF f = "JUST_1" THEN [s |-> SatPush, d |-> SatInvalid]
       ELSE IF f \in {"OLDER", "AFTER"} THEN [s |-> SatPush, d |-> SatInvalid]
       ELSE IF f = "PK_K" THEN [s |-> SatPush, d |-> SatPush]
       ELSE IF f = "PK_H" THEN [s |-> SatVal(0, 2), d |-> SatVal(0, 2)]
       ELSE IF f \in {"PK", "NDV_TL"} THEN [s |-> SatVal(0, 1), d |-> SatVal(0, 1)]
       ELSE IF f \in {"SHA256", "RIPEMD160", "HASH256", "HASH160"} THEN [s |-> SatVal(0, 2), d |-> SatInvalid]
       ELSE IF f = "MULTI" THEN [s |-> SatVal(k, k + nk + 2), d |-> SatVal(k, k + nk + 2)]
       ELSE IF f = "MULTI_A" THEN [s |-> SatVal(nk - 1, nk), d |-> SatVal(nk - 1, nk)]
       ELSE IF f = "PAD_OPS" THEN [s |-> SatVal(0, 1), d |-> SatVal(0, 1)]
       ELSE IF f = "PAD_STACK" THEN [s |-> SatVal(99, 100), d |-> SatInvalid]
       ELSE IF f = "PAD_EXEC" THEN [s |-> SatVal(998, 999), d |-> SatInvalid]
       ELSE IF f = "ANDOR" THEN
           [s |-> SatOr(SatAdd(SatAdd(x.ssSat, SatIf), y.ssSat), SatAdd(SatAdd(x.ssDsat, SatIf), z.ssSat)),
            d |-> SatAdd(SatAdd(x.ssDsat, SatIf), z.ssDsat)]
       ELSE IF f = "AND_V" THEN [s |-> SatAdd(x.ssSat, y.ssSat), d |-> SatInvalid]
       ELSE IF f = "AND_B" THEN
           [s |-> SatAdd(SatAdd(x.ssSat, y.ssSat), SatBin),
            d |-> SatAdd(SatAdd(x.ssDsat, y.ssDsat), SatBin)]
       ELSE IF f = "OR_B" THEN
           [s |-> SatAdd(SatOr(SatAdd(x.ssSat, y.ssDsat), SatAdd(x.ssDsat, y.ssSat)), SatBin),
            d |-> SatAdd(SatAdd(x.ssDsat, y.ssDsat), SatBin)]
       ELSE IF f = "OR_C" THEN
           [s |-> SatOr(SatAdd(x.ssSat, SatIf), SatAdd(SatAdd(x.ssDsat, SatIf), y.ssSat)),
            d |-> SatInvalid]
       ELSE IF f = "OR_D" THEN
           [s |-> SatOr(SatAdd(SatAdd(x.ssSat, SatIfDup(TRUE)), SatIf), SatAdd(SatAdd(SatAdd(x.ssDsat, SatIfDup(FALSE)), SatIf), y.ssSat)),
            d |-> SatAdd(SatAdd(SatAdd(x.ssDsat, SatIfDup(FALSE)), SatIf), y.ssDsat)]
       ELSE IF f = "OR_I" THEN
           [s |-> SatAdd(SatIf, SatOr(x.ssSat, y.ssSat)),
            d |-> SatAdd(SatIf, SatOr(x.ssDsat, y.ssDsat))]
       ELSE IF f \in {"WRAP_A", "WRAP_N", "WRAP_S"} THEN [s |-> x.ssSat, d |-> x.ssDsat]
       ELSE IF f = "WRAP_C" THEN [s |-> SatAdd(x.ssSat, SatCheckSig), d |-> SatAdd(x.ssDsat, SatCheckSig)]
       ELSE IF f = "WRAP_D" THEN
           [s |-> SatAdd(SatAdd(SatDup, SatIf), x.ssSat),
            d |-> SatAdd(SatDup, SatIf)]
       ELSE IF f = "WRAP_V" THEN [s |-> SatAdd(x.ssSat, SatVerify), d |-> SatInvalid]
       ELSE IF f = "WRAP_J" THEN
           [s |-> SatAdd(SatAdd(SatSize, SatIf), x.ssSat),
            d |-> SatAdd(SatSize, SatIf)]
       ELSE IF f = "THRESH" THEN
           LET dp == ThreshSSDP(subs, 1, <<SatEmpty>>)
               fin == SatAdd(SatPush, SatEq)
           IN [s |-> SatAdd(dp[k + 1], fin), d |-> SatAdd(dp[1], fin)]
       ELSE [s |-> SatInvalid, d |-> SatInvalid]

ComputeWSOf(nd, subs, c) ==
    LET f == nd.frag
        k == nd.k
        nk == Len(nd.keys)
        ss == SigSize(c)
        ps == PkSize(c)
        x == IF Len(subs) >= 1 THEN subs[1] ELSE [wsSat |-> MaxIntInvalid, wsDsat |-> MaxIntInvalid]
        y == IF Len(subs) >= 2 THEN subs[2] ELSE [wsSat |-> MaxIntInvalid, wsDsat |-> MaxIntInvalid]
        z == IF Len(subs) >= 3 THEN subs[3] ELSE [wsSat |-> MaxIntInvalid, wsDsat |-> MaxIntInvalid]
    IN IF f = "JUST_0" THEN [s |-> MaxIntInvalid, d |-> MaxIntVal(0)]
       ELSE IF f \in {"JUST_1", "OLDER", "AFTER"} THEN [s |-> MaxIntVal(0), d |-> MaxIntInvalid]
       ELSE IF f \in {"PK_K", "PK"} THEN [s |-> MaxIntVal(ss), d |-> MaxIntVal(1)]
       ELSE IF f = "PK_H" THEN [s |-> MaxIntVal(ss + ps), d |-> MaxIntVal(1 + ps)]
       ELSE IF f = "NDV_TL" THEN [s |-> MaxIntVal(2), d |-> MaxIntVal(1)]
       ELSE IF f \in {"SHA256", "RIPEMD160", "HASH256", "HASH160"} THEN [s |-> MaxIntVal(33), d |-> MaxIntInvalid]
       ELSE IF f = "MULTI" THEN [s |-> MaxIntVal(k * ss + 1), d |-> MaxIntVal(k + 1)]
       ELSE IF f = "MULTI_A" THEN [s |-> MaxIntVal(k * ss + nk - k), d |-> MaxIntVal(nk)]
       ELSE IF f = "PAD_OPS" THEN [s |-> MaxIntVal(ss), d |-> MaxIntVal(1)]
       ELSE IF f = "PAD_STACK" THEN [s |-> MaxIntVal(100 * ss), d |-> MaxIntInvalid]
       ELSE IF f = "PAD_EXEC" THEN [s |-> MaxIntVal(999 * ss), d |-> MaxIntInvalid]
       ELSE IF f = "ANDOR" THEN
           [s |-> MaxIntOr(MaxIntAdd(x.wsSat, y.wsSat), MaxIntAdd(x.wsDsat, z.wsSat)),
            d |-> MaxIntAdd(x.wsDsat, z.wsDsat)]
       ELSE IF f = "AND_V" THEN [s |-> MaxIntAdd(x.wsSat, y.wsSat), d |-> MaxIntInvalid]
       ELSE IF f = "AND_B" THEN [s |-> MaxIntAdd(x.wsSat, y.wsSat), d |-> MaxIntAdd(x.wsDsat, y.wsDsat)]
       ELSE IF f = "OR_B" THEN
           [s |-> MaxIntOr(MaxIntAdd(x.wsDsat, y.wsSat), MaxIntAdd(x.wsSat, y.wsDsat)),
            d |-> MaxIntAdd(x.wsDsat, y.wsDsat)]
       ELSE IF f = "OR_C" THEN [s |-> MaxIntOr(x.wsSat, MaxIntAdd(x.wsDsat, y.wsSat)), d |-> MaxIntInvalid]
       ELSE IF f = "OR_D" THEN [s |-> MaxIntOr(x.wsSat, MaxIntAdd(x.wsDsat, y.wsSat)), d |-> MaxIntAdd(x.wsDsat, y.wsDsat)]
       ELSE IF f = "OR_I" THEN
           [s |-> MaxIntOr(MaxIntAdd(x.wsSat, MaxIntVal(2)), MaxIntAdd(y.wsSat, MaxIntVal(1))),
            d |-> MaxIntOr(MaxIntAdd(x.wsDsat, MaxIntVal(2)), MaxIntAdd(y.wsDsat, MaxIntVal(1)))]
       ELSE IF f \in {"WRAP_A", "WRAP_N", "WRAP_S", "WRAP_C"} THEN [s |-> x.wsSat, d |-> x.wsDsat]
       ELSE IF f = "WRAP_D" THEN [s |-> MaxIntAdd(MaxIntVal(2), x.wsSat), d |-> MaxIntVal(1)]
       ELSE IF f = "WRAP_V" THEN [s |-> x.wsSat, d |-> MaxIntInvalid]
       ELSE IF f = "WRAP_J" THEN [s |-> x.wsSat, d |-> MaxIntVal(1)]
       ELSE IF f = "THRESH" THEN
           LET dp == ThreshWSDP(subs, 1, <<MaxIntVal(0)>>)
           IN [s |-> dp[k + 1], d |-> dp[1]]
       ELSE [s |-> MaxIntInvalid, d |-> MaxIntInvalid]

ComputeScriptLenOf(nd, subs, c) ==
    LET f == nd.frag
        k == nd.k
        nk == Len(nd.keys)
        subLen == SumScriptLen(subs, 1)
    IN IF f \in {"JUST_1", "JUST_0"} THEN 1
       ELSE IF f = "PK_K" THEN IF c = "TAPSCRIPT" THEN 33 ELSE 34
       ELSE IF f = "PK_H" THEN 24
       ELSE IF f = "PK" THEN IF c = "TAPSCRIPT" THEN 34 ELSE 35
       ELSE IF f = "OLDER" THEN IF k = 2 THEN 5 ELSE 2
       ELSE IF f = "AFTER" THEN IF k = 4 THEN 6 ELSE 3
       ELSE IF f = "NDV_TL" THEN
           IF k = 1 THEN 7 ELSE IF k = 2 THEN 10 ELSE IF k = 3 THEN 8 ELSE 11
       ELSE IF f \in {"SHA256", "HASH256"} THEN 39
       ELSE IF f \in {"RIPEMD160", "HASH160"} THEN 27
       ELSE IF f = "MULTI" THEN 3 + 34 * nk
       ELSE IF f = "MULTI_A" THEN 34 * nk + 2
       ELSE IF f = "PAD_OPS" THEN (IF c = "TAPSCRIPT" THEN 34 ELSE 35) + 199
       ELSE IF f = "PAD_STACK" THEN 100 * (IF c = "TAPSCRIPT" THEN 34 ELSE 35)
       ELSE IF f = "PAD_EXEC" THEN 999 * 34
       ELSE IF f = "AND_V" THEN subLen
       ELSE IF f = "WRAP_V" THEN subLen + (IF Mut = "wrap_v_always_op" \/ HasProp(subs[1], "x") THEN 1 ELSE 0)
       ELSE IF f \in {"WRAP_S", "WRAP_C", "WRAP_N", "AND_B", "OR_B"} THEN subLen + 1
       ELSE IF f \in {"WRAP_A", "OR_C"} THEN subLen + 2
       ELSE IF f \in {"WRAP_D", "OR_D", "OR_I", "ANDOR"} THEN subLen + 3
       ELSE IF f = "WRAP_J" THEN subLen + 4
       ELSE IF f = "THRESH" THEN subLen + Len(subs) + 1
       ELSE 0

ComputeKeysOf(nd, subs) ==
    LET f == nd.frag
        ownSet ==
            IF f = "PAD_OPS" THEN PadOpsKeys
            ELSE IF f = "PAD_STACK" THEN PadStackKeys
            ELSE IF f = "PAD_EXEC" THEN PadExecKeys
            ELSE SeqKeySet(nd.keys)
        ownDup ==
            IF f \in {"PAD_OPS", "PAD_STACK", "PAD_EXEC"} THEN FALSE
            ELSE SeqHasDup(nd.keys)
        merged == MergeKeys(subs, 1, ownSet, ownDup)
    IN [keySet |-> merged.keySet, hasDup |-> IF Mut = "skip_dup_key" THEN FALSE ELSE merged.hasDup]

RECURSIVE NodeInfo(_, _, _)
NodeInfo(ns, idx, c) ==
    LET nd == ns[idx]
        subs == [i \in 1..Len(nd.subs) |-> NodeInfo(ns, nd.subs[i], c)]
        tp == ComputeTypeOf(nd, subs, c)
        op == ComputeOpsOf(nd, subs)
        ss == ComputeSSOf(nd, subs)
        ws == ComputeWSOf(nd, subs, c)
        sl == ComputeScriptLenOf(nd, subs, c)
        ks == ComputeKeysOf(nd, subs)
    IN [base |-> tp.base,
        props |-> tp.props,
        staticOps |-> op.c,
        opsSat |-> op.s,
        opsDsat |-> op.d,
        ssSat |-> ss.s,
        ssDsat |-> ss.d,
        wsSat |-> ws.s,
        wsDsat |-> ws.d,
        scriptLen |-> sl,
        keySet |-> ks.keySet,
        hasDup |-> ks.hasDup]

U32WrapBase == 1073741824
U32WrapMin == 1000000000
ToU32(x) == IF x < 0 THEN U32WrapBase + x ELSE x

GetTotalOps(inf) == IF inf.opsSat.v THEN inf.staticOps + inf.opsSat.n ELSE -1
GetStackSz(inf) ==
    IF ~inf.ssSat.v \/ (FixIllTypedStack /\ inf.base = "") THEN -1
    ELSE ToU32(inf.ssSat.nd + (IF IsBKW(inf) THEN 1 ELSE 0))
GetExecStackSz(inf) ==
    IF ~inf.ssSat.v \/ (FixIllTypedStack /\ inf.base = "") THEN -1
    ELSE ToU32(inf.ssSat.ex + (IF IsBKW(inf) THEN 1 ELSE 0))
GetWitSz(inf) == IF inf.wsSat.v THEN inf.wsSat.n ELSE -1

CheckOpsLimitOf(inf, c) ==
    IF c = "TAPSCRIPT" /\ Mut /= "tap_ops_limit" THEN TRUE
    ELSE IF ~inf.opsSat.v THEN TRUE
    ELSE inf.staticOps + inf.opsSat.n <= 201

CheckStackSizeOf(inf, c) ==
    IF c = "TAPSCRIPT" THEN
        IF GetExecStackSz(inf) = -1 THEN TRUE
        ELSE IF Mut = "tap_stack_not_exec" THEN GetStackSz(inf) <= 1000
        ELSE GetExecStackSz(inf) <= 1000
    ELSE
        IF GetStackSz(inf) = -1 THEN TRUE
        ELSE GetStackSz(inf) <= 100

IsValidOf(inf, c) == inf.base /= "" /\ inf.scriptLen <= MaxScriptSize(c)
IsValidTopOf(inf, c) == IsValidOf(inf, c) /\ inf.base = "B"
ValidSatsOf(inf, c) == IsValidOf(inf, c) /\ CheckOpsLimitOf(inf, c) /\ CheckStackSizeOf(inf, c)
IsSaneSubOf(inf, c) == ValidSatsOf(inf, c) /\ HasProp(inf, "m") /\ HasProp(inf, "k") /\ ~inf.hasDup
IsSaneOf(inf, c) == IsValidTopOf(inf, c) /\ IsSaneSubOf(inf, c) /\ HasProp(inf, "s")

RECURSIVE FirstInsaneSub(_, _, _)
FirstInsaneSub(ns, idx, c) ==
    LET nd == ns[idx]
        subRes == [i \in 1..Len(nd.subs) |-> FirstInsaneSub(ns, nd.subs[i], c)]
        hits == {i \in 1..Len(nd.subs) : subRes[i].found}
        inf == NodeInfo(ns, idx, c)
    IN IF hits /= {} THEN subRes[CHOOSE i \in hits : \A j \in hits : i <= j]
       ELSE IF ~IsSaneSubOf(inf, c) THEN [found |-> TRUE, base |-> inf.base, scriptLen |-> inf.scriptLen]
       ELSE [found |-> FALSE, base |-> "", scriptLen |-> -1]

BuildObs(ns, idx, c) ==
    LET inf == NodeInfo(ns, idx, c)
        ins == FirstInsaneSub(ns, idx, c)
    IN
    [base |-> inf.base,
     props |-> inf.props,
     isValid |-> IsValidOf(inf, c),
     isValidTop |-> IsValidTopOf(inf, c),
     isNonMal |-> HasProp(inf, "m"),
     needsSig |-> HasProp(inf, "s"),
     tlMixOk |-> HasProp(inf, "k"),
     noDupKey |-> ~inf.hasDup,
     opsOk |-> CheckOpsLimitOf(inf, c),
     stackOk |-> CheckStackSizeOf(inf, c),
     isSaneSub |-> IsSaneSubOf(inf, c),
     isSane |-> IsSaneOf(inf, c),
     isNotSat |-> ~inf.ssSat.v,
     staticOps |-> inf.staticOps,
     totalOps |-> GetTotalOps(inf),
     stackSize |-> GetStackSz(inf),
     execStackSize |-> GetExecStackSz(inf),
     witSize |-> GetWitSz(inf),
     scriptLen |-> inf.scriptLen,
     fromScriptOk |-> IsValidTopOf(inf, c),
     hasInsaneSub |-> ins.found,
     insaneSubBase |-> ins.base,
     insaneSubLen |-> ins.scriptLen]

EmptyObs ==
    [base |-> "", props |-> {}, isValid |-> FALSE, isValidTop |-> FALSE,
     isNonMal |-> FALSE, needsSig |-> FALSE, tlMixOk |-> FALSE, noDupKey |-> FALSE,
     opsOk |-> FALSE, stackOk |-> FALSE, isSaneSub |-> FALSE, isSane |-> FALSE,
     isNotSat |-> FALSE, staticOps |-> -1, totalOps |-> -1, stackSize |-> -1,
     execStackSize |-> -1, witSize |-> -1, scriptLen |-> -1,
     fromScriptOk |-> FALSE, hasInsaneSub |-> FALSE, insaneSubBase |-> "", insaneSubLen |-> -1]

EmptySatObs ==
    [policySat |-> FALSE, nonMalAvail |-> FALSE, malAvail |-> FALSE,
     nmStackLen |-> -1, mStackLen |-> -1, nmWitSize |-> -1, mWitSize |-> -1,
     tapSignRun |-> FALSE, tapSignOk |-> FALSE, tapSignStackLen |-> -1, tapSignWitSize |-> -1]

ISInvalid == [avail |-> FALSE, hasSig |-> FALSE, mal |-> FALSE, nonCanon |-> FALSE, size |-> 0, stackLen |-> 0, topNZ |-> FALSE]
ISEmpty == [avail |-> TRUE, hasSig |-> FALSE, mal |-> FALSE, nonCanon |-> FALSE, size |-> 0, stackLen |-> 0, topNZ |-> FALSE]
ISZero == [avail |-> TRUE, hasSig |-> FALSE, mal |-> FALSE, nonCanon |-> FALSE, size |-> 1, stackLen |-> 1, topNZ |-> FALSE]
ISOne == [avail |-> TRUE, hasSig |-> FALSE, mal |-> FALSE, nonCanon |-> FALSE, size |-> 2, stackLen |-> 1, topNZ |-> TRUE]
ISZero32 == [avail |-> TRUE, hasSig |-> FALSE, mal |-> TRUE, nonCanon |-> FALSE, size |-> 33, stackLen |-> 1, topNZ |-> TRUE]
ISSig(c) == [avail |-> TRUE, hasSig |-> TRUE, mal |-> FALSE, nonCanon |-> FALSE, size |-> SigSize(c), stackLen |-> 1, topNZ |-> TRUE]
ISPk(c) == [avail |-> TRUE, hasSig |-> FALSE, mal |-> FALSE, nonCanon |-> FALSE, size |-> PkSize(c), stackLen |-> 1, topNZ |-> TRUE]
ISPreimg == [avail |-> TRUE, hasSig |-> FALSE, mal |-> FALSE, nonCanon |-> FALSE, size |-> 33, stackLen |-> 1, topNZ |-> TRUE]

ISSetMal(a, m) == IF ~a.avail THEN ISInvalid ELSE [a EXCEPT !.mal = m]
ISSetNonCanon(a) == IF ~a.avail THEN ISInvalid ELSE [a EXCEPT !.nonCanon = TRUE]

ISAdd(a, b) ==
    IF ~a.avail \/ ~b.avail THEN ISInvalid
    ELSE [avail |-> TRUE,
          hasSig |-> a.hasSig \/ b.hasSig,
          mal |-> a.mal \/ b.mal,
          nonCanon |-> a.nonCanon \/ b.nonCanon,
          size |-> a.size + b.size,
          stackLen |-> a.stackLen + b.stackLen,
          topNZ |-> IF b.stackLen > 0 THEN b.topNZ ELSE a.topNZ]

ISOr(a, b) ==
    IF ~a.avail THEN b
    ELSE IF ~b.avail THEN a
    ELSE IF ~a.hasSig /\ b.hasSig THEN a
    ELSE IF ~b.hasSig /\ a.hasSig THEN b
    ELSE IF ~a.hasSig /\ ~b.hasSig THEN
        LET am == [a EXCEPT !.mal = TRUE]
            bm == [b EXCEPT !.mal = TRUE]
        IN IF am.size <= bm.size THEN am ELSE bm
    ELSE IF b.mal /\ ~a.mal THEN a
    ELSE IF a.mal /\ ~b.mal THEN b
    ELSE IF a.size <= b.size THEN a ELSE b

RECURSIVE MultiSatDP(_, _, _, _, _)
MultiSatDP(keys, i, ak, c, sats) ==
    IF i > Len(keys) THEN sats
    ELSE
        LET sat == IF keys[i] \in ak THEN ISSig(c) ELSE ISInvalid
            m == Len(sats)
            nxt == [j \in 1..(m + 1) |->
                IF j = 1 THEN sats[1]
                ELSE IF j = m + 1 THEN ISAdd(sats[m], sat)
                ELSE ISOr(sats[j], ISAdd(sats[j - 1], sat))]
        IN MultiSatDP(keys, i + 1, ak, c, nxt)

RECURSIVE MultiASatDP(_, _, _, _, _)
MultiASatDP(keys, i, ak, c, sats) ==
    IF i > Len(keys) THEN sats
    ELSE
        LET key == keys[Len(keys) - i + 1]
            sat == IF key \in ak THEN ISSig(c) ELSE ISInvalid
            m == Len(sats)
            nxt == [j \in 1..(m + 1) |->
                IF j = 1 THEN ISAdd(sats[1], ISZero)
                ELSE IF j = m + 1 THEN ISAdd(sats[m], sat)
                ELSE ISOr(ISAdd(sats[j], ISZero), ISAdd(sats[j - 1], sat))]
        IN MultiASatDP(keys, i + 1, ak, c, nxt)

ISAddCopyCost(a, b) ==
    (IF a.avail THEN a.stackLen ELSE 0) + (IF b.avail THEN b.stackLen ELSE 0)

RECURSIVE ThreshSatDP(_, _, _, _, _, _)
ThreshSatDP(subres, i, k, sats, copies, maxW) ==
    IF i > Len(subres) THEN [sats |-> sats, copies |-> copies, maxW |-> maxW]
    ELSE
        LET r == subres[Len(subres) - i + 1]
            m == Len(sats)
            nxtLen == IF FixThreshSat THEN Min2(m + 1, k + 1) ELSE m + 1
            nxt == [j \in 1..nxtLen |->
                IF j = 1 THEN ISAdd(sats[1], r.nsat)
                ELSE IF j = m + 1 THEN ISAdd(sats[m], r.sat)
                ELSE ISOr(ISAdd(sats[j], r.nsat), ISAdd(sats[j - 1], r.sat))]
            stepCost == [j \in 1..nxtLen |->
                IF j = 1 THEN ISAddCopyCost(sats[1], r.nsat)
                ELSE IF j = m + 1 THEN ISAddCopyCost(sats[m], r.sat)
                ELSE ISAddCopyCost(sats[j], r.nsat) + ISAddCopyCost(sats[j - 1], r.sat)]
            newCopies == copies + SumRange(stepCost, 1, nxtLen)
            newMaxW == Max2(maxW, nxtLen)
        IN ThreshSatDP(subres, i + 1, k, nxt, newCopies, newMaxW)

RECURSIVE ThreshNsatLoop(_, _, _, _)
ThreshNsatLoop(sats, i, k, acc) ==
    IF i > Len(sats) THEN acc
    ELSE
        LET idx == i - 1
            cur == IF idx /= 0 /\ idx /= k THEN ISSetNonCanon(ISSetMal(sats[i], TRUE)) ELSE sats[i]
            nacc == IF idx /= k THEN ISOr(acc, cur) ELSE acc
        IN ThreshNsatLoop(sats, i + 1, k, nacc)

LockOfK(k) ==
    IF k = 1 THEN "rel_h"
    ELSE IF k = 2 THEN "rel_t"
    ELSE IF k = 3 THEN "abs_h"
    ELSE "abs_t"

RECURSIVE ProduceInput(_, _, _, _, _, _)
ProduceInput(ns, idx, c, ak, ah, al) ==
    LET nd == ns[idx]
        f == nd.frag
        k == nd.k
        subres == [i \in 1..Len(nd.subs) |-> ProduceInput(ns, nd.subs[i], c, ak, ah, al)]
        x == IF Len(subres) >= 1 THEN subres[1] ELSE [nsat |-> ISInvalid, sat |-> ISInvalid]
        y == IF Len(subres) >= 2 THEN subres[2] ELSE [nsat |-> ISInvalid, sat |-> ISInvalid]
        z == IF Len(subres) >= 3 THEN subres[3] ELSE [nsat |-> ISInvalid, sat |-> ISInvalid]
    IN IF f \in {"PK_K", "PK"} THEN
           [nsat |-> ISZero, sat |-> IF nd.keys[1] \in ak THEN ISSig(c) ELSE ISInvalid]
       ELSE IF f = "PK_H" THEN
           [nsat |-> ISAdd(ISZero, ISPk(c)),
            sat |-> IF nd.keys[1] \in ak THEN ISAdd(ISSig(c), ISPk(c)) ELSE ISInvalid]
       ELSE IF f = "NDV_TL" THEN
           [nsat |-> ISZero, sat |-> IF LockOfK(k) \in al THEN ISOne ELSE ISInvalid]
       ELSE IF f = "MULTI" THEN
           LET dp == MultiSatDP(nd.keys, 1, ak, c, <<ISZero>>)
               nsat == [avail |-> TRUE, hasSig |-> FALSE, mal |-> FALSE, nonCanon |-> FALSE,
                        size |-> k + 1, stackLen |-> k + 1, topNZ |-> FALSE]
           IN [nsat |-> nsat, sat |-> dp[k + 1]]
       ELSE IF f = "MULTI_A" THEN
           LET dp == MultiASatDP(nd.keys, 1, ak, c, <<ISEmpty>>)
           IN [nsat |-> dp[1], sat |-> dp[k + 1]]
       ELSE IF f = "PAD_OPS" THEN
           [nsat |-> ISZero, sat |-> ISSig(c)]
       ELSE IF f = "PAD_STACK" THEN
           [nsat |-> [avail |-> TRUE, hasSig |-> TRUE, mal |-> FALSE, nonCanon |-> TRUE,
                      size |-> 1 + 99 * SigSize(c), stackLen |-> 100, topNZ |-> TRUE],
            sat |-> [avail |-> TRUE, hasSig |-> TRUE, mal |-> FALSE, nonCanon |-> FALSE,
                     size |-> 100 * SigSize(c), stackLen |-> 100, topNZ |-> TRUE]]
       ELSE IF f = "PAD_EXEC" THEN
           [nsat |-> [avail |-> TRUE, hasSig |-> TRUE, mal |-> FALSE, nonCanon |-> TRUE,
                      size |-> 1 + 998 * SigSize(c), stackLen |-> 999, topNZ |-> TRUE],
            sat |-> [avail |-> TRUE, hasSig |-> TRUE, mal |-> FALSE, nonCanon |-> FALSE,
                     size |-> 999 * SigSize(c), stackLen |-> 999, topNZ |-> TRUE]]
       ELSE IF f = "THRESH" THEN
           LET dp == ThreshSatDP(subres, 1, k, <<ISEmpty>>, 0, 1).sats
           IN [nsat |-> ThreshNsatLoop(dp, 1, k, ISInvalid), sat |-> dp[k + 1]]
       ELSE IF f = "OLDER" THEN
           [nsat |-> ISInvalid, sat |-> IF LockOfK(k) \in al THEN ISEmpty ELSE ISInvalid]
       ELSE IF f = "AFTER" THEN
           [nsat |-> ISInvalid, sat |-> IF LockOfK(k) \in al THEN ISEmpty ELSE ISInvalid]
       ELSE IF f \in {"SHA256", "RIPEMD160", "HASH256", "HASH160"} THEN
           [nsat |-> ISZero32, sat |-> IF nd.h \in ah THEN ISPreimg ELSE ISInvalid]
       ELSE IF f = "AND_V" THEN
           [nsat |-> ISSetNonCanon(ISAdd(y.nsat, x.sat)), sat |-> ISAdd(y.sat, x.sat)]
       ELSE IF f = "AND_B" THEN
           [nsat |-> ISOr(ISOr(ISAdd(y.nsat, x.nsat), ISSetNonCanon(ISSetMal(ISAdd(y.sat, x.nsat), TRUE))),
                          ISSetNonCanon(ISSetMal(ISAdd(y.nsat, x.sat), TRUE))),
            sat |-> ISAdd(y.sat, x.sat)]
       ELSE IF f = "OR_B" THEN
           [nsat |-> ISAdd(y.nsat, x.nsat),
            sat |-> ISOr(ISOr(ISAdd(y.nsat, x.sat), ISAdd(y.sat, x.nsat)),
                         ISSetNonCanon(ISSetMal(ISAdd(y.sat, x.sat), TRUE)))]
       ELSE IF f = "OR_C" THEN
           [nsat |-> ISInvalid, sat |-> ISOr(x.sat, ISAdd(y.sat, x.nsat))]
       ELSE IF f = "OR_D" THEN
           [nsat |-> ISAdd(y.nsat, x.nsat), sat |-> ISOr(x.sat, ISAdd(y.sat, x.nsat))]
       ELSE IF f = "OR_I" THEN
           [nsat |-> ISOr(ISAdd(x.nsat, ISOne), ISAdd(y.nsat, ISZero)),
            sat |-> ISOr(ISAdd(x.sat, ISOne), ISAdd(y.sat, ISZero))]
       ELSE IF f = "ANDOR" THEN
           [nsat |-> ISOr(ISSetNonCanon(ISAdd(y.nsat, x.sat)), ISAdd(z.nsat, x.nsat)),
            sat |-> ISOr(ISAdd(y.sat, x.sat), ISAdd(z.sat, x.nsat))]
       ELSE IF f \in {"WRAP_A", "WRAP_S", "WRAP_C", "WRAP_N"} THEN x
       ELSE IF f = "WRAP_D" THEN [nsat |-> ISZero, sat |-> ISAdd(x.sat, ISOne)]
       ELSE IF f = "WRAP_J" THEN [nsat |-> ISSetMal(ISZero, x.nsat.avail /\ ~x.nsat.hasSig), sat |-> x.sat]
       ELSE IF f = "WRAP_V" THEN [nsat |-> ISInvalid, sat |-> x.sat]
       ELSE IF f = "JUST_0" THEN [nsat |-> ISEmpty, sat |-> ISInvalid]
       ELSE IF f = "JUST_1" THEN [nsat |-> ISInvalid, sat |-> ISEmpty]
       ELSE [nsat |-> ISInvalid, sat |-> ISInvalid]

RECURSIVE PolicySat(_, _, _, _, _)
PolicySat(ns, idx, ak, ah, al) ==
    LET nd == ns[idx]
        f == nd.frag
    IN IF f = "JUST_0" THEN FALSE
       ELSE IF f \in {"JUST_1", "PAD_OPS", "PAD_STACK", "PAD_EXEC"} THEN TRUE
       ELSE IF f \in {"PK_K", "PK_H", "PK"} THEN nd.keys[1] \in ak
       ELSE IF f \in {"MULTI", "MULTI_A"} THEN
           Cardinality({i \in 1..Len(nd.keys) : nd.keys[i] \in ak}) >= nd.k
       ELSE IF f \in {"OLDER", "AFTER", "NDV_TL"} THEN LockOfK(nd.k) \in al
       ELSE IF f \in {"SHA256", "RIPEMD160", "HASH256", "HASH160"} THEN nd.h \in ah
       ELSE IF f = "ANDOR" THEN
           (PolicySat(ns, nd.subs[1], ak, ah, al) /\ PolicySat(ns, nd.subs[2], ak, ah, al))
           \/ PolicySat(ns, nd.subs[3], ak, ah, al)
       ELSE IF f \in {"AND_V", "AND_B"} THEN
           PolicySat(ns, nd.subs[1], ak, ah, al) /\ PolicySat(ns, nd.subs[2], ak, ah, al)
       ELSE IF f \in {"OR_B", "OR_C", "OR_D", "OR_I"} THEN
           PolicySat(ns, nd.subs[1], ak, ah, al) \/ PolicySat(ns, nd.subs[2], ak, ah, al)
       ELSE IF f = "THRESH" THEN
           Cardinality({i \in 1..Len(nd.subs) : PolicySat(ns, nd.subs[i], ak, ah, al)}) >= nd.k
       ELSE PolicySat(ns, nd.subs[1], ak, ah, al)

ThreshDPMetrics(ns, idx, c, ak, ah, al) ==
    LET nd == ns[idx]
    IN IF nd.frag /= "THRESH" THEN [copies |-> 0, maxW |-> 0]
       ELSE
           LET subres == [i \in 1..Len(nd.subs) |-> ProduceInput(ns, nd.subs[i], c, ak, ah, al)]
               dp == ThreshSatDP(subres, 1, nd.k, <<ISEmpty>>, 0, 1)
           IN [copies |-> dp.copies, maxW |-> dp.maxW]

BuildSatObs(ns, idx, c, ak, ah, al) ==
    LET res == ProduceInput(ns, idx, c, ak, ah, al)
        s == res.sat
        nmOk == s.avail /\ (Mut = "sat_allow_mal" \/ (~s.mal /\ s.hasSig))
        mOk == s.avail
    IN [policySat |-> PolicySat(ns, idx, ak, ah, al),
        nonMalAvail |-> nmOk,
        malAvail |-> mOk,
        nmStackLen |-> IF nmOk THEN s.stackLen ELSE -1,
        mStackLen |-> IF mOk THEN s.stackLen ELSE -1,
        nmWitSize |-> IF nmOk THEN s.size ELSE -1,
        mWitSize |-> IF mOk THEN s.size ELSE -1,
        tapSignRun |-> FALSE,
        tapSignOk |-> FALSE,
        tapSignStackLen |-> -1,
        tapSignWitSize |-> -1]

BuildTapSignObs(ns, idx, c, ak, ah, al, isSane) ==
    LET run == ~FixThreshSat \/ isSane
        res == IF run THEN ProduceInput(ns, idx, c, ak, ah, al) ELSE [nsat |-> ISInvalid, sat |-> ISInvalid]
        s == res.sat
        nmOk == run /\ s.avail /\ (Mut = "sat_allow_mal" \/ (~s.mal /\ s.hasSig))
        mOk == run /\ s.avail
    IN [policySat |-> PolicySat(ns, idx, ak, ah, al),
        nonMalAvail |-> nmOk,
        malAvail |-> mOk,
        nmStackLen |-> IF nmOk THEN s.stackLen ELSE -1,
        mStackLen |-> IF mOk THEN s.stackLen ELSE -1,
        nmWitSize |-> IF nmOk THEN s.size ELSE -1,
        mWitSize |-> IF mOk THEN s.size ELSE -1,
        tapSignRun |-> run,
        tapSignOk |-> nmOk,
        tapSignStackLen |-> IF nmOk THEN s.stackLen ELSE -1,
        tapSignWitSize |-> IF nmOk THEN s.size ELSE -1]

MakeNode(f, subs, keys, k, h) == [frag |-> f, subs |-> subs, keys |-> keys, k |-> k, h |-> h]

IsCrossCtxLeaf(f, c) ==
    (f = "MULTI" /\ c = "TAPSCRIPT") \/ (f = "MULTI_A" /\ c = "P2WSH")

ResetCheck ==
    /\ checked' = FALSE
    /\ obs' = EmptyObs
    /\ satDone' = FALSE
    /\ availKeys' = {}
    /\ availHashes' = {}
    /\ availLocks' = {}
    /\ satObs' = EmptySatObs

Init ==
    /\ ctx \in CtxSet
    /\ nodes = <<>>
    /\ parseOk = TRUE
    /\ checked = FALSE
    /\ obs = EmptyObs
    /\ satDone = FALSE
    /\ availKeys = {}
    /\ availHashes = {}
    /\ availLocks = {}
    /\ satObs = EmptySatObs

LeafCandidates ==
    IF Mode = "leaves_p2wsh" THEN
        {MakeNode("JUST_0", <<>>, <<>>, 0, 0),
         MakeNode("JUST_1", <<>>, <<>>, 0, 0),
         MakeNode("PK_K", <<>>, <<1>>, 0, 0),
         MakeNode("PK_H", <<>>, <<1>>, 0, 0),
         MakeNode("OLDER", <<>>, <<>>, 1, 0),
         MakeNode("OLDER", <<>>, <<>>, 2, 0),
         MakeNode("AFTER", <<>>, <<>>, 3, 0),
         MakeNode("AFTER", <<>>, <<>>, 4, 0),
         MakeNode("SHA256", <<>>, <<>>, 0, 1),
         MakeNode("HASH256", <<>>, <<>>, 0, 1),
         MakeNode("RIPEMD160", <<>>, <<>>, 0, 1),
         MakeNode("HASH160", <<>>, <<>>, 0, 1),
         MakeNode("MULTI", <<>>, <<1>>, 1, 0),
         MakeNode("MULTI", <<>>, <<1, 2>>, 1, 0),
         MakeNode("MULTI", <<>>, <<1, 2>>, 2, 0),
         MakeNode("MULTI", <<>>, <<1, 1>>, 1, 0)}
    ELSE IF Mode = "leaves_tap" THEN
        {MakeNode("JUST_0", <<>>, <<>>, 0, 0),
         MakeNode("JUST_1", <<>>, <<>>, 0, 0),
         MakeNode("PK_K", <<>>, <<1>>, 0, 0),
         MakeNode("PK_H", <<>>, <<1>>, 0, 0),
         MakeNode("OLDER", <<>>, <<>>, 1, 0),
         MakeNode("OLDER", <<>>, <<>>, 2, 0),
         MakeNode("AFTER", <<>>, <<>>, 3, 0),
         MakeNode("AFTER", <<>>, <<>>, 4, 0),
         MakeNode("SHA256", <<>>, <<>>, 0, 1),
         MakeNode("HASH256", <<>>, <<>>, 0, 1),
         MakeNode("RIPEMD160", <<>>, <<>>, 0, 1),
         MakeNode("HASH160", <<>>, <<>>, 0, 1),
         MakeNode("MULTI_A", <<>>, <<1>>, 1, 0),
         MakeNode("MULTI_A", <<>>, <<1, 2>>, 1, 0),
         MakeNode("MULTI_A", <<>>, <<1, 2>>, 2, 0),
         MakeNode("MULTI_A", <<>>, <<1, 1>>, 1, 0)}
    ELSE IF Mode = "wrappers" THEN
        {MakeNode("JUST_0", <<>>, <<>>, 0, 0),
         MakeNode("JUST_1", <<>>, <<>>, 0, 0),
         MakeNode("PK_K", <<>>, <<1>>, 0, 0),
         MakeNode("PK_H", <<>>, <<1>>, 0, 0),
         MakeNode("OLDER", <<>>, <<>>, 1, 0),
         MakeNode("SHA256", <<>>, <<>>, 0, 1)}
    ELSE IF Mode = "comb" THEN
        {MakeNode("JUST_0", <<>>, <<>>, 0, 0),
         MakeNode("JUST_1", <<>>, <<>>, 0, 0),
         MakeNode("PK", <<>>, <<1>>, 0, 0),
         MakeNode("PK", <<>>, <<2>>, 0, 0),
         MakeNode("NDV_TL", <<>>, <<>>, 1, 0),
         MakeNode("SHA256", <<>>, <<>>, 0, 1)}
    ELSE IF Mode = "thresh_tl" THEN
        {MakeNode("PK", <<>>, <<1>>, 0, 0),
         MakeNode("PK", <<>>, <<2>>, 0, 0),
         MakeNode("NDV_TL", <<>>, <<>>, 1, 0),
         MakeNode("NDV_TL", <<>>, <<>>, 2, 0),
         MakeNode("NDV_TL", <<>>, <<>>, 3, 0),
         MakeNode("NDV_TL", <<>>, <<>>, 4, 0),
         MakeNode("SHA256", <<>>, <<>>, 0, 1)}
    ELSE IF Mode = "limits" THEN
        {MakeNode("PK", <<>>, <<1>>, 0, 0),
         MakeNode("JUST_0", <<>>, <<>>, 0, 0),
         MakeNode("PAD_OPS", <<>>, <<>>, 0, 0),
         MakeNode("PAD_STACK", <<>>, <<>>, 0, 0)}
        \cup (IF ctx = "TAPSCRIPT" THEN {MakeNode("PAD_EXEC", <<>>, <<>>, 0, 0)} ELSE {})
    ELSE IF Mode = "cross_ctx" THEN
        {MakeNode("JUST_1", <<>>, <<>>, 0, 0),
         MakeNode("PK", <<>>, <<1>>, 0, 0),
         MakeNode("OLDER", <<>>, <<>>, 1, 0),
         MakeNode("MULTI", <<>>, <<1, 2>>, 1, 0),
         MakeNode("MULTI_A", <<>>, <<1, 2>>, 1, 0)}
    ELSE IF Mode = "thresh_dp" THEN
        IF Len(nodes) = 0 THEN {MakeNode("PK", <<>>, <<1>>, 0, 0)}
        ELSE IF Len(nodes) = 2 THEN {MakeNode("PK", <<>>, <<2>>, 0, 0)}
        ELSE IF Len(nodes) = 4 THEN {MakeNode("PK", <<>>, <<3>>, 0, 0)}
        ELSE IF Len(nodes) = 6 THEN {MakeNode("PK", <<>>, <<4>>, 0, 0)}
        ELSE {}
    ELSE {}

AddLeaf ==
    /\ parseOk
    /\ Len(nodes) < MaxNodes
    /\ IF Mode \in {"leaves_p2wsh", "leaves_tap", "wrappers"} THEN Len(nodes) = 0
       ELSE IF Mode \in {"comb", "thresh_tl"} THEN Len(nodes) < 2
       ELSE IF Mode = "limits" THEN Len(nodes) < 2 /\ (IF Len(nodes) = 0 THEN TRUE ELSE nodes[1].frag \in {"PAD_STACK", "PAD_EXEC"})
       ELSE IF Mode = "cross_ctx" THEN Len(nodes) < 2 /\ (IF Len(nodes) = 0 THEN TRUE ELSE nodes[1].frag = "PK")
       ELSE IF Mode = "thresh_dp" THEN Len(nodes) \in {0, 2, 4, 6}
       ELSE TRUE
    /\ \E nd \in LeafCandidates :
        IF IsCrossCtxLeaf(nd.frag, ctx) THEN
            /\ nodes' = Append(nodes, nd)
            /\ parseOk' = FALSE
            /\ ResetCheck
            /\ UNCHANGED <<ctx>>
        ELSE
            /\ nodes' = Append(nodes, nd)
            /\ parseOk' = TRUE
            /\ ResetCheck
            /\ UNCHANGED <<ctx>>

WrapFrags ==
    IF Mode \in {"leaves_p2wsh", "leaves_tap"} THEN
        {"WRAP_C", "WRAP_V", "WRAP_A", "WRAP_S", "WRAP_N"}
    ELSE IF Mode = "wrappers" THEN
        {"WRAP_A", "WRAP_S", "WRAP_C", "WRAP_D", "WRAP_V", "WRAP_J", "WRAP_N"}
    ELSE IF Mode = "comb" THEN
        {"WRAP_V", "WRAP_A", "WRAP_S"}
    ELSE IF Mode = "thresh_tl" THEN
        {"WRAP_V", "WRAP_A"}
    ELSE IF Mode = "limits" THEN
        {"WRAP_V", "WRAP_N"}
    ELSE IF Mode = "cross_ctx" THEN
        {"WRAP_V", "WRAP_D"}
    ELSE IF Mode = "thresh_dp" THEN
        {"WRAP_S"}
    ELSE {}

AddWrap ==
    /\ parseOk
    /\ Len(nodes) >= 1
    /\ Len(nodes) < MaxNodes
    /\ \E f \in WrapFrags :
        LET subIdx == Len(nodes)
            subNd == nodes[subIdx]
        IN /\ ~(f = "WRAP_V" /\ subNd.frag = "WRAP_V")
           /\ IF Mode = "comb" THEN
                  Len(nodes) = 2 /\ ((f = "WRAP_V" /\ subNd.frag \in {"PK", "NDV_TL", "SHA256"})
                                     \/ (f \in {"WRAP_A", "WRAP_S"} /\ subNd.frag \in {"PK", "NDV_TL", "SHA256"}))
              ELSE IF Mode = "thresh_tl" THEN
                  Len(nodes) = 2 /\ ((f = "WRAP_V" /\ subNd.frag \in {"PK", "NDV_TL"})
                                     \/ (f = "WRAP_A" /\ subNd.frag \in {"PK", "NDV_TL", "SHA256"}))
              ELSE IF Mode = "limits" THEN
                  (f = "WRAP_V" /\ subNd.frag = "PK")
                  \/ (f = "WRAP_N" /\ subNd.frag \in {"PAD_OPS", "WRAP_N"})
              ELSE IF Mode = "cross_ctx" THEN
                  (f = "WRAP_V" /\ subNd.frag \in {"JUST_1", "OLDER"})
                  \/ (f = "WRAP_D" /\ subNd.frag = "WRAP_V")
              ELSE IF Mode = "thresh_dp" THEN
                  Len(nodes) \in {1, 3, 5, 7}
              ELSE TRUE
           /\ nodes' = Append(nodes, MakeNode(f, <<subIdx>>, <<>>, 0, 0))
           /\ ResetCheck
           /\ UNCHANGED <<ctx, parseOk>>

BinFrags ==
    IF Mode = "comb" THEN {"AND_V", "AND_B", "OR_B", "OR_C", "OR_D", "OR_I"}
    ELSE IF Mode = "thresh_tl" THEN {"AND_V", "AND_B", "OR_I"}
    ELSE IF Mode = "limits" THEN {"AND_V", "OR_I"}
    ELSE IF Mode = "cross_ctx" THEN {"OR_D", "OR_C"}
    ELSE {}

AddBin ==
    /\ parseOk
    /\ BinFrags /= {}
    /\ Len(nodes) >= 2
    /\ Len(nodes) < MaxNodes
    /\ IF Mode \in {"comb", "thresh_tl"} THEN Len(nodes) = 3 ELSE TRUE
    /\ \E f \in BinFrags, i \in 1..Len(nodes), j \in 1..Len(nodes) :
        /\ IF Mode = "comb" THEN
               (f = "AND_V" /\ i = 3 /\ j = 1)
               \/ (f \in {"AND_B", "OR_B"} /\ i = 1 /\ j = 3)
               \/ (f = "OR_C" /\ i = 1 /\ j = 3)
               \/ (f \in {"OR_D", "OR_I"} /\ i = 1 /\ j = 2)
           ELSE IF Mode = "thresh_tl" THEN
               (f = "AND_V" /\ i = 3 /\ j = 1)
               \/ (f = "AND_B" /\ i = 1 /\ j = 3)
               \/ (f = "OR_I" /\ i = 1 /\ j = 2)
           ELSE IF Mode = "limits" THEN
               (f = "AND_V" /\ nodes[i].frag = "WRAP_V" /\ nodes[j].frag \in {"PAD_STACK", "PAD_EXEC"})
               \/ (f = "OR_I" /\ nodes[i].frag = "PAD_EXEC" /\ nodes[j].frag = "JUST_0")
           ELSE IF Mode = "cross_ctx" THEN
               Len(nodes) >= 4 /\ nodes[i].frag = "WRAP_D" /\ nodes[j].frag \in {"PK", "WRAP_V"}
           ELSE FALSE
        /\ nodes' = Append(nodes, MakeNode(f, <<i, j>>, <<>>, 0, 0))
        /\ ResetCheck
        /\ UNCHANGED <<ctx, parseOk>>

AddAndOr ==
    /\ parseOk
    /\ Len(nodes) = 3
    /\ Len(nodes) < MaxNodes
    /\ \/ /\ Mode = "comb"
          /\ \E l \in {1, 2} :
              /\ nodes[1].frag \in {"PK", "SHA256", "NDV_TL"}
              /\ nodes[2].frag \in {"PK", "JUST_1", "JUST_0"}
              /\ nodes' = Append(nodes, MakeNode("ANDOR", <<1, 2, l>>, <<>>, 0, 0))
       \/ /\ Mode = "thresh_tl"
          /\ nodes[3].frag = "WRAP_V"
          /\ nodes[1].frag = "NDV_TL"
          /\ nodes[2].frag \in {"NDV_TL", "PK"}
          /\ \E y \in {1, 2} :
              nodes' = Append(nodes, MakeNode("ANDOR", <<1, y, 2>>, <<>>, 0, 0))
    /\ ResetCheck
    /\ UNCHANGED <<ctx, parseOk>>

AddThresh ==
    /\ parseOk
    /\ Len(nodes) < MaxNodes
    /\ \/ /\ Mode = "thresh_tl"
          /\ Len(nodes) = 3
          /\ nodes[3].frag = "WRAP_A"
          /\ \/ nodes' = Append(nodes, MakeNode("THRESH", <<1>>, <<>>, 1, 0))
             \/ (\E k \in {1, 2} : nodes' = Append(nodes, MakeNode("THRESH", <<1, 3>>, <<>>, k, 0)))
       \/ /\ Mode = "thresh_dp"
          /\ Len(nodes) = 8
          /\ \/ (\E k \in {1, 2} : nodes' = Append(nodes, MakeNode("THRESH", <<1, 4, 6>>, <<>>, k, 0)))
             \/ (\E k \in {1, 2} : nodes' = Append(nodes, MakeNode("THRESH", <<1, 4, 6, 8>>, <<>>, k, 0)))
             \/ (\E k \in {1, 2} : nodes' = Append(nodes, MakeNode("THRESH", <<1, 2, 4, 6>>, <<>>, k, 0)))
             \/ nodes' = Append(nodes, MakeNode("THRESH", <<1, 2, 2, 2>>, <<>>, 1, 0))
    /\ ResetCheck
    /\ UNCHANGED <<ctx, parseOk>>

RunCheck ==
    /\ Len(nodes) >= 1
    /\ (Mode = "thresh_dp" => nodes[Len(nodes)].frag = "THRESH")
    /\ ~checked
    /\ checked' = TRUE
    /\ obs' = IF parseOk THEN BuildObs(nodes, Len(nodes), ctx) ELSE EmptyObs
    /\ UNCHANGED <<ctx, nodes, parseOk, satDone, availKeys, availHashes, availLocks, satObs>>

SatKeySets ==
    IF Mode \in {"leaves_p2wsh", "leaves_tap"} THEN {{}, {1}, {1, 2}}
    ELSE IF Mode = "limits" THEN {{1, 2}}
    ELSE IF Mode = "thresh_dp" THEN {{}, {1}, {1, 2}, {1, 2, 3, 4}}
    ELSE {{}, {1}, {2}, {1, 2}}

SatHashSets ==
    IF Mode \in {"limits", "cross_ctx"} THEN {{}}
    ELSE {{}, {1}}

SatLockSets ==
    IF Mode = "thresh_tl" THEN {{}, {"rel_h"}, {"rel_h", "rel_t"}, {"abs_h", "abs_t"}, {"rel_h", "abs_h"}}
    ELSE IF Mode = "limits" THEN {{}}
    ELSE {{}, {"rel_h", "rel_t", "abs_h", "abs_t"}}

RunSat ==
    /\ Mode /= "thresh_dp"
    /\ parseOk
    /\ checked
    /\ obs.isValidTop
    /\ ~satDone
    /\ \E ak \in SatKeySets, ah \in SatHashSets, al \in SatLockSets :
        /\ availKeys' = ak
        /\ availHashes' = ah
        /\ availLocks' = al
        /\ satDone' = TRUE
        /\ satObs' = BuildSatObs(nodes, Len(nodes), ctx, ak, ah, al)
        /\ UNCHANGED <<ctx, nodes, parseOk, checked, obs>>

RunTapSign ==
    /\ Mode = "thresh_dp"
    /\ parseOk
    /\ checked
    /\ ctx = "TAPSCRIPT"
    /\ obs.isValidTop
    /\ ~satDone
    /\ \E ak \in SatKeySets :
        /\ availKeys' = ak
        /\ availHashes' = {}
        /\ availLocks' = {}
        /\ satDone' = TRUE
        /\ satObs' = BuildTapSignObs(nodes, Len(nodes), ctx, ak, {}, {}, obs.isSane)
        /\ UNCHANGED <<ctx, nodes, parseOk, checked, obs>>

Next ==
    \/ AddLeaf
    \/ AddWrap
    \/ AddBin
    \/ AddAndOr
    \/ AddThresh
    \/ RunCheck
    \/ RunSat
    \/ RunTapSign

Spec == Init /\ [][Next]_vars

TypeOK ==
    /\ ctx \in Contexts
    /\ Len(nodes) \in 0..MaxNodes
    /\ parseOk \in BOOLEAN
    /\ checked \in BOOLEAN
    /\ satDone \in BOOLEAN
    /\ availKeys \subseteq {1, 2, 3, 4}
    /\ availHashes \subseteq {1}
    /\ availLocks \subseteq Locks

RECURSIVE TotalKeyCount(_, _)
TotalKeyCount(ns, idx) ==
    LET nd == ns[idx]
        f == nd.frag
        own == IF f = "PAD_OPS" THEN 1 ELSE IF f = "PAD_STACK" THEN 1 ELSE IF f = "PAD_EXEC" THEN 1 ELSE Len(nd.keys)
        subCounts == [i \in 1..Len(nd.subs) |-> TotalKeyCount(ns, nd.subs[i])]
    IN own + SumRange(subCounts, 1, Len(nd.subs))

RECURSIVE ThreshLockPathsDP(_, _, _, _)
ThreshLockPathsDP(subPaths, i, k, dp) ==
    IF i > Len(subPaths) THEN dp[k + 1]
    ELSE
        LET sp == subPaths[i]
            m == Len(dp)
            nxtLen == Min2(m + 1, k + 1)
            nxt == [j \in 1..nxtLen |->
                IF j = 1 THEN dp[1]
                ELSE IF j = m + 1 THEN {p \cup q : p \in dp[m], q \in sp}
                ELSE dp[j] \cup {p \cup q : p \in dp[j - 1], q \in sp}]
        IN ThreshLockPathsDP(subPaths, i + 1, k, nxt)

RECURSIVE SatLockPaths(_, _)
SatLockPaths(ns, idx) ==
    LET nd == ns[idx]
        f == nd.frag
    IN IF f = "JUST_0" THEN {}
       ELSE IF f = "OLDER" THEN IF nd.k = 2 THEN {{"g"}} ELSE {{"h"}}
       ELSE IF f = "AFTER" THEN IF nd.k = 4 THEN {{"i"}} ELSE {{"j"}}
       ELSE IF f = "NDV_TL" THEN
           IF nd.k = 1 THEN {{"h"}} ELSE IF nd.k = 2 THEN {{"g"}} ELSE IF nd.k = 3 THEN {{"j"}} ELSE {{"i"}}
       ELSE IF f \in {"JUST_1", "PK_K", "PK_H", "PK", "SHA256", "RIPEMD160", "HASH256", "HASH160", "MULTI", "MULTI_A", "PAD_OPS", "PAD_STACK", "PAD_EXEC"} THEN {{}}
       ELSE IF f \in {"WRAP_A", "WRAP_S", "WRAP_C", "WRAP_D", "WRAP_V", "WRAP_J", "WRAP_N"} THEN
           SatLockPaths(ns, nd.subs[1])
       ELSE IF f \in {"AND_V", "AND_B"} THEN
           {p \cup q : p \in SatLockPaths(ns, nd.subs[1]), q \in SatLockPaths(ns, nd.subs[2])}
       ELSE IF f \in {"OR_B", "OR_C", "OR_D", "OR_I"} THEN
           SatLockPaths(ns, nd.subs[1]) \cup SatLockPaths(ns, nd.subs[2])
       ELSE IF f = "ANDOR" THEN
           {p \cup q : p \in SatLockPaths(ns, nd.subs[1]), q \in SatLockPaths(ns, nd.subs[2])}
           \cup SatLockPaths(ns, nd.subs[3])
       ELSE IF f = "THRESH" THEN
           LET subPaths == [i \in 1..Len(nd.subs) |-> SatLockPaths(ns, nd.subs[i])]
           IN ThreshLockPathsDP(subPaths, 1, nd.k, <<{{}}>>)
       ELSE {}

PathMixed(p) == ("g" \in p /\ "h" \in p) \/ ("i" \in p /\ "j" \in p)

TypeSanityInv ==
    parseOk => \A i \in 1..Len(nodes) :
        LET inf == NodeInfo(nodes, i, ctx)
            nd == nodes[i]
        IN /\ inf.base \in Bases
           /\ inf.props \subseteq AllProps
           /\ (inf.base = "" => inf.props = {})
           /\ (inf.base /= "" =>
               /\ ~("z" \in inf.props /\ "o" \in inf.props)
               /\ ~("n" \in inf.props /\ "z" \in inf.props)
               /\ ~("n" \in inf.props /\ inf.base = "W")
               /\ (inf.base = "V" => ("f" \in inf.props /\ "d" \notin inf.props /\ "u" \notin inf.props /\ "e" \notin inf.props))
               /\ (inf.base = "K" => ("u" \in inf.props /\ "s" \in inf.props))
               /\ ("e" \in inf.props => ("d" \in inf.props /\ "f" \notin inf.props))
               /\ ("d" \in inf.props => "f" \notin inf.props)
               /\ ("z" \in inf.props => "m" \in inf.props))
           /\ (ctx = "P2WSH" => nd.frag /= "MULTI_A")
           /\ (ctx = "TAPSCRIPT" => nd.frag /= "MULTI")
           /\ ((nd.frag = "WRAP_D" /\ inf.base /= "") => (("u" \in inf.props) <=> (ctx = "TAPSCRIPT")))

TimeLockMixSound ==
    parseOk => \A i \in 1..Len(nodes) :
        LET inf == NodeInfo(nodes, i, ctx)
            nd == nodes[i]
            paths == SatLockPaths(nodes, i)
        IN inf.base /= "" =>
            /\ \A p \in paths : p \subseteq inf.props
            /\ ("k" \in inf.props => \A p \in paths : ~PathMixed(p))
            /\ (nd.frag = "THRESH" /\ nd.k = 1 /\ (\A j \in 1..Len(nd.subs) : "k" \in NodeInfo(nodes, nd.subs[j], ctx).props)
                => "k" \in inf.props)
            /\ (nd.frag \in {"OR_B", "OR_C", "OR_D", "OR_I"}
                /\ "k" \in NodeInfo(nodes, nd.subs[1], ctx).props
                /\ "k" \in NodeInfo(nodes, nd.subs[2], ctx).props
                => "k" \in inf.props)

SanityImpliesAll ==
    (parseOk /\ checked) =>
        LET inf == NodeInfo(nodes, Len(nodes), ctx)
            nd == nodes[Len(nodes)]
        IN /\ (obs.isSane =>
               /\ (ctx = "P2WSH" => (obs.totalOps <= 201 /\ obs.stackSize <= 100))
               /\ (ctx = "TAPSCRIPT" => obs.execStackSize <= 1000)
               /\ (~obs.isNotSat => (obs.stackSize >= 0 /\ obs.execStackSize >= 1))
               /\ TotalKeyCount(nodes, Len(nodes)) = Cardinality(inf.keySet)
               /\ \A p \in SatLockPaths(nodes, Len(nodes)) : ~PathMixed(p))
           /\ (ctx = "TAPSCRIPT" => obs.opsOk)
           /\ ((ctx = "P2WSH" /\ obs.totalOps > 201) => ~obs.opsOk)
           /\ ((ctx = "P2WSH" /\ obs.stackSize > 100) => ~obs.stackOk)
           /\ ((ctx = "TAPSCRIPT" /\ obs.execStackSize > 1000) => ~obs.stackOk)
           /\ (obs.noDupKey <=> (TotalKeyCount(nodes, Len(nodes)) = Cardinality(inf.keySet)))
           /\ ((nd.frag = "WRAP_V" /\ inf.base /= "") =>
               LET sub == NodeInfo(nodes, nd.subs[1], ctx)
                   extra == IF "x" \in sub.props THEN 1 ELSE 0
               IN inf.scriptLen = sub.scriptLen + extra /\ inf.staticOps = sub.staticOps + extra)

NoIllTypedStackUnderflow ==
    (parseOk /\ checked) =>
        /\ obs.stackSize < U32WrapMin
        /\ obs.execStackSize < U32WrapMin

StackSemiringBounds ==
    parseOk => \A i \in 1..Len(nodes) :
        LET inf == NodeInfo(nodes, i, ctx)
        IN inf.base /= "" =>
            /\ (inf.ssSat.v => inf.ssSat.ex >= inf.ssSat.nd)
            /\ (inf.ssDsat.v => inf.ssDsat.ex >= inf.ssDsat.nd)
            /\ (inf.base = "B" /\ inf.ssSat.v => (GetStackSz(inf) >= 0 /\ GetExecStackSz(inf) >= 1))
            /\ (inf.base \in {"B", "V"} /\ inf.ssSat.v /\ "z" \in inf.props => GetStackSz(inf) = 0)
            /\ (inf.base \in {"B", "V"} /\ inf.ssSat.v /\ "o" \in inf.props => GetStackSz(inf) = 1)

SatTypeConsistency ==
    (parseOk /\ satDone) =>
        LET rootIdx == Len(nodes)
        IN /\ \A i \in 1..Len(nodes) :
               LET inf == NodeInfo(nodes, i, ctx)
                   r == ProduceInput(nodes, i, ctx, availKeys, availHashes, availLocks)
               IN inf.base /= "" =>
                   /\ ("z" \in inf.props /\ r.sat.avail => r.sat.stackLen = 0)
                   /\ ("z" \in inf.props /\ r.nsat.avail => r.nsat.stackLen = 0)
                   /\ ("o" \in inf.props /\ r.sat.avail => r.sat.stackLen = 1)
                   /\ ("o" \in inf.props /\ r.nsat.avail => r.nsat.stackLen = 1)
                   /\ ("n" \in inf.props /\ r.sat.avail => (r.sat.stackLen >= 1 /\ r.sat.topNZ))
                   /\ ("n" \in inf.props /\ r.nsat.avail => r.nsat.stackLen >= 1)
                   /\ ("d" \in inf.props => (r.nsat.avail /\ ~r.nsat.hasSig /\ (~r.nsat.mal => ~r.nsat.nonCanon)))
                   /\ ("f" \in inf.props /\ r.nsat.avail => r.nsat.hasSig)
                   /\ ("s" \in inf.props /\ r.sat.avail => r.sat.hasSig)
                   /\ (HasAll(inf, {"m", "e"}) => (r.nsat.avail /\ ~r.nsat.mal))
                   /\ ("m" \in inf.props /\ r.sat.avail => ~r.sat.mal)
                   /\ (r.sat.avail /\ ~r.sat.mal => ~r.sat.nonCanon)
           /\ (satObs.nonMalAvail =>
               /\ satObs.malAvail
               /\ satObs.nmStackLen <= obs.stackSize
               /\ satObs.nmWitSize <= obs.witSize
               /\ ProduceInput(nodes, rootIdx, ctx, availKeys, availHashes, availLocks).sat.hasSig
               /\ ~ProduceInput(nodes, rootIdx, ctx, availKeys, availHashes, availLocks).sat.mal)
           /\ (obs.isSane => ((satObs.nonMalAvail <=> satObs.malAvail) /\ (satObs.nonMalAvail <=> satObs.policySat)))

ThreshDpCubicBound ==
    (parseOk /\ satDone /\ nodes[Len(nodes)].frag = "THRESH" /\ (Mode /= "thresh_dp" \/ satObs.tapSignRun)) =>
        LET nd == nodes[Len(nodes)]
            n == Len(nd.subs)
            k == nd.k
            dp == ThreshDPMetrics(nodes, Len(nodes), ctx, availKeys, availHashes, availLocks)
        IN /\ dp.maxW <= k + 1
           /\ dp.copies <= ((2 * k + 1) * n * (n + 1)) \div 2

TapSignRequiresSane ==
    (parseOk /\ satDone /\ ctx = "TAPSCRIPT" /\ satObs.tapSignRun) => obs.isSane

WNoSaneP2WSH == ~(ctx = "P2WSH" /\ satDone /\ obs.isSane /\ satObs.nonMalAvail)
WNoSaneTap == ~(ctx = "TAPSCRIPT" /\ satDone /\ obs.isSane /\ satObs.nonMalAvail)
WNoTLMixFail == ~(parseOk /\ checked /\ obs.isValidTop /\ ~obs.tlMixOk)
WNoDupKeyFail == ~(parseOk /\ checked /\ obs.isValidTop /\ ~obs.noDupKey)
WNoMalNotNonMal == ~(parseOk /\ satDone /\ satObs.malAvail /\ ~satObs.nonMalAvail)
WNoOpsLimitDiff == ~(parseOk /\ checked /\ ctx = "P2WSH" /\ obs.isValidTop /\ ~obs.opsOk)
WNoTapExecFail == ~(parseOk /\ checked /\ ctx = "TAPSCRIPT" /\ obs.isValidTop /\ obs.stackSize <= 1000 /\ ~obs.stackOk)

====
