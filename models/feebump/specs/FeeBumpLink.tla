---- MODULE FeeBumpLink ----
EXTENDS FeeBump

VARIABLES act, obs

linkVars == <<vars, act, obs>>

MakeObs(cOk, cmOk) == [
    tb |-> TrustedBalSat,
    ub |-> UntrustedBalSat,
    canBump |-> CanBeBumped,
    createOk |-> cOk,
    commitOk |-> cmOk,
    ltOk |-> (bumpStage = "none" \/ (bumpLocktime >= BASE_HEIGHT /\ bumpLocktime <= CurHeight)),
    mmNeed |-> (OrigMode = "cpfp" /\ ~mmReady /\ TX_PARENT \in mmRem /\ MM!AbsNeedsBump(TX_PARENT, mmInBlock))
]

LinkInit ==
    /\ Init
    /\ act = <<"init">>
    /\ obs = MakeObs(TRUE, TRUE)

LinkNext ==
    \/ \E r \in RateSet :
        \/ (CreateBump(r) /\ act' = <<"CreateBump", r>> /\ obs' = MakeObs(TRUE, TRUE)')
        \/ (CreateBumpRejected(r) /\ act' = <<"CreateBump", r>> /\ obs' = MakeObs(FALSE, TRUE)')
    \/ (SignBump /\ act' = <<"SignBump">> /\ obs' = MakeObs(TRUE, TRUE)')
    \/ (CommitBump /\ act' = <<"CommitBump">> /\ obs' = MakeObs(TRUE, TRUE)')
    \/ (CommitBumpRejected /\ act' = <<"CommitBump">> /\ obs' = MakeObs(TRUE, FALSE)')
    \/ (PrioritiseOrig /\ act' = <<"PrioritiseOrig">> /\ obs' = MakeObs(TRUE, TRUE)')
    \/ (PrioritiseParent /\ act' = <<"PrioritiseParent">> /\ obs' = MakeObs(TRUE, TRUE)')
    \/ (AddDesc /\ act' = <<"AddDesc">> /\ obs' = MakeObs(TRUE, TRUE)')
    \/ (EvictDesc /\ act' = <<"EvictDesc">> /\ obs' = MakeObs(TRUE, TRUE)')
    \/ (EvictOrig /\ act' = <<"EvictOrig">> /\ obs' = MakeObs(TRUE, TRUE)')
    \/ (MineBlock1 /\ act' = <<"MineBlock1">> /\ obs' = MakeObs(TRUE, TRUE)')
    \/ (InvalidateBlock1 /\ act' = <<"InvalidateBlock1">> /\ obs' = MakeObs(TRUE, TRUE)')
    \/ (ReconsiderBlock1 /\ act' = <<"ReconsiderBlock1">> /\ obs' = MakeObs(TRUE, TRUE)')
    \/ (AbandonBump /\ act' = <<"AbandonBump">> /\ obs' = MakeObs(TRUE, TRUE)')
    \/ (ReloadWallet /\ act' = <<"ReloadWallet">> /\ obs' = MakeObs(TRUE, TRUE)')

LinkSpec == LinkInit /\ [][LinkNext]_linkVars

LinkTypeOK ==
    /\ TypeOK
    /\ act \in {<<"init">>, <<"SignBump">>, <<"CommitBump">>, <<"PrioritiseOrig">>,
                <<"PrioritiseParent">>, <<"AddDesc">>, <<"EvictDesc">>, <<"EvictOrig">>,
                <<"MineBlock1">>, <<"InvalidateBlock1">>, <<"ReconsiderBlock1">>,
                <<"AbandonBump">>, <<"ReloadWallet">>}
               \cup {<<"CreateBump", r>> : r \in RateSet}
    /\ obs \in [
        tb : Nat,
        ub : Nat,
        canBump : BOOLEAN,
        createOk : BOOLEAN,
        commitOk : BOOLEAN,
        ltOk : BOOLEAN,
        mmNeed : BOOLEAN
       ]

====
