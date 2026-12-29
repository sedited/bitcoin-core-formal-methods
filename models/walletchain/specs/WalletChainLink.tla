---- MODULE WalletChainLink ----
EXTENDS WalletChain

VARIABLES act, obs

linkVars == <<vars, act, obs>>

LinkObs(st) == [tb |-> TrustedBal(st), ub |-> UntrustedBal(st)]

LinkInit ==
    /\ Init
    /\ act = <<"init">>
    /\ obs = LinkObs(wTxState)

LinkNext ==
    /\ (
        \/ \E t \in TXS :
            \/ (AddMempool(t) /\ act' = <<"AddMempool", t>>)
            \/ (EvictMempool(t) /\ act' = <<"EvictMempool", t>>)
        \/ \E b \in NON_GEN :
            \/ (ProcessBlock(b) /\ act' = <<"ProcessBlock", b>>)
            \/ (InvalidateBlock(b) /\ act' = <<"InvalidateBlock", b>>)
            \/ (ReconsiderBlock(b) /\ act' = <<"ReconsiderBlock", b>>)
        \/ (FlushChainState /\ act' = <<"FlushChainState">>)
        \/ (StepSignal /\ act' = <<"StepSignal">>)
        \/ (SyncWallet /\ act' = <<"SyncWallet">>)
        \/ (BlockUntilSynced /\ act' = <<"BlockUntilSynced">>)
        \/ (ReloadWallet /\ act' = <<"ReloadWallet">>)
       )
    /\ obs' = LinkObs(wTxState')

LinkSpec == LinkInit /\ [][LinkNext]_linkVars

LinkTypeOK ==
    /\ TypeOK
    /\ act \in {<<"init">>, <<"FlushChainState">>, <<"StepSignal">>, <<"SyncWallet">>, <<"BlockUntilSynced">>, <<"ReloadWallet">>}
               \cup {<<"AddMempool", t>> : t \in TXS}
               \cup {<<"EvictMempool", t>> : t \in TXS}
               \cup {<<"ProcessBlock", b>> : b \in NON_GEN}
               \cup {<<"InvalidateBlock", b>> : b \in NON_GEN}
               \cup {<<"ReconsiderBlock", b>> : b \in NON_GEN}
    /\ obs = LinkObs(wTxState)

====
