---- MODULE IndexPruneLink ----
EXTENDS IndexPrune

LinkStartupInit == TRUE /\ StartupInit
LinkSyncBFI == TRUE /\ SyncBFI
LinkSyncCSI == TRUE /\ SyncCSI
LinkSyncTXI == TRUE /\ SyncTXI
LinkSyncTSI == TRUE /\ SyncTSI
LinkConnect1 == TRUE /\ ConnectBlock(1)
LinkConnect2 == TRUE /\ ConnectBlock(2)
LinkConnect3 == TRUE /\ ConnectBlock(3)
LinkConnect4 == TRUE /\ ConnectBlock(4)
LinkFlushChainstate == TRUE /\ FlushChainstate
LinkVsDispatch == TRUE /\ VsDispatch
LinkManualPrune == TRUE /\ ManualPrune
LinkRestart == TRUE /\ Restart

LinkNext ==
    \/ LinkStartupInit
    \/ LinkSyncBFI
    \/ LinkSyncCSI
    \/ LinkSyncTXI
    \/ LinkSyncTSI
    \/ LinkConnect1
    \/ LinkConnect2
    \/ LinkConnect3
    \/ LinkConnect4
    \/ LinkFlushChainstate
    \/ LinkVsDispatch
    \/ LinkManualPrune
    \/ LinkRestart

InitSyncedReady ==
    /\ started
    /\ (bfiEnabled => (bfiSynced \/ bfiInitFailed))
    /\ (csiEnabled => csiSynced)
    /\ (txiEnabled => txiSynced)
    /\ (tsiEnabled => tsiSynced)

ReorgSyncBFI == ~bfiSynced /\ SyncBFI
ReorgSyncCSI == bfiSynced /\ ~csiSynced /\ SyncCSI
ReorgSyncTXI == bfiSynced /\ csiSynced /\ ~txiSynced /\ SyncTXI
ReorgSyncTSI == bfiSynced /\ csiSynced /\ txiSynced /\ ~tsiSynced /\ SyncTSI
ReorgConnect1 == InitSyncedReady /\ ConnectBlock(1)
ReorgConnect2 == InitSyncedReady /\ ConnectBlock(2)
ReorgConnect3 == InitSyncedReady /\ ConnectBlock(3)
ReorgConnect4 == InitSyncedReady /\ ConnectBlock(4)
ReorgFlushChainstate == InitSyncedReady /\ FlushChainstate
ReorgVsDispatch == InitSyncedReady /\ VsDispatch
ReorgManualPrune == InitSyncedReady /\ ManualPrune
ReorgRestart == InitSyncedReady /\ Restart

LinkReorgNext ==
    \/ LinkStartupInit
    \/ ReorgSyncBFI
    \/ ReorgSyncCSI
    \/ ReorgSyncTXI
    \/ ReorgSyncTSI
    \/ ReorgConnect1
    \/ ReorgConnect2
    \/ ReorgConnect3
    \/ ReorgConnect4
    \/ ReorgFlushChainstate
    \/ ReorgVsDispatch
    \/ ReorgManualPrune
    \/ ReorgRestart

LinkSpec == Init /\ [][LinkNext]_vars
LinkReorgSpec == Init /\ [][LinkReorgNext]_vars

====
