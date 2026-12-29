import os
import re
import sys

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'tools', 'check'))
import cfgmeta

D = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'specs', '')
CFGS = {
    'txid_reject_core': ('TxDownloadLink', 'SPECIFICATION LinkSpec\nCONSTANTS\n    Scenario = "malleate"\n    HWtxidRelay = FALSE\n    PrefH = FALSE\n    PrefA = TRUE\n    MaxT = 2\n    Interval = 30\n    Slots = 3\n    AdvBudget = 2\n    AdvUnbounded = FALSE\n    WtxidOrphanQueryOn = TRUE\n    NoWitnessTxidRejectOn = FALSE\n    KeepCompletedOn = TRUE\n    MarkKeptOn = TRUE\n    LateAnnouncerOn = FALSE\n    EvictOn = FALSE\n    EvictMovesOn = TRUE\n    ReqExclusiveOn = TRUE\n    MaxBlocks = 0\n    BlockMarkOn = TRUE\n    ValidityOn = TRUE\n    HFirst = {"tT", "wT"}\nINVARIANTS\n    WRejectThenAnn\nCHECK_DEADLOCK FALSE\n'),
    'orphan_forget_completed': ('TxDownloadLink', 'SPECIFICATION LinkSpec\nCONSTANTS\n    Scenario = "orphan"\n    HWtxidRelay = TRUE\n    PrefH = FALSE\n    PrefA = TRUE\n    MaxT = 1\n    Interval = 30\n    Slots = 2\n    AdvBudget = 1\n    AdvUnbounded = FALSE\n    WtxidOrphanQueryOn = TRUE\n    NoWitnessTxidRejectOn = TRUE\n    KeepCompletedOn = FALSE\n    MarkKeptOn = TRUE\n    LateAnnouncerOn = FALSE\n    EvictOn = FALSE\n    EvictMovesOn = TRUE\n    ReqExclusiveOn = TRUE\n    MaxBlocks = 0\n    BlockMarkOn = TRUE\n    ValidityOn = TRUE\n    HFirst = {"tP", "wC"}\nINVARIANTS\n    WNotFoundShared\nCHECK_DEADLOCK FALSE\n'),
    'cpfp_parent_core': ('TxDownloadLink', 'SPECIFICATION LinkSpec\nCONSTANTS\n    Scenario = "cpfp"\n    HWtxidRelay = TRUE\n    PrefH = FALSE\n    PrefA = TRUE\n    MaxT = 1\n    Interval = 30\n    Slots = 2\n    AdvBudget = 1\n    AdvUnbounded = FALSE\n    WtxidOrphanQueryOn = TRUE\n    NoWitnessTxidRejectOn = TRUE\n    KeepCompletedOn = TRUE\n    MarkKeptOn = TRUE\n    LateAnnouncerOn = FALSE\n    EvictOn = FALSE\n    EvictMovesOn = TRUE\n    ReqExclusiveOn = TRUE\n    MaxBlocks = 0\n    BlockMarkOn = TRUE\n    ValidityOn = TRUE\n    HFirst = {"tP", "wC"}\nINVARIANTS\n    WParentIn\nCHECK_DEADLOCK FALSE\n'),
    'cpfp_reconsidered_core': ('TxDownloadLink', 'SPECIFICATION LinkSpec\nCONSTANTS\n    Scenario = "cpfp"\n    HWtxidRelay = TRUE\n    PrefH = FALSE\n    PrefA = TRUE\n    MaxT = 1\n    Interval = 30\n    Slots = 2\n    AdvBudget = 1\n    AdvUnbounded = FALSE\n    WtxidOrphanQueryOn = TRUE\n    NoWitnessTxidRejectOn = TRUE\n    KeepCompletedOn = TRUE\n    MarkKeptOn = TRUE\n    LateAnnouncerOn = FALSE\n    EvictOn = FALSE\n    EvictMovesOn = TRUE\n    ReqExclusiveOn = TRUE\n    MaxBlocks = 0\n    BlockMarkOn = TRUE\n    ValidityOn = TRUE\n    HFirst = {"tP", "wC"}\nINVARIANTS\n    WRecon\nCHECK_DEADLOCK FALSE\n'),
    'cpfp_txid_parent': ('TxDownloadLink', 'SPECIFICATION LinkSpec\nCONSTANTS\n    Scenario = "cpfp"\n    HWtxidRelay = FALSE\n    PrefH = FALSE\n    PrefA = TRUE\n    MaxT = 1\n    Interval = 30\n    Slots = 2\n    AdvBudget = 1\n    AdvUnbounded = FALSE\n    WtxidOrphanQueryOn = TRUE\n    NoWitnessTxidRejectOn = TRUE\n    KeepCompletedOn = TRUE\n    MarkKeptOn = TRUE\n    LateAnnouncerOn = FALSE\n    EvictOn = FALSE\n    EvictMovesOn = TRUE\n    ReqExclusiveOn = TRUE\n    MaxBlocks = 0\n    BlockMarkOn = TRUE\n    ValidityOn = TRUE\n    HFirst = {"tP", "wC"}\nINVARIANTS\n    WParentIn\nCHECK_DEADLOCK FALSE\n'),
    'malleate_disconnect_core': ('TxDownloadLink', 'SPECIFICATION LinkSpec\nCONSTANTS\n    Scenario = "malleate"\n    HWtxidRelay = TRUE\n    PrefH = FALSE\n    PrefA = TRUE\n    MaxT = 2\n    Interval = 30\n    Slots = 3\n    AdvBudget = 2\n    AdvUnbounded = FALSE\n    WtxidOrphanQueryOn = TRUE\n    NoWitnessTxidRejectOn = TRUE\n    KeepCompletedOn = TRUE\n    MarkKeptOn = TRUE\n    LateAnnouncerOn = FALSE\n    EvictOn = FALSE\n    EvictMovesOn = TRUE\n    ReqExclusiveOn = TRUE\n    MaxBlocks = 0\n    BlockMarkOn = TRUE\n    ValidityOn = TRUE\n    HFirst = {"tT", "wT"}\nINVARIANTS\n    WDisconnected\nCHECK_DEADLOCK FALSE\n'),
    'malleate_rejected_core': ('TxDownloadLink', 'SPECIFICATION LinkSpec\nCONSTANTS\n    Scenario = "malleate"\n    HWtxidRelay = TRUE\n    PrefH = FALSE\n    PrefA = TRUE\n    MaxT = 2\n    Interval = 30\n    Slots = 3\n    AdvBudget = 2\n    AdvUnbounded = FALSE\n    WtxidOrphanQueryOn = TRUE\n    NoWitnessTxidRejectOn = TRUE\n    KeepCompletedOn = TRUE\n    MarkKeptOn = TRUE\n    LateAnnouncerOn = FALSE\n    EvictOn = FALSE\n    EvictMovesOn = TRUE\n    ReqExclusiveOn = TRUE\n    MaxBlocks = 0\n    BlockMarkOn = TRUE\n    ValidityOn = TRUE\n    HFirst = {"tT", "wT"}\nINVARIANTS\n    WRejected\nCHECK_DEADLOCK FALSE\n'),
    'malleate_target_core': ('TxDownloadLink', 'SPECIFICATION LinkSpec\nCONSTANTS\n    Scenario = "malleate"\n    HWtxidRelay = TRUE\n    PrefH = FALSE\n    PrefA = TRUE\n    MaxT = 2\n    Interval = 30\n    Slots = 3\n    AdvBudget = 2\n    AdvUnbounded = FALSE\n    WtxidOrphanQueryOn = TRUE\n    NoWitnessTxidRejectOn = TRUE\n    KeepCompletedOn = TRUE\n    MarkKeptOn = TRUE\n    LateAnnouncerOn = FALSE\n    EvictOn = FALSE\n    EvictMovesOn = TRUE\n    ReqExclusiveOn = TRUE\n    MaxBlocks = 0\n    BlockMarkOn = TRUE\n    ValidityOn = TRUE\n    HFirst = {"tT", "wT"}\nINVARIANTS\n    WTargetIn\nCHECK_DEADLOCK FALSE\n'),
    'malleate_reject_announce': ('TxDownloadLink', 'SPECIFICATION LinkSpec\nCONSTANTS\n    Scenario = "malleate"\n    HWtxidRelay = FALSE\n    PrefH = FALSE\n    PrefA = TRUE\n    MaxT = 2\n    Interval = 30\n    Slots = 3\n    AdvBudget = 2\n    AdvUnbounded = FALSE\n    WtxidOrphanQueryOn = TRUE\n    NoWitnessTxidRejectOn = TRUE\n    KeepCompletedOn = TRUE\n    MarkKeptOn = TRUE\n    LateAnnouncerOn = FALSE\n    EvictOn = FALSE\n    EvictMovesOn = TRUE\n    ReqExclusiveOn = TRUE\n    MaxBlocks = 0\n    BlockMarkOn = TRUE\n    ValidityOn = TRUE\n    HFirst = {"tT", "wT"}\nINVARIANTS\n    WRejectThenAnn\nCHECK_DEADLOCK FALSE\n'),
    'malleate_txid_target': ('TxDownloadLink', 'SPECIFICATION LinkSpec\nCONSTANTS\n    Scenario = "malleate"\n    HWtxidRelay = FALSE\n    PrefH = FALSE\n    PrefA = TRUE\n    MaxT = 2\n    Interval = 30\n    Slots = 3\n    AdvBudget = 2\n    AdvUnbounded = FALSE\n    WtxidOrphanQueryOn = TRUE\n    NoWitnessTxidRejectOn = TRUE\n    KeepCompletedOn = TRUE\n    MarkKeptOn = TRUE\n    LateAnnouncerOn = FALSE\n    EvictOn = FALSE\n    EvictMovesOn = TRUE\n    ReqExclusiveOn = TRUE\n    MaxBlocks = 0\n    BlockMarkOn = TRUE\n    ValidityOn = TRUE\n    HFirst = {"tT", "wT"}\nINVARIANTS\n    WTargetIn\nCHECK_DEADLOCK FALSE\n'),
    'orphan_mark_lost': ('TxDownloadLink', 'SPECIFICATION LinkSpec\nCONSTANTS\n    Scenario = "orphan"\n    HWtxidRelay = TRUE\n    PrefH = FALSE\n    PrefA = TRUE\n    MaxT = 2\n    Interval = 30\n    Slots = 3\n    AdvBudget = 2\n    AdvUnbounded = FALSE\n    WtxidOrphanQueryOn = TRUE\n    NoWitnessTxidRejectOn = TRUE\n    KeepCompletedOn = TRUE\n    MarkKeptOn = FALSE\n    LateAnnouncerOn = FALSE\n    EvictOn = FALSE\n    EvictMovesOn = TRUE\n    ReqExclusiveOn = TRUE\n    MaxBlocks = 0\n    BlockMarkOn = TRUE\n    ValidityOn = TRUE\n    HFirst = {"tP", "wC"}\nINVARIANTS\n    WLostMark\nCHECK_DEADLOCK FALSE\n'),
    'marked_shared_core': ('TxDownloadLink', 'SPECIFICATION LinkSpec\nCONSTANTS\n    Scenario = "orphan"\n    HWtxidRelay = TRUE\n    PrefH = FALSE\n    PrefA = TRUE\n    MaxT = 1\n    Interval = 30\n    Slots = 2\n    AdvBudget = 1\n    AdvUnbounded = FALSE\n    WtxidOrphanQueryOn = TRUE\n    NoWitnessTxidRejectOn = TRUE\n    KeepCompletedOn = TRUE\n    MarkKeptOn = TRUE\n    LateAnnouncerOn = FALSE\n    EvictOn = FALSE\n    EvictMovesOn = TRUE\n    ReqExclusiveOn = TRUE\n    MaxBlocks = 0\n    BlockMarkOn = TRUE\n    ValidityOn = TRUE\n    HFirst = {"tP", "wC"}\nINVARIANTS\n    WMarkedShared\nCHECK_DEADLOCK FALSE\n'),
    'orphan_notfound_shared': ('TxDownloadLink', 'SPECIFICATION LinkSpec\nCONSTANTS\n    Scenario = "orphan"\n    HWtxidRelay = TRUE\n    PrefH = FALSE\n    PrefA = TRUE\n    MaxT = 1\n    Interval = 30\n    Slots = 2\n    AdvBudget = 1\n    AdvUnbounded = FALSE\n    WtxidOrphanQueryOn = TRUE\n    NoWitnessTxidRejectOn = TRUE\n    KeepCompletedOn = TRUE\n    MarkKeptOn = TRUE\n    LateAnnouncerOn = FALSE\n    EvictOn = FALSE\n    EvictMovesOn = TRUE\n    ReqExclusiveOn = TRUE\n    MaxBlocks = 0\n    BlockMarkOn = TRUE\n    ValidityOn = TRUE\n    HFirst = {"tP", "wC"}\nINVARIANTS\n    WNotFoundShared\nCHECK_DEADLOCK FALSE\n'),
    'orphan_recon_accepted': ('TxDownloadLink', 'SPECIFICATION LinkSpec\nCONSTANTS\n    Scenario = "orphan"\n    HWtxidRelay = TRUE\n    PrefH = FALSE\n    PrefA = TRUE\n    MaxT = 1\n    Interval = 30\n    Slots = 2\n    AdvBudget = 1\n    AdvUnbounded = FALSE\n    WtxidOrphanQueryOn = TRUE\n    NoWitnessTxidRejectOn = TRUE\n    KeepCompletedOn = TRUE\n    MarkKeptOn = TRUE\n    LateAnnouncerOn = FALSE\n    EvictOn = FALSE\n    EvictMovesOn = TRUE\n    ReqExclusiveOn = TRUE\n    MaxBlocks = 0\n    BlockMarkOn = TRUE\n    ValidityOn = TRUE\n    HFirst = {"tP", "wC"}\nINVARIANTS\n    WReconAccepted\nCHECK_DEADLOCK FALSE\n'),
    'orphan_shared_core': ('TxDownloadLink', 'SPECIFICATION LinkSpec\nCONSTANTS\n    Scenario = "orphan"\n    HWtxidRelay = TRUE\n    PrefH = FALSE\n    PrefA = TRUE\n    MaxT = 1\n    Interval = 30\n    Slots = 2\n    AdvBudget = 1\n    AdvUnbounded = FALSE\n    WtxidOrphanQueryOn = TRUE\n    NoWitnessTxidRejectOn = TRUE\n    KeepCompletedOn = TRUE\n    MarkKeptOn = TRUE\n    LateAnnouncerOn = FALSE\n    EvictOn = FALSE\n    EvictMovesOn = TRUE\n    ReqExclusiveOn = TRUE\n    MaxBlocks = 0\n    BlockMarkOn = TRUE\n    ValidityOn = TRUE\n    HFirst = {"tP", "wC"}\nINVARIANTS\n    WSharedOrphan\nCHECK_DEADLOCK FALSE\n'),
    'orphan_target_core': ('TxDownloadLink', 'SPECIFICATION LinkSpec\nCONSTANTS\n    Scenario = "orphan"\n    HWtxidRelay = TRUE\n    PrefH = FALSE\n    PrefA = TRUE\n    MaxT = 1\n    Interval = 30\n    Slots = 2\n    AdvBudget = 1\n    AdvUnbounded = FALSE\n    WtxidOrphanQueryOn = TRUE\n    NoWitnessTxidRejectOn = TRUE\n    KeepCompletedOn = TRUE\n    MarkKeptOn = TRUE\n    LateAnnouncerOn = FALSE\n    EvictOn = FALSE\n    EvictMovesOn = TRUE\n    ReqExclusiveOn = TRUE\n    MaxBlocks = 0\n    BlockMarkOn = TRUE\n    ValidityOn = TRUE\n    HFirst = {"tP", "wC"}\nINVARIANTS\n    WTargetIn\nCHECK_DEADLOCK FALSE\n'),
    'txid_mark_lost': ('TxDownloadLink', 'SPECIFICATION LinkSpec\nCONSTANTS\n    Scenario = "orphan"\n    HWtxidRelay = FALSE\n    PrefH = FALSE\n    PrefA = TRUE\n    MaxT = 2\n    Interval = 30\n    Slots = 3\n    AdvBudget = 2\n    AdvUnbounded = FALSE\n    WtxidOrphanQueryOn = TRUE\n    NoWitnessTxidRejectOn = TRUE\n    KeepCompletedOn = TRUE\n    MarkKeptOn = FALSE\n    LateAnnouncerOn = FALSE\n    EvictOn = FALSE\n    EvictMovesOn = TRUE\n    ReqExclusiveOn = TRUE\n    MaxBlocks = 0\n    BlockMarkOn = TRUE\n    ValidityOn = TRUE\n    HFirst = {"tP", "wC"}\nINVARIANTS\n    WLostMark\nCHECK_DEADLOCK FALSE\n'),
    'orphan_txid_target': ('TxDownloadLink', 'SPECIFICATION LinkSpec\nCONSTANTS\n    Scenario = "orphan"\n    HWtxidRelay = FALSE\n    PrefH = FALSE\n    PrefA = TRUE\n    MaxT = 1\n    Interval = 30\n    Slots = 2\n    AdvBudget = 1\n    AdvUnbounded = FALSE\n    WtxidOrphanQueryOn = TRUE\n    NoWitnessTxidRejectOn = TRUE\n    KeepCompletedOn = TRUE\n    MarkKeptOn = TRUE\n    LateAnnouncerOn = FALSE\n    EvictOn = FALSE\n    EvictMovesOn = TRUE\n    ReqExclusiveOn = TRUE\n    MaxBlocks = 0\n    BlockMarkOn = TRUE\n    ValidityOn = TRUE\n    HFirst = {"tP", "wC"}\nINVARIANTS\n    WTargetIn\nCHECK_DEADLOCK FALSE\n'),
    'cpfp': ('TxDownload', 'SPECIFICATION Spec\nCONSTANTS\n    Scenario = "cpfp"\n    HWtxidRelay = TRUE\n    PrefH = FALSE\n    PrefA = TRUE\n    MaxT = 2\n    Interval = 2\n    Slots = 2\n    AdvBudget = 2\n    AdvUnbounded = FALSE\n    WtxidOrphanQueryOn = TRUE\n    NoWitnessTxidRejectOn = TRUE\n    KeepCompletedOn = TRUE\n    MarkKeptOn = TRUE\n    LateAnnouncerOn = FALSE\n    EvictOn = FALSE\n    EvictMovesOn = TRUE\n    ReqExclusiveOn = TRUE\n    MaxBlocks = 0\n    BlockMarkOn = TRUE\n    ValidityOn = TRUE\nINVARIANTS\n    OneRequest\n    NoInvalid\n    NotStuck\nCHECK_DEADLOCK FALSE\n'),
    'cpfp_txid_stuck': ('TxDownload', 'SPECIFICATION Spec\nCONSTANTS\n    Scenario = "cpfp"\n    HWtxidRelay = FALSE\n    PrefH = FALSE\n    PrefA = TRUE\n    MaxT = 2\n    Interval = 2\n    Slots = 2\n    AdvBudget = 2\n    AdvUnbounded = FALSE\n    WtxidOrphanQueryOn = TRUE\n    NoWitnessTxidRejectOn = TRUE\n    KeepCompletedOn = TRUE\n    MarkKeptOn = TRUE\n    LateAnnouncerOn = FALSE\n    EvictOn = FALSE\n    EvictMovesOn = TRUE\n    ReqExclusiveOn = TRUE\n    MaxBlocks = 0\n    BlockMarkOn = TRUE\n    ValidityOn = TRUE\nINVARIANTS\n    OneRequest\n    NoInvalid\n    NotStuck\nCHECK_DEADLOCK FALSE\n'),
    'malleate_live': ('TxDownload', 'SPECIFICATION LiveSpec\nCONSTANTS\n    Scenario = "malleate"\n    HWtxidRelay = TRUE\n    PrefH = FALSE\n    PrefA = TRUE\n    MaxT = 1\n    Interval = 1\n    Slots = 1\n    AdvBudget = 1\n    AdvUnbounded = FALSE\n    WtxidOrphanQueryOn = TRUE\n    NoWitnessTxidRejectOn = TRUE\n    KeepCompletedOn = TRUE\n    MarkKeptOn = TRUE\n    LateAnnouncerOn = FALSE\n    EvictOn = FALSE\n    EvictMovesOn = TRUE\n    ReqExclusiveOn = TRUE\n    MaxBlocks = 0\n    BlockMarkOn = TRUE\n    ValidityOn = TRUE\nPROPERTIES\n    TargetAccepted\nCHECK_DEADLOCK FALSE\n'),
    'malleate_live_unbounded': ('TxDownload', 'SPECIFICATION LiveSpec\nCONSTANTS\n    Scenario = "malleate"\n    HWtxidRelay = TRUE\n    PrefH = FALSE\n    PrefA = TRUE\n    MaxT = 1\n    Interval = 1\n    Slots = 1\n    AdvBudget = 1\n    AdvUnbounded = TRUE\n    WtxidOrphanQueryOn = TRUE\n    NoWitnessTxidRejectOn = TRUE\n    KeepCompletedOn = TRUE\n    MarkKeptOn = TRUE\n    LateAnnouncerOn = FALSE\n    EvictOn = FALSE\n    EvictMovesOn = TRUE\n    ReqExclusiveOn = TRUE\n    MaxBlocks = 0\n    BlockMarkOn = TRUE\n    ValidityOn = TRUE\nPROPERTIES\n    TargetAccepted\nCHECK_DEADLOCK FALSE\n'),
    'malleate_live_forget': ('TxDownload', 'SPECIFICATION LiveSpec\nCONSTANTS\n    Scenario = "malleate"\n    HWtxidRelay = TRUE\n    PrefH = FALSE\n    PrefA = TRUE\n    MaxT = 1\n    Interval = 1\n    Slots = 1\n    AdvBudget = 1\n    AdvUnbounded = TRUE\n    WtxidOrphanQueryOn = TRUE\n    NoWitnessTxidRejectOn = TRUE\n    KeepCompletedOn = FALSE\n    MarkKeptOn = TRUE\n    LateAnnouncerOn = FALSE\n    EvictOn = FALSE\n    EvictMovesOn = TRUE\n    ReqExclusiveOn = TRUE\n    MaxBlocks = 0\n    BlockMarkOn = TRUE\n    ValidityOn = TRUE\nPROPERTIES\n    TargetAccepted\nCHECK_DEADLOCK FALSE\n'),
    'orphan_live_stuck': ('TxDownload', 'SPECIFICATION LiveSpec\nCONSTANTS\n    Scenario = "orphan"\n    HWtxidRelay = TRUE\n    PrefH = FALSE\n    PrefA = TRUE\n    MaxT = 1\n    Interval = 1\n    Slots = 1\n    AdvBudget = 1\n    AdvUnbounded = FALSE\n    WtxidOrphanQueryOn = TRUE\n    NoWitnessTxidRejectOn = TRUE\n    KeepCompletedOn = TRUE\n    MarkKeptOn = TRUE\n    LateAnnouncerOn = FALSE\n    EvictOn = FALSE\n    EvictMovesOn = TRUE\n    ReqExclusiveOn = TRUE\n    MaxBlocks = 0\n    BlockMarkOn = TRUE\n    ValidityOn = TRUE\nPROPERTIES\n    TargetAccepted\nCHECK_DEADLOCK FALSE\n'),
    'orphan_live_kept': ('TxDownload', 'SPECIFICATION LiveSpec\nCONSTANTS\n    Scenario = "orphan"\n    HWtxidRelay = TRUE\n    PrefH = FALSE\n    PrefA = TRUE\n    MaxT = 1\n    Interval = 1\n    Slots = 1\n    AdvBudget = 1\n    AdvUnbounded = FALSE\n    WtxidOrphanQueryOn = TRUE\n    NoWitnessTxidRejectOn = TRUE\n    KeepCompletedOn = TRUE\n    MarkKeptOn = TRUE\n    LateAnnouncerOn = TRUE\n    EvictOn = FALSE\n    EvictMovesOn = TRUE\n    ReqExclusiveOn = TRUE\n    MaxBlocks = 0\n    BlockMarkOn = TRUE\n    ValidityOn = TRUE\nPROPERTIES\n    TargetAccepted\nCHECK_DEADLOCK FALSE\n'),
    'malleate': ('TxDownload', 'SPECIFICATION Spec\nCONSTANTS\n    Scenario = "malleate"\n    HWtxidRelay = TRUE\n    PrefH = FALSE\n    PrefA = TRUE\n    MaxT = 2\n    Interval = 2\n    Slots = 2\n    AdvBudget = 2\n    AdvUnbounded = FALSE\n    WtxidOrphanQueryOn = TRUE\n    NoWitnessTxidRejectOn = TRUE\n    KeepCompletedOn = TRUE\n    MarkKeptOn = TRUE\n    LateAnnouncerOn = FALSE\n    EvictOn = FALSE\n    EvictMovesOn = TRUE\n    ReqExclusiveOn = TRUE\n    MaxBlocks = 0\n    BlockMarkOn = TRUE\n    ValidityOn = TRUE\nINVARIANTS\n    OneRequest\n    NoInvalid\n    NotStuck\nCHECK_DEADLOCK FALSE\n'),
    'malleate_nonexclusive': ('TxDownload', 'SPECIFICATION Spec\nCONSTANTS\n    Scenario = "malleate"\n    HWtxidRelay = TRUE\n    PrefH = FALSE\n    PrefA = TRUE\n    MaxT = 2\n    Interval = 2\n    Slots = 2\n    AdvBudget = 2\n    AdvUnbounded = FALSE\n    WtxidOrphanQueryOn = TRUE\n    NoWitnessTxidRejectOn = TRUE\n    KeepCompletedOn = TRUE\n    MarkKeptOn = TRUE\n    LateAnnouncerOn = FALSE\n    EvictOn = FALSE\n    EvictMovesOn = TRUE\n    ReqExclusiveOn = FALSE\n    MaxBlocks = 0\n    BlockMarkOn = TRUE\n    ValidityOn = TRUE\nINVARIANTS\n    OneRequest\nCHECK_DEADLOCK FALSE\n'),
    'malleate_no_validity': ('TxDownload', 'SPECIFICATION Spec\nCONSTANTS\n    Scenario = "malleate"\n    HWtxidRelay = TRUE\n    PrefH = FALSE\n    PrefA = TRUE\n    MaxT = 2\n    Interval = 2\n    Slots = 2\n    AdvBudget = 2\n    AdvUnbounded = FALSE\n    WtxidOrphanQueryOn = TRUE\n    NoWitnessTxidRejectOn = TRUE\n    KeepCompletedOn = TRUE\n    MarkKeptOn = TRUE\n    LateAnnouncerOn = FALSE\n    EvictOn = FALSE\n    EvictMovesOn = TRUE\n    ReqExclusiveOn = TRUE\n    MaxBlocks = 0\n    BlockMarkOn = TRUE\n    ValidityOn = FALSE\nINVARIANTS\n    NoInvalid\nCHECK_DEADLOCK FALSE\n'),
    'malleate_safety': ('TxDownload', 'SPECIFICATION Spec\nCONSTANTS\n    Scenario = "malleate"\n    HWtxidRelay = TRUE\n    PrefH = FALSE\n    PrefA = TRUE\n    MaxT = 2\n    Interval = 2\n    Slots = 2\n    AdvBudget = 2\n    AdvUnbounded = FALSE\n    WtxidOrphanQueryOn = TRUE\n    NoWitnessTxidRejectOn = TRUE\n    KeepCompletedOn = TRUE\n    MarkKeptOn = TRUE\n    LateAnnouncerOn = FALSE\n    EvictOn = FALSE\n    EvictMovesOn = TRUE\n    ReqExclusiveOn = TRUE\n    MaxBlocks = 0\n    BlockMarkOn = TRUE\n    ValidityOn = TRUE\nINVARIANTS\n    OneRequest\n    NoInvalid\nCHECK_DEADLOCK FALSE\n'),
    'malleate_txid': ('TxDownload', 'SPECIFICATION Spec\nCONSTANTS\n    Scenario = "malleate"\n    HWtxidRelay = FALSE\n    PrefH = FALSE\n    PrefA = TRUE\n    MaxT = 2\n    Interval = 2\n    Slots = 2\n    AdvBudget = 2\n    AdvUnbounded = FALSE\n    WtxidOrphanQueryOn = TRUE\n    NoWitnessTxidRejectOn = TRUE\n    KeepCompletedOn = TRUE\n    MarkKeptOn = TRUE\n    LateAnnouncerOn = FALSE\n    EvictOn = FALSE\n    EvictMovesOn = TRUE\n    ReqExclusiveOn = TRUE\n    MaxBlocks = 0\n    BlockMarkOn = TRUE\n    ValidityOn = TRUE\nINVARIANTS\n    OneRequest\n    NoInvalid\n    NotStuck\nCHECK_DEADLOCK FALSE\n'),
    'txid_reject': ('TxDownload', 'SPECIFICATION Spec\nCONSTANTS\n    Scenario = "malleate"\n    HWtxidRelay = FALSE\n    PrefH = FALSE\n    PrefA = TRUE\n    MaxT = 2\n    Interval = 2\n    Slots = 2\n    AdvBudget = 2\n    AdvUnbounded = FALSE\n    WtxidOrphanQueryOn = TRUE\n    NoWitnessTxidRejectOn = FALSE\n    KeepCompletedOn = TRUE\n    MarkKeptOn = TRUE\n    LateAnnouncerOn = FALSE\n    EvictOn = FALSE\n    EvictMovesOn = TRUE\n    ReqExclusiveOn = TRUE\n    MaxBlocks = 0\n    BlockMarkOn = TRUE\n    ValidityOn = TRUE\nINVARIANTS\n    OneRequest\n    NoInvalid\n    NotStuck\nCHECK_DEADLOCK FALSE\n'),
    'malleate_unbounded': ('TxDownload', 'SPECIFICATION Spec\nCONSTANTS\n    Scenario = "malleate"\n    HWtxidRelay = TRUE\n    PrefH = FALSE\n    PrefA = TRUE\n    MaxT = 2\n    Interval = 2\n    Slots = 2\n    AdvBudget = 2\n    AdvUnbounded = TRUE\n    WtxidOrphanQueryOn = TRUE\n    NoWitnessTxidRejectOn = TRUE\n    KeepCompletedOn = TRUE\n    MarkKeptOn = TRUE\n    LateAnnouncerOn = FALSE\n    EvictOn = FALSE\n    EvictMovesOn = TRUE\n    ReqExclusiveOn = TRUE\n    MaxBlocks = 0\n    BlockMarkOn = TRUE\n    ValidityOn = TRUE\nINVARIANTS\n    OneRequest\n    NoInvalid\n    NotStuck\nCHECK_DEADLOCK FALSE\n'),
    'malleate_forget_done': ('TxDownload', 'SPECIFICATION Spec\nCONSTANTS\n    Scenario = "malleate"\n    HWtxidRelay = TRUE\n    PrefH = FALSE\n    PrefA = TRUE\n    MaxT = 2\n    Interval = 2\n    Slots = 2\n    AdvBudget = 2\n    AdvUnbounded = TRUE\n    WtxidOrphanQueryOn = TRUE\n    NoWitnessTxidRejectOn = TRUE\n    KeepCompletedOn = FALSE\n    MarkKeptOn = TRUE\n    LateAnnouncerOn = FALSE\n    EvictOn = FALSE\n    EvictMovesOn = TRUE\n    ReqExclusiveOn = TRUE\n    MaxBlocks = 0\n    BlockMarkOn = TRUE\n    ValidityOn = TRUE\nINVARIANTS\n    OneRequest\n    NoInvalid\n    NotStuck\nCHECK_DEADLOCK FALSE\n'),
    'orphan_stuck': ('TxDownload', 'SPECIFICATION Spec\nCONSTANTS\n    Scenario = "orphan"\n    HWtxidRelay = TRUE\n    PrefH = FALSE\n    PrefA = TRUE\n    MaxT = 2\n    Interval = 2\n    Slots = 2\n    AdvBudget = 2\n    AdvUnbounded = FALSE\n    WtxidOrphanQueryOn = TRUE\n    NoWitnessTxidRejectOn = TRUE\n    KeepCompletedOn = TRUE\n    MarkKeptOn = TRUE\n    LateAnnouncerOn = FALSE\n    EvictOn = FALSE\n    EvictMovesOn = TRUE\n    ReqExclusiveOn = TRUE\n    MaxBlocks = 0\n    BlockMarkOn = TRUE\n    ValidityOn = TRUE\nINVARIANTS\n    OneRequest\n    NoInvalid\n    NotStuck\nCHECK_DEADLOCK FALSE\n'),
    'orphan_announcer_kept': ('TxDownload', 'SPECIFICATION Spec\nCONSTANTS\n    Scenario = "orphan"\n    HWtxidRelay = TRUE\n    PrefH = FALSE\n    PrefA = TRUE\n    MaxT = 2\n    Interval = 2\n    Slots = 2\n    AdvBudget = 2\n    AdvUnbounded = FALSE\n    WtxidOrphanQueryOn = TRUE\n    NoWitnessTxidRejectOn = TRUE\n    KeepCompletedOn = TRUE\n    MarkKeptOn = TRUE\n    LateAnnouncerOn = TRUE\n    EvictOn = FALSE\n    EvictMovesOn = TRUE\n    ReqExclusiveOn = TRUE\n    MaxBlocks = 0\n    BlockMarkOn = TRUE\n    ValidityOn = TRUE\nINVARIANTS\n    OneRequest\n    NoInvalid\n    NotStuck\nCHECK_DEADLOCK FALSE\n'),
    'orphan_mid_stuck': ('TxDownload', 'SPECIFICATION Spec\nCONSTANTS\n    Scenario = "orphan"\n    HWtxidRelay = TRUE\n    PrefH = FALSE\n    PrefA = TRUE\n    MaxT = 2\n    Interval = 2\n    Slots = 2\n    AdvBudget = 1\n    AdvUnbounded = FALSE\n    WtxidOrphanQueryOn = TRUE\n    NoWitnessTxidRejectOn = TRUE\n    KeepCompletedOn = TRUE\n    MarkKeptOn = TRUE\n    LateAnnouncerOn = FALSE\n    EvictOn = FALSE\n    EvictMovesOn = TRUE\n    ReqExclusiveOn = TRUE\n    MaxBlocks = 0\n    BlockMarkOn = TRUE\n    ValidityOn = TRUE\nINVARIANTS\n    OneRequest\n    NoInvalid\n    NotStuck\nCHECK_DEADLOCK FALSE\n'),
    'orphan_mid_kept': ('TxDownload', 'SPECIFICATION Spec\nCONSTANTS\n    Scenario = "orphan"\n    HWtxidRelay = TRUE\n    PrefH = FALSE\n    PrefA = TRUE\n    MaxT = 2\n    Interval = 2\n    Slots = 2\n    AdvBudget = 1\n    AdvUnbounded = FALSE\n    WtxidOrphanQueryOn = TRUE\n    NoWitnessTxidRejectOn = TRUE\n    KeepCompletedOn = TRUE\n    MarkKeptOn = TRUE\n    LateAnnouncerOn = TRUE\n    EvictOn = FALSE\n    EvictMovesOn = TRUE\n    ReqExclusiveOn = TRUE\n    MaxBlocks = 0\n    BlockMarkOn = TRUE\n    ValidityOn = TRUE\nINVARIANTS\n    OneRequest\n    NoInvalid\n    NotStuck\nCHECK_DEADLOCK FALSE\n'),
    'orphan_mid_moves': ('TxDownload', 'SPECIFICATION Spec\nCONSTANTS\n    Scenario = "orphan"\n    HWtxidRelay = TRUE\n    PrefH = FALSE\n    PrefA = TRUE\n    MaxT = 2\n    Interval = 2\n    Slots = 2\n    AdvBudget = 1\n    AdvUnbounded = FALSE\n    WtxidOrphanQueryOn = TRUE\n    NoWitnessTxidRejectOn = TRUE\n    KeepCompletedOn = TRUE\n    MarkKeptOn = TRUE\n    LateAnnouncerOn = TRUE\n    EvictOn = TRUE\n    EvictMovesOn = TRUE\n    ReqExclusiveOn = TRUE\n    MaxBlocks = 0\n    BlockMarkOn = TRUE\n    ValidityOn = TRUE\nINVARIANTS\n    OneRequest\n    NoInvalid\n    NotStuck\nCHECK_DEADLOCK FALSE\n'),
    'orphan_small_stuck': ('TxDownload', 'SPECIFICATION Spec\nCONSTANTS\n    Scenario = "orphan"\n    HWtxidRelay = TRUE\n    PrefH = FALSE\n    PrefA = TRUE\n    MaxT = 1\n    Interval = 1\n    Slots = 1\n    AdvBudget = 1\n    AdvUnbounded = FALSE\n    WtxidOrphanQueryOn = TRUE\n    NoWitnessTxidRejectOn = TRUE\n    KeepCompletedOn = TRUE\n    MarkKeptOn = TRUE\n    LateAnnouncerOn = FALSE\n    EvictOn = FALSE\n    EvictMovesOn = TRUE\n    ReqExclusiveOn = TRUE\n    MaxBlocks = 0\n    BlockMarkOn = TRUE\n    ValidityOn = TRUE\nINVARIANTS\n    OneRequest\n    NoInvalid\n    NotStuck\nCHECK_DEADLOCK FALSE\n'),
    'orphan_small_kept': ('TxDownload', 'SPECIFICATION Spec\nCONSTANTS\n    Scenario = "orphan"\n    HWtxidRelay = TRUE\n    PrefH = FALSE\n    PrefA = TRUE\n    MaxT = 1\n    Interval = 1\n    Slots = 1\n    AdvBudget = 1\n    AdvUnbounded = FALSE\n    WtxidOrphanQueryOn = TRUE\n    NoWitnessTxidRejectOn = TRUE\n    KeepCompletedOn = TRUE\n    MarkKeptOn = TRUE\n    LateAnnouncerOn = TRUE\n    EvictOn = FALSE\n    EvictMovesOn = TRUE\n    ReqExclusiveOn = TRUE\n    MaxBlocks = 0\n    BlockMarkOn = TRUE\n    ValidityOn = TRUE\nINVARIANTS\n    OneRequest\n    NoInvalid\n    NotStuck\nCHECK_DEADLOCK FALSE\n'),
    'orphan_small_unmoved': ('TxDownload', 'SPECIFICATION Spec\nCONSTANTS\n    Scenario = "orphan"\n    HWtxidRelay = TRUE\n    PrefH = FALSE\n    PrefA = TRUE\n    MaxT = 1\n    Interval = 1\n    Slots = 1\n    AdvBudget = 1\n    AdvUnbounded = FALSE\n    WtxidOrphanQueryOn = TRUE\n    NoWitnessTxidRejectOn = TRUE\n    KeepCompletedOn = TRUE\n    MarkKeptOn = TRUE\n    LateAnnouncerOn = TRUE\n    EvictOn = TRUE\n    EvictMovesOn = FALSE\n    ReqExclusiveOn = TRUE\n    MaxBlocks = 0\n    BlockMarkOn = TRUE\n    ValidityOn = TRUE\nINVARIANTS\n    OneRequest\n    NoInvalid\n    NotStuck\nCHECK_DEADLOCK FALSE\n'),
    'orphan_small_moves': ('TxDownload', 'SPECIFICATION Spec\nCONSTANTS\n    Scenario = "orphan"\n    HWtxidRelay = TRUE\n    PrefH = FALSE\n    PrefA = TRUE\n    MaxT = 1\n    Interval = 1\n    Slots = 1\n    AdvBudget = 1\n    AdvUnbounded = FALSE\n    WtxidOrphanQueryOn = TRUE\n    NoWitnessTxidRejectOn = TRUE\n    KeepCompletedOn = TRUE\n    MarkKeptOn = TRUE\n    LateAnnouncerOn = TRUE\n    EvictOn = TRUE\n    EvictMovesOn = TRUE\n    ReqExclusiveOn = TRUE\n    MaxBlocks = 0\n    BlockMarkOn = TRUE\n    ValidityOn = TRUE\nINVARIANTS\n    OneRequest\n    NoInvalid\n    NotStuck\nCHECK_DEADLOCK FALSE\n'),
    'orphan_small_unkept': ('TxDownload', 'SPECIFICATION Spec\nCONSTANTS\n    Scenario = "orphan"\n    HWtxidRelay = TRUE\n    PrefH = FALSE\n    PrefA = TRUE\n    MaxT = 1\n    Interval = 1\n    Slots = 1\n    AdvBudget = 1\n    AdvUnbounded = FALSE\n    WtxidOrphanQueryOn = TRUE\n    NoWitnessTxidRejectOn = TRUE\n    KeepCompletedOn = TRUE\n    MarkKeptOn = FALSE\n    LateAnnouncerOn = TRUE\n    EvictOn = FALSE\n    EvictMovesOn = TRUE\n    ReqExclusiveOn = TRUE\n    MaxBlocks = 0\n    BlockMarkOn = TRUE\n    ValidityOn = TRUE\nINVARIANTS\n    OneRequest\n    NoInvalid\n    NotStuck\nCHECK_DEADLOCK FALSE\n'),
    'orphan_txid_stuck': ('TxDownload', 'SPECIFICATION Spec\nCONSTANTS\n    Scenario = "orphan"\n    HWtxidRelay = FALSE\n    PrefH = FALSE\n    PrefA = TRUE\n    MaxT = 2\n    Interval = 2\n    Slots = 2\n    AdvBudget = 2\n    AdvUnbounded = FALSE\n    WtxidOrphanQueryOn = TRUE\n    NoWitnessTxidRejectOn = TRUE\n    KeepCompletedOn = TRUE\n    MarkKeptOn = TRUE\n    LateAnnouncerOn = FALSE\n    EvictOn = FALSE\n    EvictMovesOn = TRUE\n    ReqExclusiveOn = TRUE\n    MaxBlocks = 0\n    BlockMarkOn = TRUE\n    ValidityOn = TRUE\nINVARIANTS\n    OneRequest\n    NoInvalid\n    NotStuck\nCHECK_DEADLOCK FALSE\n'),
    'orphan_kept_query': ('TxDownload', 'SPECIFICATION Spec\nCONSTANTS\n    Scenario = "orphan"\n    HWtxidRelay = FALSE\n    PrefH = FALSE\n    PrefA = TRUE\n    MaxT = 2\n    Interval = 2\n    Slots = 2\n    AdvBudget = 2\n    AdvUnbounded = FALSE\n    WtxidOrphanQueryOn = FALSE\n    NoWitnessTxidRejectOn = TRUE\n    KeepCompletedOn = TRUE\n    MarkKeptOn = TRUE\n    LateAnnouncerOn = TRUE\n    EvictOn = FALSE\n    EvictMovesOn = TRUE\n    ReqExclusiveOn = TRUE\n    MaxBlocks = 0\n    BlockMarkOn = TRUE\n    ValidityOn = TRUE\nINVARIANTS\n    OneRequest\n    NoInvalid\n    NotStuck\nCHECK_DEADLOCK FALSE\n'),
    'orphan_txid_query': ('TxDownload', 'SPECIFICATION Spec\nCONSTANTS\n    Scenario = "orphan"\n    HWtxidRelay = FALSE\n    PrefH = FALSE\n    PrefA = TRUE\n    MaxT = 2\n    Interval = 2\n    Slots = 2\n    AdvBudget = 2\n    AdvUnbounded = FALSE\n    WtxidOrphanQueryOn = FALSE\n    NoWitnessTxidRejectOn = TRUE\n    KeepCompletedOn = TRUE\n    MarkKeptOn = TRUE\n    LateAnnouncerOn = FALSE\n    EvictOn = FALSE\n    EvictMovesOn = TRUE\n    ReqExclusiveOn = TRUE\n    MaxBlocks = 0\n    BlockMarkOn = TRUE\n    ValidityOn = TRUE\nINVARIANTS\n    OneRequest\n    NoInvalid\n    NotStuck\nCHECK_DEADLOCK FALSE\n'),
    'orphan_txid_small': ('TxDownload', 'SPECIFICATION Spec\nCONSTANTS\n    Scenario = "orphan"\n    HWtxidRelay = FALSE\n    PrefH = FALSE\n    PrefA = TRUE\n    MaxT = 1\n    Interval = 1\n    Slots = 1\n    AdvBudget = 1\n    AdvUnbounded = FALSE\n    WtxidOrphanQueryOn = TRUE\n    NoWitnessTxidRejectOn = TRUE\n    KeepCompletedOn = TRUE\n    MarkKeptOn = TRUE\n    LateAnnouncerOn = FALSE\n    EvictOn = FALSE\n    EvictMovesOn = TRUE\n    ReqExclusiveOn = TRUE\n    MaxBlocks = 0\n    BlockMarkOn = TRUE\n    ValidityOn = TRUE\nINVARIANTS\n    OneRequest\n    NoInvalid\n    NotStuck\nCHECK_DEADLOCK FALSE\n'),
    'orphan_txid_kept': ('TxDownload', 'SPECIFICATION Spec\nCONSTANTS\n    Scenario = "orphan"\n    HWtxidRelay = FALSE\n    PrefH = FALSE\n    PrefA = TRUE\n    MaxT = 1\n    Interval = 1\n    Slots = 1\n    AdvBudget = 1\n    AdvUnbounded = FALSE\n    WtxidOrphanQueryOn = TRUE\n    NoWitnessTxidRejectOn = TRUE\n    KeepCompletedOn = TRUE\n    MarkKeptOn = TRUE\n    LateAnnouncerOn = TRUE\n    EvictOn = FALSE\n    EvictMovesOn = TRUE\n    ReqExclusiveOn = TRUE\n    MaxBlocks = 0\n    BlockMarkOn = TRUE\n    ValidityOn = TRUE\nINVARIANTS\n    OneRequest\n    NoInvalid\n    NotStuck\nCHECK_DEADLOCK FALSE\n'),
    'orphan_txid_unkept': ('TxDownload', 'SPECIFICATION Spec\nCONSTANTS\n    Scenario = "orphan"\n    HWtxidRelay = FALSE\n    PrefH = FALSE\n    PrefA = TRUE\n    MaxT = 1\n    Interval = 1\n    Slots = 1\n    AdvBudget = 1\n    AdvUnbounded = FALSE\n    WtxidOrphanQueryOn = TRUE\n    NoWitnessTxidRejectOn = TRUE\n    KeepCompletedOn = TRUE\n    MarkKeptOn = FALSE\n    LateAnnouncerOn = TRUE\n    EvictOn = FALSE\n    EvictMovesOn = TRUE\n    ReqExclusiveOn = TRUE\n    MaxBlocks = 0\n    BlockMarkOn = TRUE\n    ValidityOn = TRUE\nINVARIANTS\n    OneRequest\n    NoInvalid\n    NotStuck\nCHECK_DEADLOCK FALSE\n'),
    'orphan_small_query': ('TxDownload', 'SPECIFICATION Spec\nCONSTANTS\n    Scenario = "orphan"\n    HWtxidRelay = FALSE\n    PrefH = FALSE\n    PrefA = TRUE\n    MaxT = 1\n    Interval = 1\n    Slots = 1\n    AdvBudget = 1\n    AdvUnbounded = FALSE\n    WtxidOrphanQueryOn = FALSE\n    NoWitnessTxidRejectOn = TRUE\n    KeepCompletedOn = TRUE\n    MarkKeptOn = TRUE\n    LateAnnouncerOn = FALSE\n    EvictOn = FALSE\n    EvictMovesOn = TRUE\n    ReqExclusiveOn = TRUE\n    MaxBlocks = 0\n    BlockMarkOn = TRUE\n    ValidityOn = TRUE\nINVARIANTS\n    OneRequest\n    NoInvalid\n    NotStuck\nCHECK_DEADLOCK FALSE\n'),
    'cpfp_parent': ('TxDownload', 'SPECIFICATION Spec\nCONSTANTS\n    Scenario = "cpfp"\n    HWtxidRelay = TRUE\n    PrefH = FALSE\n    PrefA = TRUE\n    MaxT = 1\n    Interval = 1\n    Slots = 1\n    AdvBudget = 1\n    AdvUnbounded = FALSE\n    WtxidOrphanQueryOn = TRUE\n    NoWitnessTxidRejectOn = TRUE\n    KeepCompletedOn = TRUE\n    MarkKeptOn = TRUE\n    LateAnnouncerOn = FALSE\n    EvictOn = FALSE\n    EvictMovesOn = TRUE\n    ReqExclusiveOn = TRUE\n    MaxBlocks = 0\n    BlockMarkOn = TRUE\n    ValidityOn = TRUE\nINVARIANTS\n    WParentIn\nCHECK_DEADLOCK FALSE\n'),
    'cpfp_quiet': ('TxDownload', 'SPECIFICATION Spec\nCONSTANTS\n    Scenario = "cpfp"\n    HWtxidRelay = TRUE\n    PrefH = FALSE\n    PrefA = TRUE\n    MaxT = 1\n    Interval = 1\n    Slots = 1\n    AdvBudget = 1\n    AdvUnbounded = FALSE\n    WtxidOrphanQueryOn = TRUE\n    NoWitnessTxidRejectOn = TRUE\n    KeepCompletedOn = TRUE\n    MarkKeptOn = TRUE\n    LateAnnouncerOn = FALSE\n    EvictOn = FALSE\n    EvictMovesOn = TRUE\n    ReqExclusiveOn = TRUE\n    MaxBlocks = 0\n    BlockMarkOn = TRUE\n    ValidityOn = TRUE\nINVARIANTS\n    WQuiet\nCHECK_DEADLOCK FALSE\n'),
    'cpfp_reconsidered': ('TxDownload', 'SPECIFICATION Spec\nCONSTANTS\n    Scenario = "cpfp"\n    HWtxidRelay = TRUE\n    PrefH = FALSE\n    PrefA = TRUE\n    MaxT = 1\n    Interval = 1\n    Slots = 1\n    AdvBudget = 1\n    AdvUnbounded = FALSE\n    WtxidOrphanQueryOn = TRUE\n    NoWitnessTxidRejectOn = TRUE\n    KeepCompletedOn = TRUE\n    MarkKeptOn = TRUE\n    LateAnnouncerOn = FALSE\n    EvictOn = FALSE\n    EvictMovesOn = TRUE\n    ReqExclusiveOn = TRUE\n    MaxBlocks = 0\n    BlockMarkOn = TRUE\n    ValidityOn = TRUE\nINVARIANTS\n    WRecon\nCHECK_DEADLOCK FALSE\n'),
    'cpfp_target': ('TxDownload', 'SPECIFICATION Spec\nCONSTANTS\n    Scenario = "cpfp"\n    HWtxidRelay = TRUE\n    PrefH = FALSE\n    PrefA = TRUE\n    MaxT = 1\n    Interval = 1\n    Slots = 1\n    AdvBudget = 1\n    AdvUnbounded = FALSE\n    WtxidOrphanQueryOn = TRUE\n    NoWitnessTxidRejectOn = TRUE\n    KeepCompletedOn = TRUE\n    MarkKeptOn = TRUE\n    LateAnnouncerOn = FALSE\n    EvictOn = FALSE\n    EvictMovesOn = TRUE\n    ReqExclusiveOn = TRUE\n    MaxBlocks = 0\n    BlockMarkOn = TRUE\n    ValidityOn = TRUE\nINVARIANTS\n    WTargetIn\nCHECK_DEADLOCK FALSE\n'),
    'malleate_disconnect': ('TxDownload', 'SPECIFICATION Spec\nCONSTANTS\n    Scenario = "malleate"\n    HWtxidRelay = TRUE\n    PrefH = FALSE\n    PrefA = TRUE\n    MaxT = 1\n    Interval = 1\n    Slots = 1\n    AdvBudget = 1\n    AdvUnbounded = FALSE\n    WtxidOrphanQueryOn = TRUE\n    NoWitnessTxidRejectOn = TRUE\n    KeepCompletedOn = TRUE\n    MarkKeptOn = TRUE\n    LateAnnouncerOn = FALSE\n    EvictOn = FALSE\n    EvictMovesOn = TRUE\n    ReqExclusiveOn = TRUE\n    MaxBlocks = 0\n    BlockMarkOn = TRUE\n    ValidityOn = TRUE\nINVARIANTS\n    WDisconnected\nCHECK_DEADLOCK FALSE\n'),
    'malleate_quiet': ('TxDownload', 'SPECIFICATION Spec\nCONSTANTS\n    Scenario = "malleate"\n    HWtxidRelay = TRUE\n    PrefH = FALSE\n    PrefA = TRUE\n    MaxT = 1\n    Interval = 1\n    Slots = 1\n    AdvBudget = 1\n    AdvUnbounded = FALSE\n    WtxidOrphanQueryOn = TRUE\n    NoWitnessTxidRejectOn = TRUE\n    KeepCompletedOn = TRUE\n    MarkKeptOn = TRUE\n    LateAnnouncerOn = FALSE\n    EvictOn = FALSE\n    EvictMovesOn = TRUE\n    ReqExclusiveOn = TRUE\n    MaxBlocks = 0\n    BlockMarkOn = TRUE\n    ValidityOn = TRUE\nINVARIANTS\n    WQuiet\nCHECK_DEADLOCK FALSE\n'),
    'malleate_rejected': ('TxDownload', 'SPECIFICATION Spec\nCONSTANTS\n    Scenario = "malleate"\n    HWtxidRelay = TRUE\n    PrefH = FALSE\n    PrefA = TRUE\n    MaxT = 1\n    Interval = 1\n    Slots = 1\n    AdvBudget = 1\n    AdvUnbounded = FALSE\n    WtxidOrphanQueryOn = TRUE\n    NoWitnessTxidRejectOn = TRUE\n    KeepCompletedOn = TRUE\n    MarkKeptOn = TRUE\n    LateAnnouncerOn = FALSE\n    EvictOn = FALSE\n    EvictMovesOn = TRUE\n    ReqExclusiveOn = TRUE\n    MaxBlocks = 0\n    BlockMarkOn = TRUE\n    ValidityOn = TRUE\nINVARIANTS\n    WRejected\nCHECK_DEADLOCK FALSE\n'),
    'malleate_target': ('TxDownload', 'SPECIFICATION Spec\nCONSTANTS\n    Scenario = "malleate"\n    HWtxidRelay = TRUE\n    PrefH = FALSE\n    PrefA = TRUE\n    MaxT = 1\n    Interval = 1\n    Slots = 1\n    AdvBudget = 1\n    AdvUnbounded = FALSE\n    WtxidOrphanQueryOn = TRUE\n    NoWitnessTxidRejectOn = TRUE\n    KeepCompletedOn = TRUE\n    MarkKeptOn = TRUE\n    LateAnnouncerOn = FALSE\n    EvictOn = FALSE\n    EvictMovesOn = TRUE\n    ReqExclusiveOn = TRUE\n    MaxBlocks = 0\n    BlockMarkOn = TRUE\n    ValidityOn = TRUE\nINVARIANTS\n    WTargetIn\nCHECK_DEADLOCK FALSE\n'),
    'orphan_marked': ('TxDownload', 'SPECIFICATION Spec\nCONSTANTS\n    Scenario = "orphan"\n    HWtxidRelay = TRUE\n    PrefH = FALSE\n    PrefA = TRUE\n    MaxT = 1\n    Interval = 1\n    Slots = 1\n    AdvBudget = 1\n    AdvUnbounded = FALSE\n    WtxidOrphanQueryOn = TRUE\n    NoWitnessTxidRejectOn = TRUE\n    KeepCompletedOn = TRUE\n    MarkKeptOn = TRUE\n    LateAnnouncerOn = FALSE\n    EvictOn = FALSE\n    EvictMovesOn = TRUE\n    ReqExclusiveOn = TRUE\n    MaxBlocks = 0\n    BlockMarkOn = TRUE\n    ValidityOn = TRUE\nINVARIANTS\n    WMarked\nCHECK_DEADLOCK FALSE\n'),
    'marked_shared': ('TxDownload', 'SPECIFICATION Spec\nCONSTANTS\n    Scenario = "orphan"\n    HWtxidRelay = TRUE\n    PrefH = FALSE\n    PrefA = TRUE\n    MaxT = 1\n    Interval = 1\n    Slots = 1\n    AdvBudget = 1\n    AdvUnbounded = FALSE\n    WtxidOrphanQueryOn = TRUE\n    NoWitnessTxidRejectOn = TRUE\n    KeepCompletedOn = TRUE\n    MarkKeptOn = TRUE\n    LateAnnouncerOn = FALSE\n    EvictOn = FALSE\n    EvictMovesOn = TRUE\n    ReqExclusiveOn = TRUE\n    MaxBlocks = 0\n    BlockMarkOn = TRUE\n    ValidityOn = TRUE\nINVARIANTS\n    WMarkedShared\nCHECK_DEADLOCK FALSE\n'),
    'orphan_stored': ('TxDownload', 'SPECIFICATION Spec\nCONSTANTS\n    Scenario = "orphan"\n    HWtxidRelay = TRUE\n    PrefH = FALSE\n    PrefA = TRUE\n    MaxT = 1\n    Interval = 1\n    Slots = 1\n    AdvBudget = 1\n    AdvUnbounded = FALSE\n    WtxidOrphanQueryOn = TRUE\n    NoWitnessTxidRejectOn = TRUE\n    KeepCompletedOn = TRUE\n    MarkKeptOn = TRUE\n    LateAnnouncerOn = FALSE\n    EvictOn = FALSE\n    EvictMovesOn = TRUE\n    ReqExclusiveOn = TRUE\n    MaxBlocks = 0\n    BlockMarkOn = TRUE\n    ValidityOn = TRUE\nINVARIANTS\n    WOrphan\nCHECK_DEADLOCK FALSE\n'),
    'orphan_quiet': ('TxDownload', 'SPECIFICATION Spec\nCONSTANTS\n    Scenario = "orphan"\n    HWtxidRelay = TRUE\n    PrefH = FALSE\n    PrefA = TRUE\n    MaxT = 1\n    Interval = 1\n    Slots = 1\n    AdvBudget = 1\n    AdvUnbounded = FALSE\n    WtxidOrphanQueryOn = TRUE\n    NoWitnessTxidRejectOn = TRUE\n    KeepCompletedOn = TRUE\n    MarkKeptOn = TRUE\n    LateAnnouncerOn = FALSE\n    EvictOn = FALSE\n    EvictMovesOn = TRUE\n    ReqExclusiveOn = TRUE\n    MaxBlocks = 0\n    BlockMarkOn = TRUE\n    ValidityOn = TRUE\nINVARIANTS\n    WQuietOrphan\nCHECK_DEADLOCK FALSE\n'),
    'orphan_shared': ('TxDownload', 'SPECIFICATION Spec\nCONSTANTS\n    Scenario = "orphan"\n    HWtxidRelay = TRUE\n    PrefH = FALSE\n    PrefA = TRUE\n    MaxT = 1\n    Interval = 1\n    Slots = 1\n    AdvBudget = 1\n    AdvUnbounded = FALSE\n    WtxidOrphanQueryOn = TRUE\n    NoWitnessTxidRejectOn = TRUE\n    KeepCompletedOn = TRUE\n    MarkKeptOn = TRUE\n    LateAnnouncerOn = FALSE\n    EvictOn = FALSE\n    EvictMovesOn = TRUE\n    ReqExclusiveOn = TRUE\n    MaxBlocks = 0\n    BlockMarkOn = TRUE\n    ValidityOn = TRUE\nINVARIANTS\n    WSharedOrphan\nCHECK_DEADLOCK FALSE\n'),
    'orphan_target': ('TxDownload', 'SPECIFICATION Spec\nCONSTANTS\n    Scenario = "orphan"\n    HWtxidRelay = TRUE\n    PrefH = FALSE\n    PrefA = TRUE\n    MaxT = 1\n    Interval = 1\n    Slots = 1\n    AdvBudget = 1\n    AdvUnbounded = FALSE\n    WtxidOrphanQueryOn = TRUE\n    NoWitnessTxidRejectOn = TRUE\n    KeepCompletedOn = TRUE\n    MarkKeptOn = TRUE\n    LateAnnouncerOn = FALSE\n    EvictOn = FALSE\n    EvictMovesOn = TRUE\n    ReqExclusiveOn = TRUE\n    MaxBlocks = 0\n    BlockMarkOn = TRUE\n    ValidityOn = TRUE\nINVARIANTS\n    WTargetIn\nCHECK_DEADLOCK FALSE\n'),
}
for k, (m, t) in list(CFGS.items()):
    CFGS[k] = (m, re.sub(r'(\n    ValidityOn = [^\n]*)', r'\1\n    BloomEvictOn = FALSE\n    MaxBloomFP = 0\n    HDiscOn = FALSE\n    UnsolicitedNFOn = FALSE\n    LocalOn = FALSE\n    MaxPeerAnn = 5000\n    Mut = "none"', t))
PREFS = {
    'cpfp_prefboth': ('cpfp', 'TRUE', 'TRUE'),
    'cpfp_prefhonest': ('cpfp', 'TRUE', 'FALSE'),
    'cpfp_prefnone': ('cpfp', 'FALSE', 'FALSE'),
    'malleate_prefboth': ('malleate', 'TRUE', 'TRUE'),
    'malleate_prefhonest': ('malleate', 'TRUE', 'FALSE'),
    'malleate_prefnone': ('malleate', 'FALSE', 'FALSE'),
    'orphan_small_prefboth': ('orphan_small_kept', 'TRUE', 'TRUE'),
    'orphan_small_prefhonest': ('orphan_small_kept', 'TRUE', 'FALSE'),
    'orphan_small_prefnone': ('orphan_small_kept', 'FALSE', 'FALSE'),
    'malleate_live_prefboth': ('malleate_live', 'TRUE', 'TRUE'),
    'malleate_live_prefhonest': ('malleate_live', 'TRUE', 'FALSE'),
    'malleate_live_prefnone': ('malleate_live', 'FALSE', 'FALSE'),
    'orphan_live_prefboth': ('orphan_live_kept', 'TRUE', 'TRUE'),
    'orphan_live_prefhonest': ('orphan_live_kept', 'TRUE', 'FALSE'),
    'orphan_live_prefnone': ('orphan_live_kept', 'FALSE', 'FALSE'),
    'orphan_target_prefboth': ('orphan_target', 'TRUE', 'TRUE'),
    'orphan_target_prefhonest': ('orphan_target', 'TRUE', 'FALSE'),
    'orphan_target_prefnone': ('orphan_target', 'FALSE', 'FALSE'),
}
for n, (base, h, a) in PREFS.items():
    module, text = CFGS[base]
    CFGS[n] = (module, text.replace('PrefH = FALSE', f'PrefH = {h}').replace('PrefA = TRUE', f'PrefA = {a}'))

BLK = {
    'malleate_block': ('malleate', None, {}),
    'orphan_block_kept': ('orphan_small_kept', None, {}),
    'orphan_block_unmarked': ('orphan_small_kept', None, {'BlockMarkOn': 'FALSE'}),
    'cpfp_late_announcer': ('cpfp_target', ['OneRequest', 'NoInvalid', 'NotStuck'], {'MarkKeptOn': 'TRUE'}),
    'cpfp_block_kept': ('cpfp_target', ['OneRequest', 'NoInvalid', 'NotStuck'], {'MarkKeptOn': 'TRUE', 'LateAnnouncerOn': 'TRUE'}),
    'orphan_live_block': ('orphan_live_kept', None, {}),
    'cpfp_marked': ('cpfp_target', ['WMarked'], {}),
    'cpfp_block_redownload': ('cpfp_target', ['WRedownload'], {}),
    'malleate_redownload': ('malleate_target', ['WRedownload'], {'AdvBudget': '2'}),
    'orphan_erased': ('orphan_stored', ['WBlockErased'], {}),
    'malleate_honest_expired': ('malleate_target', ['WExpiredH'], {'MaxBlocks': '0'}),
    'orphan_stuck_any': ('orphan_small_kept', ['NotStuckAny'], {'MaxBlocks': '0'}),
    'cpfp_marked_core': ('cpfp_reconsidered_core', ['WMarked'], {}),
    'malleate_redownload_core': ('malleate_rejected_core', ['WRedownload'], {}),
    'orphan_erased_core': ('orphan_target_core', ['WBlockErased'], {}),
}
for name, (base, invs, kv) in BLK.items():
    module, text = CFGS[base]
    for k, v in dict({'MaxBlocks': '1'}, **kv).items():
        text = re.sub(r'\n    %s = [^\n]*' % k, '\n    %s = %s' % (k, v), text)
    if invs:
        text = re.sub(r'\nINVARIANTS\n(    \w+\n)+', '\nINVARIANTS\n' + ''.join('    %s\n' % i for i in invs), text)
    CFGS[name] = (module, text)

BLOOM_SAFE = ['OneRequest', 'NoInvalid', 'OrphanBound', 'InFlightBound', 'NoDoubleAccept']
INTENT_SAFE = ['NoOnlyCompleted', 'NoValidSuppressed', 'NoOrphanWorkLeak', 'NoInFlightLeak']
INTENT = {
    'malleate_intent': ('malleate', INTENT_SAFE, {'MaxBlocks': '1', 'BloomEvictOn': 'TRUE', 'AdvBudget': '2'}),
    'malleate_txid_intent': ('malleate_txid', INTENT_SAFE, {'MaxBlocks': '1', 'AdvBudget': '2'}),
    'orphan_intent': ('orphan_small_kept', INTENT_SAFE, {'LateAnnouncerOn': 'TRUE', 'EvictOn': 'TRUE', 'EvictMovesOn': 'TRUE', 'MaxBlocks': '1'}),
    'orphan_txid_intent': ('orphan_txid_small', INTENT_SAFE, {'LateAnnouncerOn': 'TRUE', 'EvictOn': 'TRUE', 'EvictMovesOn': 'TRUE', 'MaxBlocks': '1'}),
    'cpfp_intent': ('cpfp_target', INTENT_SAFE, {'LateAnnouncerOn': 'TRUE', 'MaxBlocks': '1'}),
    'cpfp_txid_intent': ('cpfp_txid_stuck', INTENT_SAFE, {'LateAnnouncerOn': 'TRUE', 'MaxBlocks': '1'}),
    'malleate_intent_core': ('malleate_target_core', INTENT_SAFE, {'MaxBlocks': '1'}),
    'orphan_intent_core': ('orphan_target_core', INTENT_SAFE, {'MaxBlocks': '1'}),
}
for name, (base, invs, kv) in INTENT.items():
    module, text = CFGS[base]
    for k, v in kv.items():
        text = re.sub(r'\n    %s = [^\n]*' % k, '\n    %s = %s' % (k, v), text)
    text = re.sub(r'\nINVARIANTS\n(    \w+\n)+', '\nINVARIANTS\n' + ''.join('    %s\n' % i for i in invs), text)
    CFGS[name] = (module, text)
BLOOM = {
    'malleate_bloom_evict': ('malleate', BLOOM_SAFE + ['NotStuck'], {'BloomEvictOn': 'TRUE'}),
    'malleate_bloom_block': ('malleate_target', BLOOM_SAFE + ['NotStuck'], {'MaxBlocks': '1', 'BloomEvictOn': 'TRUE'}),
    'orphan_bloom_evict': ('orphan_small_kept', BLOOM_SAFE + ['NotStuck'], {'BloomEvictOn': 'TRUE'}),
    'cpfp_bloom_evict': ('cpfp_target', BLOOM_SAFE + ['NotStuck'], {'LateAnnouncerOn': 'TRUE', 'MaxBlocks': '1', 'BloomEvictOn': 'TRUE'}),
    'malleate_bloom_fp': ('malleate_target', BLOOM_SAFE, {'MaxBloomFP': '1'}),
    'bloom_evict_redownload': ('malleate_target', ['WBloomEvictRedownload'], {'AdvBudget': '2', 'BloomEvictOn': 'TRUE'}),
    'bloom_fp_suppress': ('malleate_target', ['WBloomFPSuppress'], {'MaxBloomFP': '1'}),
    'bloom_fp_stall': ('orphan_small_kept', ['WBloomFPOrphanStall'], {'MaxBloomFP': '1'}),
}
for name, (base, invs, kv) in BLOOM.items():
    module, text = CFGS[base]
    for k, v in kv.items():
        text = re.sub(r'\n    %s = [^\n]*' % k, '\n    %s = %s' % (k, v), text)
    text = re.sub(r'\nINVARIANTS\n(    \w+\n)+', '\nINVARIANTS\n' + ''.join('    %s\n' % i for i in invs), text)
    CFGS[name] = (module, text)

LINK_EXTRA = {
    'orphan_hdisc_core': ('orphan_target_core', ['WHDisconnected'], {'HDiscOn': 'TRUE'}),
    'orphan_unsol_nf_core': ('orphan_target_core', ['WUnsolicitedNF'], {'UnsolicitedNFOn': 'TRUE'}),
    'orphan_txid_nowtxid_core': ('orphan_txid_target', ['WOrphNoWtxidDelay'], {'MaxT': '2', 'Interval': '30', 'Slots': '3', 'AdvBudget': '0'}),
}
for name, (base, invs, kv) in LINK_EXTRA.items():
    module, text = CFGS[base]
    for k, v in kv.items():
        text = re.sub(r'\n    %s = [^\n]*' % k, '\n    %s = %s' % (k, v), text)
    text = re.sub(r'\nINVARIANTS\n(    \w+\n)+', '\nINVARIANTS\n' + ''.join('    %s\n' % i for i in invs), text)
    CFGS[name] = (module, text)

FAMILY_SAFE = ['OneRequest', 'NoInvalid', 'OrphanBound', 'NoDoubleAccept', 'NoOnlyCompleted', 'PeerAnnBound']
FAMILY = {
    'parents_kept': ('orphan_small_kept', FAMILY_SAFE + ['NotStuck'], ['ParentsAsked', 'NoRejectedParentStored'], {'Scenario': '"parents"'}),
    'cpfp_parents_stall': ('orphan_small_kept', ['WPkgStall'], [], {'Scenario': '"parents_low"'}),
    'siblings_kept': ('orphan_small_kept', FAMILY_SAFE + ['NotStuck'], ['ParentsAsked', 'NoRejectedParentStored'], {'Scenario': '"siblings"'}),
    'parents_core': ('orphan_target_core', FAMILY_SAFE, [], {'Scenario': '"parents"', 'MaxBlocks': '1', 'HFirst': '{"tP", "wC", "wQ"}'}),
    'cpfp_parents_core': ('orphan_target_core', FAMILY_SAFE, [], {'Scenario': '"parents_low"', 'HFirst': '{"tP", "wC", "wQ"}'}),
    'parents_cap_core': ('orphan_target_core', FAMILY_SAFE, [], {'Scenario': '"parents"', 'MaxPeerAnn': '3', 'HFirst': '{"tP", "wC", "wQ"}'}),
    'parents_filter_core': ('orphan_target_core', ['WTwoReconParents'], [], {'Scenario': '"parents_low"', 'MaxBloomFP': '2', 'HFirst': '{"tP", "wC", "wQ"}'}),
    'siblings_core': ('orphan_target_core', FAMILY_SAFE, [], {'Scenario': '"siblings"', 'MaxBlocks': '1'}),
    'twins_core': ('orphan_target_core', FAMILY_SAFE, [], {'Scenario': '"twins"', 'LocalOn': 'TRUE'}),
    'parents_first_only': ('orphan_target_core', ['OneRequest'], [], {'Scenario': '"parents"', 'Mut': '"first_parent"', 'HFirst': '{"tP", "wC", "wQ"}'}),
    'parents_cost_one': ('orphan_target_core', ['OneRequest'], [], {'Scenario': '"parents"', 'MaxPeerAnn': '3', 'Mut': '"cost_one"', 'HFirst': '{"tP", "wC", "wQ"}'}),
    'orphan_blk_core': ('orphan_target_core', INTENT_SAFE, [], {'MaxT': '0', 'Slots': '2', 'AdvBudget': '1', 'MaxBlocks': '1'}),
    'parents_blk_core': ('orphan_target_core', FAMILY_SAFE, [], {'Scenario': '"parents"', 'MaxT': '0', 'Slots': '2', 'AdvBudget': '0', 'MaxBlocks': '1', 'HFirst': '{"tP", "wC", "wQ"}'}),
    'parents_adv_core': ('orphan_target_core', FAMILY_SAFE, [], {'Scenario': '"parents"', 'MaxT': '0', 'Slots': '1', 'AdvBudget': '1', 'HFirst': '{"tP", "wC", "wQ"}'}),
    'cpfp_parents_h': ('orphan_target_core', FAMILY_SAFE, [], {'Scenario': '"parents_low"', 'MaxT': '0', 'Slots': '2', 'AdvBudget': '0', 'HFirst': '{"tP", "wC", "wQ"}'}),
    'cpfp_parents_adv': ('orphan_target_core', FAMILY_SAFE, [], {'Scenario': '"parents_low"', 'MaxT': '0', 'Slots': '1', 'AdvBudget': '1', 'HFirst': '{"tP", "wC", "wQ"}'}),
    'parents_cap_h': ('orphan_target_core', FAMILY_SAFE, [], {'Scenario': '"parents"', 'MaxT': '0', 'Slots': '2', 'AdvBudget': '0', 'MaxPeerAnn': '3', 'HFirst': '{"tP", "wC", "wQ"}'}),
    'parents_filter_h': ('orphan_target_core', ['WTwoReconParents'], [], {'Scenario': '"parents_low"', 'MaxT': '0', 'Slots': '1', 'AdvBudget': '0', 'MaxBloomFP': '2', 'HFirst': '{"tP", "wC", "wQ"}'}),
    'parents_fp1_core': ('orphan_target_core', FAMILY_SAFE, [], {'Scenario': '"parents_low"', 'MaxT': '0', 'Slots': '1', 'AdvBudget': '0', 'MaxBloomFP': '1', 'HFirst': '{"tP", "wC", "wQ"}'}),
    'siblings_adv_core': ('orphan_target_core', FAMILY_SAFE, [], {'Scenario': '"siblings"', 'MaxT': '0', 'Slots': '1', 'AdvBudget': '1', 'MaxBlocks': '0'}),
    'siblings_blk_core': ('orphan_target_core', FAMILY_SAFE, [], {'Scenario': '"siblings"', 'MaxT': '0', 'Slots': '1', 'AdvBudget': '0', 'MaxBlocks': '1'}),
    'twins_local_core': ('orphan_target_core', FAMILY_SAFE, [], {'Scenario': '"twins"', 'MaxT': '0', 'Slots': '1', 'AdvBudget': '0', 'LocalOn': 'TRUE'}),
    'twins_adv_core': ('orphan_target_core', FAMILY_SAFE, [], {'Scenario': '"twins"', 'MaxT': '0', 'Slots': '1', 'AdvBudget': '1', 'LocalOn': 'FALSE'}),
    'parents_first_cal': ('orphan_target_core', ['OneRequest'], [], {'Scenario': '"parents"', 'MaxT': '0', 'Slots': '1', 'AdvBudget': '0', 'Mut': '"first_parent"', 'HFirst': '{"tP", "wC", "wQ"}'}),
    'parents_cost_cal': ('orphan_target_core', ['OneRequest'], [], {'Scenario': '"parents"', 'MaxT': '0', 'Slots': '1', 'AdvBudget': '0', 'MaxPeerAnn': '3', 'Mut': '"cost_one"', 'HFirst': '{"tP", "wC", "wQ"}'}),
    'stripped': ('malleate', ['OneRequest', 'NoInvalid', 'NotStuck'], [], {'Scenario': '"stripped"'}),
    'stripped_txid': ('malleate_txid', ['OneRequest', 'NoInvalid', 'NotStuck'], [], {'Scenario': '"stripped"'}),
    'stripped_core': ('malleate_target_core', ['WTargetIn'], [], {'Scenario': '"stripped"', 'MaxT': '1', 'Slots': '2', 'AdvBudget': '1'}),
    'stripped_txid_core': ('malleate_txid_target', ['WTargetIn'], [], {'Scenario': '"stripped"', 'MaxT': '1', 'Slots': '2', 'AdvBudget': '1'}),
    'stripped_cpfp': ('cpfp', ['OneRequest', 'NoInvalid', 'NotStuck'], [], {'Scenario': '"stripped_cpfp"', 'MaxT': '1', 'Interval': '1', 'Slots': '1', 'AdvBudget': '1'}),
    'stripped_cpfp_fall': ('cpfp', ['OneRequest', 'NoInvalid', 'NotStuck'], [], {'Scenario': '"stripped_cpfp"', 'MaxT': '1', 'Interval': '1', 'Slots': '1', 'AdvBudget': '1', 'Mut': '"forget_all_types"'}),
    'stripped_cpfp_core': ('cpfp_parent_core', ['WTargetIn'], [], {'Scenario': '"stripped_cpfp"', 'MaxT': '0', 'Interval': '30', 'Slots': '2', 'AdvBudget': '1'}),
    'stripped_cpfp_fall_core': ('cpfp_parent_core', ['WTargetIn'], [], {'Scenario': '"stripped_cpfp"', 'MaxT': '0', 'Interval': '30', 'Slots': '2', 'AdvBudget': '1', 'Mut': '"forget_all_types"'}),
    'ann_ret_cal': ('orphan_target_core', ['WTargetIn'], [], {'MaxT': '0', 'Slots': '2', 'AdvBudget': '1', 'Mut': '"ann_ret_false"'}),
    'extra_compact_cal': ('malleate_target_core', ['WTargetIn'], [], {'Scenario': '"stripped"', 'MaxT': '1', 'Slots': '2', 'AdvBudget': '1', 'Mut': '"extra_compact_on"'}),
}
for name, (base, invs, props, kv) in FAMILY.items():
    module, text = CFGS[base]
    for k, v in kv.items():
        text = re.sub(r'\n    %s = [^\n]*' % k, '\n    %s = %s' % (k, v), text)
    text = re.sub(r'\nINVARIANTS\n(    \w+\n)+', '\nINVARIANTS\n' + ''.join('    %s\n' % i for i in invs)
                  + ('PROPERTIES\n' + ''.join('    %s\n' % i for i in props) if props else ''), text)
    if name == 'parents_filter_h':
        text = text.replace('SPECIFICATION LinkSpec', 'SPECIFICATION LinkReconFPSpec')
    CFGS[name] = (module, text)

CORE_ON = ('WtxidOrphanQueryOn', 'NoWitnessTxidRejectOn', 'KeepCompletedOn', 'MarkKeptOn', 'EvictMovesOn', 'ReqExclusiveOn',
           'BlockMarkOn', 'ValidityOn')
FIX_ON = ('LateAnnouncerOn', 'EarlyHaveTxFromPeer', 'EarlyCountFull', 'EarlyCountPlusVin', 'SkipEmptyOrRecon')
WITNESS = {'orphan_stuck_any': 'NotStuckAny'}

DOS_SAFE = ['PerPeerAnnCap', 'GlobalAnnBound', 'DisconnectFreesAll', 'SingleInFlight', 'NoOnlyCompleted']


def _dos_s(xs):
    return '{' + ', '.join('"%s"' % x for x in xs) + '}'


def _dos_rank(peers):
    n = len(peers)
    return '(' + ' @@ '.join('"%s" :> %d' % (p, n - i) for i, p in enumerate(peers)) + ')'


def _dos_cfg(peers, pref, relayp=(), txid_only=(), cap_ann=5000, cap_if=100, mut='none', invs=None, link=False):
    defs = {
        'Peers': _dos_s(peers),
        'Pref': _dos_s(pref),
        'RelayPerm': _dos_s(relayp),
        'TxidOnly': _dos_s(txid_only),
        'Rank': _dos_rank(peers),
        'CapAnn': str(cap_ann),
        'CapIF': str(cap_if),
        'Mut': '"%s"' % mut,
    }
    return ('dos', peers, defs, list(DOS_SAFE if invs is None else invs), link)


DOS_CFGS = {
    'two_adversaries': _dos_cfg(['a1', 'a2', 'h'], ['a1', 'a2', 'h']),
    'nonpref_adversary': _dos_cfg(['a1', 'h'], ['h']),
    'sybil_delay': _dos_cfg(['a1', 'a2', 'h'], ['a1', 'a2', 'h'], invs=['WNoSybilDelay']),
    'overload_bypass': _dos_cfg(['a1', 'h'], ['a1', 'h'], invs=['WNoOverloadBypass']),
    'announcement_cap_drop': _dos_cfg(['a1', 'h'], ['a1', 'h'], invs=['WNoCapDrop']),
    'announce_uncapped': _dos_cfg(['a1', 'h'], ['a1', 'h'], mut='nocap', invs=['PerPeerAnnCap']),
    'disconnect_leaks': _dos_cfg(['a1', 'h'], ['a1', 'h'], mut='noleakfree', invs=['DisconnectFreesAll']),
    'adversary_and_honest': _dos_cfg(['a1', 'h'], ['a1', 'h'], invs=[], link=True),
    'two_adversaries_core': _dos_cfg(['a1', 'a2', 'h'], ['a1', 'a2', 'h'], invs=[], link=True),
    'txid_only_adversary': _dos_cfg(['a1', 'h'], ['a1', 'h'], txid_only=['a1'], invs=[], link=True),
    'nonpref_adversary_core': _dos_cfg(['a1', 'h'], ['h'], invs=[], link=True),
    'relay_perm_core': _dos_cfg(['a1', 'h'], ['a1', 'h'], relayp=['a1'], invs=[], link=True),
    'announce_uncapped_core': _dos_cfg(['a1', 'h'], ['a1', 'h'], mut='nocap', invs=[], link=True),
    'disconnect_leaks_core': _dos_cfg(['a1', 'h'], ['a1', 'h'], mut='noleakfree', invs=[], link=True),
    'no_overload_delay': _dos_cfg(['a1', 'h'], ['a1', 'h'], mut='nooverload', invs=[], link=True),
    'no_txid_delay': _dos_cfg(['a1', 'h'], ['a1', 'h'], txid_only=['a1'], mut='notxiddelay', invs=[], link=True),
    'no_nonpref_delay': _dos_cfg(['a1', 'h'], ['h'], mut='nononpref', invs=[], link=True),
    'two_adv_totshort_core': _dos_cfg(['a1', 'a2', 'h'], ['a1', 'a2', 'h'], mut='totshort', invs=[], link=True),
}


def emit_dos(name, spec):
    _, peers, defs, invs, link = spec
    extra = ()
    if link:
        acts = ['LinkAdvanceSmall', 'LinkExpire']
        tla = []
        for p in peers:
            for op in ['FillAnn', 'Overload', 'Announce', 'Request', 'NotFound', 'Disconnect']:
                tla.append('%s_%s == TRUE /\\ Link%s("%s")' % (op, p, op, p))
                acts.append('%s_%s' % (op, p))
        extra = cfgmeta.link_tla(acts, tla, 'LinkInit', 'linkVars')
    cfgmeta.emit_mc(D, name, 'TxRequestDoSLink' if link else 'TxRequestDoS', defs,
                    'LinkSpec' if link else 'Spec', invs, extra_tla=extra,
                    type_inv='LinkTypeOK' if link else 'TypeOK', tlc=True)


def emit_any(name, c):
    if name in DOS_CFGS:
        emit_dos(name, c)
        return None
    module, text = c
    if '\nINVARIANTS\n' in text:
        text = text.replace('\nINVARIANTS\n', '\nINVARIANTS\n    TypeOK\n')
    else:
        text = re.sub(r'\n(PROPERTIES|SYMMETRY|CHECK_DEADLOCK)', r'\nINVARIANTS\n    TypeOK\n\1', text, count=1)
    with open(D + name + '.cfg', 'w') as f:
        f.write(text)
    return '%s:%s' % (module, name)


if __name__ == '__main__':
    sw = {n: dict(re.findall(r'\n    (\w+) = (\w+)', t)) for n, (m, t) in CFGS.items()}
    mut = {n: [k for k in CORE_ON if v.get(k) == 'FALSE'] for n, v in sw.items()}
    LINK = cfgmeta.link_rows(D)
    cfgmeta.run(D, {**CFGS, **DOS_CFGS}, emit_any,
                kind={'malleate_forget_done': 'equivalent', 'orphan_txid_kept': 'fix_violates', 'orphan_quiet': 'unreachable'},
                prop={'orphan_live_stuck': 'liveness'},
                mut={n: m for n, m in mut.items() if m},
                fix={n: [k for k in FIX_ON if v.get(k) == 'TRUE'] for n, v in sw.items()},
                witness=dict({n: '' for n, m in mut.items() if m and n not in LINK}, **WITNESS),
                module={n: m for n, (m, _) in CFGS.items()})
