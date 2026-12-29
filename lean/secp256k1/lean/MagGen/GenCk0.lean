import MagGen.GenD
import MagGen.GenT0

namespace MagGen

theorem genT0_chain : GTable.chainOk (genD.getD 0 (0, 0)) genT0.head! genT0.tail = true := by
  decide +kernel

theorem genT1_chain : GTable.chainOk (genD.getD 1 (0, 0)) genT1.head! genT1.tail = true := by
  decide +kernel

theorem genT2_chain : GTable.chainOk (genD.getD 2 (0, 0)) genT2.head! genT2.tail = true := by
  decide +kernel

theorem genT3_chain : GTable.chainOk (genD.getD 3 (0, 0)) genT3.head! genT3.tail = true := by
  decide +kernel

theorem genT4_chain : GTable.chainOk (genD.getD 4 (0, 0)) genT4.head! genT4.tail = true := by
  decide +kernel

theorem genT5_chain : GTable.chainOk (genD.getD 5 (0, 0)) genT5.head! genT5.tail = true := by
  decide +kernel

theorem genT6_chain : GTable.chainOk (genD.getD 6 (0, 0)) genT6.head! genT6.tail = true := by
  decide +kernel

theorem genT7_chain : GTable.chainOk (genD.getD 7 (0, 0)) genT7.head! genT7.tail = true := by
  decide +kernel

theorem genT8_chain : GTable.chainOk (genD.getD 8 (0, 0)) genT8.head! genT8.tail = true := by
  decide +kernel

theorem genT9_chain : GTable.chainOk (genD.getD 9 (0, 0)) genT9.head! genT9.tail = true := by
  decide +kernel

theorem genT10_chain : GTable.chainOk (genD.getD 10 (0, 0)) genT10.head! genT10.tail = true := by
  decide +kernel

end MagGen
