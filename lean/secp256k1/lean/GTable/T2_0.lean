import GTable.Base
import GTable.D2_0

namespace GTable

theorem T2_0_chain : chainOk D2 (T2_0.head!) T2_0.tail = true := by decide +kernel

end GTable
