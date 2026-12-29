import GTable.Base
import GTable.D1_0

namespace GTable

theorem T1_0_chain : chainOk D1 (T1_0.head!) T1_0.tail = true := by decide +kernel

end GTable
