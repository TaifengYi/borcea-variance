import Borcea.FiniteCells148Direct

namespace Borcea.FiniteCells

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem remaining148_count : remaining148Direct.length = 1253 := by decide +kernel

end Borcea.FiniteCells
