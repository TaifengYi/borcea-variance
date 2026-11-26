import Borcea.FiniteCells148Beta

namespace Borcea.FiniteCells

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem remaining148_beta_count : remaining148Beta.length = 1093 := by decide +kernel

end Borcea.FiniteCells
