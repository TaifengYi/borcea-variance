import Borcea.FastSixTail.Physical

namespace Borcea.LowDegreeCover.FastSixTail
open FiniteCells FastCover

set_option maxRecDepth 32000
set_option maxHeartbeats 0

theorem part144_ok : part144.test leaf = true := by decide +kernel
theorem part145_ok : part145.test leaf = true := by decide +kernel
theorem part146_ok : part146.test leaf = true := by decide +kernel
theorem part147_ok : part147.test leaf = true := by decide +kernel
theorem part148_ok : part148.test leaf = true := by decide +kernel
theorem part149_ok : part149.test leaf = true := by decide +kernel
theorem part150_ok : part150.test leaf = true := by decide +kernel
theorem part151_ok : part151.test leaf = true := by decide +kernel

end Borcea.LowDegreeCover.FastSixTail
