import Borcea.FastSixTail.Physical

namespace Borcea.LowDegreeCover.FastSixTail
open FiniteCells FastCover

set_option maxRecDepth 32000
set_option maxHeartbeats 0

theorem part096_ok : part096.test leaf = true := by decide +kernel
theorem part097_ok : part097.test leaf = true := by decide +kernel
theorem part098_ok : part098.test leaf = true := by decide +kernel
theorem part099_ok : part099.test leaf = true := by decide +kernel
theorem part100_ok : part100.test leaf = true := by decide +kernel
theorem part101_ok : part101.test leaf = true := by decide +kernel
theorem part102_ok : part102.test leaf = true := by decide +kernel
theorem part103_ok : part103.test leaf = true := by decide +kernel
theorem part104_ok : part104.test leaf = true := by decide +kernel
theorem part105_ok : part105.test leaf = true := by decide +kernel
theorem part106_ok : part106.test leaf = true := by decide +kernel
theorem part107_ok : part107.test leaf = true := by decide +kernel

end Borcea.LowDegreeCover.FastSixTail
