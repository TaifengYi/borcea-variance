import Borcea.FastSix.Physical

namespace Borcea.LowDegreeCover.FastSix
open FiniteCells FastCover

set_option maxRecDepth 32000
set_option maxHeartbeats 0

theorem part264_ok : part264.test leaf = true := by decide +kernel
theorem part265_ok : part265.test leaf = true := by decide +kernel
theorem part266_ok : part266.test leaf = true := by decide +kernel
theorem part267_ok : part267.test leaf = true := by decide +kernel
theorem part268_ok : part268.test leaf = true := by decide +kernel
theorem part269_ok : part269.test leaf = true := by decide +kernel
theorem part270_ok : part270.test leaf = true := by decide +kernel
theorem part271_ok : part271.test leaf = true := by decide +kernel
theorem part272_ok : part272.test leaf = true := by decide +kernel
theorem part273_ok : part273.test leaf = true := by decide +kernel
theorem part274_ok : part274.test leaf = true := by decide +kernel
theorem part275_ok : part275.test leaf = true := by decide +kernel

end Borcea.LowDegreeCover.FastSix
