import Borcea.FastSixTail.Physical

namespace Borcea.LowDegreeCover.FastSixTail
open FiniteCells FastCover

set_option maxRecDepth 32000
set_option maxHeartbeats 0

theorem part120_ok : part120.test leaf = true := by decide +kernel
theorem part121_ok : part121.test leaf = true := by decide +kernel
theorem part122_ok : part122.test leaf = true := by decide +kernel
theorem part123_ok : part123.test leaf = true := by decide +kernel
theorem part124_ok : part124.test leaf = true := by decide +kernel
theorem part125_ok : part125.test leaf = true := by decide +kernel
theorem part126_ok : part126.test leaf = true := by decide +kernel
theorem part127_ok : part127.test leaf = true := by decide +kernel
theorem part128_ok : part128.test leaf = true := by decide +kernel
theorem part129_ok : part129.test leaf = true := by decide +kernel
theorem part130_ok : part130.test leaf = true := by decide +kernel
theorem part131_ok : part131.test leaf = true := by decide +kernel

end Borcea.LowDegreeCover.FastSixTail
