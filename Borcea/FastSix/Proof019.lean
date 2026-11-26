import Borcea.FastSix.Physical

namespace Borcea.LowDegreeCover.FastSix
open FiniteCells FastCover

set_option maxRecDepth 32000
set_option maxHeartbeats 0

theorem part228_ok : part228.test leaf = true := by decide +kernel
theorem part229_ok : part229.test leaf = true := by decide +kernel
theorem part230_ok : part230.test leaf = true := by decide +kernel
theorem part231_ok : part231.test leaf = true := by decide +kernel
theorem part232_ok : part232.test leaf = true := by decide +kernel
theorem part233_ok : part233.test leaf = true := by decide +kernel
theorem part234_ok : part234.test leaf = true := by decide +kernel
theorem part235_ok : part235.test leaf = true := by decide +kernel
theorem part236_ok : part236.test leaf = true := by decide +kernel
theorem part237_ok : part237.test leaf = true := by decide +kernel
theorem part238_ok : part238.test leaf = true := by decide +kernel
theorem part239_ok : part239.test leaf = true := by decide +kernel

end Borcea.LowDegreeCover.FastSix
