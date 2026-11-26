import Borcea.FastSix.Physical

namespace Borcea.LowDegreeCover.FastSix
open FiniteCells FastCover

set_option maxRecDepth 32000
set_option maxHeartbeats 0

theorem part336_ok : part336.test leaf = true := by decide +kernel
theorem part337_ok : part337.test leaf = true := by decide +kernel
theorem part338_ok : part338.test leaf = true := by decide +kernel
theorem part339_ok : part339.test leaf = true := by decide +kernel
theorem part340_ok : part340.test leaf = true := by decide +kernel
theorem part341_ok : part341.test leaf = true := by decide +kernel
theorem part342_ok : part342.test leaf = true := by decide +kernel
theorem part343_ok : part343.test leaf = true := by decide +kernel
theorem part344_ok : part344.test leaf = true := by decide +kernel
theorem part345_ok : part345.test leaf = true := by decide +kernel
theorem part346_ok : part346.test leaf = true := by decide +kernel
theorem part347_ok : part347.test leaf = true := by decide +kernel

end Borcea.LowDegreeCover.FastSix
