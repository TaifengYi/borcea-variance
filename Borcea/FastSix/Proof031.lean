import Borcea.FastSix.Physical

namespace Borcea.LowDegreeCover.FastSix
open FiniteCells FastCover

set_option maxRecDepth 32000
set_option maxHeartbeats 0

theorem part372_ok : part372.test leaf = true := by decide +kernel
theorem part373_ok : part373.test leaf = true := by decide +kernel
theorem part374_ok : part374.test leaf = true := by decide +kernel
theorem part375_ok : part375.test leaf = true := by decide +kernel
theorem part376_ok : part376.test leaf = true := by decide +kernel
theorem part377_ok : part377.test leaf = true := by decide +kernel
theorem part378_ok : part378.test leaf = true := by decide +kernel
theorem part379_ok : part379.test leaf = true := by decide +kernel
theorem part380_ok : part380.test leaf = true := by decide +kernel
theorem part381_ok : part381.test leaf = true := by decide +kernel
theorem part382_ok : part382.test leaf = true := by decide +kernel
theorem part383_ok : part383.test leaf = true := by decide +kernel

end Borcea.LowDegreeCover.FastSix
