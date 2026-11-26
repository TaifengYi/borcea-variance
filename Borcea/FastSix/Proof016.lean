import Borcea.FastSix.Physical

namespace Borcea.LowDegreeCover.FastSix
open FiniteCells FastCover

set_option maxRecDepth 32000
set_option maxHeartbeats 0

theorem part192_ok : part192.test leaf = true := by decide +kernel
theorem part193_ok : part193.test leaf = true := by decide +kernel
theorem part194_ok : part194.test leaf = true := by decide +kernel
theorem part195_ok : part195.test leaf = true := by decide +kernel
theorem part196_ok : part196.test leaf = true := by decide +kernel
theorem part197_ok : part197.test leaf = true := by decide +kernel
theorem part198_ok : part198.test leaf = true := by decide +kernel
theorem part199_ok : part199.test leaf = true := by decide +kernel
theorem part200_ok : part200.test leaf = true := by decide +kernel
theorem part201_ok : part201.test leaf = true := by decide +kernel
theorem part202_ok : part202.test leaf = true := by decide +kernel
theorem part203_ok : part203.test leaf = true := by decide +kernel

end Borcea.LowDegreeCover.FastSix
