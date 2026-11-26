import Borcea.FastSix.Physical

namespace Borcea.LowDegreeCover.FastSix
open FiniteCells FastCover

set_option maxRecDepth 32000
set_option maxHeartbeats 0

theorem part312_ok : part312.test leaf = true := by decide +kernel
theorem part313_ok : part313.test leaf = true := by decide +kernel
theorem part314_ok : part314.test leaf = true := by decide +kernel
theorem part315_ok : part315.test leaf = true := by decide +kernel
theorem part316_ok : part316.test leaf = true := by decide +kernel
theorem part317_ok : part317.test leaf = true := by decide +kernel
theorem part318_ok : part318.test leaf = true := by decide +kernel
theorem part319_ok : part319.test leaf = true := by decide +kernel
theorem part320_ok : part320.test leaf = true := by decide +kernel
theorem part321_ok : part321.test leaf = true := by decide +kernel
theorem part322_ok : part322.test leaf = true := by decide +kernel
theorem part323_ok : part323.test leaf = true := by decide +kernel

end Borcea.LowDegreeCover.FastSix
