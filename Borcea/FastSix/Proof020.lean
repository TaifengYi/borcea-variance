import Borcea.FastSix.Physical

namespace Borcea.LowDegreeCover.FastSix
open FiniteCells FastCover

set_option maxRecDepth 32000
set_option maxHeartbeats 0

theorem part240_ok : part240.test leaf = true := by decide +kernel
theorem part241_ok : part241.test leaf = true := by decide +kernel
theorem part242_ok : part242.test leaf = true := by decide +kernel
theorem part243_ok : part243.test leaf = true := by decide +kernel
theorem part244_ok : part244.test leaf = true := by decide +kernel
theorem part245_ok : part245.test leaf = true := by decide +kernel
theorem part246_ok : part246.test leaf = true := by decide +kernel
theorem part247_ok : part247.test leaf = true := by decide +kernel
theorem part248_ok : part248.test leaf = true := by decide +kernel
theorem part249_ok : part249.test leaf = true := by decide +kernel
theorem part250_ok : part250.test leaf = true := by decide +kernel
theorem part251_ok : part251.test leaf = true := by decide +kernel

end Borcea.LowDegreeCover.FastSix
