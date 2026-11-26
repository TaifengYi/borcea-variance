import Borcea.FastSix.Physical

namespace Borcea.LowDegreeCover.FastSix
open FiniteCells FastCover

set_option maxRecDepth 32000
set_option maxHeartbeats 0

theorem part252_ok : part252.test leaf = true := by decide +kernel
theorem part253_ok : part253.test leaf = true := by decide +kernel
theorem part254_ok : part254.test leaf = true := by decide +kernel
theorem part255_ok : part255.test leaf = true := by decide +kernel
theorem part256_ok : part256.test leaf = true := by decide +kernel
theorem part257_ok : part257.test leaf = true := by decide +kernel
theorem part258_ok : part258.test leaf = true := by decide +kernel
theorem part259_ok : part259.test leaf = true := by decide +kernel
theorem part260_ok : part260.test leaf = true := by decide +kernel
theorem part261_ok : part261.test leaf = true := by decide +kernel
theorem part262_ok : part262.test leaf = true := by decide +kernel
theorem part263_ok : part263.test leaf = true := by decide +kernel

end Borcea.LowDegreeCover.FastSix
