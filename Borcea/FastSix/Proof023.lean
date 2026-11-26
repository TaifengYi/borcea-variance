import Borcea.FastSix.Physical

namespace Borcea.LowDegreeCover.FastSix
open FiniteCells FastCover

set_option maxRecDepth 32000
set_option maxHeartbeats 0

theorem part276_ok : part276.test leaf = true := by decide +kernel
theorem part277_ok : part277.test leaf = true := by decide +kernel
theorem part278_ok : part278.test leaf = true := by decide +kernel
theorem part279_ok : part279.test leaf = true := by decide +kernel
theorem part280_ok : part280.test leaf = true := by decide +kernel
theorem part281_ok : part281.test leaf = true := by decide +kernel
theorem part282_ok : part282.test leaf = true := by decide +kernel
theorem part283_ok : part283.test leaf = true := by decide +kernel
theorem part284_ok : part284.test leaf = true := by decide +kernel
theorem part285_ok : part285.test leaf = true := by decide +kernel
theorem part286_ok : part286.test leaf = true := by decide +kernel
theorem part287_ok : part287.test leaf = true := by decide +kernel

end Borcea.LowDegreeCover.FastSix
