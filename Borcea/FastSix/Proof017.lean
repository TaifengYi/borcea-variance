import Borcea.FastSix.Physical

namespace Borcea.LowDegreeCover.FastSix
open FiniteCells FastCover

set_option maxRecDepth 32000
set_option maxHeartbeats 0

theorem part204_ok : part204.test leaf = true := by decide +kernel
theorem part205_ok : part205.test leaf = true := by decide +kernel
theorem part206_ok : part206.test leaf = true := by decide +kernel
theorem part207_ok : part207.test leaf = true := by decide +kernel
theorem part208_ok : part208.test leaf = true := by decide +kernel
theorem part209_ok : part209.test leaf = true := by decide +kernel
theorem part210_ok : part210.test leaf = true := by decide +kernel
theorem part211_ok : part211.test leaf = true := by decide +kernel
theorem part212_ok : part212.test leaf = true := by decide +kernel
theorem part213_ok : part213.test leaf = true := by decide +kernel
theorem part214_ok : part214.test leaf = true := by decide +kernel
theorem part215_ok : part215.test leaf = true := by decide +kernel

end Borcea.LowDegreeCover.FastSix
