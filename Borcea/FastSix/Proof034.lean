import Borcea.FastSix.Physical

namespace Borcea.LowDegreeCover.FastSix
open FiniteCells FastCover

set_option maxRecDepth 32000
set_option maxHeartbeats 0

theorem part408_ok : part408.test leaf = true := by decide +kernel
theorem part409_ok : part409.test leaf = true := by decide +kernel
theorem part410_ok : part410.test leaf = true := by decide +kernel
theorem part411_ok : part411.test leaf = true := by decide +kernel
theorem part412_ok : part412.test leaf = true := by decide +kernel
theorem part413_ok : part413.test leaf = true := by decide +kernel
theorem part414_ok : part414.test leaf = true := by decide +kernel
theorem part415_ok : part415.test leaf = true := by decide +kernel
theorem part416_ok : part416.test leaf = true := by decide +kernel
theorem part417_ok : part417.test leaf = true := by decide +kernel
theorem part418_ok : part418.test leaf = true := by decide +kernel
theorem part419_ok : part419.test leaf = true := by decide +kernel

end Borcea.LowDegreeCover.FastSix
