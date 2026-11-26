import Borcea.FastSix.Physical

namespace Borcea.LowDegreeCover.FastSix
open FiniteCells FastCover

set_option maxRecDepth 32000
set_option maxHeartbeats 0

theorem part324_ok : part324.test leaf = true := by decide +kernel
theorem part325_ok : part325.test leaf = true := by decide +kernel
theorem part326_ok : part326.test leaf = true := by decide +kernel
theorem part327_ok : part327.test leaf = true := by decide +kernel
theorem part328_ok : part328.test leaf = true := by decide +kernel
theorem part329_ok : part329.test leaf = true := by decide +kernel
theorem part330_ok : part330.test leaf = true := by decide +kernel
theorem part331_ok : part331.test leaf = true := by decide +kernel
theorem part332_ok : part332.test leaf = true := by decide +kernel
theorem part333_ok : part333.test leaf = true := by decide +kernel
theorem part334_ok : part334.test leaf = true := by decide +kernel
theorem part335_ok : part335.test leaf = true := by decide +kernel

end Borcea.LowDegreeCover.FastSix
