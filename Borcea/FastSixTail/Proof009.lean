import Borcea.FastSixTail.Physical

namespace Borcea.LowDegreeCover.FastSixTail
open FiniteCells FastCover

set_option maxRecDepth 32000
set_option maxHeartbeats 0

theorem part108_ok : part108.test leaf = true := by decide +kernel
theorem part109_ok : part109.test leaf = true := by decide +kernel
theorem part110_ok : part110.test leaf = true := by decide +kernel
theorem part111_ok : part111.test leaf = true := by decide +kernel
theorem part112_ok : part112.test leaf = true := by decide +kernel
theorem part113_ok : part113.test leaf = true := by decide +kernel
theorem part114_ok : part114.test leaf = true := by decide +kernel
theorem part115_ok : part115.test leaf = true := by decide +kernel
theorem part116_ok : part116.test leaf = true := by decide +kernel
theorem part117_ok : part117.test leaf = true := by decide +kernel
theorem part118_ok : part118.test leaf = true := by decide +kernel
theorem part119_ok : part119.test leaf = true := by decide +kernel

end Borcea.LowDegreeCover.FastSixTail
