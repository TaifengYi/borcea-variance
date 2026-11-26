import Borcea.FastSixTail.Physical

namespace Borcea.LowDegreeCover.FastSixTail
open FiniteCells FastCover

set_option maxRecDepth 32000
set_option maxHeartbeats 0

theorem part048_ok : part048.test leaf = true := by decide +kernel
theorem part049_ok : part049.test leaf = true := by decide +kernel
theorem part050_ok : part050.test leaf = true := by decide +kernel
theorem part051_ok : part051.test leaf = true := by decide +kernel
theorem part052_ok : part052.test leaf = true := by decide +kernel
theorem part053_ok : part053.test leaf = true := by decide +kernel
theorem part054_ok : part054.test leaf = true := by decide +kernel
theorem part055_ok : part055.test leaf = true := by decide +kernel
theorem part056_ok : part056.test leaf = true := by decide +kernel
theorem part057_ok : part057.test leaf = true := by decide +kernel
theorem part058_ok : part058.test leaf = true := by decide +kernel
theorem part059_ok : part059.test leaf = true := by decide +kernel

end Borcea.LowDegreeCover.FastSixTail
