import Borcea.FastSixTail.Physical

namespace Borcea.LowDegreeCover.FastSixTail
open FiniteCells FastCover

set_option maxRecDepth 32000
set_option maxHeartbeats 0

theorem part060_ok : part060.test leaf = true := by decide +kernel
theorem part061_ok : part061.test leaf = true := by decide +kernel
theorem part062_ok : part062.test leaf = true := by decide +kernel
theorem part063_ok : part063.test leaf = true := by decide +kernel
theorem part064_ok : part064.test leaf = true := by decide +kernel
theorem part065_ok : part065.test leaf = true := by decide +kernel
theorem part066_ok : part066.test leaf = true := by decide +kernel
theorem part067_ok : part067.test leaf = true := by decide +kernel
theorem part068_ok : part068.test leaf = true := by decide +kernel
theorem part069_ok : part069.test leaf = true := by decide +kernel
theorem part070_ok : part070.test leaf = true := by decide +kernel
theorem part071_ok : part071.test leaf = true := by decide +kernel

end Borcea.LowDegreeCover.FastSixTail
