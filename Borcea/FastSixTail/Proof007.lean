import Borcea.FastSixTail.Physical

namespace Borcea.LowDegreeCover.FastSixTail
open FiniteCells FastCover

set_option maxRecDepth 32000
set_option maxHeartbeats 0

theorem part084_ok : part084.test leaf = true := by decide +kernel
theorem part085_ok : part085.test leaf = true := by decide +kernel
theorem part086_ok : part086.test leaf = true := by decide +kernel
theorem part087_ok : part087.test leaf = true := by decide +kernel
theorem part088_ok : part088.test leaf = true := by decide +kernel
theorem part089_ok : part089.test leaf = true := by decide +kernel
theorem part090_ok : part090.test leaf = true := by decide +kernel
theorem part091_ok : part091.test leaf = true := by decide +kernel
theorem part092_ok : part092.test leaf = true := by decide +kernel
theorem part093_ok : part093.test leaf = true := by decide +kernel
theorem part094_ok : part094.test leaf = true := by decide +kernel
theorem part095_ok : part095.test leaf = true := by decide +kernel

end Borcea.LowDegreeCover.FastSixTail
