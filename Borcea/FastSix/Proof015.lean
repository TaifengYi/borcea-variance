import Borcea.FastSix.Physical

namespace Borcea.LowDegreeCover.FastSix
open FiniteCells FastCover

set_option maxRecDepth 32000
set_option maxHeartbeats 0

theorem part180_ok : part180.test leaf = true := by decide +kernel
theorem part181_ok : part181.test leaf = true := by decide +kernel
theorem part182_ok : part182.test leaf = true := by decide +kernel
theorem part183_ok : part183.test leaf = true := by decide +kernel
theorem part184_ok : part184.test leaf = true := by decide +kernel
theorem part185_ok : part185.test leaf = true := by decide +kernel
theorem part186_ok : part186.test leaf = true := by decide +kernel
theorem part187_ok : part187.test leaf = true := by decide +kernel
theorem part188_ok : part188.test leaf = true := by decide +kernel
theorem part189_ok : part189.test leaf = true := by decide +kernel
theorem part190_ok : part190.test leaf = true := by decide +kernel
theorem part191_ok : part191.test leaf = true := by decide +kernel

end Borcea.LowDegreeCover.FastSix
