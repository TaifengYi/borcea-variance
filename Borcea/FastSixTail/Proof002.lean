import Borcea.FastSixTail.Physical

namespace Borcea.LowDegreeCover.FastSixTail
open FiniteCells FastCover

set_option maxRecDepth 32000
set_option maxHeartbeats 0

theorem part024_ok : part024.test leaf = true := by decide +kernel
theorem part025_ok : part025.test leaf = true := by decide +kernel
theorem part026_ok : part026.test leaf = true := by decide +kernel
theorem part027_ok : part027.test leaf = true := by decide +kernel
theorem part028_ok : part028.test leaf = true := by decide +kernel
theorem part029_ok : part029.test leaf = true := by decide +kernel
theorem part030_ok : part030.test leaf = true := by decide +kernel
theorem part031_ok : part031.test leaf = true := by decide +kernel
theorem part032_ok : part032.test leaf = true := by decide +kernel
theorem part033_ok : part033.test leaf = true := by decide +kernel
theorem part034_ok : part034.test leaf = true := by decide +kernel
theorem part035_ok : part035.test leaf = true := by decide +kernel

end Borcea.LowDegreeCover.FastSixTail
