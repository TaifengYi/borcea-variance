import Borcea.FastSix.Physical

namespace Borcea.LowDegreeCover.FastSix
open FiniteCells FastCover

set_option maxRecDepth 32000
set_option maxHeartbeats 0

theorem part168_ok : part168.test leaf = true := by decide +kernel
theorem part169_ok : part169.test leaf = true := by decide +kernel
theorem part170_ok : part170.test leaf = true := by decide +kernel
theorem part171_ok : part171.test leaf = true := by decide +kernel
theorem part172_ok : part172.test leaf = true := by decide +kernel
theorem part173_ok : part173.test leaf = true := by decide +kernel
theorem part174_ok : part174.test leaf = true := by decide +kernel
theorem part175_ok : part175.test leaf = true := by decide +kernel
theorem part176_ok : part176.test leaf = true := by decide +kernel
theorem part177_ok : part177.test leaf = true := by decide +kernel
theorem part178_ok : part178.test leaf = true := by decide +kernel
theorem part179_ok : part179.test leaf = true := by decide +kernel

end Borcea.LowDegreeCover.FastSix
