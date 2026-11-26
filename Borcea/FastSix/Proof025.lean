import Borcea.FastSix.Physical

namespace Borcea.LowDegreeCover.FastSix
open FiniteCells FastCover

set_option maxRecDepth 32000
set_option maxHeartbeats 0

theorem part300_ok : part300.test leaf = true := by decide +kernel
theorem part301_ok : part301.test leaf = true := by decide +kernel
theorem part302_ok : part302.test leaf = true := by decide +kernel
theorem part303_ok : part303.test leaf = true := by decide +kernel
theorem part304_ok : part304.test leaf = true := by decide +kernel
theorem part305_ok : part305.test leaf = true := by decide +kernel
theorem part306_ok : part306.test leaf = true := by decide +kernel
theorem part307_ok : part307.test leaf = true := by decide +kernel
theorem part308_ok : part308.test leaf = true := by decide +kernel
theorem part309_ok : part309.test leaf = true := by decide +kernel
theorem part310_ok : part310.test leaf = true := by decide +kernel
theorem part311_ok : part311.test leaf = true := by decide +kernel

end Borcea.LowDegreeCover.FastSix
