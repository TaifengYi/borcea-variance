import Borcea.FastSixTail.Physical

namespace Borcea.LowDegreeCover.FastSixTail
open FiniteCells FastCover

set_option maxRecDepth 32000
set_option maxHeartbeats 0

theorem part132_ok : part132.test leaf = true := by decide +kernel
theorem part133_ok : part133.test leaf = true := by decide +kernel
theorem part134_ok : part134.test leaf = true := by decide +kernel
theorem part135_ok : part135.test leaf = true := by decide +kernel
theorem part136_ok : part136.test leaf = true := by decide +kernel
theorem part137_ok : part137.test leaf = true := by decide +kernel
theorem part138_ok : part138.test leaf = true := by decide +kernel
theorem part139_ok : part139.test leaf = true := by decide +kernel
theorem part140_ok : part140.test leaf = true := by decide +kernel
theorem part141_ok : part141.test leaf = true := by decide +kernel
theorem part142_ok : part142.test leaf = true := by decide +kernel
theorem part143_ok : part143.test leaf = true := by decide +kernel

end Borcea.LowDegreeCover.FastSixTail
