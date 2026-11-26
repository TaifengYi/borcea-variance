import Borcea.FastSixTail.Physical

namespace Borcea.LowDegreeCover.FastSixTail
open FiniteCells FastCover

set_option maxRecDepth 32000
set_option maxHeartbeats 0

theorem part036_ok : part036.test leaf = true := by decide +kernel
theorem part037_ok : part037.test leaf = true := by decide +kernel
theorem part038_ok : part038.test leaf = true := by decide +kernel
theorem part039_ok : part039.test leaf = true := by decide +kernel
theorem part040_ok : part040.test leaf = true := by decide +kernel
theorem part041_ok : part041.test leaf = true := by decide +kernel
theorem part042_ok : part042.test leaf = true := by decide +kernel
theorem part043_ok : part043.test leaf = true := by decide +kernel
theorem part044_ok : part044.test leaf = true := by decide +kernel
theorem part045_ok : part045.test leaf = true := by decide +kernel
theorem part046_ok : part046.test leaf = true := by decide +kernel
theorem part047_ok : part047.test leaf = true := by decide +kernel

end Borcea.LowDegreeCover.FastSixTail
