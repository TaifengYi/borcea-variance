import Borcea.FastSix.Physical

namespace Borcea.LowDegreeCover.FastSix
open FiniteCells FastCover

set_option maxRecDepth 32000
set_option maxHeartbeats 0

theorem part384_ok : part384.test leaf = true := by decide +kernel
theorem part385_ok : part385.test leaf = true := by decide +kernel
theorem part386_ok : part386.test leaf = true := by decide +kernel
theorem part387_ok : part387.test leaf = true := by decide +kernel
theorem part388_ok : part388.test leaf = true := by decide +kernel
theorem part389_ok : part389.test leaf = true := by decide +kernel
theorem part390_ok : part390.test leaf = true := by decide +kernel
theorem part391_ok : part391.test leaf = true := by decide +kernel
theorem part392_ok : part392.test leaf = true := by decide +kernel
theorem part393_ok : part393.test leaf = true := by decide +kernel
theorem part394_ok : part394.test leaf = true := by decide +kernel
theorem part395_ok : part395.test leaf = true := by decide +kernel

end Borcea.LowDegreeCover.FastSix
