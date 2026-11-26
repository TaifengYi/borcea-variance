import Borcea.FastSix.Physical

namespace Borcea.LowDegreeCover.FastSix
open FiniteCells FastCover

set_option maxRecDepth 32000
set_option maxHeartbeats 0

theorem part396_ok : part396.test leaf = true := by decide +kernel
theorem part397_ok : part397.test leaf = true := by decide +kernel
theorem part398_ok : part398.test leaf = true := by decide +kernel
theorem part399_ok : part399.test leaf = true := by decide +kernel
theorem part400_ok : part400.test leaf = true := by decide +kernel
theorem part401_ok : part401.test leaf = true := by decide +kernel
theorem part402_ok : part402.test leaf = true := by decide +kernel
theorem part403_ok : part403.test leaf = true := by decide +kernel
theorem part404_ok : part404.test leaf = true := by decide +kernel
theorem part405_ok : part405.test leaf = true := by decide +kernel
theorem part406_ok : part406.test leaf = true := by decide +kernel
theorem part407_ok : part407.test leaf = true := by decide +kernel

end Borcea.LowDegreeCover.FastSix
