import Borcea.FastSix.Physical

namespace Borcea.LowDegreeCover.FastSix
open FiniteCells FastCover

set_option maxRecDepth 32000
set_option maxHeartbeats 0

theorem part156_ok : part156.test leaf = true := by decide +kernel
theorem part157_ok : part157.test leaf = true := by decide +kernel
theorem part158_ok : part158.test leaf = true := by decide +kernel
theorem part159_ok : part159.test leaf = true := by decide +kernel
theorem part160_ok : part160.test leaf = true := by decide +kernel
theorem part161_ok : part161.test leaf = true := by decide +kernel
theorem part162_ok : part162.test leaf = true := by decide +kernel
theorem part163_ok : part163.test leaf = true := by decide +kernel
theorem part164_ok : part164.test leaf = true := by decide +kernel
theorem part165_ok : part165.test leaf = true := by decide +kernel
theorem part166_ok : part166.test leaf = true := by decide +kernel
theorem part167_ok : part167.test leaf = true := by decide +kernel

end Borcea.LowDegreeCover.FastSix
