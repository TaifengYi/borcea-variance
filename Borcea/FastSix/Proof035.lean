import Borcea.FastSix.Physical

namespace Borcea.LowDegreeCover.FastSix
open FiniteCells FastCover

set_option maxRecDepth 32000
set_option maxHeartbeats 0

theorem part420_ok : part420.test leaf = true := by decide +kernel
theorem part421_ok : part421.test leaf = true := by decide +kernel
theorem part422_ok : part422.test leaf = true := by decide +kernel
theorem part423_ok : part423.test leaf = true := by decide +kernel
theorem part424_ok : part424.test leaf = true := by decide +kernel
theorem part425_ok : part425.test leaf = true := by decide +kernel
theorem part426_ok : part426.test leaf = true := by decide +kernel
theorem part427_ok : part427.test leaf = true := by decide +kernel
theorem part428_ok : part428.test leaf = true := by decide +kernel
theorem part429_ok : part429.test leaf = true := by decide +kernel

end Borcea.LowDegreeCover.FastSix
