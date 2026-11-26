import Borcea.FastSixTail.Physical

namespace Borcea.LowDegreeCover.FastSixTail
open FiniteCells FastCover

set_option maxRecDepth 32000
set_option maxHeartbeats 0

theorem part000_ok : part000.test leaf = true := by decide +kernel
theorem part001_ok : part001.test leaf = true := by decide +kernel
theorem part002_ok : part002.test leaf = true := by decide +kernel
theorem part003_ok : part003.test leaf = true := by decide +kernel
theorem part004_ok : part004.test leaf = true := by decide +kernel
theorem part005_ok : part005.test leaf = true := by decide +kernel
theorem part006_ok : part006.test leaf = true := by decide +kernel
theorem part007_ok : part007.test leaf = true := by decide +kernel
theorem part008_ok : part008.test leaf = true := by decide +kernel
theorem part009_ok : part009.test leaf = true := by decide +kernel
theorem part010_ok : part010.test leaf = true := by decide +kernel
theorem part011_ok : part011.test leaf = true := by decide +kernel

end Borcea.LowDegreeCover.FastSixTail
