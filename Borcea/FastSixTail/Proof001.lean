import Borcea.FastSixTail.Physical

namespace Borcea.LowDegreeCover.FastSixTail
open FiniteCells FastCover

set_option maxRecDepth 32000
set_option maxHeartbeats 0

theorem part012_ok : part012.test leaf = true := by decide +kernel
theorem part013_ok : part013.test leaf = true := by decide +kernel
theorem part014_ok : part014.test leaf = true := by decide +kernel
theorem part015_ok : part015.test leaf = true := by decide +kernel
theorem part016_ok : part016.test leaf = true := by decide +kernel
theorem part017_ok : part017.test leaf = true := by decide +kernel
theorem part018_ok : part018.test leaf = true := by decide +kernel
theorem part019_ok : part019.test leaf = true := by decide +kernel
theorem part020_ok : part020.test leaf = true := by decide +kernel
theorem part021_ok : part021.test leaf = true := by decide +kernel
theorem part022_ok : part022.test leaf = true := by decide +kernel
theorem part023_ok : part023.test leaf = true := by decide +kernel

end Borcea.LowDegreeCover.FastSixTail
