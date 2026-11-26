import Borcea.FastSix.Physical

namespace Borcea.LowDegreeCover.FastSix
open FiniteCells FastCover

set_option maxRecDepth 32000
set_option maxHeartbeats 0

theorem part288_ok : part288.test leaf = true := by decide +kernel
theorem part289_ok : part289.test leaf = true := by decide +kernel
theorem part290_ok : part290.test leaf = true := by decide +kernel
theorem part291_ok : part291.test leaf = true := by decide +kernel
theorem part292_ok : part292.test leaf = true := by decide +kernel
theorem part293_ok : part293.test leaf = true := by decide +kernel
theorem part294_ok : part294.test leaf = true := by decide +kernel
theorem part295_ok : part295.test leaf = true := by decide +kernel
theorem part296_ok : part296.test leaf = true := by decide +kernel
theorem part297_ok : part297.test leaf = true := by decide +kernel
theorem part298_ok : part298.test leaf = true := by decide +kernel
theorem part299_ok : part299.test leaf = true := by decide +kernel

end Borcea.LowDegreeCover.FastSix
