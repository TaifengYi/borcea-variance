import Borcea.FastSix.Physical

namespace Borcea.LowDegreeCover.FastSix
open FiniteCells FastCover

set_option maxRecDepth 32000
set_option maxHeartbeats 0

theorem part348_ok : part348.test leaf = true := by decide +kernel
theorem part349_ok : part349.test leaf = true := by decide +kernel
theorem part350_ok : part350.test leaf = true := by decide +kernel
theorem part351_ok : part351.test leaf = true := by decide +kernel
theorem part352_ok : part352.test leaf = true := by decide +kernel
theorem part353_ok : part353.test leaf = true := by decide +kernel
theorem part354_ok : part354.test leaf = true := by decide +kernel
theorem part355_ok : part355.test leaf = true := by decide +kernel
theorem part356_ok : part356.test leaf = true := by decide +kernel
theorem part357_ok : part357.test leaf = true := by decide +kernel
theorem part358_ok : part358.test leaf = true := by decide +kernel
theorem part359_ok : part359.test leaf = true := by decide +kernel

end Borcea.LowDegreeCover.FastSix
