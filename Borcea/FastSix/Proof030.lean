import Borcea.FastSix.Physical

namespace Borcea.LowDegreeCover.FastSix
open FiniteCells FastCover

set_option maxRecDepth 32000
set_option maxHeartbeats 0

theorem part360_ok : part360.test leaf = true := by decide +kernel
theorem part361_ok : part361.test leaf = true := by decide +kernel
theorem part362_ok : part362.test leaf = true := by decide +kernel
theorem part363_ok : part363.test leaf = true := by decide +kernel
theorem part364_ok : part364.test leaf = true := by decide +kernel
theorem part365_ok : part365.test leaf = true := by decide +kernel
theorem part366_ok : part366.test leaf = true := by decide +kernel
theorem part367_ok : part367.test leaf = true := by decide +kernel
theorem part368_ok : part368.test leaf = true := by decide +kernel
theorem part369_ok : part369.test leaf = true := by decide +kernel
theorem part370_ok : part370.test leaf = true := by decide +kernel
theorem part371_ok : part371.test leaf = true := by decide +kernel

end Borcea.LowDegreeCover.FastSix
