import Borcea.FastSix.Physical

namespace Borcea.LowDegreeCover.FastSix
open FiniteCells FastCover

set_option maxRecDepth 32000
set_option maxHeartbeats 0

theorem part216_ok : part216.test leaf = true := by decide +kernel
theorem part217_ok : part217.test leaf = true := by decide +kernel
theorem part218_ok : part218.test leaf = true := by decide +kernel
theorem part219_ok : part219.test leaf = true := by decide +kernel
theorem part220_ok : part220.test leaf = true := by decide +kernel
theorem part221_ok : part221.test leaf = true := by decide +kernel
theorem part222_ok : part222.test leaf = true := by decide +kernel
theorem part223_ok : part223.test leaf = true := by decide +kernel
theorem part224_ok : part224.test leaf = true := by decide +kernel
theorem part225_ok : part225.test leaf = true := by decide +kernel
theorem part226_ok : part226.test leaf = true := by decide +kernel
theorem part227_ok : part227.test leaf = true := by decide +kernel

end Borcea.LowDegreeCover.FastSix
