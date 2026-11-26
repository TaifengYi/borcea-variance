import Borcea.FastSmallBank14.Physical

namespace Borcea.LowDegreeCover.FastSmallBank14

open FiniteCells FiniteExclusions
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option Elab.async true

theorem part128_ok : part128.test checkLeaf=true := by
  decide +kernel
theorem part129_ok : part129.test checkLeaf=true := by
  decide +kernel
theorem part130_ok : part130.test checkLeaf=true := by
  decide +kernel

end Borcea.LowDegreeCover.FastSmallBank14
