import Borcea.FastSmallBank20.Physical

namespace Borcea.LowDegreeCover.FastSmallBank20

open FiniteCells FiniteExclusions
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option Elab.async true

theorem part072_ok : part072.test checkLeaf=true := by
  decide +kernel
theorem part073_ok : part073.test checkLeaf=true := by
  decide +kernel
theorem part074_ok : part074.test checkLeaf=true := by
  decide +kernel
theorem part075_ok : part075.test checkLeaf=true := by
  decide +kernel
theorem part076_ok : part076.test checkLeaf=true := by
  decide +kernel
theorem part077_ok : part077.test checkLeaf=true := by
  decide +kernel

end Borcea.LowDegreeCover.FastSmallBank20
