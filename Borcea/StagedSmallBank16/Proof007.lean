import Borcea.StagedSmallBank16.Physical

namespace Borcea.LowDegreeCover.StagedSmallBank16

open FiniteCells FiniteExclusions
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option Elab.async false

theorem part070_ok : part070.test checkLeaf=true := by
  decide +kernel
theorem part071_ok : part071.test checkLeaf=true := by
  decide +kernel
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
theorem part078_ok : part078.test checkLeaf=true := by
  decide +kernel
theorem part079_ok : part079.test checkLeaf=true := by
  decide +kernel

end Borcea.LowDegreeCover.StagedSmallBank16
