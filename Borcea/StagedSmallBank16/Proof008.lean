import Borcea.StagedSmallBank16.Physical

namespace Borcea.LowDegreeCover.StagedSmallBank16

open FiniteCells FiniteExclusions
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option Elab.async false

theorem part080_ok : part080.test checkLeaf=true := by
  decide +kernel
theorem part081_ok : part081.test checkLeaf=true := by
  decide +kernel
theorem part082_ok : part082.test checkLeaf=true := by
  decide +kernel
theorem part083_ok : part083.test checkLeaf=true := by
  decide +kernel
theorem part084_ok : part084.test checkLeaf=true := by
  decide +kernel
theorem part085_ok : part085.test checkLeaf=true := by
  decide +kernel
theorem part086_ok : part086.test checkLeaf=true := by
  decide +kernel
theorem part087_ok : part087.test checkLeaf=true := by
  decide +kernel
theorem part088_ok : part088.test checkLeaf=true := by
  decide +kernel
theorem part089_ok : part089.test checkLeaf=true := by
  decide +kernel

end Borcea.LowDegreeCover.StagedSmallBank16
