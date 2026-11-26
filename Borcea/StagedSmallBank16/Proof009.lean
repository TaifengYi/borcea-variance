import Borcea.StagedSmallBank16.Physical

namespace Borcea.LowDegreeCover.StagedSmallBank16

open FiniteCells FiniteExclusions
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option Elab.async false

theorem part090_ok : part090.test checkLeaf=true := by
  decide +kernel
theorem part091_ok : part091.test checkLeaf=true := by
  decide +kernel
theorem part092_ok : part092.test checkLeaf=true := by
  decide +kernel
theorem part093_ok : part093.test checkLeaf=true := by
  decide +kernel
theorem part094_ok : part094.test checkLeaf=true := by
  decide +kernel
theorem part095_ok : part095.test checkLeaf=true := by
  decide +kernel
theorem part096_ok : part096.test checkLeaf=true := by
  decide +kernel
theorem part097_ok : part097.test checkLeaf=true := by
  decide +kernel
theorem part098_ok : part098.test checkLeaf=true := by
  decide +kernel
theorem part099_ok : part099.test checkLeaf=true := by
  decide +kernel

end Borcea.LowDegreeCover.StagedSmallBank16
