import Borcea.StagedSmallBank16.Physical

namespace Borcea.LowDegreeCover.StagedSmallBank16

open FiniteCells FiniteExclusions
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option Elab.async false

theorem part020_ok : part020.test checkLeaf=true := by
  decide +kernel
theorem part021_ok : part021.test checkLeaf=true := by
  decide +kernel
theorem part022_ok : part022.test checkLeaf=true := by
  decide +kernel
theorem part023_ok : part023.test checkLeaf=true := by
  decide +kernel
theorem part024_ok : part024.test checkLeaf=true := by
  decide +kernel
theorem part025_ok : part025.test checkLeaf=true := by
  decide +kernel
theorem part026_ok : part026.test checkLeaf=true := by
  decide +kernel
theorem part027_ok : part027.test checkLeaf=true := by
  decide +kernel
theorem part028_ok : part028.test checkLeaf=true := by
  decide +kernel
theorem part029_ok : part029.test checkLeaf=true := by
  decide +kernel

end Borcea.LowDegreeCover.StagedSmallBank16
