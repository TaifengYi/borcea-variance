import Borcea.StagedSmallBank16.Physical

namespace Borcea.LowDegreeCover.StagedSmallBank16

open FiniteCells FiniteExclusions
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option Elab.async false

theorem part190_ok : part190.test checkLeaf=true := by
  decide +kernel
theorem part191_ok : part191.test checkLeaf=true := by
  decide +kernel
theorem part192_ok : part192.test checkLeaf=true := by
  decide +kernel
theorem part193_ok : part193.test checkLeaf=true := by
  decide +kernel
theorem part194_ok : part194.test checkLeaf=true := by
  decide +kernel
theorem part195_ok : part195.test checkLeaf=true := by
  decide +kernel
theorem part196_ok : part196.test checkLeaf=true := by
  decide +kernel
theorem part197_ok : part197.test checkLeaf=true := by
  decide +kernel
theorem part198_ok : part198.test checkLeaf=true := by
  decide +kernel
theorem part199_ok : part199.test checkLeaf=true := by
  decide +kernel

end Borcea.LowDegreeCover.StagedSmallBank16
