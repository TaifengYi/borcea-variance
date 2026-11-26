import Borcea.StagedSmallBank16.Physical

namespace Borcea.LowDegreeCover.StagedSmallBank16

open FiniteCells FiniteExclusions
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option Elab.async false

theorem part140_ok : part140.test checkLeaf=true := by
  decide +kernel
theorem part141_ok : part141.test checkLeaf=true := by
  decide +kernel
theorem part142_ok : part142.test checkLeaf=true := by
  decide +kernel
theorem part143_ok : part143.test checkLeaf=true := by
  decide +kernel
theorem part144_ok : part144.test checkLeaf=true := by
  decide +kernel
theorem part145_ok : part145.test checkLeaf=true := by
  decide +kernel
theorem part146_ok : part146.test checkLeaf=true := by
  decide +kernel
theorem part147_ok : part147.test checkLeaf=true := by
  decide +kernel
theorem part148_ok : part148.test checkLeaf=true := by
  decide +kernel
theorem part149_ok : part149.test checkLeaf=true := by
  decide +kernel

end Borcea.LowDegreeCover.StagedSmallBank16
