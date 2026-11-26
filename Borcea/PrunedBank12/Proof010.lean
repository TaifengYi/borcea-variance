import Borcea.PrunedBank12.Physical

namespace Borcea.LowDegreeCover.PrunedBank12

open FiniteCells FiniteExclusions
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

theorem part100_ok : part100.test checkLeaf=true := by
  decide +kernel
theorem part101_ok : part101.test checkLeaf=true := by
  decide +kernel
theorem part102_ok : part102.test checkLeaf=true := by
  decide +kernel
theorem part103_ok : part103.test checkLeaf=true := by
  decide +kernel
theorem part104_ok : part104.test checkLeaf=true := by
  decide +kernel
theorem part105_ok : part105.test checkLeaf=true := by
  decide +kernel
theorem part106_ok : part106.test checkLeaf=true := by
  decide +kernel
theorem part107_ok : part107.test checkLeaf=true := by
  decide +kernel
theorem part108_ok : part108.test checkLeaf=true := by
  decide +kernel
theorem part109_ok : part109.test checkLeaf=true := by
  decide +kernel

end Borcea.LowDegreeCover.PrunedBank12
