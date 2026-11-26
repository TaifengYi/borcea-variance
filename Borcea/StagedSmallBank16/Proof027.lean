import Borcea.StagedSmallBank16.Physical

namespace Borcea.LowDegreeCover.StagedSmallBank16

open FiniteCells FiniteExclusions
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option Elab.async false

theorem part270_ok : part270.test checkLeaf=true := by
  decide +kernel
theorem part271_ok : part271.test checkLeaf=true := by
  decide +kernel
theorem part272_ok : part272.test checkLeaf=true := by
  decide +kernel
theorem part273_ok : part273.test checkLeaf=true := by
  decide +kernel
theorem part274_ok : part274.test checkLeaf=true := by
  decide +kernel
theorem part275_ok : part275.test checkLeaf=true := by
  decide +kernel
theorem part276_ok : part276.test checkLeaf=true := by
  decide +kernel
theorem part277_ok : part277.test checkLeaf=true := by
  decide +kernel
theorem part278_ok : part278.test checkLeaf=true := by
  decide +kernel
theorem part279_ok : part279.test checkLeaf=true := by
  decide +kernel

end Borcea.LowDegreeCover.StagedSmallBank16
