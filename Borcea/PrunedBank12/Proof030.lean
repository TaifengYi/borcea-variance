import Borcea.PrunedBank12.Physical

namespace Borcea.LowDegreeCover.PrunedBank12

open FiniteCells FiniteExclusions
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

theorem part300_ok : part300.test checkLeaf=true := by
  decide +kernel
theorem part301_ok : part301.test checkLeaf=true := by
  decide +kernel

end Borcea.LowDegreeCover.PrunedBank12
