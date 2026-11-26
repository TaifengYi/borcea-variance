import Borcea.PrunedBank11.Physical

namespace Borcea.LowDegreeCover.PrunedBank11

open FiniteCells FiniteExclusions
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

theorem part300_ok : part300.test checkLeaf=true := by
  decide +kernel
theorem part301_ok : part301.test checkLeaf=true := by
  decide +kernel
theorem part302_ok : part302.test checkLeaf=true := by
  decide +kernel
theorem part303_ok : part303.test checkLeaf=true := by
  decide +kernel
theorem part304_ok : part304.test checkLeaf=true := by
  decide +kernel
theorem part305_ok : part305.test checkLeaf=true := by
  decide +kernel
theorem part306_ok : part306.test checkLeaf=true := by
  decide +kernel
theorem part307_ok : part307.test checkLeaf=true := by
  decide +kernel
theorem part308_ok : part308.test checkLeaf=true := by
  decide +kernel
theorem part309_ok : part309.test checkLeaf=true := by
  decide +kernel

end Borcea.LowDegreeCover.PrunedBank11
