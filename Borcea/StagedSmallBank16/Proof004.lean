import Borcea.StagedSmallBank16.Physical

namespace Borcea.LowDegreeCover.StagedSmallBank16

open FiniteCells FiniteExclusions
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option Elab.async false

theorem part040_ok : part040.test checkLeaf=true := by
  decide +kernel
theorem part041_ok : part041.test checkLeaf=true := by
  decide +kernel
theorem part042_ok : part042.test checkLeaf=true := by
  decide +kernel
theorem part043_ok : part043.test checkLeaf=true := by
  decide +kernel
theorem part044_ok : part044.test checkLeaf=true := by
  decide +kernel
theorem part045_ok : part045.test checkLeaf=true := by
  decide +kernel
theorem part046_ok : part046.test checkLeaf=true := by
  decide +kernel
theorem part047_ok : part047.test checkLeaf=true := by
  decide +kernel
theorem part048_ok : part048.test checkLeaf=true := by
  decide +kernel
theorem part049_ok : part049.test checkLeaf=true := by
  decide +kernel

end Borcea.LowDegreeCover.StagedSmallBank16
