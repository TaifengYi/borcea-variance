import Borcea.SmallBank23.Physical

namespace Borcea.LowDegreeCover.SmallBank23

open FiniteCells FiniteExclusions
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

theorem part039_ok : part039.test checkLeaf=true := by decide +kernel
theorem part040_ok : part040.test checkLeaf=true := by decide +kernel
theorem part041_ok : part041.test checkLeaf=true := by decide +kernel
theorem part042_ok : part042.test checkLeaf=true := by decide +kernel
theorem part043_ok : part043.test checkLeaf=true := by decide +kernel
theorem part044_ok : part044.test checkLeaf=true := by decide +kernel
theorem part045_ok : part045.test checkLeaf=true := by decide +kernel
theorem part046_ok : part046.test checkLeaf=true := by decide +kernel
theorem part047_ok : part047.test checkLeaf=true := by decide +kernel
theorem part048_ok : part048.test checkLeaf=true := by decide +kernel
theorem part049_ok : part049.test checkLeaf=true := by decide +kernel
theorem part050_ok : part050.test checkLeaf=true := by decide +kernel
theorem part051_ok : part051.test checkLeaf=true := by decide +kernel

end Borcea.LowDegreeCover.SmallBank23
