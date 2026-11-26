import Borcea.SmallBank23.Physical

namespace Borcea.LowDegreeCover.SmallBank23

open FiniteCells FiniteExclusions
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

theorem part104_ok : part104.test checkLeaf=true := by decide +kernel
theorem part105_ok : part105.test checkLeaf=true := by decide +kernel
theorem part106_ok : part106.test checkLeaf=true := by decide +kernel
theorem part107_ok : part107.test checkLeaf=true := by decide +kernel
theorem part108_ok : part108.test checkLeaf=true := by decide +kernel
theorem part109_ok : part109.test checkLeaf=true := by decide +kernel
theorem part110_ok : part110.test checkLeaf=true := by decide +kernel
theorem part111_ok : part111.test checkLeaf=true := by decide +kernel
theorem part112_ok : part112.test checkLeaf=true := by decide +kernel
theorem part113_ok : part113.test checkLeaf=true := by decide +kernel
theorem part114_ok : part114.test checkLeaf=true := by decide +kernel
theorem part115_ok : part115.test checkLeaf=true := by decide +kernel
theorem part116_ok : part116.test checkLeaf=true := by decide +kernel

end Borcea.LowDegreeCover.SmallBank23
