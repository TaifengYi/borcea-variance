import Borcea.StagedSmallBank16.Physical

namespace Borcea.LowDegreeCover.StagedSmallBank16

open FiniteCells FiniteExclusions
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option Elab.async false

theorem part110_ok : part110.test checkLeaf=true := by
  decide +kernel
theorem part111_ok : part111.test checkLeaf=true := by
  decide +kernel
theorem part112_ok : part112.test checkLeaf=true := by
  decide +kernel
theorem part113_ok : part113.test checkLeaf=true := by
  decide +kernel
theorem part114_ok : part114.test checkLeaf=true := by
  decide +kernel
theorem part115_ok : part115.test checkLeaf=true := by
  decide +kernel
theorem part116_ok : part116.test checkLeaf=true := by
  decide +kernel
theorem part117_ok : part117.test checkLeaf=true := by
  decide +kernel
theorem part118_ok : part118.test checkLeaf=true := by
  decide +kernel
theorem part119_ok : part119.test checkLeaf=true := by
  decide +kernel

end Borcea.LowDegreeCover.StagedSmallBank16
