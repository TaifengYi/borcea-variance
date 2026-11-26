import Borcea.SmallBank18.Physical

namespace Borcea.LowDegreeCover.SmallBank18

open FiniteCells FiniteExclusions
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async true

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
theorem part150_ok : part150.test checkLeaf=true := by
  decide +kernel
theorem part151_ok : part151.test checkLeaf=true := by
  decide +kernel
theorem part152_ok : part152.test checkLeaf=true := by
  decide +kernel

end Borcea.LowDegreeCover.SmallBank18
