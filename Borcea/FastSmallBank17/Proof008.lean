import Borcea.FastSmallBank17.Physical

namespace Borcea.LowDegreeCover.FastSmallBank17

open FiniteCells FiniteExclusions
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option Elab.async true

theorem part096_ok : part096.test checkLeaf=true := by
  decide +kernel
theorem part097_ok : part097.test checkLeaf=true := by
  decide +kernel
theorem part098_ok : part098.test checkLeaf=true := by
  decide +kernel
theorem part099_ok : part099.test checkLeaf=true := by
  decide +kernel
theorem part100_ok : part100.test checkLeaf=true := by
  decide +kernel
theorem part101_ok : part101.test checkLeaf=true := by
  decide +kernel
theorem part102_ok : part102.test checkLeaf=true := by
  decide +kernel
theorem part103_ok : part103.test checkLeaf=true := by
  decide +kernel

end Borcea.LowDegreeCover.FastSmallBank17
