import Borcea.PrunedBank13.Physical

namespace Borcea.LowDegreeCover.PrunedBank13

open FiniteCells FiniteExclusions
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

theorem part240_ok : part240.test checkLeaf=true := by
  decide +kernel
theorem part241_ok : part241.test checkLeaf=true := by
  decide +kernel
theorem part242_ok : part242.test checkLeaf=true := by
  decide +kernel
theorem part243_ok : part243.test checkLeaf=true := by
  decide +kernel
theorem part244_ok : part244.test checkLeaf=true := by
  decide +kernel
theorem part245_ok : part245.test checkLeaf=true := by
  decide +kernel
theorem part246_ok : part246.test checkLeaf=true := by
  decide +kernel
theorem part247_ok : part247.test checkLeaf=true := by
  decide +kernel
theorem part248_ok : part248.test checkLeaf=true := by
  decide +kernel
theorem part249_ok : part249.test checkLeaf=true := by
  decide +kernel

end Borcea.LowDegreeCover.PrunedBank13
