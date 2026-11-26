import Borcea.PrunedBank12.Physical

namespace Borcea.LowDegreeCover.PrunedBank12

open FiniteCells FiniteExclusions
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

theorem part290_ok : part290.test checkLeaf=true := by
  decide +kernel
theorem part291_ok : part291.test checkLeaf=true := by
  decide +kernel
theorem part292_ok : part292.test checkLeaf=true := by
  decide +kernel
theorem part293_ok : part293.test checkLeaf=true := by
  decide +kernel
theorem part294_ok : part294.test checkLeaf=true := by
  decide +kernel
theorem part295_ok : part295.test checkLeaf=true := by
  decide +kernel
theorem part296_ok : part296.test checkLeaf=true := by
  decide +kernel
theorem part297_ok : part297.test checkLeaf=true := by
  decide +kernel
theorem part298_ok : part298.test checkLeaf=true := by
  decide +kernel
theorem part299_ok : part299.test checkLeaf=true := by
  decide +kernel

end Borcea.LowDegreeCover.PrunedBank12
