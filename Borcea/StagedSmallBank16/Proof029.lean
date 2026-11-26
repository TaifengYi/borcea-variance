import Borcea.StagedSmallBank16.Physical

namespace Borcea.LowDegreeCover.StagedSmallBank16

open FiniteCells FiniteExclusions
set_option maxRecDepth 65536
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

end Borcea.LowDegreeCover.StagedSmallBank16
