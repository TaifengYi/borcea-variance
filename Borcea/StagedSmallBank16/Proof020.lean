import Borcea.StagedSmallBank16.Physical

namespace Borcea.LowDegreeCover.StagedSmallBank16

open FiniteCells FiniteExclusions
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option Elab.async false

theorem part200_ok : part200.test checkLeaf=true := by
  decide +kernel
theorem part201_ok : part201.test checkLeaf=true := by
  decide +kernel
theorem part202_ok : part202.test checkLeaf=true := by
  decide +kernel
theorem part203_ok : part203.test checkLeaf=true := by
  decide +kernel
theorem part204_ok : part204.test checkLeaf=true := by
  decide +kernel
theorem part205_ok : part205.test checkLeaf=true := by
  decide +kernel
theorem part206_ok : part206.test checkLeaf=true := by
  decide +kernel
theorem part207_ok : part207.test checkLeaf=true := by
  decide +kernel
theorem part208_ok : part208.test checkLeaf=true := by
  decide +kernel
theorem part209_ok : part209.test checkLeaf=true := by
  decide +kernel

end Borcea.LowDegreeCover.StagedSmallBank16
