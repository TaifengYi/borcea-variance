import Borcea.StagedSmallBank16.Physical

namespace Borcea.LowDegreeCover.StagedSmallBank16

open FiniteCells FiniteExclusions
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option Elab.async false

theorem part250_ok : part250.test checkLeaf=true := by
  decide +kernel
theorem part251_ok : part251.test checkLeaf=true := by
  decide +kernel
theorem part252_ok : part252.test checkLeaf=true := by
  decide +kernel
theorem part253_ok : part253.test checkLeaf=true := by
  decide +kernel
theorem part254_ok : part254.test checkLeaf=true := by
  decide +kernel
theorem part255_ok : part255.test checkLeaf=true := by
  decide +kernel
theorem part256_ok : part256.test checkLeaf=true := by
  decide +kernel
theorem part257_ok : part257.test checkLeaf=true := by
  decide +kernel
theorem part258_ok : part258.test checkLeaf=true := by
  decide +kernel
theorem part259_ok : part259.test checkLeaf=true := by
  decide +kernel

end Borcea.LowDegreeCover.StagedSmallBank16
