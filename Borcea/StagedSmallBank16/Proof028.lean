import Borcea.StagedSmallBank16.Physical

namespace Borcea.LowDegreeCover.StagedSmallBank16

open FiniteCells FiniteExclusions
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option Elab.async false

theorem part280_ok : part280.test checkLeaf=true := by
  decide +kernel
theorem part281_ok : part281.test checkLeaf=true := by
  decide +kernel
theorem part282_ok : part282.test checkLeaf=true := by
  decide +kernel
theorem part283_ok : part283.test checkLeaf=true := by
  decide +kernel
theorem part284_ok : part284.test checkLeaf=true := by
  decide +kernel
theorem part285_ok : part285.test checkLeaf=true := by
  decide +kernel
theorem part286_ok : part286.test checkLeaf=true := by
  decide +kernel
theorem part287_ok : part287.test checkLeaf=true := by
  decide +kernel
theorem part288_ok : part288.test checkLeaf=true := by
  decide +kernel
theorem part289_ok : part289.test checkLeaf=true := by
  decide +kernel

end Borcea.LowDegreeCover.StagedSmallBank16
