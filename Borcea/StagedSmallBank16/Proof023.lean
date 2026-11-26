import Borcea.StagedSmallBank16.Physical

namespace Borcea.LowDegreeCover.StagedSmallBank16

open FiniteCells FiniteExclusions
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option Elab.async false

theorem part230_ok : part230.test checkLeaf=true := by
  decide +kernel
theorem part231_ok : part231.test checkLeaf=true := by
  decide +kernel
theorem part232_ok : part232.test checkLeaf=true := by
  decide +kernel
theorem part233_ok : part233.test checkLeaf=true := by
  decide +kernel
theorem part234_ok : part234.test checkLeaf=true := by
  decide +kernel
theorem part235_ok : part235.test checkLeaf=true := by
  decide +kernel
theorem part236_ok : part236.test checkLeaf=true := by
  decide +kernel
theorem part237_ok : part237.test checkLeaf=true := by
  decide +kernel
theorem part238_ok : part238.test checkLeaf=true := by
  decide +kernel
theorem part239_ok : part239.test checkLeaf=true := by
  decide +kernel

end Borcea.LowDegreeCover.StagedSmallBank16
