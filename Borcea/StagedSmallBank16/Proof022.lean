import Borcea.StagedSmallBank16.Physical

namespace Borcea.LowDegreeCover.StagedSmallBank16

open FiniteCells FiniteExclusions
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option Elab.async false

theorem part220_ok : part220.test checkLeaf=true := by
  decide +kernel
theorem part221_ok : part221.test checkLeaf=true := by
  decide +kernel
theorem part222_ok : part222.test checkLeaf=true := by
  decide +kernel
theorem part223_ok : part223.test checkLeaf=true := by
  decide +kernel
theorem part224_ok : part224.test checkLeaf=true := by
  decide +kernel
theorem part225_ok : part225.test checkLeaf=true := by
  decide +kernel
theorem part226_ok : part226.test checkLeaf=true := by
  decide +kernel
theorem part227_ok : part227.test checkLeaf=true := by
  decide +kernel
theorem part228_ok : part228.test checkLeaf=true := by
  decide +kernel
theorem part229_ok : part229.test checkLeaf=true := by
  decide +kernel

end Borcea.LowDegreeCover.StagedSmallBank16
