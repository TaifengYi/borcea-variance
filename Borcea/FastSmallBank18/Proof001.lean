import Borcea.FastSmallBank18.Physical

namespace Borcea.LowDegreeCover.FastSmallBank18

open FiniteCells FiniteExclusions
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option Elab.async true

theorem part012_ok : part012.test checkLeaf=true := by
  decide +kernel
theorem part013_ok : part013.test checkLeaf=true := by
  decide +kernel
theorem part014_ok : part014.test checkLeaf=true := by
  decide +kernel
theorem part015_ok : part015.test checkLeaf=true := by
  decide +kernel
theorem part016_ok : part016.test checkLeaf=true := by
  decide +kernel
theorem part017_ok : part017.test checkLeaf=true := by
  decide +kernel
theorem part018_ok : part018.test checkLeaf=true := by
  decide +kernel
theorem part019_ok : part019.test checkLeaf=true := by
  decide +kernel
theorem part020_ok : part020.test checkLeaf=true := by
  decide +kernel
theorem part021_ok : part021.test checkLeaf=true := by
  decide +kernel
theorem part022_ok : part022.test checkLeaf=true := by
  decide +kernel
theorem part023_ok : part023.test checkLeaf=true := by
  decide +kernel

end Borcea.LowDegreeCover.FastSmallBank18
