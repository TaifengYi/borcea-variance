import Borcea.SmallBank15.Physical

namespace Borcea.LowDegreeCover.SmallBank15

open FiniteCells FiniteExclusions
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

theorem part320_ok : part320.test checkLeaf=true := by decide +kernel
theorem part321_ok : part321.test checkLeaf=true := by decide +kernel
theorem part322_ok : part322.test checkLeaf=true := by decide +kernel
theorem part323_ok : part323.test checkLeaf=true := by decide +kernel
theorem part324_ok : part324.test checkLeaf=true := by decide +kernel
theorem part325_ok : part325.test checkLeaf=true := by decide +kernel

end Borcea.LowDegreeCover.SmallBank15
