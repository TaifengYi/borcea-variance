import Borcea.SmallBank15.Physical

namespace Borcea.LowDegreeCover.SmallBank15

open FiniteCells FiniteExclusions
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

theorem part310_ok : part310.test checkLeaf=true := by decide +kernel
theorem part311_ok : part311.test checkLeaf=true := by decide +kernel
theorem part312_ok : part312.test checkLeaf=true := by decide +kernel
theorem part313_ok : part313.test checkLeaf=true := by decide +kernel
theorem part314_ok : part314.test checkLeaf=true := by decide +kernel
theorem part315_ok : part315.test checkLeaf=true := by decide +kernel
theorem part316_ok : part316.test checkLeaf=true := by decide +kernel
theorem part317_ok : part317.test checkLeaf=true := by decide +kernel
theorem part318_ok : part318.test checkLeaf=true := by decide +kernel
theorem part319_ok : part319.test checkLeaf=true := by decide +kernel

end Borcea.LowDegreeCover.SmallBank15
