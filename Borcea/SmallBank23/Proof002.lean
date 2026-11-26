import Borcea.SmallBank23.Physical

namespace Borcea.LowDegreeCover.SmallBank23

open FiniteCells FiniteExclusions
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

theorem part026_ok : part026.test checkLeaf=true := by decide +kernel
theorem part027_ok : part027.test checkLeaf=true := by decide +kernel
theorem part028_ok : part028.test checkLeaf=true := by decide +kernel
theorem part029_ok : part029.test checkLeaf=true := by decide +kernel
theorem part030_ok : part030.test checkLeaf=true := by decide +kernel
theorem part031_ok : part031.test checkLeaf=true := by decide +kernel
theorem part032_ok : part032.test checkLeaf=true := by decide +kernel
theorem part033_ok : part033.test checkLeaf=true := by decide +kernel
theorem part034_ok : part034.test checkLeaf=true := by decide +kernel
theorem part035_ok : part035.test checkLeaf=true := by decide +kernel
theorem part036_ok : part036.test checkLeaf=true := by decide +kernel
theorem part037_ok : part037.test checkLeaf=true := by decide +kernel
theorem part038_ok : part038.test checkLeaf=true := by decide +kernel

end Borcea.LowDegreeCover.SmallBank23
