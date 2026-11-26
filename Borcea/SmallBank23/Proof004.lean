import Borcea.SmallBank23.Physical

namespace Borcea.LowDegreeCover.SmallBank23

open FiniteCells FiniteExclusions
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

theorem part052_ok : part052.test checkLeaf=true := by decide +kernel
theorem part053_ok : part053.test checkLeaf=true := by decide +kernel
theorem part054_ok : part054.test checkLeaf=true := by decide +kernel
theorem part055_ok : part055.test checkLeaf=true := by decide +kernel
theorem part056_ok : part056.test checkLeaf=true := by decide +kernel
theorem part057_ok : part057.test checkLeaf=true := by decide +kernel
theorem part058_ok : part058.test checkLeaf=true := by decide +kernel
theorem part059_ok : part059.test checkLeaf=true := by decide +kernel
theorem part060_ok : part060.test checkLeaf=true := by decide +kernel
theorem part061_ok : part061.test checkLeaf=true := by decide +kernel
theorem part062_ok : part062.test checkLeaf=true := by decide +kernel
theorem part063_ok : part063.test checkLeaf=true := by decide +kernel
theorem part064_ok : part064.test checkLeaf=true := by decide +kernel

end Borcea.LowDegreeCover.SmallBank23
