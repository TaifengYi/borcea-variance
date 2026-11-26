import Borcea.SmallBank19.Physical

namespace Borcea.LowDegreeCover.SmallBank19

open FiniteCells FiniteExclusions
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

theorem part224_ok : part224.test checkLeaf=true := by decide +kernel
theorem part225_ok : part225.test checkLeaf=true := by decide +kernel
theorem part226_ok : part226.test checkLeaf=true := by decide +kernel
theorem part227_ok : part227.test checkLeaf=true := by decide +kernel
theorem part228_ok : part228.test checkLeaf=true := by decide +kernel
theorem part229_ok : part229.test checkLeaf=true := by decide +kernel
theorem part230_ok : part230.test checkLeaf=true := by decide +kernel
theorem part231_ok : part231.test checkLeaf=true := by decide +kernel

end Borcea.LowDegreeCover.SmallBank19
