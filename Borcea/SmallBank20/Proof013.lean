import Borcea.SmallBank20.Physical

namespace Borcea.LowDegreeCover.SmallBank20

open FiniteCells FiniteExclusions
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

theorem part208_ok : part208.test checkLeaf=true := by decide +kernel
theorem part209_ok : part209.test checkLeaf=true := by decide +kernel
theorem part210_ok : part210.test checkLeaf=true := by decide +kernel

end Borcea.LowDegreeCover.SmallBank20
