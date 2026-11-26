import Borcea.SmallBank9.Physical

namespace Borcea.LowDegreeCover.SmallBank9

open FiniteCells FiniteExclusions
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

theorem part368_ok : part368.test checkLeaf=true := by
  decide +kernel
theorem part369_ok : part369.test checkLeaf=true := by
  decide +kernel
theorem part370_ok : part370.test checkLeaf=true := by
  decide +kernel
theorem part371_ok : part371.test checkLeaf=true := by
  decide +kernel

end Borcea.LowDegreeCover.SmallBank9
