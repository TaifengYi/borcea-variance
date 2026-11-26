import Borcea.StagedSmallBank16.Physical

namespace Borcea.LowDegreeCover.StagedSmallBank16

open FiniteCells FiniteExclusions
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option Elab.async false

theorem part180_ok : part180.test checkLeaf=true := by
  decide +kernel
theorem part181_ok : part181.test checkLeaf=true := by
  decide +kernel
theorem part182_ok : part182.test checkLeaf=true := by
  decide +kernel
theorem part183_ok : part183.test checkLeaf=true := by
  decide +kernel
theorem part184_ok : part184.test checkLeaf=true := by
  decide +kernel
theorem part185_ok : part185.test checkLeaf=true := by
  decide +kernel
theorem part186_ok : part186.test checkLeaf=true := by
  decide +kernel
theorem part187_ok : part187.test checkLeaf=true := by
  decide +kernel
theorem part188_ok : part188.test checkLeaf=true := by
  decide +kernel
theorem part189_ok : part189.test checkLeaf=true := by
  decide +kernel

end Borcea.LowDegreeCover.StagedSmallBank16
