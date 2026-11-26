import Borcea.StagedSmallBank16.Physical

namespace Borcea.LowDegreeCover.StagedSmallBank16

open FiniteCells FiniteExclusions
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option Elab.async false

theorem part170_ok : part170.test checkLeaf=true := by
  decide +kernel
theorem part171_ok : part171.test checkLeaf=true := by
  decide +kernel
theorem part172_ok : part172.test checkLeaf=true := by
  decide +kernel
theorem part173_ok : part173.test checkLeaf=true := by
  decide +kernel
theorem part174_ok : part174.test checkLeaf=true := by
  decide +kernel
theorem part175_ok : part175.test checkLeaf=true := by
  decide +kernel
theorem part176_ok : part176.test checkLeaf=true := by
  decide +kernel
theorem part177_ok : part177.test checkLeaf=true := by
  decide +kernel
theorem part178_ok : part178.test checkLeaf=true := by
  decide +kernel
theorem part179_ok : part179.test checkLeaf=true := by
  decide +kernel

end Borcea.LowDegreeCover.StagedSmallBank16
