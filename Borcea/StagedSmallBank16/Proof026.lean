import Borcea.StagedSmallBank16.Physical

namespace Borcea.LowDegreeCover.StagedSmallBank16

open FiniteCells FiniteExclusions
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option Elab.async false

theorem part260_ok : part260.test checkLeaf=true := by
  decide +kernel
theorem part261_ok : part261.test checkLeaf=true := by
  decide +kernel
theorem part262_ok : part262.test checkLeaf=true := by
  decide +kernel
theorem part263_ok : part263.test checkLeaf=true := by
  decide +kernel
theorem part264_ok : part264.test checkLeaf=true := by
  decide +kernel
theorem part265_ok : part265.test checkLeaf=true := by
  decide +kernel
theorem part266_ok : part266.test checkLeaf=true := by
  decide +kernel
theorem part267_ok : part267.test checkLeaf=true := by
  decide +kernel
theorem part268_ok : part268.test checkLeaf=true := by
  decide +kernel
theorem part269_ok : part269.test checkLeaf=true := by
  decide +kernel

end Borcea.LowDegreeCover.StagedSmallBank16
