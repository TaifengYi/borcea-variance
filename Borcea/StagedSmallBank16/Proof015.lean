import Borcea.StagedSmallBank16.Physical

namespace Borcea.LowDegreeCover.StagedSmallBank16

open FiniteCells FiniteExclusions
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option Elab.async false

theorem part150_ok : part150.test checkLeaf=true := by
  decide +kernel
theorem part151_ok : part151.test checkLeaf=true := by
  decide +kernel
theorem part152_ok : part152.test checkLeaf=true := by
  decide +kernel
theorem part153_ok : part153.test checkLeaf=true := by
  decide +kernel
theorem part154_ok : part154.test checkLeaf=true := by
  decide +kernel
theorem part155_ok : part155.test checkLeaf=true := by
  decide +kernel
theorem part156_ok : part156.test checkLeaf=true := by
  decide +kernel
theorem part157_ok : part157.test checkLeaf=true := by
  decide +kernel
theorem part158_ok : part158.test checkLeaf=true := by
  decide +kernel
theorem part159_ok : part159.test checkLeaf=true := by
  decide +kernel

end Borcea.LowDegreeCover.StagedSmallBank16
