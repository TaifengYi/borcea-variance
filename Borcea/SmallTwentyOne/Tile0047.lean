import Borcea.SmallTwentyOne.Tables
import Borcea.SmallFiniteChecks
import Borcea.CriticalRayDegreeTwentyOne
import Borcea.Degree21Ordinary.Table

namespace Borcea.LowDegreeCover.SmallTwentyOne

open FiniteCells FiniteExclusions
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

private def tree47 : Tree := lowDegreeTree%
  "6338253001141498437789240262659"
theorem tile47 : SmallCovered 20 ⟨⟨(5/4),(15/8)⟩,⟨0,(1/2)⟩,⟨0,(1/4)⟩,⟨0,1⟩⟩ :=
  SmallCovered.of_finiteChecks (by decide) (by decide) tables Degree21Ordinary.table CriticalRayCertificate.DegreeTwentyOne.lookup tree47 _ (by decide +kernel)

end Borcea.LowDegreeCover.SmallTwentyOne
