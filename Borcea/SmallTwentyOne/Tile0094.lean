import Borcea.SmallTwentyOne.Tables
import Borcea.SmallFiniteChecks
import Borcea.CriticalRayDegreeTwentyOne
import Borcea.Degree21Ordinary.Table

namespace Borcea.LowDegreeCover.SmallTwentyOne

open FiniteCells FiniteExclusions
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

private def tree94 : Tree := lowDegreeTree%
  "6338562486151319633324421419150"
theorem tile94 : SmallCovered 20 ⟨⟨(5/4),(45/32)⟩,⟨(1/2),(5/8)⟩,⟨(1/2),(5/8)⟩,⟨(1/4),(1/2)⟩⟩ :=
  SmallCovered.of_finiteChecks (by decide) (by decide) tables Degree21Ordinary.table CriticalRayCertificate.DegreeTwentyOne.lookup tree94 _ (by decide +kernel)

end Borcea.LowDegreeCover.SmallTwentyOne
