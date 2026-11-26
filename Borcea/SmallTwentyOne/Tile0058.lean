import Borcea.SmallTwentyOne.Tables
import Borcea.SmallFiniteChecks
import Borcea.CriticalRayDegreeTwentyOne
import Borcea.Degree21Ordinary.Table

namespace Borcea.LowDegreeCover.SmallTwentyOne

open FiniteCells FiniteExclusions
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

private def tree58 : Tree := lowDegreeTree%
  "7289010294125838216640606507278"
theorem tile58 : SmallCovered 20 ⟨⟨(55/32),(15/8)⟩,⟨(3/8),(1/2)⟩,⟨(3/8),(1/2)⟩,⟨(1/4),(1/2)⟩⟩ :=
  SmallCovered.of_finiteChecks (by decide) (by decide) tables Degree21Ordinary.table CriticalRayCertificate.DegreeTwentyOne.lookup tree58 _ (by decide +kernel)

end Borcea.LowDegreeCover.SmallTwentyOne
