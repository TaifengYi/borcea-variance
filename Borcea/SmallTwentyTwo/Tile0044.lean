import Borcea.SmallTwentyTwo.Tables
import Borcea.SmallFiniteChecks
import Borcea.CriticalRayDegreeTwentyTwo
import Borcea.Degree22Ordinary.Table

namespace Borcea.LowDegreeCover.SmallTwentyTwo

open FiniteCells FiniteExclusions
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

private def tree44 : Tree := lowDegreeTree%
  "6101554997067497302082654830734"
theorem tile44 : SmallCovered 21 ⟨⟨(5/4),(15/8)⟩,⟨0,(1/2)⟩,⟨0,(1/4)⟩,⟨0,1⟩⟩ :=
  SmallCovered.of_finiteChecks (by decide) (by decide) tables Degree22Ordinary.table CriticalRayCertificate.DegreeTwentyTwo.lookup tree44 _ (by decide +kernel)

end Borcea.LowDegreeCover.SmallTwentyTwo
