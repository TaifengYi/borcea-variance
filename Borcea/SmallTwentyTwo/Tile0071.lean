import Borcea.SmallTwentyTwo.Tables
import Borcea.SmallFiniteChecks
import Borcea.CriticalRayDegreeTwentyTwo
import Borcea.Degree22Ordinary.Table

namespace Borcea.LowDegreeCover.SmallTwentyTwo

open FiniteCells FiniteExclusions
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

private def tree71 : Tree := lowDegreeTree%
  "6338349715207067458589635383566"
theorem tile71 : SmallCovered 21 ⟨⟨(45/32),(25/16)⟩,⟨(3/8),(1/2)⟩,⟨(1/2),(5/8)⟩,⟨(1/4),(1/2)⟩⟩ :=
  SmallCovered.of_finiteChecks (by decide) (by decide) tables Degree22Ordinary.table CriticalRayCertificate.DegreeTwentyTwo.lookup tree71 _ (by decide +kernel)

end Borcea.LowDegreeCover.SmallTwentyTwo
