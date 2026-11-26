import Borcea.SmallTwentyTwo.Tables
import Borcea.SmallFiniteChecks
import Borcea.CriticalRayDegreeTwentyTwo
import Borcea.Degree22Ordinary.Table

namespace Borcea.LowDegreeCover.SmallTwentyTwo

open FiniteCells FiniteExclusions
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

private def tree68 : Tree := lowDegreeTree%
  "6100665227664260935010113032718"
theorem tile68 : SmallCovered 21 ⟨⟨(5/4),(45/32)⟩,⟨(3/8),(1/2)⟩,⟨(1/2),(5/8)⟩,⟨(1/4),(1/2)⟩⟩ :=
  SmallCovered.of_finiteChecks (by decide) (by decide) tables Degree22Ordinary.table CriticalRayCertificate.DegreeTwentyTwo.lookup tree68 _ (by decide +kernel)

end Borcea.LowDegreeCover.SmallTwentyTwo
