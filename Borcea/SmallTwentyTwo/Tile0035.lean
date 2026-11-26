import Borcea.SmallTwentyTwo.Tables
import Borcea.SmallFiniteChecks
import Borcea.CriticalRayDegreeTwentyTwo
import Borcea.Degree22Ordinary.Table

namespace Borcea.LowDegreeCover.SmallTwentyTwo

open FiniteCells FiniteExclusions
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

private def tree35 : Tree := lowDegreeTree%
  "158533696280993018653691613326"
theorem tile35 : SmallCovered 21 ⟨⟨(15/16),(35/32)⟩,⟨(1/2),(5/8)⟩,⟨(5/8),(3/4)⟩,⟨(1/4),(1/2)⟩⟩ :=
  SmallCovered.of_finiteChecks (by decide) (by decide) tables Degree22Ordinary.table CriticalRayCertificate.DegreeTwentyTwo.lookup tree35 _ (by decide +kernel)

end Borcea.LowDegreeCover.SmallTwentyTwo
