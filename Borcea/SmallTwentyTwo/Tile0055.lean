import Borcea.SmallTwentyTwo.Tables
import Borcea.SmallFiniteChecks
import Borcea.CriticalRayDegreeTwentyTwo
import Borcea.Degree22Ordinary.Table

namespace Borcea.LowDegreeCover.SmallTwentyTwo

open FiniteCells FiniteExclusions
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

private def tree55 : Tree := lowDegreeTree%
  "8557628035009831379071250989582"
theorem tile55 : SmallCovered 21 ⟨⟨(15/8),(5/2)⟩,⟨0,(1/2)⟩,⟨0,(1/4)⟩,⟨0,1⟩⟩ :=
  SmallCovered.of_finiteChecks (by decide) (by decide) tables Degree22Ordinary.table CriticalRayCertificate.DegreeTwentyTwo.lookup tree55 _ (by decide +kernel)

end Borcea.LowDegreeCover.SmallTwentyTwo
