import Borcea.SmallTwentyOne.Tables
import Borcea.SmallFiniteChecks
import Borcea.CriticalRayDegreeTwentyOne
import Borcea.Degree21Ordinary.Table

namespace Borcea.LowDegreeCover.SmallTwentyOne

open FiniteCells FiniteExclusions
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

private def tree60 : Tree := lowDegreeTree%
  "8795641350375573081786377307150"
theorem tile60 : SmallCovered 20 ⟨⟨(15/8),(5/2)⟩,⟨0,(1/2)⟩,⟨0,(1/4)⟩,⟨0,1⟩⟩ :=
  SmallCovered.of_finiteChecks (by decide) (by decide) tables Degree21Ordinary.table CriticalRayCertificate.DegreeTwentyOne.lookup tree60 _ (by decide +kernel)

end Borcea.LowDegreeCover.SmallTwentyOne
