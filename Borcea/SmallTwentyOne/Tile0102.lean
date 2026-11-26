import Borcea.SmallTwentyOne.Tables
import Borcea.SmallFiniteChecks
import Borcea.CriticalRayDegreeTwentyOne
import Borcea.Degree21Ordinary.Table

namespace Borcea.LowDegreeCover.SmallTwentyOne

open FiniteCells FiniteExclusions
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

private def tree102 : Tree := lowDegreeTree%
  "6338330372393953624522844274958 6972155672508104354068210647310 a"
theorem tile102 : SmallCovered 20 ⟨⟨(5/4),(15/8)⟩,⟨(3/4),1⟩,⟨(1/2),(3/4)⟩,⟨0,1⟩⟩ :=
  SmallCovered.of_finiteChecks (by decide) (by decide) tables Degree21Ordinary.table CriticalRayCertificate.DegreeTwentyOne.lookup tree102 _ (by decide +kernel)

end Borcea.LowDegreeCover.SmallTwentyOne
