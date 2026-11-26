import Borcea.SmallTwentyOne.Tables
import Borcea.SmallFiniteChecks
import Borcea.CriticalRayDegreeTwentyOne
import Borcea.Degree21Ordinary.Table

namespace Borcea.LowDegreeCover.SmallTwentyOne

open FiniteCells FiniteExclusions
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

private def tree100 : Tree := lowDegreeTree%
  "6338562486151319633324434010382 6338330372393953624522890424590 s"
theorem tile100 : SmallCovered 20 ⟨⟨(5/4),(25/16)⟩,⟨(1/2),(3/4)⟩,⟨(1/2),(3/4)⟩,⟨(1/2),1⟩⟩ :=
  SmallCovered.of_finiteChecks (by decide) (by decide) tables Degree21Ordinary.table CriticalRayCertificate.DegreeTwentyOne.lookup tree100 _ (by decide +kernel)

end Borcea.LowDegreeCover.SmallTwentyOne
