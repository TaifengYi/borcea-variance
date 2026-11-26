import Borcea.SmallTwentyOne.Tables
import Borcea.SmallFiniteChecks
import Borcea.CriticalRayDegreeTwentyOne
import Borcea.Degree21Ordinary.Table

namespace Borcea.LowDegreeCover.SmallTwentyOne

open FiniteCells FiniteExclusions
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

private def tree97 : Tree := lowDegreeTree%
  "6417790648665588474517601128590"
theorem tile97 : SmallCovered 20 ⟨⟨(45/32),(25/16)⟩,⟨(1/2),(5/8)⟩,⟨(1/2),(5/8)⟩,⟨(1/4),(1/2)⟩⟩ :=
  SmallCovered.of_finiteChecks (by decide) (by decide) tables Degree21Ordinary.table CriticalRayCertificate.DegreeTwentyOne.lookup tree97 _ (by decide +kernel)

end Borcea.LowDegreeCover.SmallTwentyOne
