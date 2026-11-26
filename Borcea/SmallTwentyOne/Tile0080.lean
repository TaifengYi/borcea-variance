import Borcea.SmallTwentyOne.Tables
import Borcea.SmallFiniteChecks
import Borcea.CriticalRayDegreeTwentyOne
import Borcea.Degree21Ordinary.Table

namespace Borcea.LowDegreeCover.SmallTwentyOne

open FiniteCells FiniteExclusions
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

private def tree80 : Tree := lowDegreeTree%
  "6417790648665588474517601128718"
theorem tile80 : SmallCovered 20 ⟨⟨(45/32),(25/16)⟩,⟨(3/8),(1/2)⟩,⟨(1/2),(5/8)⟩,⟨(1/4),(1/2)⟩⟩ :=
  SmallCovered.of_finiteChecks (by decide) (by decide) tables Degree21Ordinary.table CriticalRayCertificate.DegreeTwentyOne.lookup tree80 _ (by decide +kernel)

end Borcea.LowDegreeCover.SmallTwentyOne
