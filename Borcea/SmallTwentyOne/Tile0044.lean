import Borcea.SmallTwentyOne.Tables
import Borcea.SmallFiniteChecks
import Borcea.CriticalRayDegreeTwentyOne
import Borcea.Degree21Ordinary.Table

namespace Borcea.LowDegreeCover.SmallTwentyOne

open FiniteCells FiniteExclusions
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

private def tree44 : Tree := lowDegreeTree%
  "79305533766724177460520288526"
theorem tile44 : SmallCovered 20 ⟨⟨(5/8),(5/4)⟩,⟨(3/4),1⟩,⟨(1/2),(3/4)⟩,⟨0,1⟩⟩ :=
  SmallCovered.of_finiteChecks (by decide) (by decide) tables Degree21Ordinary.table CriticalRayCertificate.DegreeTwentyOne.lookup tree44 _ (by decide +kernel)

end Borcea.LowDegreeCover.SmallTwentyOne
