import Borcea.SmallTwentyOne.Tables
import Borcea.SmallFiniteChecks
import Borcea.CriticalRayDegreeTwentyOne
import Borcea.Degree21Ordinary.Table

namespace Borcea.LowDegreeCover.SmallTwentyOne

open FiniteCells FiniteExclusions
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

private def tree69 : Tree := lowDegreeTree%
  "558551906910230"
theorem tile69 : SmallCovered 20 ⟨⟨(35/16),(5/2)⟩,⟨(1/4),(1/2)⟩,⟨(1/4),(1/2)⟩,⟨(1/2),1⟩⟩ :=
  SmallCovered.of_finiteChecks (by decide) (by decide) tables Degree21Ordinary.table CriticalRayCertificate.DegreeTwentyOne.lookup tree69 _ (by decide +kernel)

end Borcea.LowDegreeCover.SmallTwentyOne
