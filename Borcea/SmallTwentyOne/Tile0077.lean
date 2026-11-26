import Borcea.SmallTwentyOne.Tables
import Borcea.SmallFiniteChecks
import Borcea.CriticalRayDegreeTwentyOne
import Borcea.Degree21Ordinary.Table

namespace Borcea.LowDegreeCover.SmallTwentyOne

open FiniteCells FiniteExclusions
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

private def tree77 : Tree := lowDegreeTree%
  "6338620514590661135524807315726 6338562486151319633324421419278 s"
theorem tile77 : SmallCovered 20 ⟨⟨(5/4),(45/32)⟩,⟨(3/8),(1/2)⟩,⟨(1/2),(5/8)⟩,⟨(1/4),(1/2)⟩⟩ :=
  SmallCovered.of_finiteChecks (by decide) (by decide) tables Degree21Ordinary.table CriticalRayCertificate.DegreeTwentyOne.lookup tree77 _ (by decide +kernel)

end Borcea.LowDegreeCover.SmallTwentyOne
