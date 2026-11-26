import Borcea.SmallTwentyOne.Tables
import Borcea.SmallFiniteChecks
import Borcea.CriticalRayDegreeTwentyOne
import Borcea.Degree21Ordinary.Table

namespace Borcea.LowDegreeCover.SmallTwentyOne

open FiniteCells FiniteExclusions
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

private def tree66 : Tree := lowDegreeTree%
  "8795389893805093238918101348622 8794345381896946199311155212558 s"
theorem tile66 : SmallCovered 20 ⟨⟨(15/8),(35/16)⟩,⟨(1/4),(1/2)⟩,⟨(1/4),(1/2)⟩,⟨(1/2),1⟩⟩ :=
  SmallCovered.of_finiteChecks (by decide) (by decide) tables Degree21Ordinary.table CriticalRayCertificate.DegreeTwentyOne.lookup tree66 _ (by decide +kernel)

end Borcea.LowDegreeCover.SmallTwentyOne
