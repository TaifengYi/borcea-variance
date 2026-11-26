import Borcea.SmallTwentyOne.Tables
import Borcea.SmallFiniteChecks
import Borcea.CriticalRayDegreeTwentyOne
import Borcea.Degree21Ordinary.Table

namespace Borcea.LowDegreeCover.SmallTwentyOne

open FiniteCells FiniteExclusions
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

private def tree87 : Tree := lowDegreeTree%
  "6972387786265470362869859104782 6972155672508104354068315517454 s"
theorem tile87 : SmallCovered 20 ⟨⟨(25/16),(15/8)⟩,⟨(1/4),(1/2)⟩,⟨(1/2),(3/4)⟩,⟨(1/2),1⟩⟩ :=
  SmallCovered.of_finiteChecks (by decide) (by decide) tables Degree21Ordinary.table CriticalRayCertificate.DegreeTwentyOne.lookup tree87 _ (by decide +kernel)

end Borcea.LowDegreeCover.SmallTwentyOne
