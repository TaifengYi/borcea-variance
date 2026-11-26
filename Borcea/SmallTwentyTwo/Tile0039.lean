import Borcea.SmallTwentyTwo.Tables
import Borcea.SmallFiniteChecks
import Borcea.CriticalRayDegreeTwentyTwo
import Borcea.Degree22Ordinary.Table

namespace Borcea.LowDegreeCover.SmallTwentyTwo

open FiniteCells FiniteExclusions
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

private def tree39 : Tree := lowDegreeTree%
  "237761858795261859847206867086"
theorem tile39 : SmallCovered 21 ⟨⟨(35/32),(5/4)⟩,⟨(1/2),(5/8)⟩,⟨(5/8),(3/4)⟩,⟨(1/4),(1/2)⟩⟩ :=
  SmallCovered.of_finiteChecks (by decide) (by decide) tables Degree22Ordinary.table CriticalRayCertificate.DegreeTwentyTwo.lookup tree39 _ (by decide +kernel)

end Borcea.LowDegreeCover.SmallTwentyTwo
