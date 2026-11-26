import Borcea.SmallTwentyTwo.Tables
import Borcea.SmallFiniteChecks
import Borcea.CriticalRayDegreeTwentyTwo
import Borcea.Degree22Ordinary.Table

namespace Borcea.LowDegreeCover.SmallTwentyTwo

open FiniteCells FiniteExclusions
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

private def tree19 : Tree := lowDegreeTree%
  "237800544421489527980860379406 317028706935758369173968785678 a 237800544421489527980797464846 r 237761858795261859847269782542 4198404 a 237761858795261859847206867214 r s"
theorem tile19 : SmallCovered 21 ⟨⟨(35/32),(5/4)⟩,⟨(3/8),(1/2)⟩,⟨(5/8),(3/4)⟩,⟨(1/4),(1/2)⟩⟩ :=
  SmallCovered.of_finiteChecks (by decide) (by decide) tables Degree22Ordinary.table CriticalRayCertificate.DegreeTwentyTwo.lookup tree19 _ (by decide +kernel)

end Borcea.LowDegreeCover.SmallTwentyTwo
