import Borcea.SmallTwentyThree.Tables
import Borcea.SmallFiniteChecks
import Borcea.CriticalRayDegreeTwentyThree
import Borcea.Degree23Ordinary.Table

namespace Borcea.LowDegreeCover.SmallTwentyThree

open FiniteCells FiniteExclusions
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

private def tree21 : Tree := lowDegreeTree%
  "158572381907220686787626144270 158533696280993018654178152718 4198404 a 158533696280993018654035546382 r s"
theorem tile21 : SmallCovered 22 ⟨⟨(35/32),(5/4)⟩,⟨(3/8),(1/2)⟩,⟨(5/8),(3/4)⟩,⟨(1/4),(1/2)⟩⟩ :=
  SmallCovered.of_finiteChecks (by decide) (by decide) tables Degree23Ordinary.table CriticalRayCertificate.DegreeTwentyThree.lookup tree21 _ (by decide +kernel)


end Borcea.LowDegreeCover.SmallTwentyThree
