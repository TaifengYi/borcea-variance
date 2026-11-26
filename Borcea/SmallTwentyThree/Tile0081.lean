import Borcea.SmallTwentyThree.Tables
import Borcea.SmallFiniteChecks
import Borcea.CriticalRayDegreeTwentyThree
import Borcea.Degree23Ordinary.Table

namespace Borcea.LowDegreeCover.SmallTwentyThree

open FiniteCells FiniteExclusions
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

private def tree81 : Tree := lowDegreeTree%
  "8239825615549519647225935823886 8239806272736405813159140524302 s 8239806272736405813159161508110 m 8873631572850556542704469147918 a 8239806272736405813159098581262 r 8239902986801974983493075075598 8239902986801974983493117018382 8239902986801974983493138002446 4206593 r m 8873554201598101206437287953549 a r s"
theorem tile81 : SmallCovered 22 ⟨⟨(15/8),(5/2)⟩,⟨(1/2),1⟩,⟨(1/2),1⟩,⟨0,1⟩⟩ :=
  SmallCovered.of_finiteChecks (by decide) (by decide) tables Degree23Ordinary.table CriticalRayCertificate.DegreeTwentyThree.lookup tree81 _ (by decide +kernel)


end Borcea.LowDegreeCover.SmallTwentyThree
