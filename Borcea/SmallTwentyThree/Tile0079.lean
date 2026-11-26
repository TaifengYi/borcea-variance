import Borcea.SmallTwentyThree.Tables
import Borcea.SmallFiniteChecks
import Borcea.CriticalRayDegreeTwentyThree
import Borcea.Degree23Ordinary.Table

namespace Borcea.LowDegreeCover.SmallTwentyThree

open FiniteCells FiniteExclusions
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

private def tree79 : Tree := lowDegreeTree%
  "5783733234794071736170544365838 6496786697422491306909073670414 a"
theorem tile79 : SmallCovered 22 ⟨⟨(5/4),(15/8)⟩,⟨(3/4),1⟩,⟨(1/2),(3/4)⟩,⟨0,1⟩⟩ :=
  SmallCovered.of_finiteChecks (by decide) (by decide) tables Degree23Ordinary.table CriticalRayCertificate.DegreeTwentyThree.lookup tree79 _ (by decide +kernel)


end Borcea.LowDegreeCover.SmallTwentyThree
