import Borcea.SmallTwentyOne.Tables
import Borcea.SmallFiniteChecks
import Borcea.CriticalRayDegreeTwentyOne
import Borcea.Degree21Ordinary.Table

namespace Borcea.LowDegreeCover.SmallTwentyOne

open FiniteCells FiniteExclusions
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

private def tree88 : Tree := lowDegreeTree%
  "4194308 4194308 a 4194308 4194308 6338446429272636628923624456462 4194308 a r 4194308 s 4198404 m 4194308 a r 4194308 s 4206596 4206596 4206596 a r 4206596 s m 4194308 a r"
theorem tile88 : SmallCovered 20 ⟨⟨(5/4),(15/8)⟩,⟨0,(1/2)⟩,⟨(3/4),1⟩,⟨0,1⟩⟩ :=
  SmallCovered.of_finiteChecks (by decide) (by decide) tables Degree21Ordinary.table CriticalRayCertificate.DegreeTwentyOne.lookup tree88 _ (by decide +kernel)

end Borcea.LowDegreeCover.SmallTwentyOne
