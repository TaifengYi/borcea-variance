import Borcea.SmallTwentyThree.Tables
import Borcea.SmallFiniteChecks
import Borcea.CriticalRayDegreeTwentyThree
import Borcea.Degree23Ordinary.Table

namespace Borcea.LowDegreeCover.SmallTwentyThree

open FiniteCells FiniteExclusions
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

private def tree71 : Tree := lowDegreeTree%
  "4194308 4194308 a 4194308 4194308 5783868634485868574638103068942 r 4194308 s 4198404 m 4194308 a r 4194308 s 4206596 5783810606046527072437763322126 r 4206596 s m 4194308 a r"
theorem tile71 : SmallCovered 22 ⟨⟨(5/4),(15/8)⟩,⟨0,(1/2)⟩,⟨(3/4),1⟩,⟨0,1⟩⟩ :=
  SmallCovered.of_finiteChecks (by decide) (by decide) tables Degree23Ordinary.table CriticalRayCertificate.DegreeTwentyThree.lookup tree71 _ (by decide +kernel)


end Borcea.LowDegreeCover.SmallTwentyThree
