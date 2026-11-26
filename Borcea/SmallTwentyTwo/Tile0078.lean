import Borcea.SmallTwentyTwo.Tables
import Borcea.SmallFiniteChecks
import Borcea.CriticalRayDegreeTwentyTwo
import Borcea.Degree22Ordinary.Table

namespace Borcea.LowDegreeCover.SmallTwentyTwo

open FiniteCells FiniteExclusions
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

private def tree78 : Tree := lowDegreeTree%
  "4194308 4194308 a 4194308 4194308 6100781284542943939410859655694 r 4194308 s 4198404 m 4194308 a r 4194308 s 4206596 6100703913290488603143716221454 r 4206596 s m 4194308 a r"
theorem tile78 : SmallCovered 21 ⟨⟨(5/4),(15/8)⟩,⟨0,(1/2)⟩,⟨(3/4),1⟩,⟨0,1⟩⟩ :=
  SmallCovered.of_finiteChecks (by decide) (by decide) tables Degree22Ordinary.table CriticalRayCertificate.DegreeTwentyTwo.lookup tree78 _ (by decide +kernel)

end Borcea.LowDegreeCover.SmallTwentyTwo
