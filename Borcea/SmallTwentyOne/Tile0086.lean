import Borcea.SmallTwentyOne.Tables
import Borcea.SmallFiniteChecks
import Borcea.CriticalRayDegreeTwentyOne
import Borcea.Degree21Ordinary.Table

namespace Borcea.LowDegreeCover.SmallTwentyOne

open FiniteCells FiniteExclusions
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

private def tree86 : Tree := lowDegreeTree%
  "4194308 4194308 a 4194308 4194308 a 6972175015321218188135068860942 r 4194308 s 4198404 m 7289068322565179718840895930638 a r"
theorem tile86 : SmallCovered 20 ⟨⟨(25/16),(15/8)⟩,⟨(1/4),(1/2)⟩,⟨(5/8),(3/4)⟩,⟨0,(1/2)⟩⟩ :=
  SmallCovered.of_finiteChecks (by decide) (by decide) tables Degree21Ordinary.table CriticalRayCertificate.DegreeTwentyOne.lookup tree86 _ (by decide +kernel)

end Borcea.LowDegreeCover.SmallTwentyOne
