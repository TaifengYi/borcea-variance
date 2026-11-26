import Borcea.SmallTwentyTwo.Tables
import Borcea.SmallFiniteChecks
import Borcea.CriticalRayDegreeTwentyTwo
import Borcea.Degree22Ordinary.Table

namespace Borcea.LowDegreeCover.SmallTwentyTwo

open FiniteCells FiniteExclusions
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

private def tree76 : Tree := lowDegreeTree%
  "4194308 4194308 a 4194308 4194308 a 6813738033105794339815466991886 r 4194308 s 4198404 m 7130611997536642036454502957326 a r"
theorem tile76 : SmallCovered 21 ⟨⟨(25/16),(15/8)⟩,⟨(1/4),(1/2)⟩,⟨(5/8),(3/4)⟩,⟨0,(1/2)⟩⟩ :=
  SmallCovered.of_finiteChecks (by decide) (by decide) tables Degree22Ordinary.table CriticalRayCertificate.DegreeTwentyTwo.lookup tree76 _ (by decide +kernel)

end Borcea.LowDegreeCover.SmallTwentyTwo
