import Borcea.SmallTwentyThree.Tables
import Borcea.SmallFiniteChecks
import Borcea.CriticalRayDegreeTwentyThree
import Borcea.Degree23Ordinary.Table

namespace Borcea.LowDegreeCover.SmallTwentyThree

open FiniteCells FiniteExclusions
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

private def tree37 : Tree := lowDegreeTree%
  "79344219392951845594115080334 317028706935758369173608071438 a 79344219392951845594094108814 r 79305533766724177460503511310 s 79305533766724177460507709582 m 158572381907220686787261236238 158533696280993018653670637838 s 158533696280993018654035546254 m a"
theorem tile37 : SmallCovered 22 ⟨⟨(15/16),(5/4)⟩,⟨(5/8),(3/4)⟩,⟨(5/8),(3/4)⟩,⟨0,(1/2)⟩⟩ :=
  SmallCovered.of_finiteChecks (by decide) (by decide) tables Degree23Ordinary.table CriticalRayCertificate.DegreeTwentyThree.lookup tree37 _ (by decide +kernel)


end Borcea.LowDegreeCover.SmallTwentyThree
