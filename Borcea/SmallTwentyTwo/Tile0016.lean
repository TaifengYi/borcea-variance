import Borcea.SmallTwentyTwo.Tables
import Borcea.SmallFiniteChecks
import Borcea.CriticalRayDegreeTwentyTwo
import Borcea.Degree22Ordinary.Table

namespace Borcea.LowDegreeCover.SmallTwentyTwo

open FiniteCells FiniteExclusions
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

private def tree16 : Tree := lowDegreeTree%
  "158572381907220686787756167438 396256869450027210366796173582 a 158572381907220686787282211086 r 158901209730155865923276247566 4198404 4198404 a 158533696280993018654165569806 r s 158901209730155865923318206734 158533696280993018654207529486 s m 396585697272962389502316253454 4198401 396218183823799542233205575950 r s 396218183823799542233725686286 m a 158533696280993018653691614222 r s"
theorem tile16 : SmallCovered 21 ⟨⟨(15/16),(35/32)⟩,⟨(3/8),(1/2)⟩,⟨(5/8),(3/4)⟩,⟨(1/4),(1/2)⟩⟩ :=
  SmallCovered.of_finiteChecks (by decide) (by decide) tables Degree22Ordinary.table CriticalRayCertificate.DegreeTwentyTwo.lookup tree16 _ (by decide +kernel)

end Borcea.LowDegreeCover.SmallTwentyTwo
