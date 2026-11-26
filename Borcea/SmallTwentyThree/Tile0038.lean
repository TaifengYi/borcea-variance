import Borcea.SmallTwentyThree.Tables
import Borcea.SmallFiniteChecks
import Borcea.CriticalRayDegreeTwentyThree
import Borcea.Degree23Ordinary.Table

namespace Borcea.LowDegreeCover.SmallTwentyThree

open FiniteCells FiniteExclusions
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

private def tree38 : Tree := lowDegreeTree%
  "79324876579838011527344959630 79305533766724177460549660942 s"
theorem tile38 : SmallCovered 22 ⟨⟨(15/16),(5/4)⟩,⟨(1/2),(3/4)⟩,⟨(1/2),(3/4)⟩,⟨(1/2),1⟩⟩ :=
  SmallCovered.of_finiteChecks (by decide) (by decide) tables Degree23Ordinary.table CriticalRayCertificate.DegreeTwentyThree.lookup tree38 _ (by decide +kernel)


end Borcea.LowDegreeCover.SmallTwentyThree
