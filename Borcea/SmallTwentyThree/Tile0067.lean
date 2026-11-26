import Borcea.SmallTwentyThree.Tables
import Borcea.SmallFiniteChecks
import Borcea.CriticalRayDegreeTwentyThree
import Borcea.Degree23Ordinary.Table

namespace Borcea.LowDegreeCover.SmallTwentyThree

open FiniteCells FiniteExclusions
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

private def tree67 : Tree := lowDegreeTree%
  "6021437065149992093816887185678"
theorem tile67 : SmallCovered 22 ⟨⟨(45/32),(25/16)⟩,⟨(3/8),(1/2)⟩,⟨(1/2),(5/8)⟩,⟨(1/4),(1/2)⟩⟩ :=
  SmallCovered.of_finiteChecks (by decide) (by decide) tables Degree23Ordinary.table CriticalRayCertificate.DegreeTwentyThree.lookup tree67 _ (by decide +kernel)


end Borcea.LowDegreeCover.SmallTwentyThree
