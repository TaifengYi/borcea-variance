import Borcea.SmallTwentyThree.Tables
import Borcea.SmallFiniteChecks
import Borcea.CriticalRayDegreeTwentyThree
import Borcea.Degree23Ordinary.Table

namespace Borcea.LowDegreeCover.SmallTwentyThree

open FiniteCells FiniteExclusions
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

private def tree51 : Tree := lowDegreeTree%
  "6497695809638841508048557584654 6496728668983149804708792643854 s"
theorem tile51 : SmallCovered 22 ⟨⟨(25/16),(15/8)⟩,⟨(1/4),(1/2)⟩,⟨(1/4),(1/2)⟩,⟨(1/2),1⟩⟩ :=
  SmallCovered.of_finiteChecks (by decide) (by decide) tables Degree23Ordinary.table CriticalRayCertificate.DegreeTwentyThree.lookup tree51 _ (by decide +kernel)


end Borcea.LowDegreeCover.SmallTwentyThree
