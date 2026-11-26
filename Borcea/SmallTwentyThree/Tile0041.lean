import Borcea.SmallTwentyThree.Tables
import Borcea.SmallFiniteChecks
import Borcea.CriticalRayDegreeTwentyThree
import Borcea.Degree23Ordinary.Table

namespace Borcea.LowDegreeCover.SmallTwentyThree

open FiniteCells FiniteExclusions
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

private def tree41 : Tree := lowDegreeTree%
  "5784623004197308103243115528334"
theorem tile41 : SmallCovered 22 ⟨⟨(5/4),(15/8)⟩,⟨0,(1/2)⟩,⟨0,(1/4)⟩,⟨0,1⟩⟩ :=
  SmallCovered.of_finiteChecks (by decide) (by decide) tables Degree23Ordinary.table CriticalRayCertificate.DegreeTwentyThree.lookup tree41 _ (by decide +kernel)


end Borcea.LowDegreeCover.SmallTwentyThree
