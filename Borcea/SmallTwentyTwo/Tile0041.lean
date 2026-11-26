import Borcea.SmallTwentyTwo.Tables
import Borcea.SmallFiniteChecks
import Borcea.CriticalRayDegreeTwentyTwo
import Borcea.Degree22Ordinary.Table

namespace Borcea.LowDegreeCover.SmallTwentyTwo

open FiniteCells FiniteExclusions
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

private def tree41 : Tree := lowDegreeTree%
  "158553039094106852720524669198 158533696280993018653729370638 s"
theorem tile41 : SmallCovered 21 ⟨⟨(15/16),(5/4)⟩,⟨(1/2),(3/4)⟩,⟨(1/2),(3/4)⟩,⟨(1/2),1⟩⟩ :=
  SmallCovered.of_finiteChecks (by decide) (by decide) tables Degree22Ordinary.table CriticalRayCertificate.DegreeTwentyTwo.lookup tree41 _ (by decide +kernel)

end Borcea.LowDegreeCover.SmallTwentyTwo
