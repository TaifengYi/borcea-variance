import Borcea.SmallTwentyOne.Tables
import Borcea.SmallFiniteChecks
import Borcea.CriticalRayDegreeTwentyOne
import Borcea.Degree21Ordinary.Table

namespace Borcea.LowDegreeCover.SmallTwentyOne

open FiniteCells FiniteExclusions
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

private def tree43 : Tree := lowDegreeTree%
  "158765810038359027455281344782 158533696280993018654295601294 475446346338068383426423042190 a 158533696280993018653737758862 r s"
theorem tile43 : SmallCovered 20 ⟨⟨(15/16),(5/4)⟩,⟨(1/2),(3/4)⟩,⟨(1/2),(3/4)⟩,⟨(1/2),1⟩⟩ :=
  SmallCovered.of_finiteChecks (by decide) (by decide) tables Degree21Ordinary.table CriticalRayCertificate.DegreeTwentyOne.lookup tree43 _ (by decide +kernel)

end Borcea.LowDegreeCover.SmallTwentyOne
