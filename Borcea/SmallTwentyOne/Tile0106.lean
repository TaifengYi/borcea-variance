import Borcea.SmallTwentyOne.Tables
import Borcea.SmallFiniteChecks
import Borcea.CriticalRayDegreeTwentyOne
import Borcea.Degree21Ordinary.Table

namespace Borcea.LowDegreeCover.SmallTwentyOne

open FiniteCells FiniteExclusions
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

private def tree106 : Tree := lowDegreeTree%
  "4194309 12518049677254463397724149514251 12519113531975724271397890949390 s 12519113531975724271397911924878 m 4194309 12756798019518530794977400717838 s 12756798019518530794977476219150 m a 4194305 r 12518069020067577231790944815118 12755753507610383755370454581774 a 4194309 r s 12518069020067577231791028711694 m 4194309 13073710669575597152550873202958 s 4198405 m 4194309 a 4194305 r 13072666157667450112943943844366 s 13072666157667450112943969022222 m a 4194305 r s 4194309 4194309 13706491457781587331690470048014 s 4206597 m 4194309 a 4194305 r s a"
theorem tile106 : SmallCovered 20 ⟨⟨(5/2),(15/4)⟩,⟨(1/2),1⟩,⟨0,(1/2)⟩,⟨0,1⟩⟩ :=
  SmallCovered.of_finiteChecks (by decide) (by decide) tables Degree21Ordinary.table CriticalRayCertificate.DegreeTwentyOne.lookup tree106 _ (by decide +kernel)

end Borcea.LowDegreeCover.SmallTwentyOne
