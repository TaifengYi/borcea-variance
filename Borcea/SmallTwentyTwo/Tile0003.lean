import Borcea.SmallTwentyTwo.Tables
import Borcea.SmallFiniteChecks
import Borcea.CriticalRayDegreeTwentyTwo
import Borcea.Degree22Ordinary.Table

namespace Borcea.LowDegreeCover.SmallTwentyTwo

open FiniteCells FiniteExclusions
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

private def tree3 : Tree := lowDegreeTree%
  "135399691796838467776806958 154742504910672534605660206 4198401 m 1030140198003519442112594575406 1030120855190405608045837025326 1109387703330902117372561195086 1109349017704674449238970597422 s 1109194275199763776704650158083 m a 1029966112685494935511474634763 1109349017704674449238970597422 1109194275199763776704650158083 m a r s 1029966112685494935511483027459 m a 243269643 1030140198003519442112594575406 1030120855190405608045799276622 s 1029966112685494935511483027459 m a r s 264253443 m"
theorem tile3 : SmallCovered 21 ⟨⟨0,(5/16)⟩,⟨(1/4),(1/2)⟩,⟨(3/4),1⟩,⟨0,1⟩⟩ :=
  SmallCovered.of_finiteChecks (by decide) (by decide) tables Degree22Ordinary.table CriticalRayCertificate.DegreeTwentyTwo.lookup tree3 _ (by decide +kernel)

end Borcea.LowDegreeCover.SmallTwentyTwo
