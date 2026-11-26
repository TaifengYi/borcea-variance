import Borcea.SmallTwentyThree.Tables
import Borcea.SmallFiniteChecks
import Borcea.CriticalRayDegreeTwentyThree
import Borcea.Degree23Ordinary.Table

namespace Borcea.LowDegreeCover.SmallTwentyThree

open FiniteCells FiniteExclusions
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

private def tree3 : Tree := lowDegreeTree%
  "154742504910672534563717166 174085318024506601392570414 4198401 m 1030159540816633276179381485614 1030140198003519442112623935534 1109426388957129785506143404174 1109368360517788283305757507630 s 1109194275199763776704645963779 m a 1029966112685494935511466246155 1109368360517788283305757507630 1109194275199763776704645963779 m a r s 1029966112685494935511478833155 m a 234881035 1030159540816633276179381485614 1030140198003519442112586186830 s 1029966112685494935511478833155 m a r s 260059139 m"
theorem tile3 : SmallCovered 22 ⟨⟨0,(5/16)⟩,⟨(1/4),(1/2)⟩,⟨(3/4),1⟩,⟨0,1⟩⟩ :=
  SmallCovered.of_finiteChecks (by decide) (by decide) tables Degree23Ordinary.table CriticalRayCertificate.DegreeTwentyThree.lookup tree3 _ (by decide +kernel)


end Borcea.LowDegreeCover.SmallTwentyThree
