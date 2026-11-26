import Borcea.SmallTwentyOne.Tables
import Borcea.SmallFiniteChecks
import Borcea.CriticalRayDegreeTwentyOne
import Borcea.Degree21Ordinary.Table

namespace Borcea.LowDegreeCover.SmallTwentyOne

open FiniteCells FiniteExclusions
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

private def tree3 : Tree := lowDegreeTree%
  "116056878683004400989896750 135399691796838467818749998 4198401 m 1030120855190405608045807665198 1030101512377291773979050115118 1109368360517788283305774284846 1109329674891560615172183687214 s 1109194275199763776704658546691 m a 1029966112685494935511483023371 1109329674891560615172183687214 1109194275199763776704658546691 m a r s 1029966112685494935511491416067 m a 251658251 1030120855190405608045807665198 1030101512377291773979012366382 s 1029966112685494935511491416067 m a r s 272642051 m"
theorem tile3 : SmallCovered 20 ⟨⟨0,(5/16)⟩,⟨(1/4),(1/2)⟩,⟨(3/4),1⟩,⟨0,1⟩⟩ :=
  SmallCovered.of_finiteChecks (by decide) (by decide) tables Degree21Ordinary.table CriticalRayCertificate.DegreeTwentyOne.lookup tree3 _ (by decide +kernel)

end Borcea.LowDegreeCover.SmallTwentyOne
