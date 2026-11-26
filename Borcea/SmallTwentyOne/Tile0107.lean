import Borcea.SmallTwentyOne.Tables
import Borcea.SmallFiniteChecks
import Borcea.CriticalRayDegreeTwentyOne
import Borcea.Degree21Ordinary.Table

namespace Borcea.LowDegreeCover.SmallTwentyOne

open FiniteCells FiniteExclusions
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

private def tree107 : Tree := lowDegreeTree%
  "12518127048506918733991385235982 4194308 s 13706472114968473497623687332813 a 12518127048506918733991385235726 12518049677254463397724204041261 s 13706472114968473497623687332877 a r"
theorem tile107 : SmallCovered 20 ⟨⟨(5/2),(15/4)⟩,⟨0,1⟩,⟨(1/2),1⟩,⟨0,1⟩⟩ :=
  SmallCovered.of_finiteChecks (by decide) (by decide) tables Degree21Ordinary.table CriticalRayCertificate.DegreeTwentyOne.lookup tree107 _ (by decide +kernel)

end Borcea.LowDegreeCover.SmallTwentyOne
