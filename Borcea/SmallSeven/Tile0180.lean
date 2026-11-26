import Borcea.SmallSeven.Tables
import Borcea.SmallSupportChecks
import Borcea.LowDegreeRule17
import Borcea.CriticalRayDegreeSeven
import Borcea.Degree7Ordinary.Table

namespace Borcea.LowDegreeCover.SmallSeven

open FiniteCells FiniteExclusions
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

private def tree180 : Tree := lowDegreeTree%
  "558446359510777867"
theorem tile180 : SmallCovered 6 ⟨⟨(15/8),(5/2)⟩,⟨(1/2),1⟩,⟨0,(1/4)⟩,⟨0,1⟩⟩ :=
  SmallCovered.of_checks (by decide) (by decide) tables Degree7Ordinary.table CriticalRayCertificate.DegreeSeven.lookup (rule17 6) (rule17_sound (by decide)) tree180 _ (by decide +kernel)

end Borcea.LowDegreeCover.SmallSeven
