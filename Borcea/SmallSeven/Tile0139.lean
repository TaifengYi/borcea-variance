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

private def tree139 : Tree := lowDegreeTree%
  "4296708 4296708 4296708 a r 4296708 s 4321284 4321284 4321284 a r 4321284 s m 4296708 a"
theorem tile139 : SmallCovered 6 ⟨⟨(105/128),(55/64)⟩,⟨(25/32),(51/64)⟩,⟨(63/64),1⟩,⟨(15/16),1⟩⟩ :=
  SmallCovered.of_checks (by decide) (by decide) tables Degree7Ordinary.table CriticalRayCertificate.DegreeSeven.lookup (rule17 6) (rule17_sound (by decide)) tree139 _ (by decide +kernel)

end Borcea.LowDegreeCover.SmallSeven
