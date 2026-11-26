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

private def tree146 : Tree := lowDegreeTree%
  "4296708 4296708 4296708 a r 4296708 s 4321284 4321284 4321284 a r 4321284 s m"
theorem tile146 : SmallCovered 6 ⟨⟨(215/256),(55/64)⟩,⟨(51/64),(13/16)⟩,⟨(63/64),1⟩,⟨(15/16),1⟩⟩ :=
  SmallCovered.of_checks (by decide) (by decide) tables Degree7Ordinary.table CriticalRayCertificate.DegreeSeven.lookup (rule17 6) (rule17_sound (by decide)) tree146 _ (by decide +kernel)

end Borcea.LowDegreeCover.SmallSeven
