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

private def tree126 : Tree := lowDegreeTree%
  "4296721"
theorem tile126 : SmallCovered 6 ⟨⟨(25/32),(205/256)⟩,⟨(51/64),(13/16)⟩,⟨(63/64),1⟩,⟨(15/16),1⟩⟩ :=
  SmallCovered.of_checks (by decide) (by decide) tables Degree7Ordinary.table CriticalRayCertificate.DegreeSeven.lookup (rule17 6) (rule17_sound (by decide)) tree126 _ (by decide +kernel)

end Borcea.LowDegreeCover.SmallSeven
