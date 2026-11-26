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

private def tree143 : Tree := lowDegreeTree%
  "4296708 4296708 a 947797842915639250047308302 4296708 a r 4296708 4296708 4296708 a r s 4329476 4329476 a 1160568787167813984619467278 4329476 947797842915639249871180814 r s 4345860 4345860 a 1160568787167813984623679502 r 4345860 4345860 4345860 a r s m 4329476 a r 4329476 4329476 4329476 a r s m"
theorem tile143 : SmallCovered 6 ⟨⟨(425/512),(215/256)⟩,⟨(103/128),(13/16)⟩,⟨(63/64),(127/128)⟩,⟨(15/16),(31/32)⟩⟩ :=
  SmallCovered.of_checks (by decide) (by decide) tables Degree7Ordinary.table CriticalRayCertificate.DegreeSeven.lookup (rule17 6) (rule17_sound (by decide)) tree143 _ (by decide +kernel)

end Borcea.LowDegreeCover.SmallSeven
