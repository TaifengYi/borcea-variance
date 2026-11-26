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

private def tree124 : Tree := lowDegreeTree%
  "40624759704227843 4296721 a 40624759704227843 4296721 256797542103224323 4296721 a 256797542103224323 4296721 a r s 4321297 m a r"
theorem tile124 : SmallCovered 6 ⟨⟨(25/32),(105/128)⟩,⟨(25/32),(13/16)⟩,⟨(31/32),(63/64)⟩,⟨(15/16),1⟩⟩ :=
  SmallCovered.of_checks (by decide) (by decide) tables Degree7Ordinary.table CriticalRayCertificate.DegreeSeven.lookup (rule17 6) (rule17_sound (by decide)) tree124 _ (by decide +kernel)

end Borcea.LowDegreeCover.SmallSeven
