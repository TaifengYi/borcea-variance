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

private def tree151 : Tree := lowDegreeTree%
  "40624759704227843 4296721 256797542103224323 444884701883895915556738062 a 444884701874888716301996558 r s 256819532751040515 4321297 4321329 r s m a 40624759704227843 444884701874888716301996302 256819532751040515 57174604644374 4321297 a 57174604644374 4321329 a r s m a r"
theorem tile151 : SmallCovered 6 ⟨⟨(25/32),(105/128)⟩,⟨(13/16),(27/32)⟩,⟨(31/32),(63/64)⟩,⟨(15/16),1⟩⟩ :=
  SmallCovered.of_checks (by decide) (by decide) tables Degree7Ordinary.table CriticalRayCertificate.DegreeSeven.lookup (rule17 6) (rule17_sound (by decide)) tree151 _ (by decide +kernel)

end Borcea.LowDegreeCover.SmallSeven
