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

private def tree116 : Tree := lowDegreeTree%
  "40624756868853763 4272177 a 40624756868853763 4272145 4272177 4272145 4272177 a r s 4317201 m a r 4272145 4272132 a 4272145 4272145 4272145 4272145 a r s 4317201 m 4272177 4272145 4272132 a r 4272132 s 4317233 4317201 4317188 a r 4317188 s m a r s 4296721 40624759704227843 4296721 a r 4296721 4296708 a 4296721 4296753 4296721 4296708 a r 4296708"
  "s 4321329 4321284 s m a r s m 4272132 4272132 a 889769403362467863391712270 4272132 s 4317233 4317201 4317188 a r 4317188 s m 4272132 a r 4272132 s 4296708 4296708 a 4296753 4296721 4296708 a r 4296708 s 4321329 4321284 s m 4296708 a r 4296708 s m a"
theorem tile116 : SmallCovered 6 ⟨⟨(25/32),(55/64)⟩,⟨(3/4),(25/32)⟩,⟨(31/32),1⟩,⟨(7/8),1⟩⟩ :=
  SmallCovered.of_checks (by decide) (by decide) tables Degree7Ordinary.table CriticalRayCertificate.DegreeSeven.lookup (rule17 6) (rule17_sound (by decide)) tree116 _ (by decide +kernel)

end Borcea.LowDegreeCover.SmallSeven
