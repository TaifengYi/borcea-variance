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

private def tree125 : Tree := lowDegreeTree%
  "4296721 4296721 4296753 a 4296721 4296753 4296721 4296753 a r 4296753 4296753 4296708 a r s 4329521 4329489 4329489 a r 4329521 4329489 4329476 a r s m a r 4296753 4296708 a 4296721 4296708 a 4296721 4296721 a r 4296708 4296708 a 4296721 4296708 a r s 4329489 4329521 4329489 4329476 a r s m 4296708 4296708 4296708 a"
  "r 4296708 s 4329476 4329476 4329476 a r 4329476 s m a r s 57174604644374 4321329 a 57174604644374 4321297 4321329 61572651155478 4321284 a r s 65970697666582 m a r 57174604644374 4321284 a 57174604644374 4321284 61572651155478 4321284 a r 4321284 s 65970697666582 m a r s m a"
theorem tile125 : SmallCovered 6 ⟨⟨(25/32),(105/128)⟩,⟨(25/32),(51/64)⟩,⟨(63/64),1⟩,⟨(15/16),1⟩⟩ :=
  SmallCovered.of_checks (by decide) (by decide) tables Degree7Ordinary.table CriticalRayCertificate.DegreeSeven.lookup (rule17 6) (rule17_sound (by decide)) tree125 _ (by decide +kernel)

end Borcea.LowDegreeCover.SmallSeven
