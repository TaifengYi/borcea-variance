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

private def tree109 : Tree := lowDegreeTree%
  "18014398719197195 251456570520375265165574286 a 18014398689837067 r 19342813131848465514496142 19342813154366463621988430 367513449203379665987702926 19342813154366463668129934 19342813158870063299694734 a 19342813154366463672324174 r s m a 19342813131848465485135950 r s"
theorem tile109 : SmallCovered 6 ⟨⟨(5/8),(15/16)⟩,⟨(3/4),1⟩,⟨(3/4),1⟩,⟨0,(1/2)⟩⟩ :=
  SmallCovered.of_checks (by decide) (by decide) tables Degree7Ordinary.table CriticalRayCertificate.DegreeSeven.lookup (rule17 6) (rule17_sound (by decide)) tree109 _ (by decide +kernel)

end Borcea.LowDegreeCover.SmallSeven
