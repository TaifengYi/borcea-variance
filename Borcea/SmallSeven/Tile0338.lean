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

private def tree338 : Tree := lowDegreeTree%
  "4194309 77371253013782626700361998 4194309 a 4194305 r s 4202501 77371253013782626725536014 180319906955286 a 4202497 r s m 4194309 a"
theorem tile338 : SmallCovered 6 ⟨⟨(15/8),(5/2)⟩,⟨(3/4),1⟩,⟨(1/2),(3/4)⟩,⟨0,1⟩⟩ :=
  SmallCovered.of_checks (by decide) (by decide) tables Degree7Ordinary.table CriticalRayCertificate.DegreeSeven.lookup (rule17 6) (rule17_sound (by decide)) tree338 _ (by decide +kernel)

end Borcea.LowDegreeCover.SmallSeven
