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

private def tree330 : Tree := lowDegreeTree%
  "1798881620145014571481956622"
theorem tile330 : SmallCovered 6 ⟨⟨(15/8),(65/32)⟩,⟨(11/16),(3/4)⟩,⟨(1/2),(9/16)⟩,⟨0,(1/4)⟩⟩ :=
  SmallCovered.of_checks (by decide) (by decide) tables Degree7Ordinary.table CriticalRayCertificate.DegreeSeven.lookup (rule17 6) (rule17_sound (by decide)) tree330 _ (by decide +kernel)

end Borcea.LowDegreeCover.SmallSeven
