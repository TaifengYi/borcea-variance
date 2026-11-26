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

private def tree339 : Tree := lowDegreeTree%
  "4194308 4194308 a 251456571038289227845468430 4194319 s 251456571038289227883225358 189115999977494 m 180319906955286 a 4202501 r 4202511 s m 562949959138149549 175921860444182 m a r"
theorem tile339 : SmallCovered 6 ⟨⟨(15/8),(5/2)⟩,⟨(1/2),1⟩,⟨(3/4),1⟩,⟨0,1⟩⟩ :=
  SmallCovered.of_checks (by decide) (by decide) tables Degree7Ordinary.table CriticalRayCertificate.DegreeSeven.lookup (rule17 6) (rule17_sound (by decide)) tree339 _ (by decide +kernel)

end Borcea.LowDegreeCover.SmallSeven
