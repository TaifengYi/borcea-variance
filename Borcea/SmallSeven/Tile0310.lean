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

private def tree310 : Tree := lowDegreeTree%
  "4202500 4202500 4021917129232487555079 4202500 a r 4202500 s 4268036 4268036 4268036 a r 4268036 s m 4202500 a r 4202500 s 4263940 4263940 4263940 4263940 a r 4263940 s 526921163952173063 m 4263940 a r 4263940 s m 4202500 a"
theorem tile310 : SmallCovered 6 ⟨⟨(5/4),(25/16)⟩,⟨(1/2),(5/8)⟩,⟨(3/4),(7/8)⟩,⟨(1/2),1⟩⟩ :=
  SmallCovered.of_checks (by decide) (by decide) tables Degree7Ordinary.table CriticalRayCertificate.DegreeSeven.lookup (rule17 6) (rule17_sound (by decide)) tree310 _ (by decide +kernel)

end Borcea.LowDegreeCover.SmallSeven
