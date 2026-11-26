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

private def tree140 : Tree := lowDegreeTree%
  "1160568786956144802107855374 4296708 s 4354052 1160568786956144802175022094 r 4354052 s m 4296708 a 947797842703970067359569934 1160568786956144802175023118 4354052 4354052 a 947797842703970067430929422 4354052 a r s m 4296708 a r 4296708 4296708 4296708 a r s 4329521 4329476 s 4345905 4345860 s m 4329476 a 4329521 4329476 a 1160568786956144802183385614 4423697 4423729 s m 1160568787176821183857431566 a r 4329476 4329476 a 1412025357435987670522270734 4329476 s 4423729 4423684 s"
  "m 4329476 a r s 4345873 4345860 a 4345873 4345905 s 4427793 m 4345905 4345860 s 4427857 m a r 4345860 4345860 a 4345905 4345860 s 4427825 4427780 s m 4345860 a r s m 4329476 a r 4329476 4329476 4329476 a r s m 4296708 a"
theorem tile140 : SmallCovered 6 ⟨⟨(105/128),(215/256)⟩,⟨(51/64),(103/128)⟩,⟨(63/64),(127/128)⟩,⟨(15/16),(31/32)⟩⟩ :=
  SmallCovered.of_checks (by decide) (by decide) tables Degree7Ordinary.table CriticalRayCertificate.DegreeSeven.lookup (rule17 6) (rule17_sound (by decide)) tree140 _ (by decide +kernel)

end Borcea.LowDegreeCover.SmallSeven
