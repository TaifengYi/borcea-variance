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

private def tree315 : Tree := lowDegreeTree%
  "4202500 4202500 a 4202500 328827823462100299325383182 r 4202500 s 4276228 328827823462100299484840974 r 4276228 s m 4202500 a 309485010348266232530084110 309485010559935414953582862 a r 4202500 4202500 4202500 a r s 4268036 4268036 4268036 a r 4268036 s 4280324 4280324 4280324 a r 4280324 s m 4268036 a 309485010348266232668561934 328827823462100299510010126 309485010348266232714711566 s m 309485010559935415020757262 309485010559935415196931086 m a r 4268036 4268036 4268036 a r s m"
  "4202500 309485010550928214025315342 r 4202500 s 4268036 4268036 4268036 a r 4268036 s m a r"
theorem tile315 : SmallCovered 6 ⟨⟨(5/4),(45/32)⟩,⟨(5/8),(3/4)⟩,⟨(13/16),(7/8)⟩,⟨(1/2),(3/4)⟩⟩ :=
  SmallCovered.of_checks (by decide) (by decide) tables Degree7Ordinary.table CriticalRayCertificate.DegreeSeven.lookup (rule17 6) (rule17_sound (by decide)) tree315 _ (by decide +kernel)

end Borcea.LowDegreeCover.SmallSeven
