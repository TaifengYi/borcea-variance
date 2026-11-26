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

private def tree31 : Tree := lowDegreeTree%
  "251456570502360866723201166 309485009843863067109110286 251456570502360866723213838 251456570502360866723213454 r s m 309485009852870266300924430 251456570511368065915027726 s 309485120533334708646326542 309485139007100380032022542 a 309485009852870266300936334 r 251456681191832508260430094 251456699665598179646125070 a 251456570511368065915039886 r s m a"
theorem tile31 : SmallCovered 6 ⟨⟨(15/16),(35/32)⟩,⟨(11/16),(3/4)⟩,⟨(13/16),(7/8)⟩,⟨0,(1/4)⟩⟩ :=
  SmallCovered.of_checks (by decide) (by decide) tables Degree7Ordinary.table CriticalRayCertificate.DegreeSeven.lookup (rule17 6) (rule17_sound (by decide)) tree31 _ (by decide +kernel)

end Borcea.LowDegreeCover.SmallSeven
