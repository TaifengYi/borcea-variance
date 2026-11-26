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

private def tree148 : Tree := lowDegreeTree%
  "386856262317213733676454158 19342813154366464658051214 444884701658715936960643214 19342813154366467464069646 19342813154366467464069262 r s m 19342813239934857485816078 444884701744284329859711246 19342813239934860367331854 19342813384050048438993166 a 19342813239934860363137294 r s m a 19342813154366464658051214 19342813239934857485816078 a r s"
theorem tile148 : SmallCovered 6 ⟨⟨(25/32),(55/64)⟩,⟨(13/16),(7/8)⟩,⟨(15/16),1⟩,⟨(3/4),(7/8)⟩⟩ :=
  SmallCovered.of_checks (by decide) (by decide) tables Degree7Ordinary.table CriticalRayCertificate.DegreeSeven.lookup (rule17 6) (rule17_sound (by decide)) tree148 _ (by decide +kernel)

end Borcea.LowDegreeCover.SmallSeven
