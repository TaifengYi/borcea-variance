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

private def tree19 : Tree := lowDegreeTree%
  "22566376904335363 22531192997814275 4202513 4202513 4202545 a 4202513 77371252513883062592874510 a r s 31582372751286275 4268049 31538392290369539 4268049 a r s m a 22531192997814275 4202513 4202513 77371252513883062592872718 a 31525197647454219 r s 31582372751286275 31538392290369539 77371252513883063092060302 a 31525198146641931 r s m a r s 22566377411907587 22531193044013059 4263953 a 22531193044013059 31582372759670787 4263953 31525198155026443 r s 4272145 m a r s m"
theorem tile19 : SmallCovered 6 ⟨⟨(15/16),(35/32)⟩,⟨(5/8),(3/4)⟩,⟨(5/8),(3/4)⟩,⟨(1/2),1⟩⟩ :=
  SmallCovered.of_checks (by decide) (by decide) tables Degree7Ordinary.table CriticalRayCertificate.DegreeSeven.lookup (rule17 6) (rule17_sound (by decide)) tree19 _ (by decide +kernel)

end Borcea.LowDegreeCover.SmallSeven
