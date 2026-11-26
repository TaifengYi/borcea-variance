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

private def tree144 : Tree := lowDegreeTree%
  "4296708 4296708 a 4296708 4296708 a 126100794473811984 4296708 a 126100794473811984 4296708 a r 4296708 4296708 4296708 a r s 126100794461286416 4354052 a 126100794461286416 4354052 a r 4354052 4354052 4354052 a r s m 4296708 a r 4296708 4296708 4296708 a r s 4329476 4329476 a 126100794465456144 126100794486521872 4423684 s m 4329476 a 126100794465456144 4329476 a r 4329476 4329476 4329476 a"
  "r s 126100794499026960 4345860 s 4427780 126100794507497488 r 4427780 s m 4345860 a 126100794499026960 126100794499026960 s 126100794507497488 4427780 126100794507497488 r s m 4345860 a r 4345860 4345860 4345860 a r s m 4329476 a r 4329476 4329476 4329476 a r s m 4296708 a r"
theorem tile144 : SmallCovered 6 ⟨⟨(105/128),(215/256)⟩,⟨(51/64),(13/16)⟩,⟨(127/128),1⟩,⟨(15/16),(31/32)⟩⟩ :=
  SmallCovered.of_checks (by decide) (by decide) tables Degree7Ordinary.table CriticalRayCertificate.DegreeSeven.lookup (rule17 6) (rule17_sound (by decide)) tree144 _ (by decide +kernel)

end Borcea.LowDegreeCover.SmallSeven
