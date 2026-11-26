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

private def tree17 : Tree := lowDegreeTree%
  "22544386671779843 4202513 a 22544386671779843 27052384295329795 4202513 27021597969752075 r s 27047986760585219 m a r"
theorem tile17 : SmallCovered 6 ⟨⟨(15/16),(5/4)⟩,⟨(1/2),(3/4)⟩,⟨(1/2),(5/8)⟩,⟨(1/2),1⟩⟩ :=
  SmallCovered.of_checks (by decide) (by decide) tables Degree7Ordinary.table CriticalRayCertificate.DegreeSeven.lookup (rule17 6) (rule17_sound (by decide)) tree17 _ (by decide +kernel)

end Borcea.LowDegreeCover.SmallSeven
