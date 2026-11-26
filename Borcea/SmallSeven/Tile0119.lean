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

private def tree119 : Tree := lowDegreeTree%
  "4272145 4272145 4272145 19342813375042846428574222 19342813375042846428573966 r s 4341777 4341777 4341777 4341777 a r s m a 4272132 19342813375042846428573966 4341777 19342813375042849297547790 19342813375042849297547534 r s m a r s 40642351928041475 40532400769458179 4317201 a 40532400769458179 4317201 a r s m"
theorem tile119 : SmallCovered 6 ⟨⟨(25/32),(205/256)⟩,⟨(51/64),(13/16)⟩,⟨(63/64),1⟩,⟨(7/8),(15/16)⟩⟩ :=
  SmallCovered.of_checks (by decide) (by decide) tables Degree7Ordinary.table CriticalRayCertificate.DegreeSeven.lookup (rule17 6) (rule17_sound (by decide)) tree119 _ (by decide +kernel)

end Borcea.LowDegreeCover.SmallSeven
