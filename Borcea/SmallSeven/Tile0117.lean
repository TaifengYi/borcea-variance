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

private def tree117 : Tree := lowDegreeTree%
  "40624756868853763 4272145 4272145 444884701883895915544129806 a 444884701874888716289388814 r s 4317201 4317201 4317201 a 4317201 444884701883895918392107534 4325393 m a r s m a 40624756868853763 444884701874888716289388814 4317201 4317201 444884701883895918392107534 a 444884701874888719137366286 r s m a r"
theorem tile117 : SmallCovered 6 ⟨⟨(25/32),(105/128)⟩,⟨(25/32),(13/16)⟩,⟨(31/32),(63/64)⟩,⟨(7/8),(15/16)⟩⟩ :=
  SmallCovered.of_checks (by decide) (by decide) tables Degree7Ordinary.table CriticalRayCertificate.DegreeSeven.lookup (rule17 6) (rule17_sound (by decide)) tree117 _ (by decide +kernel)

end Borcea.LowDegreeCover.SmallSeven
