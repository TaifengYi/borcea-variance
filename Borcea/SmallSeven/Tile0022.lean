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

private def tree22 : Tree := lowDegreeTree%
  "18027592829370371 22517998287847435 22517998321401867 27021597915217931 77371252482357865096413454 s 27021597952970763 77371252482357865134166286 27021597952970763 r s m a 4194305 r s 22517998342381579 22517998392713227 27021597969752075 77371252482357865150947598 27021597969752075 r s 27021598481518603 27021598515073035 77371252491365064917455118 a 27021598481518603 r s m a 4202497 r s m a"
theorem tile22 : SmallCovered 6 ⟨⟨(5/8),(5/4)⟩,⟨(3/4),1⟩,⟨(1/2),(3/4)⟩,⟨0,1⟩⟩ :=
  SmallCovered.of_checks (by decide) (by decide) tables Degree7Ordinary.table CriticalRayCertificate.DegreeSeven.lookup (rule17 6) (rule17_sound (by decide)) tree22 _ (by decide +kernel)

end Borcea.LowDegreeCover.SmallSeven
