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

private def tree110 : Tree := lowDegreeTree%
  "18031990938804227 40567581257506819 251456570520375265224302862 40532396885417995 r s 40567582138372099 40549989956521987 251456570524878865732538638 45097570137092099 45053592431833091 4272145 a 251456570524878865824821390 r s m a 40532397766283275 r s m a 18014398748565515 r"
theorem tile110 : SmallCovered 6 ⟨⟨(5/8),(15/16)⟩,⟨(3/4),1⟩,⟨(3/4),(7/8)⟩,⟨(1/2),1⟩⟩ :=
  SmallCovered.of_checks (by decide) (by decide) tables Degree7Ordinary.table CriticalRayCertificate.DegreeSeven.lookup (rule17 6) (rule17_sound (by decide)) tree110 _ (by decide +kernel)

end Borcea.LowDegreeCover.SmallSeven
